/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore

/-!
# Square-Root-Free `L²` Operator Sandwich, Doob Measure-Preservation & KL-to-`fiberMin` (`#663` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems across **all** odd primes `p ≥ 3`,
`p ∤ c`, `α > 0`, `k ≥ 2`, and `B ≥ 1` (zero `orderOf` hypothesis; handles dead-coset `p = 7`):

1. `klCycleSum_two_shell_l2_le` and `klCycleSum_l2_operator_sandwich`:
   off-shell disjoint `m`-chain shell `L²` bound and square-root-free two-sided `L²` operator
   sandwich, with corollaries `[3/5, 5/3]` (`p = 3`), `≥ 7p/27 ≥ 35/27` (`p ≥ 5`), and
   `statMartingaleDiff_pge5_l2_exp_lower`.
2. `doobStatMarkovOp_pi_measure_preserving` and `doobStatMarkovOp_l2_contraction`:
   exact `π`-measure-preservation (handling dead-coset zeros `h_B(r) = 0`) and `L²(π)` contraction.
3. `stat_kl_increment_eq_pi_fiber_kl`, `stat_kl_increment_ge_fiberMin_sq`, and
   `statHaarKL_monotone`: exact KL telescoping identity and quadratic `fiberMin` lower bound.
-/

namespace CollatzAnalytic.KrasikovOperatorL2SandwichBase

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
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore

/-! ## 1. Off-Shell Disjoint `m`-Chain & Square-Root-Free `L²` Operator Sandwich -/

private lemma mul2PowP_cast_modEq {p k j r : ℕ} :
    (mul2PowP p k j r : ℤ) ≡ (2 : ℤ) ^ j * (r : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  unfold mul2PowP; exact_mod_cast Nat.mod_modEq (2 ^ j * r) (p ^ k)

private lemma mul2PowP_oddChild_modEq_p {p k j w : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) :
    (mul2PowP p k (j + 1) (oddChildModP p c k w) : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)] := by
  have hdvd : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have h1 := (mul2PowP_cast_modEq (p := p) (k := k) (j := j + 1) (r := oddChildModP p c k w)).of_dvd hdvd
  have h2 := (two_mul_oddChildModP_modEq_bm (p := p) (k := k) (u := w) (c := c) hp hp_odd).of_dvd hdvd
  have h3 : (p : ℤ) * (w : ℤ) + c ≡ c [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-(w : ℤ), by ring⟩
  have h4 := (h2.trans h3).mul_left ((2 : ℤ) ^ j)
  rw [show (2 : ℤ) ^ (j + 1) * (oddChildModP p c k w : ℤ) =
      (2 : ℤ) ^ j * ((2 : ℤ) * (oddChildModP p c k w : ℤ)) by ring] at h1
  exact h1.trans h4

private lemma two_mul_shell_modEq_p {p k s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hs : s ∈ oddChildLevel2Shell p c (k - 1)) :
    (2 : ℤ) * (s : ℤ) ≡ c [ZMOD (p : ℤ)] := by
  have hmem := (Finset.mem_filter.mp hs).2.1
  have h2k : (2 : ℤ) * (((p ^ 1 + 1) / 2 : ℕ) : ℤ) = ((p ^ 1 : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 1)
  have hhalf : (halfCMod p c 1 : ℤ) = (c * (((p ^ 1 + 1) / 2 : ℕ) : ℤ)) % (p : ℤ) := by
    unfold halfCMod
    have hpos : (0 : ℤ) < ((p ^ 1 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 1
    simpa [pow_one] using Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hlt : halfCMod p c 1 < p := by
    have hltz : (halfCMod p c 1 : ℤ) < (p : ℤ) := by
      rw [hhalf]; exact Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
    exact_mod_cast hltz
  have hs1 : (s : ℤ) ≡ (halfCMod p c 1 : ℤ) [ZMOD (p : ℤ)] := by
    have : s % p = halfCMod p c 1 % p := by rw [hmem, Nat.mod_eq_of_lt hlt]
    exact_mod_cast this
  have hh1 : (halfCMod p c 1 : ℤ) ≡ c * (((p ^ 1 + 1) / 2 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    rw [hhalf]; exact Int.mod_modEq _ _
  have h2 := (hs1.trans hh1).mul_left 2
  rw [show (2 : ℤ) * (c * (((p ^ 1 + 1) / 2 : ℕ) : ℤ)) = c * ((p ^ 1 : ℕ) : ℤ) + c by
        linear_combination c * h2k, pow_one] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)

private lemma mul2PowP_oddChild_not_mem_shell {p k j w : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k)
    (hj_ord : (2 ^ (j + 1)) % p ≠ 1) :
    mul2PowP p k (j + 1) (oddChildModP p c k w) ∉ oddChildLevel2Shell p c (k - 1) := by
  intro hs
  have h1 := mul2PowP_oddChild_modEq_p (p := p) (k := k) (j := j) (w := w) (c := c) hp hp_odd hk
  have h2 := two_mul_shell_modEq_p hp hp_odd hs
  have h3 : (2 : ℤ) ^ (j + 1) * c ≡ c [ZMOD (p : ℤ)] := by
    have := (h1.mul_left 2).symm.trans h2
    rwa [show (2 : ℤ) * ((2 : ℤ) ^ j * c) = (2 : ℤ) ^ (j + 1) * c by ring] at this
  have hcop : IsCoprime (p : ℤ) c :=
    Int.isCoprime_iff_nat_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h => hc (Int.natCast_dvd.mpr h))
  rcases Int.modEq_iff_dvd.mp h3 with ⟨q, hq⟩
  have hdvd : (p : ℤ) ∣ (1 - (2 : ℤ) ^ (j + 1)) := hcop.dvd_of_dvd_mul_right ⟨q, by linarith⟩
  have hmod : (2 ^ (j + 1)) % p = 1 % p :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  rw [Nat.mod_eq_of_lt (show 1 < p by have := hp.two_le; omega)] at hmod
  exact hj_ord hmod

private lemma mul2PowP_injOn_coprimeModP {p k j : ℕ}
    (hp_odd : p % 2 = 1) :
    Set.InjOn (mul2PowP p k j) (coprimeModP p k : Set ℕ) := by
  intro a ha b hb hab
  unfold mul2PowP at hab
  have hmod : (2 ^ j * a) ≡ (2 ^ j * b) [MOD p ^ k] := hab
  have hcop : Nat.Coprime (2 ^ j) (p ^ k) := (coprime_two_pow_p hp_odd).pow_left j
  have hcancel := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  exact hcancel.eq_of_lt_of_lt (coprimeModP_mem_iff.mp ha).1 (coprimeModP_mem_iff.mp hb).1

private lemma klCycleSum_div_lam_mul2_pow_eq {p k m w : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 2 ≤ k) (hα : 0 < α)
    (hord : ∀ j, 1 ≤ j → j < m → (2 ^ j) % p ≠ 1) :
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    ∀ j, j < m →
      g (mul2PowP p k (j + 1) (oddChildModP p c k w)) =
        (2 : ℝ) ^ ((j : ℝ) * α) * g (mul2PowP p k 1 (oddChildModP p c k w)) := by
  intro g j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hjm
      have hmem : mul2PowP p k (j + 1) (oddChildModP p c k w) ∈ coprimeModP p k :=
        mul2PowP_mem hp hp_odd (by omega) (oddChildModP_mem hp hp_odd hc hk)
      have hoff := mul2PowP_oddChild_not_mem_shell (w := w) hp hp_odd hc hk (hord (j + 1) (by omega) hjm)
      have hrec := klCycleSum_two_map_recurrence (c := c) (f := f) hp hp_odd (by omega : 1 ≤ k) hα hmem
      have hdu := dualCP_eq_zero_of_not_mem_shell (c := c) (v := f) hp hp_odd hc (B := k - 1) (by omega) hoff
      rw [show k - 1 + 1 = k by omega] at hdu
      rw [hdu, mul_zero, add_zero] at hrec
      have hstep : g (mul2PowP p k (j + 1) (oddChildModP p c k w)) =
          (2 : ℝ) ^ (-α) * g (mul2PowP p k (j + 2) (oddChildModP p c k w)) := by
        dsimp only [g]; rw [hrec, mul_div_assoc]
        congr 2; unfold mul2PowP
        rw [Nat.mul_mod_mod, show 2 ^ 1 * (2 ^ (j + 1) * oddChildModP p c k w) =
            2 ^ (j + 2) * oddChildModP p c k w by ring]
      have hinv := congrArg (fun x => (2 : ℝ) ^ α * x) hstep
      have hcancel : (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * g (mul2PowP p k (j + 2) (oddChildModP p c k w))) =
          g (mul2PowP p k (j + 2) (oddChildModP p c k w)) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hcancel] at hinv
      rw [← hinv, ih (by omega), ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; push_cast; ring

/-- **Theorem 1 (`klCycleSum_two_shell_l2_le`):**
Disjoint `m`-chain geometric upper bound on the shell `L²` energy across all odd primes `p ≥ 3`. -/
theorem klCycleSum_two_shell_l2_le {p k m : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hα : 0 < α)
    (hord : ∀ j, 1 ≤ j → j < m → (2 ^ j) % p ≠ 1) :
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    (∑ w ∈ coprimeModP p (k - 1), (g (mul2PowP p k 1 (oddChildModP p c k w))) ^ 2) /
        ((coprimeModP p (k - 1)).card : ℝ) ≤
      ((p : ℝ) * ((2 : ℝ) ^ (2 * α) - 1) / ((2 : ℝ) ^ (2 * (m : ℝ) * α) - 1)) *
        ((∑ r ∈ coprimeModP p k, (g r) ^ 2) / ((coprimeModP p k).card : ℝ)) := by
  intro g
  let T : ℕ → Finset ℕ := fun j =>
    (coprimeModP p (k - 1)).image (fun w => mul2PowP p k (j + 1) (oddChildModP p c k w))
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) T := by
    intro i hi j hj hij
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_left]; intro r hri hrj
    rcases Finset.mem_image.mp hri with ⟨wi, _, rfl⟩
    rcases Finset.mem_image.mp hrj with ⟨wj, _, heq⟩
    have hm1 := mul2PowP_oddChild_modEq_p (p := p) (k := k) (j := i) (w := wi) (c := c) hp hp_odd hk
    have hm2 := mul2PowP_oddChild_modEq_p (p := p) (k := k) (j := j) (w := wj) (c := c) hp hp_odd hk
    rw [heq] at hm2
    have hcop_c : IsCoprime (p : ℤ) c :=
      Int.isCoprime_iff_nat_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h => hc (Int.natCast_dvd.mpr h))
    have hdiff : ∀ a b : ℕ, a < b → b < m → (2 : ℤ) ^ a * c ≡ (2 : ℤ) ^ b * c [ZMOD (p : ℤ)] → False := by
      intro a b hab hbm hcon
      rcases Int.modEq_iff_dvd.mp hcon with ⟨q, hq⟩
      have hd1 : (p : ℤ) ∣ ((2 : ℤ) ^ a * (c * ((2 : ℤ) ^ (b - a) - 1))) := by
        refine ⟨q, ?_⟩
        have hba : (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_cancel' hab.le]
        rw [hba] at hq; linarith
      have hcop_2a : IsCoprime (p : ℤ) ((2 : ℤ) ^ a) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa [pow_one] using ((coprime_two_pow_p (p := p) (k := 1) hp_odd).pow_left a).symm)
      have hd2 := hcop_2a.dvd_of_dvd_mul_left hd1
      have hd3 := hcop_c.dvd_of_dvd_mul_left hd2
      have hmod : (2 ^ (b - a)) % p = 1 % p :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
          rcases hd3 with ⟨t, ht⟩; exact ⟨-t, by push_cast; linarith⟩))
      rw [Nat.mod_eq_of_lt (show 1 < p by have := hp.two_le; omega)] at hmod
      exact hord (b - a) (by omega) (by omega) hmod
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdiff i j hlt (Finset.mem_range.mp hj) (hm1.symm.trans hm2)
    · exact hdiff j i hgt (Finset.mem_range.mp hi) (hm2.symm.trans hm1)
  have hsub : (Finset.range m).biUnion T ⊆ coprimeModP p k := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨j, _, hjr⟩
    rcases Finset.mem_image.mp hjr with ⟨w, _, rfl⟩
    exact mul2PowP_mem hp hp_odd (by omega) (oddChildModP_mem hp hp_odd hc hk)
  have hsum_le : ∑ j ∈ Finset.range m, ∑ r ∈ T j, (g r) ^ 2 ≤
      ∑ r ∈ coprimeModP p k, (g r) ^ 2 := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hterm : ∀ j ∈ Finset.range m,
      ∑ r ∈ T j, (g r) ^ 2 = ((2 : ℝ) ^ (2 * α)) ^ j *
        ∑ w ∈ coprimeModP p (k - 1), (g (mul2PowP p k 1 (oddChildModP p c k w))) ^ 2 := by
    intro j hj
    have hinj : Set.InjOn (fun w => mul2PowP p k (j + 1) (oddChildModP p c k w))
        (coprimeModP p (k - 1) : Set ℕ) := by
      intro a ha b hb hab
      have h1 := mul2PowP_injOn_coprimeModP hp_odd
        (oddChildModP_mem hp hp_odd hc hk) (oddChildModP_mem hp hp_odd hc hk) hab
      have hodd := oddChildModP_injOn (p := p) (k := k - 1) (c := c) hp hp_odd (by omega)
      rw [show k - 1 + 1 = k by omega] at hodd
      exact hodd ha hb h1
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have heq := klCycleSum_div_lam_mul2_pow_eq (c := c) (f := f) (w := w) hp hp_odd hc hk hα hord j (Finset.mem_range.mp hj)
    dsimp only [g] at heq ⊢
    rw [heq, mul_pow]
    congr 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (2 * α)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hgeom : ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * α)) ^ j =
      ((2 : ℝ) ^ (2 * (m : ℝ) * α) - 1) / ((2 : ℝ) ^ (2 * α) - 1) := by
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.one_lt_rpow (by norm_num) (by linarith)
    rw [geom_sum_eq hgt1.ne', ← Real.rpow_natCast ((2 : ℝ) ^ (2 * α)) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hgeom] at hsum_le
  have hcard : ((coprimeModP p k).card : ℝ) = (p : ℝ) * ((coprimeModP p (k - 1)).card : ℝ) := by
    have h := coprimeModP_card_succ_eq hp (B := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (k - 1)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ k - 1)).card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hden1 : 0 < (2 : ℝ) ^ (2 * α) - 1 := by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 2 * α)]
  have hdenm : 0 < (2 : ℝ) ^ (2 * (m : ℝ) * α) - 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < 2 * (m : ℝ) * α)]
  rw [hcard]
  field_simp [hden1.ne', hdenm.ne', hcard_pos.ne', hp_pos.ne'] at hsum_le ⊢
  nlinarith [hsum_le]

/-- **Theorem 2 (`klCycleSum_l2_operator_sandwich`):**
Square-root-free two-sided `L²` operator sandwich across all odd primes `p ≥ 3`, `p ∤ c`,
`k ≥ 2`, `α > 0`, and signed functions `f : ℕ → ℝ`. -/
theorem klCycleSum_l2_operator_sandwich {p k m : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hα : 0 < α)
    (hord : ∀ j, 1 ≤ j → j < m → (2 ^ j) % p ≠ 1) :
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    let Ef := (∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) / ((coprimeModP p (k - 1)).card : ℝ)
    let Eg := (∑ r ∈ coprimeModP p k, (g r) ^ 2) / ((coprimeModP p k).card : ℝ)
    let cP := (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))
    let u := (2 : ℝ) ^ ((m : ℝ) * α)
    cP * ((u - 1) / (u + 1)) * Ef ≤ Eg ∧ Eg ≤ cP * ((u + 1) / (u - 1)) * Ef := by
  intro g Ef Eg cP u
  have hl2 := klCycleSum_l2_two_map_energy_identity (c := c) (f := f) hp hp_odd hc hk hα
  have hsh := klCycleSum_two_shell_l2_le (c := c) (f := f) hp hp_odd hc hk hm hα hord
  set Es := (∑ w ∈ coprimeModP p (k - 1), (g (mul2PowP p k 1 (oddChildModP p c k w))) ^ 2) /
      ((coprimeModP p (k - 1)).card : ℝ)
  set X := (∑ w ∈ coprimeModP p (k - 1), g (mul2PowP p k 1 (oddChildModP p c k w)) * f w) /
      ((coprimeModP p (k - 1)).card : ℝ)
  set cX := 2 * (2 : ℝ) ^ (-α) / (1 + (2 : ℝ) ^ (-α))
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (k - 1)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ k - 1)).card_pos
  have hcs : X ^ 2 ≤ Es * Ef := by
    dsimp only [X, Es, Ef]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p (k - 1))
        (fun w => g (mul2PowP p k 1 (oddChildModP p c k w))) f) (sq_nonneg _)
  have hEf_nn : 0 ≤ Ef := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcard_pos.le
  have hEg_nn : 0 ≤ Eg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hu_gt1 : 1 < u := Real.one_lt_rpow (by norm_num) (by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity)
  have h2a_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hcP_pos : 0 < cP := mul_pos (by exact_mod_cast hp.pos) (div_pos (by linarith) (by linarith))
  have hcoeff_id : cX ^ 2 * ((p : ℝ) * ((2 : ℝ) ^ (2 * α) - 1) / ((2 : ℝ) ^ (2 * (m : ℝ) * α) - 1)) =
      4 * cP / (u ^ 2 - 1) := by
    have h2_2a : (2 : ℝ) ^ (2 * α) = ((2 : ℝ) ^ α) ^ 2 := by
      rw [show 2 * α = α * (2 : ℕ) by push_cast; ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hu_sq : (2 : ℝ) ^ (2 * (m : ℝ) * α) = u ^ 2 := by
      dsimp only [u]
      rw [show 2 * (m : ℝ) * α = (m : ℝ) * α * (2 : ℕ) by push_cast; ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    dsimp only [cX, cP]
    rw [h2_2a, hu_sq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (2 : ℝ) ^ α + 1 ≠ 0 := by linarith
    have h2 : 1 + ((2 : ℝ) ^ α)⁻¹ ≠ 0 := by positivity
    have h3 : u ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h2a_pos.ne', h1, h2, h3]; ring_nf
  have hdisc : (Eg - cP * Ef) ^ 2 ≤ (4 * cP / (u ^ 2 - 1)) * Eg * Ef := by
    have hsub : Eg - cP * Ef = cX * X := by dsimp only [Eg, Ef, cP, cX, X] at hl2 ⊢; linarith [hl2]
    rw [hsub, mul_pow]
    calc cX ^ 2 * X ^ 2
        ≤ cX ^ 2 * (Es * Ef) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ cX ^ 2 * ((((p : ℝ) * ((2 : ℝ) ^ (2 * α) - 1) / ((2 : ℝ) ^ (2 * (m : ℝ) * α) - 1)) * Eg) * Ef) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsh hEf_nn) (sq_nonneg _)
      _ = (4 * cP / (u ^ 2 - 1)) * Eg * Ef := by rw [← hcoeff_id]; ring
  have hfac : (Eg - cP * ((u - 1) / (u + 1)) * Ef) * (Eg - cP * ((u + 1) / (u - 1)) * Ef) ≤ 0 := by
    have hup : u + 1 ≠ 0 := by linarith
    have hum : u - 1 ≠ 0 := by linarith
    have heq : (Eg - cP * ((u - 1) / (u + 1)) * Ef) * (Eg - cP * ((u + 1) / (u - 1)) * Ef) =
        (Eg - cP * Ef) ^ 2 - (4 * cP / (u ^ 2 - 1)) * Eg * Ef := by
      field_simp [hup, hum, (show u ^ 2 - 1 ≠ 0 by nlinarith)]
      ring_nf
    linarith [hdisc, heq]
  have hord_bd : cP * ((u - 1) / (u + 1)) * Ef ≤ cP * ((u + 1) / (u - 1)) * Ef := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hcP_pos.le) hEf_nn
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Corollary 2a (`klCycleSum_p3_alpha1_l2_sandwich`):** `[3/5, 5/3]` for `p = 3, α = 1`. -/
theorem klCycleSum_p3_alpha1_l2_sandwich {k : ℕ} {c : ℤ} {f : ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hk : 2 ≤ k) :
    let g := fun r => klCycleSum 3 c k 1 f r / kirchhoffLamP 3 1
    let Ef := (∑ w ∈ coprimeModP 3 (k - 1), (f w) ^ 2) / ((coprimeModP 3 (k - 1)).card : ℝ)
    let Eg := (∑ r ∈ coprimeModP 3 k, (g r) ^ 2) / ((coprimeModP 3 k).card : ℝ)
    (3 / 5 : ℝ) * Ef ≤ Eg ∧ Eg ≤ (5 / 3 : ℝ) * Ef := by
  have h := klCycleSum_l2_operator_sandwich (p := 3) (m := 2) (c := c) (α := 1) (f := f)
    (by norm_num) (by norm_num) hc hk (by norm_num) (by norm_num)
    (fun j hj1 hj2 => by have : j = 1 := by omega
                         rw [this]; norm_num)
  norm_num at h ⊢; exact h

/-- **Corollary 2b (`klCycleSum_pge5_alpha1_signed_l2_expansion`):**
For every prime `p ≥ 5`, `α = 1`, and ANY signed `f : ℕ → ℝ`, `E[g²] ≥ (7p / 27) E[f²] ≥ (35 / 27) E[f²]`. -/
theorem klCycleSum_pge5_alpha1_signed_l2_expansion {p k : ℕ} {c : ℤ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) :
    let g := fun r => klCycleSum p c k 1 f r / kirchhoffLamP p 1
    let Ef := (∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) / ((coprimeModP p (k - 1)).card : ℝ)
    let Eg := (∑ r ∈ coprimeModP p k, (g r) ^ 2) / ((coprimeModP p k).card : ℝ)
    ((7 * (p : ℝ)) / 27) * Ef ≤ Eg ∧ (35 / 27 : ℝ) * Ef ≤ Eg := by
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h2 | ho <;> [omega; exact ho]
  have h := klCycleSum_l2_operator_sandwich (p := p) (m := 3) (c := c) (α := 1) (f := f)
    hp hp_odd hc hk (by norm_num) (by norm_num) (fun j hj1 hj3 => by
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 1 < p)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 2 < p)]; omega)
  have hlo : (p : ℝ) * (((2 : ℝ) ^ (1 : ℝ) - 1) / ((2 : ℝ) ^ (1 : ℝ) + 1)) *
      (((2 : ℝ) ^ (((3 : ℕ) : ℝ) * 1) - 1) / ((2 : ℝ) ^ (((3 : ℕ) : ℝ) * 1) + 1)) =
      (7 * (p : ℝ)) / 27 := by norm_num; ring
  have hEf_nn : 0 ≤ (∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) / ((coprimeModP p (k - 1)).card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have h1 : ((7 * (p : ℝ)) / 27) * ((∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) /
      ((coprimeModP p (k - 1)).card : ℝ)) ≤ _ := hlo ▸ h.1
  refine ⟨h1, le_trans (mul_le_mul_of_nonneg_right ?_ hEf_nn) h1⟩
  have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  linarith

/-- **Corollary 2c (`statMartingaleDiff_pge5_l2_exp_lower`):**
Unconditional geometric `L²` blow-up of martingale increments for every prime `p ≥ 5` at `α = 1`. -/
theorem statMartingaleDiff_pge5_l2_exp_lower {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hc : ¬ ((p : ℤ) ∣ c)) :
    ∀ M : ℕ, (((p : ℝ) - 3) / 3) * ((7 * (p : ℝ)) / 27) ^ M ≤
      (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M r) ^ 2) /
        ((coprimeModP p (M + 2)).card : ℝ)
  | 0 => by
      have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h2 | ho <;> [omega; exact ho]
      have hpy := statSyracuseDensity_l2_pythagoras (p := p) (M := 0) (c := c) (α := 1)
        hp hp_odd hc (by norm_num)
      have hl2 := klCycleSum_l2_two_map_energy_identity (p := p) (k := 2) (c := c) (α := 1)
        (f := statSyracuseDensity p c 1 0) hp hp_odd hc (by norm_num) (by norm_num)
      have hfun : (fun r => klCycleSum p c 2 1 (statSyracuseDensity p c 1 0) r / kirchhoffLamP p 1) =
          statSyracuseDensity p c 1 1 := by funext r; exact (statSyracuseDensity_succ (M := 0)).symm
      rw [hfun] at hl2
      have hcross_nn : 0 ≤ (2 * (2 : ℝ) ^ (-(1 : ℝ)) / (1 + (2 : ℝ) ^ (-(1 : ℝ)))) *
          ((∑ w ∈ coprimeModP p 1,
            statSyracuseDensity p c 1 1 (mul2PowP p 2 1 (oddChildModP p c 2 w)) *
            statSyracuseDensity p c 1 0 w) / ((coprimeModP p 1).card : ℝ)) := by
        refine mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun w hw => ?_) (by positivity))
        have hr_mem := mul2PowP_mem (j := 1) hp hp_odd (by norm_num : 1 ≤ 2)
          (oddChildModP_mem (r₀ := w) hp hp_odd hc (by norm_num : 2 ≤ 2))
        exact mul_nonneg (statSyracuseDensity_nonneg_on hp (by norm_num) hr_mem)
          (statSyracuseDensity_nonneg_on hp (by norm_num) hw)
      have hcP : (p : ℝ) * (((2 : ℝ) ^ (1 : ℝ) - 1) / ((2 : ℝ) ^ (1 : ℝ) + 1)) = (p : ℝ) / 3 := by
        rw [Real.rpow_one]; ring
      have hcs0 : 1 ≤ (∑ u ∈ coprimeModP p 1, (statSyracuseDensity p c 1 0 u) ^ 2) /
          ((coprimeModP p 1).card : ℝ) := by
        have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc (by norm_num : (0 : ℝ) < 1) (M := 0)
        have hcpos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by
          exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p 1)
          (fun u => statSyracuseDensity p c 1 0 u) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
        rw [show ∑ u ∈ coprimeModP p 1, statSyracuseDensity p c 1 0 u = ((coprimeModP p 1).card : ℝ) from by
          simpa using havg] at hcs
        rw [le_div_iff₀ hcpos]; nlinarith
      have h5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      simp only [pow_zero, mul_one, Nat.zero_add] at hpy hl2 hcross_nn ⊢
      rw [show (2 : ℕ) - 1 = 1 by rfl] at hl2
      rw [hcP] at hl2
      nlinarith [hpy, hl2, hcross_nn, hcs0]
  | M + 1 => by
      have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h2 | ho <;> [omega; exact ho]
      have ih := statMartingaleDiff_pge5_l2_exp_lower hp hp5 hc M
      have hexp := (klCycleSum_pge5_alpha1_signed_l2_expansion (k := M + 3) (c := c)
        (f := statMartingaleDiff p c 1 M) hp hp5 hc (by omega)).1
      have hcongr : ∑ r ∈ coprimeModP p (M + 3), (statMartingaleDiff p c 1 (M + 1) r) ^ 2 =
          ∑ r ∈ coprimeModP p (M + 3),
            (klCycleSum p c (M + 3) 1 (statMartingaleDiff p c 1 M) r / kirchhoffLamP p 1) ^ 2 :=
        Finset.sum_congr rfl fun r hr => by
          rw [statSyracuseDensity_diff_lift_eq (M := M + 1) hp hp_odd hc (by omega) (by norm_num)
            (by simpa [show 2 + (M + 1) = M + 3 by omega] using hr),
            show 2 + (M + 1) = M + 3 by omega, Nat.add_sub_cancel]
      rw [show M + 1 + 2 = M + 3 by omega, hcongr, pow_succ]
      calc (((p : ℝ) - 3) / 3) * (((7 * (p : ℝ)) / 27) ^ M * ((7 * (p : ℝ)) / 27))
          = ((7 * (p : ℝ)) / 27) * ((((p : ℝ) - 3) / 3) * ((7 * (p : ℝ)) / 27) ^ M) := by ring
        _ ≤ ((7 * (p : ℝ)) / 27) *
              ((∑ w ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M w) ^ 2) /
                ((coprimeModP p (M + 2)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ _ := by simpa [show M + 3 - 1 = M + 2 by omega] using hexp

/-! ## 2. Doob Measure-Preservation & `L²(π)` Contraction -/

/-- Expectation against the stationary martingale measure `π_M = h_M^{stat} dHaar`. -/
def statPiMean (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ u ∈ coprimeModP p (1 + M), statSyracuseDensity p c α M u * f u) /
    ((coprimeModP p (1 + M)).card : ℝ)

/-- Exact KL divergence `D_KL(π_M || Haar)` of the stationary martingale density. -/
def statHaarKL (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) : ℝ :=
  (∑ r ∈ coprimeModP p (1 + M),
    statSyracuseDensity p c α M r * Real.log (statSyracuseDensity p c α M r)) /
    ((coprimeModP p (1 + M)).card : ℝ)

private lemma klCycleSum_mul_zero_of_zero {p k r : ℕ} {c : ℤ} {α : ℝ} {h f : ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α)
    (hh_nn : ∀ w ∈ coprimeModP p (k - 1), 0 ≤ h w)
    (hz : klCycleSum p c k α h r = 0) :
    klCycleSum p c k α (fun w => f w * h w) r = 0 := by
  rw [klCycleSum_eq_sum_klMatrixCoeff] at hz ⊢
  have hterm0 : ∀ w ∈ coprimeModP p (k - 1), klMatrixCoeff p c k α r w * h w = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
      mul_nonneg (klMatrixCoeff_nonneg hp hα r w) (hh_nn w hw)).mp hz
  refine Finset.sum_eq_zero fun w hw => ?_
  calc klMatrixCoeff p c k α r w * (f w * h w)
      = f w * (klMatrixCoeff p c k α r w * h w) := by ring
    _ = 0 := by rw [hterm0 w hw, mul_zero]

private lemma stat_h_mul_doob_eq {p B r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) :
    statSyracuseDensity p c α B r * doobStatMarkovOp p c B α f r =
      klCycleSum p c (B + 1) α (fun w => f w * statSyracuseDensity p c α (B - 1) w) r /
        kirchhoffLamP p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobStatMarkovOp
  by_cases hz : statSyracuseDensity p c α B r = 0
  · rw [hz, zero_mul]
    have hkl0 : klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) r = 0 := by
      have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
      rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega, hz] at hs
      exact (div_eq_zero_iff.mp hs.symm).resolve_right hlam_pos.ne'
    have h0 := klCycleSum_mul_zero_of_zero (f := f) hp hα
      (fun w hw => statSyracuseDensity_nonneg_on hp hα (by simpa [show 1 + (B - 1) = B by omega] using hw)) hkl0
    rw [h0, zero_div]
  · field_simp [hlam_pos.ne', hz]

/-- **Theorem 3a (`doobStatMarkovOp_pi_measure_preserving`):**
Exact `π`-measure-preservation across all odd primes `p ≥ 3` (incl. dead-coset `p = 7`). -/
theorem doobStatMarkovOp_pi_measure_preserving {p B : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    statPiMean p c α B (doobStatMarkovOp p c B α f) = statPiMean p c α (B - 1) f := by
  unfold statPiMean
  rw [show 1 + B = B + 1 by omega, show 1 + (B - 1) = B by omega]
  have hcongr : ∑ r ∈ coprimeModP p (B + 1), statSyracuseDensity p c α B r * doobStatMarkovOp p c B α f r =
      (∑ r ∈ coprimeModP p (B + 1),
        klCycleSum p c (B + 1) α (fun w => f w * statSyracuseDensity p c α (B - 1) w) r) /
        kirchhoffLamP p α := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => stat_h_mul_doob_eq hp hB hα
  rw [hcongr, klCycleSum_sum_eq_mul_lam hp hp_odd hc hB hα]
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcard := coprimeModP_card_succ_eq hp hB
  rw [hcard]
  field_simp [hlam_pos.ne', hp_pos.ne']
  congr 1; refine Finset.sum_congr rfl fun w _ => by ring

/-- **Theorem 3b (`doobStatMarkovOp_l2_contraction`):**
Exact `L²(π)` contraction of the stationary Doob operator (handles dead-coset zeros cleanly). -/
theorem doobStatMarkovOp_l2_contraction {p B : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    statPiMean p c α B (fun r => (doobStatMarkovOp p c B α f r) ^ 2) ≤
      statPiMean p c α (B - 1) (fun u => (f u) ^ 2) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hpt : ∀ r ∈ coprimeModP p (B + 1),
      statSyracuseDensity p c α B r * (doobStatMarkovOp p c B α f r) ^ 2 ≤
        klCycleSum p c (B + 1) α (fun w => (f w) ^ 2 * statSyracuseDensity p c α (B - 1) w) r /
          kirchhoffLamP p α := by
    intro r hr
    by_cases hz : statSyracuseDensity p c α B r = 0
    · rw [hz, zero_mul]
      refine div_nonneg ?_ hlam_pos.le
      rw [klCycleSum_eq_sum_klMatrixCoeff]
      exact Finset.sum_nonneg fun w hw => mul_nonneg (klMatrixCoeff_nonneg hp hα r w)
        (mul_nonneg (sq_nonneg _)
          (statSyracuseDensity_nonneg_on hp hα (by simpa [show 1 + (B - 1) = B by omega] using hw)))
    · have hpos : 0 < statSyracuseDensity p c α B r :=
        lt_of_le_of_ne (statSyracuseDensity_nonneg_on hp hα (by simpa [add_comm] using hr)) (Ne.symm hz)
      have hkl_eq : klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) r =
          kirchhoffLamP p α * statSyracuseDensity p c α B r := by
        have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
        rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hs
        field_simp [hlam_pos.ne'] at hs ⊢; linarith
      have hcs : (klCycleSum p c (B + 1) α (fun w => f w * statSyracuseDensity p c α (B - 1) w) r) ^ 2 ≤
          klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) r *
            klCycleSum p c (B + 1) α (fun w => (f w) ^ 2 * statSyracuseDensity p c α (B - 1) w) r := by
        simp_rw [klCycleSum_eq_sum_klMatrixCoeff]
        have h := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p (B + 1 - 1))
          (fun w => Real.sqrt (klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w))
          (fun w => Real.sqrt (klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w) * f w)
        have hl : ∑ w ∈ coprimeModP p (B + 1 - 1),
            Real.sqrt (klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w) *
              (Real.sqrt (klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w) * f w) =
            ∑ w ∈ coprimeModP p (B + 1 - 1),
              klMatrixCoeff p c (B + 1) α r w * (f w * statSyracuseDensity p c α (B - 1) w) :=
          Finset.sum_congr rfl fun w hw => by
            have hw' : w ∈ coprimeModP p (1 + (B - 1)) := by
              rw [show 1 + (B - 1) = B by omega]; simpa [show B + 1 - 1 = B by omega] using hw
            have hnn := mul_nonneg (klMatrixCoeff_nonneg (p := p) (c := c) (k := B + 1) (α := α) hp hα r w)
              (statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα hw')
            rw [← mul_assoc, Real.mul_self_sqrt hnn]; ring
        have hr1 : ∑ w ∈ coprimeModP p (B + 1 - 1),
            (Real.sqrt (klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w)) ^ 2 =
            ∑ w ∈ coprimeModP p (B + 1 - 1),
              klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w :=
          Finset.sum_congr rfl fun w hw => by
            have hw' : w ∈ coprimeModP p (1 + (B - 1)) := by
              rw [show 1 + (B - 1) = B by omega]; simpa [show B + 1 - 1 = B by omega] using hw
            exact Real.sq_sqrt (mul_nonneg (klMatrixCoeff_nonneg (p := p) (c := c) (k := B + 1) (α := α) hp hα r w)
              (statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα hw'))
        have hr2 : ∑ w ∈ coprimeModP p (B + 1 - 1),
            (Real.sqrt (klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w) * f w) ^ 2 =
            ∑ w ∈ coprimeModP p (B + 1 - 1),
              klMatrixCoeff p c (B + 1) α r w * ((f w) ^ 2 * statSyracuseDensity p c α (B - 1) w) :=
          Finset.sum_congr rfl fun w hw => by
            have hw' : w ∈ coprimeModP p (1 + (B - 1)) := by
              rw [show 1 + (B - 1) = B by omega]; simpa [show B + 1 - 1 = B by omega] using hw
            have hnn := mul_nonneg (klMatrixCoeff_nonneg (p := p) (c := c) (k := B + 1) (α := α) hp hα r w)
              (statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα hw')
            rw [mul_pow, Real.sq_sqrt hnn]; ring
        rwa [hl, hr1, hr2] at h
      rw [hkl_eq] at hcs
      unfold doobStatMarkovOp
      have hden_pos : 0 < kirchhoffLamP p α * statSyracuseDensity p c α B r := mul_pos hlam_pos hpos
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hden_pos) hlam_pos]
      nlinarith [hcs, hpos, hlam_pos]
  calc statPiMean p c α B (fun r => (doobStatMarkovOp p c B α f r) ^ 2)
      ≤ (∑ r ∈ coprimeModP p (B + 1),
          klCycleSum p c (B + 1) α (fun w => (f w) ^ 2 * statSyracuseDensity p c α (B - 1) w) r /
            kirchhoffLamP p α) / ((coprimeModP p (B + 1)).card : ℝ) := by
        unfold statPiMean; rw [show 1 + B = B + 1 by omega]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
    _ = statPiMean p c α (B - 1) (fun u => (f u) ^ 2) := by
        rw [← Finset.sum_div, klCycleSum_sum_eq_mul_lam hp hp_odd hc hB hα]
        unfold statPiMean
        rw [show 1 + (B - 1) = B by omega, coprimeModP_card_succ_eq hp hB]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        field_simp [hlam_pos.ne', hp_pos.ne']
        congr 1; refine Finset.sum_congr rfl fun w _ => by ring

/-! ## 3. Exact Martingale KL Increment & Quadratic `fiberMin` Bound -/

lemma mul_log_sub_add_one_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * Real.log x - x + 1 := by
  by_cases h0 : x = 0
  · subst h0; norm_num
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at hmul
    linarith

lemma mul_log_sub_add_one_ge_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ 2 / 2 ≤ x * Real.log x - x + 1 := by
  by_cases h0 : x = 0
  · subst h0; norm_num
  · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    let g : ℝ → ℝ := fun t => t * Real.log t - t + 1 - (1 - t) ^ 2 / 2
    have hcont : ContinuousOn g (Set.Icc x 1) := fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le hpos ht.1
      exact (((continuousAt_id.mul (Real.continuousAt_log ht_pos.ne')).sub continuousAt_id).add
        continuousAt_const |>.sub (((continuousAt_const.sub continuousAt_id).pow 2).div_const 2)).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x 1, HasDerivAt g (Real.log t + 1 - t) t := fun t ht => by
      have ht_pos : 0 < t := lt_trans hpos ht.1
      have h1 := ((Real.hasDerivAt_mul_log ht_pos.ne').sub (hasDerivAt_id t)).add (hasDerivAt_const t (1 : ℝ))
      have h2 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).div_const 2
      have hd := h1.sub h2
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp [g])).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; ring
    have hanti : AntitoneOn g (Set.Icc x 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc x 1) hcont
        (fun t ht => (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Ioo x 1 := by simpa [interior_Icc] using ht
          rw [(hderiv t ht').deriv]
          linarith [Real.log_le_sub_one_of_pos (lt_trans hpos ht'.1)])
    have hle := hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    have hg1 : g 1 = 0 := by simp [g]
    dsimp only [g] at hle hg1; linarith

/-- **Theorem 4a (`stat_kl_increment_eq_pi_fiber_kl`):**
Exact martingale KL-divergence telescoping identity across all odd primes `p ≥ 3`. -/
theorem stat_kl_increment_eq_pi_fiber_kl {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    statHaarKL p c α B - statHaarKL p c α (B - 1) =
      statPiMean p c α (B - 1) (fun u =>
        (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
          statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcardB_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hsum_B : ∑ r ∈ coprimeModP p (B + 1),
        statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α B r) =
      (p : ℝ) * ∑ u ∈ coprimeModP p B,
        statSyracuseDensity p c α (B - 1) u * Real.log (statSyracuseDensity p c α (B - 1) u) +
      ∑ u ∈ coprimeModP p B,
        statSyracuseDensity p c α (B - 1) u *
          ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) := by
    rw [liftFiber_sum_eq hp hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hhu_nn := statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα
      (by rwa [show 1 + (B - 1) = B by omega])
    by_cases hz : statSyracuseDensity p c α (B - 1) u = 0
    · have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
        (by simpa [show 1 + (B - 1) = B by omega] using hu)
      rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega, hz] at hm
      have hr0 : ∀ r ∈ liftFiber p B u, statSyracuseDensity p c α B r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r hr =>
          statSyracuseDensity_nonneg_on hp hα (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)).mp
          (by have := congrArg (fun x => (p : ℝ) * x) hm; field_simp [hp_pos.ne'] at this; linarith)
      rw [hz, zero_mul, mul_zero, zero_mul, add_zero]
      have hsr : ∑ r ∈ liftFiber p B u,
          statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α B r) = 0 :=
        Finset.sum_eq_zero fun r hr => by rw [hr0 r hr, zero_mul]
      exact hsr
    · have hhu_pos : 0 < statSyracuseDensity p c α (B - 1) u := lt_of_le_of_ne hhu_nn (Ne.symm hz)
      have hterm : ∀ r ∈ liftFiber p B u,
          statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α B r) =
            statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α (B - 1) u) +
            statSyracuseDensity p c α (B - 1) u *
              (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r)) := fun r hr => by
        have hrm := (mem_liftFiber_iff.mp hr).2
        have hr_mem := (mem_liftFiber_iff.mp hr).1
        have hhr_nn := statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B) hp hα
          (by rwa [show 1 + B = B + 1 by omega])
        have hγ_def : statStepRatio p c α B 1 r =
            statSyracuseDensity p c α B r / statSyracuseDensity p c α (B - 1) u := by
          unfold statStepRatio; rw [show B + 1 - 1 = B by omega, hrm]
        by_cases hrz : statSyracuseDensity p c α B r = 0
        · rw [hγ_def, hrz, zero_mul, zero_mul, zero_add, zero_div, zero_mul, mul_zero]
        · have hhr_pos : 0 < statSyracuseDensity p c α B r := lt_of_le_of_ne hhr_nn (Ne.symm hrz)
          rw [hγ_def, Real.log_div hhr_pos.ne' hhu_pos.ne']
          field_simp [hhu_pos.ne']; ring
      have hmart : ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r =
          (p : ℝ) * statSyracuseDensity p c α (B - 1) u := by
        have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
          (by simpa [show 1 + (B - 1) = B by omega] using hu)
        rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
        field_simp [hp_pos.ne'] at hm ⊢; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmart, ← Finset.mul_sum]
      ring
  unfold statHaarKL statPiMean
  rw [show 1 + B = B + 1 by omega, show 1 + (B - 1) = B by omega, hsum_B, coprimeModP_card_succ_eq hp hB]
  have hpull : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
        ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
          statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r)) =
      (1 / (p : ℝ)) * ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
        ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [hpull]
  field_simp [hp_pos.ne', hcardB_pos.ne']; ring

/-- **Theorem 4b (`stat_kl_increment_ge_fiberMin_sq`):**
Quadratic `fiberMin` lower bound on every martingale KL increment. -/
theorem stat_kl_increment_ge_fiberMin_sq {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    0 ≤ (1 / (2 * (p : ℝ))) *
          statPiMean p c α (B - 1) (fun u => (1 - fiberMinStatStepRatio p c α B u) ^ 2) ∧
    (1 / (2 * (p : ℝ))) *
          statPiMean p c α (B - 1) (fun u => (1 - fiberMinStatStepRatio p c α B u) ^ 2) ≤
        statHaarKL p c α B - statHaarKL p c α (B - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  constructor
  · refine mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun u hu =>
      mul_nonneg (statSyracuseDensity_nonneg_on hp hα hu) (sq_nonneg _)) (by positivity))
  · rw [stat_kl_increment_eq_pi_fiber_kl hp hp_odd hc hB hα]
    unfold statPiMean
    rw [show 1 + (B - 1) = B by omega, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (by positivity)
    have hhu_nn := statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα
      (by rwa [show 1 + (B - 1) = B by omega])
    by_cases hz : statSyracuseDensity p c α (B - 1) u = 0
    · rw [hz]; simp
    · have hhu_pos : 0 < statSyracuseDensity p c α (B - 1) u := lt_of_le_of_ne hhu_nn (Ne.symm hz)
      have hfib_sum : ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r = (p : ℝ) := by
        have havg := statStepRatio_fiber_avg_eq_one hp hp_odd hc hB hα hu hhu_pos
        rw [one_div_mul_eq_div, div_eq_one_iff_eq hp_pos.ne'] at havg
        exact havg
      have hkl_rew : ∑ r ∈ liftFiber p B u,
            statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) =
          ∑ r ∈ liftFiber p B u,
            (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
              statStepRatio p c α B 1 r + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hfib_sum,
            Finset.sum_const, nsmul_eq_mul, mul_one, liftFiber_card_eq hp hB hu]; ring
      have hne_f := liftFiber_nonempty hp hB hu
      rcases Finset.exists_mem_eq_inf' hne_f (statStepRatio p c α B 1) with ⟨r₀, hr₀, hr₀_eq⟩
      have hfmin_eq : fiberMinStatStepRatio p c α B u = statStepRatio p c α B 1 r₀ := by
        rw [fiberMinStatStepRatio_eq_inf' hp hB hu, hr₀_eq]
      have hγ_nn : 0 ≤ statStepRatio p c α B 1 r₀ := by
        unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr₀).2]
        exact div_nonneg (statSyracuseDensity_nonneg_on hp hα
          (by simpa [add_comm] using (mem_liftFiber_iff.mp hr₀).1)) hhu_pos.le
      have hγ_le1 : statStepRatio p c α B 1 r₀ ≤ 1 := by
        rw [← hfmin_eq]; exact fiberMinStatStepRatio_le_one hp hp_odd hc hB hα hu hhu_pos
      have hsingle : (1 - fiberMinStatStepRatio p c α B u) ^ 2 / 2 ≤
          ∑ r ∈ liftFiber p B u,
            (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
              statStepRatio p c α B 1 r + 1) := by
        rw [hfmin_eq]
        exact (mul_log_sub_add_one_ge_half_sq hγ_nn hγ_le1).trans
          (Finset.single_le_sum (fun r hr => mul_log_sub_add_one_nonneg (by
            unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr).2]
            exact div_nonneg (statSyracuseDensity_nonneg_on hp hα
              (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)) hhu_pos.le)) hr₀)
      dsimp only; rw [hkl_rew]
      calc (1 / (2 * (p : ℝ))) * (statSyracuseDensity p c α (B - 1) u *
              (1 - fiberMinStatStepRatio p c α B u) ^ 2)
          = statSyracuseDensity p c α (B - 1) u *
              ((1 / (p : ℝ)) * ((1 - fiberMinStatStepRatio p c α B u) ^ 2 / 2)) := by ring
        _ ≤ statSyracuseDensity p c α (B - 1) u *
              ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
                (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
                  statStepRatio p c α B 1 r + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle (by positivity)) hhu_pos.le

lemma statHaarKL_monotone {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    statHaarKL p c α (B - 1) ≤ statHaarKL p c α B := by
  have h := stat_kl_increment_ge_fiberMin_sq hp hp_odd hc hB hα
  linarith

lemma statHaarKL_nonneg {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    0 ≤ statHaarKL p c α M := by
  have hsum : ∑ r ∈ coprimeModP p (1 + M),
        statSyracuseDensity p c α M r * Real.log (statSyracuseDensity p c α M r) =
      ∑ r ∈ coprimeModP p (1 + M),
        (statSyracuseDensity p c α M r * Real.log (statSyracuseDensity p c α M r) -
          statSyracuseDensity p c α M r + 1) := by
    have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := M)
    have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
    have hsum1 : ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p c α M r =
        ((coprimeModP p (1 + M)).card : ℝ) := havg
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1,
        Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  unfold statHaarKL; rw [hsum]
  exact div_nonneg (Finset.sum_nonneg fun r hr =>
    mul_log_sub_add_one_nonneg (statSyracuseDensity_nonneg_on hp hα hr)) (by positivity)

end

end CollatzAnalytic.KrasikovOperatorL2SandwichBase

-- APAF Bioinformatics | KrasikovOperatorL2SandwichBase.lean | Approved | 2026-12-25
