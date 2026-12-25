/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovFiniteLevelStrictGapBase

/-!
# Universal Haar Log-Ratio Conservation & TV-to-Defect Floor (`#656` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) exact laws for the child ratio
`R(u) = h(2 * oddChild(u)) / (p^α * v(u))` of `h = klCycleSum p c (B + 1) α v`:

1. `klCycleSum_pos_of_orderOf_eq_totient`: strict positivity of `h` on all of `C_{B+1}` when
   `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`.
2. `klCycleSum_haar_log_one_add_inv_ratio_eq_active`: unconditional telescoping law over the
   active union of `2`-cycles `S = {r ∈ C_{B+1} | 0 < h r}`, valid for **all** odd primes `p`
   (including dead-coset primes such as `p = 7`), giving exact equality
   `mean_{u ∈ C_B} log(1 + R(u)⁻¹) = (|S| / |C_B|) * α * log 2`.
3. `klCycleSum_haar_log_one_add_inv_ratio_eq` (`= p * α * log 2`, `v`- and `B`-independent) and
   `klCycleSum_haar_log_one_add_inv_ratio_le` (`≤ p * α * log 2` for every odd prime `p`).
4. `klCycleSum_haar_ratio_markov_tail`, `klCycleSum_haar_ratio_jensen_mean_lower`,
   `klCycleSum_haar_rpowDefectPhi_lower`, and `tv_non_singular_implies_rpowDefectPhi_floor`.
-/

namespace CollatzAnalytic.KrasikovHaarLogRatioConservationBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovFiniteLevelStrictGapBase

/-! ## 1. Definitions & Local Helpers -/

/-- Dimensionless child ratio `R(u) = h(2 * oddChild(u)) / (p^α * v(u))`. -/
def klChildRatio (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) /
    ((p : ℝ) ^ α * v u)

/-- Total variation distance `TV(σ, μ_Haar)` on a finite set `s`. -/
def finsetTVHaar (s : Finset ℕ) (σ : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ s, |σ u - ((s.card : ℝ))⁻¹|

private lemma mul2PowP_totient_loc {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) : mul2PowP p k (Nat.totient (p ^ k)) r = r := by
  have h := congrArg (mul2PowP p k (Nat.totient (p ^ k))) (div2PowP_totient hp hp_odd hr)
  rw [mul2PowP_div2PowP hp hp_odd hr] at h
  exact h.symm

private lemma mul2PowP_step_loc {p k j r : ℕ} :
    mul2PowP p k 1 (mul2PowP p k j r) = mul2PowP p k (j + 1) r := by
  unfold mul2PowP
  rw [pow_one, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ']

private lemma coprimeModP_card_eq_totient {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (coprimeModP p k).card = Nat.totient (p ^ k) := by
  rw [Nat.totient_eq_card_coprime]
  congr 1; ext u; simp only [coprimeModP_mem_iff, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  rw [Nat.coprime_pow_left_iff (by omega : 0 < k), hp.coprime_iff_not_dvd]
  exact ⟨fun hne hd => hne (Nat.mod_eq_zero_of_dvd hd), fun hnd hz => hnd (Nat.dvd_of_mod_eq_zero hz)⟩

private lemma coprimeModP_card_succ {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    (coprimeModP p (B + 1)).card = p * (coprimeModP p B).card := by
  rw [coprimeModP_card_eq_totient hp (by omega), coprimeModP_card_eq_totient hp hB,
      Nat.totient_prime_pow hp (by omega : 0 < B + 1),
      Nat.totient_prime_pow hp (by omega : 0 < B)]
  have hpow : p ^ (B + 1 - 1) = p * p ^ (B - 1) := by
    rw [show B + 1 - 1 = (B - 1) + 1 by omega, pow_succ']
  rw [hpow]; ring

private lemma dualCP_eq_of_mem_oddChild_haar {p k u : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p k) :
    dualCP p c (k + 1) g (oddChildModP p c (k + 1) u) = g u := by
  unfold dualCP
  rw [show k + 1 - 1 = k by omega, Finset.sum_eq_single u]
  · simp
  · intro u' hu' hne
    have hnc : oddChildModP p c (k + 1) u' ≠ oddChildModP p c (k + 1) u :=
      fun heq => hne (oddChildModP_injOn hp hp_odd hk hu' hu heq)
    simp [hnc]
  · intro hn; exact absurd hu hn

private lemma dualCP_eq_zero_of_not_shell_haar {p k r : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    (hr : r ∉ oddChildLevel2Shell p c k) :
    dualCP p c (k + 1) g r = 0 := by
  unfold dualCP; rw [show k + 1 - 1 = k by omega]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hnc : oddChildModP p c (k + 1) u ≠ r := fun heq => by
    apply hr; rw [← heq, ← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1]
    exact Finset.mem_image_of_mem _ hu
  simp [hnc]

private lemma sum_mul2_reindex_on {p k : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k)
    (hS_sub : S ⊆ coprimeModP p k)
    (hS_mul : ∀ r ∈ S, mul2PowP p k 1 r ∈ S)
    (hS_div : ∀ r ∈ S, div2PowP p k 1 r ∈ S) :
    ∑ r ∈ S, F (mul2PowP p k 1 r) = ∑ r ∈ S, F r := by
  refine Finset.sum_bij (fun r _ => mul2PowP p k 1 r) hS_mul ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h := congrArg (div2PowP p k 1) heq
    rwa [div2PowP_mul2PowP hp hp_odd (hS_sub hr₁), div2PowP_mul2PowP hp hp_odd (hS_sub hr₂)] at h
  · intro r hr
    exact ⟨div2PowP p k 1 r, hS_div r hr, mul2PowP_div2PowP hp hp_odd (hS_sub hr)⟩

private lemma klCycleSum_zero_iff_mul2_zero {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ} {r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hα : 0 < α)
    (hv_nn : ∀ u ∈ coprimeModP p B, 0 ≤ v u)
    (hr : r ∈ coprimeModP p (B + 1)) :
    klCycleSum p c (B + 1) α v r = 0 ↔ klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 r) = 0 := by
  set k := B + 1
  set h := klCycleSum p c k α v
  have hk1 : 1 ≤ k := by omega
  have hwe : (0 : ℝ) < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hwo : (0 : ℝ) < ((p : ℝ) / 2) ^ α :=
    Real.rpow_pos_of_pos (by linarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos]) _
  have hstep_imp : ∀ s ∈ coprimeModP p k, h s = 0 → h (mul2PowP p k 1 s) = 0 := fun s hs hz => by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα hs
    change klCycleSum p c k α v s = 0 at hz
    rw [hz] at hrec
    have hd_nn : 0 ≤ dualCP p c k v s := by
      unfold dualCP
      exact Finset.sum_nonneg fun u hu => by
        split_ifs
        · exact hv_nn u (by simpa [k] using hu)
        · exact le_refl 0
    have hh_nn : 0 ≤ h (mul2PowP p k 1 s) :=
      klCycleSum_nonneg hp hα (fun u hu => hv_nn u (by simpa [k] using hu)) _
    have h1 : 0 ≤ (2 : ℝ) ^ (-α) * h (mul2PowP p k 1 s) := mul_nonneg hwe.le hh_nn
    have h2 : 0 ≤ ((p : ℝ) / 2) ^ α * dualCP p c k v s := mul_nonneg hwo.le hd_nn
    have heq0 : (2 : ℝ) ^ (-α) * h (mul2PowP p k 1 s) = 0 := by linarith
    exact (mul_eq_zero.mp heq0).resolve_left hwe.ne'
  constructor
  · exact hstep_imp r hr
  · intro h2z
    have hiter : ∀ j : ℕ, h (mul2PowP p k (j + 1) r) = 0 := fun j => by
      induction j with
      | zero => simpa using h2z
      | succ j ih =>
        rw [← mul2PowP_step_loc]
        exact hstep_imp _ (mul2PowP_mem hp hp_odd hk1 hr) ih
    have hD : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
    have hfin := hiter (Nat.totient (p ^ k) - 1)
    rw [show Nat.totient (p ^ k) - 1 + 1 = Nat.totient (p ^ k) by omega,
        mul2PowP_totient_loc hp hp_odd hr] at hfin
    exact hfin

private lemma klCycleSum_oddChild_mul2_pos {p B u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ w ∈ coprimeModP p B, 0 < v w)
    (hu : u ∈ coprimeModP p B) :
    0 < klCycleSum p c (B + 1) α v (oddChildModP p c (B + 1) u) ∧
      0 < klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) := by
  set k := B + 1
  set r0 := oddChildModP p c k u
  have hr0 : r0 ∈ coprimeModP p k := oddChildModP_mem_loc hp hp_odd hc (by omega)
  have hv_nn : ∀ w ∈ coprimeModP p B, 0 ≤ v w := fun w hw => (hv_pos w hw).le
  have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd (by omega : 1 ≤ k) hα hr0
  rw [dualCP_eq_of_mem_oddChild_haar hp hp_odd hB hu] at hrec
  have hh_nn : 0 ≤ klCycleSum p c k α v (mul2PowP p k 1 r0) :=
    klCycleSum_nonneg hp hα (fun w hw => hv_nn w (by simpa [k] using hw)) _
  have hwe_nn : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have hwo_pos : 0 < ((p : ℝ) / 2) ^ α :=
    Real.rpow_pos_of_pos (by linarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos]) _
  have hr0_pos : 0 < klCycleSum p c k α v r0 := by
    have : 0 < ((p : ℝ) / 2) ^ α * v u := mul_pos hwo_pos (hv_pos u hu)
    linarith [mul_nonneg hwe_nn hh_nn]
  have h2_pos : 0 < klCycleSum p c k α v (mul2PowP p k 1 r0) :=
    lt_of_le_of_ne hh_nn fun hz =>
      hr0_pos.ne' ((klCycleSum_zero_iff_mul2_zero hp hp_odd hB hα hv_nn hr0).mpr hz.symm)
  exact ⟨hr0_pos, h2_pos⟩

/-- Strict positivity of `klCycleSum` on all of `coprimeModP p (B + 1)` when `2` generates
`(ZMod (p ^ 2))ˣ`. -/
theorem klCycleSum_pos_of_orderOf_eq_totient {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ} {r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hr : r ∈ coprimeModP p (B + 1)) :
    0 < klCycleSum p c (B + 1) α v r := by
  have hord_k := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 (B + 1) (by omega)
  obtain ⟨u₀, hu₀⟩ := coprimeModP_nonempty hp hB
  rw [klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega]
  have hpos_coeff : ∀ u ∈ coprimeModP p B, 0 < klMatrixCoeff p c (B + 1) α r u := fun u hu =>
    klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc (by omega) hα hord_k hr (by simpa using hu)
  exact lt_of_lt_of_le (mul_pos (hpos_coeff u₀ hu₀) (hv_pos u₀ hu₀))
    (Finset.single_le_sum (fun u hu => mul_nonneg (hpos_coeff u hu).le (hv_pos u hu).le) hu₀)

/-! ## 2. Exact Universal Haar Log-Ratio Conservation Law -/

/-- **Unconditional Active-Cycle Haar Log-Ratio Conservation Law (`0` Axioms):**
Valid for **every** odd prime `p` (including dead-coset primes like `p = 7`), `p ∤ c`, `B ≥ 1`,
`α > 0`, and strictly positive `v > 0` on `coprimeModP p B`. -/
theorem klCycleSum_haar_log_one_add_inv_ratio_eq_active {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    let h := klCycleSum p c (B + 1) α v
    let S := (coprimeModP p (B + 1)).filter (fun r => 0 < h r)
    ((coprimeModP p B).card : ℝ)⁻¹ *
      ∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α v u)⁻¹) =
      (S.card : ℝ) / ((coprimeModP p B).card : ℝ) * (α * Real.log 2) := by
  set k := B + 1
  set h := klCycleSum p c k α v
  set S := (coprimeModP p k).filter (fun r => 0 < h r)
  have hk1 : 1 ≤ k := by omega
  have hv_nn : ∀ u ∈ coprimeModP p B, 0 ≤ v u := fun u hu => (hv_pos u hu).le
  have hS_sub : S ⊆ coprimeModP p k := Finset.filter_subset _ _
  have hS_mul : ∀ r ∈ S, mul2PowP p k 1 r ∈ S := fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hrc, hpos⟩
    refine Finset.mem_filter.mpr ⟨mul2PowP_mem hp hp_odd hk1 hrc, ?_⟩
    have hnn : 0 ≤ h (mul2PowP p k 1 r) := klCycleSum_nonneg hp hα (fun u hu => hv_nn u (by simpa [k] using hu)) _
    exact lt_of_le_of_ne hnn fun hz => hpos.ne' ((klCycleSum_zero_iff_mul2_zero hp hp_odd hB hα hv_nn hrc).mpr hz.symm)
  have hS_div : ∀ r ∈ S, div2PowP p k 1 r ∈ S := fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hrc, hpos⟩
    have hdc : div2PowP p k 1 r ∈ coprimeModP p k := div2PowP_mem hp hp_odd hk1 hrc
    refine Finset.mem_filter.mpr ⟨hdc, ?_⟩
    have hnn : 0 ≤ h (div2PowP p k 1 r) := klCycleSum_nonneg hp hα (fun u hu => hv_nn u (by simpa [k] using hu)) _
    exact lt_of_le_of_ne hnn fun hz => hpos.ne' (by
      have hm := (klCycleSum_zero_iff_mul2_zero hp hp_odd hB hα hv_nn hdc).mp hz.symm
      rwa [mul2PowP_div2PowP hp hp_odd hrc] at hm)
  have hshell_sub_S : oddChildLevel2Shell p c B ⊆ S := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1]
    intro r hr; rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨oddChildModP_mem_loc hp hp_odd hc hk1,
      (klCycleSum_oddChild_mul2_pos hp hp_odd hc hB hα hv_pos hu).1⟩
  have htel : ∑ r ∈ S, (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) = 0 := by
    rw [Finset.sum_sub_distrib,
        sum_mul2_reindex_on (F := fun r => Real.log (h r)) hp hp_odd hk1 hS_sub hS_mul hS_div,
        sub_self]
  have hsplit : ∑ r ∈ S, (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) =
      (∑ r ∈ oddChildLevel2Shell p c B, (Real.log (h r) - Real.log (h (mul2PowP p k 1 r)))) +
        (∑ r ∈ S \ oddChildLevel2Shell p c B, (Real.log (h r) - Real.log (h (mul2PowP p k 1 r)))) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hshell_sub_S]
  have hpos_p : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpd_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hshell_sum : ∑ r ∈ oddChildLevel2Shell p c B,
        (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) =
      (∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α v u)⁻¹)) -
        ((coprimeModP p B).card : ℝ) * (α * Real.log 2) := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1,
        Finset.sum_image (oddChildModP_injOn hp hp_odd hB)]
    have hpt : ∀ u ∈ coprimeModP p B,
        Real.log (h (oddChildModP p c k u)) - Real.log (h (mul2PowP p k 1 (oddChildModP p c k u))) =
          Real.log (1 + (klChildRatio p c B α v u)⁻¹) - α * Real.log 2 := fun u hu => by
      set r0 := oddChildModP p c k u
      have hr0 : r0 ∈ coprimeModP p k := oddChildModP_mem_loc hp hp_odd hc hk1
      have ⟨hr0_pos, h2_pos⟩ := klCycleSum_oddChild_mul2_pos hp hp_odd hc hB hα hv_pos hu
      have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα hr0
      rw [dualCP_eq_of_mem_oddChild_haar hp hp_odd hB hu] at hrec
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
      have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hpos_p α
      have hR_eq : 1 + (klChildRatio p c B α v u)⁻¹ =
          (2 : ℝ) ^ α * h r0 / h (mul2PowP p k 1 r0) := by
        have hdef_R : klChildRatio p c B α v u = h (mul2PowP p k 1 r0) / ((p : ℝ) ^ α * v u) := rfl
        have h2n : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
        have hdiv : ((p : ℝ) / 2) ^ α = (p : ℝ) ^ α / (2 : ℝ) ^ α :=
          Real.div_rpow hpos_p.le (by norm_num) α
        have hrec' : h r0 = ((2 : ℝ) ^ α)⁻¹ * h (mul2PowP p k 1 r0) +
            ((p : ℝ) ^ α / (2 : ℝ) ^ α) * v u := by
          change klCycleSum p c k α v r0 = _ at hrec
          rw [h2n, hdiv] at hrec; exact hrec
        rw [hdef_R, hrec']
        have h2m_ne : h (mul2PowP p k 1 r0) ≠ 0 := h2_pos.ne'
        field_simp [h2a_pos.ne', hpa_pos.ne', (hv_pos u hu).ne', h2m_ne]
      have hlogR : Real.log (1 + (klChildRatio p c B α v u)⁻¹) =
          α * Real.log 2 + Real.log (h r0) - Real.log (h (mul2PowP p k 1 r0)) := by
        rw [hR_eq, Real.log_div (mul_pos h2a_pos hr0_pos).ne' h2_pos.ne',
            Real.log_mul h2a_pos.ne' hr0_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      linarith [hlogR]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hoff_sum : ∑ r ∈ S \ oddChildLevel2Shell p c B,
        (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) =
      -(((S.card : ℝ) - ((coprimeModP p B).card : ℝ)) * (α * Real.log 2)) := by
    have hpt : ∀ r ∈ S \ oddChildLevel2Shell p c B,
        Real.log (h r) - Real.log (h (mul2PowP p k 1 r)) = -(α * Real.log 2) := fun r hr => by
      rcases Finset.mem_sdiff.mp hr with ⟨hrS, hrNS⟩
      have hrc := hS_sub hrS
      have h2_pos : 0 < h (mul2PowP p k 1 r) := (Finset.mem_filter.mp (hS_mul r hrS)).2
      have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα hrc
      rw [dualCP_eq_zero_of_not_shell_haar hp hp_odd hc hB hrNS, mul_zero, add_zero] at hrec
      have hlog : Real.log (h r) = Real.log ((2 : ℝ) ^ (-α)) + Real.log (h (mul2PowP p k 1 r)) := by
        dsimp [h] at hrec ⊢
        rw [hrec, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' h2_pos.ne']
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      linarith [hlog]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcard_sh : (oddChildLevel2Shell p c B).card = (coprimeModP p B).card := by
      rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1,
          Finset.card_image_of_injOn (oddChildModP_injOn hp hp_odd hB)]
    rw [Finset.card_sdiff_of_subset hshell_sub_S, hcard_sh,
        Nat.cast_sub (hcard_sh ▸ Finset.card_le_card hshell_sub_S)]
    ring
  have hsum_eq : ∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α v u)⁻¹) =
      (S.card : ℝ) * (α * Real.log 2) := by
    linarith [htel, hsplit, hshell_sum, hoff_sum]
  dsimp only; rw [hsum_eq]; ring

/-- **Exact `v`- and `B`-Independent Haar Log-Ratio Conservation Law (`0` Axioms).** -/
theorem klCycleSum_haar_log_one_add_inv_ratio_eq {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    ((coprimeModP p B).card : ℝ)⁻¹ *
      ∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α v u)⁻¹) =
      (p : ℝ) * α * Real.log 2 := by
  have hact := klCycleSum_haar_log_one_add_inv_ratio_eq_active (c := c) hp hp_odd hc hB hα hv_pos
  dsimp only at hact
  have hfilt : (coprimeModP p (B + 1)).filter (fun r => 0 < klCycleSum p c (B + 1) α v r) =
      coprimeModP p (B + 1) :=
    Finset.filter_true_of_mem fun r hr =>
      klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα hv_pos hr
  rw [hfilt, coprimeModP_card_succ hp hB, Nat.cast_mul] at hact
  have hcard_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  rw [hact]; field_simp [hcard_pos.ne']

/-- **Unconditional All-Odd-Prime Upper Bound (`≤ p * α * log 2`, Even With Dead Cosets).** -/
theorem klCycleSum_haar_log_one_add_inv_ratio_le {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    ((coprimeModP p B).card : ℝ)⁻¹ *
      ∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α v u)⁻¹) ≤
      (p : ℝ) * α * Real.log 2 := by
  have hact := klCycleSum_haar_log_one_add_inv_ratio_eq_active (c := c) hp hp_odd hc hB hα hv_pos
  dsimp only at hact
  rw [hact]
  have hle : (((coprimeModP p (B + 1)).filter (fun r => 0 < klCycleSum p c (B + 1) α v r)).card : ℝ) ≤
      (p : ℝ) * ((coprimeModP p B).card : ℝ) := by
    have := Finset.card_le_card (Finset.filter_subset (fun r => 0 < klCycleSum p c (B + 1) α v r) (coprimeModP p (B + 1)))
    rw [coprimeModP_card_succ hp hB] at this
    exact_mod_cast this
  have hcard_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hlog_nn : 0 ≤ α * Real.log 2 := mul_nonneg hα.le (Real.log_nonneg (by norm_num))
  calc _ ≤ ((p : ℝ) * ((coprimeModP p B).card : ℝ)) / ((coprimeModP p B).card : ℝ) * (α * Real.log 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hcard_pos.le) hlog_nn
    _ = (p : ℝ) * α * Real.log 2 := by field_simp [hcard_pos.ne']

/-! ## 3. Jensen Mean Lower Bound, Markov Tail, & TV-to-Defect Floor -/

private lemma klChildRatio_pos {p B u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ w ∈ coprimeModP p B, 0 < v w)
    (hu : u ∈ coprimeModP p B) :
    0 < klChildRatio p c B α v u :=
  div_pos (klCycleSum_oddChild_mul2_pos hp hp_odd hc hB hα hv_pos hu).2
    (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) α) (hv_pos u hu))

private lemma convexOn_log_one_add_exp_neg :
    ConvexOn ℝ Set.univ (fun y : ℝ => Real.log (1 + Real.exp (-y))) := by
  let g : ℝ → ℝ := fun y => Real.log (1 + Real.exp (-y))
  let g' : ℝ → ℝ := fun y => -(1 + Real.exp y)⁻¹
  have hd1 : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => 1 + Real.exp (-z)) (-Real.exp (-y)) y := by
      have := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      simpa using this.const_add 1
    have hpos : 1 + Real.exp (-y) ≠ 0 := by linarith [Real.exp_pos (-y)]
    exact (h1.log hpos).congr_deriv (by
      dsimp [g']
      have hmul : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hpos, (by linarith [Real.exp_pos y] : 1 + Real.exp y ≠ 0)]
      nlinarith [hmul])
  have hd2 : ∀ y : ℝ, HasDerivAt g' (Real.exp y / (1 + Real.exp y) ^ 2) y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => 1 + Real.exp z) (Real.exp y) y :=
      (Real.hasDerivAt_exp y).const_add 1
    have hpos : 1 + Real.exp y ≠ 0 := by linarith [Real.exp_pos y]
    exact (h1.inv hpos).neg.congr_deriv (by field_simp [hpos])
  refine convexOn_of_deriv2_nonneg convex_univ
    (continuous_iff_continuousAt.mpr fun y => (hd1 y).continuousAt).continuousOn
    (fun y _ => (hd1 y).differentiableAt.differentiableWithinAt)
    (fun y _ => by
      have heq : deriv g = g' := funext fun z => (hd1 z).deriv
      rw [heq]; exact (hd2 y).differentiableAt.differentiableWithinAt)
    (fun y _ => by
      have heq : deriv g = g' := funext fun z => (hd1 z).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, heq, (hd2 y).deriv]
      positivity)

/-- **Universal Jensen Mean Lower Bound (`0` Axioms):**
`mean_{u ∈ C_B} R(u) ≥ 1 / (2^(p α) - 1)` for every odd prime `p`, `B ≥ 1`, `α > 0`, `v > 0`. -/
theorem klCycleSum_haar_ratio_jensen_mean_lower {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    ((2 : ℝ) ^ ((p : ℝ) * α) - 1)⁻¹ ≤
      ((coprimeModP p B).card : ℝ)⁻¹ * ∑ u ∈ coprimeModP p B, klChildRatio p c B α v u := by
  set C := coprimeModP p B
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hw_nn : ∀ u ∈ C, 0 ≤ (C.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _u ∈ C, (C.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  set ybar : ℝ := ∑ u ∈ C, (C.card : ℝ)⁻¹ * Real.log (klChildRatio p c B α v u)
  have hj1 := convexOn_log_one_add_exp_neg.map_sum_le hw_nn hw_sum (fun u _ => Set.mem_univ (Real.log (klChildRatio p c B α v u)))
  simp only [smul_eq_mul] at hj1
  have hsimp : ∑ u ∈ C, (C.card : ℝ)⁻¹ * Real.log (1 + Real.exp (-Real.log (klChildRatio p c B α v u))) =
      (C.card : ℝ)⁻¹ * ∑ u ∈ C, Real.log (1 + (klChildRatio p c B α v u)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Real.exp_neg, Real.exp_log (klChildRatio_pos hp hp_odd hc hB hα hv_pos hu)]
  have hub := klCycleSum_haar_log_one_add_inv_ratio_le (c := c) hp hp_odd hc hB hα hv_pos
  have hlog_le : Real.log (1 + Real.exp (-ybar)) ≤ Real.log ((2 : ℝ) ^ ((p : ℝ) * α)) := by
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    linarith [hj1, hsimp, hub]
  have hexp_le : 1 + Real.exp (-ybar) ≤ (2 : ℝ) ^ ((p : ℝ) * α) :=
    (Real.log_le_log_iff (by linarith [Real.exp_pos (-ybar)]) (Real.rpow_pos_of_pos (by norm_num) _)).mp hlog_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2pa_gt1 : 1 < (2 : ℝ) ^ ((p : ℝ) * α) :=
    Real.one_lt_rpow (by norm_num) (mul_pos hp_pos hα)
  have hlb_ey : ((2 : ℝ) ^ ((p : ℝ) * α) - 1)⁻¹ ≤ Real.exp ybar := by
    rw [Real.exp_neg] at hexp_le
    have h1 : (Real.exp ybar)⁻¹ ≤ (2 : ℝ) ^ ((p : ℝ) * α) - 1 := by linarith
    have h2 := inv_anti₀ (inv_pos.mpr (Real.exp_pos ybar)) h1
    rwa [inv_inv] at h2
  have hj2 := convexOn_exp.map_sum_le hw_nn hw_sum (fun u _ => Set.mem_univ (Real.log (klChildRatio p c B α v u)))
  simp only [smul_eq_mul] at hj2
  have hsimp2 : ∑ u ∈ C, (C.card : ℝ)⁻¹ * Real.exp (Real.log (klChildRatio p c B α v u)) =
      (C.card : ℝ)⁻¹ * ∑ u ∈ C, klChildRatio p c B α v u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu => by rw [Real.exp_log (klChildRatio_pos hp hp_odd hc hB hα hv_pos hu)]
  exact hlb_ey.trans (hj2.trans_eq hsimp2)

/-- **Universal Haar Markov Tail Lower Bound (`0` Axioms):**
For every odd prime `p` and `θ > 1`, at least a `(1 - θ⁻¹)` Haar fraction of `u ∈ C_B` satisfies
`R(u) ≥ 1 / (2^(θ * p * α) - 1)`. -/
theorem klCycleSum_haar_ratio_markov_tail {p B : ℕ} {c : ℤ} {α θ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hθ : 1 < θ) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    (1 - θ⁻¹) * ((coprimeModP p B).card : ℝ) ≤
      (((coprimeModP p B).filter
        (fun u => ((2 : ℝ) ^ (θ * (p : ℝ) * α) - 1)⁻¹ ≤ klChildRatio p c B α v u)).card : ℝ) := by
  set C := coprimeModP p B
  set r_cut : ℝ := ((2 : ℝ) ^ (θ * (p : ℝ) * α) - 1)⁻¹
  set E := C.filter (fun u => r_cut ≤ klChildRatio p c B α v u)
  set F := C.filter (fun u => ¬ (r_cut ≤ klChildRatio p c B α v u))
  have hθ0 : 0 < θ := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hsum_le : ∑ u ∈ C, Real.log (1 + (klChildRatio p c B α v u)⁻¹) ≤
      (C.card : ℝ) * ((p : ℝ) * α * Real.log 2) := by
    have hub := klCycleSum_haar_log_one_add_inv_ratio_le (c := c) hp hp_odd hc hB hα hv_pos
    have := mul_le_mul_of_nonneg_left hub hcard_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at this
  have hlog_nn : ∀ u ∈ C, 0 ≤ Real.log (1 + (klChildRatio p c B α v u)⁻¹) := fun u hu =>
    Real.log_nonneg (by linarith [inv_pos.mpr (klChildRatio_pos hp hp_odd hc hB hα hv_pos hu)])
  have hF_lb : ∀ u ∈ F, θ * (p : ℝ) * α * Real.log 2 ≤ Real.log (1 + (klChildRatio p c B α v u)⁻¹) :=
    fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huC, hlt⟩
      push Not at hlt
      have hR_pos := klChildRatio_pos hp hp_odd hc hB hα hv_pos huC
      have h2_gt1 : 1 < (2 : ℝ) ^ (θ * (p : ℝ) * α) :=
        Real.one_lt_rpow (by norm_num) (mul_pos (mul_pos hθ0 hp_pos) hα)
      have hinv_ge : (2 : ℝ) ^ (θ * (p : ℝ) * α) - 1 ≤ (klChildRatio p c B α v u)⁻¹ := by
        have := inv_anti₀ hR_pos hlt.le
        rwa [inv_inv] at this
      have hlog_ge := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) (by linarith : (2 : ℝ) ^ (θ * (p : ℝ) * α) ≤ 1 + (klChildRatio p c B α v u)⁻¹)
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_ge
  have hF_sum : (F.card : ℝ) * (θ * (p : ℝ) * α * Real.log 2) ≤
      (C.card : ℝ) * ((p : ℝ) * α * Real.log 2) :=
    calc (F.card : ℝ) * (θ * (p : ℝ) * α * Real.log 2)
        = ∑ _u ∈ F, (θ * (p : ℝ) * α * Real.log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ F, Real.log (1 + (klChildRatio p c B α v u)⁻¹) := Finset.sum_le_sum hF_lb
      _ ≤ ∑ u ∈ C, Real.log (1 + (klChildRatio p c B α v u)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu _ => hlog_nn u hu)
      _ ≤ (C.card : ℝ) * ((p : ℝ) * α * Real.log 2) := hsum_le
  have hpa_log_pos : 0 < (p : ℝ) * α * Real.log 2 :=
    mul_pos (mul_pos hp_pos hα) (Real.log_pos (by norm_num))
  have hF_card : (F.card : ℝ) ≤ θ⁻¹ * (C.card : ℝ) := by
    have h1 : (F.card : ℝ) * θ ≤ (C.card : ℝ) := by nlinarith [hF_sum, hpa_log_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hθ0.le)
    rw [mul_assoc, mul_inv_cancel₀ hθ0.ne', mul_one, mul_comm] at h2
    exact h2
  have hpart : (E.card : ℝ) + (F.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := C) (p := fun u => r_cut ≤ klChildRatio p c B α v u)
  linarith [hF_card, hpart]

/-- **Universal Haar Subadditivity-Defect Floor (`0` Axioms).** -/
theorem klCycleSum_haar_rpowDefectPhi_lower {p B : ℕ} {c : ℤ} {α t θ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (ht0 : 0 < t) (ht1 : t < 1) (hθ : 1 < θ)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    (1 - θ⁻¹) * rpowDefectPhi t (((2 : ℝ) ^ (θ * (p : ℝ) * α) - 1)⁻¹) ≤
      ((coprimeModP p B).card : ℝ)⁻¹ *
        ∑ u ∈ coprimeModP p B, rpowDefectPhi t (klChildRatio p c B α v u) := by
  set C := coprimeModP p B
  set r_cut : ℝ := ((2 : ℝ) ^ (θ * (p : ℝ) * α) - 1)⁻¹
  set E := C.filter (fun u => r_cut ≤ klChildRatio p c B α v u)
  have hrcut_pos : 0 < r_cut :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos (mul_pos (by linarith) (by exact_mod_cast hp.pos)) hα)))
  have hpsi_cut_nn : 0 ≤ rpowDefectPhi t r_cut := (rpowDefectPhi_pos ht0 ht1 hrcut_pos).le
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hmk := klCycleSum_haar_ratio_markov_tail (c := c) hp hp_odd hc hB hα hθ hv_pos
  have hsum : (E.card : ℝ) * rpowDefectPhi t r_cut ≤ ∑ u ∈ C, rpowDefectPhi t (klChildRatio p c B α v u) :=
    calc (E.card : ℝ) * rpowDefectPhi t r_cut
        = ∑ _u ∈ E, rpowDefectPhi t r_cut := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ E, rpowDefectPhi t (klChildRatio p c B α v u) :=
            Finset.sum_le_sum fun u hu => by
              rcases Finset.mem_filter.mp hu with ⟨_, hge⟩
              exact (rpowDefectPhi_strictMonoOn ht0 ht1).monotoneOn
                (Set.mem_Ici.mpr hrcut_pos.le) (Set.mem_Ici.mpr (hrcut_pos.le.trans hge)) hge
      _ ≤ ∑ u ∈ C, rpowDefectPhi t (klChildRatio p c B α v u) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
              rpowDefectPhi_nonneg ht0 ht1.le (klChildRatio_pos hp hp_odd hc hB hα hv_pos hu).le
  calc (1 - θ⁻¹) * rpowDefectPhi t r_cut
      = (C.card : ℝ)⁻¹ * ((1 - θ⁻¹) * (C.card : ℝ) * rpowDefectPhi t r_cut) := by field_simp [hcard_pos.ne']
    _ ≤ (C.card : ℝ)⁻¹ * ((E.card : ℝ) * rpowDefectPhi t r_cut) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmk hpsi_cut_nn) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (C.card : ℝ)⁻¹ * ∑ u ∈ C, rpowDefectPhi t (klChildRatio p c B α v u) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)

/-- **Explicit TV-to-Defect Floor (`0` Axioms, Independent of `B` and `v`):**
If `σ` is a probability measure on `C_B` with `TV(σ, μ_Haar) ≤ 1 - δ` (`0 < δ ≤ 1`), then
`∑ u ∈ C_B, σ u * rpowDefectPhi t (R(u)) ≥ (δ / 2) * rpowDefectPhi t (1 / (2^(2 p α / δ) - 1))`. -/
theorem tv_non_singular_implies_rpowDefectPhi_floor {p B : ℕ} {c : ℤ} {α t δ : ℝ}
    {σ v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (ht0 : 0 < t) (ht1 : t < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hσ_nn : ∀ u ∈ coprimeModP p B, 0 ≤ σ u)
    (hσ_sum : ∑ u ∈ coprimeModP p B, σ u = 1)
    (hTV : finsetTVHaar (coprimeModP p B) σ ≤ 1 - δ) :
    (δ / 2) * rpowDefectPhi t (((2 : ℝ) ^ (2 * (p : ℝ) * α / δ) - 1)⁻¹) ≤
      ∑ u ∈ coprimeModP p B, σ u * rpowDefectPhi t (klChildRatio p c B α v u) := by
  set C := coprimeModP p B
  set θ : ℝ := 2 / δ
  have hθ : 1 < θ := by dsimp [θ]; rw [one_lt_div hδ0]; linarith
  set r_cut : ℝ := ((2 : ℝ) ^ (θ * (p : ℝ) * α) - 1)⁻¹
  set E := C.filter (fun u => r_cut ≤ klChildRatio p c B α v u)
  have hθ_eq : θ * (p : ℝ) * α = 2 * (p : ℝ) * α / δ := by dsimp [θ]; ring
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hrcut_pos : 0 < r_cut :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos (mul_pos (by linarith) (by exact_mod_cast hp.pos)) hα)))
  have hpsi_cut_nn : 0 ≤ rpowDefectPhi t r_cut := (rpowDefectPhi_pos ht0 ht1 hrcut_pos).le
  -- Set-mass TV bound: `μ_Haar(E) - σ(E) ≤ finsetTVHaar C σ`.
  have htv_set : (C.card : ℝ)⁻¹ * (E.card : ℝ) - ∑ u ∈ E, σ u ≤ finsetTVHaar C σ := by
    have hdiff_E : (C.card : ℝ)⁻¹ * (E.card : ℝ) - ∑ u ∈ E, σ u =
        ∑ u ∈ E, ((C.card : ℝ)⁻¹ - σ u) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum_zero : ∑ u ∈ C, ((C.card : ℝ)⁻¹ - σ u) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne',
          hσ_sum, sub_self]
    have hsplit_E : ∑ u ∈ E, ((C.card : ℝ)⁻¹ - σ u) =
        ∑ u ∈ C \ E, (σ u - (C.card : ℝ)⁻¹) := by
      have h1 : (∑ u ∈ E, ((C.card : ℝ)⁻¹ - σ u)) + (∑ u ∈ C \ E, ((C.card : ℝ)⁻¹ - σ u)) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hsum_zero]
      have h2 : ∑ u ∈ C \ E, (σ u - (C.card : ℝ)⁻¹) = -(∑ u ∈ C \ E, ((C.card : ℝ)⁻¹ - σ u)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith [h1, h2]
    have hbd1 : ∑ u ∈ E, ((C.card : ℝ)⁻¹ - σ u) ≤ ∑ u ∈ E, |σ u - (C.card : ℝ)⁻¹| :=
      Finset.sum_le_sum fun u _ => by rw [abs_sub_comm]; exact le_abs_self _
    have hbd2 : ∑ u ∈ C \ E, (σ u - (C.card : ℝ)⁻¹) ≤ ∑ u ∈ C \ E, |σ u - (C.card : ℝ)⁻¹| :=
      Finset.sum_le_sum fun u _ => le_abs_self _
    have hadd : (∑ u ∈ E, |σ u - (C.card : ℝ)⁻¹|) + (∑ u ∈ C \ E, |σ u - (C.card : ℝ)⁻¹|) =
        ∑ u ∈ C, |σ u - (C.card : ℝ)⁻¹| := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    unfold finsetTVHaar
    linarith [hdiff_E, hsplit_E, hbd1, hbd2, hadd]
  have hmk := klCycleSum_haar_ratio_markov_tail (c := c) hp hp_odd hc hB hα hθ hv_pos
  have hmuE : 1 - δ / 2 ≤ (C.card : ℝ)⁻¹ * (E.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmk (inv_nonneg.mpr hcard_pos.le)
    have hinv_θ : 1 - θ⁻¹ = 1 - δ / 2 := by dsimp [θ]; field_simp [hδ0.ne']
    have hL : (C.card : ℝ)⁻¹ * ((1 - θ⁻¹) * (C.card : ℝ)) = 1 - δ / 2 := by
      rw [hinv_θ]; field_simp [hcard_pos.ne']
    linarith [h1, hL]
  have hσE : δ / 2 ≤ ∑ u ∈ E, σ u := by linarith [htv_set, hmuE, hTV]
  rw [← hθ_eq]
  calc (δ / 2) * rpowDefectPhi t r_cut
      ≤ (∑ u ∈ E, σ u) * rpowDefectPhi t r_cut := mul_le_mul_of_nonneg_right hσE hpsi_cut_nn
    _ = ∑ u ∈ E, σ u * rpowDefectPhi t r_cut := Finset.sum_mul _ _ _
    _ ≤ ∑ u ∈ E, σ u * rpowDefectPhi t (klChildRatio p c B α v u) :=
          Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left
              ((rpowDefectPhi_strictMonoOn ht0 ht1).monotoneOn
                (Set.mem_Ici.mpr hrcut_pos.le)
                (Set.mem_Ici.mpr (hrcut_pos.le.trans (Finset.mem_filter.mp hu).2))
                (Finset.mem_filter.mp hu).2)
              (hσ_nn u (Finset.filter_subset _ _ hu))
    _ ≤ ∑ u ∈ C, σ u * rpowDefectPhi t (klChildRatio p c B α v u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
            mul_nonneg (hσ_nn u hu)
              (rpowDefectPhi_nonneg ht0 ht1.le (klChildRatio_pos hp hp_odd hc hB hα hv_pos hu).le)

end

end CollatzAnalytic.KrasikovHaarLogRatioConservationBase

/- APAF Bioinformatics | KrasikovHaarLogRatioConservationBase.lean | Approved | 2026-12-25 -/
