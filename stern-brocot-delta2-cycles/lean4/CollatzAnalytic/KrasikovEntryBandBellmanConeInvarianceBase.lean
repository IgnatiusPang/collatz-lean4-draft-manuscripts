/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovHalvingChainEntryBandCore
import CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-!
# Entry-Band Bellman Cone Invariance & Intertwining (`SB #682` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
operator foundations across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, and levels `B ≥ 1`
(covering `lvl_b = B + 1 ≥ 2` in the `w17b`/`w18c` indexing):

1. **All-level (`B ≥ 1`) off-shell `dualCP` vanishing & `klCycleSum` `2^{+j α}` scaling:**
   For every `u ∈ entryBand p c B`, `r ∈ liftFiber p B u`, and `j < orderOf (2 : ZMod p)`,
   `klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) j r) = 2^{j α} * klCycleSum p c (B + 1) α v r`
   for every function `v : ℕ → ℝ` (no positivity or eigenvector hypothesis needed).
2. **Nonlinear Krasikov-Lagarias Bellman operator `klBellmanOp` & halving-chain cone `InHalvingCone`:**
   Defines `klBellmanOp p c B α v u := min_{r ∈ liftFiber p B u} klCycleSum p c (B + 1) α v r`
   and `InHalvingCone p c B α v`, proving exact cone invariance under `klBellmanOp` across all
   odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, and `B ≥ 1`, and that for primitive-root primes
   (`orderOf (2 : ZMod p) = p - 1`), `klBellmanOp` maps every positive vector into `InHalvingCone`.
3. **Exact entry-band lifting isomorphism `entryLift`, reduced operator `klEntryBellmanOp`,
   and exact intertwining `E ∘ L_{entry, B} = L_B ∘ E` on `activeTwoCoset p c B`.**
4. **Exact `(p - 1)×` cardinality compression:**
   `(activeTwoCoset p c B).card = orderOf (2 : ZMod p) * (entryBand p c B).card`, yielding
   `(coprimeModP p B).card = (p - 1) * (entryBand p c B).card` and `(entryBand p c B).card = p^(B - 1)`
   for primitive-root primes (`orderOf (2 : ZMod p) = p - 1`), with `entryBand p c 1` a singleton.

Scope note: This module formalises an exact Side-A algebraic operator conjugacy and `(p - 1)×`
state-space compression; it does not prove `Q1` (`feketeKrasikovFloor p α = 1`) or close Collatz
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandCore

/-! ## 1. All-Level (`B ≥ 1`) Off-Shell `dualCP` Vanishing & `klCycleSum` Scaling -/

lemma coprime_p_two_pow_of_odd {p j : ℕ} (hp_odd : p % 2 = 1) :
    IsCoprime (p : ℤ) ((2 : ℤ) ^ j) := by
  have hp2 : Nat.Coprime p 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).symm
  exact Int.isCoprime_iff_nat_coprime.mpr (hp2.pow_right j)

/-- For all `B ≥ 1` (including `B = 1`, `lvl_b = 2`), `dualCP p c (B + 1) v r = 0` whenever
`2 * r ≢ c (mod p)`. -/
lemma dualCP_eq_zero_of_not_two_mul_modEq {p B r : ℕ} {c : ℤ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B)
    (hne : ¬ ((2 : ℤ) * (r : ℤ) ≡ c [ZMOD (p : ℤ)])) :
    dualCP p c (B + 1) v r = 0 := by
  unfold dualCP
  refine Finset.sum_eq_zero fun w _ => ite_eq_right fun heq => hne ?_
  have hdvd : (p : ℤ) ∣ ((p ^ (B + 1) : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : B + 1 ≠ 0)
  have h1 := (two_mul_oddChildModP_modEq_bm (p := p) (k := B + 1) (u := w) (c := c)
    hp hp_odd).of_dvd hdvd
  rw [heq] at h1
  exact h1.trans (Int.modEq_iff_dvd.mpr ⟨-(w : ℤ), by ring⟩)

/-- For any `u ∈ entryBand p c B` and `i < orderOf (2 : ZMod p) - 1`, `2 * (2^i * u) ≢ c (mod p)`. -/
lemma entryBand_not_two_mul_modEq_step {p B i u : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hu : u ∈ entryBand p c B) (hi : i < orderOf (2 : ZMod p) - 1) :
    ¬ ((2 : ℤ) * (mul2PowP p B i u : ℤ) ≡ c [ZMOD (p : ℤ)]) := by
  intro h2
  have hu_mod := (Finset.mem_filter.mp hu).2
  have hm := (mul2PowP_modEq_p (p := p) (k := B) (j := i) (r := u) hB).mul_left 2
  have hpow : (2 : ℤ) * ((2 : ℤ) ^ i * (u : ℤ)) = (2 : ℤ) ^ (i + 1) * (u : ℤ) := by
    rw [pow_succ']; ring
  rw [hpow] at hm
  have hchain : (2 : ℤ) ^ (i + 1) * c ≡ c [ZMOD (p : ℤ)] :=
    (hu_mod.symm.mul_left ((2 : ℤ) ^ (i + 1))).trans (hm.symm.trans h2)
  have hcop_c : IsCoprime (p : ℤ) c :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hc
  have hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ (i + 1) - 1) :=
    hcop_c.dvd_of_dvd_mul_left (by
      rcases Int.modEq_iff_dvd.mp hchain.symm with ⟨q, hq⟩
      exact ⟨q, by linarith⟩)
  have hz : (2 : ZMod p) ^ (i + 1) = 1 := by
    have h0 : (((2 : ℤ) ^ (i + 1) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hle := Nat.le_of_dvd (by omega : 0 < i + 1) (orderOf_dvd_of_pow_eq_one hz)
  omega

/-- Multi-step `2`-power scaling of `liftFiber` membership (works for all `B ≥ 1`). -/
lemma mul2PowP_steps_liftFiber_mem {p B j u r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B)
    (hr : r ∈ liftFiber p B u) :
    mul2PowP p (B + 1) j r ∈ liftFiber p B (mul2PowP p B j u) := by
  induction j with
  | zero =>
      have hrm := mem_liftFiber_iff.mp hr
      have hr_lt := (coprimeModP_mem_iff.mp hrm.1).1
      have hu_lt : u < p ^ B := hrm.2 ▸ Nat.mod_lt r (pow_pos hp.pos B)
      rwa [mul2PowP_zero hr_lt, mul2PowP_zero hu_lt]
  | succ j ih =>
      rw [mul2PowP_succ_step p (B + 1) j r, mul2PowP_succ_step p B j u]
      exact mul2PowP_liftFiber_mem hp hp_odd hB ih

/-- Multi-step `2`-power bijection between `liftFiber p B u` and `liftFiber p B (mul2PowP p B j u)`. -/
lemma mul2PowP_steps_bij_liftFiber {p B j u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) :
    (liftFiber p B u).image (mul2PowP p (B + 1) j) = liftFiber p B (mul2PowP p B j u) := by
  induction j with
  | zero =>
      ext s
      simp only [Finset.mem_image]
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp hu).1]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rwa [mul2PowP_zero (coprimeModP_mem_iff.mp (mem_liftFiber_iff.mp hr).1).1]
      · intro hs
        exact ⟨s, hs, mul2PowP_zero (coprimeModP_mem_iff.mp (mem_liftFiber_iff.mp hs).1).1⟩
  | succ j ih =>
      have hcomp : mul2PowP p (B + 1) (j + 1) =
          mul2PowP p (B + 1) 1 ∘ mul2PowP p (B + 1) j := by
        funext r; exact mul2PowP_succ_step p (B + 1) j r
      rw [hcomp, Finset.image_comp, ih, mul2PowP_succ_step p B j u]
      exact mul2PowP_bij_liftFiber hp hp_odd hB (mul2PowP_mem hp hp_odd hB hu)

/-- Exact `2^{+j α}` scaling of `klCycleSum` along any halving chain starting at `entryBand p c B`,
for all `B ≥ 1`, `j < orderOf (2 : ZMod p)`, and arbitrary `v : ℕ → ℝ`. -/
theorem klCycleSum_entry_mul2PowP_eq {p B j u r : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hr : r ∈ liftFiber p B u) (hj : j < orderOf (2 : ZMod p)) :
    klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) j r) =
      (2 : ℝ) ^ ((j : ℝ) * α) * klCycleSum p c (B + 1) α v r := by
  induction j with
  | zero =>
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp (mem_liftFiber_iff.mp hr).1).1]
      simp
  | succ j ih =>
      have ih_j := ih (by omega)
      have hj_mem := mul2PowP_steps_liftFiber_mem (j := j) hp hp_odd hB hr
      have hrm := mem_liftFiber_iff.mp hj_mem
      have hne : ¬ ((2 : ℤ) * (mul2PowP p (B + 1) j r : ℤ) ≡ c [ZMOD (p : ℤ)]) := by
        intro h2
        have hmod_p : (mul2PowP p (B + 1) j r : ℤ) ≡ (mul2PowP p B j u : ℤ) [ZMOD (p : ℤ)] := by
          have hdvd : (p : ℤ) ∣ ((p ^ B : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
          have hju_lt : mul2PowP p B j u < p ^ B :=
            (coprimeModP_mem_iff.mp (mul2PowP_mem hp hp_odd hB (Finset.mem_filter.mp hu).1)).1
          have hnat : mul2PowP p (B + 1) j r % p ^ B = mul2PowP p B j u % p ^ B := by
            rw [hrm.2, Nat.mod_eq_of_lt hju_lt]
          exact (Int.natCast_modEq_iff.mpr hnat).of_dvd hdvd
        exact entryBand_not_two_mul_modEq_step hp hc hB hu (by omega)
          ((hmod_p.symm.mul_left 2).trans h2)
      have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd (by omega) hα hrm.1
      rw [dualCP_eq_zero_of_not_two_mul_modEq hp hp_odd hB hne, mul_zero, add_zero,
          ← mul2PowP_succ_step] at hrec
      have hcancel : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have hstep : klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) (j + 1) r) =
          (2 : ℝ) ^ α * klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) j r) := by
        rw [hrec, ← mul_assoc, hcancel, one_mul]
      rw [hstep, ih_j, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; push_cast; ring

/-! ## 2. Nonlinear Bellman Operator `klBellmanOp` & `2^{+j α}` Cone Invariance -/

/-- Nonlinear Krasikov-Lagarias min-over-lifts Bellman operator `(L_B v)(u)`. -/
def klBellmanOp (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  if h : (liftFiber p B u).Nonempty then
    (liftFiber p B u).inf' h (klCycleSum p c (B + 1) α v)
  else 0

/-- The `2^{+j α}` halving-chain cone on `coprimeModP p B`. -/
def InHalvingCone (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) : Prop :=
  (∀ u ∈ coprimeModP p B, 0 < v u) ∧
  (∀ u ∈ entryBand p c B, ∀ j : ℕ, j < orderOf (2 : ZMod p) →
    v (mul2PowP p B j u) = (2 : ℝ) ^ ((j : ℝ) * α) * v u)

lemma klBellmanOp_le_klCycleSum {p B u r : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hr : r ∈ liftFiber p B u) :
    klBellmanOp p c B α v u ≤ klCycleSum p c (B + 1) α v r := by
  unfold klBellmanOp
  rw [dite_eq_left ⟨r, hr⟩]
  exact Finset.inf'_le _ hr

lemma le_klBellmanOp_iff {p B u : ℕ} {c : ℤ} {α x : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) :
    x ≤ klBellmanOp p c B α v u ↔ ∀ r ∈ liftFiber p B u, x ≤ klCycleSum p c (B + 1) α v r := by
  have hne := liftFiber_nonempty hp hB hu
  unfold klBellmanOp
  rw [dite_eq_left hne, Finset.le_inf'_iff]

lemma exists_eq_klBellmanOp {p B u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) :
    ∃ r ∈ liftFiber p B u, klCycleSum p c (B + 1) α v r = klBellmanOp p c B α v u := by
  have hne := liftFiber_nonempty hp hB hu
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' hne (klCycleSum p c (B + 1) α v)
  refine ⟨r, hr, ?_⟩
  unfold klBellmanOp
  rw [dite_eq_left hne, hreq]

lemma klBellmanOp_nonneg {p B u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B)
    (hv : ∀ w ∈ coprimeModP p B, 0 ≤ v w) :
    0 ≤ klBellmanOp p c B α v u :=
  (le_klBellmanOp_iff hp hB hu).mpr fun r _ =>
    klCycleSum_nonneg (k := B + 1) hp hα (by simpa [show B + 1 - 1 = B by omega] using hv) r

lemma klBellmanOp_mono {p B u : ℕ} {c : ℤ} {α : ℝ} {v w : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B)
    (hvw : ∀ x ∈ coprimeModP p B, v x ≤ w x) :
    klBellmanOp p c B α v u ≤ klBellmanOp p c B α w u :=
  (le_klBellmanOp_iff hp hB hu).mpr fun r hr =>
    (klBellmanOp_le_klCycleSum hr).trans
      (klCycleSum_mono (k := B + 1) hp hα (by simpa [show B + 1 - 1 = B by omega] using hvw) r)

lemma klBellmanOp_const_mul {p B u : ℕ} {c : ℤ} {α t : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (ht : 0 ≤ t) (hu : u ∈ coprimeModP p B) :
    klBellmanOp p c B α (fun x => t * v x) u = t * klBellmanOp p c B α v u := by
  apply le_antisymm
  · obtain ⟨r, hr, hreq⟩ := exists_eq_klBellmanOp hp hB hu (c := c) (α := α) (v := v)
    have h1 := klBellmanOp_le_klCycleSum (c := c) (α := α) (v := fun x => t * v x) hr
    rw [klCycleSum_const_mul, hreq] at h1
    exact h1
  · refine (le_klBellmanOp_iff hp hB hu).mpr fun r hr => ?_
    rw [klCycleSum_const_mul]
    exact mul_le_mul_of_nonneg_left (klBellmanOp_le_klCycleSum hr) ht

lemma klBellmanOp_congr_on {p B u : ℕ} {c : ℤ} {α : ℝ} {v w : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B)
    (hvw : ∀ x ∈ coprimeModP p B, v x = w x) :
    klBellmanOp p c B α v u = klBellmanOp p c B α w u := by
  have hne := liftFiber_nonempty hp hB hu
  unfold klBellmanOp
  rw [dite_eq_left hne, dite_eq_left hne]
  refine Finset.inf'_congr hne rfl fun r _ => klCycleSum_congr_on ?_ r
  intro x hx
  exact hvw x (by simpa [show B + 1 - 1 = B by omega] using hx)

lemma klBellmanAdmissible_iff_klBellmanOp {p B : ℕ} {c : ℤ} {α ρ : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) :
    ρ ∈ klBellmanAdmissible p c B α ↔
      ∃ v : ℕ → ℝ, (∀ u ∈ coprimeModP p B, 0 < v u) ∧
        ∀ u ∈ coprimeModP p B, ρ * v u ≤ klBellmanOp p c B α v u := by
  constructor
  · rintro ⟨v, hv, hsub⟩
    exact ⟨v, hv, fun u hu => (le_klBellmanOp_iff hp hB hu).mpr fun r hr => by
      rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
      simpa [hrm] using hsub r hr_mem⟩
  · rintro ⟨v, hv, hsub⟩
    refine ⟨v, hv, fun r hr => ?_⟩
    have hmod : r % p ^ B ∈ coprimeModP p B := by
      simpa [show B + 1 - 1 = B by omega] using
        mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr
    exact (hsub _ hmod).trans (klBellmanOp_le_klCycleSum (mem_liftFiber_iff.mpr ⟨hr, rfl⟩))

/-- **Exact `2^{+j α}` scaling of `klBellmanOp` along every halving chain (`B ≥ 1`, any `v`):**
For every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`, `u ∈ entryBand p c B`, and
`j < orderOf (2 : ZMod p)`,
`(L_B v)(2^j u mod p^B) = 2^{j α} * (L_B v)(u)`. -/
theorem klBellmanOp_entry_mul2PowP_eq {p B j u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hj : j < orderOf (2 : ZMod p)) :
    klBellmanOp p c B α v (mul2PowP p B j u) =
      (2 : ℝ) ^ ((j : ℝ) * α) * klBellmanOp p c B α v u := by
  have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
  have hju_mem : mul2PowP p B j u ∈ coprimeModP p B := mul2PowP_mem hp hp_odd hB hu_mem
  have hbij := mul2PowP_steps_bij_liftFiber (j := j) hp hp_odd hB hu_mem
  have hpos : 0 < (2 : ℝ) ^ ((j : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
  apply le_antisymm
  · obtain ⟨r, hr, hreq⟩ := exists_eq_klBellmanOp hp hB hu_mem (c := c) (α := α) (v := v)
    have hmem_s : mul2PowP p (B + 1) j r ∈ liftFiber p B (mul2PowP p B j u) :=
      mul2PowP_steps_liftFiber_mem hp hp_odd hB hr
    have hle := klBellmanOp_le_klCycleSum (c := c) (α := α) (v := v) hmem_s
    rwa [klCycleSum_entry_mul2PowP_eq hp hp_odd hc hB hα hu hr hj, hreq] at hle
  · refine (le_klBellmanOp_iff hp hB hju_mem).mpr fun s hs => ?_
    rw [← hbij] at hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    rw [klCycleSum_entry_mul2PowP_eq hp hp_odd hc hB hα hu hr hj]
    exact mul_le_mul_of_nonneg_left (klBellmanOp_le_klCycleSum hr) hpos.le

/-- **Cone Invariance Theorem:** Whenever `klBellmanOp p c B α v` is strictly positive on
`coprimeModP p B`, it lies in `InHalvingCone p c B α`. -/
theorem klBellmanOp_mem_halvingCone_of_pos {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hpos : ∀ u ∈ coprimeModP p B, 0 < klBellmanOp p c B α v u) :
    InHalvingCone p c B α (klBellmanOp p c B α v) :=
  ⟨hpos, fun _ hu _ hj => klBellmanOp_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj⟩

/-- **Strict Cone Invariance:** If `InHalvingCone p c B α v` and `klBellmanOp p c B α v > 0`
on `coprimeModP p B`, then `InHalvingCone p c B α (klBellmanOp p c B α v)`. -/
theorem klBellmanOp_preserves_halvingCone {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hcone : InHalvingCone p c B α v)
    (hpos : ∀ u ∈ coprimeModP p B, 0 < klBellmanOp p c B α v u) :
    InHalvingCone p c B α (klBellmanOp p c B α v) := by
  have _ := hcone.1
  exact klBellmanOp_mem_halvingCone_of_pos hp hp_odd hc hB hα hpos

/-! ## 3. Entry-Band Lifting Isomorphism `entryLift`, Reduced Operator & Intertwining -/

/-- Exact uniqueness of the halving-chain exponent `j < orderOf (2 : ZMod p)` modulo `p`. -/
lemma halving_exp_unique {p j₁ j₂ : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (hj₁ : j₁ < orderOf (2 : ZMod p)) (hj₂ : j₂ < orderOf (2 : ZMod p))
    (hmod : (2 : ℤ) ^ j₁ * c ≡ (2 : ℤ) ^ j₂ * c [ZMOD (p : ℤ)]) :
    j₁ = j₂ := by
  have hlt_eq : ∀ a b : ℕ, a ≤ b → b < orderOf (2 : ZMod p) →
      (2 : ℤ) ^ a * c ≡ (2 : ℤ) ^ b * c [ZMOD (p : ℤ)] → a = b := by
    intro a b hab hb heq
    have hcop_c : IsCoprime (p : ℤ) c :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hc
    have hcop_2 : IsCoprime (p : ℤ) ((2 : ℤ) ^ a) :=
      coprime_p_two_pow_of_odd (by
        have : p ≠ 2 := by
          intro h2; subst h2
          have hd : orderOf (2 : ZMod 2) = 0 := by
            rw [orderOf_eq_zero_iff']
            intro n hn
            have : (2 : ZMod 2) = 0 := by decide
            rw [this, zero_pow (Nat.ne_of_gt hn)]; decide
          omega
        exact Nat.odd_iff.mp (hp.odd_of_ne_two this))
    have hsplit : (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab]
    have hmul : (2 : ℤ) ^ a * c * ((2 : ℤ) ^ (b - a) - 1) ≡ 0 [ZMOD (p : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ?_
      rcases Int.modEq_iff_dvd.mp heq with ⟨q, hq⟩
      exact ⟨-q, by rw [hsplit] at hq; linarith⟩
    have hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ (b - a) - 1) :=
      (hcop_2.mul_right hcop_c).dvd_of_dvd_mul_left (by simpa [Int.modEq_zero_iff_dvd] using hmul)
    have hz : (2 : ZMod p) ^ (b - a) = 1 := by
      have h0 : (((2 : ℤ) ^ (b - a) - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    by_contra hne
    have hle := Nat.le_of_dvd (by omega : 0 < b - a) (orderOf_dvd_of_pow_eq_one hz)
    omega
  rcases le_total j₁ j₂ with h | h
  · exact hlt_eq j₁ j₂ h hj₂ hmod
  · exact (hlt_eq j₂ j₁ h hj₁ hmod.symm).symm

/-- Exact lifting isomorphism `E : (E_B → ℝ) → (C_B → ℝ)` sending `h(u)` to `2^{j α} h(u)` on
`2^j u mod p^B` (`0 ≤ j < orderOf (2 : ZMod p)`) and `0` off `activeTwoCoset p c B`. -/
def entryLift (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (h : ℕ → ℝ) (w : ℕ) : ℝ :=
  if hex : ∃ j ∈ Finset.range (orderOf (2 : ZMod p)), (w : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)] then
    (2 : ℝ) ^ ((hex.choose : ℝ) * α) * h (div2PowP p B hex.choose w)
  else 0

/-- Exact evaluation of `entryLift` on any `mul2PowP p B j u` (`u ∈ entryBand`, `j < ord_p(2)`). -/
lemma entryLift_mul2PowP_eq {p B j u : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hu : u ∈ entryBand p c B) (hj : j < orderOf (2 : ZMod p)) :
    entryLift p c B α h (mul2PowP p B j u) = (2 : ℝ) ^ ((j : ℝ) * α) * h u := by
  have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
  have hu_mod : (u : ℤ) ≡ c [ZMOD (p : ℤ)] := (Finset.mem_filter.mp hu).2
  have hw_mod : (mul2PowP p B j u : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)] :=
    (mul2PowP_modEq_p hB).trans (hu_mod.mul_left ((2 : ℤ) ^ j))
  have hex : ∃ k ∈ Finset.range (orderOf (2 : ZMod p)),
      (mul2PowP p B j u : ℤ) ≡ (2 : ℤ) ^ k * c [ZMOD (p : ℤ)] :=
    ⟨j, Finset.mem_range.mpr hj, hw_mod⟩
  unfold entryLift
  rw [dite_eq_left hex]
  have hk_eq : hex.choose = j := halving_exp_unique hp hc
    (Finset.mem_range.mp hex.choose_spec.1) hj (hex.choose_spec.2.symm.trans hw_mod)
  rw [hk_eq, div2PowP_mul2PowP hp hp_odd hu_mem]

lemma entryLift_entry_eq {p B u : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hu : u ∈ entryBand p c B) :
    entryLift p c B α h u = h u := by
  have h1 := entryLift_mul2PowP_eq (j := 0) (α := α) (h := h) hp hp_odd hc hB hu
    (orderOf_two_mod_p_pos hp hp_odd)
  rw [mul2PowP_zero (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hu).1).1] at h1
  simpa using h1

lemma entryLift_eq_zero_of_not_mem_activeTwoCoset {p B w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hw : w ∈ coprimeModP p B) (hdead : w ∉ activeTwoCoset p c B) :
    entryLift p c B α h w = 0 := by
  unfold entryLift
  refine dite_eq_right fun hex => hdead (Finset.mem_filter.mpr ⟨hw, hex⟩)

/-- Every `w ∈ activeTwoCoset p c B` decomposes uniquely as `mul2PowP p B j u` with
`j < orderOf (2 : ZMod p)` and `u ∈ entryBand p c B`. -/
lemma mem_activeTwoCoset_decomp {p B w : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B)
    (hw : w ∈ activeTwoCoset p c B) :
    ∃ j : ℕ, j < orderOf (2 : ZMod p) ∧
      div2PowP p B j w ∈ entryBand p c B ∧
      mul2PowP p B j (div2PowP p B j w) = w := by
  rcases Finset.mem_filter.mp hw with ⟨hw_mem, j, hj_mem, hj_mod⟩
  refine ⟨j, Finset.mem_range.mp hj_mem, Finset.mem_filter.mpr ⟨div2PowP_mem hp hp_odd hB hw_mem, ?_⟩,
    mul2PowP_div2PowP hp hp_odd hw_mem⟩
  have h1 := div2PowP_modEq_mul_two_p (j := j) hp hp_odd hB hw_mem
  have h2 : (2 : ℤ) ^ j * (div2PowP p B j w : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)] := h1.trans hj_mod
  rcases Int.modEq_iff_dvd.mp h2 with ⟨q, hq⟩
  exact Int.modEq_iff_dvd.mpr ((coprime_p_two_pow_of_odd hp_odd).dvd_of_dvd_mul_left ⟨q, by linarith⟩)

lemma entryLift_pos_on_active {p B w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hh : ∀ u ∈ entryBand p c B, 0 < h u) (hw : w ∈ activeTwoCoset p c B) :
    0 < entryLift p c B α h w := by
  obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hw
  rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc hB hu hj]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hh _ hu)

lemma entryLift_nonneg {p B w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hh : ∀ u ∈ entryBand p c B, 0 ≤ h u) (hw : w ∈ coprimeModP p B) :
    0 ≤ entryLift p c B α h w := by
  by_cases hact : w ∈ activeTwoCoset p c B
  · obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hact
    rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc hB hu hj]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hh _ hu)
  · rw [entryLift_eq_zero_of_not_mem_activeTwoCoset hw hact]

lemma entryLift_const_mul {p B w : ℕ} {c : ℤ} {α t : ℝ} {h : ℕ → ℝ} :
    entryLift p c B α (fun u => t * h u) w = t * entryLift p c B α h w := by
  unfold entryLift
  split_ifs <;> ring

lemma entryLift_mono {p B w : ℕ} {c : ℤ} {α : ℝ} {h₁ h₂ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hle : ∀ u ∈ entryBand p c B, h₁ u ≤ h₂ u) (hw : w ∈ coprimeModP p B) :
    entryLift p c B α h₁ w ≤ entryLift p c B α h₂ w := by
  by_cases hact : w ∈ activeTwoCoset p c B
  · obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hact
    rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc hB hu hj,
        entryLift_mul2PowP_eq hp hp_odd hc hB hu hj]
    exact mul_le_mul_of_nonneg_left (hle _ hu) (Real.rpow_nonneg (by norm_num) _)
  · rw [entryLift_eq_zero_of_not_mem_activeTwoCoset hw hact,
        entryLift_eq_zero_of_not_mem_activeTwoCoset hw hact]

lemma entryLift_eq_self_of_cone {p B w : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hcone : ∀ u ∈ entryBand p c B, ∀ j : ℕ, j < orderOf (2 : ZMod p) →
      v (mul2PowP p B j u) = (2 : ℝ) ^ ((j : ℝ) * α) * v u)
    (hw : w ∈ activeTwoCoset p c B) :
    entryLift p c B α v w = v w := by
  obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hw
  rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc hB hu hj, hcone _ hu j hj]

/-- Compressed entry-band Bellman operator `L_{entry, B} = R ∘ L_B ∘ E`. -/
def klEntryBellmanOp (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (h : ℕ → ℝ) (u : ℕ) : ℝ :=
  klBellmanOp p c B α (entryLift p c B α h) u

/-- **Exact Intertwining (`E ∘ L_{entry, B} = L_B ∘ E` on `activeTwoCoset p c B`):**
For every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`, and arbitrary `h : ℕ → ℝ`,
`L_B(E(h))(w) = E(L_{entry, B}(h))(w)` on all of `activeTwoCoset p c B`. -/
theorem klBellmanOp_entryLift_intertwining {p B w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hw : w ∈ activeTwoCoset p c B) :
    klBellmanOp p c B α (entryLift p c B α h) w =
      entryLift p c B α (klEntryBellmanOp p c B α h) w := by
  obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hw
  rw [← hrew, klBellmanOp_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj,
      entryLift_mul2PowP_eq hp hp_odd hc hB hu hj]
  rfl

lemma klEntryBellmanOp_nonneg {p B u : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hh : ∀ x ∈ entryBand p c B, 0 ≤ h x) :
    0 ≤ klEntryBellmanOp p c B α h u :=
  klBellmanOp_nonneg hp hB hα (Finset.mem_filter.mp hu).1
    fun _ hw => entryLift_nonneg hp hp_odd hc hB hh hw

lemma klEntryBellmanOp_mono {p B u : ℕ} {c : ℤ} {α : ℝ} {h₁ h₂ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hle : ∀ x ∈ entryBand p c B, h₁ x ≤ h₂ x) :
    klEntryBellmanOp p c B α h₁ u ≤ klEntryBellmanOp p c B α h₂ u :=
  klBellmanOp_mono hp hB hα (Finset.mem_filter.mp hu).1
    fun _ hw => entryLift_mono hp hp_odd hc hB hle hw

lemma klEntryBellmanOp_const_mul {p B u : ℕ} {c : ℤ} {α t : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (ht : 0 ≤ t) (hu : u ∈ entryBand p c B) :
    klEntryBellmanOp p c B α (fun x => t * h x) u = t * klEntryBellmanOp p c B α h u := by
  unfold klEntryBellmanOp
  have hfun : entryLift p c B α (fun x => t * h x) = fun w => t * entryLift p c B α h w := by
    funext w; exact entryLift_const_mul
  rw [hfun]
  exact klBellmanOp_const_mul hp hB ht (Finset.mem_filter.mp hu).1

/-! ## 4. Exact `(p - 1)×` Cardinality Compression -/

/-- Exact coset-slice cardinality identity:
`(activeTwoCoset p c B).card = orderOf (2 : ZMod p) * (entryBand p c B).card`. -/
theorem activeTwoCoset_card_eq {p B : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    (activeTwoCoset p c B).card = orderOf (2 : ZMod p) * (entryBand p c B).card := by
  set d := orderOf (2 : ZMod p)
  have heq : activeTwoCoset p c B =
      (Finset.range d).biUnion (fun j => (entryBand p c B).image (mul2PowP p B j)) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hw
      exact ⟨j, hj, div2PowP p B j w, hu, hrew⟩
    · rintro ⟨j, hj, u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
      exact Finset.mem_filter.mpr ⟨mul2PowP_mem hp hp_odd hB hu_mem, j, Finset.mem_range.mpr hj,
        (mul2PowP_modEq_p hB).trans (hu_mod.mul_left ((2 : ℤ) ^ j))⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ)
      (fun j => (entryBand p c B).image (mul2PowP p B j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, heqw⟩
    have hm₁ := (mul2PowP_modEq_p (p := p) (k := B) (j := j₁) (r := u₁) hB).trans
      ((Finset.mem_filter.mp hu₁).2.mul_left ((2 : ℤ) ^ j₁))
    have hm₂ := (mul2PowP_modEq_p (p := p) (k := B) (j := j₂) (r := u₂) hB).trans
      ((Finset.mem_filter.mp hu₂).2.mul_left ((2 : ℤ) ^ j₂))
    rw [heqw] at hm₂
    exact hne (halving_exp_unique hp hc (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
      (hm₁.symm.trans hm₂))
  have hinj : ∀ j : ℕ, ((entryBand p c B).image (mul2PowP p B j)).card = (entryBand p c B).card :=
    fun j => Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heqw => by
      have h := congrArg (div2PowP p B j) heqw
      rwa [div2PowP_mul2PowP hp hp_odd (Finset.mem_filter.mp hu₁).1,
           div2PowP_mul2PowP hp hp_odd (Finset.mem_filter.mp hu₂).1] at h
  rw [heq, Finset.card_biUnion hdisj]
  simp only [hinj, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact `(p - 1)×` state-space compression for primitive-root odd primes (`p = 3, 5, ...`). -/
theorem coprimeModP_card_eq_mul_entryBand {p B : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    (coprimeModP p B).card = (p - 1) * (entryBand p c B).card := by
  rw [← activeTwoCoset_eq_coprimeModP_of_primRoot hp hp_odd hc hB hprim,
      activeTwoCoset_card_eq hp hp_odd hc hB, hprim]

/-- Exact entry-band cardinality `(entryBand p c B).card = p^(B - 1)` for primitive-root primes. -/
theorem entryBand_card_eq_pow {p B : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    (entryBand p c B).card = p ^ (B - 1) := by
  have h1 := coprimeModP_card_eq_mul_entryBand hp hp_odd hc hB hprim
  rw [card_coprimeModP_eq_totient hp hB, Nat.totient_prime_pow hp (by omega : 0 < B), mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega : 0 < p - 1) h1.symm

/-- At `B = 1` (`w17b`/`w18c` level `B = 2`), `entryBand p c 1` is the singleton `{(c % p).toNat}`. -/
lemma entryBand_one_eq_singleton {p : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) :
    entryBand p c 1 = {(c % (p : ℤ)).toNat} := by
  set u₀ : ℕ := (c % (p : ℤ)).toNat
  have hu₀_eq : (u₀ : ℤ) = c % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg c (by exact_mod_cast hp.ne_zero))
  have hu₀_lt : u₀ < p := by
    exact_mod_cast (hu₀_eq ▸ Int.emod_lt_of_pos c (by exact_mod_cast hp.pos) : (u₀ : ℤ) < (p : ℤ))
  ext u
  simp only [entryBand, Finset.mem_filter, coprimeModP_mem_iff, pow_one, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hlt, _⟩, hmod⟩
    have hnat : u % p = u₀ := by
      have hm : (u : ℤ) % (p : ℤ) = c % (p : ℤ) := hmod
      rw [← hu₀_eq] at hm
      exact_mod_cast hm
    rwa [Nat.mod_eq_of_lt hlt] at hnat
  · rintro rfl
    have hmod : (u₀ : ℤ) ≡ c [ZMOD (p : ℤ)] := by rw [hu₀_eq]; exact Int.mod_modEq c (p : ℤ)
    refine ⟨⟨hu₀_lt, fun hz => ?_⟩, hmod⟩
    have hd_u : (p : ℤ) ∣ (u₀ : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
    rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
    rcases hd_u with ⟨t, ht⟩
    exact hc ⟨t + q, by linarith⟩

end

end CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase

-- APAF Bioinformatics | KrasikovEntryBandBellmanConeInvarianceBase.lean | Approved | 2026-12-26
