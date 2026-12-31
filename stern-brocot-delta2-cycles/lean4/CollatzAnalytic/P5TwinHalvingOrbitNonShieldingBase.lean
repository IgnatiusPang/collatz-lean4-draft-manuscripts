/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovMdpLiftDualityCore
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.TwinRootElementaryBoundsBase

/-!
# Mod-25 Halving-Orbit Non-Shielding for the `5x + 1` Twin-Root Operator (`SB #754`, Pillar 2)

Proves unconditionally (`0` custom axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats`/`maxRecDepth` overrides; zero `MeasureTheory`, zero `Padic`, zero legacy hubs)
for the odd prime `p = 5`, `c = 1`:

1. **Mod-25 odd-child image and zero-`dualCP` lemmas** (`k ≥ 2`):
   `oddChildModP 5 1 k r₀ % 25 ∈ {3, 8, 18, 23}` for all `r₀ ∈ coprimeModP 5 (k - 1)`, so
   `dualCP 5 1 k f s = 0` whenever `s % 25 ∉ {3, 8, 18, 23}`.
2. **Exact 6-step and 7-step halving-orbit non-shielding identities** (`k ≥ 2`, `α > 0`):
   along the doubling orbit `11, 22, 19, 13, 1, 2, 4 mod 25`, `dualCP = 0` for all `j < 7`,
   yielding exact identities `A(2^6 r) = 2^(6α) A(r)` (landing at `4 mod 25 ∈ p5CoarseBulk25 k`)
   and `A(2^7 r) = 2^(7α) A(r)` (landing at `8 mod 25`), plus specialisations to
   `normalizedSyracuseDensity 5 1 α M` and `hStatIter 5 1 α M` for all `M ≥ 1`.
3. **Global-minimiser entry confinement and unconditional coarse-bulk non-shielding**:
   every strictly positive global minimiser of `klCycleSum 5 1 k α f` lies in
   `{6, 11, 16, 21} mod 25`, and for every `M ≥ 1, α > 0`, `p5CoarseBulk25 (1 + M)` contains a
   point bounded above by `2^(6α)` times the global minimum.
4. **Pure-kernel rational bracket** (zero `native_decide`):
   `6509/10000 < twinRootS 5 < 6510/10000` and `1498/100 < 2^(6 * twinRootS 5) < 1499/100`.
5. **Stationary level-1 positivity, comparability, and `M = 1` (`11 -> 4`) non-vacuity witness**.

Attribution: `rStation collatz_489, collatz_491` (`cassian_mahler`) establishes the prose
`5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

noncomputable section

open scoped BigOperators Classical
open Real Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore

/-! ## 1. Mod-25 Odd-Child Image and Zero-`dualCP` Lemmas -/

/-- Mod-25 residue classes hit by `oddChildModP 5 1 k` for all `k ≥ 2`. -/
def p5Mod25HitSet : Finset ℕ := {3, 8, 18, 23}

/-- Mod-25 entry residue classes (`2 * hit mod 25`) containing any positive global minimiser. -/
def p5Mod25EntrySet : Finset ℕ := {6, 11, 16, 21}

/-- Coarse mod-25 bulk excluding only the two trapped entry/mid-orbit classes `11` and `13`. -/
def p5CoarseBulk25 (k : ℕ) : Finset ℕ :=
  (coprimeModP 5 k).filter (fun w => w % 25 ≠ 11 ∧ w % 25 ≠ 13)

private lemma dvd_25_five_pow {k : ℕ} (hk : 2 ≤ k) : (25 : ℕ) ∣ 5 ^ k := by
  have h := Nat.pow_dvd_pow 5 hk
  norm_num at h
  exact h

private lemma mul2PowP_five_mod25 {k j r : ℕ} (hk : 2 ≤ k) :
    mul2PowP 5 k j r % 25 = (2 ^ j * (r % 25)) % 25 := by
  unfold mul2PowP
  rw [Nat.mod_mod_of_dvd _ (dvd_25_five_pow hk), Nat.mul_mod_mod]

private lemma oddChildModP_five_two_mul_mod25 {k r₀ : ℕ} (hk : 2 ≤ k) :
    (2 * oddChildModP 5 1 k r₀) % 25 = (5 * r₀ + 1) % 25 := by
  have h25_dvd : (25 : ℤ) ∣ ((5 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_25_five_pow hk
  have hc := oddChildModP_cast_eq (1 : ℤ) (by decide : Nat.Prime 5) r₀ (k := k)
  have hinv : (2 : ℤ) * (((5 ^ k + 1) / 2 : ℕ) : ℤ) = ((5 ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p (by decide : 5 % 2 = 1) (k := k)
  have h1 : (oddChildModP 5 1 k r₀ : ℤ) ≡
      ((5 : ℤ) * (r₀ : ℤ) + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD 25] := by
    have hpk : (oddChildModP 5 1 k r₀ : ℤ) ≡
        ((5 : ℤ) * (r₀ : ℤ) + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((5 ^ k : ℕ) : ℤ)] := by
      rw [hc]; exact Int.mod_modEq _ _
    exact hpk.of_dvd h25_dvd
  have h2 := h1.mul_left 2
  have hrew : (2 : ℤ) * (((5 : ℤ) * (r₀ : ℤ) + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ)) =
      ((5 : ℤ) * (r₀ : ℤ) + 1) * ((5 ^ k : ℕ) : ℤ) + ((5 : ℤ) * (r₀ : ℤ) + 1) := by
    rw [mul_left_comm, hinv]; ring
  rw [hrew] at h2
  have h3 : ((5 : ℤ) * (r₀ : ℤ) + 1) * ((5 ^ k : ℕ) : ℤ) + ((5 : ℤ) * (r₀ : ℤ) + 1) ≡
      (5 : ℤ) * (r₀ : ℤ) + 1 [ZMOD 25] := by
    rw [Int.modEq_iff_dvd]
    rcases h25_dvd with ⟨t, ht⟩
    exact ⟨-((5 : ℤ) * (r₀ : ℤ) + 1) * t, by rw [ht]; ring⟩
  have hZ : ((2 : ℤ) * (oddChildModP 5 1 k r₀ : ℤ)) % 25 = ((5 : ℤ) * (r₀ : ℤ) + 1) % 25 :=
    h2.trans h3
  exact_mod_cast hZ

/-- For every `k ≥ 2` and `r₀ ∈ coprimeModP 5 (k - 1)`, `oddChildModP 5 1 k r₀ % 25 ∈ {3, 8, 18, 23}`. -/
theorem oddChildModP_five_mod25_mem_hitSet :
    ∀ k : ℕ, 2 ≤ k → ∀ r₀ ∈ coprimeModP 5 (k - 1),
      oddChildModP 5 1 k r₀ % 25 ∈ p5Mod25HitSet := by
  intro k hk r₀ hr₀
  have hr5 : r₀ % 5 ≠ 0 := (coprimeModP_mem_iff.mp hr₀).2
  have h2m := oddChildModP_five_two_mul_mod25 (r₀ := r₀) hk
  simp only [p5Mod25HitSet, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- For every `k ≥ 2`, `dualCP 5 1 k f s = 0` whenever `s % 25 ∉ {3, 8, 18, 23}`. -/
theorem dualCP_five_eq_zero_of_not_hit :
    ∀ k : ℕ, 2 ≤ k → ∀ (f : ℕ → ℝ) (s : ℕ),
      s % 25 ∉ p5Mod25HitSet → dualCP 5 1 k f s = 0 := by
  intro k hk f s hs
  unfold dualCP
  refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
  split_ifs with heq
  · exfalso
    have hhit := oddChildModP_five_mod25_mem_hitSet k hk r₀ hr₀
    rw [heq] at hhit
    exact hs hhit
  · rfl

/-! ## 2. Exact 6-Step and 7-Step Halving-Orbit Non-Shielding Identities -/

private lemma klCycleSum_mul2ModP_of_dualCP_zero {k : ℕ} {α : ℝ}
    (hα : 0 < α) (f : ℕ → ℝ) {s : ℕ} (hs : s ∈ coprimeModP 5 k)
    (h0 : dualCP 5 1 k f s = 0) :
    klCycleSum 5 1 k α f (mul2ModP 5 k s) = (2 : ℝ) ^ α * klCycleSum 5 1 k α f s := by
  have hrec := klCycleSum_exact_recurrence (p := 5) (c := 1) (by decide) (by decide) hα f hs
  rw [h0, mul_zero, add_zero] at hrec
  have hm := congrArg ((2 : ℝ) ^ α * ·) hrec
  have hcancel : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, hcancel, one_mul] at hm
  exact hm.symm

private lemma klCycleSum_mul2PowP_of_dualCP_zero {k : ℕ} {α : ℝ}
    (hα : 0 < α) (f : ℕ → ℝ) {r : ℕ} (hr : r ∈ coprimeModP 5 k) :
    ∀ n : ℕ, (∀ j < n, dualCP 5 1 k f (mul2PowP 5 k j r) = 0) →
      klCycleSum 5 1 k α f (mul2PowP 5 k n r) =
        (2 : ℝ) ^ ((n : ℝ) * α) * klCycleSum 5 1 k α f r
  | 0, _ => by simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  | n + 1, hzero => by
      have ih := klCycleSum_mul2PowP_of_dualCP_zero hα f hr n (fun j hj => hzero j (by omega))
      have hsn : mul2PowP 5 k n r ∈ coprimeModP 5 k :=
        mul2PowP_mem (by decide) (by decide) hr
      have hstep := klCycleSum_mul2ModP_of_dualCP_zero hα f hsn (hzero n (by omega))
      have hnext : mul2ModP 5 k (mul2PowP 5 k n r) = mul2PowP 5 k (n + 1) r := by
        unfold mul2ModP mul2PowP
        rw [Nat.mul_mod_mod, pow_succ', mul_assoc]
      rw [hnext, ih, ← mul_assoc] at hstep
      have hpow : (2 : ℝ) ^ α * (2 : ℝ) ^ ((n : ℝ) * α) = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rwa [hpow] at hstep

/-- Exact 6-step and 7-step halving-orbit non-shielding identity starting from `r % 25 = 11`.
Along `11, 22, 19, 13, 1, 2, 4 mod 25`, `dualCP = 0`; step 6 lands in `4 mod 25` and step 7 in
`8 mod 25`. -/
theorem halving_orbit_six_step_exact_identity :
    ∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, 0 < α → ∀ (f : ℕ → ℝ) (r : ℕ),
      r ∈ coprimeModP 5 k → r % 25 = 11 →
        (∀ j < 7, dualCP 5 1 k f (mul2PowP 5 k j r) = 0) ∧
        mul2PowP 5 k 6 r ∈ coprimeModP 5 k ∧
        mul2PowP 5 k 6 r % 25 = 4 ∧
        klCycleSum 5 1 k α f (mul2PowP 5 k 6 r) = (2 : ℝ) ^ (6 * α) * klCycleSum 5 1 k α f r ∧
        klCycleSum 5 1 k α f (mul2PowP 5 k 7 r) = (2 : ℝ) ^ (7 * α) * klCycleSum 5 1 k α f r := by
  intro k hk α hα f r hr hr11
  have hzero7 : ∀ j < 7, dualCP 5 1 k f (mul2PowP 5 k j r) = 0 := by
    intro j hj
    refine dualCP_five_eq_zero_of_not_hit k hk f _ ?_
    rw [mul2PowP_five_mod25 hk, hr11]
    interval_cases j <;> decide
  have hm6 : mul2PowP 5 k 6 r ∈ coprimeModP 5 k :=
    mul2PowP_mem (by decide) (by decide) hr
  have hmod6 : mul2PowP 5 k 6 r % 25 = 4 := by
    rw [mul2PowP_five_mod25 hk, hr11]
    decide
  have heq6 := klCycleSum_mul2PowP_of_dualCP_zero hα f hr 6 (fun j hj => hzero7 j (by omega))
  have heq7 := klCycleSum_mul2PowP_of_dualCP_zero hα f hr 7 hzero7
  norm_num at heq6 heq7
  exact ⟨hzero7, hm6, hmod6, heq6, heq7⟩

/-- Specialisation of the exact 6-step halving-orbit identity to `normalizedSyracuseDensity`
and `hStatIter` for all `M ≥ 1` and `α > 0`. -/
theorem normalized_and_hStatIter_halving_orbit_exact :
    ∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α → ∀ r ∈ coprimeModP 5 (1 + M), r % 25 = 11 →
      normalizedSyracuseDensity 5 1 α M (mul2PowP 5 (1 + M) 6 r) =
        (2 : ℝ) ^ (6 * α) * normalizedSyracuseDensity 5 1 α M r ∧
      hStatIter 5 1 α M (mul2PowP 5 (1 + M) 6 r) =
        (2 : ℝ) ^ (6 * α) * hStatIter 5 1 α M r := by
  intro M hM α hα r hr hr11
  cases M with
  | zero => omega
  | succ m =>
      have hk : 2 ≤ 1 + (m + 1) := by omega
      have hspec : ∀ f : ℕ → ℝ,
          klLiftIter 5 1 α 1 f (m + 1) (mul2PowP 5 (1 + (m + 1)) 6 r) /
              (kirchhoffLamP 5 α) ^ (m + 1) =
            (2 : ℝ) ^ (6 * α) *
              (klLiftIter 5 1 α 1 f (m + 1) r / (kirchhoffLamP 5 α) ^ (m + 1)) := by
        intro f
        have hstep := (halving_orbit_six_step_exact_identity (1 + (m + 1)) hk α hα
          (klLiftIter 5 1 α 1 f m) r hr hr11).2.2.2.1
        change klCycleSum 5 1 (1 + m + 1) α (klLiftIter 5 1 α 1 f m) (mul2PowP 5 (1 + (m + 1)) 6 r) /
            (kirchhoffLamP 5 α) ^ (m + 1) =
          (2 : ℝ) ^ (6 * α) *
            (klCycleSum 5 1 (1 + m + 1) α (klLiftIter 5 1 α 1 f m) r /
              (kirchhoffLamP 5 α) ^ (m + 1))
        rw [show 1 + m + 1 = 1 + (m + 1) by omega, hstep]
        ring
      exact ⟨hspec (fun _ => 1), hspec (h1Stat 5 α)⟩

/-! ## 3. Global-Minimiser Entry Confinement and Unconditional Coarse-Bulk Non-Shielding -/

private def mulInv2ModP (p k r : ℕ) : ℕ :=
  (r * ((p ^ k + 1) / 2)) % p ^ k

private lemma mulInv2ModP_mem_and_mul2 {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) :
    mulInv2ModP p k r ∈ coprimeModP p k ∧ mul2ModP p k (mulInv2ModP p k r) = r := by
  have hr_lt : r < p ^ k := (coprimeModP_mem_iff.mp hr).1
  have hr_mod : r % p ≠ 0 := (coprimeModP_mem_iff.mp hr).2
  have h2inv : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := two_mul_inv2_pow_p hp_odd (k := k)
  have hmul2 : mul2ModP p k (mulInv2ModP p k r) = r := by
    unfold mul2ModP mulInv2ModP
    rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm 2 r, mul_assoc, h2inv,
      mul_add, mul_one, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  refine ⟨?_, hmul2⟩
  rw [coprimeModP_mem_iff]
  refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
  intro h0
  have hk0 : k ≠ 0 := by
    intro hk; subst hk; simp at hr_lt; subst hr_lt; exact hr_mod rfl
  have h20 : (2 * mulInv2ModP p k r) % p = 0 := by rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
  have hm := congrArg (· % p) hmul2
  unfold mul2ModP at hm
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p hk0), h20] at hm
  exact hr_mod hm.symm

/-- Any strictly positive global minimiser of `klCycleSum 5 1 k α f` lies in `{6, 11, 16, 21} mod 25`. -/
theorem p5_global_min_entry_confinement :
    ∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, 0 < α → ∀ f : ℕ → ℝ,
      (∀ u ∈ coprimeModP 5 (k - 1), 0 ≤ f u) →
      ∀ r_min ∈ coprimeModP 5 k,
        (∀ r ∈ coprimeModP 5 k, klCycleSum 5 1 k α f r_min ≤ klCycleSum 5 1 k α f r) →
        0 < klCycleSum 5 1 k α f r_min →
        r_min % 25 ∈ p5Mod25EntrySet := by
  intro k hk α hα f _ r_min hr_min hmin hpos
  by_contra hnot
  obtain ⟨hprev_mem, hmul2⟩ := mulInv2ModP_mem_and_mul2 (p := 5) (by decide) (by decide) hr_min
  set prev := mulInv2ModP 5 k r_min
  have h2prev : (2 * prev) % 25 = r_min % 25 := by
    have := congrArg (· % 25) hmul2
    unfold mul2ModP at this
    rwa [Nat.mod_mod_of_dvd _ (dvd_25_five_pow hk)] at this
  have hprev_not_hit : prev % 25 ∉ p5Mod25HitSet := by
    intro hhit
    apply hnot
    simp only [p5Mod25HitSet, Finset.mem_insert, Finset.mem_singleton] at hhit
    simp only [p5Mod25EntrySet, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h0 : dualCP 5 1 k f prev = 0 := dualCP_five_eq_zero_of_not_hit k hk f prev hprev_not_hit
  have hrec := klCycleSum_exact_recurrence (p := 5) (c := 1) (by decide) (by decide) hα f hprev_mem
  rw [hmul2, h0, mul_zero, add_zero] at hrec
  have hlt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlt : klCycleSum 5 1 k α f prev < klCycleSum 5 1 k α f r_min := by
    rw [hrec]; nlinarith
  exact (not_lt_of_ge (hmin prev hprev_mem)) hlt

private lemma coarse_bulk_from_min {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 < α)
    (f : ℕ → ℝ) (hf_nn : ∀ u ∈ coprimeModP 5 (k - 1), 0 ≤ f u)
    {r_min : ℕ} (hr_min : r_min ∈ coprimeModP 5 k) :
    ∃ w ∈ p5CoarseBulk25 k,
      klCycleSum 5 1 k α f w ≤ (2 : ℝ) ^ (6 * α) * klCycleSum 5 1 k α f r_min := by
  have hval_nn : 0 ≤ klCycleSum 5 1 k α f r_min :=
    klCycleSum_nonneg (p := 5) (by decide) hα hf_nn r_min
  by_cases h11 : r_min % 25 = 11
  · obtain ⟨_, hm6, hmod6, heq6, _⟩ :=
      halving_orbit_six_step_exact_identity k hk α hα f r_min hr_min h11
    exact ⟨mul2PowP 5 k 6 r_min,
      Finset.mem_filter.mpr ⟨hm6, by omega, by omega⟩, heq6.le⟩
  · by_cases h13 : r_min % 25 = 13
    · have h0 : dualCP 5 1 k f r_min = 0 :=
        dualCP_five_eq_zero_of_not_hit k hk f r_min (by simp [p5Mod25HitSet, h13])
      have hm1 : mul2ModP 5 k r_min ∈ coprimeModP 5 k :=
        mul2ModP_mem (by decide) (by decide) hr_min
      have hmod1 : mul2ModP 5 k r_min % 25 = 1 := by
        unfold mul2ModP
        rw [Nat.mod_mod_of_dvd _ (dvd_25_five_pow hk), Nat.mul_mod, h13]
      have heq1 := klCycleSum_mul2ModP_of_dualCP_zero hα f hr_min h0
      have hpow_le : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (6 * α) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact ⟨mul2ModP 5 k r_min, Finset.mem_filter.mpr ⟨hm1, by omega, by omega⟩, by
        rw [heq1]; exact mul_le_mul_of_nonneg_right hpow_le hval_nn⟩
    · have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * α) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      exact ⟨r_min, Finset.mem_filter.mpr ⟨hr_min, h11, h13⟩, by nlinarith⟩

private lemma h1Stat_five_eval_and_pos {α : ℝ} (hα : 0 < α) :
    let den := (1 - (2 : ℝ) ^ (-(4 : ℝ) * α)) * kirchhoffLamP 5 α
    0 < den ∧
    h1Stat 5 α 1 = den⁻¹ * ((2 : ℝ) ^ (-3 * α) * ((5 : ℝ) / 2) ^ α) ∧
    h1Stat 5 α 2 = den⁻¹ * ((2 : ℝ) ^ (-2 * α) * ((5 : ℝ) / 2) ^ α) ∧
    h1Stat 5 α 4 = den⁻¹ * ((2 : ℝ) ^ (-α) * ((5 : ℝ) / 2) ^ α) ∧
    h1Stat 5 α 3 = den⁻¹ * (((5 : ℝ) / 2) ^ α) ∧
    (∀ r ∈ coprimeModP 5 1, 0 < h1Stat 5 α r) := by
  intro den
  have hden_pos : 0 < den := mul_pos
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -(4 : ℝ) * α < 0)])
    (kirchhoffLamP_pos (by decide) hα)
  have h1 : h1Stat 5 α 1 = den⁻¹ * ((2 : ℝ) ^ (-3 * α) * ((5 : ℝ) / 2) ^ α) := by
    unfold h1Stat; dsimp only [den]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  have h2 : h1Stat 5 α 2 = den⁻¹ * ((2 : ℝ) ^ (-2 * α) * ((5 : ℝ) / 2) ^ α) := by
    unfold h1Stat; dsimp only [den]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  have h4 : h1Stat 5 α 4 = den⁻¹ * ((2 : ℝ) ^ (-α) * ((5 : ℝ) / 2) ^ α) := by
    unfold h1Stat; dsimp only [den]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  have h3 : h1Stat 5 α 3 = den⁻¹ * (((5 : ℝ) / 2) ^ α) := by
    unfold h1Stat; dsimp only [den]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  have hpos_all : ∀ r ∈ coprimeModP 5 1, 0 < h1Stat 5 α r := by
    intro r hr
    rw [coprimeModP_mem_iff] at hr
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by norm_num at hr; omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · rw [h1]; positivity
    · rw [h2]; positivity
    · rw [h3]; positivity
    · rw [h4]; positivity
  exact ⟨hden_pos, h1, h2, h4, h3, hpos_all⟩

/-- Unconditional coarse-bulk non-shielding for both `normalizedSyracuseDensity 5 1 α M` and
`hStatIter 5 1 α M` across all `M ≥ 1` and `α > 0`. -/
theorem p5_coarse_bulk_non_shielding_unconditional :
    ∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
      (∃ w ∈ p5CoarseBulk25 (1 + M),
        normalizedSyracuseDensity 5 1 α M w ≤ (2 : ℝ) ^ (6 * α) * minSyracuseDensity 5 1 α M) ∧
      (∀ r_min ∈ coprimeModP 5 (1 + M), r_min % 25 = 11 →
        (∀ r ∈ coprimeModP 5 (1 + M), hStatIter 5 1 α M r_min ≤ hStatIter 5 1 α M r) →
        mul2PowP 5 (1 + M) 6 r_min ∈ p5CoarseBulk25 (1 + M) ∧
        mul2PowP 5 (1 + M) 6 r_min % 25 = 4 ∧
        hStatIter 5 1 α M (mul2PowP 5 (1 + M) 6 r_min) = (2 : ℝ) ^ (6 * α) * hStatIter 5 1 α M r_min) ∧
      (∀ r_min ∈ coprimeModP 5 (1 + M),
        (∀ r ∈ coprimeModP 5 (1 + M), hStatIter 5 1 α M r_min ≤ hStatIter 5 1 α M r) →
        ∃ w ∈ p5CoarseBulk25 (1 + M),
          hStatIter 5 1 α M w ≤ (2 : ℝ) ^ (6 * α) * hStatIter 5 1 α M r_min) := by
  intro M hM α hα
  cases M with
  | zero => omega
  | succ m =>
      have hk : 2 ≤ 1 + (m + 1) := by omega
      have hlam_pow_pos : 0 < (kirchhoffLamP 5 α) ^ (m + 1) :=
        pow_pos (kirchhoffLamP_pos (by decide) hα) (m + 1)
      have hne := coprimeModP_nonempty (by decide : Nat.Prime 5) (by omega : 1 ≤ 1 + (m + 1))
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨r_min, hr_min, heq_min⟩ :=
          Finset.exists_mem_eq_inf' hne (normalizedSyracuseDensity 5 1 α (m + 1))
        have hmin_eq : minSyracuseDensity 5 1 α (m + 1) =
            normalizedSyracuseDensity 5 1 α (m + 1) r_min := by
          rw [minSyracuseDensity_eq_inf' (by decide : Nat.Prime 5), heq_min]
        have hf_nn : ∀ u ∈ coprimeModP 5 (1 + (m + 1) - 1),
            0 ≤ klLiftIter 5 1 α 1 (fun _ => 1) m u := fun u hu =>
          klLiftIter_nonneg_on (by decide) hα (fun _ _ => by norm_num) m u
            (by simpa [show 1 + (m + 1) - 1 = 1 + m by omega] using hu)
        obtain ⟨w, hw, hle⟩ := coarse_bulk_from_min hk hα
          (klLiftIter 5 1 α 1 (fun _ => 1) m) hf_nn hr_min
        refine ⟨w, hw, ?_⟩
        rw [hmin_eq]
        unfold normalizedSyracuseDensity
        have hd := div_le_div_of_nonneg_right hle hlam_pow_pos.le
        change klCycleSum 5 1 (1 + m + 1) α (klLiftIter 5 1 α 1 (fun _ => 1) m) w /
            (kirchhoffLamP 5 α) ^ (m + 1) ≤
          (2 : ℝ) ^ (6 * α) *
            (klCycleSum 5 1 (1 + m + 1) α (klLiftIter 5 1 α 1 (fun _ => 1) m) r_min /
              (kirchhoffLamP 5 α) ^ (m + 1))
        rw [show 1 + m + 1 = 1 + (m + 1) by omega]
        linarith [show (2 : ℝ) ^ (6 * α) * klCycleSum 5 1 (1 + (m + 1)) α
            (klLiftIter 5 1 α 1 (fun _ => 1) m) r_min / (kirchhoffLamP 5 α) ^ (m + 1) =
          (2 : ℝ) ^ (6 * α) * (klCycleSum 5 1 (1 + (m + 1)) α
            (klLiftIter 5 1 α 1 (fun _ => 1) m) r_min / (kirchhoffLamP 5 α) ^ (m + 1)) by ring]
      · intro r_min hr_min h11 _
        have hm6 : mul2PowP 5 (1 + (m + 1)) 6 r_min ∈ coprimeModP 5 (1 + (m + 1)) :=
          mul2PowP_mem (by decide) (by decide) hr_min
        have hmod6 : mul2PowP 5 (1 + (m + 1)) 6 r_min % 25 = 4 := by
          rw [mul2PowP_five_mod25 hk, h11]
          decide
        have heq := (normalized_and_hStatIter_halving_orbit_exact (m + 1) (by omega) α hα r_min
          hr_min h11).2
        exact ⟨Finset.mem_filter.mpr ⟨hm6, by omega, by omega⟩, hmod6, heq⟩
      · intro r_min hr_min _
        have h1_pos := (h1Stat_five_eval_and_pos hα).2.2.2.2.2
        have hf_nn : ∀ u ∈ coprimeModP 5 (1 + (m + 1) - 1),
            0 ≤ klLiftIter 5 1 α 1 (h1Stat 5 α) m u := fun u hu =>
          klLiftIter_nonneg_on (by decide) hα (fun v hv => (h1_pos v hv).le) m u
            (by simpa [show 1 + (m + 1) - 1 = 1 + m by omega] using hu)
        obtain ⟨w, hw, hle⟩ := coarse_bulk_from_min hk hα
          (klLiftIter 5 1 α 1 (h1Stat 5 α) m) hf_nn hr_min
        refine ⟨w, hw, ?_⟩
        unfold hStatIter
        have hd := div_le_div_of_nonneg_right hle hlam_pow_pos.le
        change klCycleSum 5 1 (1 + m + 1) α (klLiftIter 5 1 α 1 (h1Stat 5 α) m) w /
            (kirchhoffLamP 5 α) ^ (m + 1) ≤
          (2 : ℝ) ^ (6 * α) *
            (klCycleSum 5 1 (1 + m + 1) α (klLiftIter 5 1 α 1 (h1Stat 5 α) m) r_min /
              (kirchhoffLamP 5 α) ^ (m + 1))
        rw [show 1 + m + 1 = 1 + (m + 1) by omega]
        linarith [show (2 : ℝ) ^ (6 * α) * klCycleSum 5 1 (1 + (m + 1)) α
            (klLiftIter 5 1 α 1 (h1Stat 5 α) m) r_min / (kirchhoffLamP 5 α) ^ (m + 1) =
          (2 : ℝ) ^ (6 * α) * (klCycleSum 5 1 (1 + (m + 1)) α
            (klLiftIter 5 1 α 1 (h1Stat 5 α) m) r_min / (kirchhoffLamP 5 α) ^ (m + 1)) by ring]

/-! ## 4. Pure-Kernel Rational Bracket for `twinRootS 5` and `2 ^ (6 * twinRootS 5)` -/

private def p5Phi (x : ℝ) : ℝ := Real.log ((2 : ℝ) ^ x - 1) + (1 - x) * Real.log 5
private def p5DPhi (x : ℝ) : ℝ := gammaAlpha x * Real.log 2 - Real.log 5

private lemma hasDerivAt_p5Phi {x : ℝ} (hx : 0 < x) : HasDerivAt p5Phi (p5DPhi x) x := by
  have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx)
  have hpow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t - 1) ((2 : ℝ) ^ x * Real.log 2) x := by
    have h' : HasDerivAt (fun t : ℝ => Real.exp (Real.log 2 * t) - 1)
        (Real.exp (Real.log 2 * x) * Real.log 2) x := by
      simpa using ((Real.hasDerivAt_exp (Real.log 2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (Real.log 2))).sub_const 1
    have hfeq : (fun t : ℝ => Real.exp (Real.log 2 * t) - 1) = (fun t : ℝ => (2 : ℝ) ^ t - 1) := by
      funext t; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hfeq, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h'
    exact h'
  have hlin : HasDerivAt (fun t : ℝ => (1 - t) * Real.log 5) (-Real.log 5) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).mul_const (Real.log 5)
  exact ((hpow.log h2x.ne').fun_add hlin).congr_deriv (by unfold p5DPhi gammaAlpha; ring)

private lemma p5DPhi_strictAnti : StrictAntiOn p5DPhi (Set.Ioi 0) := fun _ hx _ hy hxy => by
  unfold p5DPhi
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), gammaAlpha_strictAntiOn hx hy hxy]

private lemma p5Phi_root : p5Phi (twinRootS 5) = 0 := by
  unfold p5Phi
  have h := (twinRoot_spec (p := 5) (by decide)).2.2.1
  push_cast at h
  rw [h, Real.log_rpow (by norm_num : (0 : ℝ) < 5)]
  ring

private lemma p5Root_gt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : 5 * ((2 : ℝ) ^ x - 1) < (5 : ℝ) ^ x) : x < twinRootS 5 := by
  have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx0)
  have hfx : p5Phi x < 0 := by
    have hl := (Real.log_lt_log_iff (mul_pos (by norm_num) h2x) (Real.rpow_pos_of_pos (by norm_num) x)).mpr h
    rw [Real.log_mul (by norm_num) h2x.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hl
    unfold p5Phi; linarith
  have hfs := p5Phi_root
  have hf1 : p5Phi 1 = 0 := by unfold p5Phi; norm_num
  have hs0 := (twinRoot_spec (p := 5) (by decide)).1
  by_contra hle; push Not at hle
  have hlt : twinRootS 5 < x := lt_of_le_of_ne hle (fun he => by rw [he] at hfs; linarith)
  obtain ⟨c1, ⟨h1l, h1h⟩, hd1⟩ := exists_hasDerivAt_eq_slope p5Phi p5DPhi hlt
    (fun z hz => (hasDerivAt_p5Phi (lt_of_lt_of_le hs0 hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_p5Phi (lt_trans hs0 hz.1))
  obtain ⟨c2, ⟨h2l, _⟩, hd2⟩ := exists_hasDerivAt_eq_slope p5Phi p5DPhi hx1
    (fun z hz => (hasDerivAt_p5Phi (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_p5Phi (lt_trans hx0 hz.1))
  rw [hfs, sub_zero] at hd1
  rw [hf1, zero_sub] at hd2
  linarith [p5DPhi_strictAnti (lt_trans hs0 h1l) (lt_trans hx0 h2l) (lt_trans h1h h2l),
    hd1 ▸ div_neg_of_neg_of_pos hfx (sub_pos.mpr hlt),
    hd2 ▸ div_pos (neg_pos.mpr hfx) (sub_pos.mpr hx1)]

private lemma p5Root_lt {x : ℝ} (hx0 : 0 < x)
    (h : (5 : ℝ) ^ x < 5 * ((2 : ℝ) ^ x - 1)) : twinRootS 5 < x := by
  have h2x : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx0)
  have hfx : 0 < p5Phi x := by
    have hl := (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) x) (mul_pos (by norm_num) h2x)).mpr h
    rw [Real.log_mul (by norm_num) h2x.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hl
    unfold p5Phi; linarith
  have hfs := p5Phi_root
  have hf1 : p5Phi 1 = 0 := by unfold p5Phi; norm_num
  have hs1 := (twinRoot_spec (p := 5) (by decide)).2.1
  by_contra hle; push Not at hle
  have hlt : x < twinRootS 5 := lt_of_le_of_ne hle (fun he => by rw [← he] at hfs; linarith)
  obtain ⟨c1, ⟨h1l, h1h⟩, hd1⟩ := exists_hasDerivAt_eq_slope p5Phi p5DPhi hlt
    (fun z hz => (hasDerivAt_p5Phi (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_p5Phi (lt_trans hx0 hz.1))
  obtain ⟨c2, ⟨h2l, _⟩, hd2⟩ := exists_hasDerivAt_eq_slope p5Phi p5DPhi hs1
    (fun z hz => (hasDerivAt_p5Phi (lt_of_lt_of_le (lt_trans hx0 hlt) hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_p5Phi (lt_trans (lt_trans hx0 hlt) hz.1))
  rw [hfs, zero_sub] at hd1
  rw [hf1, hfs, sub_self, zero_div] at hd2
  linarith [p5DPhi_strictAnti (lt_trans hx0 h1l) (lt_trans (lt_trans hx0 hlt) h2l) (lt_trans h1h h2l),
    hd1 ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr hfx) (sub_pos.mpr hlt)]

private lemma hasDerivAt_artanh {u : ℝ} (h1p : 0 < 1 + u) (h1m : 0 < 1 - u) :
    HasDerivAt (fun v : ℝ => Real.log ((1 + v) / (1 - v))) (2 / (1 - u ^ 2)) u := by
  have hq : HasDerivAt (fun v : ℝ => (1 + v) / (1 - v)) (2 / (1 - u) ^ 2) u :=
    (((hasDerivAt_id u).const_add 1).fun_div
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)) h1m.ne').congr_deriv
      (by dsimp [id]; ring)
  exact (hq.log (div_pos h1p h1m).ne').congr_deriv
    (by field_simp [h1p.ne', h1m.ne', (by nlinarith : 1 - u ^ 2 ≠ 0)]; ring)

private lemma artanh_lo7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun u =>
    Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * u ^ 8 / (1 - u ^ 2)) u := fun u hu => by
    have hP : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / 7))
        (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u :=
      (((((hasDerivAt_id u).fun_add ((hasDerivAt_pow 3 u).div_const 3)).fun_add
        ((hasDerivAt_pow 5 u).div_const 5)).fun_add
        ((hasDerivAt_pow 7 u).div_const 7)).const_mul 2).congr_deriv (by ring)
    exact ((hasDerivAt_artanh (by linarith [hu.1]) (by linarith [hu.2, ht1])).fun_sub hP).congr_deriv
      (by field_simp [(by nlinarith [hu.1, hu.2, ht1] : 1 - u ^ 2 ≠ 0)]; ring)
  have h := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hd u (interior_subset hu)).deriv]
      exact div_nonneg (by positivity) (by nlinarith [(interior_subset hu).1, (interior_subset hu).2, ht1])))
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp [g] at h; simp at h; linarith

private lemma artanh_hi7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + 2 * t ^ 9 / (9 * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun u =>
    Real.log ((1 + u) / (1 - u)) -
      (2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) + 2 * u ^ 9 / (9 * (1 - t ^ 2)))
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * u ^ 8 / (1 - u ^ 2) - 2 * u ^ 8 / (1 - t ^ 2)) u := fun u hu => by
    have hP : HasDerivAt (fun v : ℝ => 2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / 7))
        (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u :=
      (((((hasDerivAt_id u).fun_add ((hasDerivAt_pow 3 u).div_const 3)).fun_add
        ((hasDerivAt_pow 5 u).div_const 5)).fun_add
        ((hasDerivAt_pow 7 u).div_const 7)).const_mul 2).congr_deriv (by ring)
    have hR : HasDerivAt (fun v : ℝ => 2 * v ^ 9 / (9 * (1 - t ^ 2)))
        (2 * u ^ 8 / (1 - t ^ 2)) u :=
      (((hasDerivAt_pow 9 u).const_mul 2).div_const (9 * (1 - t ^ 2))).congr_deriv
        (by field_simp [(by nlinarith : 1 - t ^ 2 ≠ 0)]; ring)
    exact ((hasDerivAt_artanh (by linarith [hu.1]) (by linarith [hu.2, ht1])).fun_sub
      (hP.fun_add hR)).congr_deriv
      (by field_simp [(by nlinarith [hu.1, hu.2, ht1] : 1 - u ^ 2 ≠ 0),
        (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring)
  have h := (antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hd u (interior_subset hu)).deriv]
      linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * u ^ 8)
        (by nlinarith : 0 < 1 - t ^ 2)
        (by nlinarith [(interior_subset hu).1, (interior_subset hu).2] : 1 - t ^ 2 ≤ 1 - u ^ 2)]))
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp [g] at h; simp at h; linarith

private lemma log5_bracket :
    (16094379 : ℝ) / 10000000 < Real.log 5 ∧ Real.log 5 < (16094380 : ℝ) / 10000000 := by
  have hlo := artanh_lo7 (t := 1 / 9) (by norm_num) (by norm_num)
  have hhi := artanh_hi7 (t := 1 / 9) (by norm_num) (by norm_num)
  rw [show (1 + (1 : ℝ) / 9) / (1 - 1 / 9) = 5 / 4 by norm_num] at hlo hhi
  norm_num at hlo hhi
  have h5eq : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma eLo8 {y r : ℝ} (hy : 0 ≤ y)
    (hr : r < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040) :
    r < Real.exp y := by
  have hb := Real.sum_le_exp_of_nonneg hy 8
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; linarith

private lemma eHi8 {y r : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (hr : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
      y ^ 8 * (9 / 322560) < r) : Real.exp y < r := by
  have hb := Real.exp_bound (show |y| ≤ 1 by rw [abs_of_nonneg hy]; exact h1) (n := 8) (by decide)
  rw [abs_of_nonneg hy,
    show ((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * (8 : ℕ)) = (9 : ℝ) / 322560 by
      norm_num [Nat.factorial]] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; linarith [(abs_le.mp hb).2]

/-- Pure-kernel rational bracket (zero `native_decide`) for `twinRootS 5` and
`2 ^ (6 * twinRootS 5)`. -/
theorem p5_twin_root_and_six_step_multiplier_bracket :
    (6509 / 10000 : ℝ) < twinRootS 5 ∧ twinRootS 5 < (6510 / 10000 : ℝ) ∧
    (1498 / 100 : ℝ) < (2 : ℝ) ^ (6 * twinRootS 5) ∧
    (2 : ℝ) ^ (6 * twinRootS 5) < (1499 / 100 : ℝ) := by
  have hl2_lo : (693147180 : ℝ) / 1000000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 : ℝ) / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hl5_lo : (16094379 : ℝ) / 10000000 < Real.log 5 := log5_bracket.1
  have hl5_hi : Real.log 5 < (16094380 : ℝ) / 10000000 := log5_bracket.2
  have hs_lo : (6509 / 10000 : ℝ) < twinRootS 5 := by
    refine p5Root_gt (by norm_num) (by norm_num) ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h2hi : Real.exp (Real.log 2 * (6509 / 10000)) < (15701482 : ℝ) / 10000000 :=
      (Real.exp_lt_exp.mpr (by linarith : Real.log 2 * (6509 / 10000) < 45117 / 100000)).trans
        (eHi8 (by norm_num) (by norm_num) (by norm_num))
    have h5lo : (1688416 : ℝ) / 1000000 < Real.exp (Real.log 5 * (6509 / 10000) / 2) :=
      (eLo8 (by norm_num) (by norm_num)).trans
        (Real.exp_lt_exp.mpr (by linarith : (523791 : ℝ) / 1000000 < Real.log 5 * (6509 / 10000) / 2))
    have hsq : Real.exp (Real.log 5 * (6509 / 10000)) =
        Real.exp (Real.log 5 * (6509 / 10000) / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h5sq : ((1688416 : ℝ) / 1000000) ^ 2 < Real.exp (Real.log 5 * (6509 / 10000)) := by
      rw [hsq]; nlinarith
    linarith
  have hs_hi_tight : twinRootS 5 < (65096 / 100000 : ℝ) := by
    refine p5Root_lt (by norm_num) ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h2lo : (157021 : ℝ) / 100000 < Real.exp (Real.log 2 * (65096 / 100000)) :=
      (eLo8 (by norm_num) (by norm_num)).trans
        (Real.exp_lt_exp.mpr (by linarith : (45121 : ℝ) / 100000 < Real.log 2 * (65096 / 100000)))
    have h5hi : Real.exp (Real.log 5 * (65096 / 100000) / 2) < (16885 : ℝ) / 10000 :=
      (Real.exp_lt_exp.mpr (by linarith : Real.log 5 * (65096 / 100000) / 2 < 52384 / 100000)).trans
        (eHi8 (by norm_num) (by norm_num) (by norm_num))
    have hsq : Real.exp (Real.log 5 * (65096 / 100000)) =
        Real.exp (Real.log 5 * (65096 / 100000) / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h5sq : Real.exp (Real.log 5 * (65096 / 100000)) < ((16885 : ℝ) / 10000) ^ 2 := by
      rw [hsq]; nlinarith [Real.exp_pos (Real.log 5 * (65096 / 100000) / 2)]
    linarith
  have hm_lo : (1498 / 100 : ℝ) < (2 : ℝ) ^ (6 * twinRootS 5) := by
    have hmono : (2 : ℝ) ^ (6 * (6509 / 10000 : ℝ)) < (2 : ℝ) ^ (6 * twinRootS 5) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    refine lt_trans ?_ hmono
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hq : Real.exp (Real.log 2 * (6 * (6509 / 10000))) =
        Real.exp (Real.log 2 * (6 * (6509 / 10000)) / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have he : (19674 : ℝ) / 10000 < Real.exp (Real.log 2 * (6 * (6509 / 10000)) / 4) :=
      (eLo8 (by norm_num) (by norm_num)).trans
        (Real.exp_lt_exp.mpr (by linarith : (67675 : ℝ) / 100000 < Real.log 2 * (6 * (6509 / 10000)) / 4))
    rw [hq]
    exact lt_trans (by norm_num : (1498 / 100 : ℝ) < ((19674 : ℝ) / 10000) ^ 4)
      (pow_lt_pow_left₀ he (by norm_num) (by decide))
  have hm_hi : (2 : ℝ) ^ (6 * twinRootS 5) < (1499 / 100 : ℝ) := by
    have hmono : (2 : ℝ) ^ (6 * twinRootS 5) < (2 : ℝ) ^ (6 * (65096 / 100000 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    refine lt_trans hmono ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hq : Real.exp (Real.log 2 * (6 * (65096 / 100000))) =
        Real.exp (Real.log 2 * (6 * (65096 / 100000)) / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have he : Real.exp (Real.log 2 * (6 * (65096 / 100000)) / 4) < (196762 : ℝ) / 100000 :=
      (Real.exp_lt_exp.mpr (by linarith : Real.log 2 * (6 * (65096 / 100000)) / 4 < 67682 / 100000)).trans
        (eHi8 (by norm_num) (by norm_num) (by norm_num))
    rw [hq]
    exact lt_trans (pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide))
      (by norm_num : ((196762 : ℝ) / 100000) ^ 4 < (1499 / 100 : ℝ))
  exact ⟨hs_lo, lt_trans hs_hi_tight (by norm_num), hm_lo, hm_hi⟩

/-! ## 5. Stationary Level-1 Comparability and `M = 1` (`11 -> 4`) Non-Vacuity Witness -/

/-- Exact positivity and two-sided comparability linking `normalizedSyracuseDensity 5 1 α M` and
`hStatIter 5 1 α M` uniformly across all `M : ℕ` and `r ∈ coprimeModP 5 (1 + M)`. -/
theorem p5_hStatIter_comparability :
    ∀ α : ℝ, 0 < α → ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ (M : ℕ), ∀ r ∈ coprimeModP 5 (1 + M),
        c_lo * normalizedSyracuseDensity 5 1 α M r ≤ hStatIter 5 1 α M r ∧
        hStatIter 5 1 α M r ≤ c_hi * normalizedSyracuseDensity 5 1 α M r := by
  intro α hα
  obtain ⟨hden_pos, h1, h2, h4, h3, _⟩ := h1Stat_five_eval_and_pos hα
  let c_lo := h1Stat 5 α 1
  let c_hi := h1Stat 5 α 3
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; rw [h1]; positivity
  have hc_le : c_lo ≤ c_hi := by
    dsimp [c_lo, c_hi]; rw [h1, h3]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
    have hpow : (2 : ℝ) ^ (-3 * α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by norm_num) α) hpow
  have h1_bounds : ∀ u ∈ coprimeModP 5 1, c_lo ≤ h1Stat 5 α u ∧ h1Stat 5 α u ≤ c_hi := by
    intro u hu
    rw [coprimeModP_mem_iff] at hu
    have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by norm_num at hu; omega
    have hp52 : 0 ≤ ((5 : ℝ) / 2) ^ α := Real.rpow_nonneg (by norm_num) α
    have hinv_nn : 0 ≤ ((1 - (2 : ℝ) ^ (-(4 : ℝ) * α)) * kirchhoffLamP 5 α)⁻¹ :=
      inv_nonneg.mpr hden_pos.le
    rcases hu_cases with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, hc_le⟩
    · refine ⟨?_, ?_⟩
      · dsimp [c_lo]; rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hp52) hinv_nn
      · dsimp [c_hi]; rw [h2, h3]
        refine mul_le_mul_of_nonneg_left ?_ hinv_nn
        exact mul_le_of_le_one_left hp52
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -2 * α ≤ 0))
    · exact ⟨hc_le, le_rfl⟩
    · refine ⟨?_, ?_⟩
      · dsimp [c_lo]; rw [h1, h4]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hp52) hinv_nn
      · dsimp [c_hi]; rw [h4, h3]
        refine mul_le_mul_of_nonneg_left ?_ hinv_nn
        exact mul_le_of_le_one_left hp52
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -α ≤ 0))
  refine ⟨c_lo, c_hi, hc_lo_pos, hc_le, fun M r hr => ?_⟩
  have hlam_pow_pos : 0 < (kirchhoffLamP 5 α) ^ M :=
    pow_pos (kirchhoffLamP_pos (by decide) hα) M
  have hlo := klLiftIter_mono_on (p := 5) (c := 1) (k₀ := 1) (by decide) hα
    (f := fun u => c_lo * (1 : ℝ)) (g := h1Stat 5 α)
    (fun u hu => by simpa only [mul_one] using (h1_bounds u hu).1) M r hr
  have hhi := klLiftIter_mono_on (p := 5) (c := 1) (k₀ := 1) (by decide) hα
    (f := h1Stat 5 α) (g := fun u => c_hi * (1 : ℝ))
    (fun u hu => by simpa only [mul_one] using (h1_bounds u hu).2) M r hr
  rw [klLiftIter_const_mul] at hlo hhi
  unfold normalizedSyracuseDensity hStatIter
  exact ⟨by
      have := div_le_div_of_nonneg_right hlo hlam_pow_pos.le
      linarith [show c_lo * klLiftIter 5 1 α 1 (fun _ => 1) M r / (kirchhoffLamP 5 α) ^ M =
        c_lo * (klLiftIter 5 1 α 1 (fun _ => 1) M r / (kirchhoffLamP 5 α) ^ M) by ring],
    by
      have := div_le_div_of_nonneg_right hhi hlam_pow_pos.le
      linarith [show c_hi * klLiftIter 5 1 α 1 (fun _ => 1) M r / (kirchhoffLamP 5 α) ^ M =
        c_hi * (klLiftIter 5 1 α 1 (fun _ => 1) M r / (kirchhoffLamP 5 α) ^ M) by ring]⟩

/-- Explicit `M = 1` (`r = 11 -> w = 4`) non-vacuity witness at `twinRootS 5`. -/
example :
    11 ∈ coprimeModP 5 2 ∧
    mul2PowP 5 2 6 11 = 4 ∧
    4 ∈ p5CoarseBulk25 2 ∧
    normalizedSyracuseDensity 5 1 (twinRootS 5) 1 4 =
      (2 : ℝ) ^ (6 * twinRootS 5) * normalizedSyracuseDensity 5 1 (twinRootS 5) 1 11 ∧
    hStatIter 5 1 (twinRootS 5) 1 4 =
      (2 : ℝ) ^ (6 * twinRootS 5) * hStatIter 5 1 (twinRootS 5) 1 11 ∧
    (∀ r ∈ coprimeModP 5 1, 0 < h1Stat 5 (twinRootS 5) r) := by
  have hs0 : 0 < twinRootS 5 := (twinRoot_spec (p := 5) (by decide)).1
  have h11 : 11 ∈ coprimeModP 5 2 := coprimeModP_mem_iff.mpr (by decide)
  have hm6 : mul2PowP 5 2 6 11 = 4 := by decide
  have h4 : 4 ∈ p5CoarseBulk25 2 := Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr (by decide), by decide, by decide⟩
  obtain ⟨hn, hh⟩ := normalized_and_hStatIter_halving_orbit_exact 1 le_rfl (twinRootS 5) hs0 11 h11 rfl
  rw [hm6] at hn hh
  exact ⟨h11, hm6, h4, hn, hh, (h1Stat_five_eval_and_pos hs0).2.2.2.2.2⟩

end

end CollatzAnalytic

/- APAF Bioinformatics | P5TwinHalvingOrbitNonShieldingBase.lean | Approved | 2026-12-31 -/
