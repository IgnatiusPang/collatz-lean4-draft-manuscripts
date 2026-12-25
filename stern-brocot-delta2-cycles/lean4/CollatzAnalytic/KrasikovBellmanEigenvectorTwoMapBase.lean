/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovGeneralWeightLogRatioBase

/-!
# Nonlinear Bellman Eigenvector Two-Map Law & Shell Sandwich (`#658` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) exact structural laws for every exact positive
level-`B` (`B ≥ 2`) Bellman eigenpair `(μ, v)` on `coprimeModP p B` across all odd primes
`p ≥ 3`, `p ∤ c`, and `α > 0`:

1. `liftFiber` basic API (`liftFiber_nonempty`, `liftFiber_card_eq`, `liftFiber_sum_eq`,
   `mul2PowP_liftFiber_mem`, `div2PowP_liftFiber_mem`).
2. `oddChildLevel2Shell_lift_iff`, `dualCP_eq_zero_of_not_mem_shell`, `dualCP_oddChildModP_eq`,
   and `oddChildModP_liftFiber_iff`.
3. `bellman_eigenvector_off_shell_mul2_eq`: `v u = 2^{-α} * v (2u mod p^B)` on the exact
   `(p - 1) / p` off-shell complement `C_B \ oddChildLevel2Shell p c (B - 1)`.
4. `bellman_optimal_policy_off_shell_mul2_equivariant`: exact `×2`-equivariance of optimal
   adversary lifts off the shell (explaining `DE-0378`).
5. `bellman_eigenvector_shell_two_map_sandwich`: exact two-map min/max fiber sandwich on
   `oddChildLevel2Shell p c (B - 1)`.
-/

namespace CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase

/-! ## 1. Lift Fibers & Exact Bellman Eigenpairs -/

/-- Exact 1-digit `p`-adic lift fiber `{r ∈ C_{B+1} | r ≡ u (mod p^B)}`. -/
def liftFiber (p B u : ℕ) : Finset ℕ :=
  (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u)

/-- Exact positive level-`B` nonlinear Bellman eigenpair `(μ, v)` on `coprimeModP p B`. -/
def IsExactBellmanEigenpair (p : ℕ) (c : ℤ) (B : ℕ) (α μ : ℝ) (v : ℕ → ℝ) : Prop :=
  0 < μ ∧
  (∀ u ∈ coprimeModP p B, 0 < v u) ∧
  (∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
    μ * v u ≤ klCycleSum p c (B + 1) α v r) ∧
  (∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u,
    klCycleSum p c (B + 1) α v r = μ * v u)

/-- Canonical `×2` congruence for `oddChildModP` (used once across `#658`). -/
lemma two_mul_oddChildModP_modEq_bm {p k u : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (oddChildModP p c k u : ℤ) ≡ (p : ℤ) * (u : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have h1 : (oddChildModP p c k u : ℤ) ≡
      ((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    rw [oddChildModP_cast_eq c hp u]; exact Int.mod_modEq _ _
  have h2 := h1.mul_left 2
  rw [show (2 : ℤ) * (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
      ((p : ℤ) * (u : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (u : ℤ) + c) by
    linear_combination ((p : ℤ) * (u : ℤ) + c) * h2k] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (u : ℤ) + c), by ring⟩)

lemma mem_liftFiber_iff {p B u r : ℕ} :
    r ∈ liftFiber p B u ↔ r ∈ coprimeModP p (B + 1) ∧ r % p ^ B = u := by
  simp [liftFiber]

lemma liftFiber_nonempty {p B u : ℕ} (hp : p.Prime) (_hB : 1 ≤ B)
    (hu : u ∈ coprimeModP p B) : (liftFiber p B u).Nonempty := by
  rcases coprimeModP_mem_iff.mp hu with ⟨hlt, hmod⟩
  refine ⟨u, mem_liftFiber_iff.mpr ⟨coprimeModP_mem_iff.mpr ⟨?_, hmod⟩, Nat.mod_eq_of_lt hlt⟩⟩
  exact hlt.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_succ B))

lemma liftFiber_eq_image {p B u : ℕ} (hp : p.Prime) (hB : 1 ≤ B)
    (hu : u ∈ coprimeModP p B) :
    liftFiber p B u = (Finset.range p).image (fun j => u + j * p ^ B) := by
  ext r
  simp only [mem_liftFiber_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hr, hrm⟩
    rcases coprimeModP_mem_iff.mp hr with ⟨hlt, _⟩
    refine ⟨r / p ^ B, ?_, ?_⟩
    · have hpow_pos : 0 < p ^ B := pow_pos hp.pos B
      rw [pow_succ] at hlt
      exact (Nat.div_lt_iff_lt_mul hpow_pos).mpr (by simpa [mul_comm] using hlt)
    · have hd := lift_decomp_eq hp (k := B + 1) (by omega) hlt
      rw [show B + 1 - 1 = B by omega] at hd
      simpa [hrm, add_comm, mul_comm] using hd.1
  · rintro ⟨j, hj, rfl⟩
    have hmem := lift_mem_coprimeModP hp (k := B + 1) (by omega)
      (by simpa [show B + 1 - 1 = B by omega] using hu) (by simpa using hj)
    have hmod := lift_mod_pred (p := p) (k := B + 1) (j := j) (coprimeModP_mem_iff.mp hu).1
    exact ⟨by simpa [show B + 1 - 1 = B by omega, mul_comm] using hmem,
           by simpa [show B + 1 - 1 = B by omega, mul_comm] using hmod⟩

lemma liftFiber_card_eq {p B u : ℕ} (hp : p.Prime) (hB : 1 ≤ B)
    (hu : u ∈ coprimeModP p B) : (liftFiber p B u).card = p := by
  rw [liftFiber_eq_image hp hB hu, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ _ j₂ _ heq
  have h1 : j₁ * p ^ B = j₂ * p ^ B := Nat.add_left_cancel heq
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) h1

lemma liftFiber_sum_eq {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) (f : ℕ → ℝ) :
    ∑ r ∈ coprimeModP p (B + 1), f r =
      ∑ u ∈ coprimeModP p B, ∑ r ∈ liftFiber p B u, f r := by
  symm
  have hdisj : Set.PairwiseDisjoint (coprimeModP p B : Set ℕ) (liftFiber p B) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (liftFiber p B u₁) (liftFiber p B u₂)
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact hne ((mem_liftFiber_iff.mp h1).2.symm.trans (mem_liftFiber_iff.mp h2).2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1; ext r
  simp only [Finset.mem_biUnion, mem_liftFiber_iff]
  constructor
  · rintro ⟨_, _, hr, _⟩; exact hr
  · intro hr
    refine ⟨r % p ^ B, ?_, hr, rfl⟩
    have := mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr
    simpa [show B + 1 - 1 = B by omega] using this

lemma mul2PowP_mod_pred {p B r : ℕ} (_hp : p.Prime) :
    mul2PowP p (B + 1) 1 r % p ^ B = mul2PowP p B 1 (r % p ^ B) := by
  unfold mul2PowP
  rw [pow_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ B)), Nat.mul_mod,
      Nat.mul_mod 2 (r % p ^ B), Nat.mod_mod]

lemma mul2PowP_liftFiber_mem {p B u r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hB : 1 ≤ B) (hr : r ∈ liftFiber p B u) :
    mul2PowP p (B + 1) 1 r ∈ liftFiber p B (mul2PowP p B 1 u) := by
  rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
  refine mem_liftFiber_iff.mpr ⟨mul2PowP_mem hp hp_odd (by omega) hr_mem, ?_⟩
  rw [mul2PowP_mod_pred hp, hrm]

lemma div2PowP_liftFiber_mem {p B u r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) (hr : r ∈ liftFiber p B u) :
    div2PowP p (B + 1) 1 r ∈ liftFiber p B (div2PowP p B 1 u) := by
  rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
  have hd_mem := div2PowP_mem (j := 1) hp hp_odd (by omega) hr_mem
  refine mem_liftFiber_iff.mpr ⟨hd_mem, ?_⟩
  have hmul : mul2PowP p (B + 1) 1 (div2PowP p (B + 1) 1 r) = r :=
    mul2PowP_div2PowP hp hp_odd hr_mem
  have hmod1 : mul2PowP p B 1 (div2PowP p (B + 1) 1 r % p ^ B) = u := by
    rw [← mul2PowP_mod_pred hp, hmul, hrm]
  have hmod2 : mul2PowP p B 1 (div2PowP p B 1 u) = u :=
    mul2PowP_div2PowP hp hp_odd hu
  have hleft_mem : div2PowP p (B + 1) 1 r % p ^ B ∈ coprimeModP p B := by
    simpa [show B + 1 - 1 = B by omega] using
      mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hd_mem
  have hright_mem : div2PowP p B 1 u ∈ coprimeModP p B :=
    div2PowP_mem (j := 1) hp hp_odd hB hu
  have heq := congrArg (div2PowP p B 1) (hmod1.trans hmod2.symm)
  rwa [div2PowP_mul2PowP hp hp_odd hleft_mem, div2PowP_mul2PowP hp hp_odd hright_mem] at heq

lemma mul2PowP_bij_liftFiber {p B u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) :
    (liftFiber p B u).image (mul2PowP p (B + 1) 1) = liftFiber p B (mul2PowP p B 1 u) := by
  ext s
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact mul2PowP_liftFiber_mem hp hp_odd hB hr
  · intro hs
    have hs' : s ∈ liftFiber p B (mul2PowP p B 1 u) := hs
    refine ⟨div2PowP p (B + 1) 1 s, ?_, mul2PowP_div2PowP hp hp_odd (mem_liftFiber_iff.mp hs').1⟩
    have := div2PowP_liftFiber_mem hp hp_odd hB (mul2PowP_mem hp hp_odd hB hu) hs'
    rwa [div2PowP_mul2PowP hp hp_odd hu] at this

lemma sum_mul2PowP_coprimeModP_eq {p B : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hB : 1 ≤ B) (f : ℕ → ℝ) :
    ∑ u ∈ coprimeModP p B, f (mul2PowP p B 1 u) = ∑ u ∈ coprimeModP p B, f u :=
  Finset.sum_bij (fun u _ => mul2PowP p B 1 u)
    (fun _ hu => mul2PowP_mem hp hp_odd hB hu)
    (fun u₁ hu₁ u₂ hu₂ heq => by
      have h := congrArg (div2PowP p B 1) heq
      rwa [div2PowP_mul2PowP hp hp_odd hu₁, div2PowP_mul2PowP hp hp_odd hu₂] at h)
    (fun u hu => ⟨div2PowP p B 1 u, div2PowP_mem hp hp_odd hB hu, mul2PowP_div2PowP hp hp_odd hu⟩)
    (fun _ _ => rfl)

/-! ## 2. Shell Lifting, `dualCP`, and Odd-Child Lift Fibers -/

lemma oddChildLevel2Shell_lift_iff {p B r : ℕ} {c : ℤ}
    (hp : p.Prime) (hB : 2 ≤ B) (hr : r ∈ coprimeModP p (B + 1)) :
    r ∈ oddChildLevel2Shell p c B ↔ r % p ^ B ∈ oddChildLevel2Shell p c (B - 1) := by
  have hd1 : p ∣ p ^ B := dvd_pow_self p (by omega)
  have hd2 : p ^ 2 ∣ p ^ B := pow_dvd_pow p hB
  have hmod_mem : r % p ^ B ∈ coprimeModP p B := by
    simpa [show B + 1 - 1 = B by omega] using
      mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr
  simp only [oddChildLevel2Shell, Finset.mem_filter]
  rw [show B - 1 + 1 = B by omega, Nat.mod_mod_of_dvd r hd1, Nat.mod_mod_of_dvd r hd2]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨hmod_mem, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨hr, h1, h2⟩⟩

lemma dualCP_eq_zero_of_not_mem_shell {p B r : ℕ} {c : ℤ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hr_off : r ∉ oddChildLevel2Shell p c B) :
    dualCP p c (B + 1) v r = 0 := by
  unfold dualCP
  rw [show B + 1 - 1 = B by omega]
  refine Finset.sum_eq_zero fun w hw => ite_eq_right fun heq => hr_off ?_
  have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := B) (c := c) hp hp_odd hc hB).1
  rw [← himg]
  exact Finset.mem_image.mpr ⟨w, hw, heq⟩

lemma dualCP_oddChildModP_eq {p B w' : ℕ} {c : ℤ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hw' : w' ∈ coprimeModP p B) :
    dualCP p c (B + 1) v (oddChildModP p c (B + 1) w') = v w' := by
  unfold dualCP
  rw [show B + 1 - 1 = B by omega]
  have hinj := oddChildModP_injOn (p := p) (k := B) (c := c) hp hp_odd hB
  rw [Finset.sum_eq_single w']
  · simp
  · intro u hu hne
    exact ite_eq_right fun heq => hne (hinj hu hw' heq)
  · intro hnot; exact (hnot hw').elim

lemma oddChildModP_liftFiber_iff {p B w w' : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 2 ≤ B)
    (hw : w ∈ coprimeModP p (B - 1)) (hw' : w' ∈ coprimeModP p B) :
    oddChildModP p c (B + 1) w' ∈ liftFiber p B (oddChildModP p c B w) ↔
      w' ∈ liftFiber p (B - 1) w := by
  have hmem_top : oddChildModP p c (B + 1) w' ∈ coprimeModP p (B + 1) :=
    oddChildModP_mem hp hp_odd hc (by omega)
  have hmem_u : oddChildModP p c B w ∈ coprimeModP p B :=
    oddChildModP_mem hp hp_odd hc (by omega)
  have hmod1 : (2 : ℤ) * (oddChildModP p c (B + 1) w' : ℤ) ≡
      (p : ℤ) * (w' : ℤ) + c [ZMOD ((p ^ B : ℕ) : ℤ)] :=
    (two_mul_oddChildModP_modEq_bm (p := p) (k := B + 1) (u := w') (c := c) hp hp_odd).of_dvd
      (by exact_mod_cast pow_dvd_pow p (Nat.le_succ B))
  have hmod2 : (2 : ℤ) * (oddChildModP p c B w : ℤ) ≡
      (p : ℤ) * (w : ℤ) + c [ZMOD ((p ^ B : ℕ) : ℤ)] :=
    two_mul_oddChildModP_modEq_bm (p := p) (k := B) (u := w) (c := c) hp hp_odd
  have hu_lt : oddChildModP p c B w < p ^ B := (coprimeModP_mem_iff.mp hmem_u).1
  have hw_lt : w < p ^ (B - 1) := (coprimeModP_mem_iff.mp hw).1
  have hpow_eq : ((p ^ B : ℕ) : ℤ) = (p : ℤ) * ((p ^ (B - 1) : ℕ) : ℤ) := by
    exact_mod_cast (show p ^ B = p * p ^ (B - 1) by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ'])
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [mem_liftFiber_iff, mem_liftFiber_iff, show B - 1 + 1 = B by omega]
  constructor
  · rintro ⟨_, hrm⟩
    refine ⟨hw', ?_⟩
    have h2eq : (2 : ℤ) * (oddChildModP p c (B + 1) w' : ℤ) ≡
        (2 : ℤ) * (oddChildModP p c B w : ℤ) [ZMOD ((p ^ B : ℕ) : ℤ)] :=
      (Int.natCast_modEq_iff.mpr (show oddChildModP p c (B + 1) w' % p ^ B =
        oddChildModP p c B w % p ^ B by rw [hrm, Nat.mod_eq_of_lt hu_lt])).mul_left 2
    have hlin := (hmod1.symm.trans h2eq).trans hmod2
    rcases Int.modEq_iff_dvd.mp hlin with ⟨q, hq⟩
    have hdvd : ((p ^ (B - 1) : ℕ) : ℤ) ∣ ((w : ℤ) - (w' : ℤ)) :=
      ⟨q, mul_left_cancel₀ hp_ne (by
        calc (p : ℤ) * ((w : ℤ) - (w' : ℤ))
            = ((p : ℤ) * (w : ℤ) + c) - ((p : ℤ) * (w' : ℤ) + c) := by ring
          _ = ((p ^ B : ℕ) : ℤ) * q := hq
          _ = (p : ℤ) * (((p ^ (B - 1) : ℕ) : ℤ) * q) := by rw [hpow_eq]; ring)⟩
    have hnat : w' % p ^ (B - 1) = w % p ^ (B - 1) :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
    rwa [Nat.mod_eq_of_lt hw_lt] at hnat
  · rintro ⟨_, hwm⟩
    refine ⟨hmem_top, ?_⟩
    have hw_mod : (w' : ℤ) ≡ (w : ℤ) [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.mpr (show w' % p ^ (B - 1) = w % p ^ (B - 1) by
        rw [hwm, Nat.mod_eq_of_lt hw_lt])
    rcases Int.modEq_iff_dvd.mp hw_mod with ⟨q, hq⟩
    have hlin : (p : ℤ) * (w' : ℤ) + c ≡ (p : ℤ) * (w : ℤ) + c [ZMOD ((p ^ B : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨q, by
        calc ((p : ℤ) * (w : ℤ) + c) - ((p : ℤ) * (w' : ℤ) + c)
            = (p : ℤ) * ((w : ℤ) - (w' : ℤ)) := by ring
          _ = (p : ℤ) * (((p ^ (B - 1) : ℕ) : ℤ) * q) := by rw [hq]
          _ = ((p ^ B : ℕ) : ℤ) * q := by rw [hpow_eq]; ring⟩
    have h2eq : (2 : ℤ) * (oddChildModP p c (B + 1) w' : ℤ) ≡
        (2 : ℤ) * (oddChildModP p c B w : ℤ) [ZMOD ((p ^ B : ℕ) : ℤ)] :=
      (hmod1.trans hlin).trans hmod2.symm
    rcases Int.modEq_iff_dvd.mp h2eq with ⟨q', hq'⟩
    have hcop2 : IsCoprime (2 : ℤ) ((p ^ B : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (coprime_two_pow_p hp_odd)
    have hdvd_d : ((p ^ B : ℕ) : ℤ) ∣
        ((oddChildModP p c B w : ℤ) - (oddChildModP p c (B + 1) w' : ℤ)) :=
      hcop2.symm.dvd_of_dvd_mul_left ⟨q', by linarith⟩
    have hnat : oddChildModP p c (B + 1) w' % p ^ B = oddChildModP p c B w % p ^ B :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_d)
    rwa [Nat.mod_eq_of_lt hu_lt] at hnat

/-! ## 3. Exact Off-Shell Two-Map Identity, Policy Equivariance & Shell Sandwich -/

lemma klCycleSum_off_shell_eq_mul2 {p B u r : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hu_off : u ∉ oddChildLevel2Shell p c (B - 1))
    (hr : r ∈ liftFiber p B u) :
    klCycleSum p c (B + 1) α v r =
      (2 : ℝ) ^ (-α) * klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 r) := by
  rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
  have hr_off : r ∉ oddChildLevel2Shell p c B := fun hs =>
    hu_off (hrm ▸ (oddChildLevel2Shell_lift_iff hp hB hr_mem).mp hs)
  rw [klCycleSum_two_map_recurrence hp hp_odd (by omega) hα hr_mem,
      dualCP_eq_zero_of_not_mem_shell hp hp_odd hc (by omega) hr_off]
  ring

/-- **Theorem 1 (`bellman_eigenvector_off_shell_mul2_eq`):**
On the exact `(p - 1) / p` off-shell complement `C_B \ oddChildLevel2Shell p c (B - 1)`,
every exact positive Bellman eigenvector obeys `v u = 2^{-α} * v (2u mod p^B)`. -/
theorem bellman_eigenvector_off_shell_mul2_eq {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hu : u ∈ coprimeModP p B) (hu_off : u ∉ oddChildLevel2Shell p c (B - 1)) :
    v u = (2 : ℝ) ^ (-α) * v (mul2PowP p B 1 u) := by
  rcases heig with ⟨hμ, _, hle, hmin⟩
  have h2u : mul2PowP p B 1 u ∈ coprimeModP p B := mul2PowP_mem hp hp_odd (by omega) hu
  have hq_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hge : (2 : ℝ) ^ (-α) * (μ * v (mul2PowP p B 1 u)) ≤ μ * v u := by
    rcases hmin u hu with ⟨r, hr, hreq⟩
    rw [← hreq, klCycleSum_off_shell_eq_mul2 hp hp_odd hc hB hα hu_off hr]
    exact mul_le_mul_of_nonneg_left
      (hle _ h2u _ (mul2PowP_liftFiber_mem hp hp_odd (by omega) hr)) hq_pos.le
  have hle_m : μ * v u ≤ (2 : ℝ) ^ (-α) * (μ * v (mul2PowP p B 1 u)) := by
    rcases hmin (mul2PowP p B 1 u) h2u with ⟨s, hs, hseq⟩
    rw [← mul2PowP_bij_liftFiber hp hp_odd (by omega) hu] at hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    calc μ * v u ≤ klCycleSum p c (B + 1) α v r := hle u hu r hr
      _ = (2 : ℝ) ^ (-α) * klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 r) :=
          klCycleSum_off_shell_eq_mul2 hp hp_odd hc hB hα hu_off hr
      _ = (2 : ℝ) ^ (-α) * (μ * v (mul2PowP p B 1 u)) := by rw [hseq]
  have hμeq : μ * v u = μ * ((2 : ℝ) ^ (-α) * v (mul2PowP p B 1 u)) := by linarith
  exact mul_left_cancel₀ hμ.ne' hμeq

/-- **Theorem 2 (`bellman_optimal_policy_off_shell_mul2_equivariant`):**
For every off-shell `u ∈ C_B \ oddChildLevel2Shell p c (B - 1)`, a lift `r ∈ liftFiber p B u`
achieves the minimum of `klCycleSum` on `liftFiber p B u` iff `2r mod p^{B+1}` achieves the
minimum on `liftFiber p B (2u mod p^B)`. Explains `DE-0378`. -/
theorem bellman_optimal_policy_off_shell_mul2_equivariant
    {p B u r : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hu : u ∈ coprimeModP p B) (hu_off : u ∉ oddChildLevel2Shell p c (B - 1))
    (hr : r ∈ liftFiber p B u) :
    klCycleSum p c (B + 1) α v r = μ * v u ↔
      klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 r) = μ * v (mul2PowP p B 1 u) := by
  have hv_eq := bellman_eigenvector_off_shell_mul2_eq hp hp_odd hc hB hα heig hu hu_off
  have hrec := klCycleSum_off_shell_eq_mul2 hp hp_odd hc hB hα hu_off hr (v := v)
  have hq_ne : (2 : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  rw [hrec, hv_eq, show μ * ((2 : ℝ) ^ (-α) * v (mul2PowP p B 1 u)) =
      (2 : ℝ) ^ (-α) * (μ * v (mul2PowP p B 1 u)) by ring]
  exact mul_right_inj' hq_ne

/-- **Theorem 3 (`bellman_eigenvector_shell_two_map_sandwich`):**
For every `w ∈ C_{B-1}`, setting `u = oddChildModP p c B w ∈ oddChildLevel2Shell p c (B - 1)`
and `F_w = liftFiber p (B - 1) w`, `μ * v u` obeys the exact two-map min/max sandwich. -/
theorem bellman_eigenvector_shell_two_map_sandwich
    {p B w : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hw : w ∈ coprimeModP p (B - 1)) :
    let u := oddChildModP p c B w
    let hne := liftFiber_nonempty hp (by omega) hw
    (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 u) +
        ((p : ℝ) / 2) ^ α * (liftFiber p (B - 1) w).inf' hne v ≤ μ * v u ∧
    μ * v u ≤ (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 u) +
        ((p : ℝ) / 2) ^ α * (liftFiber p (B - 1) w).sup' hne v := by
  intro u hne
  rcases heig with ⟨_, _, hle, hmin⟩
  have hu : u ∈ coprimeModP p B := oddChildModP_mem hp hp_odd hc (by omega)
  have h2u : mul2PowP p B 1 u ∈ coprimeModP p B := mul2PowP_mem hp hp_odd (by omega) hu
  have hq_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hwo_pos : 0 < ((p : ℝ) / 2) ^ α :=
    Real.rpow_pos_of_pos (by have := hp.pos; positivity) _
  have hshell_mem : ∀ r ∈ liftFiber p B u,
      ∃ w' ∈ liftFiber p (B - 1) w, r = oddChildModP p c (B + 1) w' := by
    intro r hr
    rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
    have hu_sh : u ∈ oddChildLevel2Shell p c (B - 1) := by
      have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := B - 1) (c := c)
        hp hp_odd hc (by omega)).1
      rw [← himg]
      refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      change oddChildModP p c (B - 1 + 1) w = oddChildModP p c B w
      rw [show B - 1 + 1 = B by omega]
    have hr_sh : r ∈ oddChildLevel2Shell p c B :=
      (oddChildLevel2Shell_lift_iff hp hB hr_mem).mpr (by rwa [hrm])
    have himgB := (oddChildModP_image_eq_level2_shell (p := p) (k := B) (c := c)
      hp hp_odd hc (by omega)).1
    rw [← himgB] at hr_sh
    rcases Finset.mem_image.mp hr_sh with ⟨w', hw', rfl⟩
    refine ⟨w', (oddChildModP_liftFiber_iff hp hp_odd hc hB hw hw').mp hr, rfl⟩
  constructor
  · rcases hmin u hu with ⟨r, hr, hreq⟩
    rcases hshell_mem r hr with ⟨w', hw', rfl⟩
    have hw'_mem : w' ∈ coprimeModP p B := by
      simpa [show B - 1 + 1 = B by omega] using (mem_liftFiber_iff.mp hw').1
    rw [← hreq, klCycleSum_two_map_recurrence hp hp_odd (by omega) hα (mem_liftFiber_iff.mp hr).1,
        dualCP_oddChildModP_eq hp hp_odd (by omega) hw'_mem]
    have h1 := mul_le_mul_of_nonneg_left
      (hle _ h2u _ (mul2PowP_liftFiber_mem hp hp_odd (by omega) hr)) hq_pos.le
    have h2 := mul_le_mul_of_nonneg_left (Finset.inf'_le v hw') hwo_pos.le
    linarith
  · rcases hmin (mul2PowP p B 1 u) h2u with ⟨s, hs, hseq⟩
    rw [← mul2PowP_bij_liftFiber hp hp_odd (by omega) hu] at hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    rcases hshell_mem r hr with ⟨w', hw', rfl⟩
    have hw'_mem : w' ∈ coprimeModP p B := by
      simpa [show B - 1 + 1 = B by omega] using (mem_liftFiber_iff.mp hw').1
    calc μ * v u ≤ klCycleSum p c (B + 1) α v (oddChildModP p c (B + 1) w') := hle u hu _ hr
      _ = (2 : ℝ) ^ (-α) * klCycleSum p c (B + 1) α v
            (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) w')) +
          ((p : ℝ) / 2) ^ α * dualCP p c (B + 1) v (oddChildModP p c (B + 1) w') :=
          klCycleSum_two_map_recurrence hp hp_odd (by omega) hα (mem_liftFiber_iff.mp hr).1
      _ = (2 : ℝ) ^ (-α) * (μ * v (mul2PowP p B 1 u)) + ((p : ℝ) / 2) ^ α * v w' := by
          rw [hseq, dualCP_oddChildModP_eq hp hp_odd (by omega) hw'_mem]
      _ ≤ (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 u) +
            ((p : ℝ) / 2) ^ α * (liftFiber p (B - 1) w).sup' hne v := by
          linarith [mul_le_mul_of_nonneg_left (Finset.le_sup' v hw') hwo_pos.le]

end

end CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

-- APAF Bioinformatics | KrasikovBellmanEigenvectorTwoMapBase.lean | Approved | 2026-12-25
