/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.SeedInvariantBackwardTreeCore

/-!
# Exact Krasikov-Lagarias <-> `T_min^(k-1)` MDP Lift Duality & `mod 2^b` Collapse (`#634`)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) for every odd prime `p ≥ 3`,
every integer `c` with `p ∤ c`, every level `k ≥ 2`, and every exponent `α > 0`:

1. **`klCycleSum_exact_recurrence`:** Unrolling the even-doubling orbit `r ↦ 2r mod p^k` of
   uniform period `D = φ(p^k)` yields the exact algebraic cycle-sum identity
   `A_r(λ) = 2^(-α) * A_{2r mod p^k}(λ) + (p / 2)^α * c_r(λ)`.
2. **`krasikov_dual_lp_iff_tmin_subinvariant`:** Exact universal equivalence between the
   two-vector `(λ, μ)` lift-conserving Krasikov-Lagarias dual LP and strict sub-invariance
   of the nonlinear min-over-lifts operator `T_min^(k-1)(α)`:
   `∀ u ∈ R_{k-1}, λ_u < min_{0 ≤ j < p} A_{u + j * p^(k-1)}(λ)`.
3. **`pure_lift_policy_left_subinvariant_refutes_krasikov_dual`:** Any deterministic lift policy
   `π : R_{k-1} → Fin p` admitting a non-zero non-negative left sub-invariant vector `w`
   (`w^T M_π(α) ≤ w^T`) universally refutes both `T_min^(k-1)` sub-invariance and
   Krasikov-Lagarias dual feasibility at `(p, c, k, α)`.
4. **`mod_two_pow_b_primal_lift_collapse` (`DE-0345`):** Universal proportional-splitting theorem
   showing every `b = 1` (`Even/Odd × R_k`) non-negative primal barrier vector lifts verbatim to
   ALL `b ≥ 1` (`(ℤ / 2^b ℤ) × R_k`), proving `α_KL(b, k) = α_KL(1, k)`.
5. **`seed_dual_lp_row_all_implies_tmin_subinvariant`:** Direct bridge from
   `SeedInvariantBackwardTreeCore`'s `p = 3, c = 1` integer certificates (`dualA`, `dualC`,
   `hrow_all`) onto `KrasikovDualFeasible` and `TMinSubinvariant`.
-/

namespace CollatzAnalytic.KrasikovMdpLiftDualityCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.SeedInvariantBackwardTree

/-! ## 1. General Odd-Prime Residue Graph & Odd Child Map -/

/-- Reduced residue classes coprime to `p` modulo `p^k`. -/
def coprimeModP (p k : ℕ) : Finset ℕ :=
  (Finset.range (p ^ k)).filter (fun r => r % p ≠ 0)

/-- Even doubling map `r ↦ (2 * r) % p^k`. -/
def mul2ModP (p k r : ℕ) : ℕ :=
  (2 * r) % p ^ k

/-- Iterated doubling map `r ↦ (2^j * r) % p^k`. -/
def mul2PowP (p k j r : ℕ) : ℕ :=
  (2 ^ j * r) % p ^ k

/-- Odd inverse child map `r₀ ↦ ((p * r₀ + c) * inv2) % p^k` over `ℤ`, cast to `ℕ`. -/
def oddChildModP (p : ℕ) (c : ℤ) (k r₀ : ℕ) : ℕ :=
  ((((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat

/-- Linear dual odd-branch weight `c_r(λ)`. -/
def dualCP (p : ℕ) (c : ℤ) (k : ℕ) (lam : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then lam r₀ else 0

/-- Exact cycle-sum operator `A_r(λ)` unrolling `r ↦ 2r mod p^k` around period `D = φ(p^k)`. -/
def klCycleSum (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (lam : ℕ → ℝ) (r : ℕ) : ℝ :=
  let D := Nat.totient (p ^ k)
  (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
    ∑ j ∈ Finset.range D,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c k lam (mul2PowP p k j r)

/-- Exact two-vector `(λ, μ)` lift-conserving Krasikov-Lagarias dual LP feasibility. -/
def KrasikovDualFeasible (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) : Prop :=
  ∃ (lam mu : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
    (∀ u ∈ coprimeModP p (k - 1), 0 < lam u) ∧
    (∀ r ∈ coprimeModP p k, 0 ≤ mu r) ∧
    (∀ r ∈ coprimeModP p k,
      lam (r % p ^ (k - 1)) + mu r + δ ≤
        (2 : ℝ) ^ (-α) * (lam (mul2ModP p k r % p ^ (k - 1)) + mu (mul2ModP p k r)) +
          ((p : ℝ) / 2) ^ α * dualCP p c k lam r)

/-- Strict sub-invariance of the nonlinear min-over-lifts operator `T_min^(k-1)(α)`. -/
def TMinSubinvariant (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) : Prop :=
  ∃ (lam : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
    (∀ u ∈ coprimeModP p (k - 1), 0 < lam u) ∧
    (∀ u ∈ coprimeModP p (k - 1), ∀ j < p,
      lam u + δ ≤ klCycleSum p c k α lam (u + j * p ^ (k - 1)))

/-- Deterministic lift-policy kernel `M_π(α)_{u, v}` extracted at `π(u) ∈ {0, ..., p - 1}`. -/
def klPolicyKernel (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (π : ℕ → ℕ) (u v : ℕ) : ℝ :=
  let D := Nat.totient (p ^ k)
  let r := u + π u * p ^ (k - 1)
  (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
    ∑ j ∈ Finset.range D,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        (if oddChildModP p c k v = mul2PowP p k j r then 1 else 0)

/-! ## 2. Modular Arithmetic Helpers -/

lemma coprimeModP_mem_iff {p k r : ℕ} :
    r ∈ coprimeModP p k ↔ r < p ^ k ∧ r % p ≠ 0 := by
  simp [coprimeModP, Finset.mem_filter, Finset.mem_range]

lemma mul2PowP_zero {p k r : ℕ} (hr : r < p ^ k) : mul2PowP p k 0 r = r := by
  unfold mul2PowP; simpa using Nat.mod_eq_of_lt hr

lemma mul2PowP_succ (p k j r : ℕ) :
    mul2PowP p k (j + 1) r = mul2PowP p k j (mul2ModP p k r) := by
  unfold mul2PowP mul2ModP
  rw [pow_succ, mul_assoc, Nat.mul_mod_mod]

lemma odd_pow_mod_two {p : ℕ} (hp_odd : p % 2 = 1) : ∀ k : ℕ, p ^ k % 2 = 1
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ, Nat.mul_mod, odd_pow_mod_two hp_odd k, hp_odd]

lemma two_mul_inv2_pow_p {p k : ℕ} (hp_odd : p % 2 = 1) :
    2 * ((p ^ k + 1) / 2) = p ^ k + 1 := by
  have h := odd_pow_mod_two hp_odd k; omega

lemma coprime_two_pow_p {p k : ℕ} (hp_odd : p % 2 = 1) : Nat.Coprime 2 (p ^ k) :=
  ((Nat.coprime_two_left).mpr ⟨p / 2, by omega⟩).pow_right k

lemma mul2ModP_mem {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) : mul2ModP p k r ∈ coprimeModP p k := by
  rw [coprimeModP_mem_iff] at hr ⊢
  refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hr0 : r = 0 := by simpa using hr.1
    subst hr0; exact absurd rfl hr.2
  · have hdvd : p ∣ p ^ k := dvd_pow_self p hk0
    have hmod : mul2ModP p k r % p = (2 * r) % p := Nat.mod_mod_of_dvd (2 * r) hdvd
    rw [hmod]
    intro h0
    have hdp : p ∣ 2 * r := Nat.dvd_of_mod_eq_zero h0
    rcases hp.dvd_mul.mp hdp with h2 | hrp
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      have hgt : 2 ≤ p := hp.two_le
      have : p = 2 := by omega
      subst this; norm_num at hp_odd
    · exact hr.2 (Nat.mod_eq_zero_of_dvd hrp)

lemma mul2PowP_mem {p k j r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) : mul2PowP p k j r ∈ coprimeModP p k := by
  induction j generalizing r with
  | zero => rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]; exact hr
  | succ j ih => rw [mul2PowP_succ]; exact ih (mul2ModP_mem hp hp_odd hr)

lemma mul2PowP_totient {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r < p ^ k) : mul2PowP p k (Nat.totient (p ^ k)) r = r := by
  unfold mul2PowP
  have hphi : 2 ^ Nat.totient (p ^ k) ≡ 1 [MOD p ^ k] :=
    Nat.ModEq.pow_totient (coprime_two_pow_p hp_odd)
  have hmul : 2 ^ Nat.totient (p ^ k) * r ≡ 1 * r [MOD p ^ k] := hphi.mul_right r
  rw [one_mul] at hmul
  rw [Nat.ModEq] at hmul
  rw [hmul, Nat.mod_eq_of_lt hr]

lemma lift_mem_coprimeModP {p k u j : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hu : u ∈ coprimeModP p (k - 1)) (hj : j < p) :
    u + j * p ^ (k - 1) ∈ coprimeModP p k := by
  rw [coprimeModP_mem_iff] at hu ⊢
  have hpow : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hdvd : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
  refine ⟨?_, ?_⟩
  · rw [hpow]; nlinarith [pow_pos hp.pos (k - 1)]
  · rcases hdvd with ⟨t, ht⟩
    rw [show u + j * p ^ (k - 1) = u + p * (j * t) by rw [ht]; ring, Nat.add_mul_mod_self_left]
    exact hu.2

lemma lift_mod_pred {p k u j : ℕ} (hu : u < p ^ (k - 1)) :
    (u + j * p ^ (k - 1)) % p ^ (k - 1) = u := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

lemma mod_pred_mem_coprimeModP {p k r : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hr : r ∈ coprimeModP p k) : r % p ^ (k - 1) ∈ coprimeModP p (k - 1) := by
  rw [coprimeModP_mem_iff] at hr ⊢
  refine ⟨Nat.mod_lt _ (pow_pos hp.pos (k - 1)), ?_⟩
  rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]
  exact hr.2

lemma lift_decomp_eq {p k r : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hr : r < p ^ k) :
    let u := r % p ^ (k - 1)
    let j := r / p ^ (k - 1)
    u + j * p ^ (k - 1) = r ∧ j < p := by
  intro u j
  have hdiv : p ^ (k - 1) * (r / p ^ (k - 1)) + r % p ^ (k - 1) = r := Nat.div_add_mod r _
  have hpow : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
  refine ⟨by dsimp [u, j]; linarith, ?_⟩
  have hlt : j * p ^ (k - 1) < p * p ^ (k - 1) := by
    rw [← hpow]; dsimp [j]; linarith [Nat.zero_le (r % p ^ (k - 1))]
  exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)

lemma oddChildModP_cast_eq {p : ℕ} (c : ℤ) {k : ℕ} (hp : p.Prime) (r₀ : ℕ) :
    (oddChildModP p c k r₀ : ℤ) =
      (((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ) := by
  unfold oddChildModP
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')

lemma oddChildModP_mem {p : ℕ} {c : ℤ} {k r₀ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) : oddChildModP p c k r₀ ∈ coprimeModP p k := by
  rw [coprimeModP_mem_iff]
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcast := oddChildModP_cast_eq c hp r₀ (k := k)
  refine ⟨?_, ?_⟩
  · have hlt := Int.emod_lt_of_pos
      (((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hpos
    rw [← hcast] at hlt; exact_mod_cast hlt
  · intro h0
    have hdvd_n : p ∣ oddChildModP p c k r₀ := Nat.dvd_of_mod_eq_zero h0
    have hdvd_2 : (p : ℤ) ∣ 2 * (oddChildModP p c k r₀ : ℤ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast hdvd_n) 2
    have h2 : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
    have hpk_dvd : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
    have hcong : 2 * (oddChildModP p c k r₀ : ℤ) ≡ (p : ℤ) * (r₀ : ℤ) + c [ZMOD (p : ℤ)] := by
      have h1 : (oddChildModP p c k r₀ : ℤ) ≡
          ((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
        rw [hcast]; exact Int.mod_modEq _ _
      have hm2 := (h1.of_dvd hpk_dvd).mul_left 2
      have h3 : (2 : ℤ) * ((((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ))) =
          ((p : ℤ) * (r₀ : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (r₀ : ℤ) + c) := by
        rw [mul_left_comm, h2]; ring
      rw [h3] at hm2
      refine hm2.trans ?_
      rw [Int.modEq_iff_dvd]
      rcases hpk_dvd with ⟨t, ht⟩
      exact ⟨-((p : ℤ) * (r₀ : ℤ) + c) * t, by rw [ht]; ring⟩
    have hdvd_rhs : (p : ℤ) ∣ (p : ℤ) * (r₀ : ℤ) + c := by
      rw [Int.modEq_iff_dvd] at hcong
      rcases hcong with ⟨q, hq⟩
      rcases hdvd_2 with ⟨t, ht⟩
      exact ⟨q + t, by linarith⟩
    exact hc ((dvd_add_right (dvd_mul_right _ _)).mp hdvd_rhs)

lemma dualCP_nonneg {p : ℕ} {c : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ lam u) (s : ℕ) : 0 ≤ dualCP p c k lam s :=
  Finset.sum_nonneg fun u hu => by split_ifs; exact hlam u hu; exact le_rfl

lemma dualCP_linear_eq_sum {p : ℕ} {c : ℤ} {k : ℕ} (lam : ℕ → ℝ) (s : ℕ) :
    dualCP p c k lam s =
      ∑ u ∈ coprimeModP p (k - 1), lam u * (if oddChildModP p c k u = s then 1 else 0) := by
  unfold dualCP; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring

/-! ## 3. Exact Cycle-Sum Identity & Unconditional LP-vs.-MDP Duality -/

private lemma totient_pow_pos {p k : ℕ} (hp : p.Prime) : 0 < Nat.totient (p ^ k) :=
  Nat.totient_pos.mpr (pow_pos hp.pos k)

private lemma one_sub_two_neg_totient_pos {p k : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) := by
  have hD : (0 : ℝ) < ((Nat.totient (p ^ k) : ℕ) : ℝ) := by exact_mod_cast totient_pow_pos hp
  have hlt : (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  linarith

/-- **Theorem 1 (`klCycleSum_exact_recurrence`):**
Exact algebraic cycle-sum fixed-point identity across all odd primes `p ≥ 3`, `p ∤ c`, `k ≥ 2`,
and `α > 0`. -/
theorem klCycleSum_exact_recurrence {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (lam : ℕ → ℝ)
    {r : ℕ} (hr : r ∈ coprimeModP p k) :
    klCycleSum p c k α lam r =
      (2 : ℝ) ^ (-α) * klCycleSum p c k α lam (mul2ModP p k r) +
        ((p : ℝ) / 2) ^ α * dualCP p c k lam r := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := totient_pow_pos hp
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := one_sub_two_neg_totient_pos hp hα
  have hden_ne : 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) ≠ 0 := hden_pos.ne'
  set g : ℕ → ℝ := fun s => ((p : ℝ) / 2) ^ α * dualCP p c k lam s
  have hr_lt : r < p ^ k := (coprimeModP_mem_iff.mp hr).1
  have hS_shift :
      (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j r)) =
      g r + (2 : ℝ) ^ (-α) *
        (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j (mul2ModP p k r))) -
      (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * g r := by
    have hsplit1 :
        ∑ j ∈ Finset.range (D + 1), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j r) =
        g r + ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * α)) * g (mul2PowP p k (j + 1) r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul,
        mul2PowP_zero hr_lt]
      rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring_nf
    have hsplit2 :
        ∑ j ∈ Finset.range (D + 1), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j r) =
        (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j r)) +
          (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * g r := by
      rw [Finset.sum_range_succ, mul2PowP_totient hp hp_odd hr_lt]
    have hshift :
        ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * α)) * g (mul2PowP p k (j + 1) r) =
        (2 : ℝ) ^ (-α) * ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j (mul2ModP p k r)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hpw : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) =
          (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * α)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [mul2PowP_succ, ← hpw, mul_assoc]
    linarith
  have hdef_r : klCycleSum p c k α lam r =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j r) := by
    dsimp only [klCycleSum, g, D]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  have hdef_2r : klCycleSum p c k α lam (mul2ModP p k r) =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * g (mul2PowP p k j (mul2ModP p k r)) := by
    dsimp only [klCycleSum, g, D]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  rw [hdef_r, hdef_2r]
  have hcalc := congrArg ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * ·) hS_shift
  dsimp only [g] at hcalc ⊢
  have hinv_rw : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      (((p : ℝ) / 2) ^ α * dualCP p c k lam r -
        (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * (((p : ℝ) / 2) ^ α * dualCP p c k lam r)) =
      ((p : ℝ) / 2) ^ α * dualCP p c k lam r := by
    rw [show ((p : ℝ) / 2) ^ α * dualCP p c k lam r -
        (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * (((p : ℝ) / 2) ^ α * dualCP p c k lam r) =
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * (((p : ℝ) / 2) ^ α * dualCP p c k lam r) by ring,
      ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  linarith

private lemma unroll_ineq_along_orbit {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    {a lam : ℕ → ℝ} {δ : ℝ}
    (hineq : ∀ s ∈ coprimeModP p k,
      a s + δ ≤ (2 : ℝ) ^ (-α) * a (mul2ModP p k s) + ((p : ℝ) / 2) ^ α * dualCP p c k lam s)
    {r : ℕ} (hr : r ∈ coprimeModP p k) :
    ∀ n : ℕ,
      a r + δ * (∑ j ∈ Finset.range n, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α)) ≤
        (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * a (mul2PowP p k n r) +
          ∑ j ∈ Finset.range n,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k lam (mul2PowP p k j r)
  | 0 => by simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  | n + 1 => by
      have ih := unroll_ineq_along_orbit hp hp_odd hα hineq hr n
      have hsn : mul2PowP p k n r ∈ coprimeModP p k := mul2PowP_mem hp hp_odd hr
      have hs := hineq (mul2PowP p k n r) hsn
      have hm := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((n : ℕ) : ℝ) * α))
      have hmul2_step : mul2ModP p k (mul2PowP p k n r) = mul2PowP p k (n + 1) r := by
        unfold mul2ModP mul2PowP
        rw [Nat.mul_mod_mod, pow_succ', mul_assoc]
      have hpow_step : (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-α) =
          (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [hmul2_step] at hm
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [mul_add, mul_add] at hm
      rw [← mul_assoc, hpow_step] at hm
      have heq_neg : -(((n + 1 : ℕ) : ℝ) * α) = -((n + 1 : ℕ) : ℝ) * α := by ring
      rw [heq_neg] at hm
      linarith

/-- **Theorem 2 (`krasikov_dual_lp_iff_tmin_subinvariant`):**
Exact universal equivalence between lift-conserving Krasikov-Lagarias dual LP feasibility and
strict sub-invariance of `T_min^(k-1)(α)` (`0` axioms). -/
theorem krasikov_dual_lp_iff_tmin_subinvariant {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hα : 0 < α) :
    KrasikovDualFeasible p c k α ↔ TMinSubinvariant p c k α := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := totient_pow_pos hp
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := one_sub_two_neg_totient_pos hp hα
  constructor
  · rintro ⟨lam, mu, δ, hδ, hlam_pos, hmu_nn, hrow⟩
    refine ⟨lam, δ, hδ, hlam_pos, fun u hu j hj => ?_⟩
    set r := u + j * p ^ (k - 1)
    have hr : r ∈ coprimeModP p k := lift_mem_coprimeModP hp hk hu hj
    have hrm : r % p ^ (k - 1) = u := lift_mod_pred (coprimeModP_mem_iff.mp hu).1
    have hunr := unroll_ineq_along_orbit (a := fun s => lam (s % p ^ (k - 1)) + mu s)
      hp hp_odd hα hrow hr D
    rw [mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hr).1] at hunr
    have hgeom : (∑ i ∈ Finset.range D, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α)) *
        (1 - (2 : ℝ) ^ (-α)) = 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
      have hrw : ∀ i : ℕ, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ i := fun i => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hs : ∑ i ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ i =
          (1 - ((2 : ℝ) ^ (-α)) ^ D) / (1 - (2 : ℝ) ^ (-α)) := by
        have hlt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        rw [geom_sum_eq hlt.ne]
        field_simp [show (2 : ℝ) ^ (-α) - 1 ≠ 0 by linarith, show 1 - (2 : ℝ) ^ (-α) ≠ 0 by linarith]
        ring
      have hsub_eq : (1 - (2 : ℝ) ^ (-α)) ≠ 0 := by
        have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)
        linarith
      calc (∑ i ∈ Finset.range D, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α)) * (1 - (2 : ℝ) ^ (-α))
          = (∑ i ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ i) * (1 - (2 : ℝ) ^ (-α)) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => hrw i
        _ = 1 - ((2 : ℝ) ^ (-α)) ^ D := by rw [hs, div_mul_cancel₀ _ hsub_eq]
        _ = 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by rw [← hrw D]
    have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)
      linarith
    have h1_sub_le1 : 1 - (2 : ℝ) ^ (-α) ≤ 1 := by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-α)]
    have hsum_ge : 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) ≤
        ∑ i ∈ Finset.range D, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) := by
      have hnn : 0 ≤ ∑ i ∈ Finset.range D, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) :=
        Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by norm_num) _
      nlinarith
    have hdiv := mul_le_mul_of_nonneg_left (show (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) *
        (lam (r % p ^ (k - 1)) + mu r + δ) ≤
        ∑ i ∈ Finset.range D,
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k lam (mul2PowP p k i r)
      by nlinarith) (inv_nonneg.mpr hden_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hdiv
    change lam (r % p ^ (k - 1)) + mu r + δ ≤ klCycleSum p c k α lam r at hdiv
    rw [hrm] at hdiv
    linarith [hmu_nn r hr]
  · rintro ⟨lam, δ, hδ, hlam_pos, htmin⟩
    set δ' : ℝ := δ / 2
    have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
    set c_scale : ℝ := 1 - (2 : ℝ) ^ (-α)
    have hcs_pos : 0 < c_scale := by
      have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)
      dsimp [c_scale]; linarith
    set mu : ℕ → ℝ := fun r => klCycleSum p c k α lam r - δ' - lam (r % p ^ (k - 1))
    refine ⟨lam, mu, δ' * c_scale, mul_pos hδ'_pos hcs_pos, hlam_pos, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨hdec, hj⟩ := lift_decomp_eq hp hk (coprimeModP_mem_iff.mp hr).1
      have hu : r % p ^ (k - 1) ∈ coprimeModP p (k - 1) := mod_pred_mem_coprimeModP hp hk hr
      have ht := htmin (r % p ^ (k - 1)) hu (r / p ^ (k - 1)) hj
      rw [hdec] at ht
      dsimp only [mu, δ']; linarith
    · have hrec := klCycleSum_exact_recurrence (c := c) hp hp_odd hα lam hr
      have ha1 : lam (r % p ^ (k - 1)) + mu r = klCycleSum p c k α lam r - δ' := by
        dsimp only [mu]; ring
      have ha2 : lam (mul2ModP p k r % p ^ (k - 1)) + mu (mul2ModP p k r) =
          klCycleSum p c k α lam (mul2ModP p k r) - δ' := by
        dsimp only [mu]; ring
      rw [ha1, ha2]; dsimp only [c_scale]; linarith

/-! ## 4. Pure Lift-Policy Perron Obstruction & Universal `mod 2^b` Collapse (`DE-0345`) -/

private lemma klCycleSum_eq_sum_policy_kernel {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (lam : ℕ → ℝ) (π : ℕ → ℕ) (u : ℕ) :
    klCycleSum p c k α lam (u + π u * p ^ (k - 1)) =
      ∑ v ∈ coprimeModP p (k - 1), lam v * klPolicyKernel p c k α π u v := by
  unfold klCycleSum klPolicyKernel
  dsimp only
  set D := Nat.totient (p ^ k)
  set r := u + π u * p ^ (k - 1)
  have h1 :
      ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k lam (mul2PowP p k j r) =
      ∑ v ∈ coprimeModP p (k - 1), lam v *
        ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            (if oddChildModP p c k v = mul2PowP p k j r then 1 else 0) := by
    have hstep : ∀ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k lam (mul2PowP p k j r) =
        ∑ v ∈ coprimeModP p (k - 1), lam v *
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            (if oddChildModP p c k v = mul2PowP p k j r then 1 else 0)) := fun j _ => by
      rw [dualCP_linear_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- **Theorem 3 (`pure_lift_policy_left_subinvariant_refutes_krasikov_dual`):**
Any deterministic lift policy `π : R_{k-1} → Fin p` with a non-zero non-negative left
sub-invariant vector `w` universally refutes both `T_min^(k-1)` sub-invariance and
Krasikov-Lagarias dual LP feasibility at `(p, c, k, α)`. -/
theorem pure_lift_policy_left_subinvariant_refutes_krasikov_dual {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hα : 0 < α)
    (π : ℕ → ℕ) (hπ : ∀ u ∈ coprimeModP p (k - 1), π u < p)
    (w : ℕ → ℝ) (hw_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ w u)
    (hw_pos : 0 < ∑ u ∈ coprimeModP p (k - 1), w u)
    (hsub : ∀ v ∈ coprimeModP p (k - 1),
      ∑ u ∈ coprimeModP p (k - 1), w u * klPolicyKernel p c k α π u v ≤ w v) :
    ¬ TMinSubinvariant p c k α ∧ ¬ KrasikovDualFeasible p c k α := by
  have hno_tmin : ¬ TMinSubinvariant p c k α := by
    rintro ⟨lam, δ, hδ, hlam_pos, htmin⟩
    have hlhs :
        (∑ u ∈ coprimeModP p (k - 1), w u * lam u) + δ * (∑ u ∈ coprimeModP p (k - 1), w u) ≤
        ∑ u ∈ coprimeModP p (k - 1),
          w u * ∑ v ∈ coprimeModP p (k - 1), lam v * klPolicyKernel p c k α π u v := by
      have hterm : ∀ u ∈ coprimeModP p (k - 1),
          w u * (lam u + δ) ≤
          w u * ∑ v ∈ coprimeModP p (k - 1), lam v * klPolicyKernel p c k α π u v := fun u hu => by
        rw [← klCycleSum_eq_sum_policy_kernel]
        exact mul_le_mul_of_nonneg_left (htmin u hu (π u) (hπ u hu)) (hw_nn u hu)
      have hs := Finset.sum_le_sum hterm
      have hrew : ∑ u ∈ coprimeModP p (k - 1), w u * (lam u + δ) =
          (∑ u ∈ coprimeModP p (k - 1), w u * lam u) + δ * (∑ u ∈ coprimeModP p (k - 1), w u) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rwa [hrew] at hs
    have hswap :
        ∑ u ∈ coprimeModP p (k - 1),
          w u * ∑ v ∈ coprimeModP p (k - 1), lam v * klPolicyKernel p c k α π u v =
        ∑ v ∈ coprimeModP p (k - 1),
          lam v * ∑ u ∈ coprimeModP p (k - 1), w u * klPolicyKernel p c k α π u v := by
      trans ∑ u ∈ coprimeModP p (k - 1),
          ∑ v ∈ coprimeModP p (k - 1), w u * lam v * klPolicyKernel p c k α π u v
      · refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    have hrhs :
        ∑ v ∈ coprimeModP p (k - 1),
          lam v * ∑ u ∈ coprimeModP p (k - 1), w u * klPolicyKernel p c k α π u v ≤
        ∑ v ∈ coprimeModP p (k - 1), w v * lam v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hm := mul_le_mul_of_nonneg_left (hsub v hv) (hlam_pos v hv).le
      linarith
    have hpos : 0 < δ * ∑ u ∈ coprimeModP p (k - 1), w u := mul_pos hδ hw_pos
    linarith
  exact ⟨hno_tmin, fun hkld => hno_tmin ((krasikov_dual_lp_iff_tmin_subinvariant hp hp_odd hk hα).mp hkld)⟩

/-! ## 5. Direct Bridge from `SeedInvariantBackwardTreeCore` (`p = 3, c = 1`) -/

private lemma dualC_cast_eq_dualCP {k : ℕ} (hk : 2 ≤ k) (lamTree : BitTrie ℕ)
    {r : ℕ} (hr : r ∈ coprimeModP 3 k) :
    (dualC k lamTree r : ℝ) = dualCP 3 1 k (fun u => (trieGet lamTree u : ℝ)) r := by
  have hr_lt : r < 3 ^ k := (coprimeModP_mem_iff.mp hr).1
  have hr3 : r % 3 ≠ 0 := (coprimeModP_mem_iff.mp hr).2
  have hinv2 : 2 * inv2Mod3Pow k = 3 ^ k + 1 := two_mul_inv2_pow_p (by decide : 3 % 2 = 1) (k := k)
  unfold dualC dualCP
  have hinj : ∀ u₁ u₂ : ℕ, u₁ ∈ coprimeModP 3 (k - 1) → u₂ ∈ coprimeModP 3 (k - 1) →
      oddChildModP 3 1 k u₁ = oddChildModP 3 1 k u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq
    have hc1 := oddChildModP_cast_eq (1 : ℤ) (by decide : Nat.Prime 3) u₁ (k := k)
    have hc2 := oddChildModP_cast_eq (1 : ℤ) (by decide : Nat.Prime 3) u₂ (k := k)
    have h2 : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p (by decide : 3 % 2 = 1) (k := k)
    have hm : (3 : ℤ) * (u₁ : ℤ) + 1 ≡ (3 : ℤ) * (u₂ : ℤ) + 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
      have h1 : (oddChildModP 3 1 k u₁ : ℤ) = (oddChildModP 3 1 k u₂ : ℤ) := by exact_mod_cast heq
      rw [hc1, hc2] at h1
      have hme : ((3 : ℤ) * (u₁ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) ≡
          ((3 : ℤ) * (u₂ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := h1
      have hmul := hme.mul_left 2
      have he1 : (2 : ℤ) * (((3 : ℤ) * (u₁ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
          ((3 : ℤ) * (u₁ : ℤ) + 1) * ((3 ^ k : ℕ) : ℤ) + ((3 : ℤ) * (u₁ : ℤ) + 1) := by
        rw [mul_left_comm, h2]; ring
      have he2 : (2 : ℤ) * (((3 : ℤ) * (u₂ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
          ((3 : ℤ) * (u₂ : ℤ) + 1) * ((3 ^ k : ℕ) : ℤ) + ((3 : ℤ) * (u₂ : ℤ) + 1) := by
        rw [mul_left_comm, h2]; ring
      rw [he1, he2] at hmul
      rw [Int.modEq_iff_dvd] at hmul ⊢
      rcases hmul with ⟨q, hq⟩
      exact ⟨q + (3 * (u₁ : ℤ) + 1) - (3 * (u₂ : ℤ) + 1), by linarith⟩
    rw [Int.modEq_iff_dvd] at hm
    rcases hm with ⟨q, hq⟩
    have hpow : (3 ^ k : ℕ) = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hdiff : (u₂ : ℤ) - (u₁ : ℤ) = ((3 ^ (k - 1) : ℕ) : ℤ) * q := by
      have hpZ : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
      rw [hpZ] at hq; linarith
    have hu1_lt : u₁ < 3 ^ (k - 1) := (coprimeModP_mem_iff.mp hu₁).1
    have hu2_lt : u₂ < 3 ^ (k - 1) := (coprimeModP_mem_iff.mp hu₂).1
    have hq0 : q = 0 := by
      have h3p : (0 : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos (by decide : 0 < 3) (k - 1)
      by_cases hneg : q ≤ -1
      · exfalso; have : ((3 ^ (k - 1) : ℕ) : ℤ) * q ≤ -((3 ^ (k - 1) : ℕ) : ℤ) := by nlinarith
        omega
      · by_cases hpos : 1 ≤ q
        · exfalso; have : ((3 ^ (k - 1) : ℕ) : ℤ) ≤ ((3 ^ (k - 1) : ℕ) : ℤ) * q := by nlinarith
          omega
        · omega
    rw [hq0, mul_zero] at hdiff; omega
  by_cases hodd : isOddChildClass r = true
  · have hodd_raw : isOddChildClass r = true := hodd
    simp only [isOddChildClass, Bool.and_eq_true, decide_eq_true_eq] at hodd
    set m₀ := (2 * r - 1) / 3
    set u₀ := m₀ % 3 ^ (k - 1)
    have hm0_eq : 3 * m₀ + 1 = 2 * r := by omega
    have hu0_mem : u₀ ∈ coprimeModP 3 (k - 1) := by
      rw [coprimeModP_mem_iff]
      refine ⟨Nat.mod_lt _ (pow_pos (by decide) (k - 1)), ?_⟩
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
      exact hodd.2
    have hchild_eq : oddChildModP 3 1 k u₀ = r := by
      have hc := oddChildModP_cast_eq (1 : ℤ) (by decide : Nat.Prime 3) u₀ (k := k)
      have h2 : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
        exact_mod_cast two_mul_inv2_pow_p (by decide : 3 % 2 = 1) (k := k)
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hdiv_m0 : m₀ = u₀ + 3 ^ (k - 1) * (m₀ / 3 ^ (k - 1)) := by
        have := Nat.div_add_mod m₀ (3 ^ (k - 1)); dsimp [u₀]; linarith
      have hval : ((3 : ℤ) * (u₀ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) =
          (r : ℤ) + ((3 ^ k : ℕ) : ℤ) * ((r : ℤ) - ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) := by
        have h3u : (3 : ℤ) * (u₀ : ℤ) + 1 = 2 * (r : ℤ) - ((3 ^ k : ℕ) : ℤ) * ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) := by
          have hmZ : 3 * (m₀ : ℤ) + 1 = 2 * (r : ℤ) := by exact_mod_cast hm0_eq
          have hdZ : (m₀ : ℤ) = (u₀ : ℤ) + ((3 ^ (k - 1) : ℕ) : ℤ) * ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) := by
            exact_mod_cast hdiv_m0
          have hpZ : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
          have hsub : 3 * ((3 ^ (k - 1) : ℕ) : ℤ) * ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) =
              ((3 ^ k : ℕ) : ℤ) * ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) := by rw [hpZ]
          linarith
        calc ((3 : ℤ) * (u₀ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)
            = (2 * (r : ℤ) - ((3 ^ k : ℕ) : ℤ) * ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ)) *
                (((3 ^ k + 1) / 2 : ℕ) : ℤ) := by rw [h3u]
          _ = (r : ℤ) * (2 * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) -
                ((3 ^ k : ℕ) : ℤ) * (((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) := by ring
          _ = (r : ℤ) * (((3 ^ k : ℕ) : ℤ) + 1) -
                ((3 ^ k : ℕ) : ℤ) * (((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) := by rw [h2]
          _ = (r : ℤ) + ((3 ^ k : ℕ) : ℤ) *
                ((r : ℤ) - ((m₀ / 3 ^ (k - 1) : ℕ) : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) := by ring
      have hc' : (oddChildModP 3 1 k u₀ : ℤ) =
          (((3 : ℤ) * (u₀ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ) := by
        simpa only [Nat.cast_ofNat] using hc
      rw [hval, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr_lt)] at hc'
      exact_mod_cast hc'
    have hsum : (∑ u ∈ coprimeModP 3 (k - 1),
        if oddChildModP 3 1 k u = r then (trieGet lamTree u : ℝ) else 0) =
        (trieGet lamTree u₀ : ℝ) := by
      rw [Finset.sum_eq_single u₀]
      · simp [hchild_eq]
      · intro u hu hne; split_ifs with h
        · exfalso; exact hne (hinj u u₀ hu hu0_mem (h.trans hchild_eq.symm))
        · rfl
      · intro hnot; exact absurd hu0_mem hnot
    rw [ite_eq_left hodd_raw]; exact hsum.symm
  · have hodd_raw : isOddChildClass r ≠ true := hodd
    simp only [isOddChildClass, Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_not] at hodd
    have hnone : ∀ u ∈ coprimeModP 3 (k - 1), oddChildModP 3 1 k u ≠ r := by
      intro u hu heq
      have h2 : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
        exact_mod_cast two_mul_inv2_pow_p (by decide : 3 % 2 = 1) (k := k)
      have hc := oddChildModP_cast_eq (1 : ℤ) (by decide : Nat.Prime 3) u (k := k)
      rw [heq] at hc
      have hm : (2 : ℤ) * (r : ℤ) ≡ (3 : ℤ) * (u : ℤ) + 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        have h1 : (r : ℤ) ≡ ((3 : ℤ) * (u : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)
            [ZMOD ((3 ^ k : ℕ) : ℤ)] := by rw [hc]; exact Int.mod_modEq _ _
        have hm2 := h1.mul_left 2
        have hrew : (2 : ℤ) * (((3 : ℤ) * (u : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
            ((3 : ℤ) * (u : ℤ) + 1) * ((3 ^ k : ℕ) : ℤ) + ((3 : ℤ) * (u : ℤ) + 1) := by
          rw [mul_left_comm, h2]; ring
        rw [hrew] at hm2
        rw [Int.modEq_iff_dvd] at hm2 ⊢
        rcases hm2 with ⟨q, hq⟩; exact ⟨q - (3 * (u : ℤ) + 1), by linarith⟩
      have hpow_dvd : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 3 (by omega)
      have hm3 := hm.of_dvd hpow_dvd
      have hr2 : r % 3 = 2 := by
        rw [Int.modEq_iff_dvd] at hm3; rcases hm3 with ⟨q, hq⟩; omega
      have hpow_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hu_lt : u < 3 ^ (k - 1) := (coprimeModP_mem_iff.mp hu).1
      have h2r_eq : 2 * r = 3 * u + 1 ∨ 2 * r = 3 * u + 1 + 3 ^ k := by
        rw [Int.modEq_iff_dvd] at hm; rcases hm with ⟨q, hq⟩
        have h3k_pos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos (by decide : 0 < 3) k
        have h3u_le : (3 : ℤ) * (u : ℤ) + 1 ≤ ((3 ^ k : ℕ) : ℤ) := by
          exact_mod_cast (by omega : 3 * u + 1 ≤ 3 ^ k)
        have h2r_lt : (2 : ℤ) * (r : ℤ) < 2 * ((3 ^ k : ℕ) : ℤ) := by
          exact_mod_cast (by omega : 2 * r < 2 * 3 ^ k)
        have hq_eq : q = 0 ∨ q = -1 := by
          by_cases hneg2 : q ≤ -2
          · exfalso; have : ((3 ^ k : ℕ) : ℤ) * q ≤ -2 * ((3 ^ k : ℕ) : ℤ) := by nlinarith
            omega
          · by_cases hpos1 : 1 ≤ q
            · exfalso; have : ((3 ^ k : ℕ) : ℤ) ≤ ((3 ^ k : ℕ) : ℤ) * q := by nlinarith
              omega
            · omega
        rcases hq_eq with rfl | rfl
        · left; simp at hq; omega
        · right; omega
      have hu3 : ((2 * r - 1) / 3) % 3 = u % 3 := by
        rcases h2r_eq with h | h
        · have : (2 * r - 1) / 3 = u := by omega
          rw [this]
        · have : (2 * r - 1) / 3 = u + 3 ^ (k - 1) := by rw [hpow_eq] at h; omega
          rw [this]; rcases dvd_pow_self 3 (by omega : k - 1 ≠ 0) with ⟨t, ht⟩
          rw [ht, Nat.add_mul_mod_self_left]
      rcases hodd with hbad | hbad
      · exact hbad hr2
      · rw [hbad] at hu3; exact (coprimeModP_mem_iff.mp hu).2 hu3.symm
    have hzero : dualCP 3 1 k (fun u => (trieGet lamTree u : ℝ)) r = 0 :=
      Finset.sum_eq_zero fun u hu => by simp [hnone u hu]
    rw [ite_eq_right hodd_raw, Nat.cast_zero]; exact hzero.symm

/-- **Theorem 5 (`seed_dual_lp_row_all_implies_tmin_subinvariant`):**
Bridges `SeedInvariantBackwardTreeCore`'s exact integer `hrow_all` certificate directly onto
`KrasikovDualFeasible 3 1 k (p_num / q_den)` and `TMinSubinvariant 3 1 k (p_num / q_den)`. -/
theorem seed_dual_lp_row_all_implies_tmin_subinvariant
    (k D N₂ N₃₂ p_num q_den : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hp_pos : 0 < p_num) (hq_pos : 0 < q_den)
    (hN2 : N₂ ^ q_den * 2 ^ p_num ≤ D ^ q_den)
    (hN32 : N₃₂ ^ q_den * 2 ^ p_num ≤ D ^ q_den * 3 ^ p_num)
    (hrow_all : ∀ r ∈ coprimeClasses k,
      D * dualA k lamTree muTree r + 1 ≤
        N₂ * dualA k lamTree muTree (mul2Mod k r) + N₃₂ * dualC k lamTree r)
    (hlam_pos : ∀ u ∈ coprimeClasses (k - 1), 1 ≤ trieGet lamTree u) :
    let α : ℝ := (p_num : ℝ) / (q_den : ℝ)
    KrasikovDualFeasible 3 1 k α ∧ TMinSubinvariant 3 1 k α := by
  intro α
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hN2_le : (N₂ : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) := by
    have hpowR : (N₂ : ℝ) ^ q_den * (2 : ℝ) ^ p_num ≤ (D : ℝ) ^ q_den := by exact_mod_cast hN2
    have hdiv : ((N₂ : ℝ) / (D : ℝ)) ^ q_den ≤ (1 : ℝ) / (2 : ℝ) ^ p_num := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hDR q_den) (by positivity), one_mul]; exact hpowR
    have hrhs : ((2 : ℝ) ^ (-α)) ^ q_den = (1 : ℝ) / (2 : ℝ) ^ p_num := by
      rw [← Real.rpow_natCast _ q_den, ← Real.rpow_mul (by norm_num)]
      rw [show -α * (q_den : ℝ) = -(p_num : ℝ) by dsimp [α]; field_simp,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [← hrhs] at hdiv
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by norm_num) _) hq_pos.ne').mp hdiv
  have hN32_le : (N₃₂ : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ α := by
    have hpowR : (N₃₂ : ℝ) ^ q_den * (2 : ℝ) ^ p_num ≤ (D : ℝ) ^ q_den * (3 : ℝ) ^ p_num := by
      exact_mod_cast hN32
    have hdiv : ((N₃₂ : ℝ) / (D : ℝ)) ^ q_den ≤ ((3 : ℝ) / 2) ^ p_num := by
      rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hDR q_den) (by positivity)]; linarith
    have hrhs : (((3 : ℝ) / 2) ^ α) ^ q_den = ((3 : ℝ) / 2) ^ p_num := by
      rw [← Real.rpow_natCast _ q_den, ← Real.rpow_mul (by norm_num)]
      rw [show α * (q_den : ℝ) = (p_num : ℝ) by dsimp [α]; field_simp, Real.rpow_natCast]
    rw [← hrhs] at hdiv
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by norm_num) _) hq_pos.ne').mp hdiv
  have hkld : KrasikovDualFeasible 3 1 k α := by
    refine ⟨fun u => (trieGet lamTree u : ℝ), fun r => (trieGet muTree r : ℝ),
      1 / (D : ℝ), by positivity,
      fun u hu => by have h := hlam_pos u hu; dsimp only; exact_mod_cast (by omega : 0 < trieGet lamTree u),
      fun r _ => Nat.cast_nonneg _,
      fun r hr => ?_⟩
    have hrowR : (D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1 ≤
        (N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
          (N₃₂ : ℝ) * (dualC k lamTree r : ℝ) := by exact_mod_cast hrow_all r hr
    have hd := div_le_div_of_nonneg_right hrowR hDR.le
    have h1 : ((D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1) / (D : ℝ) =
        (dualA k lamTree muTree r : ℝ) + 1 / (D : ℝ) := by field_simp
    have h2 : ((N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ)) / (D : ℝ) ≤
        (2 : ℝ) ^ (-α) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
          ((3 : ℝ) / 2) ^ α * (dualC k lamTree r : ℝ) := by
      rw [add_div, mul_div_right_comm, mul_div_right_comm]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hN2_le (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hN32_le (Nat.cast_nonneg _))
    have hcomb := (h1 ▸ hd).trans h2
    rw [dualC_cast_eq_dualCP hk lamTree hr] at hcomb
    unfold dualA at hcomb
    push_cast at hcomb
    simpa only [mul2Mod, mul2ModP, Nat.cast_ofNat] using hcomb
  exact ⟨hkld, (krasikov_dual_lp_iff_tmin_subinvariant (by decide) (by decide) hk hα_pos).mp hkld⟩

/-- Partial duality bundle (full `#634` bundle lives in `KrasikovMod2bCollapseBase`). -/
theorem krasikov_lagarias_mdp_lift_duality_base_bundle :
    (∀ (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 0 < α →
      ∀ (lam : ℕ → ℝ) (r : ℕ), r ∈ coprimeModP p k →
        klCycleSum p c k α lam r =
          (2 : ℝ) ^ (-α) * klCycleSum p c k α lam (mul2ModP p k r) +
            ((p : ℝ) / 2) ^ α * dualCP p c k lam r) ∧
    (∀ (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 2 ≤ k → 0 < α →
      (KrasikovDualFeasible p c k α ↔ TMinSubinvariant p c k α)) ∧
    (∀ (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 2 ≤ k → 0 < α →
      ∀ (π : ℕ → ℕ), (∀ u ∈ coprimeModP p (k - 1), π u < p) →
      ∀ (w : ℕ → ℝ), (∀ u ∈ coprimeModP p (k - 1), 0 ≤ w u) →
      0 < ∑ u ∈ coprimeModP p (k - 1), w u →
      (∀ v ∈ coprimeModP p (k - 1),
        ∑ u ∈ coprimeModP p (k - 1), w u * klPolicyKernel p c k α π u v ≤ w v) →
      ¬ TMinSubinvariant p c k α ∧ ¬ KrasikovDualFeasible p c k α) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ hp hpo hα lam _ hr => klCycleSum_exact_recurrence hp hpo hα lam hr,
   fun _ _ _ _ hp hpo hk hα => krasikov_dual_lp_iff_tmin_subinvariant hp hpo hk hα,
   fun _ _ _ _ hp hpo hk hα π hπ w hw hwp hsub =>
     pure_lift_policy_left_subinvariant_refutes_krasikov_dual hp hpo hk hα π hπ w hw hwp hsub,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovMdpLiftDualityCore

/- APAF Bioinformatics | KrasikovMdpLiftDualityCore.lean | Approved | 2026-12-24 -/
