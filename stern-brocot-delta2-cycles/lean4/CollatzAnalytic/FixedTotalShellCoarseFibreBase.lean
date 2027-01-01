/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellProjectedMixingBase
import Mathlib.Tactic

/-!
# Coarse-Fibre Conditional Decomposition and Weighted Parseval Base (`SB #765`, File 1)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of coarse-fibre conditional projections
modulo `p ^ m` over units modulo `p ^ m0` (`1 ≤ m0 ≤ m ≤ n`) on fixed-total Syracuse shells
`U_{p, c, n, s}` for every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`), every integer `c` with `p ∤ c`, and every `s ≥ n`:

1. **Coarse-fibre unit sets and cardinality (`coarseFibreUnits`, `phiPPow_eq_mul_pow`,
   `card_coarseFibreUnits`):** proves exact fibre size `p ^ (m - m0)` and totient factorisation
   `φ(p ^ m) = φ(p ^ m0) * p ^ (m - m0)`.
2. **Exact coarse-fibre weighted high-conductor Parseval identity
   (`shellCoarseFibre_weighted_parseval_eq_sum_levels`,
   `shellCoarseFibre_weighted_parseval_density_form`):** unconditionally (with zero positivity
   assumption on `P_{m0}(v)`) equates the `P_{m0}^2`-weighted sum of within-fibre `L²` excesses to
   `∑ j ∈ Finset.Ioc m0 m, shellProjPrimL2SqAtLevel p c n j s`.
3. **Within-fibre `L² → L^∞`, `L² → L¹`, and two-scale multiplicative atom floor transfer
   (`shellCoarseFibreCondProb_linf_lower_bound`, `shellCoarseFibreL1Dist_le_sqrt_excess`,
   `shellCoarseFibre_two_scale_atom_floor`, `shellCoarseFibre_two_scale_atom_floor_uniform`).**
4. **Exact odd-`c` twist conjugacy of `shellCoarseFibreL2Excess` and `shellCoarseFibreL1Dist`.**

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: Coarse-Fibre Unit Sets, Conditional Probabilities, and Excesses -/

/-- Fine unit residues modulo `p ^ m` lying above a coarse unit residue `v` modulo `p ^ m0`. -/
def coarseFibreUnits (p m0 m v : ℕ) : Finset ℕ :=
  (unitModPPow p m).filter (fun r => r % p ^ m0 = v)

/-- Conditional projected shell probability `P_m(r) / P_{m0}(v)` inside the coarse fibre above `v`. -/
noncomputable def shellCoarseFibreCondProb (p : ℕ) (c : ℤ) (n m0 m s v r : ℕ) : ℝ :=
  shellModProjProbP p c n m s r / shellModProjProbP p c n m0 s v

/-- Within-fibre `L²` excess energy relative to uniform `1 / p ^ (m - m0)` on `coarseFibreUnits`. -/
noncomputable def shellCoarseFibreL2Excess (p : ℕ) (c : ℤ) (n m0 m s v : ℕ) : ℝ :=
  (p ^ (m - m0) : ℝ) *
    ∑ r ∈ coarseFibreUnits p m0 m v,
      (shellCoarseFibreCondProb p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)) ^ 2

/-- Within-fibre `L¹` distance relative to uniform `1 / p ^ (m - m0)` on `coarseFibreUnits`. -/
noncomputable def shellCoarseFibreL1Dist (p : ℕ) (c : ℤ) (n m0 m s v : ℕ) : ℝ :=
  ∑ r ∈ coarseFibreUnits p m0 m v,
    |shellCoarseFibreCondProb p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)|

/-- Exact totient factorisation `φ(p ^ m) = φ(p ^ m0) * p ^ (m - m0)` for `1 ≤ m0 ≤ m`. -/
lemma phiPPow_eq_mul_pow {p m0 m : ℕ} (hm0 : 1 ≤ m0) (hm : m0 ≤ m) :
    phiPPow p m = phiPPow p m0 * p ^ (m - m0) := by
  unfold phiPPow
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-- Exact coarse-fibre cardinality: `(coarseFibreUnits p m0 m v).card = p ^ (m - m0)`. -/
theorem card_coarseFibreUnits {p m0 m v : ℕ} (hp : p.Prime) (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hv : v ∈ unitModPPow p m0) :
    (coarseFibreUnits p m0 m v).card = p ^ (m - m0) := by
  obtain ⟨hv_lt, hv_nd⟩ := (univP_mem_unitModPPow_iff hp).mp hv
  have hpow_eq : p ^ m0 * p ^ (m - m0) = p ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hpm0_pos : 0 < p ^ m0 := pow_pos hp.pos m0
  have hbij : (coarseFibreUnits p m0 m v).card = (Finset.range (p ^ (m - m0))).card := by
    symm
    refine Finset.card_bij (fun t _ => v + t * p ^ m0) ?_ ?_ ?_
    · intro t ht
      have ht_lt : t < p ^ (m - m0) := Finset.mem_range.mp ht
      rw [coarseFibreUnits, Finset.mem_filter, univP_mem_unitModPPow_iff hp]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hle : (t + 1) * p ^ m0 ≤ p ^ (m - m0) * p ^ m0 :=
          Nat.mul_le_mul_right (p ^ m0) (Nat.succ_le_of_lt ht_lt)
        rw [Nat.succ_mul] at hle
        rw [mul_comm (p ^ (m - m0)) (p ^ m0)] at hle
        omega
      · intro hd
        have hd_t : p ∣ t * p ^ m0 :=
          dvd_mul_of_dvd_right (dvd_pow_self p (by omega : m0 ≠ 0)) t
        exact hv_nd ((Nat.dvd_add_left hd_t).mp hd)
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_lt]
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hpm0_pos (Nat.add_left_cancel heq)
    · intro r hr
      simp only [coarseFibreUnits, Finset.mem_filter, univP_mem_unitModPPow_iff hp] at hr
      refine ⟨r / p ^ m0, Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [hpow_eq]; exact hr.1.1)
      · have hdiv := Nat.div_add_mod r (p ^ m0)
        rw [hr.2] at hdiv
        linarith [mul_comm (r / p ^ m0) (p ^ m0)]
  rw [hbij, Finset.card_range]

lemma shellModProjProbP_nonneg (p : ℕ) (c : ℤ) (n m s v : ℕ) :
    0 ≤ shellModProjProbP p c n m s v := by
  unfold shellModProjProbP; positivity

lemma shellCoarseFibreL2Excess_nonneg (p : ℕ) (c : ℤ) (n m0 m s v : ℕ) :
    0 ≤ shellCoarseFibreL2Excess p c n m0 m s v := by
  unfold shellCoarseFibreL2Excess
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Zero coarse probability forces zero fine probability on every unit in its fibre. -/
lemma shellModProjProbP_eq_zero_of_coarse_eq_zero {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s v r : ℕ} (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hzero : shellModProjProbP p c n m0 s v = 0)
    (hr : r ∈ coarseFibreUnits p m0 m v) :
    shellModProjProbP p c n m s r = 0 := by
  have hsum : ∑ u ∈ coarseFibreUnits p m0 m v, shellModProjProbP p c n m s u = 0 := by
    rw [coarseFibreUnits, shellProjProbP_proj_compat hp c hm0 hm, hzero]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => shellModProjProbP_nonneg p c n m s u)).mp
    hsum r hr

/-- Conditional probabilities sum to `1` over any coarse fibre with positive mass. -/
lemma sum_shellCoarseFibreCondProb_eq_one {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s v : ℕ} (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hpos : 0 < shellModProjProbP p c n m0 s v) :
    ∑ r ∈ coarseFibreUnits p m0 m v, shellCoarseFibreCondProb p c n m0 m s v r = 1 := by
  unfold shellCoarseFibreCondProb
  rw [← Finset.sum_div, coarseFibreUnits, shellProjProbP_proj_compat hp c hm0 hm]
  exact div_self hpos.ne'

/-! ## Section 2: Exact Coarse-Fibre Weighted High-Conductor Parseval Identity -/

/-- Exact single-fibre weighted excess expansion (holds unconditionally, including when
`shellModProjProbP p c n m0 s v = 0`). -/
lemma shellCoarseFibre_weighted_excess_eq_sub {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s v : ℕ} (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hv : v ∈ unitModPPow p m0) :
    (phiPPow p m0 : ℝ) * (shellModProjProbP p c n m0 s v) ^ 2 *
        shellCoarseFibreL2Excess p c n m0 m s v =
      (phiPPow p m : ℝ) *
        ∑ r ∈ coarseFibreUnits p m0 m v, (shellModProjProbP p c n m s r) ^ 2 -
      (phiPPow p m0 : ℝ) * (shellModProjProbP p c n m0 s v) ^ 2 := by
  set pv : ℝ := shellModProjProbP p c n m0 s v
  by_cases hpv0 : pv = 0
  · have hsum0 : ∑ r ∈ coarseFibreUnits p m0 m v, (shellModProjProbP p c n m s r) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [shellModProjProbP_eq_zero_of_coarse_eq_zero hp c hm0 hm hpv0 hr, sq, zero_mul]
    rw [hpv0, hsum0]; ring
  · have hpv_pos : 0 < pv := lt_of_le_of_ne (shellModProjProbP_nonneg p c n m0 s v) (Ne.symm hpv0)
    set K : ℝ := (p ^ (m - m0) : ℝ)
    have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast pow_pos hp.pos (m - m0)
    have hcard : ((coarseFibreUnits p m0 m v).card : ℝ) = K := by
      dsimp only [K]; exact_mod_cast card_coarseFibreUnits hp hm0 hm hv
    have hphi : (phiPPow p m : ℝ) = (phiPPow p m0 : ℝ) * K := by
      dsimp only [K]; exact_mod_cast phiPPow_eq_mul_pow (p := p) hm0 hm
    have hsum1 : ∑ r ∈ coarseFibreUnits p m0 m v, shellCoarseFibreCondProb p c n m0 m s v r = 1 :=
      sum_shellCoarseFibreCondProb_eq_one hp c hm0 hm hpv_pos
    have hexp : shellCoarseFibreL2Excess p c n m0 m s v =
        K * ∑ r ∈ coarseFibreUnits p m0 m v, (shellCoarseFibreCondProb p c n m0 m s v r) ^ 2 - 1 := by
      unfold shellCoarseFibreL2Excess
      change K * ∑ r ∈ coarseFibreUnits p m0 m v,
          (shellCoarseFibreCondProb p c n m0 m s v r - 1 / K) ^ 2 = _
      have hterm : ∀ r ∈ coarseFibreUnits p m0 m v,
          (shellCoarseFibreCondProb p c n m0 m s v r - 1 / K) ^ 2 =
          (shellCoarseFibreCondProb p c n m0 m s v r) ^ 2 -
            (2 / K) * shellCoarseFibreCondProb p c n m0 m s v r + 1 / K ^ 2 := fun r _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum1, hcard]
      field_simp [hK_pos.ne']
      ring
    have hsq_sum : pv ^ 2 * ∑ r ∈ coarseFibreUnits p m0 m v,
          (shellCoarseFibreCondProb p c n m0 m s v r) ^ 2 =
        ∑ r ∈ coarseFibreUnits p m0 m v, (shellModProjProbP p c n m s r) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold shellCoarseFibreCondProb
      change pv ^ 2 * (shellModProjProbP p c n m s r / pv) ^ 2 = _
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hpv0)]
    rw [hexp, hphi]
    calc (phiPPow p m0 : ℝ) * pv ^ 2 *
          (K * ∑ r ∈ coarseFibreUnits p m0 m v,
            (shellCoarseFibreCondProb p c n m0 m s v r) ^ 2 - 1)
        = (phiPPow p m0 : ℝ) * K *
            (pv ^ 2 * ∑ r ∈ coarseFibreUnits p m0 m v,
              (shellCoarseFibreCondProb p c n m0 m s v r) ^ 2) -
          (phiPPow p m0 : ℝ) * pv ^ 2 := by ring
      _ = (phiPPow p m0 : ℝ) * K *
            ∑ r ∈ coarseFibreUnits p m0 m v, (shellModProjProbP p c n m s r) ^ 2 -
          (phiPPow p m0 : ℝ) * pv ^ 2 := by rw [hsq_sum]

/-- **Exact Coarse-Fibre Weighted High-Conductor Parseval Identity:**
for every Artin-primitive odd prime `p`, every `p ∤ c`, every `1 ≤ m0 ≤ m ≤ n`, and every `s ≥ n`,
`∑_{v ∈ unitModPPow p m0} φ(p^m0) * P_{m0}(v)^2 * E_fibre(v) = ∑_{j ∈ (m0, m]} E_prim(j)`.
Holds unconditionally without requiring `P_{m0}(v) > 0`. -/
theorem shellCoarseFibre_weighted_parseval_eq_sum_levels {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m0 m s : ℕ}
    (hm0 : 1 ≤ m0) (hm0m : m0 ≤ m) (hmn : m ≤ n) (hns : n ≤ s) :
    ∑ v ∈ unitModPPow p m0,
        (phiPPow p m0 : ℝ) * (shellModProjProbP p c n m0 s v) ^ 2 *
          shellCoarseFibreL2Excess p c n m0 m s v =
      ∑ j ∈ Finset.Ioc m0 m, shellProjPrimL2SqAtLevel p c n j s := by
  have hcongr : ∑ v ∈ unitModPPow p m0,
        (phiPPow p m0 : ℝ) * (shellModProjProbP p c n m0 s v) ^ 2 *
          shellCoarseFibreL2Excess p c n m0 m s v =
      ∑ v ∈ unitModPPow p m0,
        ((phiPPow p m : ℝ) *
          ∑ r ∈ coarseFibreUnits p m0 m v, (shellModProjProbP p c n m s r) ^ 2 -
        (phiPPow p m0 : ℝ) * (shellModProjProbP p c n m0 s v) ^ 2) :=
    Finset.sum_congr rfl fun v hv => shellCoarseFibre_weighted_excess_eq_sub hp c hm0 hm0m hv
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmaps : ∀ r ∈ unitModPPow p m, r % p ^ m0 ∈ unitModPPow p m0 := fun r hr =>
    (univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _),
       univP_ndvd_mod hm0 ((univP_mem_unitModPPow_iff hp).mp hr).2⟩
  have hfib : ∑ v ∈ unitModPPow p m0,
        ∑ r ∈ coarseFibreUnits p m0 m v, (shellModProjProbP p c n m s r) ^ 2 =
      ∑ r ∈ unitModPPow p m, (shellModProjProbP p c n m s r) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hfib]
  have hEm := shellProjFullL2ExcessSq_eq_l2_sub_one hp hp_odd hc (by omega : 1 ≤ m) hmn hns
  have hEm0 := shellProjFullL2ExcessSq_eq_l2_sub_one hp hp_odd hc hm0 (by omega : m0 ≤ n) hns
  have hdiff : (phiPPow p m : ℝ) * ∑ r ∈ unitModPPow p m, (shellModProjProbP p c n m s r) ^ 2 -
      (phiPPow p m0 : ℝ) * ∑ v ∈ unitModPPow p m0, (shellModProjProbP p c n m0 s v) ^ 2 =
      shellProjFullL2ExcessSq p c n m s - shellProjFullL2ExcessSq p c n m0 s := by linarith
  rw [hdiff,
    shellProjFullL2ExcessSq_eq_sum_levels hp hp_odd hord hc (by omega : 1 ≤ m) hmn hns,
    shellProjFullL2ExcessSq_eq_sum_levels hp hp_odd hord hc hm0 (by omega : m0 ≤ n) hns]
  have hunion : Finset.Icc 1 m = Finset.Icc 1 m0 ∪ Finset.Ioc m0 m := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m0) (Finset.Ioc m0 m) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1
    simp only [Finset.mem_Ioc] at hj2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-- Equivalent normalised density form of the coarse-fibre weighted high-conductor Parseval
identity: `(1 / φ(p^m0)) * ∑ v, (φ(p^m0) * P_{m0}(v))^2 * E_fibre(v) = ∑_{j ∈ (m0, m]} E_prim(j)`. -/
theorem shellCoarseFibre_weighted_parseval_density_form {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m0 m s : ℕ}
    (hm0 : 1 ≤ m0) (hm0m : m0 ≤ m) (hmn : m ≤ n) (hns : n ≤ s) :
    (1 / (phiPPow p m0 : ℝ)) *
      ∑ v ∈ unitModPPow p m0,
        ((phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v) ^ 2 *
          shellCoarseFibreL2Excess p c n m0 m s v =
      ∑ j ∈ Finset.Ioc m0 m, shellProjPrimL2SqAtLevel p c n j s := by
  have hphi_pos : (0 : ℝ) < (phiPPow p m0 : ℝ) := by
    unfold phiPPow
    have : 0 < (p - 1) * p ^ (m0 - 1) :=
      Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
    exact_mod_cast this
  rw [Finset.mul_sum, ← shellCoarseFibre_weighted_parseval_eq_sum_levels hp hp_odd hord hc
    hm0 hm0m hmn hns]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp [hphi_pos.ne']

/-! ## Section 3: Within-Fibre `L² → L^∞`, `L² → L¹`, and Two-Scale Atom Floor Transfer -/

/-- **Within-Fibre `L² → L^∞` Lower Bound:** whenever `0 < P_{m0}(v)` and
`r ∈ coarseFibreUnits p m0 m v`,
`1 - √(p^(m - m0) * E_fibre(v)) ≤ p^(m - m0) * P_m(r) / P_{m0}(v)`. -/
theorem shellCoarseFibreCondProb_linf_lower_bound {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s v r : ℕ} (hr : r ∈ coarseFibreUnits p m0 m v) :
    1 - Real.sqrt ((p ^ (m - m0) : ℝ) * shellCoarseFibreL2Excess p c n m0 m s v) ≤
      (p ^ (m - m0) : ℝ) * shellCoarseFibreCondProb p c n m0 m s v r := by
  set K : ℝ := (p ^ (m - m0) : ℝ)
  set q : ℝ := shellCoarseFibreCondProb p c n m0 m s v r
  set E : ℝ := shellCoarseFibreL2Excess p c n m0 m s v
  have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast pow_pos hp.pos (m - m0)
  have hsingle : K * (q - 1 / K) ^ 2 ≤ E := by
    dsimp only [E, shellCoarseFibreL2Excess]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun u => (shellCoarseFibreCondProb p c n m0 m s v u - 1 / K) ^ 2)
        (fun _ _ => sq_nonneg _) hr) hK_pos.le
  have hdev_sq : (K * q - 1) ^ 2 ≤ K * E := by
    have heq : (K * q - 1) ^ 2 = K * (K * (q - 1 / K) ^ 2) := by
      field_simp [hK_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsingle hK_pos.le
  have hsqrt_sq : (Real.sqrt (K * E)) ^ 2 = K * E :=
    Real.sq_sqrt (mul_nonneg hK_pos.le (shellCoarseFibreL2Excess_nonneg p c n m0 m s v))
  have hsqrt_nn : 0 ≤ Real.sqrt (K * E) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (K * q - 1 + Real.sqrt (K * E))]

/-- **Within-Fibre `L² → L¹` Bound:**
`shellCoarseFibreL1Dist p c n m0 m s v ≤ Real.sqrt (shellCoarseFibreL2Excess p c n m0 m s v)`. -/
theorem shellCoarseFibreL1Dist_le_sqrt_excess {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s v : ℕ} (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hv : v ∈ unitModPPow p m0) :
    shellCoarseFibreL1Dist p c n m0 m s v ≤
      Real.sqrt (shellCoarseFibreL2Excess p c n m0 m s v) := by
  have hsq : (shellCoarseFibreL1Dist p c n m0 m s v) ^ 2 ≤
      shellCoarseFibreL2Excess p c n m0 m s v := by
    unfold shellCoarseFibreL1Dist shellCoarseFibreL2Excess
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coarseFibreUnits p m0 m v) (fun _ => (1 : ℝ))
      (fun r => |shellCoarseFibreCondProb p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard : ((coarseFibreUnits p m0 m v).card : ℝ) = (p ^ (m - m0) : ℝ) := by
      exact_mod_cast card_coarseFibreUnits hp hm0 hm hv
    rwa [hcard] at hcs
  exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (shellCoarseFibreL2Excess_nonneg p c n m0 m s v)).mpr hsq

/-- **Two-Scale Multiplicative Atom Floor Transfer (Single Fibre):**
from a coarse lower bound `c0 ≤ φ(p^m0) * P_{m0}(v)` (`0 ≤ c0`) and a within-fibre excess bound
`E_fibre(v) ≤ E_max` with `√(p^(m - m0) * E_max) ≤ 1`, deduce
`c0 * (1 - √(p^(m - m0) * E_max)) ≤ φ(p^m) * P_m(r)` for every `r ∈ coarseFibreUnits p m0 m v`. -/
theorem shellCoarseFibre_two_scale_atom_floor {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s v r : ℕ} {c0 E_max : ℝ}
    (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hc0 : 0 ≤ c0)
    (hcoarse : c0 ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v)
    (hexcess : shellCoarseFibreL2Excess p c n m0 m s v ≤ E_max)
    (hE_le : Real.sqrt ((p ^ (m - m0) : ℝ) * E_max) ≤ 1)
    (hr : r ∈ coarseFibreUnits p m0 m v) :
    c0 * (1 - Real.sqrt ((p ^ (m - m0) : ℝ) * E_max)) ≤
      (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
  have hphi_pos : (0 : ℝ) < (phiPPow p m0 : ℝ) := by
    unfold phiPPow
    have : 0 < (p - 1) * p ^ (m0 - 1) :=
      Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
    exact_mod_cast this
  by_cases hpv0 : shellModProjProbP p c n m0 s v = 0
  · have hc0_zero : c0 = 0 := by rw [hpv0, mul_zero] at hcoarse; linarith
    rw [hc0_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (shellModProjProbP_nonneg p c n m s r)
  · have hpv_pos : 0 < shellModProjProbP p c n m0 s v :=
      lt_of_le_of_ne (shellModProjProbP_nonneg p c n m0 s v) (Ne.symm hpv0)
    have hK_nn : (0 : ℝ) ≤ (p ^ (m - m0) : ℝ) := by positivity
    have hsqrt_le : Real.sqrt ((p ^ (m - m0) : ℝ) * shellCoarseFibreL2Excess p c n m0 m s v) ≤
        Real.sqrt ((p ^ (m - m0) : ℝ) * E_max) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hexcess hK_nn)
    have hlinf := shellCoarseFibreCondProb_linf_lower_bound hp c (n := n) (s := s) hr
    have hcond : 1 - Real.sqrt ((p ^ (m - m0) : ℝ) * E_max) ≤
        (p ^ (m - m0) : ℝ) * shellCoarseFibreCondProb p c n m0 m s v r := by linarith
    have hphi_eq : (phiPPow p m : ℝ) = (phiPPow p m0 : ℝ) * (p ^ (m - m0) : ℝ) := by
      exact_mod_cast phiPPow_eq_mul_pow (p := p) hm0 hm
    have hmul_id : (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v *
        ((p ^ (m - m0) : ℝ) * shellCoarseFibreCondProb p c n m0 m s v r) =
        (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
      rw [hphi_eq]; unfold shellCoarseFibreCondProb
      field_simp [hpv0]
    calc c0 * (1 - Real.sqrt ((p ^ (m - m0) : ℝ) * E_max))
        ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v *
            (1 - Real.sqrt ((p ^ (m - m0) : ℝ) * E_max)) :=
          mul_le_mul_of_nonneg_right hcoarse (by linarith)
      _ ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v *
            ((p ^ (m - m0) : ℝ) * shellCoarseFibreCondProb p c n m0 m s v r) :=
          mul_le_mul_of_nonneg_left hcond (mul_nonneg hphi_pos.le hpv_pos.le)
      _ = (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := hmul_id

/-- **Two-Scale Multiplicative Atom Floor Transfer (Uniform All-`r`):**
from a uniform coarse floor on `unitModPPow p m0` and a uniform within-fibre excess cap `E_max`,
deduce a uniform fine floor on all of `unitModPPow p m`. -/
theorem shellCoarseFibre_two_scale_atom_floor_uniform {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s : ℕ} {c0 E_max : ℝ}
    (hm0 : 1 ≤ m0) (hm : m0 ≤ m)
    (hc0 : 0 ≤ c0)
    (hcoarse : ∀ v ∈ unitModPPow p m0, c0 ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v)
    (hexcess : ∀ v ∈ unitModPPow p m0, shellCoarseFibreL2Excess p c n m0 m s v ≤ E_max)
    (hE_le : Real.sqrt ((p ^ (m - m0) : ℝ) * E_max) ≤ 1) :
    ∀ r ∈ unitModPPow p m,
      c0 * (1 - Real.sqrt ((p ^ (m - m0) : ℝ) * E_max)) ≤
        (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
  intro r hr
  have hv : r % p ^ m0 ∈ unitModPPow p m0 :=
    (univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _),
       univP_ndvd_mod hm0 ((univP_mem_unitModPPow_iff hp).mp hr).2⟩
  exact shellCoarseFibre_two_scale_atom_floor hp c hm0 hm hc0
    (hcoarse _ hv) (hexcess _ hv) hE_le (Finset.mem_filter.mpr ⟨hr, rfl⟩)

/-! ## Section 4: Odd-`c` Twist Conjugacy of Coarse-Fibre Excess and `L¹` Distance -/

private lemma coarseFibre_mul_c_bij {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c))
    {m0 m v : ℕ} (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hv : v ∈ unitModPPow p m0) :
    Set.BijOn (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ m : ℤ)).toNat)
      (coarseFibreUnits p m0 m v : Set ℕ)
      (coarseFibreUnits p m0 m ((c * (v : ℤ)).emod (p ^ m0 : ℤ)).toNat : Set ℕ) := by
  set fm : ℕ → ℕ := fun r => ((c * (r : ℤ)).emod (p ^ m : ℤ)).toNat
  set fm0 : ℕ → ℕ := fun u => ((c * (u : ℤ)).emod (p ^ m0 : ℤ)).toNat
  have hbij := mul_c_mod_bijection hp hc (n := m) (by omega)
  have hbij0 := mul_c_mod_bijection hp hc (n := m0) hm0
  have hcompat : ∀ r : ℕ, fm r % p ^ m0 = fm0 (r % p ^ m0) := fun r => by
    have h1 : ((fm r : ℕ) : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ m0 : ℤ)] :=
      (univP_emod_toNat_modEq hp m (c * (r : ℤ))).of_dvd (univP_int_pow_dvd hm)
    have h2 : ((fm0 (r % p ^ m0) : ℕ) : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ m0 : ℤ)] :=
      (univP_emod_toNat_modEq hp m0 (c * ((r % p ^ m0 : ℕ) : ℤ))).trans
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq r (p ^ m0))).mul_left c)
    have hnat : fm r ≡ fm0 (r % p ^ m0) [MOD p ^ m0] := Int.natCast_modEq_iff.mp (h1.trans h2.symm)
    have hlt : fm0 (r % p ^ m0) < p ^ m0 := emod_toNat_lt_pow hp m0 _
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hnat
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hr) with ⟨hr_u, hr_mod⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp (hbij.mapsTo hr_u), by rw [hcompat, hr_mod]⟩)
  · intro r₁ hr₁ r₂ hr₂ heq
    exact hbij.injOn (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1 heq
  · intro w hw
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw) with ⟨hw_u, hw_mod⟩
    rcases hbij.surjOn hw_u with ⟨r, hr_u, hfr⟩
    have hr_mod_u : r % p ^ m0 ∈ unitModPPow p m0 :=
      (univP_mem_unitModPPow_iff hp).mpr
        ⟨Nat.mod_lt _ (pow_pos hp.pos _),
         univP_ndvd_mod hm0 ((univP_mem_unitModPPow_iff hp).mp hr_u).2⟩
    have hfm0_eq : fm0 (r % p ^ m0) = fm0 v := by
      have h1 := (hcompat r).symm
      rw [show fm r = w from hfr, hw_mod] at h1
      exact h1
    exact ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hr_u, hbij0.injOn (Finset.mem_coe.mpr hr_mod_u) (Finset.mem_coe.mpr hv) hfm0_eq⟩), hfr⟩

/-- Exact odd-`c` twist conjugacy of `shellCoarseFibreL2Excess`. -/
theorem shellCoarseFibreL2Excess_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m0 m s v : ℕ}
    (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hmn : m ≤ n) (hv : v ∈ unitModPPow p m0) :
    shellCoarseFibreL2Excess p c n m0 m s ((c * (v : ℤ)).emod (p ^ m0 : ℤ)).toNat =
      shellCoarseFibreL2Excess p 1 n m0 m s v := by
  have hbij := coarseFibre_mul_c_bij hp hc hm0 hm hv
  unfold shellCoarseFibreL2Excess
  congr 1; symm
  refine Finset.sum_nbij (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ m : ℤ)).toNat)
    (fun r hr => Finset.mem_coe.mp (hbij.mapsTo hr)) hbij.injOn hbij.surjOn fun r hr => ?_
  unfold shellCoarseFibreCondProb
  rw [shellModProjProbP_c_twist_conjugacy hp hp_odd hc (by omega : 1 ≤ m) hmn
        (Finset.mem_filter.mp hr).1,
      shellModProjProbP_c_twist_conjugacy hp hp_odd hc hm0 (by omega : m0 ≤ n) hv]

/-- Exact odd-`c` twist conjugacy of `shellCoarseFibreL1Dist`. -/
theorem shellCoarseFibreL1Dist_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m0 m s v : ℕ}
    (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hmn : m ≤ n) (hv : v ∈ unitModPPow p m0) :
    shellCoarseFibreL1Dist p c n m0 m s ((c * (v : ℤ)).emod (p ^ m0 : ℤ)).toNat =
      shellCoarseFibreL1Dist p 1 n m0 m s v := by
  have hbij := coarseFibre_mul_c_bij hp hc hm0 hm hv
  unfold shellCoarseFibreL1Dist; symm
  refine Finset.sum_nbij (fun r : ℕ => ((c * (r : ℤ)).emod (p ^ m : ℤ)).toNat)
    (fun r hr => Finset.mem_coe.mp (hbij.mapsTo hr)) hbij.injOn hbij.surjOn fun r hr => ?_
  unfold shellCoarseFibreCondProb
  rw [shellModProjProbP_c_twist_conjugacy hp hp_odd hc (by omega : 1 ≤ m) hmn
        (Finset.mem_filter.mp hr).1,
      shellModProjProbP_c_twist_conjugacy hp hp_odd hc hm0 (by omega : m0 ≤ n) hv]

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellCoarseFibreBase.lean | Approved | 2027-01-01 -/
