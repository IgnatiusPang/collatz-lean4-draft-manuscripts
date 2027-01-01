/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellParsevalBase
import Mathlib.Tactic

/-!
# Projected-Modulus Fixed-Total Shell Mixing and Atom Floor Base (`SB #764`, File 2)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of projected fixed-total Syracuse shells
modulo `p^m` for every `1 ≤ m ≤ n`, every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`), every integer `c` with `p ∤ c`, and every `s ≥ n`:

1. **General projected shell counts/probabilities (`shellModProjCountP`, `shellModProjProbP`):**
   exact projection compatibility (`shellProjProbP_proj_compat`), conservation
   (`sum_shellModProjCountP_eq_choose`, `sum_shellModProjProbP_eq_one`), odd-`c` twist conjugacy
   (`shellModProjCountP_c_twist_conjugacy`), and exact agreement with `shellProjProbP` at
   `m = n - 1` and `shellProbP` at `m = n`.
2. **Projected Fourier transform & conductor-stratified Parseval equality
   (`shellProjFourierP_eq_shellFourierP`, `shellProjFullL2ExcessSq_eq_sum_levels`):**
   uses `primModesPPow p j` uniformly for `j ∈ Finset.Icc 1 m` (where `primModesPPow p 1` is
   `{1, ..., p - 2}`) and proves exact odd-`c` invariance and exact level decomposition
   `shellProjFullL2ExcessSq p c n m s = ∑ j ∈ Finset.Icc 1 m, shellProjPrimL2SqAtLevel p c n j s`.
3. **Unconditional `L²`-to-`L¹` mixing and pointwise atom floor bridge
   (`shellProjL1Dist_le_sqrt_excess`, `shellModProjProbP_atom_floor`):**
   proves `shellProjL1Dist p c n m s ≤ Real.sqrt (shellProjFullL2ExcessSq p c n m s)` and both the
   sharper `1 - √φ(p^m) √E ≤ φ(p^m) P_m(v)` and `1 - φ(p^m) √E ≤ φ(p^m) P_m(v)` atom floors.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Projected Shell Counts, Compatibility, Conservation, and Odd-`c` Conjugacy -/

/-- Projected shell count modulo `p^m` (`1 ≤ m ≤ n`) at unit residue `v ∈ unitModPPow p m`. -/
def shellModProjCountP (p : ℕ) (c : ℤ) (n m s v : ℕ) : ℕ :=
  ∑ r ∈ (unitModPPow p n).filter (fun r => r % p ^ m = v), shellCountP p c n s r

/-- Projected shell probability modulo `p^m` (`1 ≤ m ≤ n`) at unit residue `v`. -/
noncomputable def shellModProjProbP (p : ℕ) (c : ℤ) (n m s v : ℕ) : ℝ :=
  (shellModProjCountP p c n m s v : ℝ) / ((posComps n s).card : ℝ)

/-- Exact projected shell probability as the fibre sum of `shellProbP`. -/
lemma shellModProjProbP_eq_sum_shellProbP (p : ℕ) (c : ℤ) (n m s v : ℕ) :
    shellModProjProbP p c n m s v =
      ∑ r ∈ (unitModPPow p n).filter (fun r => r % p ^ m = v), shellProbP p c n s r := by
  unfold shellModProjProbP shellModProjCountP shellProbP
  rw [Nat.cast_sum, Finset.sum_div]

/-- Exact agreement with `shellProjProbP` at `m = n - 1`. -/
lemma shellModProjProbP_eq_shellProjProbP (p : ℕ) (c : ℤ) (n s v : ℕ) :
    shellModProjProbP p c n (n - 1) s v = shellProjProbP p c n s v :=
  shellModProjProbP_eq_sum_shellProbP p c n (n - 1) s v

/-- Exact agreement with `shellProbP` at `m = n`. -/
lemma shellModProjProbP_self_eq_shellProbP {p : ℕ} (hp : p.Prime) (c : ℤ) (n s v : ℕ)
    (hv : v ∈ unitModPPow p n) :
    shellModProjProbP p c n n s v = shellProbP p c n s v := by
  rw [shellModProjProbP_eq_sum_shellProbP]
  have hf : (unitModPPow p n).filter (fun r => r % p ^ n = v) = {v} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hmod⟩
      have hlt := ((univP_mem_unitModPPow_iff hp).mp hr).1
      rwa [Nat.mod_eq_of_lt hlt] at hmod
    · rintro rfl
      exact ⟨hv, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hv).1⟩
  rw [hf, Finset.sum_singleton]

/-- Exact projection compatibility across levels `1 ≤ m₁ ≤ m₂ ≤ n`. -/
theorem shellProjProbP_proj_compat {p : ℕ} (hp : p.Prime) (c : ℤ) {n m₁ m₂ s v : ℕ}
    (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    ∑ u ∈ (unitModPPow p m₂).filter (fun u => u % p ^ m₁ = v),
      shellModProjProbP p c n m₂ s u = shellModProjProbP p c n m₁ s v := by
  simp_rw [shellModProjProbP_eq_sum_shellProbP]
  have hmaps : ∀ r ∈ (unitModPPow p n).filter (fun r => r % p ^ m₁ = v),
      r % p ^ m₂ ∈ (unitModPPow p m₂).filter (fun u => u % p ^ m₁ = v) := fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hr_u, hr_m⟩
    have hr_nd := ((univP_mem_unitModPPow_iff hp).mp hr_u).2
    refine Finset.mem_filter.mpr ⟨(univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) hr_nd⟩, ?_⟩
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hm), hr_m]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hum : u % p ^ m₁ = v := (Finset.mem_filter.mp hu).2
  congr 1; ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, hrm2⟩
    exact ⟨⟨hr, by rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p hm), hrm2, hum]⟩, hrm2⟩
  · rintro ⟨⟨hr, _⟩, hrm2⟩; exact ⟨hr, hrm2⟩

/-- Exact mass conservation of projected integer counts over `unitModPPow p m`. -/
theorem sum_shellModProjCountP_eq_choose {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hns : n ≤ s) :
    ∑ v ∈ unitModPPow p m, shellModProjCountP p c n m s v = Nat.choose (s - 1) (n - 1) := by
  unfold shellModProjCountP
  have hmaps : ∀ r ∈ unitModPPow p n, r % p ^ m ∈ unitModPPow p m := fun r hr =>
    (univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _),
       univP_ndvd_mod hm ((univP_mem_unitModPPow_iff hp).mp hr).2⟩
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  exact sum_shellCountP_eq_choose hp hp_odd hc (by omega) hns

/-- Exact probability conservation: `∑_{v ∈ unitModPPow p m} shellModProjProbP p c n m s v = 1`. -/
theorem sum_shellModProjProbP_eq_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hns : n ≤ s) :
    ∑ v ∈ unitModPPow p m, shellModProjProbP p c n m s v = 1 := by
  unfold shellModProjProbP
  rw [← Finset.sum_div, ← Nat.cast_sum,
    sum_shellModProjCountP_eq_choose hp hp_odd hc hm hmn hns,
    card_posComps_eq_choose n s (by omega) hns]
  have hpos : (0 : ℝ) < (Nat.choose (s - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - 1)
  exact div_self hpos.ne'

/-- Exact odd-`c` twist conjugacy on projected shell counts for all `1 ≤ m ≤ n` and `p ∤ c`. -/
theorem shellModProjCountP_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s v : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hv : v ∈ unitModPPow p m) :
    shellModProjCountP p c n m s ((c * (v : ℤ)).emod (p ^ m : ℤ)).toNat =
      shellModProjCountP p 1 n m s v := by
  unfold shellModProjCountP
  set f : ℕ → ℕ := fun r => ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat
  set fm : ℕ → ℕ := fun u => ((c * (u : ℤ)).emod (p ^ m : ℤ)).toNat
  have hbij := mul_c_mod_bijection hp hc (n := n) (by omega)
  have hbijm := mul_c_mod_bijection hp hc (n := m) hm
  have hcompat : ∀ r : ℕ, f r % p ^ m = fm (r % p ^ m) := fun r => by
    have h1 : ((f r : ℕ) : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ m : ℤ)] :=
      (univP_emod_toNat_modEq hp n (c * (r : ℤ))).of_dvd (univP_int_pow_dvd hmn)
    have h2 : ((fm (r % p ^ m) : ℕ) : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ m : ℤ)] :=
      (univP_emod_toNat_modEq hp m (c * ((r % p ^ m : ℕ) : ℤ))).trans
        ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq r (p ^ m))).mul_left c)
    have hnat : f r ≡ fm (r % p ^ m) [MOD p ^ m] := Int.natCast_modEq_iff.mp (h1.trans h2.symm)
    have hlt : fm (r % p ^ m) < p ^ m := emod_toNat_lt_pow hp m _
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hnat
  symm
  refine Finset.sum_nbij f ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_u, hr_mod⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hbij.mapsTo hr_u), by rw [hcompat, hr_mod]⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    exact hbij.injOn (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1 heq
  · intro w hw
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw) with ⟨hw_u, hw_mod⟩
    rcases hbij.surjOn hw_u with ⟨r, hr_u, hfr⟩
    have hr_mod_u : r % p ^ m ∈ unitModPPow p m :=
      (univP_mem_unitModPPow_iff hp).mpr
        ⟨Nat.mod_lt _ (pow_pos hp.pos _),
         univP_ndvd_mod hm ((univP_mem_unitModPPow_iff hp).mp hr_u).2⟩
    have hfm_eq : fm (r % p ^ m) = fm v := by
      have h1 := (hcompat r).symm
      rw [show f r = w from hfr, hw_mod] at h1
      exact h1
    have hr_mod_eq : r % p ^ m = v := hbijm.injOn hr_mod_u hv hfm_eq
    exact ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hr_u, hr_mod_eq⟩), hfr⟩
  · intro r hr
    exact (shellCountP_c_twist_conjugacy hp hp_odd hc (by omega)
      (Finset.mem_filter.mp hr).1).symm

/-- Exact odd-`c` twist conjugacy on projected shell probabilities. -/
theorem shellModProjProbP_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s v : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hv : v ∈ unitModPPow p m) :
    shellModProjProbP p c n m s ((c * (v : ℤ)).emod (p ^ m : ℤ)).toNat =
      shellModProjProbP p 1 n m s v := by
  unfold shellModProjProbP
  rw [shellModProjCountP_c_twist_conjugacy hp hp_odd hc hm hmn hv]

/-! ## Section 2: Projected Fourier Transform and Conductor-Stratified Parseval Equality -/

/-- Multiplicative Dirichlet Fourier transform of the projected shell `shellModProjProbP` mod `p^m`. -/
noncomputable def shellProjFourierP (p : ℕ) (c : ℤ) (n m s k : ℕ) : ℂ :=
  ∑ v ∈ unitModPPow p m, (shellModProjProbP p c n m s v : ℂ) * chiPPow p m k v

/-- Full unit-Haar `L²` excess energy modulo `p^m`:
`φ(p^m) * ∑_{v ∈ unitModPPow p m} (P_m(v) - 1 / φ(p^m))^2`. -/
noncomputable def shellProjFullL2ExcessSq (p : ℕ) (c : ℤ) (n m s : ℕ) : ℝ :=
  (phiPPow p m : ℝ) *
    ∑ v ∈ unitModPPow p m, (shellModProjProbP p c n m s v - 1 / (phiPPow p m : ℝ)) ^ 2

/-- Primitive Fourier `L²` energy at conductor level `j` (using `primModesPPow p j` uniformly
for all `j ≥ 1`; note `primModesPPow p 1 = {1, ..., p - 2}`). -/
noncomputable def shellProjPrimL2SqAtLevel (p : ℕ) (c : ℤ) (n j s : ℕ) : ℝ :=
  ∑ k ∈ primModesPPow p j, ‖shellProjFourierP p c n j s k‖ ^ 2

/-- Full `L¹` total-variation-type distance of the projected shell from uniform on `unitModPPow p m`. -/
noncomputable def shellProjL1Dist (p : ℕ) (c : ℤ) (n m s : ℕ) : ℝ :=
  ∑ v ∈ unitModPPow p m, |shellModProjProbP p c n m s v - 1 / (phiPPow p m : ℝ)|

private lemma chiPPow_lift_mul_pow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {m n k r : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hr : ¬ (p ∣ r)) :
    chiPPow p n (k * p ^ (n - m)) r = chiPPow p m k (r % p ^ m) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
  subst hd
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp only [add_zero, pow_zero, mul_one]
    exact univP_chiPPow_mod_eq hp hp_odd hord hm hr (Nat.mod_modEq r (p ^ m)).symm
  | succ d ih =>
    have hstep : chiPPow p (m + d + 1) (p * (k * p ^ d)) r = chiPPow p (m + d) (k * p ^ d) r :=
      univP_chiPPow_lift_mul_p hp hp_odd hord (m + d) (k * p ^ d) r (by omega) hr
    have hmul : k * p ^ (d + 1) = p * (k * p ^ d) := by rw [pow_succ]; ring
    rw [show m + (d + 1) = m + d + 1 by omega, hmul, hstep]
    simpa [Nat.add_sub_cancel_left] using ih

/-- Exact lift compatibility between projected and full shell Fourier transforms. -/
theorem shellProjFourierP_eq_shellFourierP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (c : ℤ) {n m s k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    shellProjFourierP p c n m s k = shellFourierP p c n s (k * p ^ (n - m)) := by
  unfold shellProjFourierP shellFourierP
  simp_rw [shellModProjProbP_eq_sum_shellProbP, Complex.ofReal_sum, Finset.sum_mul]
  have hmaps : ∀ r ∈ unitModPPow p n, r % p ^ m ∈ unitModPPow p m := fun r hr =>
    (univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _),
       univP_ndvd_mod hm ((univP_mem_unitModPPow_iff hp).mp hr).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r hr => ?_
  rcases Finset.mem_filter.mp hr with ⟨hr_u, hr_mod⟩
  rw [← hr_mod,
    chiPPow_lift_mul_pow hp hp_odd hord hm hmn ((univP_mem_unitModPPow_iff hp).mp hr_u).2]

/-- Exact odd-`c` phase twist on projected shell Fourier transforms. -/
theorem shellProjFourierP_c_twist {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (k : ℕ) :
    shellProjFourierP p c n m s k =
      chiPPow p m k (c.emod (p ^ m : ℤ)).toNat * shellProjFourierP p 1 n m s k := by
  rw [shellProjFourierP_eq_shellFourierP hp hp_odd hord c hm hmn,
    shellProjFourierP_eq_shellFourierP hp hp_odd hord 1 hm hmn,
    shellFourierP_c_twist hp hp_odd hord hc (by omega),
    chiPPow_lift_mul_pow hp hp_odd hord hm hmn (univP_ndvd_emod_toNat hp (by omega) c hc)]
  have hmod : (c.emod (p ^ n : ℤ)).toNat % p ^ m = (c.emod (p ^ m : ℤ)).toNat := by
    have h1 := (univP_emod_toNat_modEq hp n c).of_dvd (univP_int_pow_dvd hmn)
    have h2 := univP_emod_toNat_modEq hp m c
    have hnat : (c.emod (p ^ n : ℤ)).toNat ≡ (c.emod (p ^ m : ℤ)).toNat [MOD p ^ m] :=
      Int.natCast_modEq_iff.mp (h1.trans h2.symm)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (emod_toNat_lt_pow hp m c)] using hnat
  rw [hmod]

/-- Exact odd-`c` invariance of projected `L²` excess, level primitive energy, and `L¹` distance. -/
theorem shellProj_c_invariance {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    shellProjFullL2ExcessSq p c n m s = shellProjFullL2ExcessSq p 1 n m s ∧
    shellProjPrimL2SqAtLevel p c n m s = shellProjPrimL2SqAtLevel p 1 n m s ∧
    shellProjL1Dist p c n m s = shellProjL1Dist p 1 n m s := by
  have hbij := mul_c_mod_bijection hp hc (n := m) hm
  refine ⟨?_, ?_, ?_⟩
  · unfold shellProjFullL2ExcessSq; congr 1; symm
    refine Finset.sum_nbij (fun v => ((c * (v : ℤ)).emod (p ^ m : ℤ)).toNat)
      (fun v hv => Finset.mem_coe.mp (hbij.mapsTo hv)) hbij.injOn hbij.surjOn fun v hv => ?_
    rw [shellModProjProbP_c_twist_conjugacy hp hp_odd hc hm hmn hv]
  · unfold shellProjPrimL2SqAtLevel
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [shellProjFourierP_c_twist hp hp_odd hord hc hm hmn k, norm_mul, univP_norm_chiPPow, one_mul]
  · unfold shellProjL1Dist; symm
    refine Finset.sum_nbij (fun v => ((c * (v : ℤ)).emod (p ^ m : ℤ)).toNat)
      (fun v hv => Finset.mem_coe.mp (hbij.mapsTo hv)) hbij.injOn hbij.surjOn fun v hv => ?_
    rw [shellModProjProbP_c_twist_conjugacy hp hp_odd hc hm hmn hv]

/-- Exact excess expansion: `shellProjFullL2ExcessSq = φ(p^m) ∑ P_m(v)^2 - 1`. -/
lemma shellProjFullL2ExcessSq_eq_l2_sub_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hns : n ≤ s) :
    shellProjFullL2ExcessSq p c n m s =
      (phiPPow p m : ℝ) * ∑ v ∈ unitModPPow p m, (shellModProjProbP p c n m s v) ^ 2 - 1 := by
  have hphi_pos : (0 : ℝ) < (phiPPow p m : ℝ) := by
    unfold phiPPow
    have : 0 < (p - 1) * p ^ (m - 1) := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
    exact_mod_cast this
  have hsum1 := sum_shellModProjProbP_eq_one hp hp_odd hc hm hmn hns
  have hcard : ((unitModPPow p m).card : ℝ) = (phiPPow p m : ℝ) := by
    exact_mod_cast card_unitModPPow p m hp hm
  unfold shellProjFullL2ExcessSq
  have hexp : ∀ v ∈ unitModPPow p m,
      (shellModProjProbP p c n m s v - 1 / (phiPPow p m : ℝ)) ^ 2 =
      (shellModProjProbP p c n m s v) ^ 2 -
        (2 / (phiPPow p m : ℝ)) * shellModProjProbP p c n m s v +
        1 / (phiPPow p m : ℝ) ^ 2 := fun v _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum1, hcard]
  field_simp [hphi_pos.ne']
  ring

/-- Base level `m = 1`: `shellProjFullL2ExcessSq p c n 1 s = shellProjPrimL2SqAtLevel p c n 1 s`. -/
lemma shellProjFullL2ExcessSq_level_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    shellProjFullL2ExcessSq p c n 1 s = shellProjPrimL2SqAtLevel p c n 1 s := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hsum1 := sum_shellModProjProbP_eq_one hp hp_odd hc le_rfl hn hns
  have hcomplex : ((∑ k ∈ Finset.range (p - 1), ‖shellProjFourierP p c n 1 s k‖ ^ 2 : ℝ) : ℂ) =
      (((phiPPow p 1 : ℝ) * ∑ v ∈ unitModPPow p 1, (shellModProjProbP p c n 1 s v) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm : ∀ k ∈ Finset.range (p - 1),
        ((‖shellProjFourierP p c n 1 s k‖ ^ 2 : ℝ) : ℂ) =
          shellProjFourierP p c n 1 s k * starRingEnd ℂ (shellProjFourierP p c n 1 s k) :=
      fun k _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnorm]
    have hexp : ∀ k ∈ Finset.range (p - 1),
        shellProjFourierP p c n 1 s k * starRingEnd ℂ (shellProjFourierP p c n 1 s k) =
          ∑ v₁ ∈ unitModPPow p 1, ∑ v₂ ∈ unitModPPow p 1,
            ((shellModProjProbP p c n 1 s v₁ * shellModProjProbP p c n 1 s v₂ : ℝ) : ℂ) *
              (chiPPow p 1 k v₁ * starRingEnd ℂ (chiPPow p 1 k v₂)) := fun k _ => by
      unfold shellProjFourierP
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have horth : ∀ v₁ ∈ unitModPPow p 1,
        ∑ k ∈ Finset.range (p - 1), ∑ v₂ ∈ unitModPPow p 1,
          ((shellModProjProbP p c n 1 s v₁ * shellModProjProbP p c n 1 s v₂ : ℝ) : ℂ) *
            (chiPPow p 1 k v₁ * starRingEnd ℂ (chiPPow p 1 k v₂)) =
        ((phiPPow p 1 : ℝ) * (shellModProjProbP p c n 1 s v₁) ^ 2 : ℂ) := fun v₁ hv₁ => by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single v₁]
      · rw [← Finset.mul_sum]
        have hpt := chiPPow_point_orthog hp hp_odd hord 1 v₁ v₁ le_rfl hv₁ hv₁
        simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte] at hpt
        rw [hpt]; unfold phiPPow
        simp only [Nat.sub_self, pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_natCast, sq]
        ring
      · intro v₂ hv₂ hne
        rw [← Finset.mul_sum]
        have hpt := chiPPow_point_orthog hp hp_odd hord 1 v₁ v₂ le_rfl hv₁ hv₂
        simp only [Nat.sub_self, pow_zero, mul_one, if_neg hne.symm] at hpt
        rw [hpt, mul_zero]
      · intro hna; exact absurd hv₁ hna
    rw [Finset.sum_congr rfl horth]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => by simp [Complex.ofReal_pow]
  have hparseval := Complex.ofReal_injective hcomplex
  have hsplit : Finset.range (p - 1) = insert 0 (primModesPPow p 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, univP_mem_primModesPPow_iff, Nat.sub_self,
      pow_zero, mul_one]
    constructor
    · intro hk
      by_cases h0 : k = 0
      · left; exact h0
      · right; exact ⟨hk, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
    · rintro (rfl | ⟨hk, _⟩) <;> omega
  have h0_not : (0 : ℕ) ∉ primModesPPow p 1 := by
    simp [univP_mem_primModesPPow_iff]
  have hzero_val : ‖shellProjFourierP p c n 1 s 0‖ ^ 2 = 1 := by
    have h0 : shellProjFourierP p c n 1 s 0 = 1 := by
      unfold shellProjFourierP chiPPow
      simp only [Nat.cast_zero, zero_mul, eZ_zero, mul_one]
      rw [← Complex.ofReal_sum, hsum1, Complex.ofReal_one]
    simp [h0]
  rw [hsplit, Finset.sum_insert h0_not, hzero_val] at hparseval
  rw [shellProjFullL2ExcessSq_eq_l2_sub_one hp hp_odd hc le_rfl hn hns]
  unfold shellProjPrimL2SqAtLevel
  linarith

/-- One-level step identity (`m → m + 1`):
`shellProjPrimL2SqAtLevel p c n (m + 1) s = φ(p^(m+1)) ∑ P_{m+1}^2 - φ(p^m) ∑ P_m^2`. -/
lemma shellProjPrimL2SqAtLevel_step {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (c : ℤ) {n m s : ℕ} (hm : 1 ≤ m) :
    shellProjPrimL2SqAtLevel p c n (m + 1) s =
      (phiPPow p (m + 1) : ℝ) * ∑ v ∈ unitModPPow p (m + 1), (shellModProjProbP p c n (m + 1) s v) ^ 2 -
      (phiPPow p m : ℝ) * ∑ u ∈ unitModPPow p m, (shellModProjProbP p c n m s u) ^ 2 := by
  have hcomplex : ((shellProjPrimL2SqAtLevel p c n (m + 1) s : ℝ) : ℂ) =
      (((phiPPow p (m + 1) : ℝ) * ∑ v ∈ unitModPPow p (m + 1), (shellModProjProbP p c n (m + 1) s v) ^ 2 -
        (phiPPow p m : ℝ) * ∑ u ∈ unitModPPow p m, (shellModProjProbP p c n m s u) ^ 2 : ℝ) : ℂ) := by
    unfold shellProjPrimL2SqAtLevel
    rw [Complex.ofReal_sum]
    have hnorm : ∀ k ∈ primModesPPow p (m + 1),
        ((‖shellProjFourierP p c n (m + 1) s k‖ ^ 2 : ℝ) : ℂ) =
          shellProjFourierP p c n (m + 1) s k * starRingEnd ℂ (shellProjFourierP p c n (m + 1) s k) :=
      fun k _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnorm]
    have hexp : ∀ k ∈ primModesPPow p (m + 1),
        shellProjFourierP p c n (m + 1) s k * starRingEnd ℂ (shellProjFourierP p c n (m + 1) s k) =
          ∑ v₁ ∈ unitModPPow p (m + 1), ∑ v₂ ∈ unitModPPow p (m + 1),
            ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) *
              (chiPPow p (m + 1) k v₁ * starRingEnd ℂ (chiPPow p (m + 1) k v₂)) := fun k _ => by
      unfold shellProjFourierP
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hswap : ∀ v₁ ∈ unitModPPow p (m + 1),
        ∑ k ∈ primModesPPow p (m + 1), ∑ v₂ ∈ unitModPPow p (m + 1),
          ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) *
            (chiPPow p (m + 1) k v₁ * starRingEnd ℂ (chiPPow p (m + 1) k v₂)) =
        ∑ v₂ ∈ unitModPPow p (m + 1),
          ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) *
            (∑ k ∈ primModesPPow p (m + 1),
              chiPPow p (m + 1) k v₁ * starRingEnd ℂ (chiPPow p (m + 1) k v₂)) :=
      fun v₁ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v₂ _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap]
    have horth : ∀ v₁ ∈ unitModPPow p (m + 1),
        ∑ v₂ ∈ unitModPPow p (m + 1),
          ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) *
            (∑ k ∈ primModesPPow p (m + 1),
              chiPPow p (m + 1) k v₁ * starRingEnd ℂ (chiPPow p (m + 1) k v₂)) =
        ((phiPPow p (m + 1) : ℝ) * (shellModProjProbP p c n (m + 1) s v₁) ^ 2 : ℂ) -
        ((phiPPow p m : ℝ) : ℂ) * (shellModProjProbP p c n (m + 1) s v₁ : ℂ) *
          (∑ v₂ ∈ (unitModPPow p (m + 1)).filter (fun v₂ => v₂ % p ^ m = v₁ % p ^ m),
            (shellModProjProbP p c n (m + 1) s v₂ : ℂ)) := fun v₁ hv₁ => by
      have hterm : ∀ v₂ ∈ unitModPPow p (m + 1),
          ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) *
            (∑ k ∈ primModesPPow p (m + 1),
              chiPPow p (m + 1) k v₁ * starRingEnd ℂ (chiPPow p (m + 1) k v₂)) =
          (if v₁ = v₂ then ((phiPPow p (m + 1) : ℕ) : ℂ) *
            ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) else 0) -
          (if v₂ % p ^ m = v₁ % p ^ m then ((phiPPow p m : ℕ) : ℂ) *
            ((shellModProjProbP p c n (m + 1) s v₁ * shellModProjProbP p c n (m + 1) s v₂ : ℝ) : ℂ) else 0) :=
        fun v₂ hv₂ => by
          rw [chiPPow_prim_orthog hp hp_odd hord (m + 1) v₁ v₂ (by omega) hv₁ hv₂]
          unfold phiPPow
          rw [show m + 1 - 2 = m - 1 by omega, Nat.add_sub_cancel]
          by_cases h1 : v₁ = v₂ <;> by_cases h2 : v₁ % p ^ m = v₂ % p ^ m
          · simp only [h1, ↓reduceIte]; ring
          · exact absurd (h1 ▸ rfl) h2
          · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2.symm]; ring
          · have h2' : v₂ % p ^ m ≠ v₁ % p ^ m := fun h => h2 h.symm
            rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_ite_eq _ v₁]
        simp only [hv₁, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast, sq]
      · rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    rw [Finset.sum_congr rfl horth, Finset.sum_sub_distrib, Complex.ofReal_sub]
    congr 1
    · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ => by simp [Complex.ofReal_pow]
    · have hmaps : ∀ v ∈ unitModPPow p (m + 1), v % p ^ m ∈ unitModPPow p m := fun v hv =>
        (univP_mem_unitModPPow_iff hp).mpr
          ⟨Nat.mod_lt _ (pow_pos hp.pos _),
           univP_ndvd_mod hm ((univP_mem_unitModPPow_iff hp).mp hv).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hcompat : ∑ v ∈ (unitModPPow p (m + 1)).filter (fun v => v % p ^ m = u),
          shellModProjProbP p c n (m + 1) s v = shellModProjProbP p c n m s u :=
        shellProjProbP_proj_compat hp c hm (Nat.le_succ m)
      have hconst : ∀ v₁ ∈ (unitModPPow p (m + 1)).filter (fun v => v % p ^ m = u),
          ((phiPPow p m : ℝ) : ℂ) * (shellModProjProbP p c n (m + 1) s v₁ : ℂ) *
            (∑ v₂ ∈ (unitModPPow p (m + 1)).filter (fun v₂ => v₂ % p ^ m = v₁ % p ^ m),
              (shellModProjProbP p c n (m + 1) s v₂ : ℂ)) =
          ((phiPPow p m : ℝ) : ℂ) * (shellModProjProbP p c n (m + 1) s v₁ : ℂ) *
            (shellModProjProbP p c n m s u : ℂ) := fun v₁ hv₁ => by
        rw [(Finset.mem_filter.mp hv₁).2, ← Complex.ofReal_sum, hcompat]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Complex.ofReal_sum, hcompat, Complex.ofReal_pow, sq, mul_assoc]
  exact Complex.ofReal_injective hcomplex

/-- **Exact Conductor-Stratified Parseval Equality:** for every Artin-primitive odd prime `p`,
every `p ∤ c`, every `1 ≤ m ≤ n`, and every `s ≥ n`:
`shellProjFullL2ExcessSq p c n m s = ∑ j ∈ Finset.Icc 1 m, shellProjPrimL2SqAtLevel p c n j s`. -/
theorem shellProjFullL2ExcessSq_eq_sum_levels {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hns : n ≤ s) :
    shellProjFullL2ExcessSq p c n m s =
      ∑ j ∈ Finset.Icc 1 m, shellProjPrimL2SqAtLevel p c n j s := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact shellProjFullL2ExcessSq_level_one hp hp_odd hord hc hmn hns
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ← ih (by omega)]
    rw [shellProjFullL2ExcessSq_eq_l2_sub_one hp hp_odd hc (by omega) hmn hns,
      shellProjFullL2ExcessSq_eq_l2_sub_one hp hp_odd hc hm (by omega) hns,
      shellProjPrimL2SqAtLevel_step hp hp_odd hord c hm]
    ring

/-! ## Section 3: Unconditional `L²`-to-`L¹` Mixing and Pointwise Atom Floor Bridge -/

/-- Non-negativity of `shellProjFullL2ExcessSq`. -/
lemma shellProjFullL2ExcessSq_nonneg (p : ℕ) (c : ℤ) (n m s : ℕ) :
    0 ≤ shellProjFullL2ExcessSq p c n m s := by
  unfold shellProjFullL2ExcessSq
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Unconditional `L²`-to-`L¹` Projected Mixing Bound:**
`shellProjL1Dist p c n m s ≤ Real.sqrt (shellProjFullL2ExcessSq p c n m s)`. -/
theorem shellProjL1Dist_le_sqrt_excess {p : ℕ} (hp : p.Prime) (c : ℤ) {n m s : ℕ} (hm : 1 ≤ m) :
    shellProjL1Dist p c n m s ≤ Real.sqrt (shellProjFullL2ExcessSq p c n m s) := by
  have hsq : (shellProjL1Dist p c n m s) ^ 2 ≤ shellProjFullL2ExcessSq p c n m s := by
    unfold shellProjL1Dist shellProjFullL2ExcessSq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (unitModPPow p m) (fun _ => (1 : ℝ))
      (fun v => |shellModProjProbP p c n m s v - 1 / (phiPPow p m : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard : ((unitModPPow p m).card : ℝ) = (phiPPow p m : ℝ) := by
      exact_mod_cast card_unitModPPow p m hp hm
    rwa [hcard] at hcs
  exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (shellProjFullL2ExcessSq_nonneg p c n m s)).mpr hsq

/-- **Pointwise Projected Atom Floor Bridge:** for every odd prime `p`, `1 ≤ m`, and
`v ∈ unitModPPow p m`, with `E = shellProjFullL2ExcessSq p c n m s`:
1. Sharper bound: `1 - √φ(p^m) * √E ≤ φ(p^m) * shellModProjProbP p c n m s v`.
2. Direct corollary: `1 - φ(p^m) * √E ≤ φ(p^m) * shellModProjProbP p c n m s v`. -/
theorem shellModProjProbP_atom_floor {p : ℕ} (hp : p.Prime) (c : ℤ) {n m s v : ℕ} (hm : 1 ≤ m)
    (hv : v ∈ unitModPPow p m) :
    1 - Real.sqrt (phiPPow p m : ℝ) * Real.sqrt (shellProjFullL2ExcessSq p c n m s) ≤
      (phiPPow p m : ℝ) * shellModProjProbP p c n m s v ∧
    1 - (phiPPow p m : ℝ) * Real.sqrt (shellProjFullL2ExcessSq p c n m s) ≤
      (phiPPow p m : ℝ) * shellModProjProbP p c n m s v := by
  set φ : ℝ := (phiPPow p m : ℝ)
  set E : ℝ := shellProjFullL2ExcessSq p c n m s
  have hphi_ge1 : (1 : ℝ) ≤ φ := by
    dsimp only [φ]; unfold phiPPow
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 1 ≤ (p - 1) * p ^ (m - 1) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    exact_mod_cast h1
  have hphi_pos : 0 < φ := by linarith
  have hsingle : φ * (shellModProjProbP p c n m s v - 1 / φ) ^ 2 ≤ E := by
    dsimp only [E, shellProjFullL2ExcessSq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun u => (shellModProjProbP p c n m s u - 1 / φ) ^ 2)
        (fun u _ => sq_nonneg _) hv) hphi_pos.le
  have hdev_sq : (φ * shellModProjProbP p c n m s v - 1) ^ 2 ≤ φ * E := by
    have heq : (φ * shellModProjProbP p c n m s v - 1) ^ 2 =
        φ * (φ * (shellModProjProbP p c n m s v - 1 / φ) ^ 2) := by
      field_simp [hphi_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsingle hphi_pos.le
  have hsharp : 1 - Real.sqrt φ * Real.sqrt E ≤ φ * shellModProjProbP p c n m s v := by
    have hprod_sq : (Real.sqrt φ * Real.sqrt E) ^ 2 = φ * E := by
      rw [mul_pow, Real.sq_sqrt hphi_pos.le,
        Real.sq_sqrt (shellProjFullL2ExcessSq_nonneg p c n m s)]
    have hnn : 0 ≤ Real.sqrt φ * Real.sqrt E := by positivity
    nlinarith [sq_nonneg (φ * shellModProjProbP p c n m s v - 1 + Real.sqrt φ * Real.sqrt E)]
  refine ⟨hsharp, ?_⟩
  have hsqrt_le : Real.sqrt φ ≤ φ := by
    rw [Real.sqrt_le_iff]
    exact ⟨hphi_pos.le, by nlinarith⟩
  have hmul : Real.sqrt φ * Real.sqrt E ≤ φ * Real.sqrt E :=
    mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  linarith

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellProjectedMixingBase.lean | Approved | 2027-01-01 -/
