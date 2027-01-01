/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellCosetRecursionBase
import Mathlib.Tactic

/-!
# Fixed-Total Shell Same-Coset Cross-Term Decomposition and Bounds (`SB #764`, File 1)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of the exact same-coset cross-term structure
in the all-`n` last-step Fourier recursion on fixed-total Syracuse shells `U_{p, c, n, s}` for
every Artin-primitive odd prime `p` (`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`), every integer
`c` with `p ∤ c`, every step count `n ≥ 1`, and every valuation total `s ≥ n + 1`:

1. **Exact diagonal + same-coset cross-term decomposition
   (`shellPrimL2Sq_eq_diag_add_same_coset_cross`):**
   defines `shellPrimL2SqDiag p c n s := shellDiagPrimL2Sq p (n - 1) s` and the real-valued
   `shellPrimL2SqSameCosetCross p c n s` over distinct pairs `(a, b) ∈ [1, s - n]^2` satisfying
   `(p - 1 : ℤ) ∣ (b : ℤ) - a`, proves exact odd-`c` invariance, and proves short-excess
   vanishing for `s - (n + 1) < p - 1`.
2. **Exact Ramanujan sum mod `p^2` and `n = 2 → 3` lifted pair evaluation
   (`ramanujan_sum_unitModPPow_two`, `shell_n2_lift_pair_ramanujan_sum`):**
   pure congruence characterisation modulo `p^3` and `p^2` with zero `native_decide`.
3. **Cauchy-Schwarz and residue-class period-block upper bounds
   (`abs_shellPrimL2SqSameCosetCross_le_pairwise`, `shellPrimL2Sq_le_period_block_mul_diag`,
   `shellPrimL2SqSameCosetCross_le_period_block_mul_diag`):** proves both the pairwise
   `w_a w_b p √(E_n(s - a) E_n(s - b))` bound (`n ≥ 2`) and the sharp residue-class block
   Cauchy-Schwarz inequality `E_{n+1}(s) ≤ ((s - n - 1) / (p - 1) + 1) * D_{n+1}(s)` (`n ≥ 1`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Same-Coset Cross-Term Definitions and Exact Decomposition -/

/-- Diagonal (`a = b`) top-conductor primitive `L²` contribution at step count `n`, matching
`shellDiagPrimL2Sq p (n - 1) s` unconditionally. -/
noncomputable def shellPrimL2SqDiag (p : ℕ) (_c : ℤ) (n s : ℕ) : ℝ :=
  shellDiagPrimL2Sq p (n - 1) s

/-- Index set of off-diagonal same-coset pairs `(a, b) ∈ [1, s - n]^2` with `a ≠ b` and
`(p - 1 : ℤ) ∣ (b : ℤ) - a`. -/
def sameCosetCrossPairs (p n s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n))).filter
    (fun ab => ab.1 ≠ ab.2 ∧ (p - 1 : ℤ) ∣ (ab.2 : ℤ) - ab.1)

/-- Single complex `(a, b)` cross-term summed over `primModesPPow p (n + 1)`. -/
noncomputable def shellCrossModeSum (p n s a b : ℕ) : ℂ :=
  ∑ m ∈ primModesPPow p (n + 1),
    (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
      (chiPPow p (n + 1) m 2) ^ b *
      (shellLiftFourierP p n (s - a) m * starRingEnd ℂ (shellLiftFourierP p n (s - b) m))

/-- Real-valued same-coset cross-term sum over `sameCosetCrossPairs p n s`. -/
noncomputable def shellPrimL2SqSameCosetCross (p : ℕ) (_c : ℤ) (n s : ℕ) : ℝ :=
  ∑ ab ∈ sameCosetCrossPairs p n s,
    shellStepWeight n s ab.1 * shellStepWeight n s ab.2 * (shellCrossModeSum p n s ab.1 ab.2).re

theorem shellPrimL2SqDiag_c_invariance (p : ℕ) (c₁ c₂ : ℤ) (n s : ℕ) :
    shellPrimL2SqDiag p c₁ n s = shellPrimL2SqDiag p c₂ n s := rfl

theorem shellPrimL2SqSameCosetCross_c_invariance (p : ℕ) (c₁ c₂ : ℤ) (n s : ℕ) :
    shellPrimL2SqSameCosetCross p c₁ n s = shellPrimL2SqSameCosetCross p c₂ n s := rfl

lemma shellCrossModeSum_swap (p n s a b : ℕ) :
    shellCrossModeSum p n s b a = starRingEnd ℂ (shellCrossModeSum p n s a b) := by
  unfold shellCrossModeSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, starRingEnd_self_apply]; ring

lemma shellCrossModeSum_diag (p n s a : ℕ) :
    shellCrossModeSum p n s a a =
      ((∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - a) m‖ ^ 2 : ℝ) : ℂ) := by
  unfold shellCrossModeSum
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hu : (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a * (chiPPow p (n + 1) m 2) ^ a = 1 := by
    rw [← mul_pow, mul_comm, univP_chiPPow_mul_conj, one_pow]
  rw [hu, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma shellPrimL2Sq_eq_double_sum_re {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) :
    shellPrimL2Sq p 1 (n + 1) s =
      ∑ ab ∈ (Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n)),
        shellStepWeight n s ab.1 * shellStepWeight n s ab.2 *
          (shellCrossModeSum p n s ab.1 ab.2).re := by
  have hcomplex : ((shellPrimL2Sq p 1 (n + 1) s : ℝ) : ℂ) =
      ∑ ab ∈ (Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n)),
        ((shellStepWeight n s ab.1 * shellStepWeight n s ab.2 : ℝ) : ℂ) *
          shellCrossModeSum p n s ab.1 ab.2 := by
    unfold shellPrimL2Sq
    rw [Complex.ofReal_sum]
    have hnorm : ∀ m ∈ primModesPPow p (n + 1),
        ((‖shellFourierP p 1 (n + 1) s m‖ ^ 2 : ℝ) : ℂ) =
          shellFourierP p 1 (n + 1) s m * starRingEnd ℂ (shellFourierP p 1 (n + 1) s m) :=
      fun m _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnorm]
    have hexp : ∀ m ∈ primModesPPow p (n + 1),
        shellFourierP p 1 (n + 1) s m * starRingEnd ℂ (shellFourierP p 1 (n + 1) s m) =
          ∑ a ∈ Finset.Icc 1 (s - n), ∑ b ∈ Finset.Icc 1 (s - n),
            ((shellStepWeight n s a * shellStepWeight n s b : ℝ) : ℂ) *
              ((starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
                (chiPPow p (n + 1) m 2) ^ b *
                (shellLiftFourierP p n (s - a) m *
                  starRingEnd ℂ (shellLiftFourierP p n (s - b) m))) := fun m _ => by
      rw [shellFourierP_step_factorisation hp hp_odd hord hn hns m, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply, Complex.ofReal_mul]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold shellCrossModeSum; rw [Finset.mul_sum]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  exact hre

/-- **Exact Same-Coset Cross-Term Decomposition:** for every Artin-primitive odd prime `p`,
every `p ∤ c`, every `n ≥ 1`, and every `s ≥ n + 1`:
`shellPrimL2Sq p c (n + 1) s = shellPrimL2SqDiag p c (n + 1) s + shellPrimL2SqSameCosetCross p c n s`. -/
theorem shellPrimL2Sq_eq_diag_add_same_coset_cross {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) :
    shellPrimL2Sq p c (n + 1) s =
      shellPrimL2SqDiag p c (n + 1) s + shellPrimL2SqSameCosetCross p c n s := by
  rw [(shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (by omega)).1,
    shellPrimL2Sq_eq_double_sum_re hp hp_odd hord hn hns]
  set P := (Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n))
  set f : ℕ × ℕ → ℝ := fun ab =>
    shellStepWeight n s ab.1 * shellStepWeight n s ab.2 * (shellCrossModeSum p n s ab.1 ab.2).re
  rw [(Finset.sum_filter_add_sum_filter_not P (fun ab => ab.1 = ab.2) f).symm]
  congr 1
  · unfold shellPrimL2SqDiag shellDiagPrimL2Sq
    simp only [Nat.add_sub_cancel]
    have hdiag_bij : P.filter (fun ab => ab.1 = ab.2) =
        (Finset.Icc 1 (s - n)).image (fun a => (a, a)) := by
      ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      exact ⟨fun ⟨⟨ha, _⟩, h⟩ => ⟨a, ha, by cases h; rfl⟩,
             fun ⟨x, hx, h⟩ => by cases h; exact ⟨⟨hx, hx⟩, rfl⟩⟩
    rw [hdiag_bij, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [f]; rw [shellCrossModeSum_diag, Complex.ofReal_re, sq]
  · unfold shellPrimL2SqSameCosetCross sameCosetCrossPairs
    refine (Finset.sum_subset ?_ ?_).symm
    · intro ab hab; simp only [Finset.mem_filter] at hab ⊢; exact ⟨hab.1, hab.2.1⟩
    · intro ab hab hnot
      simp only [Finset.mem_filter] at hab hnot
      have hndvd : ¬ ((p - 1 : ℤ) ∣ (ab.2 : ℤ) - ab.1) := fun hd => hnot ⟨hab.1, hab.2, hd⟩
      dsimp only [f]
      have hzero : shellCrossModeSum p n s ab.1 ab.2 = 0 :=
        shellPrimL2Sq_coset_orthog_cross_zero hp hp_odd hord hn (s := s) hndvd
      simp [hzero]

/-- Exact short-excess vanishing of `sameCosetCrossPairs p n s` when `s - (n + 1) < p - 1`. -/
lemma sameCosetCrossPairs_eq_empty_of_excess_lt {p n s : ℕ} (hp : p.Prime)
    (hexcess : s - (n + 1) < p - 1) :
    sameCosetCrossPairs p n s = ∅ := by
  ext ⟨a, b⟩
  simp only [sameCosetCrossPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.notMem_empty, iff_false]
  rintro ⟨⟨⟨ha1, hau⟩, ⟨hb1, hbu⟩⟩, hne, ⟨k, hk⟩⟩
  have hpm1 : (0 : ℤ) < (p - 1 : ℤ) := by have := hp.two_le; omega
  have hdiff : s - n ≤ p - 1 := by omega
  have habs_lt : |(b : ℤ) - a| < (p - 1 : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hk0 : k = 0 := by
    by_contra hknz
    have hmul : (p - 1 : ℤ) * 1 ≤ (p - 1 : ℤ) * |k| :=
      mul_le_mul_of_nonneg_left (Int.one_le_abs hknz) hpm1.le
    rw [hk, abs_mul, abs_of_pos hpm1] at habs_lt
    linarith
  rw [hk0, mul_zero] at hk
  exact hne (by omega)

theorem shellPrimL2SqSameCosetCross_eq_zero_of_excess_lt {p : ℕ} (hp : p.Prime)
    (c : ℤ) (n s : ℕ) (hexcess : s - (n + 1) < p - 1) :
    shellPrimL2SqSameCosetCross p c n s = 0 := by
  unfold shellPrimL2SqSameCosetCross
  rw [sameCosetCrossPairs_eq_empty_of_excess_lt hp hexcess, Finset.sum_empty]

theorem shellPrimL2Sq_n3_decomp {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {s : ℕ} (hs : 3 ≤ s) :
    shellPrimL2Sq p c 3 s =
      shellPrimL2SqDiag p c 3 s + shellPrimL2SqSameCosetCross p c 2 s :=
  shellPrimL2Sq_eq_diag_add_same_coset_cross hp hp_odd hord hc (n := 2) (by decide) hs

theorem shellPrimL2Sq_n3_cross_eq_zero_of_lt {p : ℕ} (hp : p.Prime)
    (c : ℤ) {s : ℕ} (hs : s < p + 2) :
    shellPrimL2SqSameCosetCross p c 2 s = 0 :=
  shellPrimL2SqSameCosetCross_eq_zero_of_excess_lt hp c 2 s (by have := hp.two_le; omega)

/-! ## Section 2: Ramanujan Sum mod `p^2` and `n = 2 → 3` Lifted Pair Evaluation -/

/-- Exact Ramanujan sum over units modulo `p^2`. -/
theorem ramanujan_sum_unitModPPow_two {p : ℕ} (hp : p.Prime) (Δ : ℤ) :
    ∑ m₀ ∈ unitModPPow p 2, eZ (p ^ 2) (m₀ * Δ) =
      if (p ^ 2 : ℤ) ∣ Δ then ((p * (p - 1) : ℕ) : ℂ)
      else if (p : ℤ) ∣ Δ then -((p : ℕ) : ℂ)
      else 0 := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.range (p ^ 2))
    (p := fun m => ¬ (p ∣ m)) (f := fun m => eZ (p ^ 2) (m * Δ))
  have hfull : ∑ m ∈ Finset.range (p ^ 2), eZ (p ^ 2) (m * Δ) =
      if ((p ^ 2 : ℕ) : ℤ) ∣ Δ then ((p ^ 2 : ℕ) : ℂ) else 0 := by
    simpa [mul_comm] using eZ_geom_sum (pow_pos hp.pos 2) Δ
  have hdiv : ∑ m ∈ (Finset.range (p ^ 2)).filter (fun m => ¬¬ (p ∣ m)), eZ (p ^ 2) (m * Δ) =
      if ((p : ℕ) : ℤ) ∣ Δ then ((p : ℕ) : ℂ) else 0 := by
    have hnb : ∑ k ∈ Finset.range p, eZ p (Δ * k) =
        ∑ m ∈ (Finset.range (p ^ 2)).filter (fun m => ¬¬ (p ∣ m)), eZ (p ^ 2) (m * Δ) := by
      refine Finset.sum_nbij (p * ·)
        (fun k hk => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hp.pos),
           not_not.mpr (dvd_mul_right p k)⟩)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)
        (fun m hm => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, not_not] at hm
          rcases hm.2 with ⟨k, rfl⟩
          rw [sq] at hm
          exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_mul_lt_mul_left hm.1 (Nat.zero_le p))), rfl⟩)
        (fun k _ => by
          rw [sq, show ((p * k : ℕ) : ℤ) * Δ = ((p : ℕ) : ℤ) * (Δ * k) by push_cast; ring,
            eZ_div_mul p p hp.pos])
    rw [← hnb, eZ_geom_sum hp.pos Δ]
  have hunit_eq : unitModPPow p 2 = (Finset.range (p ^ 2)).filter (fun m => ¬ (p ∣ m)) := by
    ext m; simp [univP_mem_unitModPPow_iff hp]
  rw [hunit_eq]
  have heq : ∑ m ∈ (Finset.range (p ^ 2)).filter (fun m => ¬ (p ∣ m)), eZ (p ^ 2) (m * Δ) =
      (if ((p ^ 2 : ℕ) : ℤ) ∣ Δ then ((p ^ 2 : ℕ) : ℂ) else 0) -
      (if ((p : ℕ) : ℤ) ∣ Δ then ((p : ℕ) : ℂ) else 0) :=
    eq_sub_of_add_eq (by rw [← hdiv, ← hfull]; exact hpart)
  rw [heq]
  by_cases h2 : (p ^ 2 : ℤ) ∣ Δ
  · have h2n : ((p ^ 2 : ℕ) : ℤ) ∣ Δ := by simpa using h2
    have h1 : (p : ℤ) ∣ Δ := dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) h2
    have h1n : ((p : ℕ) : ℤ) ∣ Δ := by simpa using h1
    rw [ite_eq_left h2n, ite_eq_left h1n, ite_eq_left h2]
    have hnat : p ^ 2 = p * (p - 1) + p := by zify [hp.pos]; ring
    push_cast [hnat]; ring
  · have h2n : ¬ (((p ^ 2 : ℕ) : ℤ) ∣ Δ) := by simpa using h2
    rw [ite_eq_right h2n, ite_eq_right h2]
    by_cases h1 : (p : ℤ) ∣ Δ
    · have h1n : ((p : ℕ) : ℤ) ∣ Δ := by simpa using h1
      rw [ite_eq_left h1n, ite_eq_left h1, zero_sub]
    · have h1n : ¬ (((p : ℕ) : ℤ) ∣ Δ) := by simpa using h1
      rw [ite_eq_right h1n, ite_eq_right h1, sub_self]

/-- Exact Ramanujan evaluation of a single lifted pair with phase shift `b - a = p - 1`
at level `n = 2 → 3`, expressed purely via congruences modulo `p^3` and `p^2`. -/
lemma shell_n2_lift_pair_ramanujan_sum {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (z₁ z₂ : ℕ) :
    (∑ m ∈ primModesPPow p 3,
        (starRingEnd ℂ (chiPPow p 3 m 2)) ^ 1 * (chiPPow p 3 m 2) ^ p *
          (chiPPow p 3 m ((p * z₁ + 1) % p ^ 3) *
            starRingEnd ℂ (chiPPow p 3 m ((p * z₂ + 1) % p ^ 3)))).re =
      (((p - 1 : ℕ) : ℝ) *
        (if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 3] then ((p * (p - 1) : ℕ) : ℝ)
         else if 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 2] then -((p : ℕ) : ℝ)
         else 0)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm1_pos : 0 < p - 1 := by omega
  set w₁ := (p * z₁ + 1) % p ^ 3
  set w₂ := (p * z₂ + 1) % p ^ 3
  have hz1_nd : ¬ (p ∣ p * z₁ + 1) := by
    simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z₁) hp le_rfl
  have hz2_nd : ¬ (p ∣ p * z₂ + 1) := by
    simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z₂) hp le_rfl
  have hw1_nd : ¬ (p ∣ w₁) := univP_ndvd_mod (by decide) hz1_nd
  have hw2_nd : ¬ (p ∣ w₂) := univP_ndvd_mod (by decide) hz2_nd
  obtain ⟨t₁, ht₁⟩ := sub_one_dvd_dlogPPow_p_mul_add_one hp hp_odd hord 2 z₁
  obtain ⟨t₂, ht₂⟩ := sub_one_dvd_dlogPPow_p_mul_add_one hp hp_odd hord 2 z₂
  set Δ : ℤ := 1 + (t₁ : ℤ) - (t₂ : ℤ)
  have hd2 : dlogPPow p 3 2 = 1 := by
    have hlt1 : 1 < (p - 1) * p ^ 2 := by nlinarith
    have h := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord (by decide : 1 ≤ 3)
      (univP_ndvd_two hp hp_odd) (by simp [Nat.ModEq] : 2 ^ 1 ≡ 2 [MOD p ^ 3])
    have hdlt := univP_dlogPPow_lt hp hp_odd hord (by decide : 1 ≤ 3) (univP_ndvd_two hp hp_odd)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hlt1] using h
  have hterm : ∀ m ∈ primModesPPow p 3,
      (starRingEnd ℂ (chiPPow p 3 m 2)) ^ 1 * (chiPPow p 3 m 2) ^ p *
        (chiPPow p 3 m w₁ * starRingEnd ℂ (chiPPow p 3 m w₂)) =
      eZ (p ^ 2) ((m : ℤ) * Δ) := fun m _ => by
    unfold chiPPow
    simp only [show 3 - 1 = 2 by decide, hd2, Nat.cast_one, mul_one, pow_one]
    have hpow_p : (eZ ((p - 1) * p ^ 2) (m : ℤ)) ^ p = eZ ((p - 1) * p ^ 2) ((p : ℤ) * m) := by
      have hgen : ∀ k : ℕ, (eZ ((p - 1) * p ^ 2) (m : ℤ)) ^ k =
          eZ ((p - 1) * p ^ 2) ((k : ℤ) * m) := fun k => by
        induction k with
        | zero => simp [eZ_zero]
        | succ k ih => rw [pow_succ, ih, ← eZ_add]; congr 1; push_cast; ring
      exact hgen p
    have hconj_m : starRingEnd ℂ (eZ ((p - 1) * p ^ 2) (m : ℤ)) =
        eZ ((p - 1) * p ^ 2) (-(m : ℤ)) := by
      have h1 := eZ_mul_conj ((p - 1) * p ^ 2) 0 (m : ℤ)
      rw [eZ_zero, one_mul, zero_sub] at h1; exact h1
    rw [hpow_p, hconj_m, eZ_mul_conj, ← eZ_add, ← eZ_add, ht₁, ht₂]
    have hexp : -(m : ℤ) + (p : ℤ) * m +
        ((m : ℤ) * (((p - 1) * t₁ : ℕ) : ℤ) - (m : ℤ) * (((p - 1) * t₂ : ℕ) : ℤ)) =
        ((p - 1 : ℕ) : ℤ) * ((m : ℤ) * Δ) := by
      dsimp only [Δ]; push_cast [Nat.cast_sub hp.pos]; ring
    rw [hexp, mul_comm (p - 1) (p ^ 2), eZ_div_mul (p ^ 2) (p - 1) hpm1_pos]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ m ∈ primModesPPow p 3, eZ (p ^ 2) ((m : ℤ) * Δ) =
      ((p - 1 : ℕ) : ℂ) * ∑ m₀ ∈ unitModPPow p 2, eZ (p ^ 2) ((m₀ : ℤ) * Δ) := by
    have hbij : ∑ m ∈ primModesPPow p 3, eZ (p ^ 2) ((m : ℤ) * Δ) =
        ∑ mk ∈ (unitModPPow p 2) ×ˢ (Finset.range (p - 1)),
          eZ (p ^ 2) (((mk.1 + mk.2 * p ^ 2 : ℕ) : ℤ) * Δ) := by
      symm
      refine Finset.sum_nbij (fun mk : ℕ × ℕ => mk.1 + mk.2 * p ^ 2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨m₀, k⟩ hmk
        simp only [Finset.mem_product, univP_mem_unitModPPow_iff hp, Finset.mem_range] at hmk
        rw [univP_mem_primModesPPow_iff, show 3 - 1 = 2 by decide]
        refine ⟨by dsimp only; have hm := Nat.mul_le_mul_right (p ^ 2) (Nat.succ_le_of_lt hmk.2)
                   rw [Nat.succ_mul] at hm; omega,
                fun hd => hmk.1.2 ((Nat.dvd_add_left
                  (dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) k)).mp hd)⟩
      · rintro ⟨m₁, k₁⟩ h1 ⟨m₂, k₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, univP_mem_unitModPPow_iff hp,
          Finset.mem_range] at h1 h2
        dsimp only at heq
        have hm : m₁ = m₂ := by
          have hmod := congrArg (· % p ^ 2) heq
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] at hmod
          exact hmod
        subst hm
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (Nat.add_left_cancel heq))
      · intro m hm
        rw [Finset.mem_coe, univP_mem_primModesPPow_iff, show 3 - 1 = 2 by decide] at hm
        refine ⟨(m % p ^ 2, m / p ^ 2), Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨(univP_mem_unitModPPow_iff hp).mpr
             ⟨Nat.mod_lt _ (pow_pos hp.pos 2), univP_ndvd_mod (by decide) hm.2⟩,
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm.1))⟩), ?_⟩
        dsimp only; linarith [Nat.div_add_mod m (p ^ 2), mul_comm (m / p ^ 2) (p ^ 2)]
    rw [hbij, Finset.sum_product]
    have hconst : ∀ m₀ ∈ unitModPPow p 2,
        ∑ k ∈ Finset.range (p - 1), eZ (p ^ 2) (((m₀ + k * p ^ 2 : ℕ) : ℤ) * Δ) =
        ((p - 1 : ℕ) : ℂ) * eZ (p ^ 2) ((m₀ : ℤ) * Δ) := fun m₀ _ => by
      have hc : ∀ k ∈ Finset.range (p - 1),
          eZ (p ^ 2) (((m₀ + k * p ^ 2 : ℕ) : ℤ) * Δ) = eZ (p ^ 2) ((m₀ : ℤ) * Δ) := fun k _ =>
        eZ_modEq (pow_pos hp.pos 2) (Int.modEq_iff_dvd.mpr ⟨-(k : ℤ) * Δ, by push_cast; ring⟩)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  rw [hsplit, ramanujan_sum_unitModPPow_two hp Δ]
  have hdvd_iff : ∀ M : ℕ, 1 ≤ M → M ≤ 3 →
      ((p ^ (M - 1) : ℤ) ∣ Δ ↔ 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ M]) := by
    intro M hM1 hM3
    have hmul_nd : ¬ (p ∣ 2 ^ (p - 1) * (p * z₁ + 1)) :=
      univP_ndvd_mul hp (fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h)) hz1_nd
    have h1_lift : dlogPPow p M w₁ ≡ dlogPPow p 3 w₁ [MOD (p - 1) * p ^ (M - 1)] :=
      univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 hw1_nd
        ((univP_two_pow_dlogPPow hp hp_odd hord (by decide : 1 ≤ 3) hw1_nd).of_dvd
          (Nat.pow_dvd_pow p hM3))
    have h2_lift : dlogPPow p M w₂ ≡ dlogPPow p 3 w₂ [MOD (p - 1) * p ^ (M - 1)] :=
      univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 hw2_nd
        ((univP_two_pow_dlogPPow hp hp_odd hord (by decide : 1 ≤ 3) hw2_nd).of_dvd
          (Nat.pow_dvd_pow p hM3))
    have hLHS_mod : dlogPPow p M (2 ^ (p - 1) * (p * z₁ + 1)) ≡
        (p - 1) + (p - 1) * t₁ [MOD (p - 1) * p ^ (M - 1)] := by
      have h2a := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1
        (fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h))
        (rfl : 2 ^ (p - 1) ≡ 2 ^ (p - 1) [MOD p ^ M])
      have hmul := univP_dlogPPow_mul (w₁ := 2 ^ (p - 1)) (w₂ := p * z₁ + 1) hp hp_odd hord hM1
        (fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h)) hz1_nd
      have hw1_m : dlogPPow p M (p * z₁ + 1) = dlogPPow p M w₁ :=
        univP_dlogPPow_mod_eq hp hp_odd hord hM1 hz1_nd
          ((Nat.mod_modEq _ _).symm.of_dvd (Nat.pow_dvd_pow p hM3))
      have hcomb := hmul.trans (h2a.add (hw1_m ▸ h1_lift))
      rwa [ht₁] at hcomb
    have hRHS_mod : dlogPPow p M (p * z₂ + 1) ≡
        (p - 1) * t₂ [MOD (p - 1) * p ^ (M - 1)] := by
      have hw2_m : dlogPPow p M (p * z₂ + 1) = dlogPPow p M w₂ :=
        univP_dlogPPow_mod_eq hp hp_odd hord hM1 hz2_nd
          ((Nat.mod_modEq _ _).symm.of_dvd (Nat.pow_dvd_pow p hM3))
      rw [hw2_m, ← ht₂]; exact h2_lift
    have hcong_dlog : ((p ^ (M - 1) : ℤ) ∣ Δ) ↔
        dlogPPow p M (2 ^ (p - 1) * (p * z₁ + 1)) = dlogPPow p M (p * z₂ + 1) := by
      set Q : ℕ := (p - 1) * p ^ (M - 1)
      have hL : (dlogPPow p M (2 ^ (p - 1) * (p * z₁ + 1)) : ℤ) ≡
          ((p - 1 + (p - 1) * t₁ : ℕ) : ℤ) [ZMOD (Q : ℤ)] :=
        Int.natCast_modEq_iff.mpr hLHS_mod
      have hR : (dlogPPow p M (p * z₂ + 1) : ℤ) ≡
          (((p - 1) * t₂ : ℕ) : ℤ) [ZMOD (Q : ℤ)] :=
        Int.natCast_modEq_iff.mpr hRHS_mod
      have hltL := univP_dlogPPow_lt hp hp_odd hord hM1 hmul_nd
      have hltR := univP_dlogPPow_lt hp hp_odd hord hM1 hz2_nd
      have hmid : (((p - 1 + (p - 1) * t₁ : ℕ) : ℤ) ≡ (((p - 1) * t₂ : ℕ) : ℤ) [ZMOD (Q : ℤ)]) ↔
          (p ^ (M - 1) : ℤ) ∣ Δ := by
        rw [Int.modEq_iff_dvd]
        have hdiff : (((p - 1) * t₂ : ℕ) : ℤ) - ((p - 1 + (p - 1) * t₁ : ℕ) : ℤ) =
            -((p - 1 : ℤ) * Δ) := by dsimp only [Δ]; push_cast [Nat.cast_sub hp.pos]; ring
        have hQ : (Q : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (M - 1) := by
          dsimp only [Q]; push_cast [Nat.cast_sub hp.pos]; ring
        rw [hdiff, dvd_neg, hQ]
        have hne : (p - 1 : ℤ) ≠ 0 := by omega
        exact ⟨fun ⟨k, hk⟩ => ⟨k, mul_left_cancel₀ hne (by linarith)⟩,
               fun ⟨k, hk⟩ => ⟨k, by rw [hk]; ring⟩⟩
      rw [← hmid]
      constructor
      · intro h
        have hnat : dlogPPow p M (2 ^ (p - 1) * (p * z₁ + 1)) ≡
            dlogPPow p M (p * z₂ + 1) [MOD Q] := Int.natCast_modEq_iff.mp (hL.trans (h.trans hR.symm))
        change dlogPPow p M (2 ^ (p - 1) * (p * z₁ + 1)) % Q =
          dlogPPow p M (p * z₂ + 1) % Q at hnat
        have hltL' : dlogPPow p M (2 ^ (p - 1) * (p * z₁ + 1)) < Q := hltL
        have hltR' : dlogPPow p M (p * z₂ + 1) < Q := hltR
        rwa [Nat.mod_eq_of_lt hltL', Nat.mod_eq_of_lt hltR'] at hnat
      · intro h; exact hL.symm.trans (by rw [h]; exact hR)
    rw [hcong_dlog]
    exact ⟨fun h => (univP_two_pow_dlogPPow hp hp_odd hord hM1 hmul_nd).symm.trans
             (h ▸ univP_two_pow_dlogPPow hp hp_odd hord hM1 hz2_nd),
           fun h => univP_dlogPPow_mod_eq hp hp_odd hord hM1 hmul_nd h⟩
  have hiff2 : (p ^ 2 : ℤ) ∣ Δ ↔ 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 3] := by
    simpa using hdvd_iff 3 (by decide) le_rfl
  have hiff1 : (p : ℤ) ∣ Δ ↔ 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 2] := by
    simpa using hdvd_iff 2 (by decide) (by decide)
  by_cases h2 : 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 3]
  · rw [ite_eq_left (hiff2.mpr h2), ite_eq_left h2]
    norm_cast
  · rw [ite_eq_right (mt hiff2.mp h2), ite_eq_right h2]
    by_cases h1 : 2 ^ (p - 1) * (p * z₁ + 1) ≡ p * z₂ + 1 [MOD p ^ 2]
    · rw [ite_eq_left (hiff1.mpr h1), ite_eq_left h1]
      norm_cast
    · rw [ite_eq_right (mt hiff1.mp h1), ite_eq_right h1, mul_zero, Complex.zero_re, mul_zero]

/-! ## Section 3: Pairwise Cauchy-Schwarz and Period-Block Upper Bounds -/

/-- **Pairwise Cauchy-Schwarz Bound on `|shellPrimL2SqSameCosetCross|` (`n ≥ 2`).** -/
theorem abs_shellPrimL2SqSameCosetCross_le_pairwise {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 2 ≤ n) :
    |shellPrimL2SqSameCosetCross p c n s| ≤
      ∑ ab ∈ sameCosetCrossPairs p n s,
        shellStepWeight n s ab.1 * shellStepWeight n s ab.2 * (p : ℝ) *
          Real.sqrt (shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2)) := by
  unfold shellPrimL2SqSameCosetCross
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ab _ => ?_)
  have hw1 : 0 ≤ shellStepWeight n s ab.1 := shellStepWeight_nonneg n s ab.1
  have hw2 : 0 ≤ shellStepWeight n s ab.2 := shellStepWeight_nonneg n s ab.2
  rw [abs_mul, abs_of_nonneg (mul_nonneg hw1 hw2)]
  have h1 : |(shellCrossModeSum p n s ab.1 ab.2).re| ≤ ‖shellCrossModeSum p n s ab.1 ab.2‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖shellCrossModeSum p n s ab.1 ab.2‖ ≤
      ∑ m ∈ primModesPPow p (n + 1),
        ‖shellLiftFourierP p n (s - ab.1) m‖ * ‖shellLiftFourierP p n (s - ab.2) m‖ := by
    unfold shellCrossModeSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    simp only [norm_mul, norm_pow, Complex.norm_conj, univP_norm_chiPPow, one_pow, one_mul, le_refl]
  have hsq : (∑ m ∈ primModesPPow p (n + 1),
        ‖shellLiftFourierP p n (s - ab.1) m‖ * ‖shellLiftFourierP p n (s - ab.2) m‖) ^ 2 ≤
      (∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - ab.1) m‖ ^ 2) *
      (∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - ab.2) m‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hl1 := shellPrimL2Sq_lift_eq_p_mul hp hp_odd hord hn (s_prev := s - ab.1)
  have hl2 := shellPrimL2Sq_lift_eq_p_mul hp hp_odd hord hn (s_prev := s - ab.2)
  have hc1 := (shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (n := n) (s := s - ab.1) (by omega)).1
  have hc2 := (shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (n := n) (s := s - ab.2) (by omega)).1
  rw [hl1, hl2, ← hc1, ← hc2] at hsq
  have hnn : 0 ≤ shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hprod_eq : (p : ℝ) * shellPrimL2Sq p c n (s - ab.1) *
        ((p : ℝ) * shellPrimL2Sq p c n (s - ab.2)) =
      ((p : ℝ) * Real.sqrt (shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn]; ring
  rw [hprod_eq] at hsq
  have h3 : ∑ m ∈ primModesPPow p (n + 1),
      ‖shellLiftFourierP p n (s - ab.1) m‖ * ‖shellLiftFourierP p n (s - ab.2) m‖ ≤
      (p : ℝ) * Real.sqrt (shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2)) := by
    have : 0 ≤ ∑ m ∈ primModesPPow p (n + 1),
        ‖shellLiftFourierP p n (s - ab.1) m‖ * ‖shellLiftFourierP p n (s - ab.2) m‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith [show 0 ≤ (p : ℝ) * Real.sqrt (shellPrimL2Sq p c n (s - ab.1) *
      shellPrimL2Sq p c n (s - ab.2)) by positivity]
  have hcs := h1.trans (h2.trans h3)
  calc shellStepWeight n s ab.1 * shellStepWeight n s ab.2 *
        |(shellCrossModeSum p n s ab.1 ab.2).re|
      ≤ shellStepWeight n s ab.1 * shellStepWeight n s ab.2 *
          ((p : ℝ) * Real.sqrt (shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2))) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg hw1 hw2)
    _ = shellStepWeight n s ab.1 * shellStepWeight n s ab.2 * (p : ℝ) *
          Real.sqrt (shellPrimL2Sq p c n (s - ab.1) * shellPrimL2Sq p c n (s - ab.2)) := by ring

private lemma card_residue_class_in_Icc_le (M L r : ℕ) (_hM : 0 < M) (hL : 1 ≤ L) (_hr : r < M) :
    ((Finset.Icc 1 L).filter (fun a => (a - 1) % M = r)).card ≤ (L - 1) / M + 1 := by
  have hsub : (Finset.Icc 1 L).filter (fun a => (a - 1) % M = r) ⊆
      (Finset.range ((L - 1) / M + 1)).image (fun k => k * M + r + 1) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨(a - 1) / M, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), ?_⟩
    have hdiv := Nat.div_add_mod (a - 1) M; rw [ha.2] at hdiv
    have : (a - 1) / M * M + r = a - 1 := by linarith [mul_comm ((a - 1) / M) M]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- **Residue-Class Period-Block Cauchy-Schwarz Bound:** for every Artin-primitive odd prime `p`,
every `p ∤ c`, every `n ≥ 1`, and every `s ≥ n + 1`:
`shellPrimL2Sq p c (n + 1) s ≤ ((s - n - 1) / (p - 1) + 1) * shellDiagPrimL2Sq p n s`. -/
theorem shellPrimL2Sq_le_period_block_mul_diag {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) :
    shellPrimL2Sq p c (n + 1) s ≤
      (((s - n - 1) / (p - 1) + 1 : ℕ) : ℝ) * shellDiagPrimL2Sq p n s := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm1_pos : 0 < p - 1 := by omega
  set B : ℕ := (s - n - 1) / (p - 1) + 1
  set S : ℕ → Finset ℕ := fun r => (Finset.Icc 1 (s - n)).filter (fun a => (a - 1) % (p - 1) = r)
  set G : ℕ → ℕ → ℂ := fun r m =>
    ∑ a ∈ S r, (shellStepWeight n s a : ℂ) *
      (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a * shellLiftFourierP p n (s - a) m
  have hsplit_F : ∀ m : ℕ, shellFourierP p 1 (n + 1) s m = ∑ r ∈ Finset.range (p - 1), G r m := by
    intro m; rw [shellFourierP_step_factorisation hp hp_odd hord hn hns m]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hpm1_pos)) _).symm
  have horth : shellPrimL2Sq p 1 (n + 1) s =
      ∑ r ∈ Finset.range (p - 1), ∑ m ∈ primModesPPow p (n + 1), ‖G r m‖ ^ 2 := by
    have hcomplex : ((shellPrimL2Sq p 1 (n + 1) s : ℝ) : ℂ) =
        ((∑ r ∈ Finset.range (p - 1), ∑ m ∈ primModesPPow p (n + 1), ‖G r m‖ ^ 2 : ℝ) : ℂ) := by
      unfold shellPrimL2Sq; rw [Complex.ofReal_sum, Complex.ofReal_sum]
      have h1 : ∀ m ∈ primModesPPow p (n + 1),
          ((‖shellFourierP p 1 (n + 1) s m‖ ^ 2 : ℝ) : ℂ) =
            ∑ r₁ ∈ Finset.range (p - 1), ∑ r₂ ∈ Finset.range (p - 1),
              G r₁ m * starRingEnd ℂ (G r₂ m) := fun m _ => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hsplit_F m, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum ..
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single r₁]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · intro r₂ _ hne
        have hexp : ∀ m ∈ primModesPPow p (n + 1), G r₁ m * starRingEnd ℂ (G r₂ m) =
            ∑ a ∈ S r₁, ∑ b ∈ S r₂,
              ((shellStepWeight n s a * shellStepWeight n s b : ℝ) : ℂ) *
                ((starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
                  (chiPPow p (n + 1) m 2) ^ b *
                  (shellLiftFourierP p n (s - a) m *
                    starRingEnd ℂ (shellLiftFourierP p n (s - b) m))) := fun m _ => by
          dsimp only [G]; rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply,
            Complex.ofReal_mul]; ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b hb => ?_
        have ha_mod : (a - 1) % (p - 1) = r₁ := (Finset.mem_filter.mp ha).2
        have hb_mod : (b - 1) % (p - 1) = r₂ := (Finset.mem_filter.mp hb).2
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have hndvd : ¬ ((p - 1 : ℤ) ∣ (b : ℤ) - a) := fun hd => by
          have hmod_eq : (b - 1 : ℤ) ≡ (a - 1 : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] :=
            Int.modEq_iff_dvd.mpr (by
              have : (a - 1 : ℤ) - (b - 1 : ℤ) = -((b : ℤ) - a) := by ring
              rw [this, dvd_neg, Nat.cast_sub hp.pos, Nat.cast_one]; exact hd)
          have hnat : b - 1 ≡ a - 1 [MOD p - 1] := Int.natCast_modEq_iff.mp (by
            simpa [Nat.cast_sub ha1, Nat.cast_sub hb1] using hmod_eq)
          change (b - 1) % (p - 1) = (a - 1) % (p - 1) at hnat
          rw [ha_mod, hb_mod] at hnat; exact hne hnat
        rw [← Finset.mul_sum,
          shellPrimL2Sq_coset_orthog_cross_zero hp hp_odd hord hn (s := s) hndvd, mul_zero]
      · intro hna; exact absurd hr₁ hna
    exact Complex.ofReal_injective hcomplex
  rw [(shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (by omega)).1, horth]
  have hblk : ∀ r ∈ Finset.range (p - 1),
      ∑ m ∈ primModesPPow p (n + 1), ‖G r m‖ ^ 2 ≤
        (B : ℝ) * ∑ a ∈ S r, (shellStepWeight n s a) ^ 2 *
          ∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - a) m‖ ^ 2 := by
    intro r hr
    have hcard_le : ((S r).card : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast card_residue_class_in_Icc_le (p - 1) (s - n) r hpm1_pos (by omega)
        (Finset.mem_range.mp hr)
    have hpt : ∀ m ∈ primModesPPow p (n + 1),
        ‖G r m‖ ^ 2 ≤ (B : ℝ) * ∑ a ∈ S r,
          (shellStepWeight n s a) ^ 2 * ‖shellLiftFourierP p n (s - a) m‖ ^ 2 := fun m _ => by
      have htri : ‖G r m‖ ≤
          ∑ a ∈ S r, shellStepWeight n s a * ‖shellLiftFourierP p n (s - a) m‖ := by
        dsimp only [G]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (shellStepWeight_nonneg n s a), univP_norm_chiPPow, one_pow,
          mul_one, le_refl]
      have hcs : (∑ a ∈ S r, shellStepWeight n s a * ‖shellLiftFourierP p n (s - a) m‖) ^ 2 ≤
          ((S r).card : ℝ) * ∑ a ∈ S r,
            (shellStepWeight n s a * ‖shellLiftFourierP p n (s - a) m‖) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (S r) (fun _ => (1 : ℝ))
          (fun a => shellStepWeight n s a * ‖shellLiftFourierP p n (s - a) m‖)
        simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
      have hsq_nn : 0 ≤ ∑ a ∈ S r, (shellStepWeight n s a) ^ 2 * ‖shellLiftFourierP p n (s - a) m‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc ‖G r m‖ ^ 2
          ≤ (∑ a ∈ S r, shellStepWeight n s a * ‖shellLiftFourierP p n (s - a) m‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ ((S r).card : ℝ) * ∑ a ∈ S r,
              (shellStepWeight n s a) ^ 2 * ‖shellLiftFourierP p n (s - a) m‖ ^ 2 := by
            simpa only [mul_pow] using hcs
        _ ≤ (B : ℝ) * ∑ a ∈ S r,
              (shellStepWeight n s a) ^ 2 * ‖shellLiftFourierP p n (s - a) m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le hsq_nn
    calc ∑ m ∈ primModesPPow p (n + 1), ‖G r m‖ ^ 2
        ≤ ∑ m ∈ primModesPPow p (n + 1), (B : ℝ) *
            ∑ a ∈ S r, (shellStepWeight n s a) ^ 2 * ‖shellLiftFourierP p n (s - a) m‖ ^ 2 :=
          Finset.sum_le_sum hpt
      _ = (B : ℝ) * ∑ a ∈ S r, (shellStepWeight n s a) ^ 2 *
            ∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - a) m‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  calc ∑ r ∈ Finset.range (p - 1), ∑ m ∈ primModesPPow p (n + 1), ‖G r m‖ ^ 2
      ≤ ∑ r ∈ Finset.range (p - 1), (B : ℝ) *
          ∑ a ∈ S r, (shellStepWeight n s a) ^ 2 *
            ∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - a) m‖ ^ 2 :=
        Finset.sum_le_sum hblk
    _ = (B : ℝ) * shellDiagPrimL2Sq p n s := by
        rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_fiberwise_of_maps_to
          (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hpm1_pos)) _

/-- Corollary: `shellPrimL2SqSameCosetCross p c n s ≤ ((s - n - 1) / (p - 1)) * shellDiagPrimL2Sq p n s`. -/
theorem shellPrimL2SqSameCosetCross_le_period_block_mul_diag {p : ℕ} (hp : p.Prime)
    (hp_odd : p % 2 = 1) (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) :
    shellPrimL2SqSameCosetCross p c n s ≤
      (((s - n - 1) / (p - 1) : ℕ) : ℝ) * shellDiagPrimL2Sq p n s := by
  have hdecomp := shellPrimL2Sq_eq_diag_add_same_coset_cross hp hp_odd hord hc hn hns
  have hblk := shellPrimL2Sq_le_period_block_mul_diag hp hp_odd hord hc hn hns
  have hdiag : shellPrimL2SqDiag p c (n + 1) s = shellDiagPrimL2Sq p n s := by
    simp [shellPrimL2SqDiag]
  rw [hdiag] at hdecomp; push_cast at hblk; linarith

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellCrossTermBase.lean | Approved | 2027-01-01 -/
