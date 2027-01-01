/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellN2AntiClusterBase
import Mathlib.Tactic

/-!
# All-`n` Fixed-Total Shell Coset-Orthogonal Fourier Recursion Base (`SB #763`, File 3)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of the exact all-`n` last-step Fourier
recursion on fixed-total Syracuse shells `U_{p, c, n, s}` for every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`) and every integer `c` with `p ∤ c`:

1. **Exact step Fourier factorisation (`shellFourierP_step_factorisation`):** expresses
   `shellFourierP p 1 (n + 1) s m` as a probability-weighted sum of phase-twisted lifted
   transforms `shellLiftFourierP p n (s - a) m` with hockey-stick step weights
   `shellStepWeight n s a = choose(s - a - 1, n - 1) / choose(s - 1, n)`.
2. **Coset-period invariance (`shellLiftFourierP_mod_pow_invariance`):** since `(p - 1)` divides
   `dlogPPow p (n + 1) (p * z + 1)`, `shellLiftFourierP` is invariant under shifts
   `m ↦ m + k * p^n` across the `(p - 1)` cosets inside `primModesPPow p (n + 1)`.
3. **Exact coset-orthogonal cross-term vanishing (`shellPrimL2Sq_coset_orthog_cross_zero`):**
   whenever `¬ ((p - 1 : ℤ) ∣ (b : ℤ) - a)`, the `(a, b)` cross-term summed over
   `primModesPPow p (n + 1)` vanishes identically.
4. **Exact lift-energy scaling (`shellPrimL2Sq_lift_eq_p_mul`):** for every `n ≥ 2` and `s_prev`,
   `∑_{m ∈ primModesPPow p (n + 1)} ‖shellLiftFourierP p n s_prev m‖^2 = p * shellPrimL2Sq p 1 n s_prev`.
5. **Exact diagonal Poisson-ratio convex average with `p`-cancellation
   (`shellPrimL2Sq_diag_poisson_ratio_convex_avg`):** dividing the `a = b` diagonal energy
   `shellDiagPrimL2Sq p n s` by `shellRandPrimL2Sq p (n + 1) s` cancels `p` identically and yields
   the exact convex combination
   `∑_{a = 1}^{s - n} shellStepWeight n s a * (shellPrimL2Sq p c n (s - a) / shellRandPrimL2Sq p n (s - a))`.
6. **Exact short-excess cross-term vanishing and all-`n` Poisson identity
   (`shellPrimL2Sq_eq_diag_of_excess_lt`, `shellPrimL2Sq_eq_rand_of_excess_lt`):** whenever
   `s - (n + 1) < p - 1`, all off-diagonal terms vanish and `shellPrimL2Sq = shellDiagPrimL2Sq`;
   by induction from `n = 2`, `shellPrimL2Sq p c n s = shellRandPrimL2Sq p n s` holds identically
   for every `n ≥ 2` and every `n ≤ s < n + p - 1`.

Honest scope note: for `s - (n + 1) ≥ p - 1`, same-coset cross-terms `(p - 1) ∣ (b - a)` can be
nonzero (and empirically positive at small `(p, n, s)` such as `(5, 4, 11)`). Accordingly, this
module proves exact diagonal contraction and exact short-excess equality, without claiming an
unproved general `n ≥ 3` bound `R_rand ≤ 1`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Step Weights, Lifted Fourier Transform, and Exact Factorisation -/

/-- Exact hockey-stick step probability weight `choose(s - a - 1, n - 1) / choose(s - 1, n)`. -/
noncomputable def shellStepWeight (n s a : ℕ) : ℝ :=
  (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ)

/-- Lifted `(n + 1)`-level Fourier transform of the `n`-step shell `U_{p, 1, n, s_prev}` under
`z ↦ (p * z + 1) mod p^(n + 1)`. -/
noncomputable def shellLiftFourierP (p n s_prev m : ℕ) : ℂ :=
  ∑ z ∈ unitModPPow p n,
    (shellProbP p 1 n s_prev z : ℂ) * chiPPow p (n + 1) m ((p * z + 1) % p ^ (n + 1))

/-- Diagonal (`a = b`) top-conductor primitive `L²` contribution in the `(n + 1)`-step recursion. -/
noncomputable def shellDiagPrimL2Sq (p n s : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (s - n),
    (shellStepWeight n s a) ^ 2 *
      ∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - a) m‖ ^ 2

lemma shellStepWeight_nonneg (n s a : ℕ) : 0 ≤ shellStepWeight n s a := by
  unfold shellStepWeight; positivity

lemma sum_shellStepWeight_eq_one {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) :
    ∑ a ∈ Finset.Icc 1 (s - n), shellStepWeight n s a = 1 := by
  unfold shellStepWeight
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hhs := hockey_stick_choose (n + 1) s (by omega) hns
  have hsub1 : s - (n + 1) + 1 = s - n := by omega
  have hsub2 : n + 1 - 2 = n - 1 := by omega
  have hsub3 : n + 1 - 1 = n := by omega
  rw [hsub1, hsub2, hsub3] at hhs
  rw [hhs]
  have hpos : (0 : ℝ) < (Nat.choose (s - 1) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ s - 1)
  exact div_self hpos.ne'

private lemma chiPPow_two_pow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {M : ℕ} (hM : 1 ≤ M) (m a : ℕ) :
    chiPPow p M m (2 ^ a) = (chiPPow p M m 2) ^ a := by
  induction a with
  | zero =>
    have h1 : dlogPPow p M 1 = 0 := by
      have h := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM
        (fun hd => hp.not_dvd_one hd) (by simp [Nat.ModEq] : 2 ^ 0 ≡ 1 [MOD p ^ M])
      have hlt := univP_dlogPPow_lt hp hp_odd hord hM (fun hd => hp.not_dvd_one hd)
      have hpos : 0 < (p - 1) * p ^ (M - 1) :=
        Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hpos] using h
    simp [chiPPow, h1, eZ_zero]
  | succ a ih =>
    rw [pow_succ, univP_chiPPow_mul hp hp_odd hord hM
      (fun hd => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow hd)) (univP_ndvd_two hp hp_odd),
      ih, pow_succ]

private lemma dlogPPow_two_eq_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {M : ℕ} (hM : 1 ≤ M) :
    dlogPPow p M 2 = 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt1 : 1 < (p - 1) * p ^ (M - 1) := by
    have h1 : 1 ≤ p ^ (M - 1) := Nat.one_le_pow _ _ hp.pos
    have h2 : 2 ≤ p - 1 := by omega
    nlinarith
  have h := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM (univP_ndvd_two hp hp_odd)
    (by simp [Nat.ModEq] : 2 ^ 1 ≡ 2 [MOD p ^ M])
  have hdlt := univP_dlogPPow_lt hp hp_odd hord hM (univP_ndvd_two hp hp_odd)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hlt1] using h

private lemma chiPPow_shellAffineStepNat_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (m a z : ℕ) :
    chiPPow p (n + 1) m (shellAffineStepNat p 1 (n + 1) a z) =
      (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
        chiPPow p (n + 1) m ((p * z + 1) % p ^ (n + 1)) := by
  have h1_ndvd : ¬ ((p : ℤ) ∣ 1) :=
    fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))
  have hstep_nd : ¬ (p ∣ shellAffineStepNat p 1 (n + 1) a z) :=
    ((univP_mem_unitModPPow_iff hp).mp
      (shellAffineStepNat_mem_unitModPPow hp hp_odd h1_ndvd (Nat.succ_pos n) a z)).2
  have h2a_nd : ¬ (p ∣ 2 ^ a) := fun hd => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow hd)
  have hcong : 2 ^ a * shellAffineStepNat p 1 (n + 1) a z ≡
      (p * z + 1) % p ^ (n + 1) [MOD p ^ (n + 1)] := by
    have hz := two_pow_mul_shellAffineStepNat_modEq hp hp_odd 1 (n + 1) a z
    have hnat : 2 ^ a * shellAffineStepNat p 1 (n + 1) a z ≡ p * z + 1 [MOD p ^ (n + 1)] :=
      Int.natCast_modEq_iff.mp (by simpa using hz)
    exact hnat.trans (Nat.mod_modEq _ _).symm
  have hmul : (chiPPow p (n + 1) m 2) ^ a *
      chiPPow p (n + 1) m (shellAffineStepNat p 1 (n + 1) a z) =
      chiPPow p (n + 1) m ((p * z + 1) % p ^ (n + 1)) := by
    rw [← chiPPow_two_pow hp hp_odd hord (Nat.succ_pos n) m a,
      ← univP_chiPPow_mul hp hp_odd hord (Nat.succ_pos n) h2a_nd hstep_nd]
    exact univP_chiPPow_mod_eq hp hp_odd hord (Nat.succ_pos n)
      (univP_ndvd_mul hp h2a_nd hstep_nd) hcong
  have hunit : (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a * (chiPPow p (n + 1) m 2) ^ a = 1 := by
    rw [← mul_pow, mul_comm, univP_chiPPow_mul_conj, one_pow]
  calc chiPPow p (n + 1) m (shellAffineStepNat p 1 (n + 1) a z)
      = 1 * chiPPow p (n + 1) m (shellAffineStepNat p 1 (n + 1) a z) := (one_mul _).symm
    _ = ((starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a * (chiPPow p (n + 1) m 2) ^ a) *
          chiPPow p (n + 1) m (shellAffineStepNat p 1 (n + 1) a z) := by rw [hunit]
    _ = (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
          ((chiPPow p (n + 1) m 2) ^ a *
            chiPPow p (n + 1) m (shellAffineStepNat p 1 (n + 1) a z)) := by ring
    _ = (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
          chiPPow p (n + 1) m ((p * z + 1) % p ^ (n + 1)) := by rw [hmul]

/-- **Exact All-`n` Last-Step Fourier Factorisation:** for every Artin-primitive odd prime `p`,
every `n ≥ 1`, every `s ≥ n + 1`, and every mode `m`,
`Û_{p, 1, n + 1, s}(m) = ∑_{a=1}^{s-n} w_{n, s}(a) * conj(χ_m(2))^a * shellLiftFourierP p n (s - a) m`. -/
theorem shellFourierP_step_factorisation {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) (m : ℕ) :
    shellFourierP p 1 (n + 1) s m =
      ∑ a ∈ Finset.Icc 1 (s - n),
        (shellStepWeight n s a : ℂ) *
          (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
          shellLiftFourierP p n (s - a) m := by
  have h1_ndvd : ¬ ((p : ℤ) ∣ 1) :=
    fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))
  have hcard_top : (posComps (n + 1) s).card = Nat.choose (s - 1) n := by
    simpa using card_posComps_eq_choose (n + 1) s (by omega) hns
  unfold shellFourierP shellProbP
  have hrewrite : ∀ r ∈ unitModPPow p (n + 1),
      (((shellCountP p 1 (n + 1) s r : ℝ) / ((posComps (n + 1) s).card : ℝ) : ℝ) : ℂ) *
        chiPPow p (n + 1) m r =
      ∑ a ∈ Finset.Icc 1 (s - n),
        ∑ z ∈ unitModPPow p n,
          if shellAffineStepNat p 1 (n + 1) a z = r then
            (((shellCountP p 1 n (s - a) z : ℝ) / (Nat.choose (s - 1) n : ℝ) : ℝ) : ℂ) *
              chiPPow p (n + 1) m r
          else 0 := fun r _ => by
    rw [hcard_top, shellCountP_step_recurrence hp hp_odd h1_ndvd hn hns r]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_mem := Finset.mem_Icc.mp ha
  have hcard_prev : (posComps n (s - a)).card = Nat.choose (s - a - 1) (n - 1) :=
    card_posComps_eq_choose n (s - a) hn (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose (s - a - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - a - 1)
  rw [Finset.sum_comm]
  unfold shellLiftFourierP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmem := shellAffineStepNat_mem_unitModPPow hp hp_odd h1_ndvd (Nat.succ_pos n) a z
  rw [Finset.sum_ite_eq _ (shellAffineStepNat p 1 (n + 1) a z)]
  simp only [hmem, ↓reduceIte]
  rw [chiPPow_shellAffineStepNat_one hp hp_odd hord m a z]
  have hratio : ((shellCountP p 1 n (s - a) z : ℝ) / (Nat.choose (s - 1) n : ℝ)) =
      shellStepWeight n s a * shellProbP p 1 n (s - a) z := by
    unfold shellStepWeight shellProbP
    rw [hcard_prev]
    field_simp [hch_pos.ne']
  rw [hratio, Complex.ofReal_mul]
  ring

/-! ## Section 2: Coset-Period Invariance and Exact Coset-Orthogonal Cross-Term Vanishing -/

/-- `(p - 1)` divides `dlogPPow p (n + 1) ((p * z + 1) % p^(n + 1))` for every `z`. -/
lemma sub_one_dvd_dlogPPow_p_mul_add_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (n z : ℕ) :
    p - 1 ∣ dlogPPow p (n + 1) ((p * z + 1) % p ^ (n + 1)) := by
  have hnd : ¬ (p ∣ (p * z + 1) % p ^ (n + 1)) :=
    univP_ndvd_mod (Nat.succ_pos n) (by simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z) hp le_rfl)
  have hpow := univP_two_pow_dlogPPow hp hp_odd hord (Nat.succ_pos n) hnd
  have hmodp : 2 ^ dlogPPow p (n + 1) ((p * z + 1) % p ^ (n + 1)) ≡ 1 [MOD p] := by
    have h1 := hpow.of_dvd (dvd_pow_self p (Nat.succ_ne_zero n))
    have h2 : (p * z + 1) % p ^ (n + 1) ≡ p * z + 1 [MOD p] :=
      (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p (Nat.succ_ne_zero n))
    have h3 : p * z + 1 ≡ 1 [MOD p] := by
      simp [Nat.ModEq]
    exact h1.trans (h2.trans h3)
  have hord1 := (order_two_mod_p_pow hp hp_odd hord 1 le_rfl
    (dlogPPow p (n + 1) ((p * z + 1) % p ^ (n + 1)))).mp (by simpa using hmodp)
  simpa using hord1

/-- **Coset-Period Invariance:** shifting mode `m ↦ m + k * p^n` leaves
`shellLiftFourierP p n s_prev m` strictly unchanged for every `k : ℕ`. -/
theorem shellLiftFourierP_mod_pow_invariance {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (n s_prev m k : ℕ) :
    shellLiftFourierP p n s_prev (m + k * p ^ n) = shellLiftFourierP p n s_prev m := by
  unfold shellLiftFourierP
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  obtain ⟨d, hd⟩ := sub_one_dvd_dlogPPow_p_mul_add_one hp hp_odd hord n z
  have hq_pos : 0 < (p - 1) * p ^ n := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos n)
  unfold chiPPow
  simp only [Nat.add_sub_cancel]
  refine eZ_modEq hq_pos ?_
  rw [hd]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k : ℤ) * (d : ℤ), ?_⟩
  push_cast
  ring

private lemma primModesPPow_succ_bijection {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Set.BijOn (fun mk : ℕ × ℕ => mk.1 + mk.2 * p ^ n)
      (((unitModPPow p n) ×ˢ (Finset.range (p - 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      (primModesPPow p (n + 1) : Set ℕ) := by
  have hmaps : Set.MapsTo (fun mk : ℕ × ℕ => mk.1 + mk.2 * p ^ n)
      (((unitModPPow p n) ×ˢ (Finset.range (p - 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      (primModesPPow p (n + 1) : Set ℕ) := by
    rintro ⟨m₀, k⟩ hmk
    simp only [Finset.mem_coe, Finset.mem_product, univP_mem_unitModPPow_iff hp,
      Finset.mem_range] at hmk
    rw [Finset.mem_coe, univP_mem_primModesPPow_iff, Nat.add_sub_cancel]
    dsimp only
    refine ⟨?_, fun hd => hmk.1.2 ?_⟩
    · have hk_le : k + 1 ≤ p - 1 := Nat.succ_le_of_lt hmk.2
      have hmul := Nat.mul_le_mul_right (p ^ n) hk_le
      rw [add_mul, one_mul] at hmul
      omega
    · exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k)).mp hd
  have hinj : Set.InjOn (fun mk : ℕ × ℕ => mk.1 + mk.2 * p ^ n)
      (((unitModPPow p n) ×ˢ (Finset.range (p - 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨m₁, k₁⟩ h1 ⟨m₂, k₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, univP_mem_unitModPPow_iff hp,
      Finset.mem_range] at h1 h2
    dsimp only at heq
    have hm : m₁ = m₂ := by
      have hmod := congrArg (· % p ^ n) heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] at hmod
      exact hmod
    subst hm
    have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos n) (Nat.add_left_cancel heq)
    subst hk; rfl
  have hcard : (primModesPPow p (n + 1)).card ≤ ((unitModPPow p n) ×ˢ (Finset.range (p - 1))).card := by
    rw [Finset.card_product, Finset.card_range, card_unitModPPow p n hp hn,
      card_primModesPPow p (n + 1) hp (by omega)]
    rw [show n + 1 - 2 = n - 1 by omega]; ring_nf; exact le_rfl
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard⟩

/-- **Exact Coset-Orthogonal Cross-Term Vanishing:** for any coset-invariant complex function `F`
and any exponents `a, b : ℕ` with `¬ ((p - 1 : ℤ) ∣ (b : ℤ) - a)`, the phase-twisted sum over
`primModesPPow p (n + 1)` vanishes identically. -/
theorem primModes_coset_orthog_zero {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (hn : 1 ≤ n)
    (F : ℕ → ℂ) (hF : ∀ m₀ k, F (m₀ + k * p ^ n) = F m₀)
    {a b : ℕ} (hndvd : ¬ ((p - 1 : ℤ) ∣ (b : ℤ) - a)) :
    ∑ m ∈ primModesPPow p (n + 1),
        (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
          (chiPPow p (n + 1) m 2) ^ b * F m = 0 := by
  have hbij := primModesPPow_succ_bijection hp hn
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hq_pos : 0 < (p - 1) * p ^ n := Nat.mul_pos hpm1_pos (pow_pos hp.pos n)
  have hd2 : dlogPPow p (n + 1) 2 = 1 := dlogPPow_two_eq_one hp hp_odd hord (Nat.succ_pos n)
  have hsum_eq : ∑ m ∈ primModesPPow p (n + 1),
        (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a * (chiPPow p (n + 1) m 2) ^ b * F m =
      ∑ mk ∈ (unitModPPow p n) ×ˢ (Finset.range (p - 1)),
        (starRingEnd ℂ (chiPPow p (n + 1) (mk.1 + mk.2 * p ^ n) 2)) ^ a *
          (chiPPow p (n + 1) (mk.1 + mk.2 * p ^ n) 2) ^ b * F (mk.1 + mk.2 * p ^ n) :=
    (Finset.sum_nbij (fun mk : ℕ × ℕ => mk.1 + mk.2 * p ^ n)
      (fun mk hmk => Finset.mem_coe.mp (hbij.mapsTo hmk))
      hbij.injOn hbij.surjOn fun _ _ => rfl).symm
  rw [hsum_eq, Finset.sum_product]
  refine Finset.sum_eq_zero fun m₀ _ => ?_
  have hterm : ∀ k ∈ Finset.range (p - 1),
      (starRingEnd ℂ (chiPPow p (n + 1) (m₀ + k * p ^ n) 2)) ^ a *
        (chiPPow p (n + 1) (m₀ + k * p ^ n) 2) ^ b * F (m₀ + k * p ^ n) =
      (eZ ((p - 1) * p ^ n) (((b : ℤ) - a) * m₀) * F m₀) *
        eZ (p - 1) (((b : ℤ) - a) * k) := fun k _ => by
    rw [hF m₀ k]
    have hphase : (starRingEnd ℂ (chiPPow p (n + 1) (m₀ + k * p ^ n) 2)) ^ a *
        (chiPPow p (n + 1) (m₀ + k * p ^ n) 2) ^ b =
        eZ ((p - 1) * p ^ n) (((b : ℤ) - a) * m₀) * eZ (p - 1) (((b : ℤ) - a) * k) := by
      unfold chiPPow
      simp only [Nat.add_sub_cancel, hd2, Nat.cast_one, mul_one]
      have hpow_ez : ∀ t : ℕ, (eZ ((p - 1) * p ^ n) (m₀ + k * p ^ n : ℕ)) ^ t =
          eZ ((p - 1) * p ^ n) ((t : ℤ) * (m₀ + k * p ^ n : ℕ)) := fun t => by
        induction t with
        | zero => simp [eZ_zero]
        | succ t iht => rw [pow_succ, iht, ← eZ_add]; congr 1; push_cast; ring
      have hconj : (starRingEnd ℂ (eZ ((p - 1) * p ^ n) (m₀ + k * p ^ n : ℕ))) ^ a =
          eZ ((p - 1) * p ^ n) (-(a : ℤ) * (m₀ + k * p ^ n : ℕ)) := by
        rw [← map_pow, hpow_ez a]
        have h1 := eZ_mul_conj ((p - 1) * p ^ n) 0 ((a : ℤ) * (m₀ + k * p ^ n : ℕ))
        rw [eZ_zero, one_mul, zero_sub] at h1
        simpa [neg_mul] using h1
      rw [hconj, hpow_ez b, ← eZ_add]
      have hsplit : -(a : ℤ) * (m₀ + k * p ^ n : ℕ) + (b : ℤ) * (m₀ + k * p ^ n : ℕ) =
          ((b : ℤ) - a) * m₀ + ((p ^ n : ℕ) : ℤ) * (((b : ℤ) - a) * k) := by
        push_cast; ring
      rw [hsplit, eZ_add, eZ_div_mul (p - 1) (p ^ n) (pow_pos hp.pos n)]
    rw [hphase]; ring
  have hndvd' : ¬ (((p - 1 : ℕ) : ℤ) ∣ (b : ℤ) - a) := by
    rwa [Nat.cast_sub hp.pos, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eZ_geom_sum hpm1_pos,
    ite_eq_right hndvd', mul_zero]

/-- Specialised coset-orthogonal cross-term vanishing for lifted shell transforms. -/
theorem shellPrimL2Sq_coset_orthog_cross_zero {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n s a b : ℕ} (hn : 1 ≤ n)
    (hndvd : ¬ ((p - 1 : ℤ) ∣ (b : ℤ) - a)) :
    ∑ m ∈ primModesPPow p (n + 1),
        (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
          (chiPPow p (n + 1) m 2) ^ b *
          (shellLiftFourierP p n (s - a) m * starRingEnd ℂ (shellLiftFourierP p n (s - b) m)) = 0 :=
  primModes_coset_orthog_zero hp hp_odd hord hn _
    (fun m₀ k => by
      rw [shellLiftFourierP_mod_pow_invariance hp hp_odd hord n (s - a) m₀ k,
        shellLiftFourierP_mod_pow_invariance hp hp_odd hord n (s - b) m₀ k])
    hndvd

/-! ## Section 3: Exact Lift-Energy Scaling and Diagonal Poisson-Ratio Convex Average -/

/-- **Exact Lift-Energy Scaling (`n ≥ 2`):** lifting `U_{p, 1, n, s_prev}` by `z ↦ p * z + 1`
scales its top-conductor primitive `L²` energy by an exact factor of `p`. -/
theorem shellPrimL2Sq_lift_eq_p_mul {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n s_prev : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n s_prev m‖ ^ 2 =
      (p : ℝ) * shellPrimL2Sq p 1 n s_prev := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcomplex : ((∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n s_prev m‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * shellPrimL2Sq p 1 n s_prev : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm : ∀ m ∈ primModesPPow p (n + 1),
        ((‖shellLiftFourierP p n s_prev m‖ ^ 2 : ℝ) : ℂ) =
          shellLiftFourierP p n s_prev m * starRingEnd ℂ (shellLiftFourierP p n s_prev m) :=
      fun m _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnorm]
    have hexp : ∀ m ∈ primModesPPow p (n + 1),
        shellLiftFourierP p n s_prev m * starRingEnd ℂ (shellLiftFourierP p n s_prev m) =
          ∑ z₁ ∈ unitModPPow p n, ∑ z₂ ∈ unitModPPow p n,
            ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
              (chiPPow p (n + 1) m ((p * z₁ + 1) % p ^ (n + 1)) *
                starRingEnd ℂ (chiPPow p (n + 1) m ((p * z₂ + 1) % p ^ (n + 1)))) := fun m _ => by
      unfold shellLiftFourierP
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hswap : ∀ z₁ ∈ unitModPPow p n,
        ∑ m ∈ primModesPPow p (n + 1), ∑ z₂ ∈ unitModPPow p n,
            ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
              (chiPPow p (n + 1) m ((p * z₁ + 1) % p ^ (n + 1)) *
                starRingEnd ℂ (chiPPow p (n + 1) m ((p * z₂ + 1) % p ^ (n + 1)))) =
        ∑ z₂ ∈ unitModPPow p n,
            ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
              (∑ m ∈ primModesPPow p (n + 1),
                chiPPow p (n + 1) m ((p * z₁ + 1) % p ^ (n + 1)) *
                  starRingEnd ℂ (chiPPow p (n + 1) m ((p * z₂ + 1) % p ^ (n + 1)))) :=
      fun z₁ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z₂ _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap]
    have hptwise : ∀ z₁ ∈ unitModPPow p n, ∀ z₂ ∈ unitModPPow p n,
        ∑ m ∈ primModesPPow p (n + 1),
            chiPPow p (n + 1) m ((p * z₁ + 1) % p ^ (n + 1)) *
              starRingEnd ℂ (chiPPow p (n + 1) m ((p * z₂ + 1) % p ^ (n + 1))) =
        (p : ℂ) * ∑ m ∈ primModesPPow p n,
            chiPPow p n m z₁ * starRingEnd ℂ (chiPPow p n m z₂) := fun z₁ hz₁ z₂ hz₂ => by
      have hz1_lt : z₁ < p ^ n := ((univP_mem_unitModPPow_iff hp).mp hz₁).1
      have hz2_lt : z₂ < p ^ n := ((univP_mem_unitModPPow_iff hp).mp hz₂).1
      have hw1_lt : p * z₁ + 1 < p ^ (n + 1) := by
        have h1 : p * (z₁ + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hz1_lt)
        rw [← pow_succ'] at h1; rw [mul_add, mul_one] at h1; omega
      have hw2_lt : p * z₂ + 1 < p ^ (n + 1) := by
        have h2 : p * (z₂ + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hz2_lt)
        rw [← pow_succ'] at h2; rw [mul_add, mul_one] at h2; omega
      have hw1_mem : (p * z₁ + 1) % p ^ (n + 1) ∈ unitModPPow p (n + 1) :=
        (univP_mem_unitModPPow_iff hp).mpr
          ⟨Nat.mod_lt _ (pow_pos hp.pos _),
           univP_ndvd_mod (Nat.succ_pos n) (by simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z₁) hp le_rfl)⟩
      have hw2_mem : (p * z₂ + 1) % p ^ (n + 1) ∈ unitModPPow p (n + 1) :=
        (univP_mem_unitModPPow_iff hp).mpr
          ⟨Nat.mod_lt _ (pow_pos hp.pos _),
           univP_ndvd_mod (Nat.succ_pos n) (by simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z₂) hp le_rfl)⟩
      rw [chiPPow_prim_orthog hp hp_odd hord (n + 1) _ _ (by omega) hw1_mem hw2_mem,
        chiPPow_prim_orthog hp hp_odd hord n z₁ z₂ hn hz₁ hz₂]
      rw [Nat.mod_eq_of_lt hw1_lt, Nat.mod_eq_of_lt hw2_lt]
      have heq_iff : p * z₁ + 1 = p * z₂ + 1 ↔ z₁ = z₂ :=
        ⟨fun h => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h), fun h => by rw [h]⟩
      have hmod_iff : (p * z₁ + 1) % p ^ n = (p * z₂ + 1) % p ^ n ↔
          z₁ % p ^ (n - 1) = z₂ % p ^ (n - 1) := by
        have hpow_n : p ^ n = p * p ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have h1 : (p * z₁ + 1) % (p * p ^ (n - 1)) = p * (z₁ % p ^ (n - 1)) + 1 := by
          have hdiv := Nat.div_add_mod z₁ (p ^ (n - 1))
          have hrem_lt : p * (z₁ % p ^ (n - 1)) + 1 < p * p ^ (n - 1) := by
            have hle := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt z₁ (pow_pos hp.pos (n - 1))))
            rw [Nat.mul_succ] at hle; omega
          have hrew : p * z₁ + 1 = (p * (z₁ % p ^ (n - 1)) + 1) + (p * p ^ (n - 1)) * (z₁ / p ^ (n - 1)) := by
            have := congrArg (p * ·) hdiv
            linarith
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have h2 : (p * z₂ + 1) % (p * p ^ (n - 1)) = p * (z₂ % p ^ (n - 1)) + 1 := by
          have hdiv := Nat.div_add_mod z₂ (p ^ (n - 1))
          have hrem_lt : p * (z₂ % p ^ (n - 1)) + 1 < p * p ^ (n - 1) := by
            have hle := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt z₂ (pow_pos hp.pos (n - 1))))
            rw [Nat.mul_succ] at hle; omega
          have hrew : p * z₂ + 1 = (p * (z₂ % p ^ (n - 1)) + 1) + (p * p ^ (n - 1)) * (z₂ / p ^ (n - 1)) := by
            have := congrArg (p * ·) hdiv
            linarith
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        rw [hpow_n, h1, h2]
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h), fun h => by rw [h]⟩
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : n + 1 - 2 = n - 1 := by omega
      rw [hsub1, hsub2]
      have hpow1 : p ^ n = p * p ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hpow2 : p ^ (n - 1) = p * p ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      by_cases h1 : z₁ = z₂ <;> by_cases h2 : z₁ % p ^ (n - 1) = z₂ % p ^ (n - 1)
      · rw [ite_eq_left (heq_iff.mpr h1), ite_eq_left h1, ite_eq_left (hmod_iff.mpr h2), ite_eq_left h2,
          hpow1, hpow2]
        push_cast; ring
      · exact absurd (h1 ▸ rfl) h2
      · rw [ite_eq_right (mt heq_iff.mp h1), ite_eq_right h1,
          ite_eq_left (hmod_iff.mpr h2), ite_eq_left h2, hpow2]
        push_cast; ring
      · rw [ite_eq_right (mt heq_iff.mp h1), ite_eq_right h1,
          ite_eq_right (mt hmod_iff.mp h2), ite_eq_right h2]
        ring
    have hpull : ∑ z₁ ∈ unitModPPow p n, ∑ z₂ ∈ unitModPPow p n,
        ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
          (∑ m ∈ primModesPPow p (n + 1),
            chiPPow p (n + 1) m ((p * z₁ + 1) % p ^ (n + 1)) *
              starRingEnd ℂ (chiPPow p (n + 1) m ((p * z₂ + 1) % p ^ (n + 1)))) =
        (p : ℂ) * ∑ m ∈ primModesPPow p n, ((‖shellFourierP p 1 n s_prev m‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ z₁ ∈ unitModPPow p n,
          ∑ z₂ ∈ unitModPPow p n,
            ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
              (∑ m ∈ primModesPPow p (n + 1),
                chiPPow p (n + 1) m ((p * z₁ + 1) % p ^ (n + 1)) *
                  starRingEnd ℂ (chiPPow p (n + 1) m ((p * z₂ + 1) % p ^ (n + 1)))) =
          (p : ℂ) * ∑ z₂ ∈ unitModPPow p n,
            ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
              (∑ m ∈ primModesPPow p n, chiPPow p n m z₁ * starRingEnd ℂ (chiPPow p n m z₂)) :=
        fun z₁ hz₁ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
          rw [hptwise z₁ hz₁ z₂ hz₂]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      symm
      have hrew : ∀ m ∈ primModesPPow p n,
          ((‖shellFourierP p 1 n s_prev m‖ ^ 2 : ℝ) : ℂ) =
          ∑ z₁ ∈ unitModPPow p n, ∑ z₂ ∈ unitModPPow p n,
            ((shellProbP p 1 n s_prev z₁ * shellProbP p 1 n s_prev z₂ : ℝ) : ℂ) *
              (chiPPow p n m z₁ * starRingEnd ℂ (chiPPow p n m z₂)) := fun m _ => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold shellFourierP
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z₂ _ => by rw [Finset.mul_sum]
    rw [hpull]
    unfold shellPrimL2Sq
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  exact Complex.ofReal_injective hcomplex

/-- **Exact Diagonal Poisson-Ratio Convex Average (`p`-Cancellation Identity):** for every
Artin-primitive odd prime `p`, every `p ∤ c`, every `n ≥ 2`, and every `s ≥ n + 1`:
`shellDiagPrimL2Sq p n s / shellRandPrimL2Sq p (n + 1) s = ∑_{a=1}^{s-n} shellStepWeight n s a * (shellPrimL2Sq p c n (s - a) / shellRandPrimL2Sq p n (s - a))`. -/
theorem shellPrimL2Sq_diag_poisson_ratio_convex_avg {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 2 ≤ n) (hns : n + 1 ≤ s) :
    shellDiagPrimL2Sq p n s / shellRandPrimL2Sq p (n + 1) s =
      ∑ a ∈ Finset.Icc 1 (s - n),
        shellStepWeight n s a *
          (shellPrimL2Sq p c n (s - a) / shellRandPrimL2Sq p n (s - a)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hch_top_pos : (0 : ℝ) < (Nat.choose (s - 1) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ s - 1)
  have hpow_step : (p : ℝ) ^ (n + 1 - 2) = (p : ℝ) * (p : ℝ) ^ (n - 2) := by
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
  unfold shellDiagPrimL2Sq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_mem := Finset.mem_Icc.mp ha
  have hch_prev_pos : (0 : ℝ) < (Nat.choose (s - a - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - a - 1)
  rw [shellPrimL2Sq_lift_eq_p_mul hp hp_odd hord hn,
    (shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (by omega)).1]
  unfold shellStepWeight shellRandPrimL2Sq
  have hsub1 : n + 1 - 1 = n := by omega
  rw [hsub1, hpow_step]
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (n - 2) := pow_pos hp_pos _
  field_simp [hp_pos.ne', hpm1_pos.ne', hpow_pos.ne', hch_top_pos.ne', hch_prev_pos.ne']

/-! ## Section 4: Short-Excess Cross-Term Vanishing and All-`n` Exact Poisson Identity -/

/-- **Exact Short-Excess Diagonal Equality:** whenever `s - (n + 1) < p - 1`, every off-diagonal
`(a, b)` cross-term vanishes identically and `shellPrimL2Sq p c (n + 1) s = shellDiagPrimL2Sq p n s`. -/
theorem shellPrimL2Sq_eq_diag_of_excess_lt {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s)
    (hexcess : s - (n + 1) < p - 1) :
    shellPrimL2Sq p c (n + 1) s = shellDiagPrimL2Sq p n s := by
  rw [(shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (by omega)).1]
  have hcomplex : ((shellPrimL2Sq p 1 (n + 1) s : ℝ) : ℂ) = ((shellDiagPrimL2Sq p n s : ℝ) : ℂ) := by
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
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hswap : ∀ a ∈ Finset.Icc 1 (s - n),
        ∑ m ∈ primModesPPow p (n + 1), ∑ b ∈ Finset.Icc 1 (s - n),
            ((shellStepWeight n s a * shellStepWeight n s b : ℝ) : ℂ) *
              ((starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
                (chiPPow p (n + 1) m 2) ^ b *
                (shellLiftFourierP p n (s - a) m *
                  starRingEnd ℂ (shellLiftFourierP p n (s - b) m))) =
        ∑ b ∈ Finset.Icc 1 (s - n),
            ((shellStepWeight n s a * shellStepWeight n s b : ℝ) : ℂ) *
              ∑ m ∈ primModesPPow p (n + 1),
                (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
                  (chiPPow p (n + 1) m 2) ^ b *
                  (shellLiftFourierP p n (s - a) m *
                    starRingEnd ℂ (shellLiftFourierP p n (s - b) m)) :=
      fun a _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap]
    have hdiag : ∀ a ∈ Finset.Icc 1 (s - n),
        ∑ b ∈ Finset.Icc 1 (s - n),
            ((shellStepWeight n s a * shellStepWeight n s b : ℝ) : ℂ) *
              ∑ m ∈ primModesPPow p (n + 1),
                (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
                  (chiPPow p (n + 1) m 2) ^ b *
                  (shellLiftFourierP p n (s - a) m *
                    starRingEnd ℂ (shellLiftFourierP p n (s - b) m)) =
        (((shellStepWeight n s a) ^ 2 *
          ∑ m ∈ primModesPPow p (n + 1), ‖shellLiftFourierP p n (s - a) m‖ ^ 2 : ℝ) : ℂ) :=
      fun a ha => by
        have ha_mem := Finset.mem_Icc.mp ha
        rw [Finset.sum_eq_single a]
        · have hunit : ∀ m ∈ primModesPPow p (n + 1),
              (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a * (chiPPow p (n + 1) m 2) ^ a *
                (shellLiftFourierP p n (s - a) m *
                  starRingEnd ℂ (shellLiftFourierP p n (s - a) m)) =
              ((‖shellLiftFourierP p n (s - a) m‖ ^ 2 : ℝ) : ℂ) := fun m _ => by
            have hu : (starRingEnd ℂ (chiPPow p (n + 1) m 2)) ^ a *
                (chiPPow p (n + 1) m 2) ^ a = 1 := by
              rw [← mul_pow, mul_comm, univP_chiPPow_mul_conj, one_pow]
            rw [hu, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [Finset.sum_congr rfl hunit, ← Complex.ofReal_sum, ← Complex.ofReal_mul, sq]
        · intro b hb hba
          have hb_mem := Finset.mem_Icc.mp hb
          have hndvd : ¬ ((p - 1 : ℤ) ∣ (b : ℤ) - a) := by
            rintro ⟨k, hk⟩
            have hpm1 : (0 : ℤ) < (p - 1 : ℤ) := by
              have : 2 ≤ p := hp.two_le; omega
            have habs_lt : |(b : ℤ) - a| < (p - 1 : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            have hk0 : k = 0 := by
              by_contra hknz
              have hk1 : 1 ≤ |k| := Int.one_le_abs hknz
              have hmul : (p - 1 : ℤ) * 1 ≤ (p - 1 : ℤ) * |k| := mul_le_mul_of_nonneg_left hk1 hpm1.le
              have habs_eq : |(b : ℤ) - a| = (p - 1 : ℤ) * |k| := by
                rw [hk, abs_mul, abs_of_pos hpm1]
              linarith
            rw [hk0, mul_zero] at hk
            exact hba (by omega)
          rw [shellPrimL2Sq_coset_orthog_cross_zero hp hp_odd hord hn hndvd, mul_zero]
        · intro hna; exact absurd ha hna
    rw [Finset.sum_congr rfl hdiag]
    unfold shellDiagPrimL2Sq
    rw [Complex.ofReal_sum]
  exact Complex.ofReal_injective hcomplex

/-- **Exact Short-Excess All-`n` Poisson Identity:** for every Artin-primitive odd prime `p`,
every `p ∤ c`, every `n ≥ 2`, and every `s` with `n ≤ s < n + p - 1`, the top-conductor primitive
`L²` energy equals the exact Poisson random-word baseline identically:
`shellPrimL2Sq p c n s = shellRandPrimL2Sq p n s`. -/
theorem shellPrimL2Sq_eq_rand_of_excess_lt {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) :
    ∀ n ≥ 2, ∀ s, n ≤ s → s - n < p - 1 →
      shellPrimL2Sq p c n s = shellRandPrimL2Sq p n s := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro s hs hexcess
    have hsub := shell_n2_sub_poissonian_anti_clustering hp hp_odd hord hc hs
    have hnot : ¬ (p + 1 ≤ s) := by omega
    have hnot_lt : ¬ (shellPrimL2Sq p c 2 s < shellRandPrimL2Sq p 2 s) :=
      fun hlt => hnot (hsub.2.1.mp hlt)
    exact le_antisymm hsub.1 (not_lt.mp hnot_lt)
  | succ n hn ih =>
    intro s hns hexcess
    have hdiag := shellPrimL2Sq_eq_diag_of_excess_lt hp hp_odd hord hc (by omega) hns hexcess
    have hconv := shellPrimL2Sq_diag_poisson_ratio_convex_avg hp hp_odd hord hc hn hns
    rw [← hdiag] at hconv
    have hratios : ∑ a ∈ Finset.Icc 1 (s - n),
        shellStepWeight n s a *
          (shellPrimL2Sq p c n (s - a) / shellRandPrimL2Sq p n (s - a)) = 1 := by
      have hterm : ∀ a ∈ Finset.Icc 1 (s - n),
          shellStepWeight n s a *
            (shellPrimL2Sq p c n (s - a) / shellRandPrimL2Sq p n (s - a)) =
          shellStepWeight n s a := fun a ha => by
        have ha_mem := Finset.mem_Icc.mp ha
        have heq := ih (s - a) (by omega) (by omega)
        have hrand_pos : 0 < shellRandPrimL2Sq p n (s - a) := by
          unfold shellRandPrimL2Sq
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          have hpm1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
            linarith [show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt]
          have hch_pos : (0 : ℝ) < (Nat.choose (s - a - 1) (n - 1) : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - a - 1)
          positivity
        rw [heq, div_self hrand_pos.ne', mul_one]
      rw [Finset.sum_congr rfl hterm, sum_shellStepWeight_eq_one (by omega) hns]
    rw [hratios] at hconv
    have hrand_top_pos : 0 < shellRandPrimL2Sq p (n + 1) s := by
      unfold shellRandPrimL2Sq
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpm1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
        linarith [show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt]
      have hch_pos : (0 : ℝ) < (Nat.choose (s - 1) (n + 1 - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : n + 1 - 1 ≤ s - 1)
      positivity
    exact (div_eq_one_iff_eq hrand_top_pos.ne').mp hconv

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellCosetRecursionBase.lean | Approved | 2027-01-01 -/
