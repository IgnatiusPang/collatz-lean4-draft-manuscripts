import CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase
import CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
import CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase

/-!
# `SB-738` Core: Doubly-Stochastic `K_p` Sector Transition, `ℓ_suf = b - 1` Closed Forms, and `p = 3` vs `p = 5` Separation

Thin unconditional packaging core uniting Modules 1, 2, and 3 of milestone `SB-738`
(zero `MeasureTheory`, zero `Padic`, zero legacy hub imports, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides):

1. **Pillar 1 (`PadicKpSectorTransitionAndResonantFibreBase`):** exact `(u, M, c)`-independent
   doubly-stochastic geometric circulant `K_p` sector transition matrix `kpTransitionEntry`,
   closed-form diagonal self-share `< 2 / (p - 1)` for all `w ∈ (0, 1)` on primitive-root
   primes `p ≥ 5` (and `< 1 / d_1` for odd `d_1`), multiplicative energy identity
   `kpOp_const_sector_energy_eq_transition_mul`, and resonant-fibre congruence cardinality bounds
   (`≤ 2` overall, `≤ 1` diagonal, `0` diagonal for odd `ord_p(2)`).
2. **Pillar 2 (`SyracuseEllSufClosedFormAndR2TelescopingBase`):** general-`R_2(p, q)` geometric
   peeling and `b`-telescoping identity, explicit non-Wieferich Lifting-the-Exponent order
   `ord_{p^{d+1}}(2) = p^d ord_p(2)`, exact closed-form `ℓ_suf = b - 1` strict negativity,
   `(b, s_lo)`-invariance of `O_typ / D_eff`, and exact rational evaluations (`-8/21`,
   `-12944/29127`, `-2/7`, `-809/9709`) at `p = 3, q = 1/2`.
3. **Pillar 3 (`SyracuseX0CInvarianceAndP3P5K2SeparationBase`):** exact `x_0 = 0` unit-scaling
   `c`-invariance of `oWindowX0`, certified `x_0 = 1` positivity witnesses at `p = 3, c ∈ {-1, 1}`
   (`15/128`, `1953/16384`, `2061/16384`), and exact zero-truncation mod-`M_1` folded
   `k = 2, d = 1` prime separation (`-34280/203889` at `p = 3` vs
   `7450671364286837230852381839200 / 141784184334327002098603260114783 > 0` at `p = 5`, plus
   truncated `s_hi = 14` numerator `14342480 / 4^14 = 896405/16777216 > 0`).

**Honest non-closure:** `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore

open scoped BigOperators
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
open CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase
open CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
open CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase

private lemma ordTwoModPow_one_eq_of_nat (p o : ℕ) (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ 1)]
    (ho : 0 < o) (h1 : (2 ^ o) % p = 1 % p)
    (hmin : ((List.range (o - 1)).all fun k => decide ((2 ^ (k + 1)) % p ≠ 1 % p)) = true) :
    ordTwoModPow p 1 hp_odd = o := by
  have hcast : orderOf (2 : ZMod (p ^ 1)) = o := by
    have hz : (2 : ZMod (p ^ 1)) ^ o = 1 := by
      have h1' : (2 ^ o) % (p ^ 1) = 1 % (p ^ 1) := by simpa [pow_one] using h1
      simpa [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 ^ o) 1 (p ^ 1)).2 h1'
    have hpos : 0 < orderOf (2 : ZMod (p ^ 1)) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨o, ho, hz⟩)
    by_contra hne
    have hlt : orderOf (2 : ZMod (p ^ 1)) < o := lt_of_le_of_ne (Nat.le_of_dvd ho (orderOf_dvd_of_pow_eq_one hz)) hne
    have h1' : 1 ≤ orderOf (2 : ZMod (p ^ 1)) := hpos
    have hok := of_decide_eq_true (List.all_eq_true.1 hmin _ (List.mem_range.2 (Nat.sub_lt_sub_right h1' hlt)))
    rw [Nat.sub_add_cancel h1'] at hok
    have hp1 : (2 ^ orderOf (2 : ZMod (p ^ 1))) % (p ^ 1) = 1 % (p ^ 1) :=
      (ZMod.natCast_eq_natCast_iff _ _ (p ^ 1)).1 (by push_cast; exact pow_orderOf_eq_one _)
    exact hok (by simpa [pow_one] using hp1)
  have hunit : orderOf (twoUnit p 1 hp_odd) = orderOf (2 : ZMod (p ^ 1)) := by
    rw [← orderOf_units]; rfl
  change orderOf (twoUnit p 1 hp_odd) = o
  rw [hunit, hcast]

/-- Explicit non-vacuity witness at `p = 3` (`d ∈ {1, 2}`, `c ∈ {1, -1, 2}`):
    exact `ℓ_suf = b - 1` closed forms and ratios, `x_0 = 0` `c`-invariance, `x_0 = 1`
    positivity witnesses, `k = 2, d = 1` negativity, and resonant-fibre cardinality `≤ 1`. -/
theorem sb738_nonvacuity_witness_p3 :
    oFullSuf0 3 1 (1 / 2 : ℝ) = -8 / 21 ∧
    oFullSuf0 3 2 (1 / 2 : ℝ) = -12944 / 29127 ∧
    oFullSuf0 3 1 (1 / 2 : ℝ) / dEffWindow 3 1 (1 / 2 : ℝ) = -2 / 7 ∧
    oFullSuf0 3 2 (1 / 2 : ℝ) / dEffWindow 3 2 (1 / 2 : ℝ) = -809 / 9709 ∧
    oWindowX0 3 (1 / 2) 2 0 2 1 {2, 3, 4, 5} = oWindowX0 3 (1 / 2) 1 0 2 1 {2, 3, 4, 5} ∧
    oWindowX0 3 (1 / 2) (-1) 0 2 2 {3, 4, 5} = oWindowX0 3 (1 / 2) 1 0 2 2 {3, 4, 5} ∧
    (0 : ℚ) < oWindowX0 3 (1 / 2) (-1) 1 2 1 {3, 4, 5} ∧
    (0 : ℚ) < oWindowX0 3 (1 / 2) (-1) 1 2 2 {4, 5, 6, 7, 8} ∧
    (0 : ℚ) < oWindowX0 3 (1 / 2) 1 1 2 2 {4, 5, 6, 7, 8} ∧
    k2ModMFoldedO 3 1 (1 / 2) = -34280 / 203889 ∧
    (resonantFibreSet (p := 3) (by decide) (2 : ℤ) (1 : ZMod 3) (1 : ZMod 3) 1).card ≤ 1 := by
  refine ⟨ell_suf_b_minus_1_p3_qhalf_d1_eq_neg_8_21, ell_suf_b_minus_1_p3_qhalf_d2_eq,
    ell_suf_b_minus_1_ratio_p3_qhalf_d1_eq_neg_2_7, ell_suf_b_minus_1_ratio_p3_qhalf_d2_eq,
    oWindowX0_zero_c_invariant 3 (by decide) (1 / 2) 2 (by decide) 2 1 (by decide) (by decide) _,
    oWindowX0_zero_c_invariant 3 (by decide) (1 / 2) (-1) (by decide) 2 2 (by decide) (by decide) _,
    x0_one_positivity_p3_cm1_b2_d1_W3_5.2,
    x0_one_positivity_p3_cm1_b2_d2_W4_8.2,
    x0_one_positivity_p3_cp1_b2_d2_W4_8.2,
    k2_p3_d1_mod18_eq_neg_34280_203889,
    resonantFibreSet_diag_card_le_one (p := 3) (r := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit non-vacuity witness at `p = 5` (`d ∈ {1, 2}`, `c = 2`, primitive root `d_1 = 4`):
    self-share `< 1/2`, `ℓ_suf = b - 1` strict negativity for `d = 1, 2`, `k = 2, d = 1`
    mod-`100` positivity, and truncated `s_hi = 14` positivity. -/
theorem sb738_nonvacuity_witness_p5 :
    ordTwoModPow 5 1 (by decide) = 4 ∧
    kpTransitionEntry 5 (by decide) (1 / 2 : ℝ) 1 1 < 1 / 2 ∧
    oFullSuf0 5 1 (1 / 2 : ℝ) < 0 ∧
    oFullSuf0 5 2 (1 / 2 : ℝ) < 0 ∧
    (0 : ℚ) < k2ModMFoldedO 5 1 (1 / 2) ∧
    (resonantFibreSet (p := 5) (by decide) (2 : ℤ) (1 : ZMod 5) (2 : ZMod 5) 1).card ≤ 2 := by
  have hord : ordTwoModPow 5 1 (by decide) = 4 :=
    ordTwoModPow_one_eq_of_nat 5 4 (by decide) (by decide) (by decide) (by decide)
  have hlt := kpTransitionEntry_self_lt_two_over_p_sub_one (p := 5) (by decide) (by decide) (by decide)
    hord (w := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (k₀ := 1) (by decide)
  refine ⟨hord, by simpa [show (2 : ℝ) / ((5 : ℝ) - 1) = 1 / 2 by norm_num] using hlt,
    ell_suf_b_minus_1_strictly_neg (p := 5) (d := 1) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    ell_suf_b_minus_1_strictly_neg (p := 5) (d := 2) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    k2_p5_d1_mod100_pos.2,
    resonantFibreSet_card_le_two (p := 5) (r := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _⟩

/-- Explicit non-vacuity witness at `p = 7` (`d = 1`, `c = 2`, odd order `d_1 = 3`):
    diagonal resonant fibre is empty and `ℓ_suf = b - 1` is strictly negative. -/
theorem sb738_nonvacuity_witness_p7 :
    ordTwoModPow 7 1 (by decide) = 3 ∧
    kpTransitionEntry 7 (by decide) (1 / 2 : ℝ) 1 1 < 1 ∧
    resonantFibreSet (p := 7) (by decide) (2 : ℤ) (1 : ZMod 7) (1 : ZMod 7) 1 = ∅ ∧
    oFullSuf0 7 1 (1 / 2 : ℝ) < 0 := by
  have hord : ordTwoModPow 7 1 (by decide) = 3 :=
    ordTwoModPow_one_eq_of_nat 7 3 (by decide) (by decide) (by decide) (by decide)
  refine ⟨hord,
    kpTransitionEntry_self_lt_one (p := 7) (by decide) (by decide) (by decide)
      (w := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (k₀ := 1) (by decide),
    resonantFibreSet_diag_empty_of_odd_ord (p := 7) (r := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide) ⟨1, by omega⟩ (by decide) (by decide) (by decide),
    ell_suf_b_minus_1_strictly_neg (p := 7) (d := 1) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩

/-- Explicit non-vacuity witness at `p = 11` (`d = 1`, `c = 2`, primitive root `d_1 = 10`):
    self-share `< 1/5`, `ℓ_suf = b - 1` strictly negative, and diagonal resonance `≤ 1`. -/
theorem sb738_nonvacuity_witness_p11 :
    ordTwoModPow 11 1 (by decide) = 10 ∧
    kpTransitionEntry 11 (by decide) (1 / 2 : ℝ) 1 1 < 1 / 5 ∧
    oFullSuf0 11 1 (1 / 2 : ℝ) < 0 ∧
    (resonantFibreSet (p := 11) (by decide) (2 : ℤ) (1 : ZMod 11) (1 : ZMod 11) 1).card ≤ 1 := by
  have hord : ordTwoModPow 11 1 (by decide) = 10 :=
    ordTwoModPow_one_eq_of_nat 11 10 (by decide) (by decide) (by decide) (by decide)
  have hlt := kpTransitionEntry_self_lt_two_over_p_sub_one (p := 11) (by decide) (by decide) (by decide)
    hord (w := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (k₀ := 1) (by decide)
  refine ⟨hord, by simpa [show (2 : ℝ) / ((11 : ℝ) - 1) = 1 / 5 by norm_num] using hlt,
    ell_suf_b_minus_1_strictly_neg (p := 11) (d := 1) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    resonantFibreSet_diag_card_le_one (p := 11) (r := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit non-vacuity witness at `p = 13` (`d = 1`, `c = -1`, primitive root `d_1 = 12`):
    self-share `< 1/6`, `ℓ_suf = b - 1` strictly negative, and diagonal resonance `≤ 1`. -/
theorem sb738_nonvacuity_witness_p13 :
    ordTwoModPow 13 1 (by decide) = 12 ∧
    kpTransitionEntry 13 (by decide) (1 / 2 : ℝ) 1 1 < 1 / 6 ∧
    oFullSuf0 13 1 (1 / 2 : ℝ) < 0 ∧
    (resonantFibreSet (p := 13) (by decide) (-1 : ℤ) (1 : ZMod 13) (1 : ZMod 13) 1).card ≤ 1 := by
  have hord : ordTwoModPow 13 1 (by decide) = 12 :=
    ordTwoModPow_one_eq_of_nat 13 12 (by decide) (by decide) (by decide) (by decide)
  have hlt := kpTransitionEntry_self_lt_two_over_p_sub_one (p := 13) (by decide) (by decide) (by decide)
    hord (w := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (k₀ := 1) (by decide)
  refine ⟨hord, by simpa [show (2 : ℝ) / ((13 : ℝ) - 1) = 1 / 6 by norm_num] using hlt,
    ell_suf_b_minus_1_strictly_neg (p := 13) (d := 1) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    resonantFibreSet_diag_card_le_one (p := 13) (r := 1) (c := -1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Principal 100% unconditional `SB-738` bundle combining doubly-stochastic `K_p` sector
    transitions and resonant-fibre congruence bounds, general-`R_2` telescoping and
    non-Wieferich `ℓ_suf = b - 1` closed forms with `(b, s_lo)`-invariance, and `x_0 = 0`
    `c`-invariance with certified `x_0 = 1` and `p = 3` vs `p = 5` (`k = 2, d = 1`) separation.
    (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.) -/
theorem kp_sector_transition_ell_suf_and_prime_separation_core :
    -- Pillar 1: doubly-stochastic K_p sector transition, self-share bound, and resonant-fibre bounds
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
      (hc : ¬ ((p : ℤ) ∣ c)) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) {k₀ k₀' : ℕ} (_hk₀' : k₀' ∈ Finset.Icc 1 ((p - 1) / 2))
      {u : (ZMod (p ^ m))ˣ → ℂ} (_hu : inHyperbolaSector hp hm (k₀ : ZMod p) u),
      haarNormSq (constSectorProj hp (by omega : 2 ≤ m + 1) k₀' (kpOp p c m hp hp_odd hc w u)) =
        kpTransitionEntry p hp_odd w k₀ k₀' * haarNormSq (kpOp p c m hp hp_odd hc w u)) ∧
    (∀ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ 1)]
      (_hprim : ordTwoModPow p 1 hp_odd = p - 1) {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1)
      {k₀ : ℕ} (_hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)),
      kpTransitionEntry p hp_odd w k₀ k₀ < 2 / ((p : ℝ) - 1)) ∧
    (∀ {p r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] (_hc : ¬ ((p : ℤ) ∣ c))
      (_hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (_hr1 : 1 ≤ r) (_hr2 : r ≤ p - 1)
      {k₀ : ZMod p} (_hk₀ : k₀ ≠ 0) (k₀' : ZMod p),
      (resonantFibreSet hp_odd c k₀ k₀' r).card ≤ 2) ∧
    -- Pillar 2: general-R_2 telescoping, non-Wieferich ℓ_suf = b - 1 strict negativity, and (b, s_lo)-invariance
    (∀ (p : ℕ) (q : ℝ) (OFull OZero : ℕ → ℝ), OFull 0 = 0 →
      (∀ b : ℕ, OFull (b + 1) = OZero (b + 1) + r2Factor p q * OFull b) →
      ∀ b : ℕ, OFull b = ∑ k ∈ Finset.Icc 1 b, r2Factor p q ^ (b - k) * OZero k) ∧
    (∀ {p d : ℕ} (_hp : p.Prime) (_hp_odd : p % 2 = 1) (_hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1))
      (_hd : 1 ≤ d) {q : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1), oFullSuf0 p d q < 0) ∧
    (∀ {p d sLo : ℕ} {q : ℝ} (S : Finset ℕ) (wS : ℕ → ℝ)
      (_hpos : 0 < ∑ s ∈ S, wS s * q ^ (2 * (max 1 (sLo - s) - 1))),
      oTypEllSuf p d q sLo S wS /
        ((∑ s ∈ S, wS s * q ^ (2 * (max 1 (sLo - s) - 1))) * dEffWindow p d q) =
      oFullSuf0 p d q / dEffWindow p d q) ∧
    -- Pillar 3: x_0 = 0 c-invariance, x_0 = 1 positivity, and p = 3 vs p = 5 (k = 2, d = 1) separation
    (∀ (p : ℕ) (_hp : Nat.Prime p) (q : ℚ) (c : ℤ) (_hc : Nat.Coprime c.natAbs p)
      (b d : ℕ) (_hb : 1 ≤ b) (_hd : 1 ≤ d) (win : Finset ℕ),
      oWindowX0 p q c 0 b d win = oWindowX0 p q 1 0 b d win) ∧
    (k2ModMFoldedO 3 1 (1 / 2) < 0 ∧ (0 : ℚ) < k2ModMFoldedO 5 1 (1 / 2)) ∧
    ((0 : ℚ) < oWindowX0 3 (1 / 2) (-1) 1 2 1 {3, 4, 5} ∧
      (0 : ℚ) < oWindowX0 3 (1 / 2) (-1) 1 2 2 {4, 5, 6, 7, 8} ∧
      (0 : ℚ) < oWindowX0 3 (1 / 2) 1 1 2 2 {4, 5, 6, 7, 8}) :=
  ⟨by
      intro p m c hp hp_odd hm hc _ _ _ _ w hw0 hw1 k₀ k₀' hk₀' u hu
      exact kpOp_const_sector_energy_eq_transition_mul hp hp_odd hm hc hw0 hw1 hk₀' hu,
    by
      intro p hp hp5 hp_odd _ _ hprim w hw0 hw1 k₀ hk₀
      exact kpTransitionEntry_self_lt_two_over_p_sub_one hp hp5 hp_odd hprim hw0 hw1 hk₀,
    by
      intro p r c hp hp_odd _ _ _ hc hnw hr1 hr2 k₀ hk₀ k₀'
      exact resonantFibreSet_card_le_two hp hp_odd hc hnw hr1 hr2 hk₀ k₀',
    by
      intro p q OFull OZero h0 hstep b
      exact oFull_eq_r2_telescoping_sum p q OFull OZero h0 hstep b,
    by
      intro p d hp hp_odd hnw hd q hq0 hq1
      exact ell_suf_b_minus_1_strictly_neg hp hp_odd hnw hd hq0 hq1,
    by
      intro p d sLo q S wS hpos
      exact ell_suf_b_minus_1_ratio_b_slo_invariant S wS hpos,
    fun p hp q c hc b d hb hd win =>
      oWindowX0_zero_c_invariant p hp q c hc b d hb hd win,
    p3_p5_k2_d1_prime_separation,
    ⟨x0_one_positivity_p3_cm1_b2_d1_W3_5.2,
      x0_one_positivity_p3_cm1_b2_d2_W4_8.2,
      x0_one_positivity_p3_cp1_b2_d2_W4_8.2⟩⟩

end CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore
