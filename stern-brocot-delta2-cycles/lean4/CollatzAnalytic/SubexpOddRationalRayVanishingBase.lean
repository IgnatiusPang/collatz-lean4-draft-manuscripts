/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
import CollatzAnalytic.RationalThreeAdicFreqVanishingBase

/-!
# Subexponential Odd Rational-Ray Vanishing on Actual `C_L` (`#613` Base 1)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`elementary_odd_divisibility_phase_floor`:** For every `L ≥ 2`, `q₀ ≥ 2` coprime to `6`,
   `v ≤ m`, `b : ℤ` coprime to `q₀`, and `r : ZMod (2^L)` with `3^v * q₀ * r = b`, whenever
   `b.natAbs * 3^(m - v) < 2^(L - 1)` we have `2^L ≤ 2 * q₀ * dist_{2^L}(3^m * r, 0)`.
2. **`norm_ballotNu_odd_rational_le_exp`:** Explicit quantitative exponential decay bound
   whenever `q * r = b` in `ZMod (2^L)`, `Odd q`, `1 ≤ q < 2^K`, `0 < b.natAbs < 2^K`,
   and `L ≥ max 64 (4 * K + 42)`.
3. **`unconditional_subexp_odd_rational_ray_vanishing`:** Uniform vanishing of
   `ballotNu 0 0 L r` over all odd `1 ≤ q < 2^(K L)` and `0 < b.natAbs < 2^(K L)` whenever
   `log(L / (K L + 1)) / log log L → ∞`.
4. **`unconditional_odd_rational_freq_ballot_vanishing`:** Fixed `(q, b)` corollary.
-/

namespace CollatzAnalytic.SubexpOddRationalRayVanishingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.RationalThreeAdicFreqVanishingBase

/-! ## 1. Elementary Odd-Divisor Phase Floor -/

/-- **Theorem 1A (`0` Axioms):** Elementary divisibility phase floor for odd rational rays
with a non-`{2, 3}` divisor `q₀ ≥ 2`. -/
theorem elementary_odd_divisibility_phase_floor
    {L q₀ v m : ℕ} {b : ℤ} {r : ZMod (2 ^ L)}
    (hL : 2 ≤ L) (hq₀ : 2 ≤ q₀) (h2q : ¬ (2 ∣ q₀)) (h3q : ¬ (3 ∣ q₀))
    (hvm : v ≤ m) (hcop : Nat.Coprime b.natAbs q₀)
    (hreq : (((3 ^ v * q₀ : ℕ) : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L))))
    (hsmall : b.natAbs * 3 ^ (m - v) < 2 ^ (L - 1)) :
    let x := ((3 : ZMod (2 ^ L)) ^ m * r).val
    2 ^ L ≤ 2 * q₀ * min x (2 ^ L - x) := by
  dsimp only
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  set x : ℕ := ((3 : ZMod (2 ^ L)) ^ m * r).val
  have hx_lt : x < 2 ^ L := ZMod.val_lt _
  have hmul_z : ((q₀ : ℤ) * (x : ℤ) - (3 : ℤ) ^ (m - v) * b) ≡ 0 [ZMOD ((2 ^ L : ℕ) : ℤ)] := by
    have hzm : (((q₀ : ℤ) * (x : ℤ) - (3 : ℤ) ^ (m - v) * b : ℤ) : ZMod (2 ^ L)) = 0 := by
      push_cast
      have hx_eq : ((x : ℕ) : ZMod (2 ^ L)) = (3 : ZMod (2 ^ L)) ^ m * r :=
        ZMod.natCast_zmod_val _
      rw [hx_eq]
      have h3m : (3 : ZMod (2 ^ L)) ^ m = (3 : ZMod (2 ^ L)) ^ (m - v) * (3 : ZMod (2 ^ L)) ^ v := by
        rw [← pow_add, show (m - v) + v = m by omega]
      rw [h3m, ← hreq]
      push_cast; ring
    have hd : ((2 ^ L : ℕ) : ℤ) ∣ ((q₀ : ℤ) * (x : ℤ) - (3 : ℤ) ^ (m - v) * b) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzm
    exact Int.modEq_zero_iff_dvd.mpr hd
  by_contra hlt; push Not at hlt
  set d : ℕ := min x (2 ^ L - x)
  set sgn : ℤ := if x ≤ 2 ^ L - x then 1 else -1
  have hdx : ((sgn * (d : ℤ) : ℤ) : ZMod (2 ^ L)) = (x : ZMod (2 ^ L)) := by
    unfold sgn d; split_ifs with hle
    · rw [one_mul, min_eq_left hle, Int.cast_natCast]
    · have hmn : min x (2 ^ L - x) = 2 ^ L - x := min_eq_right (by omega)
      rw [hmn, neg_one_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_sub hx_lt.le,
        ZMod.natCast_self, zero_sub, neg_neg]
  have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ ((q₀ : ℤ) * (sgn * (d : ℤ)) - (3 : ℤ) ^ (m - v) * b) := by
    have h1 := Int.modEq_zero_iff_dvd.mp hmul_z
    have h2 : (((q₀ : ℤ) * (sgn * (d : ℤ)) - (3 : ℤ) ^ (m - v) * b : ℤ) : ZMod (2 ^ L)) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hdx]
      have hz : (((q₀ : ℤ) * (x : ℤ) - (3 : ℤ) ^ (m - v) * b : ℤ) : ZMod (2 ^ L)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hz
      simpa using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  have h2L_eq : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  have habs_lt : |(q₀ : ℤ) * (sgn * (d : ℤ)) - (3 : ℤ) ^ (m - v) * b| < ((2 ^ L : ℕ) : ℤ) := by
    have h1 : |(q₀ : ℤ) * (sgn * (d : ℤ))| < ((2 ^ (L - 1) : ℕ) : ℤ) := by
      have hs : |sgn| = 1 := by unfold sgn; split_ifs <;> norm_num
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hlt_r : 2 * (q₀ * d) < 2 ^ L := by
        have := hlt; simpa [mul_assoc] using this
      have hqd : q₀ * d < 2 ^ (L - 1) := by omega
      exact_mod_cast hqd
    have h2 : |(3 : ℤ) ^ (m - v) * b| < ((2 ^ (L - 1) : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (m - v)),
        show |b| = (b.natAbs : ℤ) by exact Int.abs_eq_natAbs b]
      have hsc : b.natAbs * 3 ^ (m - v) < 2 ^ (L - 1) := hsmall
      exact_mod_cast (by linarith [mul_comm (3 ^ (m - v)) b.natAbs] : 3 ^ (m - v) * b.natAbs < 2 ^ (L - 1))
    have htri := abs_sub ((q₀ : ℤ) * (sgn * (d : ℤ))) ((3 : ℤ) ^ (m - v) * b)
    have h2L_z : ((2 ^ L : ℕ) : ℤ) = 2 * ((2 ^ (L - 1) : ℕ) : ℤ) := by exact_mod_cast h2L_eq
    linarith
  have hzero : (q₀ : ℤ) * (sgn * (d : ℤ)) - (3 : ℤ) ^ (m - v) * b = 0 := by
    rcases hdvd with ⟨t, ht⟩
    have ht0 : t = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs hne
      have h2 : ((2 ^ L : ℕ) : ℤ) ≤ |(q₀ : ℤ) * (sgn * (d : ℤ)) - (3 : ℤ) ^ (m - v) * b| := by
        rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ))]
        nlinarith [show (0 : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) by positivity]
      linarith
    rw [ht, ht0, mul_zero]
  have hq_dvd_z : (q₀ : ℤ) ∣ (3 : ℤ) ^ (m - v) * b :=
    ⟨sgn * (d : ℤ), by linarith⟩
  have hq_dvd_n : q₀ ∣ 3 ^ (m - v) * b.natAbs := by
    have h := Int.natCast_dvd.mp hq_dvd_z
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hcop3 : Nat.Coprime q₀ (3 ^ (m - v)) :=
    Nat.Coprime.pow_right (m - v) ((Nat.prime_three.coprime_iff_not_dvd.mpr h3q).symm)
  have hq_dvd_b : q₀ ∣ b.natAbs := hcop3.dvd_of_dvd_mul_left hq_dvd_n
  have hq1 : q₀ ∣ 1 := by
    have := Nat.dvd_gcd hq_dvd_b (dvd_refl q₀)
    rwa [hcop.gcd_eq_one] at this
  have := Nat.le_of_dvd (by decide) hq1
  omega

/-! ## 2. Shifted Quiet-Streak Bound for General Odd Denominator `q` -/

private lemma streak_b_top_le_F_mul_odd_q {L_eff K_eff r_odd q b_pos : ℕ} {sgn : ℤ}
    (hLeff : 4 ≤ L_eff) (_hr_odd : Odd r_odd)
    (hq_odd : Odd q) (hq_lt : q < 2 ^ K_eff)
    (hb_odd : Odd b_pos) (hb_lt : b_pos < 2 ^ K_eff)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcong : (2 : ℤ) ^ L_eff ∣ ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
    {s : QuietStreakRec}
    (hs_a : 10 ≤ s.a_bot) (hs_b : 14 ≤ s.b_top) (hs_bL : s.b_top ≤ L_eff)
    (hs_m : 1 + s.m_bot ≤ L_eff) (hs_3 : 2 ^ K_eff < 3 ^ (1 + s.m_bot))
    (hs_nz : s.b_val ≠ 0) (hs_abs : |s.b_val| < (2 : ℤ) ^ (s.a_bot - 7))
    (hs_dvd : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ))) :
    (s.b_top : ℝ) ≤ ((C_2log : ℝ) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2) *
      ((K_eff : ℝ) + (s.a_bot : ℝ)) := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> decide
  set e : ℕ := 1 + s.m_bot
  set b' : ℤ := sgn * (q : ℤ) * s.b_val
  have hdvd_comb : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ e * b' - (b_pos : ℤ)) := by
    have h1 : (2 : ℤ) ^ s.b_top ∣ (q : ℤ) * ((3 : ℤ) ^ e * s.b_val - (r_odd : ℤ)) :=
      dvd_mul_of_dvd_right hs_dvd _
    have h2 : (2 : ℤ) ^ s.b_top ∣ ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) hs_bL).trans hcong
    have h3 : (2 : ℤ) ^ s.b_top ∣
        sgn * ((q : ℤ) * ((3 : ℤ) ^ e * s.b_val - (r_odd : ℤ)) +
               ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ))) :=
      dvd_mul_of_dvd_right (dvd_add h1 h2) _
    have heq : sgn * ((q : ℤ) * ((3 : ℤ) ^ e * s.b_val - (r_odd : ℤ)) +
        ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ))) = (3 : ℤ) ^ e * b' - (b_pos : ℤ) := by
      dsimp only [b']
      calc sgn * ((q : ℤ) * ((3 : ℤ) ^ e * s.b_val - (r_odd : ℤ)) +
            ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
          = (3 : ℤ) ^ e * (sgn * (q : ℤ) * s.b_val) - (sgn * sgn) * (b_pos : ℤ) := by ring
        _ = (3 : ℤ) ^ e * (sgn * (q : ℤ) * s.b_val) - (b_pos : ℤ) := by
            rw [hsgn_sq, one_mul]
    rwa [heq] at h3
  have hb'_odd : Odd b' := by
    have h2dvd : (2 : ℤ) ∣ ((3 : ℤ) ^ e * b' - (b_pos : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ s.b_top)).trans hdvd_comb
    have hbp_z : Odd (b_pos : ℤ) := by exact_mod_cast hb_odd
    have h3_z : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases h2dvd with ⟨w1, hw1⟩
    rcases hbp_z with ⟨u, hu⟩
    by_contra hnot
    rcases Int.not_odd_iff_even.mp hnot with ⟨w, hw⟩
    rcases h3_z with ⟨t, ht⟩
    have : 2 * w1 = 2 * ((2 * t + 1) * w - u) - 1 := by rw [ht, hw, hu] at hw1; linarith
    omega
  have hne : (3 : ℤ) ^ e * b' ≠ (b_pos : ℤ) := by
    intro heq
    have hnat : 3 ^ e * b'.natAbs = b_pos := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hq1 : 1 ≤ q := by rcases hq_odd with ⟨u, rfl⟩; omega
    have hb1 : 1 ≤ b'.natAbs := by
      dsimp only [b']; rw [Int.natAbs_mul, Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast]
      exact Nat.mul_pos hq1 (Int.natAbs_pos.mpr hs_nz)
    have hge : 3 ^ e ≤ b_pos := by rw [← hnat]; exact Nat.le_mul_of_pos_right _ hb1
    omega
  let H := K_eff + s.a_bot
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hb'_lt : b'.natAbs < 2 ^ H := by
    have hna : b'.natAbs = q * s.b_val.natAbs := by
      dsimp only [b']; rw [Int.natAbs_mul, Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast]
    rw [hna]
    have h1 : (s.b_val.natAbs : ℤ) < (2 : ℤ) ^ (s.a_bot - 7) := by
      simpa [Int.natCast_natAbs] using hs_abs
    have h2 : s.b_val.natAbs < 2 ^ (s.a_bot - 7) := by exact_mod_cast h1
    have h3 : q * s.b_val.natAbs < 2 ^ K_eff * 2 ^ (s.a_bot - 7) :=
      Nat.mul_lt_mul_of_lt_of_lt hq_lt h2
    rw [← pow_add] at h3
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by dsimp only [H]; omega))
  have hr_ltH : b_pos < 2 ^ H :=
    lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) (by dsimp only [H]; omega))
  have hval_ge : s.b_top ≤ padicValNat 2 ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs := by
    have hd_nat : 2 ^ s.b_top ∣ ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hdvd_comb)
    have hne_abs : ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [Nat.padicValNat_def]
    have hfac := (Nat.factorization_le_iff_dvd (by positivity) hne_abs).mpr hd_nat 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hfac
    simpa [Nat.factorization_def _ (by decide : Nat.Prime 2)] using hfac
  have h2log := unconditional_two_adic_two_log_three_pow_mul_sub_bound (e := e) (H := H)
    hb'_odd hb_odd hH1 hb'_lt hr_ltH hne
  have he_le : e ≤ L_eff + 4 := by dsimp only [e]; omega
  have hlog_mono : Real.log (max (e : ℝ) 4) ≤ Real.log ((L_eff + 4 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity)
      (max_le (by exact_mod_cast he_le) (by exact_mod_cast (by omega : 4 ≤ L_eff + 4)))
  have hlog_nn : 0 ≤ Real.log (max (e : ℝ) 4) :=
    Real.log_nonneg (by linarith [le_max_right (e : ℝ) 4])
  have hval_r : (s.b_top : ℝ) ≤ (padicValNat 2 ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hval_ge
  have hsq_le : (Real.log (max (e : ℝ) 4)) ^ 2 ≤ (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_mono 2
  have hHr : (H : ℝ) = (K_eff : ℝ) + (s.a_bot : ℝ) := by dsimp only [H]; push_cast; ring
  calc (s.b_top : ℝ)
      ≤ (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := hval_r.trans h2log
    _ ≤ (C_2log : ℝ) * ((K_eff : ℝ) + (s.a_bot : ℝ)) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2 := by
        rw [hHr]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = ((C_2log : ℝ) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2) * ((K_eff : ℝ) + (s.a_bot : ℝ)) := by ring

private lemma telescope_streaks_odd_q {L_eff K_eff r_odd q b_pos : ℕ} {sgn : ℤ}
    (hLeff : 4 ≤ L_eff) (hr_odd : Odd r_odd)
    (hq_odd : Odd q) (hq_lt : q < 2 ^ K_eff)
    (hb_odd : Odd b_pos) (hb_lt : b_pos < 2 ^ K_eff)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcong : (2 : ℤ) ^ L_eff ∣ ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
    (l : List QuietStreakRec)
    (hval : IsValidDisjointStreaks L_eff 14 K_eff r_odd l) :
    let F : ℝ := (C_2log : ℝ) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2
    (K_eff : ℝ) + (topOfQ l : ℝ) ≤ (3 * F) ^ l.length * ((K_eff : ℝ) + (gapBelowQ l : ℝ)) := by
  dsimp only
  set F : ℝ := (C_2log : ℝ) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlogL : (1 : ℝ) ≤ Real.log ((L_eff + 4 : ℕ) : ℝ) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L_eff + 4)))
    have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
    dsimp only [F]; nlinarith
  induction l with
  | nil => simp [topOfQ, gapBelowQ, spanSum]
  | cons s rest ih =>
      have hval_r : IsValidDisjointStreaks L_eff 14 K_eff r_odd rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hval_r
      have hs := hval.1 s (List.mem_cons_self ..)
      have hb_le : (s.b_top : ℝ) ≤ F * ((K_eff : ℝ) + (s.a_bot : ℝ)) :=
        streak_b_top_le_F_mul_odd_q hLeff hr_odd hq_odd hq_lt hb_odd hb_lt hsgn hcong
          hs.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      have ha_le : (s.a_bot : ℝ) ≤ (gapBelowQ (s :: rest) : ℝ) + (topOfQ rest : ℝ) := by
        exact_mod_cast a_bot_le_gap_add_topQ hval
      have hg_le : (gapBelowQ rest : ℝ) ≤ (gapBelowQ (s :: rest) : ℝ) := by
        exact_mod_cast gapBelowQ_tail_le hval
      have hpow_ge1 : (1 : ℝ) ≤ (3 * F) ^ rest.length := one_le_pow₀ (by linarith)
      have hih' : (K_eff : ℝ) + (topOfQ rest : ℝ) ≤
          (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) :=
        hih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change (K_eff : ℝ) + (s.b_top : ℝ) ≤
        (3 * F) ^ (rest.length + 1) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ))
      rw [pow_succ']
      have hg_nn : (0 : ℝ) ≤ (gapBelowQ (s :: rest) : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      have ht_nn : (0 : ℝ) ≤ (topOfQ rest : ℝ) := Nat.cast_nonneg _
      have hp_pos : (0 : ℝ) ≤ (3 * F) ^ rest.length := by positivity
      calc (K_eff : ℝ) + (s.b_top : ℝ)
          ≤ (K_eff : ℝ) + F * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ) + (topOfQ rest : ℝ)) := by
              nlinarith
        _ = (K_eff : ℝ) + F * (gapBelowQ (s :: rest) : ℝ) + F * ((K_eff : ℝ) + (topOfQ rest : ℝ)) := by ring
        _ ≤ (2 * F) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) +
            F * ((3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ))) := by
              nlinarith
        _ ≤ (2 * F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) +
            (F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) := by
              have : 2 * F ≤ 2 * F * (3 * F) ^ rest.length := le_mul_of_one_le_right (by linarith) hpow_ge1
              nlinarith
        _ = 3 * F * (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) := by ring

private lemma minLoud_log_bound_odd_q
    (L_eff K_eff r_odd q b_pos : ℕ) (sgn : ℤ) (t m : ℕ)
    (hLeff : 16 ≤ L_eff) (hr_odd : Odd r_odd)
    (hq_odd : Odd q) (hq_lt : q < 2 ^ K_eff)
    (hb_odd : Odd b_pos) (hb_lt : b_pos < 2 ^ K_eff) (hsgn : sgn = 1 ∨ sgn = -1)
    (hcong : (2 : ℤ) ^ L_eff ∣ ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
    (hKt : K_eff ≤ t) (ht_lt : t < L_eff) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    Real.log (((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)) ≤
      (((minLoud L_eff (L_eff - 14) r_odd t m : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L_eff + 4 : ℕ) : ℝ))) := by
  set t_stop := L_eff - 14
  set M := minLoud L_eff t_stop r_odd t m
  have hband : t_stop + 14 ≤ L_eff := by dsimp only [t_stop]; omega
  obtain ⟨streaks, hval, htop, hlen, hcov⟩ :=
    exists_quiet_streak_decomp_with_top_bound L_eff t_stop 14 K_eff r_odd hband le_rfl hr_odd t m hKt hle hmt
  have htel := telescope_streaks_odd_q (by omega : 4 ≤ L_eff) hr_odd hq_odd hq_lt hb_odd hb_lt hsgn hcong streaks hval
  set F : ℝ := (C_2log : ℝ) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2
  have hlogL : (1 : ℝ) < Real.log ((L_eff + 4 : ℕ) : ℝ) :=
    lt_of_lt_of_le log_four_gt_one_real
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L_eff + 4)))
  have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
  have hF_ge1 : (1 : ℝ) ≤ F := by dsimp only [F]; nlinarith
  have htop_le : topOfQ streaks ≤ L_eff - t := by
    cases streaks with
    | nil => simp [topOfQ]
    | cons s rs => exact htop s (List.mem_cons_self ..)
  have hsp_le : spanSum streaks ≤ topOfQ streaks := spanSum_le_topOfQ_of_valid hval
  have hgap_le : gapBelowQ streaks ≤ 8 * M + 37 := by dsimp only [gapBelowQ]; omega
  have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
    pow_le_pow_right₀ (by linarith) hlen
  have hLt_le : ((L_eff - t : ℕ) : ℝ) ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) := by
    have hsum_bd : ((L_eff - t : ℕ) : ℝ) ≤ (8 * (M : ℝ) + 37) + (topOfQ streaks : ℝ) := by
      exact_mod_cast (show L_eff - t ≤ (8 * M + 37) + topOfQ streaks by omega)
    have hK_bd : (K_eff : ℝ) + (gapBelowQ streaks : ℝ) ≤ (K_eff : ℝ) + 37 + 8 * (M : ℝ) := by
      have : (gapBelowQ streaks : ℝ) ≤ 8 * (M : ℝ) + 37 := by exact_mod_cast hgap_le
      linarith
    have h1 : (K_eff : ℝ) + (topOfQ streaks : ℝ) ≤
        (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) :=
      htel.trans (mul_le_mul hlen_pow hK_bd (by positivity) (by positivity))
    have h2 : (8 * (M : ℝ) + 37) ≤ (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : (K_eff : ℝ) + 37 + 8 * (M : ℝ) ≤ ((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
      have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
      have heq : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 2 * (6 * F) ^ (M + 1) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring]
      rw [heq, pow_succ' (6 * F) (M + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc ((L_eff - t : ℕ) : ℝ)
        ≤ (8 * (M : ℝ) + 37) + ((K_eff : ℝ) + (topOfQ streaks : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) K_eff]
      _ ≤ 2 * (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by linarith
      _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((K_eff : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
      _ ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiv : ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) ≤ (6 * F) ^ (M + 2) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlog := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < L_eff - t)) (by positivity)) hdiv
  rw [Real.log_pow] at hlog
  have hlog6F : Real.log (6 * F) =
      Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L_eff + 4 : ℕ) : ℝ)) := by
    have h1 : 6 * F = (6 * (C_2log : ℝ)) * (Real.log ((L_eff + 4 : ℕ) : ℝ)) ^ 2 := by
      dsimp only [F]; ring
    rw [h1, Real.log_mul (by unfold C_2log; norm_num) (pow_pos (by linarith) 2).ne', Real.log_pow]
    push_cast; ring
  rw [hlog6F] at hlog
  push_cast at hlog ⊢
  exact hlog

/-! ## 3. Quantitative Bound & Uniform Subexponential Odd Rational-Ray Vanishing -/

/-- **Theorem 1B (`0` Axioms):** Quantitative exponential decay bound for any odd rational
frequency `q * r = b` in `ZMod (2^L)` with `q < 2^K` and `b.natAbs < 2^K`. -/
theorem norm_ballotNu_odd_rational_le_exp
    {L K q : ℕ} {b : ℤ} {r : ZMod (2 ^ L)}
    (hK : 1 ≤ K) (hKL : 2 * K + 42 ≤ L) (hL64 : 64 ≤ L)
    (hq_odd : Odd q) (hq_lt : q < 2 ^ K)
    (hb1 : 1 ≤ b.natAbs) (hb_lt : b.natAbs < 2 ^ K)
    (hreq : (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L))) :
    ‖ballotNu 0 0 L r‖ ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hL_cong : (2 : ℤ) ^ L ∣ ((q : ℤ) * (r.val : ℤ) - b) := by
    have hz : (((q : ℤ) * (r.val : ℤ) - b : ℤ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hreq, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hr_ne0 : r.val ≠ 0 := by
    intro h0
    have hd : (2 : ℤ) ^ L ∣ b := by
      have : (2 : ℤ) ^ L ∣ -b := by simpa [h0] using hL_cong
      exact dvd_neg.mp this
    have hnat : 2 ^ L ∣ b.natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hd)
    have hle := Nat.le_of_dvd (by omega) hnat
    have : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨v, r_odd, hr_odd, hfac_r⟩ := nat_factor_two_pow_odd hr_ne0
  obtain ⟨vb, b_pos, hb_odd, hfac_b⟩ := nat_factor_two_pow_odd (by omega : b.natAbs ≠ 0)
  have hvb_lt : vb < L := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ b_pos := by rcases hb_odd with ⟨u, rfl⟩; omega
    have h2 : 2 ^ L ≤ b.natAbs := by
      rw [hfac_b]; exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ h1)
    have h3 : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hv_ltL : v < L := by
    have hrlt : r.val < 2 ^ L := ZMod.val_lt r
    by_contra hge; push Not at hge
    have h1 : 1 ≤ r_odd := by rcases hr_odd with ⟨u, rfl⟩; omega
    have h2 : 2 ^ L ≤ r.val := by
      rw [hfac_r]; exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ h1)
    omega
  have hv_eq : v = vb := by
    have hval_r : (r.val : ℤ) = (2 : ℤ) ^ v * (r_odd : ℤ) := by exact_mod_cast hfac_r
    have hprod_odd : Odd (q * r_odd) := hq_odd.mul hr_odd
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2d : (2 : ℤ) ^ (v + 1) ∣ ((q : ℤ) * (r.val : ℤ) - b) :=
        (pow_dvd_pow (2 : ℤ) (by omega : v + 1 ≤ L)).trans hL_cong
      have h2b : (2 : ℤ) ^ (v + 1) ∣ b := by
        have hd : 2 ^ (v + 1) ∣ b.natAbs := by
          rw [hfac_b]; exact (Nat.pow_dvd_pow 2 (by omega : v + 1 ≤ vb)).trans (dvd_mul_right _ _)
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have h2a : (2 : ℤ) ^ (v + 1) ∣ (q : ℤ) * (r.val : ℤ) := by
        have := dvd_add h2d h2b; simpa using this
      rw [hval_r] at h2a
      have hna : 2 ^ (v + 1) ∣ 2 ^ v * (q * r_odd) := by
        have : (q : ℤ) * ((2 : ℤ) ^ v * (r_odd : ℤ)) = ((2 ^ v * (q * r_odd) : ℕ) : ℤ) := by
          push_cast; ring
        rw [this] at h2a
        exact Int.natCast_dvd_natCast.mp h2a
      rw [pow_succ] at hna
      have h2o : 2 ∣ q * r_odd := Nat.dvd_of_mul_dvd_mul_left (by positivity) hna
      rcases hprod_odd with ⟨u, hu⟩; omega
    · have h2d : (2 : ℤ) ^ (vb + 1) ∣ ((q : ℤ) * (r.val : ℤ) - b) :=
        (pow_dvd_pow (2 : ℤ) (by omega : vb + 1 ≤ L)).trans hL_cong
      have h2a : (2 : ℤ) ^ (vb + 1) ∣ (q : ℤ) * (r.val : ℤ) := by
        rw [hval_r]
        have : (q : ℤ) * ((2 : ℤ) ^ v * (r_odd : ℤ)) = (2 : ℤ) ^ v * ((q : ℤ) * (r_odd : ℤ)) := by ring
        rw [this]
        exact (pow_dvd_pow (2 : ℤ) (by omega : vb + 1 ≤ v)).trans (dvd_mul_right _ _)
      have h2b : (2 : ℤ) ^ (vb + 1) ∣ b := by
        have := dvd_sub h2a h2d; simpa using this
      have hnb : 2 ^ (vb + 1) ∣ b.natAbs :=
        Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using h2b)
      rw [hfac_b, pow_succ] at hnb
      have h2o : 2 ∣ b_pos := Nat.dvd_of_mul_dvd_mul_left (by positivity) hnb
      rcases hb_odd with ⟨u, hu⟩; omega
  have hv_lt : v < K := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ b_pos := by rcases hb_odd with ⟨u, rfl⟩; omega
    have h2 : 2 ^ K ≤ b.natAbs := by
      rw [hfac_b, ← hv_eq]
      exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ h1)
    omega
  let sgn : ℤ := if 0 ≤ b then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by unfold sgn; split_ifs <;> simp
  have hb_eq : b = (2 : ℤ) ^ v * (sgn * (b_pos : ℤ)) := by
    have hna : b = sgn * (b.natAbs : ℤ) := by
      unfold sgn; split_ifs with h0
      · simp [Int.natAbs_of_nonneg h0]
      · have := Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0); linarith
    rw [hna, hfac_b, ← hv_eq]; push_cast; ring
  let L_eff := L - v
  let K_eff := K - v
  let t_stop := L_eff - 14
  have hL_eq : L = L_eff + v := by dsimp only [L_eff]; omega
  have hb_pos_lt : b_pos < 2 ^ K_eff := by
    have : 2 ^ v * b_pos < 2 ^ v * 2 ^ K_eff := by
      rw [← pow_add, show v + K_eff = K by dsimp only [K_eff]; omega, hv_eq, ← hfac_b]
      exact hb_lt
    exact Nat.lt_of_mul_lt_mul_left this
  have hq_lt_eff : q < 2 ^ K := hq_lt
  have hcong_eff : (2 : ℤ) ^ L_eff ∣ ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)) := by
    have hmul : (2 : ℤ) ^ v * (2 : ℤ) ^ L_eff ∣
        (2 : ℤ) ^ v * ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)) := by
      rw [← pow_add, show v + L_eff = L by dsimp only [L_eff]; omega]
      have hfac_eq : (2 : ℤ) ^ v * ((q : ℤ) * (r_odd : ℤ) - sgn * (b_pos : ℤ)) =
          (q : ℤ) * (r.val : ℤ) - b := by
        rw [hb_eq, hfac_r]; push_cast; ring
      rwa [hfac_eq]
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).mp hmul
  have hr_cast : r = ((r.val : ℤ) : ZMod (2 ^ L)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hstep1 : ‖ballotNu 0 0 L r‖ ≤ ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd := by
    rw [hr_cast]
    exact norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop (r.val : ℤ)
      (Nat.pos_of_ne_zero hr_ne0) v r_odd hfac_r hL_eq
  have hlogD_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
    have hC1 : (1 : ℝ) < 6 * (C_2log : ℝ) := by unfold C_2log; norm_num
    have hlogL : (1 : ℝ) < Real.log ((L + 4 : ℕ) : ℝ) :=
      lt_of_lt_of_le log_four_gt_one_real
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + 4)))
    linarith [Real.log_pos hC1, Real.log_pos hlogL]
  have hstep2 : ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)) := by
    refine ballotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r_odd K _
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega)
      (by dsimp only [t_stop, L_eff]; omega) (fun t m ht_lo ht_hi hle hmt => ?_)
      K 0 0 (by omega) (by omega) (by decide) (by omega)
    have hsup := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r_odd
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega) t m hle
    have hb_ltK : b_pos < 2 ^ K := lt_of_lt_of_le hb_pos_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le K v))
    have hmb := minLoud_log_bound_odd_q L_eff K r_odd q b_pos sgn t m
      (by dsimp only [L_eff]; omega) hr_odd hq_odd hq_lt_eff hb_odd hb_ltK hsgn hcong_eff ht_lo
      (by dsimp only [L_eff]; omega) hle hmt
    have hD_mono : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L_eff + 4 : ℕ) : ℝ)) ≤
        Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
      have hlogLeff : (1 : ℝ) < Real.log ((L_eff + 4 : ℕ) : ℝ) :=
        lt_of_lt_of_le log_four_gt_one_real
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by dsimp only [L_eff]; omega : 4 ≤ L_eff + 4)))
      have hll : Real.log (Real.log ((L_eff + 4 : ℕ) : ℝ)) ≤ Real.log (Real.log ((L + 4 : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith)
          (Real.log_le_log (by exact_mod_cast (by dsimp only [L_eff]; omega : 0 < L_eff + 4))
            (by exact_mod_cast (by dsimp only [L_eff]; omega : L_eff + 4 ≤ L + 4)))
      linarith
    have hratio_mono : ((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) ≤
        ((L_eff - t : ℕ) : ℝ) / ((K : ℝ) + 37) :=
      div_le_div_of_nonneg_right
        (by exact_mod_cast (show L - 2 * K - 4 ≤ L_eff - t by
          dsimp only [L_eff]; omega))
        (by positivity)
    have hlog_mono : Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
        Real.log (((L_eff - t : ℕ) : ℝ) / ((K : ℝ) + 37)) :=
      Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < L - 2 * K - 4)) (by positivity)) hratio_mono
    have hm_ge : Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2 ≤
        ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) := by
      have h1 : Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
          (((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) + 2) *
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) :=
        (hlog_mono.trans hmb).trans (mul_le_mul_of_nonneg_left hD_mono (by positivity))
      linarith [(div_le_iff₀ hlogD_pos).mpr h1]
    have hlam_eq : lamBal ^ minLoud L_eff t_stop r_odd t m =
        Real.exp (-(Real.log (1 / lamBal)) * ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ)) := by
      conv_lhs => rw [← Real.exp_log lamBal_pos]
      rw [← Real.exp_nat_mul]; congr 1; rw [one_div, Real.log_inv]; ring
    rw [hlam_eq] at hsup
    have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
      Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
    exact hsup.trans (Real.exp_le_exp.mpr (by nlinarith only [hlog_inv_pos, hm_ge]))
  exact hstep1.trans hstep2

/-- **Theorem 1C (`0` Axioms):** Uniform subexponential / quasi-linear odd rational-ray
vanishing directly on the actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_subexp_odd_rational_ray_vanishing
    (K : ℕ → ℕ) (hK1 : ∀ L : ℕ, 1 ≤ K L)
    (hgrowth : Filter.Tendsto
      (fun L : ℕ => Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ)))
      Filter.atTop Filter.atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
      ∀ q : ℕ, Odd q → q < 2 ^ K L →
      ∀ b : ℤ, b ≠ 0 → b.natAbs < 2 ^ K L →
      ∀ r : ZMod (2 ^ L), (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L)) →
        ‖ballotNu 0 0 L r‖ < ε := by
  intro ε hε
  have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  have hK_small : ∀ᶠ L : ℕ in Filter.atTop, 4 * K L + 100 ≤ L := by
    have hratio := hgrowth.eventually_gt_atTop (4 : ℝ)
    have hll_ev : ∀ᶠ L : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.log (Real.log (L : ℝ)) :=
      tendsto_log_log_atTop.eventually_ge_atTop 2
    filter_upwards [Filter.eventually_ge_atTop 200, hratio, hll_ev] with L hL200 hrat hll
    have hlog_gt : (8 : ℝ) < Real.log ((L : ℝ) / ((K L : ℝ) + 1)) := by
      have hll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith
      nlinarith [(lt_div_iff₀ hll_pos).mp hrat]
    have hdiv_gt : (8 : ℝ) < (L : ℝ) / ((K L : ℝ) + 1) := by
      have hpos : 0 < (L : ℝ) / ((K L : ℝ) + 1) := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hmul : 8 * ((K L : ℝ) + 1) < (L : ℝ) := (lt_div_iff₀ (by positivity)).mp hdiv_gt
    have hnat : 8 * (K L + 1) < L := by exact_mod_cast hmul
    omega
  have hquot_top : Filter.Tendsto
      (fun L : ℕ =>
        Real.log (((L - 2 * K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)
      Filter.atTop Filter.atTop := by
    have hC_pos : 0 < Real.log (6 * (C_2log : ℝ)) :=
      Real.log_pos (by unfold C_2log; norm_num)
    have hll_ev : ∀ᶠ L : ℕ in Filter.atTop,
        Real.log (6 * (C_2log : ℝ)) ≤ 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) :=
      ((tendsto_log_log_atTop.comp (Filter.tendsto_add_atTop_nat 4)).eventually_ge_atTop
        (Real.log (6 * (C_2log : ℝ)) / 2)).mono fun L hL => by
          dsimp only [Function.comp_apply] at hL; linarith
    have hll_pos : ∀ᶠ L : ℕ in Filter.atTop, 0 < Real.log (Real.log ((L : ℝ))) :=
      tendsto_log_log_atTop.eventually_gt_atTop 0
    have hll_le : ∀ᶠ L : ℕ in Filter.atTop,
        Real.log (Real.log ((L + 4 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (L : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 64, hll_pos] with L hL hlp
      have hlogL_ge : (1 : ℝ) < Real.log (L : ℝ) :=
        lt_of_lt_of_le log_four_gt_one_real
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L)))
      have hsq_ge : (L + 4 : ℕ) ≤ L ^ 2 := by nlinarith
      have h1 : Real.log ((L + 4 : ℕ) : ℝ) ≤ 2 * Real.log (L : ℝ) := by
        calc Real.log ((L + 4 : ℕ) : ℝ)
            ≤ Real.log (((L ^ 2 : ℕ) : ℝ)) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < L + 4)) (by exact_mod_cast hsq_ge)
          _ = 2 * Real.log (L : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
      have h2 : Real.log (Real.log ((L + 4 : ℕ) : ℝ)) ≤ Real.log (2 * Real.log (L : ℝ)) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < L + 4))) h1
      have h3 : Real.log (2 * Real.log (L : ℝ)) = Real.log 2 + Real.log (Real.log (L : ℝ)) :=
        Real.log_mul (by norm_num) (by linarith)
      have hlog2_le : Real.log 2 ≤ Real.log (Real.log (L : ℝ)) := by
        have h4 : (4 : ℝ) ≤ Real.log (L : ℝ) := by
          have h1 : Real.log (64 : ℝ) ≤ Real.log (L : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hL)
          have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_two_gt_d9]
        have h2 : (2 : ℝ) ≤ Real.log (L : ℝ) := by linarith
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2]
      linarith
    have hlow : ∀ᶠ L : ℕ in Filter.atTop,
        (1 / 16 : ℝ) * (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ))) - 2 ≤
          Real.log (((L - 2 * K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2 := by
      filter_upwards [Filter.eventually_ge_atTop 200, hK_small, hll_ev, hll_pos, hll_le,
        tendsto_log_log_atTop.eventually_ge_atTop (1 : ℝ),
        hgrowth.eventually_ge_atTop (2 * Real.log 74)] with L hL hKs hll hllp hlll hll1 hgr
      have hlog_big : 2 * Real.log 74 ≤ Real.log ((L : ℝ) / ((K L : ℝ) + 1)) := by
        have h1 : 2 * Real.log 74 * Real.log (Real.log (L : ℝ)) ≤ Real.log ((L : ℝ) / ((K L : ℝ) + 1)) :=
          (le_div_iff₀ hllp).mp hgr
        have hlog74_pos : 0 < Real.log 74 := Real.log_pos (by norm_num)
        nlinarith only [h1, hll1, hlog74_pos]
      have hnum_ge : Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / 2 ≤
          Real.log (((L - 2 * K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) := by
        have hrat_ge : ((L : ℝ) / ((K L : ℝ) + 1)) / 74 ≤ ((L - 2 * K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37) := by
          have hL_half : (L : ℝ) / 2 ≤ ((L - 2 * K L - 4 : ℕ) : ℝ) := by
            have : L ≤ 2 * (L - 2 * K L - 4) := by omega
            have hr : (L : ℝ) ≤ 2 * ((L - 2 * K L - 4 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hK_le : (K L : ℝ) + 37 ≤ 37 * ((K L : ℝ) + 1) := by
            have := Nat.cast_nonneg (α := ℝ) (K L); linarith
          calc ((L : ℝ) / ((K L : ℝ) + 1)) / 74
              = ((L : ℝ) / 2) / (37 * ((K L : ℝ) + 1)) := by
                  have hKpos : (K L : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hKpos]; ring
            _ ≤ ((L - 2 * K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37) :=
                div_le_div₀ (by positivity) hL_half (by positivity) hK_le
        have hsq_pos : 0 < (L : ℝ) / ((K L : ℝ) + 1) := by positivity
        have hstep : Real.log (((L : ℝ) / ((K L : ℝ) + 1)) / 74) =
            Real.log ((L : ℝ) / ((K L : ℝ) + 1)) - Real.log 74 :=
          Real.log_div hsq_pos.ne' (by norm_num)
        have hmono := Real.log_le_log (by positivity) hrat_ge
        linarith
      have hden_le : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) ≤
          8 * Real.log (Real.log (L : ℝ)) := by linarith
      have hden_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
        have hl4_pos : 0 < Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
          have h1 : Real.log (L : ℝ) ≤ Real.log ((L + 4 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast (by omega : L ≤ L + 4))
          have h2 : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
          exact lt_of_lt_of_le hllp (Real.log_le_log h2 h1)
        linarith [Real.log_pos (by unfold C_2log; norm_num : (1 : ℝ) < 6 * (C_2log : ℝ))]
      have hdiv := div_le_div₀
        (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 74)])
        hnum_ge hden_pos hden_le
      have heq : (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / 2) / (8 * Real.log (Real.log (L : ℝ))) =
          (1 / 16 : ℝ) * (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ))) := by ring
      linarith
    have hrhs : Filter.Tendsto
        (fun L : ℕ => (1 / 16 : ℝ) * (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ))) - 2)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ (-2) (hgrowth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 16))
    exact Filter.tendsto_atTop_mono' Filter.atTop hlow hrhs
  have hexp_lt : ∀ᶠ L : ℕ in Filter.atTop,
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - 2 * K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)) < ε := by
    have hbot := hquot_top.const_mul_atTop_of_neg (neg_lt_zero.mpr hlog_inv_pos)
    exact (Real.tendsto_exp_atBot.comp hbot).eventually (gt_mem_nhds hε)
  filter_upwards [Filter.eventually_ge_atTop 64, hK_small, hexp_lt] with L hL64 hKs hlt q hq hq_lt b hb hb_lt r hreq
  exact (norm_ballotNu_odd_rational_le_exp (hK1 L) (by omega) hL64 hq hq_lt
    (Int.natAbs_pos.mpr hb) hb_lt hreq).trans_lt hlt

/-- **Corollary 1D (`0` Axioms):** Fixed odd `q ≥ 1` and nonzero `b : ℤ` rational-frequency
ballot Fourier vanishing directly on actual unweighted `C_L`. -/
theorem unconditional_odd_rational_freq_ballot_vanishing
    (q : ℕ) (hq : Odd q) (b : ℤ) (hb : b ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
      ∀ r : ZMod (2 ^ L), (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L)) →
        ‖ballotNu 0 0 L r‖ < ε := by
  let K₀ : ℕ := max q b.natAbs + 1
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀]; omega
  have hq_lt : q < 2 ^ K₀ :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by dsimp only [K₀]; omega))
  have hb_lt : b.natAbs < 2 ^ K₀ :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by dsimp only [K₀]; omega))
  have hgrowth : Filter.Tendsto
      (fun L : ℕ => Real.log ((L : ℝ) / ((K₀ : ℝ) + 1)) / Real.log (Real.log (L : ℝ)))
      Filter.atTop Filter.atTop := by
    have hlow : ∀ᶠ L : ℕ in Filter.atTop,
        (1 / 2 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
          Real.log ((L : ℝ) / ((K₀ : ℝ) + 1)) / Real.log (Real.log (L : ℝ)) := by
      have hll_pos := tendsto_log_log_atTop.eventually_gt_atTop 0
      have hsqrt_top : Filter.Tendsto (fun L : ℕ => Real.sqrt (L : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop 16, hll_pos,
        hsqrt_top.eventually_ge_atTop ((K₀ : ℝ) + 1)] with L hL hllp hsq
      have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hrat : Real.sqrt (L : ℝ) ≤ (L : ℝ) / ((K₀ : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq2 : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLp.le
        nlinarith only [hsq, hsq2, Real.sqrt_nonneg (L : ℝ)]
      have hl := Real.log_le_log (Real.sqrt_pos.mpr hLp) hrat
      rw [Real.log_sqrt hLp.le] at hl
      have hdiv := div_le_div_of_nonneg_right hl hllp.le
      rw [show Real.log (L : ℝ) / 2 / Real.log (Real.log (L : ℝ)) =
        (1 / 2 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) by ring] at hdiv
      exact hdiv
    exact Filter.tendsto_atTop_mono' Filter.atTop hlow
      (tendsto_log_div_log_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  intro ε hε
  filter_upwards [unconditional_subexp_odd_rational_ray_vanishing (fun _ => K₀) (fun _ => hK₀) hgrowth ε hε]
    with L hL r hreq
  exact hL q hq hq_lt b hb hb_lt r hreq

end

end CollatzAnalytic.SubexpOddRationalRayVanishingBase

/- APAF Bioinformatics | SubexpOddRationalRayVanishingBase.lean | Approved | 2026-12-20 -/
