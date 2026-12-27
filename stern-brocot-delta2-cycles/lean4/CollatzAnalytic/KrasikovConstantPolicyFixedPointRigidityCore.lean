/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityBase

/-!
# Constant-Policy Fixed-Point Rigidity Core (`SB #697` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports), building on `KrasikovConstantPolicyFixedPointRigidityBase` (`SB #682` + `SB #668`):

1. **Certified small-prime `k = 1` periods (Theorem Family 1):**
   Universal `B ≥ 2` periodicity of `k1LiftDigit`: `p = 3` (`D_3 = 2`, period `1`), `p = 5`
   (`D_5 = 24`, period `2`), `p = 7` (`D_7 = 20`, period `4`, digits `(1, 3, 2, 0)_7`).
2. **Fermat-prime all-`1` constant-policy rigidity (Theorem Family 2):**
   For every odd prime `p = 2^m + 1` with `orderOf (2 : ZMod p) = 2 * m`, `u_{*, B} = (p^B - 1)/(p - 1)`
   lifts with constant digit `j₀ = 1`, giving `ρ ≥ p (1 - 2^(-α)) 2^(-(m - 1) α)` (and the cyclic-scan
   boost), which equals `1 + 1 / 2^m > 1` at `α = 1`, with explicit `p = 3` (`α > log_2(3/2)`) and
   `p = 5` quadratic-interval corollaries.
3. **`SB #668` sharpness & rational `3`-cycle witness (Theorem Family 3):**
   At `p = 3, c = 1, α = 1, B = 2`, the three constant policies `j₀ ∈ {0, 1, 2}` have exact values
   `{8/7, 11/7, 2/7}` (mean `1`, min `2/7` at `j₀ = 2`), contrasted with `SB #668`'s `k ≤ B - 1`
   policy independence. At `p = 3, c = 1, B = 6, j₀ = 2`, `{10, 76, 175} ⊂ E_5` lifts to
   `{-233, -167, -68} (mod 729)` forming a `3`-cycle with `(j, k) ∈ {(0, 2), (1, 1), (1, 1)}`,
   giving `μ ≥ 3 (1 - 2^(-α)) 2^(-α / 3)` (exceeding `1` at `α = 1, 3/2, 2`).
4. **Principal bundle:** `krasikov_constant_policy_fixed_point_rigidity_core`.
-/

namespace CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase
open CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityBase

/-! ## 1. Certified Small-Prime `k = 1` Periods (`p = 3, 5, 7`, All `B ≥ 2`) -/

/-- Exact period-`T` digit formula for `k1LiftDigit p B` whenever `k1Denom p * A + 1 = p^T`. -/
lemma k1_lift_digit_of_period {p A T B : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hT : 1 ≤ T) (hA_lt : A < p ^ T)
    (hDA : k1Denom p * A + 1 = p ^ T) (hB : 2 ≤ B) :
    k1LiftDigit p B = (A / p ^ ((B - 1) % T)) % p := by
  set D := k1Denom p
  have hgeom : ∀ n : ℕ, (p ^ T - 1) * ∑ s ∈ Finset.range n, p ^ (T * s) + 1 = p ^ (T * n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hpT : 1 ≤ p ^ T := Nat.one_le_pow _ _ hp.pos
        have hstep : (p ^ T - 1) * p ^ (T * n) + p ^ (T * n) = p ^ (T * (n + 1)) := by
          rw [show T * (n + 1) = T + T * n by ring, pow_add]; zify [hpT]; ring
        omega
  set u : ℕ → ℕ := fun k => (A * ∑ s ∈ Finset.range ((k + T - 1) / T), p ^ (T * s)) % p ^ k
  have hu_eq : ∀ k : ℕ, 1 ≤ k → k1FixedPoint p k = u k := fun k hk => by
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    set n := (k + T - 1) / T
    have hge_k : k ≤ T * n := by
      have hd : T * n + (k + T - 1) % T = k + T - 1 := Nat.div_add_mod (k + T - 1) T
      have hr := Nat.mod_lt (k + T - 1) (by omega : 0 < T); omega
    have hmul : D * (A * ∑ s ∈ Finset.range n, p ^ (T * s)) + 1 = p ^ (T * n) := by
      rw [← mul_assoc, show D * A = p ^ T - 1 by omega]; exact hgeom n
    have hinv_u : (D : ZMod (p ^ k)) * (u k : ZMod (p ^ k)) = -1 := by
      rw [show (u k : ZMod (p ^ k)) =
            ((A * ∑ s ∈ Finset.range n, p ^ (T * s) : ℕ) : ZMod (p ^ k)) from ZMod.natCast_mod _ _,
          ← Nat.cast_mul]
      have hz : ((D * (A * ∑ s ∈ Finset.range n, p ^ (T * s)) + 1 : ℕ) : ZMod (p ^ k)) = 0 := by
        rw [hmul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p hge_k)
      push_cast at hz; push_cast; linear_combination hz
    have hunit : IsUnit (D : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((k1_denom_mod_p_eq_neg_one hp hp_odd).2.pow_right k)
    have hnat : k1FixedPoint p k ≡ u k [MOD p ^ k] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (hunit.mul_left_cancel ((k1FixedPoint_mul_denom (B := k) hp hp_odd).trans hinv_u.symm))
    change k1FixedPoint p k % p ^ k = u k % p ^ k at hnat
    have hlt_fp : k1FixedPoint p k < p ^ k := by unfold k1FixedPoint; exact ZMod.val_lt _
    rwa [Nat.mod_eq_of_lt hlt_fp, Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos k))] at hnat
  have hS : ∀ k : ℕ, 1 ≤ k →
      u k = A * ∑ s ∈ Finset.range ((k - 1) / T), p ^ (T * s) +
        (A % p ^ ((k - 1) % T + 1)) * p ^ (T * ((k - 1) / T)) := fun k hk => by
    set qk := (k - 1) / T
    set rk := (k - 1) % T
    have hdiv : T * qk + rk = k - 1 := Nat.div_add_mod (k - 1) T
    have hrk : rk < T := Nat.mod_lt _ (by omega)
    have hk_eq : k = T * qk + (rk + 1) := by omega
    have hn_eq : (k + T - 1) / T = qk + 1 := by
      have harg : k + T - 1 = T * (qk + 1) + rk := by rw [Nat.mul_succ]; omega
      rw [harg, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrk, add_zero]
    change (A * ∑ s ∈ Finset.range ((k + T - 1) / T), p ^ (T * s)) % p ^ k = _
    rw [hn_eq, Finset.sum_range_succ, mul_add]
    set pref := A * ∑ s ∈ Finset.range qk, p ^ (T * s)
    have hpref_lt : pref < p ^ (T * qk) := by
      have hg := hgeom qk
      have hmul := Nat.mul_le_mul_right (∑ s ∈ Finset.range qk, p ^ (T * s))
        (by omega : A ≤ p ^ T - 1)
      omega
    have hsplitA : A = A / p ^ (rk + 1) * p ^ (rk + 1) + A % p ^ (rk + 1) :=
      (Nat.div_add_mod' A (p ^ (rk + 1))).symm
    have hpk_eq : p ^ k = p ^ (rk + 1) * p ^ (T * qk) := by rw [hk_eq, pow_add, mul_comm]
    have hterm : pref + A * p ^ (T * qk) =
        (pref + A % p ^ (rk + 1) * p ^ (T * qk)) + A / p ^ (rk + 1) * p ^ k := by
      calc pref + A * p ^ (T * qk)
          = pref + (A / p ^ (rk + 1) * p ^ (rk + 1) + A % p ^ (rk + 1)) * p ^ (T * qk) := by
              rw [← hsplitA]
        _ = (pref + A % p ^ (rk + 1) * p ^ (T * qk)) +
              A / p ^ (rk + 1) * (p ^ (rk + 1) * p ^ (T * qk)) := by ring
        _ = _ := by rw [← hpk_eq]
    have hrem_lt : pref + A % p ^ (rk + 1) * p ^ (T * qk) < p ^ k := by
      rw [hpk_eq]
      have hmul := Nat.mul_le_mul_right (p ^ (T * qk)) (Nat.mod_lt A (pow_pos hp.pos (rk + 1)))
      linarith
    rw [hterm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  unfold k1LiftDigit
  rw [hu_eq B (by omega), hu_eq (B - 1) (by omega), hS B (by omega), hS (B - 1) (by omega)]
  set q := (B - 1) / T
  set r := (B - 1) % T
  have hB1 : T * q + r = B - 1 := Nat.div_add_mod (B - 1) T
  have hr_lt : r < T := Nat.mod_lt _ (by omega)
  by_cases hwrap : r = 0
  · have hq_pos : 0 < q := by
      by_contra h0; push Not at h0; interval_cases q; simp at hB1; omega
    have hB2_eq : B - 1 - 1 = T * (q - 1) + (T - 1) := by
      have : T * q = T * (q - 1) + T := by
        calc T * q = T * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq_pos]
          _ = T * (q - 1) + T := by ring
      omega
    have hqB2 : (B - 1 - 1) / T = q - 1 := by
      rw [hB2_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hrB2 : (B - 1 - 1) % T = T - 1 := by
      rw [hB2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hqB2, hrB2, show T - 1 + 1 = T by omega, Nat.mod_eq_of_lt hA_lt,
        hwrap, pow_zero, Nat.div_one, show 0 + 1 = 1 by omega, pow_one]
    have hsum_step : A * ∑ s ∈ Finset.range q, p ^ (T * s) =
        A * ∑ s ∈ Finset.range (q - 1), p ^ (T * s) + A * p ^ (T * (q - 1)) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [hsum_step, show p ^ (B - 1) = p ^ (T * q) by rw [← hB1, hwrap, add_zero],
        add_comm (A * ∑ s ∈ Finset.range (q - 1), p ^ (T * s) + A * p ^ (T * (q - 1))),
        Nat.add_sub_cancel, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  · have hB2_eq : B - 1 - 1 = T * q + (r - 1) := by omega
    have hqB2 : (B - 1 - 1) / T = q := by
      rw [hB2_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hrB2 : (B - 1 - 1) % T = r - 1 := by
      rw [hB2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hqB2, hrB2, show r - 1 + 1 = r by omega]
    have hmod_step : A % p ^ (r + 1) = (A / p ^ r) % p * p ^ r + A % p ^ r := by
      have h1 := (Nat.div_add_mod' (A % (p ^ r * p)) (p ^ r)).symm
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
      rwa [pow_succ]
    rw [hmod_step, show p ^ (B - 1) = p ^ r * p ^ (T * q) by rw [← hB1, pow_add, mul_comm]]
    have hrew : A * ∑ s ∈ Finset.range q, p ^ (T * s) +
        ((A / p ^ r) % p * p ^ r + A % p ^ r) * p ^ (T * q) -
        (A * ∑ s ∈ Finset.range q, p ^ (T * s) + A % p ^ r * p ^ (T * q)) =
        (A / p ^ r) % p * (p ^ r * p ^ (T * q)) := by
      have : ((A / p ^ r) % p * p ^ r + A % p ^ r) * p ^ (T * q) =
          A % p ^ r * p ^ (T * q) + (A / p ^ r) % p * (p ^ r * p ^ (T * q)) := by ring
      rw [this, ← add_assoc, Nat.add_sub_cancel_left]
    rw [hrew, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _))]

theorem k1_lift_digit_p3 {B : ℕ} (hB : 2 ≤ B) : k1Denom 3 = 2 ∧ k1LiftDigit 3 B = 1 := by
  have hd : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hD : k1Denom 3 = 2 := by unfold k1Denom; rw [hd]; norm_num
  refine ⟨hD, ?_⟩
  rw [k1_lift_digit_of_period (p := 3) (A := 1) (T := 1) (by decide) (by decide) (by decide)
    (by decide) (by rw [hD]; norm_num) hB, Nat.mod_one, pow_zero]
  norm_num

theorem k1_lift_digit_p5 {B : ℕ} (hB : 2 ≤ B) : k1Denom 5 = 24 ∧ k1LiftDigit 5 B = B % 2 := by
  have hd : orderOf (2 : ZMod 5) = 4 := by
    have hdv := orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 5) ^ 4 = 1)
    have hpos := orderOf_two_mod_p_pos (by decide : Nat.Prime 5) (by decide)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hdv
    have hne : ∀ k ∈ ({1, 2} : Finset ℕ), orderOf (2 : ZMod 5) ≠ k := fun k hk h => by
      have hp1 := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact absurd hp1 (by decide)
    have hne3 : orderOf (2 : ZMod 5) ≠ 3 := fun h => by rw [h] at hdv; exact absurd hdv (by decide)
    have hne1 := hne 1 (by simp); have hne2 := hne 2 (by simp); omega
  have hD : k1Denom 5 = 24 := by unfold k1Denom; rw [hd]; norm_num
  refine ⟨hD, ?_⟩
  rw [k1_lift_digit_of_period (p := 5) (A := 1) (T := 2) (by decide) (by decide) (by decide)
    (by decide) (by rw [hD]; norm_num) hB]
  rcases (by omega : (B - 1) % 2 = 0 ∨ (B - 1) % 2 = 1) with h | h <;> rw [h] <;> omega

theorem k1_lift_digit_p7 {B : ℕ} (hB : 2 ≤ B) :
    k1Denom 7 = 20 ∧ k1LiftDigit 7 B = (120 / 7 ^ ((B - 1) % 4)) % 7 := by
  have hd : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hD : k1Denom 7 = 20 := by unfold k1Denom; rw [hd]; norm_num
  exact ⟨hD, k1_lift_digit_of_period (p := 7) (A := 120) (T := 4) (by decide) (by decide)
    (by decide) (by decide) (by rw [hD]; norm_num) hB⟩

/-! ## 2. Theorem Family 2: Fermat-Prime All-`1` Constant-Policy Rigidity -/

/-- All-`1` base-`p` residue `u_{*, B} := (p^B - 1) / (p - 1) = ∑_{s < B} p^s`. -/
def fermatAllOnes (p B : ℕ) : ℕ := (p ^ B - 1) / (p - 1)

lemma fermatAllOnes_mul_pred {p B : ℕ} :
    (p - 1) * fermatAllOnes p B = p ^ B - 1 := by
  unfold fermatAllOnes
  exact Nat.mul_div_cancel' (by
    have h1 : p - 1 ∣ p ^ B - 1 := by
      have := Nat.sub_dvd_pow_sub_pow p 1 B; simpa using this
    exact h1)

lemma fermatAllOnes_succ {p B : ℕ} (hp : 2 ≤ p) :
    fermatAllOnes p (B + 1) = fermatAllOnes p B + p ^ B := by
  have h1 := fermatAllOnes_mul_pred (p := p) (B := B + 1)
  have h2 := fermatAllOnes_mul_pred (p := p) (B := B)
  have hpB : 1 ≤ p ^ B := Nat.one_le_pow _ _ (by omega)
  have hpB1 : 1 ≤ p ^ B * p := by
    have := Nat.one_le_pow (B + 1) p (by omega); rwa [pow_succ] at this
  have heq : (p - 1) * fermatAllOnes p (B + 1) = (p - 1) * (fermatAllOnes p B + p ^ B) := by
    rw [h1, mul_add, h2, pow_succ]
    zify [show 1 ≤ p by omega, hpB, hpB1]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) heq

lemma fermatAllOnes_mem_entryBand {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    fermatAllOnes p B ∈ entryBand p 1 B := by
  have hmul := fermatAllOnes_mul_pred (p := p) (B := B)
  have hpB : 1 ≤ p ^ B := Nat.one_le_pow _ _ hp.pos
  have hlt : fermatAllOnes p B < p ^ B := by
    have : (p - 1) * fermatAllOnes p B < (p - 1) * p ^ B := by
      rw [hmul]; have : 1 ≤ (p - 1) * p ^ B := Nat.mul_pos (by have := hp.two_le; omega) hpB
      have hge : p ^ B ≤ (p - 1) * p ^ B := Nat.le_mul_of_pos_left _ (by have := hp.two_le; omega)
      omega
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  have hmod1 : (fermatAllOnes p B : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    have hz : (((p - 1) * fermatAllOnes p B + 1 : ℕ) : ZMod p) = 0 := by
      rw [hmul, Nat.sub_add_cancel hpB]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p (by omega))
    push_cast [Nat.cast_sub hp.one_le] at hz
    rw [ZMod.natCast_self, zero_sub] at hz
    have hu1 : (fermatAllOnes p B : ZMod p) = 1 := by linear_combination -hz
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact hu1)
  have hne : fermatAllOnes p B % p ≠ 0 := fun h0 => by
    have : (1 : ℤ) ≡ 0 [ZMOD (p : ℤ)] := hmod1.symm.trans (by
      exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast Nat.dvd_of_mod_eq_zero h0))
    exact not_dvd_one_of_prime hp (Int.modEq_zero_iff_dvd.mp this)
  exact Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨hlt, hne⟩, hmod1⟩

/-- **`fermat_all_ones_lift_compat`:** For any odd prime `p = 2^m + 1` (`m ≥ 1`), `u_{*, B}` lifts
with constant digit `j₀ = 1` and satisfies the `(j, t) = (m, 2m - 1)` transition congruence. -/
theorem fermat_all_ones_lift_compat {p m B : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hfermat : p = 2 ^ m + 1) (hB : 2 ≤ B) :
    fermatAllOnes p B ∈ entryBand p 1 B ∧
    fermatAllOnes p (B - 1) ∈ entryBand p 1 (B - 1) ∧
    constLiftDigitPolicy p B 1 (fermatAllOnes p (B - 1)) = fermatAllOnes p B ∧
    oddChildModP p 1 B (mul2PowP p (B - 1) m (fermatAllOnes p (B - 1))) =
      mul2PowP p B (2 * m - 1) (fermatAllOnes p B) := by
  have hp_odd : p % 2 = 1 := by
    rw [hfermat, show 2 ^ m = 2 * 2 ^ (m - 1) by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]]; omega
  have hlift : constLiftDigitPolicy p B 1 (fermatAllOnes p (B - 1)) = fermatAllOnes p B := by
    unfold constLiftDigitPolicy; rw [one_mul]
    have h := (fermatAllOnes_succ (p := p) (B := B - 1) hp.two_le).symm
    rwa [show B - 1 + 1 = B by omega] at h
  have htrans : oddChildModP p 1 B (mul2PowP p (B - 1) m (fermatAllOnes p (B - 1))) =
      mul2PowP p B (2 * m - 1) (fermatAllOnes p B) := by
    refine (oddChildModP_one_eq_iff hp hp_odd (Nat.mod_lt _ (pow_pos hp.pos B))).mpr ?_
    have hpm1 : p - 1 = 2 ^ m := by omega
    have h_uB : (2 : ℤ) ^ m * (fermatAllOnes p B : ℤ) ≡ -1 [ZMOD ((p ^ B : ℕ) : ℤ)] := by
      have hm1 := fermatAllOnes_mul_pred (p := p) (B := B)
      rw [hpm1] at hm1
      have hpB : 1 ≤ p ^ B := Nat.one_le_pow _ _ hp.pos
      have hz : ((2 ^ m * fermatAllOnes p B + 1 : ℕ) : ℤ) = ((p ^ B : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 2 ^ m * fermatAllOnes p B + 1 = p ^ B)
      exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast at hz ⊢; linarith⟩
    have h_uB1 : (2 : ℤ) ^ m * (fermatAllOnes p (B - 1) : ℤ) ≡ -1 [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] := by
      have hm1 := fermatAllOnes_mul_pred (p := p) (B := B - 1)
      rw [hpm1] at hm1
      have hpB1 : 1 ≤ p ^ (B - 1) := Nat.one_le_pow _ _ hp.pos
      have hz : ((2 ^ m * fermatAllOnes p (B - 1) + 1 : ℕ) : ℤ) = ((p ^ (B - 1) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 2 ^ m * fermatAllOnes p (B - 1) + 1 = p ^ (B - 1))
      exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast at hz ⊢; linarith⟩
    have hw_mod : (mul2PowP p (B - 1) m (fermatAllOnes p (B - 1)) : ℤ) ≡
        -1 [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] := by
      have h1 : (mul2PowP p (B - 1) m (fermatAllOnes p (B - 1)) : ℤ) ≡
          (2 : ℤ) ^ m * (fermatAllOnes p (B - 1) : ℤ) [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] := by
        unfold mul2PowP
        exact_mod_cast Nat.mod_modEq (2 ^ m * fermatAllOnes p (B - 1)) (p ^ (B - 1))
      exact h1.trans h_uB1
    have hpw : (p : ℤ) * (mul2PowP p (B - 1) m (fermatAllOnes p (B - 1)) : ℤ) + 1 ≡
        -((2 : ℤ) ^ m) [ZMOD ((p ^ B : ℕ) : ℤ)] := by
      rcases Int.modEq_iff_dvd.mp hw_mod with ⟨q, hq⟩
      have hp_eq : ((p ^ B : ℕ) : ℤ) = (p : ℤ) * ((p ^ (B - 1) : ℕ) : ℤ) := by
        exact_mod_cast (show p ^ B = p * p ^ (B - 1) by
          conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm])
      have hfp : (p : ℤ) = (2 : ℤ) ^ m + 1 := by exact_mod_cast hfermat
      exact Int.modEq_iff_dvd.mpr ⟨q, by rw [hp_eq]; linear_combination (p : ℤ) * hq + hfp⟩
    have hlhs : (2 : ℤ) * (mul2PowP p B (2 * m - 1) (fermatAllOnes p B) : ℤ) ≡
        -((2 : ℤ) ^ m) [ZMOD ((p ^ B : ℕ) : ℤ)] := by
      have h1 : (mul2PowP p B (2 * m - 1) (fermatAllOnes p B) : ℤ) ≡
          (2 : ℤ) ^ (2 * m - 1) * (fermatAllOnes p B : ℤ) [ZMOD ((p ^ B : ℕ) : ℤ)] := by
        unfold mul2PowP
        exact_mod_cast Nat.mod_modEq (2 ^ (2 * m - 1) * fermatAllOnes p B) (p ^ B)
      have h2 := h1.mul_left 2
      have hpow : (2 : ℤ) * ((2 : ℤ) ^ (2 * m - 1) * (fermatAllOnes p B : ℤ)) =
          (2 : ℤ) ^ m * ((2 : ℤ) ^ m * (fermatAllOnes p B : ℤ)) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', show 2 * m - 1 + 1 = m + m by omega, pow_add]
      rw [hpow] at h2
      simpa [mul_neg, mul_one] using h2.trans (h_uB.mul_left ((2 : ℤ) ^ m))
    exact hlhs.trans hpw.symm
  exact ⟨fermatAllOnes_mem_entryBand hp (by omega), fermatAllOnes_mem_entryBand hp (by omega),
    hlift, htrans⟩

/-- **`fermat_const_one_spectral_lower_bound`:** Diagonal & cyclic-scan lower bounds for
`σ ≡ 1` at any Fermat prime `p = 2^m + 1` with `orderOf (2 : ZMod p) = 2 * m`. -/
theorem fermat_const_one_spectral_lower_bound {p m B : ℕ} {α : ℝ}
    (hp : p.Prime) (hm : 1 ≤ m) (hfermat : p = 2 ^ m + 1)
    (hord : orderOf (2 : ZMod p) = 2 * m) (hB : 2 ≤ B) (hα : 0 < α) :
    (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * α)) ≤
      entryConstPolicyEntry p B 1 α (fermatAllOnes p (B - 1)) (fermatAllOnes p (B - 1)) ∧
    (1 - (2 : ℝ) ^ (-((2 * m * p ^ (B - 1) : ℕ) : ℝ) * α))⁻¹ *
        ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * α))) ≤
      entryConstPolicyEntry p B 1 α (fermatAllOnes p (B - 1)) (fermatAllOnes p (B - 1)) := by
  have hp_odd : p % 2 = 1 := by
    rw [hfermat, show 2 ^ m = 2 * 2 ^ (m - 1) by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]]; omega
  have hc := fermat_all_ones_lift_compat hp hm hfermat hB
  have hstep : oddChildModP p 1 B (mul2PowP p (B - 1) m (fermatAllOnes p (B - 1))) =
      mul2PowP p B (2 * m - 1) (constLiftDigitPolicy p B 1 (fermatAllOnes p (B - 1))) := by
    rw [hc.2.2.1]; exact hc.2.2.2
  have ht₀ : 2 * m - 1 < orderOf (2 : ZMod p) * p ^ (B - 1) := by
    rw [hord]
    have : 2 * m ≤ 2 * m * p ^ (B - 1) := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    omega
  have hcyc := entryConstPolicyEntry_ge_cyclic_scan hp hp_odd hB hα hc.2.1
    (by rw [hord]; omega) ht₀ hstep
  have hsub : ((2 * m - 1 : ℕ) : ℝ) - (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    have h1 : (2 * m - 1 : ℕ) = m + (m - 1) := by omega
    rw [h1]; push_cast; ring
  rw [hord, hsub] at hcyc
  have hP_pos : (0 : ℝ) < ((2 * m * p ^ (B - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hinv_ge : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-((2 * m * p ^ (B - 1) : ℕ) : ℝ) * α))⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)))).mpr
      (by
        have hp2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
          (-((2 * m * p ^ (B - 1) : ℕ) : ℝ) * α)
        linarith)
  have hfac_nn : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * α)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg p)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))))
      (Real.rpow_nonneg (by norm_num) _)
  exact ⟨(le_mul_of_one_le_left hfac_nn hinv_ge).trans hcyc, hcyc⟩

/-- **`fermat_const_one_gt_one_at_alpha_one`:** At `α = 1`, the Fermat all-`1` lower bound equals
`1 + 1 / 2^m > 1`. -/
theorem fermat_const_one_gt_one_at_alpha_one {p m : ℕ} (hm : 1 ≤ m) (hfermat : p = 2 ^ m + 1) :
    (p : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * (1 : ℝ))) =
      1 + 1 / (2 : ℝ) ^ m ∧
    1 < (p : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * (1 : ℝ))) := by
  have heq : (p : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * (1 : ℝ))) =
      1 + 1 / (2 : ℝ) ^ m := by
    rw [Real.rpow_neg_one, mul_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, hfermat]
    push_cast
    have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h2m]; field_simp [hne]; ring
  exact ⟨heq, by rw [heq]; linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ m by positivity]⟩

/-- For `p = 3` (`m = 1`), the `σ ≡ 1` lower bound exceeds `1` for every `α > log_2(3/2)`. -/
theorem fermat_p3_const_one_gt_one_of_logb {α : ℝ} (hα : Real.logb 2 (3 / 2) < α) :
    1 < (3 : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
  have h2α : (3 : ℝ) / 2 < (2 : ℝ) ^ α := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at this
  have hinv : (2 : ℝ) ^ (-α) < 2 / 3 := by
    rw [Real.rpow_neg (by norm_num)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
    rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  linarith

/-- For `p = 5` (`m = 2`), exact quadratic region where `5 (1 - 2^(-α)) 2^(-α) > 1`. -/
theorem fermat_p5_const_one_gt_one_iff {α : ℝ} :
    1 < (5 : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-α) ↔
      (5 - Real.sqrt 5) / 10 < (2 : ℝ) ^ (-α) ∧ (2 : ℝ) ^ (-α) < (5 + Real.sqrt 5) / 10 := by
  set q := (2 : ℝ) ^ (-α)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : 5 * (1 - q) * q - 1 = 5 * (q - (5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 10 - q) := by
    nlinarith [hsq]
  have hord : (5 - Real.sqrt 5) / 10 < (5 + Real.sqrt 5) / 10 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  constructor
  · intro h
    have hpos : 0 < (q - (5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 10 - q) := by nlinarith
    rcases mul_pos_iff.mp hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨ha, hb⟩
    have : 0 < 5 * (q - (5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 10 - q) := by
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    linarith

/-! ## 3. Theorem Family 3: Exact `SB #668` Sharpness & Rational `3`-Cycle Witness -/

lemma dualCP_p3_b2_alpha1 (s : ℕ) :
    dualCP 3 1 2 (entryLift 3 1 1 1 (fun _ => 1)) s =
      (if s = 2 then 1 else 0) + (if s = 8 then 2 else 0) := by
  have hcp : coprimeModP 3 1 = {1, 2} := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := not_dvd_one_of_prime (by decide)
  have h1e : (1 : ℕ) ∈ entryBand 3 1 1 := by
    refine Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr (by decide), by decide⟩
  have hord : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hv1 : entryLift 3 1 1 1 (fun _ => 1) 1 = 1 :=
    entryLift_entry_eq (by decide) (by decide) hc (by decide) h1e
  have hv2 : entryLift 3 1 1 1 (fun _ => 1) 2 = 2 := by
    have := entryLift_mul2PowP_eq (p := 3) (B := 1) (j := 1) (u := 1) (c := 1) (α := 1)
      (h := fun _ => 1) (by decide) (by decide) hc (by decide) h1e (by rw [hord]; omega)
    norm_num [mul2PowP] at this; exact this
  unfold dualCP
  rw [hcp, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hv1, hv2]
  have ho1 : oddChildModP 3 1 2 1 = 2 := by decide
  have ho2 : oddChildModP 3 1 2 2 = 8 := by decide
  rw [ho1, ho2]
  by_cases h2 : s = 2 <;> by_cases h8 : s = 8
  · subst h2; omega
  · subst h2; norm_num
  · subst h8; norm_num
  · have h2' : (2 : ℕ) ≠ s := Ne.symm h2
    have h8' : (8 : ℕ) ≠ s := Ne.symm h8
    simp [h2, h8, h2', h8']

/-- **`p3_b2_const_policy_spectrum`:** At `p = 3, c = 1, α = 1, B = 2`, the three constant
policies `j₀ ∈ {0, 1, 2}` achieve exact values `{8/7, 11/7, 2/7}`, mean `1`, and min `2/7`
at `j₀ = 2`. -/
theorem p3_b2_const_policy_spectrum :
    entryConstPolicyOp 3 2 0 1 (fun _ => 1) 1 = 8 / 7 ∧
    entryConstPolicyOp 3 2 1 1 (fun _ => 1) 1 = 11 / 7 ∧
    entryConstPolicyOp 3 2 2 1 (fun _ => 1) 1 = 2 / 7 ∧
    (entryConstPolicyOp 3 2 0 1 (fun _ => 1) 1 +
      entryConstPolicyOp 3 2 1 1 (fun _ => 1) 1 +
      entryConstPolicyOp 3 2 2 1 (fun _ => 1) 1) / 3 = 1 ∧
    min (entryConstPolicyOp 3 2 0 1 (fun _ => 1) 1)
      (min (entryConstPolicyOp 3 2 1 1 (fun _ => 1) 1)
        (entryConstPolicyOp 3 2 2 1 (fun _ => 1) 1)) = 2 / 7 := by
  have hphi : Nat.totient (3 ^ 2) = 6 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]; norm_num
  have hterm : ∀ t : ℕ, (2 : ℝ) ^ (-(t : ℝ)) = ((2 : ℝ) ^ t)⁻¹ := fun t => by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hsum_eq : ∀ j₀ : ℕ,
      entryConstPolicyOp 3 2 j₀ 1 (fun _ => 1) 1 =
        (32 / 21 : ℝ) * ∑ t ∈ Finset.range 6,
          ((2 : ℝ) ^ t)⁻¹ *
            ((if (2 ^ t * (1 + j₀ * 3)) % 9 = 2 then (1 : ℝ) else 0) +
             (if (2 ^ t * (1 + j₀ * 3)) % 9 = 8 then 2 else 0)) := fun j₀ => by
    rw [entryConstPolicyOp_eq_sum (by decide) (by decide) (by norm_num), hphi]
    have hpref : (1 - (2 : ℝ) ^ (-((6 : ℕ) : ℝ) * 1))⁻¹ * (((3 : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ)))) =
        32 / 21 := by
      rw [mul_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_one]
      norm_num
    rw [hpref]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_one, hterm, dualCP_p3_b2_alpha1]; rfl
  have hsum6 : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.range 6, f t =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have h0 : entryConstPolicyOp 3 2 0 1 (fun _ => 1) 1 = 8 / 7 := by
    rw [hsum_eq 0, hsum6]; norm_num
  have h1 : entryConstPolicyOp 3 2 1 1 (fun _ => 1) 1 = 11 / 7 := by
    rw [hsum_eq 1, hsum6]; norm_num
  have h2 : entryConstPolicyOp 3 2 2 1 (fun _ => 1) 1 = 2 / 7 := by
    rw [hsum_eq 2, hsum6]; norm_num
  exact ⟨h0, h1, h2, by rw [h0, h1, h2]; norm_num, by rw [h0, h1, h2]; norm_num⟩

/-- Opaque 3-cycle Collatz-Wielandt step avoiding `whnf` unfolding. -/
lemma three_cycle_colW_le {a1 a2 a3 h1 h2 h3 b1 b2 b3 L μ : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3)
    (hb1_pos : 0 < b1) (hb2_pos : 0 < b2) (hb3_pos : 0 < b3)
    (ha1 : b1 ≤ a1) (ha2 : b2 ≤ a2) (ha3 : b3 ≤ a3)
    (hm1 : a1 * h3 ≤ μ * h1) (hm2 : a2 * h2 ≤ μ * h3) (hm3 : a3 * h1 ≤ μ * h2)
    (_hL_nn : 0 ≤ L) (hL3 : L ^ 3 = b1 * b2 * b3) :
    L ≤ μ := by
  have ha1_pos : 0 < a1 := hb1_pos.trans_le ha1
  have ha2_pos : 0 < a2 := hb2_pos.trans_le ha2
  have ha3_pos : 0 < a3 := hb3_pos.trans_le ha3
  have hμ_nn : 0 ≤ μ := nonneg_of_mul_nonneg_left ((mul_pos ha1_pos hh3).le.trans hm1) hh1
  have hprod : (a1 * h3) * (a2 * h2) * (a3 * h1) ≤ (μ * h1) * (μ * h3) * (μ * h2) :=
    mul_le_mul (mul_le_mul hm1 hm2 (mul_pos ha2_pos hh2).le (mul_pos ha1_pos hh3 |>.le.trans hm1))
      hm3 (mul_pos ha3_pos hh1).le
      (mul_nonneg (mul_nonneg hμ_nn hh1.le) (mul_nonneg hμ_nn hh3.le))
  have ha_le_μ3 : a1 * a2 * a3 ≤ μ ^ 3 :=
    le_of_mul_le_mul_right (by linarith : (a1 * a2 * a3) * (h1 * h2 * h3) ≤ μ ^ 3 * (h1 * h2 * h3))
      (mul_pos (mul_pos hh1 hh2) hh3)
  have hb_le_a : b1 * b2 * b3 ≤ a1 * a2 * a3 :=
    mul_le_mul (mul_le_mul ha1 ha2 hb2_pos.le ha1_pos.le) ha3 hb3_pos.le
      (mul_pos ha1_pos ha2_pos).le
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt hμ_nn (by decide : 3 ≠ 0)]

/-- General opaque-parameter 3-cycle lower bound for `entryConstPolicyOp`. -/
lemma three_cycle_entryConstPolicy_ge {p B j₀ u1 u2 u3 j1 j2 j3 t1 t2 t3 : ℕ} {α μ : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hu1 : u1 ∈ entryBand p 1 (B - 1)) (hu2 : u2 ∈ entryBand p 1 (B - 1))
    (hu3 : u3 ∈ entryBand p 1 (B - 1))
    (hj1 : j1 < orderOf (2 : ZMod p)) (hj2 : j2 < orderOf (2 : ZMod p))
    (hj3 : j3 < orderOf (2 : ZMod p))
    (ht1_lt : t1 < Nat.totient (p ^ B)) (ht2_lt : t2 < Nat.totient (p ^ B))
    (ht3_lt : t3 < Nat.totient (p ^ B))
    (htr1 : oddChildModP p 1 B (mul2PowP p (B - 1) j1 u3) = mul2PowP p B t1 (constLiftDigitPolicy p B j₀ u1))
    (htr2 : oddChildModP p 1 B (mul2PowP p (B - 1) j2 u2) = mul2PowP p B t2 (constLiftDigitPolicy p B j₀ u3))
    (htr3 : oddChildModP p 1 B (mul2PowP p (B - 1) j3 u1) = mul2PowP p B t3 (constLiftDigitPolicy p B j₀ u2))
    (hh_pos : ∀ x ∈ entryBand p 1 (B - 1), 0 < h x)
    (hsup : ∀ x ∈ entryBand p 1 (B - 1), entryConstPolicyOp p B j₀ α h x ≤ μ * h x) :
    (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
      (2 : ℝ) ^ (-(((t1 : ℝ) - j1) + ((t2 : ℝ) - j2) + ((t3 : ℝ) - j3)) * α / 3) ≤ μ := by
  have hD_pos : (0 : ℝ) < (Nat.totient (p ^ B) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos B)
  have hinv_ge : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ := by
    have hrp_lt : (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
    have hrp_pos : (0 : ℝ) < (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hfac_pos : 0 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) :=
    mul_pos (by exact_mod_cast hp.pos)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hcyc : ∀ {u u' j t : ℕ}, u' ∈ entryBand p 1 (B - 1) → j < orderOf (2 : ZMod p) →
      t < Nat.totient (p ^ B) →
      oddChildModP p 1 B (mul2PowP p (B - 1) j u') = mul2PowP p B t (constLiftDigitPolicy p B j₀ u) →
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((t : ℝ) - (j : ℝ)) * α)) ≤
        entryConstPolicyEntry p B j₀ α u u' := by
    intro u u' j t hu' hj ht htr
    have he := entryConstPolicyEntry_ge_of_transition hp hp_odd hB hα hu' hj ht htr
    have hnn : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((t : ℝ) - (j : ℝ)) * α)) :=
      mul_nonneg hfac_pos.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    exact (le_mul_of_one_le_left hnn hinv_ge).trans he
  have hm_le : ∀ {u u' : ℕ}, u ∈ entryBand p 1 (B - 1) →
      entryConstPolicyEntry p B j₀ α u u' * h u' ≤ μ * h u := fun hu =>
    (entryConstPolicyEntry_mul_le hp hp_odd hB hα (fun x hx => (hh_pos x hx).le)).trans (hsup _ hu)
  set f := (p : ℝ) * (1 - (2 : ℝ) ^ (-α))
  set e1 := -(((t1 : ℝ) - (j1 : ℝ)) * α)
  set e2 := -(((t2 : ℝ) - (j2 : ℝ)) * α)
  set e3 := -(((t3 : ℝ) - (j3 : ℝ)) * α)
  have hL3 : (f * (2 : ℝ) ^ (-(((t1 : ℝ) - j1) + ((t2 : ℝ) - j2) + ((t3 : ℝ) - j3)) * α / 3)) ^ 3 =
      (f * (2 : ℝ) ^ e1) * (f * (2 : ℝ) ^ e2) * (f * (2 : ℝ) ^ e3) := by
    have h2c : ((2 : ℝ) ^ (-(((t1 : ℝ) - j1) + ((t2 : ℝ) - j2) + ((t3 : ℝ) - j3)) * α / 3)) ^ 3 =
        (2 : ℝ) ^ e1 * (2 : ℝ) ^ e2 * (2 : ℝ) ^ e3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; simp only [e1, e2, e3]; ring
    calc (f * (2 : ℝ) ^ (-(((t1 : ℝ) - j1) + ((t2 : ℝ) - j2) + ((t3 : ℝ) - j3)) * α / 3)) ^ 3
        = f ^ 3 * ((2 : ℝ) ^ (-(((t1 : ℝ) - j1) + ((t2 : ℝ) - j2) + ((t3 : ℝ) - j3)) * α / 3)) ^ 3 := by ring
      _ = f ^ 3 * ((2 : ℝ) ^ e1 * (2 : ℝ) ^ e2 * (2 : ℝ) ^ e3) := by rw [h2c]
      _ = _ := by ring
  exact three_cycle_colW_le (hh_pos u1 hu1) (hh_pos u2 hu2) (hh_pos u3 hu3)
    (mul_pos hfac_pos (Real.rpow_pos_of_pos (by norm_num) _))
    (mul_pos hfac_pos (Real.rpow_pos_of_pos (by norm_num) _))
    (mul_pos hfac_pos (Real.rpow_pos_of_pos (by norm_num) _))
    (hcyc hu3 hj1 ht1_lt htr1) (hcyc hu2 hj2 ht2_lt htr2) (hcyc hu1 hj3 ht3_lt htr3)
    (hm_le hu1) (hm_le hu3) (hm_le hu2)
    (mul_nonneg hfac_pos.le (Real.rpow_nonneg (by norm_num) _)) hL3

/-- **`p3_b6_j2_three_cycle_witness`:** At `p = 3, c = 1, B = 6, j₀ = 2`, the orbit
`{10, 76, 175} ⊂ E_5` lifts to `{496, 562, 661}` (`≡ {-233, -167, -68} mod 729`) and forms an
exact `3`-cycle with `(j, k) ∈ {(0, 2), (1, 1), (1, 1)}`, forcing `μ ≥ 3 (1 - 2^(-α)) 2^(-α / 3)`
for every positive super-eigenvector `h` of `entryConstPolicyOp 3 6 2 α`. -/
theorem p3_b6_j2_three_cycle_witness {α : ℝ} (hα : 0 < α) :
    (10 : ℕ) ∈ entryBand 3 1 5 ∧ (76 : ℕ) ∈ entryBand 3 1 5 ∧ (175 : ℕ) ∈ entryBand 3 1 5 ∧
    constLiftDigitPolicy 3 6 2 10 = 496 ∧
    constLiftDigitPolicy 3 6 2 76 = 562 ∧
    constLiftDigitPolicy 3 6 2 175 = 661 ∧
    oddChildModP 3 1 6 (mul2PowP 3 5 0 175) = mul2PowP 3 6 1 (constLiftDigitPolicy 3 6 2 10) ∧
    oddChildModP 3 1 6 (mul2PowP 3 5 1 76) = mul2PowP 3 6 1 (constLiftDigitPolicy 3 6 2 175) ∧
    oddChildModP 3 1 6 (mul2PowP 3 5 1 10) = mul2PowP 3 6 1 (constLiftDigitPolicy 3 6 2 76) ∧
    (∀ μ : ℝ, ∀ h : ℕ → ℝ,
      (∀ x ∈ entryBand 3 1 5, 0 < h x) →
      (∀ x ∈ entryBand 3 1 5, entryConstPolicyOp 3 6 2 α h x ≤ μ * h x) →
      (3 : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-α / 3) ≤ μ) := by
  have hm10 : (10 : ℕ) ∈ entryBand 3 1 5 :=
    Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr (by norm_num), by norm_num [Int.ModEq]⟩
  have hm76 : (76 : ℕ) ∈ entryBand 3 1 5 :=
    Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr (by norm_num), by norm_num [Int.ModEq]⟩
  have hm175 : (175 : ℕ) ∈ entryBand 3 1 5 :=
    Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr (by norm_num), by norm_num [Int.ModEq]⟩
  have hl10 : constLiftDigitPolicy 3 6 2 10 = 496 := by unfold constLiftDigitPolicy; norm_num
  have hl76 : constLiftDigitPolicy 3 6 2 76 = 562 := by unfold constLiftDigitPolicy; norm_num
  have hl175 : constLiftDigitPolicy 3 6 2 175 = 661 := by unfold constLiftDigitPolicy; norm_num
  have ht1 : oddChildModP 3 1 6 (mul2PowP 3 5 0 175) =
      mul2PowP 3 6 1 (constLiftDigitPolicy 3 6 2 10) := by
    rw [hl10]; norm_num [oddChildModP, mul2PowP]
  have ht2 : oddChildModP 3 1 6 (mul2PowP 3 5 1 76) =
      mul2PowP 3 6 1 (constLiftDigitPolicy 3 6 2 175) := by
    rw [hl175]; norm_num [oddChildModP, mul2PowP]
  have ht3 : oddChildModP 3 1 6 (mul2PowP 3 5 1 10) =
      mul2PowP 3 6 1 (constLiftDigitPolicy 3 6 2 76) := by
    rw [hl76]; norm_num [oddChildModP, mul2PowP]
  refine ⟨hm10, hm76, hm175, hl10, hl76, hl175, ht1, ht2, ht3, ?_⟩
  intro μ h hh_pos hsup
  have hord : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hphi6 : 1 < Nat.totient (3 ^ 6) := by
    rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 6)]; norm_num
  have hbound := three_cycle_entryConstPolicy_ge
    (p := 3) (B := 6) (j₀ := 2) (u1 := 10) (u2 := 76) (u3 := 175)
    (j1 := 0) (j2 := 1) (j3 := 1) (t1 := 1) (t2 := 1) (t3 := 1)
    (by norm_num) (by norm_num) (by norm_num) hα hm10 hm76 hm175
    (by rw [hord]; norm_num) (by rw [hord]; norm_num) (by rw [hord]; norm_num)
    hphi6 hphi6 hphi6 ht1 ht2 ht3 hh_pos hsup
  simpa [show -((1 : ℝ) - 0 + ((1 : ℝ) - 1) + ((1 : ℝ) - 1)) * α / 3 = -α / 3 by ring] using hbound

/-! ## 4. Principal Bundled Theorem (`SB #697`) -/

/-- **Principal Declaration (`SB #697`, `collatz_conjecture_closed = false`):**
Bundles all three unconditional Side-A theorem families for constant-digit lift policies on
`entryBand`: universal `k = 1` fixed-point compatibility & diagonal/cyclic-scan lower bounds with
certified `p = 3, 5, 7` periods; Fermat-prime `p = 2^m + 1` all-`1` rigidity and `α = 1` exceedance;
and `SB #668` sharpness at `(p, B) = (3, 2)` plus the `p = 3, B = 6, j₀ = 2` rational `3`-cycle. -/
theorem krasikov_constant_policy_fixed_point_rigidity_core :
    (∀ {p B : ℕ} {α : ℝ}, p.Prime → p % 2 = 1 → 2 ≤ B → 0 < α →
      (k1Denom p : ZMod p) = -1 ∧
      k1FixedPoint p B ∈ entryBand p 1 B ∧
      constLiftDigitPolicy p B (k1LiftDigit p B) (k1FixedPoint p (B - 1)) = k1FixedPoint p B ∧
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) ≤
        entryConstPolicyEntry p B (k1LiftDigit p B) α
          (k1FixedPoint p (B - 1)) (k1FixedPoint p (B - 1)) ∧
      (1 - (2 : ℝ) ^ (-((orderOf (2 : ZMod p) * p ^ (B - 1) : ℕ) : ℝ) * α))⁻¹ *
          ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ≤
        entryConstPolicyEntry p B (k1LiftDigit p B) α
          (k1FixedPoint p (B - 1)) (k1FixedPoint p (B - 1))) ∧
    (∀ {B : ℕ}, 2 ≤ B →
      k1LiftDigit 3 B = 1 ∧ k1LiftDigit 5 B = B % 2 ∧
      k1LiftDigit 7 B = (120 / 7 ^ ((B - 1) % 4)) % 7) ∧
    (∀ {p m B : ℕ} {α : ℝ}, p.Prime → 1 ≤ m → p = 2 ^ m + 1 → orderOf (2 : ZMod p) = 2 * m →
      2 ≤ B → 0 < α →
      constLiftDigitPolicy p B 1 (fermatAllOnes p (B - 1)) = fermatAllOnes p B ∧
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * α)) ≤
        entryConstPolicyEntry p B 1 α (fermatAllOnes p (B - 1)) (fermatAllOnes p (B - 1)) ∧
      1 < (p : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) *
        (2 : ℝ) ^ (-(((m - 1 : ℕ) : ℝ) * (1 : ℝ)))) ∧
    (entryConstPolicyOp 3 2 0 1 (fun _ => 1) 1 = 8 / 7 ∧
      entryConstPolicyOp 3 2 1 1 (fun _ => 1) 1 = 11 / 7 ∧
      entryConstPolicyOp 3 2 2 1 (fun _ => 1) 1 = 2 / 7 ∧
      (entryConstPolicyOp 3 2 0 1 (fun _ => 1) 1 +
        entryConstPolicyOp 3 2 1 1 (fun _ => 1) 1 +
        entryConstPolicyOp 3 2 2 1 (fun _ => 1) 1) / 3 = 1) ∧
    (∀ {α : ℝ}, 0 < α → ∀ μ : ℝ, ∀ h : ℕ → ℝ,
      (∀ x ∈ entryBand 3 1 5, 0 < h x) →
      (∀ x ∈ entryBand 3 1 5, entryConstPolicyOp 3 6 2 α h x ≤ μ * h x) →
      (3 : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-α / 3) ≤ μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p B α hp hp_odd hB hα
    have hd := k1_denom_mod_p_eq_neg_one hp hp_odd
    have hc := k1_fixed_point_lift_compat hp hp_odd hB
    have hb := k1_constant_policy_diag_lower_bound hp hp_odd hB hα
    exact ⟨hd.1, hc.1, hc.2.2.2.2.1, hb.1, hb.2⟩
  · intro B hB
    exact ⟨(k1_lift_digit_p3 hB).2, (k1_lift_digit_p5 hB).2, (k1_lift_digit_p7 hB).2⟩
  · intro p m B α hp hm hfermat hord hB hα
    have hc := fermat_all_ones_lift_compat hp hm hfermat hB
    have hb := fermat_const_one_spectral_lower_bound hp hm hfermat hord hB hα
    have h1 := fermat_const_one_gt_one_at_alpha_one hm hfermat
    exact ⟨hc.2.2.1, hb.1, h1.2⟩
  · have hs := p3_b2_const_policy_spectrum
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · intro α hα μ h hh_pos hsup
    exact (p3_b6_j2_three_cycle_witness hα).2.2.2.2.2.2.2.2.2 μ h hh_pos hsup

end

end CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityCore

-- APAF Bioinformatics | KrasikovConstantPolicyFixedPointRigidityCore.lean | Approved | 2026-12-27
