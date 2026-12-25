/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# All-`(L, M)` `1`-Pair `00`-Free Positive Cycle Effective Finiteness (`#632` Base)

Intersects `#631`'s universal `1`-pair `{2, 3}`-Pillai dual divisibility lock with
`TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional` (`κ = 9`, `0` axioms) to prove
effective finiteness of all `(1^L, 2^M)` `1`-pair `00`-free positive cycles for every `c ≥ 1`,
contrasted with the genuine positive witness `3x + 5@23` (`L = 1, M = 2, D = 5 > 0`) and the
sign-reversed foil `3x - 1@5` (`L = 1, M = 1, D = -1 < 0`).
-/

namespace CollatzAnalytic.OnePairPillaiFinitenessBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-- Dual integer equations characterising a positive `(1^L, 2^M)` `1`-pair `00`-free cycle
for the map `(3x + c) / 2^v` starting at `x₀`. -/
def IsPosOnePairZeroZeroFreeCycle (c : ℤ) (p : ℕ × ℕ × ℤ) : Prop :=
  let (L, M, x0) := p
  1 ≤ L ∧ 1 ≤ M ∧ 1 ≤ x0 ∧
  (2 : ℤ) ^ (L + 2 * M) * (x0 + c) =
    (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) ∧
  (2 : ℤ) ^ (L + 2 * M) * (x0 - c) =
    (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)

/-- Every positive `1`-pair `00`-free cycle with `c ≥ 1` forces `D > 0`, `L < M`, `c < x₀`,
`D < 2 * c * 3^L`, and `x₀ ≤ c + 2 * c * 3^(L + M)`. -/
theorem onePair_pos_offset_forces_D_pos_L_lt_M_and_height_bounds
    {c : ℤ} (hc : 1 ≤ c) {L M : ℕ} {x0 : ℤ}
    (hcyc : IsPosOnePairZeroZeroFreeCycle c (L, M, x0)) :
    3 ^ (L + M) < 2 ^ (L + 2 * M) ∧
    L < M ∧
    c < x0 ∧
    (2 : ℤ) ^ (L + 2 * M) - (3 : ℤ) ^ (L + M) < 2 * c * (3 : ℤ) ^ L ∧
    x0 ≤ c + 2 * c * (3 : ℤ) ^ (L + M) := by
  obtain ⟨hL, hM, hx0, hplus, hminus⟩ := hcyc
  set D : ℤ := (2 : ℤ) ^ (L + 2 * M) - (3 : ℤ) ^ (L + M)
  have h43 : (3 : ℤ) ^ M < (4 : ℤ) ^ M :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h32 : (2 : ℤ) ^ L < (3 : ℤ) ^ L :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hD_p : D * (x0 + c) = 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
    dsimp only [D]; linarith
  have hD_pos : 0 < D := by
    have hrhs_pos : 0 < 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
      have h2L : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
      exact mul_pos (mul_pos (by omega) h2L) (by omega)
    nlinarith
  have h3lt2 : 3 ^ (L + M) < 2 ^ (L + 2 * M) := by
    have hz : (3 : ℤ) ^ (L + M) < (2 : ℤ) ^ (L + 2 * M) := by dsimp only [D] at hD_pos; linarith
    exact_mod_cast hz
  have hL_lt_M : L < M := by
    by_contra hge
    push Not at hge
    have h2split : 2 ^ (L + 2 * M) = 2 ^ (L - M) * 8 ^ M := by
      rw [show L + 2 * M = (L - M) + 3 * M by omega, pow_add, pow_mul]; norm_num
    have h3split : 3 ^ (L + M) = 3 ^ (L - M) * 9 ^ M := by
      rw [show L + M = (L - M) + 2 * M by omega, pow_add, pow_mul]; norm_num
    have h23 : 2 ^ (L - M) ≤ 3 ^ (L - M) := Nat.pow_le_pow_left (by decide) _
    have h89 : 8 ^ M < 9 ^ M := Nat.pow_lt_pow_left (by decide) (by omega)
    have hle : 2 ^ (L + 2 * M) < 3 ^ (L + M) := by
      rw [h2split, h3split]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (8 ^ M) h23)
        (Nat.mul_lt_mul_of_pos_left h89 (Nat.one_le_pow _ 3 (by decide)))
    omega
  have hD_m : D * (x0 - c) = 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by
    dsimp only [D]; linarith
  have hcx : c < x0 := by
    have hrhs_pos : 0 < 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by
      have h3M : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
      exact mul_pos (mul_pos (by omega) h3M) (by omega)
    nlinarith
  obtain ⟨_, _, ⟨q, u, _, hu_eq, _, _, hDu⟩, _⟩ :=
    zeroZeroFreeOnePair_pillai_dual_divisibility_lock hL hM c x0 hplus hminus
  have hu_pos : 1 ≤ u := by
    have h3M : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
    nlinarith
  have hD_lt : D < 2 * c * (3 : ℤ) ^ L := by
    have h2L_pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
    have hstep : D * u < 2 * c * (3 : ℤ) ^ L := by
      rw [hDu]; nlinarith
    nlinarith
  have hx0_le : x0 ≤ c + 2 * c * (3 : ℤ) ^ (L + M) := by
    have h2L_pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
    have hstep : D * u < 2 * c * (3 : ℤ) ^ L := by rw [hDu]; nlinarith
    have hu_le : u ≤ 2 * c * (3 : ℤ) ^ L := by nlinarith
    have h3M : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
    have hmul : (3 : ℤ) ^ M * u ≤ 2 * c * (3 : ℤ) ^ (L + M) := by
      calc (3 : ℤ) ^ M * u ≤ (3 : ℤ) ^ M * (2 * c * (3 : ℤ) ^ L) :=
            mul_le_mul_of_nonneg_left hu_le h3M.le
        _ = 2 * c * ((3 : ℤ) ^ L * (3 : ℤ) ^ M) := by ring
        _ = 2 * c * (3 : ℤ) ^ (L + M) := by rw [← pow_add]
    linarith
  exact ⟨h3lt2, hL_lt_M, hcx, hD_lt, hx0_le⟩

private lemma pow_ten_div_factorial_le_three_pow (M : ℕ) :
    (M : ℝ) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤ (3 : ℝ) ^ M := by
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have harg_nn : 0 ≤ (M : ℝ) * Real.log 3 := by positivity
  have hterm : ((M : ℝ) * Real.log 3) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤
      Real.exp ((M : ℝ) * Real.log 3) := by
    have hsum := Real.sum_le_exp_of_nonneg harg_nn 11
    have hsingle : ((M : ℝ) * Real.log 3) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤
        ∑ i ∈ Finset.range 11, ((M : ℝ) * Real.log 3) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((M : ℝ) * Real.log 3) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide))
    exact hsingle.trans hsum
  rw [exp_nat_mul_log 3 (by norm_num) M] at hterm
  have hle : (M : ℝ) ≤ (M : ℝ) * Real.log 3 := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith only [hlog3_gt1, hMnn]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hle 10)
    (by positivity)).trans hterm

/-- Intersecting `#631` with Wu `κ = 9` yields `3^M < 2 c C₉ (3 M)^9` and an explicit cutoff. -/
theorem onePair_wu_kappa9_exp_poly_bound
    {C₉ : ℝ} (hmeas : HasTwoLogMeasure 9 C₉) {c : ℤ} (hc : 1 ≤ c) {L M : ℕ} {x0 : ℤ}
    (hcyc : IsPosOnePairZeroZeroFreeCycle c (L, M, x0)) :
    (3 : ℝ) ^ M < 2 * (c : ℝ) * C₉ * (3 * (M : ℝ)) ^ (9 : ℕ) ∧
    M < Nat.ceil ((Nat.factorial 10 : ℝ) * (3 : ℝ) ^ (9 : ℕ) * 2 * (c : ℝ) * C₉) + 1 := by
  obtain ⟨h3lt2, hL_lt_M, _, hD_lt, _⟩ :=
    onePair_pos_offset_forces_D_pos_L_lt_M_and_height_bounds hc hcyc
  set A : ℕ := L + M
  set S : ℕ := L + 2 * M
  have hM : 1 ≤ M := hcyc.2.1
  have hAS : A < S := exponent_lt A S h3lt2
  have hlf_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := linear_form_pos A S h3lt2
  have hmeas_bd := hmeas.2.2 S A (by omega) hAS.le
  rw [abs_of_pos hlf_pos, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) by norm_cast] at hmeas_bd
  have hbridge := pow_sub_ge_linear_form A S
  have hwu_int : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (S : ℝ) ^ (9 : ℕ)) := by
    have hK_nn : 0 ≤ C₉ * (S : ℝ) ^ (9 : ℕ) := mul_nonneg hmeas.2.1.le (by positivity)
    calc (3 : ℝ) ^ A = (3 : ℝ) ^ A * 1 := (mul_one _).symm
      _ ≤ (3 : ℝ) ^ A * (((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₉ * (S : ℝ) ^ (9 : ℕ))) :=
          mul_le_mul_of_nonneg_left hmeas_bd (by positivity)
      _ = ((3 : ℝ) ^ A * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3)) * (C₉ * (S : ℝ) ^ (9 : ℕ)) := by
          ring
      _ ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (S : ℝ) ^ (9 : ℕ)) :=
          mul_le_mul_of_nonneg_right hbridge hK_nn
  have hD_lt_r : (2 : ℝ) ^ S - (3 : ℝ) ^ A < 2 * (c : ℝ) * (3 : ℝ) ^ L := by
    have hz : ((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℝ) < (2 * c * (3 : ℤ) ^ L : ℝ) := by
      exact_mod_cast hD_lt
    push_cast at hz; exact hz
  have hS_le : (S : ℝ) ^ (9 : ℕ) ≤ (3 * (M : ℝ)) ^ (9 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast (by omega : S ≤ 3 * M)) 9
  have hmul_lt : (3 : ℝ) ^ A < (2 * (c : ℝ) * (3 : ℝ) ^ L) * (C₉ * (3 * (M : ℝ)) ^ (9 : ℕ)) := by
    have hD_pos : 0 < (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
      have hz : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast h3lt2
      linarith
    have h1 : ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (S : ℝ) ^ (9 : ℕ)) ≤
        ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (3 * (M : ℝ)) ^ (9 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_le hmeas.2.1.le) hD_pos.le
    have h2 : ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (3 * (M : ℝ)) ^ (9 : ℕ)) <
        (2 * (c : ℝ) * (3 : ℝ) ^ L) * (C₉ * (3 * (M : ℝ)) ^ (9 : ℕ)) :=
      mul_lt_mul_of_pos_right hD_lt_r (mul_pos hmeas.2.1 (by positivity))
    exact lt_of_le_of_lt (hwu_int.trans h1) h2
  have hexp_poly : (3 : ℝ) ^ M < 2 * (c : ℝ) * C₉ * (3 * (M : ℝ)) ^ (9 : ℕ) := by
    have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
    rw [show A = L + M from rfl, pow_add] at hmul_lt
    have hrearr : (3 : ℝ) ^ L * (3 : ℝ) ^ M <
        (3 : ℝ) ^ L * (2 * (c : ℝ) * C₉ * (3 * (M : ℝ)) ^ (9 : ℕ)) := by linarith
    exact lt_of_mul_lt_mul_left hrearr h3L_pos.le
  refine ⟨hexp_poly, ?_⟩
  have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htay := (pow_ten_div_factorial_le_three_pow M).trans_lt hexp_poly
  have hmul_fac : (M : ℝ) ^ (10 : ℕ) <
      (Nat.factorial 10 : ℝ) * (3 : ℝ) ^ (9 : ℕ) * 2 * (c : ℝ) * C₉ * (M : ℝ) ^ (9 : ℕ) := by
    have h := (div_lt_iff₀ hfac_pos).mp htay
    rw [mul_pow] at h; linarith
  have hM_lt_r : (M : ℝ) < (Nat.factorial 10 : ℝ) * (3 : ℝ) ^ (9 : ℕ) * 2 * (c : ℝ) * C₉ := by
    have hM9_pos : (0 : ℝ) < (M : ℝ) ^ (9 : ℕ) := by positivity
    rw [show (M : ℝ) ^ (10 : ℕ) = (M : ℝ) * (M : ℝ) ^ (9 : ℕ) by rw [pow_succ']] at hmul_fac
    exact lt_of_mul_lt_mul_right hmul_fac hM9_pos.le
  have hceil : (M : ℝ) < (Nat.ceil ((Nat.factorial 10 : ℝ) * (3 : ℝ) ^ (9 : ℕ) * 2 * (c : ℝ) * C₉) : ℝ) + 1 := by
    linarith [Nat.le_ceil ((Nat.factorial 10 : ℝ) * (3 : ℝ) ^ (9 : ℕ) * 2 * (c : ℝ) * C₉)]
  exact_mod_cast hceil

/-- **All-`(L, M)` `1`-Pair `00`-Free Positive Cycle Effective Finiteness & Sharpness (`0` Axioms).** -/
theorem all_onePair_zeroZeroFree_pos_cycles_finite_and_sharp :
    (∀ c : ℤ, 1 ≤ c → {p : ℕ × ℕ × ℤ | IsPosOnePairZeroZeroFreeCycle c p}.Finite) ∧
    IsPosOnePairZeroZeroFreeCycle 5 (1, 2, 23) ∧
    IsPosOnePairZeroZeroFreeCycle (-1) (1, 1, 5) := by
  obtain ⟨C₉, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨fun c hc => ?_, by unfold IsPosOnePairZeroZeroFreeCycle; norm_num,
    by unfold IsPosOnePairZeroZeroFreeCycle; norm_num⟩
  set M₀ : ℕ := Nat.ceil ((Nat.factorial 10 : ℝ) * (3 : ℝ) ^ (9 : ℕ) * 2 * (c : ℝ) * C₉) + 1
  let fullBox : Finset (ℕ × ℕ × ℤ) :=
    (Finset.Ico 1 M₀).biUnion fun L =>
      (Finset.Ico 1 M₀).biUnion fun M =>
        (Finset.Icc (1 : ℤ) (c + 2 * c * (3 : ℤ) ^ (2 * M₀))).image fun x0 => (L, M, x0)
  refine fullBox.finite_toSet.subset ?_
  rintro ⟨L, M, x0⟩ hcyc
  have hbd := onePair_pos_offset_forces_D_pos_L_lt_M_and_height_bounds hc hcyc
  have hM_lt : M < M₀ := (onePair_wu_kappa9_exp_poly_bound hmeas hc hcyc).2
  have hL_lt : L < M₀ := lt_trans hbd.2.1 hM_lt
  have h3_mono : (3 : ℤ) ^ (L + M) ≤ (3 : ℤ) ^ (2 * M₀) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hx0_hi : x0 ≤ c + 2 * c * (3 : ℤ) ^ (2 * M₀) := by nlinarith [hbd.2.2.2.2]
  simp only [fullBox, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
    Finset.mem_Icc]
  exact ⟨L, ⟨hcyc.1, hL_lt⟩, M, ⟨hcyc.2.1, hM_lt⟩, x0, ⟨hcyc.2.2.1, hx0_hi⟩, rfl⟩

end

end CollatzAnalytic.OnePairPillaiFinitenessBase

/- APAF Bioinformatics | OnePairPillaiFinitenessBase.lean | Approved | 2026-12-24 -/
