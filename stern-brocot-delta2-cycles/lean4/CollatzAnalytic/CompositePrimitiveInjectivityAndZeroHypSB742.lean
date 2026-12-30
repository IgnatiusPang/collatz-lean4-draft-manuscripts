/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.AllKBlockPeriodicFinitenessBase
import CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-!
# Composite Primitive Block Fixed-Point Injectivity & Zero-Hypothesis `SB #742` Upgrade (`SB #745`)

Pure-Mathlib, zero-axiom foundational module formalising `W92-C1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Padics`,
zero `maxHeartbeats` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
`collatz_conjecture_closed = false`):

1. Canonical `2`-adic orbit validity for every odd `c` and non-empty parity block `P`.
2. Exact `2`-adic valuation readouts: `v_2(x_c*(P)) = v_2(c) + lead_0(P)` (`c ≠ 0`, `1 ≤ m`)
   and `v_2(x_1*(P) + 1) = lead_1(P)` (`m < |P|`).
3. Fixed-point injectivity across all primitive words (`c ≠ 0`) and pairwise distinctness
   across all cyclic rotations `wordRot P j` (`0 ≤ j < |P|`).
4. Zero-hypothesis multi-pattern `SB #742` upgrade: on any simple positive `3x + c` cycle
   factored as `P_0^{L_0} ⋯ P_{d-1}^{L_{d-1}}` (`d ≥ 2`), zero blocks hit their fixed points.
-/

namespace CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742

open scoped BigOperators
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.AllKBlockPeriodicFinitenessBase
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase

/-! ## 1. Block Composition, Rational Fixed Points & `2`-Adic Helpers -/

/-- Rational fixed point `x_c*(P) = c * C(P) / D(P)` of a parity block `P`. -/
def blockFixedPtQ (c : ℤ) (P : List Bool) : ℚ :=
  (c : ℚ) * (blockCarry P : ℚ) / (blockDenom P : ℚ)

/-- Additivity of `blockOnes` under concatenation. -/
lemma blockOnes_append (l₁ l₂ : List Bool) :
    blockOnes (l₁ ++ l₂) = blockOnes l₁ + blockOnes l₂ := by
  induction l₁ with
  | nil => simp [blockOnes]
  | cons b bs ih => simp only [List.cons_append, blockOnes, ih]; omega

/-- Length of repeating `P` exactly `k` times. -/
lemma length_replicate_flatten (P : List Bool) :
    ∀ k : ℕ, (List.replicate k P).flatten.length = k * P.length
  | 0 => by simp
  | k + 1 => by simp only [List.replicate_succ, List.flatten_cons, List.length_append,
      length_replicate_flatten P k]; ring

/-- Head-first composition law for `blockApplyQ`. -/
lemma blockApplyQ_append (c : ℤ) (P Q : List Bool) (x : ℚ) :
    blockApplyQ c (P ++ Q) x = blockApplyQ c Q (blockApplyQ c P x) := by
  induction P generalizing x with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, blockApplyQ, ih]

/-- For every non-empty block `P`, `x_c*(P)` is a fixed point of `blockApplyQ c P`. -/
theorem blockApplyQ_fixedPtQ_eq (c : ℤ) {P : List Bool} (hP : 1 ≤ P.length) :
    blockApplyQ c P (blockFixedPtQ c P) = blockFixedPtQ c P := by
  have hD_ne : (blockDenom P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (block_denom_odd_and_ne_zero hP).2
  apply mul_left_cancel₀ (pow_ne_zero P.length (by norm_num : (2 : ℚ) ≠ 0))
  rw [blockApplyQ_affine_eq]
  have hD_eq : (blockDenom P : ℚ) = (2 : ℚ) ^ P.length - (3 : ℚ) ^ blockOnes P := by
    unfold blockDenom; push_cast; rfl
  unfold blockFixedPtQ; field_simp [hD_ne]; rw [hD_eq]; ring

/-- Repeating a block preserves its rational fixed point. -/
theorem blockFixedPtQ_replicate_eq (c : ℤ) {P : List Bool} (hP : 1 ≤ P.length)
    {k : ℕ} (hk : 1 ≤ k) :
    blockFixedPtQ c (List.replicate k P).flatten = blockFixedPtQ c P := by
  set Pk := (List.replicate k P).flatten
  have hPk_len : 1 ≤ Pk.length := by rw [length_replicate_flatten]; exact Nat.mul_pos hk hP
  have hPk_D : (blockDenom Pk : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (block_denom_odd_and_ne_zero hPk_len).2
  have hfix : blockApplyQ c Pk (blockFixedPtQ c P) = blockFixedPtQ c P := by
    have hgen : ∀ n : ℕ, blockApplyQ c (List.replicate n P).flatten (blockFixedPtQ c P) =
        blockFixedPtQ c P := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [List.replicate_succ, List.flatten_cons, blockApplyQ_append,
          blockApplyQ_fixedPtQ_eq c hP, ih]
    exact hgen k
  have haff := blockApplyQ_affine_eq c Pk (blockFixedPtQ c P)
  rw [hfix] at haff
  have hD_eq : (blockDenom Pk : ℚ) = (2 : ℚ) ^ Pk.length - (3 : ℚ) ^ blockOnes Pk := by
    unfold blockDenom; push_cast; rfl
  exact ((eq_div_iff hPk_D).mpr (by rw [hD_eq]; linarith) :
    blockFixedPtQ c P = (c : ℚ) * (blockCarry Pk : ℚ) / (blockDenom Pk : ℚ)).symm

private lemma rat_cross_of_div {q : ℚ} {a d : ℤ} (hd_ne : d ≠ 0) (hq : q = (a : ℚ) / (d : ℚ)) :
    q.num * d = a * (q.den : ℤ) := by
  have h1 : q * (d : ℚ) = (a : ℚ) := by rw [hq, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd_ne)]
  have h2 := congrArg (· * (q.den : ℚ)) h1
  rw [show q * (d : ℚ) * (q.den : ℚ) = (q * (q.den : ℚ)) * (d : ℚ) by ring, q.mul_den_eq_num] at h2
  exact_mod_cast h2

private lemma v2_eq_fact (n : ℕ) : padicValNat 2 n = n.factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

private lemma v2_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat 2 (m * n) = padicValNat 2 m + padicValNat 2 n := by
  simp only [v2_eq_fact, Nat.factorization_mul hm hn, Finsupp.add_apply]

private lemma v2_zero_of_odd {n : ℕ} (h : n % 2 = 1) : padicValNat 2 n = 0 := by
  rw [v2_eq_fact]; exact Nat.factorization_eq_zero_of_not_dvd (by omega)

private lemma v2_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  rw [v2_eq_fact, Nat.Prime.factorization_pow Nat.prime_two]; simp

private lemma rat_div_odd_den_and_v2 {q : ℚ} {a d : ℤ}
    (hd_odd : d % 2 = 1) (hd_ne : d ≠ 0) (hq : q = (a : ℚ) / (d : ℚ)) :
    q.den % 2 = 1 ∧ padicValNat 2 q.num.natAbs = padicValNat 2 a.natAbs := by
  have hint := rat_cross_of_div hd_ne hq
  have hdvd : q.den ∣ d.natAbs := q.reduced.symm.dvd_of_dvd_mul_left (by
    have hz : (q.den : ℤ) ∣ q.num * d := ⟨a, by linarith⟩
    simpa only [Int.natAbs_mul] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz))
  have hden_odd : q.den % 2 = 1 := by
    obtain ⟨t, ht⟩ := hdvd; have hda : d.natAbs % 2 = 1 := by omega
    rw [ht] at hda; exact Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hda)).1
  refine ⟨hden_odd, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; rw [hq, Int.cast_zero, zero_div]; simp
  · have hqnum_ne : q.num.natAbs ≠ 0 := fun h0 => by
      have hqn0 : q.num = 0 := Int.natAbs_eq_zero.mp h0
      rw [hqn0, zero_mul] at hint
      exact ha0 ((mul_eq_zero.mp hint.symm).resolve_right (Nat.cast_ne_zero.mpr q.den_pos.ne'))
    have hnat : q.num.natAbs * d.natAbs = a.natAbs * q.den := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hint
    have hv := congrArg (padicValNat 2) hnat
    have hda_odd : d.natAbs % 2 = 1 := by omega
    rw [v2_mul hqnum_ne (by omega), v2_mul (by omega) q.den_pos.ne',
      v2_zero_of_odd hda_odd, v2_zero_of_odd hden_odd, add_zero, add_zero] at hv
    exact hv

private lemma two_dvd_rat_den_of_div {q : ℚ} {a d : ℤ}
    (hd_pos : 0 < d) (ha_odd : a % 2 ≠ 0) (h2d : (2 : ℤ) ∣ d) (hq : q = (a : ℚ) / (d : ℚ)) :
    2 ∣ q.den := by
  have hint := rat_cross_of_div hd_pos.ne' hq
  have hcop : Nat.Coprime 2 a.natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have : (2 : ℤ) ∣ a := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd); omega
  refine hcop.dvd_of_dvd_mul_left ?_
  have hz : (2 : ℤ) ∣ a * (q.den : ℤ) := by rw [← hint]; exact dvd_mul_of_dvd_right h2d _
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz)

/-! ## 2. Canonical `2`-Adic Shortcut Orbit Validity (`0` `Padic` Imports) -/

/-- Exact `2`-adic parity validity of applying block `P` starting from `x : ℚ`. -/
def isTwoAdicValidOrbit (c : ℤ) : List Bool → ℚ → Prop
  | [], _ => True
  | b :: bs, x =>
      x.den % 2 = 1 ∧ decide (x.num % 2 ≠ 0) = b ∧
        isTwoAdicValidOrbit c bs (qShortcut c b x)

lemma isTwoAdicValidOrbit_append (c : ℤ) (P Q : List Bool) (x : ℚ) :
    isTwoAdicValidOrbit c (P ++ Q) x ↔
      isTwoAdicValidOrbit c P x ∧ isTwoAdicValidOrbit c Q (blockApplyQ c P x) := by
  induction P generalizing x with
  | nil => simp [isTwoAdicValidOrbit, blockApplyQ]
  | cons b bs ih => simp only [List.cons_append, isTwoAdicValidOrbit, blockApplyQ, ih, and_assoc]

private lemma two_dvd_den_qShortcut (c : ℤ) (b : Bool) (x : ℚ) (h : 2 ∣ x.den) :
    2 ∣ (qShortcut c b x).den := by
  have hnum_odd : x.num % 2 ≠ 0 := fun hev => by
    have h2n : 2 ∣ x.num.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by omega : (2 : ℤ) ∣ x.num))
    have h2g : 2 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h2n h
    rw [x.reduced] at h2g; omega
  have hmul_eq : x * (x.den : ℚ) = (x.num : ℚ) := x.mul_den_eq_num
  have h2d_pos : (0 : ℤ) < 2 * (x.den : ℤ) := by have := x.den_pos; omega
  cases b with
  | false =>
      have hq : qShortcut c false x = (x.num : ℚ) / ((2 * (x.den : ℤ) : ℤ) : ℚ) := by
        unfold qShortcut; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
        rw [div_eq_div_iff (by norm_num) (by positivity)]; linarith
      exact two_dvd_rat_den_of_div h2d_pos hnum_odd (dvd_mul_right _ _) hq
  | true =>
      have hodd : (3 * x.num + c * (x.den : ℤ)) % 2 ≠ 0 := by
        have hcd : (c * (x.den : ℤ)) % 2 = 0 := by rw [Int.mul_emod, show (x.den : ℤ) % 2 = 0 by omega]; norm_num
        omega
      have hq : qShortcut c true x = ((3 * x.num + c * (x.den : ℤ) : ℤ) : ℚ) / ((2 * (x.den : ℤ) : ℤ) : ℚ) := by
        unfold qShortcut; simp only [↓reduceIte]; push_cast
        rw [div_eq_div_iff (by norm_num) (by positivity)]; linarith
      exact two_dvd_rat_den_of_div h2d_pos hodd (dvd_mul_right _ _) hq

private lemma two_dvd_den_blockApplyQ (c : ℤ) (P : List Bool) (x : ℚ) (h : 2 ∣ x.den) :
    2 ∣ (blockApplyQ c P x).den := by
  induction P generalizing x with
  | nil => exact h
  | cons _ _ ih => exact ih _ (two_dvd_den_qShortcut c _ x h)

private lemma qShortcut_step_2adic_of_odd_c {c : ℤ} (hc_odd : c % 2 ≠ 0) (b : Bool) (x : ℚ)
    (hden : x.den % 2 = 1) :
    (decide (x.num % 2 ≠ 0) = b → (qShortcut c b x).den % 2 = 1) ∧
    (decide (x.num % 2 ≠ 0) ≠ b → 2 ∣ (qShortcut c b x).den) := by
  have hmul_eq : x * (x.den : ℚ) = (x.num : ℚ) := x.mul_den_eq_num
  have hd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have hd_neZ : (x.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have h2d_pos : (0 : ℤ) < 2 * (x.den : ℤ) := by have := x.den_pos; omega
  have hcd_odd : (c * (x.den : ℤ)) % 2 = 1 := by
    rw [Int.mul_emod, show c % 2 = 1 by omega, show (x.den : ℤ) % 2 = 1 by omega]; norm_num
  constructor
  · intro hm; cases b with
    | false =>
        have hev : x.num % 2 = 0 := by simpa using hm
        have h2 : (x.num : ℚ) = 2 * ((x.num / 2 : ℤ) : ℚ) := by
          exact_mod_cast (by omega : x.num = 2 * (x.num / 2))
        have hq : qShortcut c false x = ((x.num / 2 : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
          unfold qShortcut; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
          rw [div_eq_div_iff (by norm_num) hd_ne]; linarith
        exact (rat_div_odd_den_and_v2 (by omega) hd_neZ hq).1
    | true =>
        have hodd : x.num % 2 ≠ 0 := by simpa using hm
        have h2 : (3 * x.num + c * (x.den : ℤ) : ℚ) =
            2 * (((3 * x.num + c * (x.den : ℤ)) / 2 : ℤ) : ℚ) := by
          exact_mod_cast (by omega : 3 * x.num + c * (x.den : ℤ) =
            2 * ((3 * x.num + c * (x.den : ℤ)) / 2))
        have hq : qShortcut c true x =
            (((3 * x.num + c * (x.den : ℤ)) / 2 : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
          unfold qShortcut; simp only [↓reduceIte]; push_cast
          rw [div_eq_div_iff (by norm_num) hd_ne]; push_cast at h2; linarith
        exact (rat_div_odd_den_and_v2 (by omega) hd_neZ hq).1
  · intro hmis; cases b with
    | false =>
        have hodd : x.num % 2 ≠ 0 := by simpa using hmis
        have hq : qShortcut c false x = (x.num : ℚ) / ((2 * (x.den : ℤ) : ℤ) : ℚ) := by
          unfold qShortcut; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast
          rw [div_eq_div_iff (by norm_num) (by positivity)]; linarith
        exact two_dvd_rat_den_of_div h2d_pos hodd (dvd_mul_right _ _) hq
    | true =>
        have hev : x.num % 2 = 0 := by simpa using hmis
        have hq : qShortcut c true x =
            ((3 * x.num + c * (x.den : ℤ) : ℤ) : ℚ) / ((2 * (x.den : ℤ) : ℤ) : ℚ) := by
          unfold qShortcut; simp only [↓reduceIte]; push_cast
          rw [div_eq_div_iff (by norm_num) (by positivity)]; linarith
        exact two_dvd_rat_den_of_div h2d_pos (by omega) (dvd_mul_right _ _) hq

/-- **Canonical `2`-Adic Orbit Validity (`W92-C1a`, `0` Axioms).** -/
theorem blockApplyQ_2adic_orbit_valid_of_fixed_point
    {c : ℤ} (hc_odd : c % 2 ≠ 0) {P : List Bool} (hP : 1 ≤ P.length) :
    (blockFixedPtQ c P).den % 2 = 1 ∧
    isTwoAdicValidOrbit c P (blockFixedPtQ c P) ∧
    blockApplyQ c P (blockFixedPtQ c P) = blockFixedPtQ c P := by
  have hD := block_denom_odd_and_ne_zero hP
  have hden_odd : (blockFixedPtQ c P).den % 2 = 1 :=
    (rat_div_odd_den_and_v2 (a := c * blockCarry P) hD.1 hD.2 (by unfold blockFixedPtQ; push_cast; rfl)).1
  have hfix := blockApplyQ_fixedPtQ_eq c hP
  have hvalid : ∀ (Q : List Bool) (x : ℚ), x.den % 2 = 1 →
      (blockApplyQ c Q x).den % 2 = 1 → isTwoAdicValidOrbit c Q x := fun Q => by
    induction Q with
    | nil => intro _ _ _; trivial
    | cons b bs ih =>
        intro x hx hres
        have hst := qShortcut_step_2adic_of_odd_c hc_odd b x hx
        by_cases hm : decide (x.num % 2 ≠ 0) = b
        · exact ⟨hx, hm, ih _ (hst.1 hm) hres⟩
        · have h2 := two_dvd_den_blockApplyQ c bs _ (hst.2 hm)
          change (blockApplyQ c bs (qShortcut c b x)).den % 2 = 1 at hres; omega
  exact ⟨hden_odd, hvalid P _ hden_odd (by rw [hfix]; exact hden_odd), hfix⟩

lemma twoAdicValidOrbit_unique {c : ℤ} {P Q : List Bool} {x : ℚ}
    (hlen : P.length = Q.length)
    (hP : isTwoAdicValidOrbit c P x) (hQ : isTwoAdicValidOrbit c Q x) : P = Q := by
  induction P generalizing Q x with
  | nil => cases Q with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih => cases Q with
    | nil => simp at hlen
    | cons b bs =>
        have hab : a = b := hP.2.1.symm.trans hQ.2.1; subst hab
        exact congrArg (a :: ·) (ih (by simpa using hlen) hP.2.2 hQ.2.2)

/-! ## 3. Exact `2`-Adic Valuation Readouts (`lead_0` and `lead_1`) -/

/-- Length of the maximal leading run of bit `b`. -/
def leadingRun (b : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => if x = b then leadingRun b xs + 1 else 0

private lemma three_pow_odd_mod2 (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega

private lemma v2_mul_odd (k : ℕ) {n : ℕ} (hodd : n % 2 = 1) :
    padicValNat 2 (2 ^ k * n) = k := by
  rw [v2_mul (by positivity) (by omega), v2_pow, v2_zero_of_odd hodd, add_zero]

private lemma blockCarry_factor_leadingRun_false :
    ∀ {P : List Bool}, 1 ≤ blockOnes P →
      ∃ u : ℤ, u % 2 = 1 ∧ blockCarry P = (2 : ℤ) ^ leadingRun false P * u
  | [], h => by simp [blockOnes] at h
  | true :: bs, _ => ⟨blockCarry (true :: bs), by
      have := three_pow_odd_mod2 (blockOnes bs); unfold blockCarry; simp only [↓reduceIte]; omega,
      by simp [leadingRun]⟩
  | false :: bs, h => by
      obtain ⟨u, hu, heq⟩ := blockCarry_factor_leadingRun_false (by simpa [blockOnes] using h)
      exact ⟨u, hu, by simp only [blockCarry, Bool.false_eq_true, ↓reduceIte, add_zero,
        leadingRun, pow_succ', heq]; ring⟩

private lemma blockDenom_add_carry_factor_leadingRun_true :
    ∀ (P : List Bool), blockOnes P < P.length →
      ∃ u : ℤ, u % 2 = 1 ∧ blockDenom P + blockCarry P = (2 : ℤ) ^ leadingRun true P * u
  | [], h => by simp [blockOnes] at h
  | false :: bs, _ => ⟨blockDenom (false :: bs) + blockCarry (false :: bs), by
      have := three_pow_odd_mod2 (blockOnes bs)
      unfold blockDenom blockCarry; simp only [List.length_cons, blockOnes,
        Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, pow_succ']; omega,
      by simp [leadingRun]⟩
  | true :: bs, h => by
      have hbs : blockOnes bs < bs.length := by
        simp only [blockOnes, ↓reduceIte, List.length_cons] at h; omega
      obtain ⟨u, hu, heq⟩ := blockDenom_add_carry_factor_leadingRun_true bs hbs
      refine ⟨u, hu, ?_⟩
      have hst : blockDenom (true :: bs) + blockCarry (true :: bs) =
          2 * (blockDenom bs + blockCarry bs) := by
        have hd : blockDenom (true :: bs) = 2 * (2 : ℤ) ^ bs.length - 3 * (3 : ℤ) ^ blockOnes bs := by
          unfold blockDenom; simp only [List.length_cons, blockOnes, ↓reduceIte, pow_succ', pow_add]; ring
        have hc : blockCarry (true :: bs) = 2 * blockCarry bs + (3 : ℤ) ^ blockOnes bs := by
          change 2 * blockCarry bs + (if true then (3 : ℤ) ^ blockOnes bs else 0) = _; simp
        rw [hd, hc]; unfold blockDenom; ring
      rw [hst, heq, show leadingRun true (true :: bs) = leadingRun true bs + 1 by simp [leadingRun],
        pow_succ']; ring

/-- **Exact `2`-Adic Valuation Readouts (`W92-C1a`, `0` Axioms).** -/
theorem fixedPtQ_2adic_valuation_readouts
    {c : ℤ} (hc : c ≠ 0) {P : List Bool} (hP : 1 ≤ P.length) :
    (1 ≤ blockOnes P →
      (blockFixedPtQ c P).den % 2 = 1 ∧
      padicValNat 2 (blockFixedPtQ c P).num.natAbs =
        padicValNat 2 c.natAbs + leadingRun false P) ∧
    (blockOnes P < P.length →
      (blockFixedPtQ 1 P + 1).den % 2 = 1 ∧
      padicValNat 2 (blockFixedPtQ 1 P + 1).num.natAbs = leadingRun true P) := by
  have hD := block_denom_odd_and_ne_zero hP
  constructor
  · intro hm
    obtain ⟨u, hu, hC⟩ := blockCarry_factor_leadingRun_false hm
    have hv := rat_div_odd_den_and_v2 hD.1 hD.2 (by unfold blockFixedPtQ; push_cast; rfl :
      blockFixedPtQ c P = ((c * blockCarry P : ℤ) : ℚ) / (blockDenom P : ℚ))
    refine ⟨hv.1, ?_⟩
    rw [hv.2, hC, Int.natAbs_mul, Int.natAbs_mul,
      show ((2 : ℤ) ^ leadingRun false P).natAbs = 2 ^ leadingRun false P by rw [Int.natAbs_pow]; norm_num,
      v2_mul (by omega) (Nat.mul_ne_zero (by positivity) (by omega)),
      v2_mul_odd (leadingRun false P) (by omega)]
  · intro hlt
    obtain ⟨u, hu, hDC⟩ := blockDenom_add_carry_factor_leadingRun_true P hlt
    have hD_ne : (blockDenom P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD.2
    have hq : blockFixedPtQ 1 P + 1 = ((blockDenom P + blockCarry P : ℤ) : ℚ) / (blockDenom P : ℚ) := by
      unfold blockFixedPtQ; push_cast; field_simp [hD_ne]; ring
    have hv := rat_div_odd_den_and_v2 hD.1 hD.2 hq
    refine ⟨hv.1, ?_⟩
    rw [hv.2, hDC, Int.natAbs_mul,
      show ((2 : ℤ) ^ leadingRun true P).natAbs = 2 ^ leadingRun true P by rw [Int.natAbs_pow]; norm_num,
      v2_mul_odd (leadingRun true P) (by omega)]

/-! ## 4. Primitive Block Injectivity & Rotation Distinctness (`W92-C1a`) -/

/-- Periodic bit lookup for a non-empty word `P`. -/
def bitAt (P : List Bool) (i : ℕ) : Bool := P.getD (i % P.length) false

/-- Infinite periodic equality `P^∞ = Q^∞`. -/
def SameInfWord (P Q : List Bool) : Prop :=
  1 ≤ P.length ∧ 1 ≤ Q.length ∧ ∀ i : ℕ, bitAt P i = bitAt Q i

/-- Primitive parity word (no proper divisor period). -/
def IsPrimitiveWord (P : List Bool) : Prop :=
  1 ≤ P.length ∧
    ∀ d : ℕ, 1 ≤ d → d < P.length → d ∣ P.length → ∃ i : ℕ, bitAt P i ≠ bitAt P (i + d)

/-- Left cyclic rotation of `P` by `j` positions. -/
def wordRot (P : List Bool) (j : ℕ) : List Bool :=
  P.drop (j % P.length) ++ P.take (j % P.length)

private lemma getD_eq_getElem_of_lt {l : List Bool} {i : ℕ} (h : i < l.length) :
    l.getD i false = l[i] := by simp [List.getD, h]

private lemma getD_append_lt {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [getD_eq_getElem_of_lt (by rw [List.length_append]; omega), getD_eq_getElem_of_lt h,
    List.getElem_append_left h]

private lemma getD_append_ge {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) (h2 : i - l₁.length < l₂.length) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  rw [getD_eq_getElem_of_lt (by rw [List.length_append]; omega), getD_eq_getElem_of_lt h2,
    List.getElem_append_right h]

private lemma getD_replicate_flatten (P : List Bool) (k i : ℕ) (hi : i < k * P.length) :
    (List.replicate k P).flatten.getD i false = bitAt P i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      by_cases hlt : i < P.length
      · rw [getD_append_lt hlt, getD_eq_getElem_of_lt hlt]; unfold bitAt
        rw [Nat.mod_eq_of_lt hlt, getD_eq_getElem_of_lt hlt]
      · have hsub : i - P.length < k * P.length := by
          rw [show (k + 1) * P.length = P.length + k * P.length by ring] at hi; omega
        rw [getD_append_ge (by omega) (by rwa [length_replicate_flatten]), ih (i - P.length) hsub]
        unfold bitAt; congr 1
        conv_rhs => rw [show i = (i - P.length) + P.length by omega]
        exact (Nat.add_mod_right _ _).symm

private lemma infWord_gcd_period {P : List Bool} {L_b : ℕ}
    (_hPa : 1 ≤ P.length) (hPb : 1 ≤ L_b)
    (hper : ∀ i : ℕ, bitAt P i = bitAt P (i + L_b)) :
    ∀ i : ℕ, bitAt P i = bitAt P (i + Nat.gcd P.length L_b) := by
  set a := P.length; set g := Nat.gcd a L_b
  have hper_mul : ∀ m i : ℕ, bitAt P i = bitAt P (i + m * L_b) := fun m => by
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [ih i, hper (i + m * L_b)]; congr 1; ring_nf
  have hbez : (g : ℤ) = (a : ℤ) * Int.gcdA a L_b + (L_b : ℤ) * Int.gcdB a L_b :=
    Nat.gcd_eq_gcd_ab a L_b
  set k : ℕ := (Int.gcdA a L_b).natAbs + (Int.gcdB a L_b).natAbs + 1
  set u : ℕ := ((k : ℤ) * (L_b : ℤ) - Int.gcdA a L_b).toNat
  set v : ℕ := ((k : ℤ) * (a : ℤ) + Int.gcdB a L_b).toNat
  have hu_nn : 0 ≤ (k : ℤ) * (L_b : ℤ) - Int.gcdA a L_b := by
    have h1 : Int.gcdA a L_b ≤ (k : ℤ) := by have := Int.le_natAbs (a := Int.gcdA a L_b); omega
    nlinarith [show (1 : ℤ) ≤ (L_b : ℤ) by omega]
  have hv_nn : 0 ≤ (k : ℤ) * (a : ℤ) + Int.gcdB a L_b := by
    have h1 : -(k : ℤ) ≤ Int.gcdB a L_b := by
      have := Int.le_natAbs (a := -Int.gcdB a L_b); rw [Int.natAbs_neg] at this; omega
    nlinarith [show (1 : ℤ) ≤ (a : ℤ) by omega]
  have hguv : g + u * a = v * L_b := by
    exact_mod_cast (by rw [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn, hbez]; ring :
      (g : ℤ) + (u : ℤ) * (a : ℤ) = (v : ℤ) * (L_b : ℤ))
  intro i
  calc bitAt P i = bitAt P (i + v * L_b) := hper_mul v i
    _ = bitAt P (i + g + u * a) := by rw [← hguv, add_assoc]
    _ = bitAt P (i + g) := by unfold bitAt; rw [Nat.add_mul_mod_self_right]

/-- **2-Adic Fixed-Point Classification (`W92-C1a`, `0` Axioms).** -/
theorem composite_block_fixed_point_eq_iff_sameInfWord
    {c : ℤ} (hc : c ≠ 0) {Pa Pb : List Bool} (ha : 1 ≤ Pa.length) (hb : 1 ≤ Pb.length) :
    (blockCarry Pa * blockDenom Pb = blockCarry Pb * blockDenom Pa ↔
      blockFixedPtQ c Pa = blockFixedPtQ c Pb) ∧
    (blockFixedPtQ c Pa = blockFixedPtQ c Pb ↔ SameInfWord Pa Pb) := by
  have hDa_ne : (blockDenom Pa : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (block_denom_odd_and_ne_zero ha).2
  have hDb_ne : (blockDenom Pb : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (block_denom_odd_and_ne_zero hb).2
  have hc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hcross : blockCarry Pa * blockDenom Pb = blockCarry Pb * blockDenom Pa ↔
      blockFixedPtQ c Pa = blockFixedPtQ c Pb := by
    unfold blockFixedPtQ; rw [div_eq_div_iff hDa_ne hDb_ne]
    constructor
    · intro h
      have hz : ((blockCarry Pa * blockDenom Pb : ℤ) : ℚ) =
          ((blockCarry Pb * blockDenom Pa : ℤ) : ℚ) := congrArg Int.cast h
      simp only [Int.cast_mul] at hz; linear_combination (c : ℚ) * hz
    · intro h; exact_mod_cast (mul_left_cancel₀ hc_ne (by linear_combination h) :
        (blockCarry Pa : ℚ) * (blockDenom Pb : ℚ) = (blockCarry Pb : ℚ) * (blockDenom Pa : ℚ))
  refine ⟨hcross, ?_, ?_⟩
  · intro heq
    have hx1 : blockFixedPtQ 1 Pa = blockFixedPtQ 1 Pb := by
      have hz : ((blockCarry Pa * blockDenom Pb : ℤ) : ℚ) =
          ((blockCarry Pb * blockDenom Pa : ℤ) : ℚ) := congrArg Int.cast (hcross.mpr heq)
      simp only [Int.cast_mul] at hz
      unfold blockFixedPtQ; rw [div_eq_div_iff hDa_ne hDb_ne]; linear_combination hz
    set x := blockFixedPtQ 1 Pa
    have hvalid_rep : ∀ (P : List Bool), isTwoAdicValidOrbit 1 P x → blockApplyQ 1 P x = x →
        ∀ k : ℕ, isTwoAdicValidOrbit 1 (List.replicate k P).flatten x := fun P hv hf k => by
      induction k with
      | zero => trivial
      | succ _ ih => simp only [List.replicate_succ, List.flatten_cons, isTwoAdicValidOrbit_append, hf]; exact ⟨hv, ih⟩
    have hva := blockApplyQ_2adic_orbit_valid_of_fixed_point (by decide : (1 : ℤ) % 2 ≠ 0) ha
    have hvb := blockApplyQ_2adic_orbit_valid_of_fixed_point (by decide : (1 : ℤ) % 2 ≠ 0) hb
    have hlist_eq := twoAdicValidOrbit_unique
      (by rw [length_replicate_flatten, length_replicate_flatten, mul_comm])
      (hvalid_rep Pa hva.2.1 hva.2.2 Pb.length)
      (hvalid_rep Pb (hx1 ▸ hvb.2.1) (hx1 ▸ hvb.2.2) Pa.length)
    refine ⟨ha, hb, fun i => ?_⟩
    set m := i % (Pb.length * Pa.length)
    have hm_lt : m < Pb.length * Pa.length := Nat.mod_lt i (Nat.mul_pos hb ha)
    have hget := congrArg (fun l => l.getD m false) hlist_eq
    rw [getD_replicate_flatten Pa Pb.length m hm_lt,
      getD_replicate_flatten Pb Pa.length m (by rwa [mul_comm])] at hget
    change Pa.getD (m % Pa.length) false = Pb.getD (m % Pb.length) false at hget
    change Pa.getD (i % Pa.length) false = Pb.getD (i % Pb.length) false
    rwa [Nat.mod_mod_of_dvd i (dvd_mul_left Pa.length Pb.length),
      Nat.mod_mod_of_dvd i (dvd_mul_right Pb.length Pa.length)] at hget
  · rintro ⟨_, _, hinf⟩
    have hlen_eq : (List.replicate Pb.length Pa).flatten.length =
        (List.replicate Pa.length Pb).flatten.length := by
      rw [length_replicate_flatten, length_replicate_flatten, mul_comm]
    have hlist_eq : (List.replicate Pb.length Pa).flatten =
        (List.replicate Pa.length Pb).flatten := List.ext_getElem hlen_eq fun i hi1 hi2 => by
      have h1 := getD_replicate_flatten Pa Pb.length i (by rwa [← length_replicate_flatten])
      have h2 := getD_replicate_flatten Pb Pa.length i (by rwa [← length_replicate_flatten])
      rw [getD_eq_getElem_of_lt hi1] at h1; rw [getD_eq_getElem_of_lt hi2] at h2
      rw [h1, h2, hinf i]
    calc blockFixedPtQ c Pa
        = blockFixedPtQ c (List.replicate Pb.length Pa).flatten := (blockFixedPtQ_replicate_eq c ha hb).symm
      _ = blockFixedPtQ c (List.replicate Pa.length Pb).flatten := by rw [hlist_eq]
      _ = blockFixedPtQ c Pb := blockFixedPtQ_replicate_eq c hb ha

/-- **Primitive Block Fixed-Point Injectivity (`W92-C1a`, `0` Axioms).** -/
theorem composite_block_fixed_point_eq_iff_prim_eq
    {c : ℤ} (hc : c ≠ 0) {Pa Pb : List Bool}
    (ha : IsPrimitiveWord Pa) (hb : IsPrimitiveWord Pb) :
    (blockCarry Pa * blockDenom Pb = blockCarry Pb * blockDenom Pa ↔ Pa = Pb) ∧
    (blockFixedPtQ c Pa = blockFixedPtQ c Pb ↔ Pa = Pb) := by
  have hiff := composite_block_fixed_point_eq_iff_sameInfWord hc ha.1 hb.1
  have hfp_eq : blockFixedPtQ c Pa = blockFixedPtQ c Pb ↔ Pa = Pb := by
    rw [hiff.2]
    refine ⟨fun ⟨_, _, hinf⟩ => ?_, fun h => by subst h; exact ⟨ha.1, hb.1, fun _ => rfl⟩⟩
    set g := Nat.gcd Pa.length Pb.length
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left Pb.length ha.1
    have hg_a : g = Pa.length := by
      by_contra hne
      obtain ⟨i, hi⟩ := ha.2 g hg_pos (lt_of_le_of_ne (Nat.gcd_le_left _ ha.1) hne) (Nat.gcd_dvd_left _ _)
      exact hi (infWord_gcd_period ha.1 hb.1 (fun k => by
        rw [hinf k, hinf (k + Pb.length)]; unfold bitAt; rw [Nat.add_mod_right]) i)
    have hg_b : g = Pb.length := by
      by_contra hne
      obtain ⟨i, hi⟩ := hb.2 g hg_pos (lt_of_le_of_ne (Nat.gcd_le_right _ hb.1) hne) (Nat.gcd_dvd_right _ _)
      have hper_b := infWord_gcd_period hb.1 ha.1 (fun k => by
        rw [← hinf k, ← hinf (k + Pa.length)]; unfold bitAt; rw [Nat.add_mod_right]) i
      rw [Nat.gcd_comm] at hper_b; exact hi hper_b
    refine List.ext_getElem (hg_a.symm.trans hg_b) fun i hi1 hi2 => ?_
    have hi := hinf i; unfold bitAt at hi
    rwa [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2,
      getD_eq_getElem_of_lt hi1, getD_eq_getElem_of_lt hi2] at hi
  exact ⟨hiff.1.trans hfp_eq, hfp_eq⟩

private lemma length_wordRot (P : List Bool) (hP : 1 ≤ P.length) (j : ℕ) :
    (wordRot P j).length = P.length := by
  have := Nat.mod_lt j hP; unfold wordRot; simp only [List.length_append, List.length_drop, List.length_take]; omega

private lemma bitAt_wordRot (P : List Bool) (hP : 1 ≤ P.length) (j i : ℕ) :
    bitAt (wordRot P j) i = bitAt P (i + j) := by
  set s := j % P.length; have hs_lt : s < P.length := Nat.mod_lt j hP
  set m := i % P.length; have hm_lt : m < P.length := Nat.mod_lt i hP
  unfold bitAt; rw [length_wordRot P hP j]; unfold wordRot
  by_cases hcmp : m < P.length - s
  · have hmod : (i + j) % P.length = s + m := by
      rw [Nat.add_mod, Nat.add_comm, Nat.mod_eq_of_lt (by omega : s + m < P.length)]
    rw [getD_append_lt (by rw [List.length_drop]; omega),
      getD_eq_getElem_of_lt (by rw [List.length_drop]; omega), List.getElem_drop, hmod,
      getD_eq_getElem_of_lt (by omega : s + m < P.length)]
  · have hmod : (i + j) % P.length = m - (P.length - s) := by
      rw [Nat.add_mod, show i % P.length + j % P.length = (m - (P.length - s)) + P.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [getD_append_ge (by rw [List.length_drop]; omega) (by rw [List.length_drop, List.length_take]; omega),
      List.length_drop, getD_eq_getElem_of_lt (by rw [List.length_take]; omega), List.getElem_take,
      hmod, getD_eq_getElem_of_lt (by omega : m - (P.length - s) < P.length)]

lemma isPrimitiveWord_wordRot {P : List Bool} (hP : IsPrimitiveWord P) (j : ℕ) :
    IsPrimitiveWord (wordRot P j) := by
  have hlen := length_wordRot P hP.1 j
  refine ⟨hlen ▸ hP.1, fun d hd1 hdlt hdd => ?_⟩
  rw [hlen] at hdlt hdd; obtain ⟨i, hi⟩ := hP.2 d hd1 hdlt hdd
  set k := i + (P.length - j % P.length); refine ⟨k, ?_⟩
  rw [bitAt_wordRot P hP.1 j k, bitAt_wordRot P hP.1 j (k + d)]
  have h1 : (k + j) % P.length = i % P.length := by
    have hlt := Nat.mod_lt j hP.1
    have heq : k + j = i + P.length * (1 + j / P.length) := by
      dsimp [k]; nlinarith [Nat.sub_add_cancel hlt.le, Nat.mod_add_div j P.length]
    rw [heq]; exact Nat.add_mul_mod_self_left i P.length _
  have h2 : (k + d + j) % P.length = (i + d) % P.length := by
    rw [show k + d + j = (k + j) + d by omega, Nat.add_mod, h1, ← Nat.add_mod]
  unfold bitAt at hi ⊢; rw [h1, h2]; exact hi

/-- **Pairwise Distinct Fixed Points Across All Cyclic Rotations (`W92-C1a`, `0` Axioms).** -/
theorem composite_primitive_rotation_fixed_points_distinct
    {c : ℤ} (hc : c ≠ 0) {P : List Bool} (hP : IsPrimitiveWord P) :
    (∀ j : ℕ, 0 < j → j < P.length → blockFixedPtQ c (wordRot P j) ≠ blockFixedPtQ c P) ∧
    (∀ i j : ℕ, i < j → j < P.length →
      blockFixedPtQ c (wordRot P i) ≠ blockFixedPtQ c (wordRot P j)) := by
  have hbase : ∀ (Q : List Bool), IsPrimitiveWord Q →
      ∀ j : ℕ, 0 < j → j < Q.length → blockFixedPtQ c (wordRot Q j) ≠ blockFixedPtQ c Q := by
    intro Q hQ j hj0 hjlt heq
    have hrot_eq := (composite_block_fixed_point_eq_iff_prim_eq hc (isPrimitiveWord_wordRot hQ j) hQ).2.mp heq
    obtain ⟨i, hi⟩ := hQ.2 (Nat.gcd Q.length j) (Nat.gcd_pos_of_pos_right _ hj0)
      (lt_of_le_of_lt (Nat.gcd_le_right _ hj0) hjlt) (Nat.gcd_dvd_left _ _)
    exact hi (infWord_gcd_period hQ.1 hj0 (fun k => by rw [← bitAt_wordRot Q hQ.1 j k, hrot_eq]) i)
  refine ⟨hbase P hP, fun i j hij hjlt => ?_⟩
  have hi_len := length_wordRot P hP.1 i
  have hcomp : wordRot (wordRot P i) (j - i) = wordRot P j :=
    List.ext_getElem (by rw [length_wordRot _ (hi_len ▸ hP.1), hi_len, length_wordRot P hP.1]) fun k hk1 hk2 => by
      have hLHS : bitAt (wordRot (wordRot P i) (j - i)) k = (wordRot (wordRot P i) (j - i))[k] := by
        unfold bitAt; rw [Nat.mod_eq_of_lt hk1, getD_eq_getElem_of_lt hk1]
      have hRHS : bitAt (wordRot P j) k = (wordRot P j)[k] := by
        unfold bitAt; rw [Nat.mod_eq_of_lt hk2, getD_eq_getElem_of_lt hk2]
      rw [← hLHS, bitAt_wordRot _ (hi_len ▸ hP.1), bitAt_wordRot P hP.1,
        show k + (j - i) + i = k + j by omega, ← bitAt_wordRot P hP.1, hRHS]
  rw [← hcomp]
  exact Ne.symm (hbase (wordRot P i) (isPrimitiveWord_wordRot hP i) (j - i) (by omega) (by rw [hi_len]; omega))

/-! ## 5. Zero-Hypothesis Multi-Pattern Upgrade of `SB #742` (`W92-C1a`) -/

/-- **Zero-Hypothesis Multi-Pattern Fixed-Point Avoidance (`SB #742` Upgrade, `0` Axioms).** -/
theorem simple_pos_multi_pattern_cycle_zero_fixed_point_hits_sb742_upgrade
    {c : ℤ} (_hc : 1 ≤ c) {blocks : List (List Bool)} (hd : 2 ≤ blocks.length)
    (hpos : ∀ P ∈ blocks, 1 ≤ P.length)
    (L : Fin blocks.length → ℕ) (hL : ∀ j, 1 ≤ L j)
    (x : Fin (blocks.length + 1) → ℤ) (_hx : ∀ j, 1 ≤ x j)
    (_hcyc : x ⟨blocks.length, Nat.lt_succ_self _⟩ = x ⟨0, by omega⟩)
    (_hrec : ∀ j : Fin blocks.length,
      let P := blocks.get j
      (2 : ℤ) ^ (P.length * L j) * (blockDenom P * x ⟨j.1 + 1, by omega⟩ - c * blockCarry P) =
        (3 : ℤ) ^ (blockOnes P * L j) * (blockDenom P * x ⟨j.1, by omega⟩ - c * blockCarry P))
    (hmin_period : ∀ (j : Fin blocks.length),
      blockDenom (blocks.get j) * x ⟨j.1, by omega⟩ = c * blockCarry (blocks.get j) →
      ∀ y : ℤ, y = x ⟨j.1, by omega⟩ →
      blockApplyQ c (blocks.get j) (y : ℚ) = (y : ℚ) →
      (∑ i : Fin blocks.length, (blocks.get i).length * L i) ≤ (blocks.get j).length) :
    ∀ j : Fin blocks.length,
      blockDenom (blocks.get j) * x ⟨j.1, by omega⟩ ≠ c * blockCarry (blocks.get j) := by
  intro j hhit
  have hP_len : 1 ≤ (blocks.get j).length := hpos _ (List.get_mem blocks j)
  have hD_ne : (blockDenom (blocks.get j) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (block_denom_odd_and_ne_zero hP_len).2
  have hx_eq_fp : ((x ⟨j.1, by omega⟩ : ℤ) : ℚ) = blockFixedPtQ c (blocks.get j) := by
    unfold blockFixedPtQ; apply (eq_div_iff hD_ne).mpr
    exact_mod_cast (by linarith [hhit] : x ⟨j.1, by omega⟩ * blockDenom (blocks.get j) = c * blockCarry (blocks.get j))
  have hle := hmin_period j hhit (x ⟨j.1, by omega⟩) rfl (hx_eq_fp ▸ blockApplyQ_fixedPtQ_eq c hP_len)
  let j' : Fin blocks.length := ⟨(j.1 + 1) % blocks.length, Nat.mod_lt _ (by omega)⟩
  have hne : j' ≠ j := fun heq => by
    have hv := congrArg Fin.val heq; dsimp [j'] at hv
    by_cases hlast : j.1 + 1 = blocks.length
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hpair := Finset.sum_le_sum_of_subset (f := fun i : Fin blocks.length => (blocks.get i).length * L i)
    (Finset.subset_univ ({j, j'} : Finset (Fin blocks.length)))
  rw [Finset.sum_pair hne.symm] at hpair
  have h1 : (blocks.get j).length ≤ (blocks.get j).length * L j := Nat.le_mul_of_pos_right _ (hL j)
  have h2 : 1 ≤ (blocks.get j').length * L j' := Nat.mul_pos (hpos _ (List.get_mem _ _)) (hL j')
  omega

/-- **Direct Plug-In Upgrade of `SB #742` (`AllKBlockPeriodicFinitenessBase`, `0` Axioms).** -/
theorem all_simple_multi_pattern_pos_cycles_finite_zero_hyp
    (c : ℤ) (hc : 1 ≤ c) (blocks : List (List Bool)) (hd : 2 ≤ blocks.length)
    (hpos : ∀ P ∈ blocks, 1 ≤ P.length) :
    ∃ (S_star X_star : ℕ),
      ∀ (L : Fin blocks.length → ℕ) (x : Fin (blocks.length + 1) → ℤ),
        (∀ j, 1 ≤ L j) → (∀ j, 1 ≤ x j) →
        x ⟨blocks.length, Nat.lt_succ_self _⟩ = x ⟨0, by omega⟩ →
        (∀ j : Fin blocks.length,
          let P := blocks.get j
          (2 : ℤ) ^ (P.length * L j) * (blockDenom P * x ⟨j.1 + 1, by omega⟩ - c * blockCarry P) =
            (3 : ℤ) ^ (blockOnes P * L j) * (blockDenom P * x ⟨j.1, by omega⟩ - c * blockCarry P)) →
        (∀ j : Fin blocks.length,
          blockDenom (blocks.get j) * x ⟨j.1, by omega⟩ = c * blockCarry (blocks.get j) →
          ∀ y : ℤ, y = x ⟨j.1, by omega⟩ →
          blockApplyQ c (blocks.get j) (y : ℚ) = (y : ℚ) →
          (∑ i : Fin blocks.length, (blocks.get i).length * L i) ≤ (blocks.get j).length) →
        (∑ j : Fin blocks.length, (blocks.get j).length * L j) ≤ S_star ∧
        (∀ j, x j ≤ (X_star : ℤ)) := by
  obtain ⟨S_star, X_star, hfin⟩ :=
    all_kBlock_nondegen_pos_cycles_finite_unconditional c hc blocks (List.ne_nil_of_length_pos (by omega)) hpos
  exact ⟨S_star, X_star, fun L x hL hx hcyc hrec hmin =>
    hfin L x hL hx hcyc hrec
      (simple_pos_multi_pattern_cycle_zero_fixed_point_hits_sb742_upgrade hc hd hpos L hL x hx hcyc hrec hmin)⟩

/-! ## 6. Non-Vacuity & Foil Witnesses (`W92-C1a`) -/

/-- Exact non-vacuity and foil witnesses for `W92-C1a` (`3x+5@19,23`, `3x+13@131`, `3x-1@5,17`). -/
theorem w92_c1a_nonvacuity_and_foil_witnesses :
    (blockFixedPtQ 0 [true, false] = blockFixedPtQ 0 [true, true, false]) ∧
    (blockFixedPtQ 1 [true, false] = blockFixedPtQ 1 [true, false, true, false] ∧
      blockFixedPtQ 1 [true, false] = 1) ∧
    (blockDenom [true] * 19 ≠ 5 * blockCarry [true] ∧
      blockDenom [true, false, false] * 19 ≠ 5 * blockCarry [true, false, false] ∧
      blockFixedPtQ 5 [true, true, true, false, false] = 19 ∧
      blockFixedPtQ 5 [true, true, false, true, false] = 23) ∧
    (∀ i j : ℕ, i < j → j < 24 →
      blockFixedPtQ 13 (wordRot word3x13at131 i) ≠ blockFixedPtQ 13 (wordRot word3x13at131 j)) ∧
    (blockFixedPtQ (-1) [true, true, false] = 5 ∧
      blockFixedPtQ (-1) [true, true, true, true, false, true, true, true, false, false, false] = 17) := by
  have hlen131 : word3x13at131.length = 24 := by decide
  have hprim131 : IsPrimitiveWord word3x13at131 := by
    refine ⟨by rw [hlen131]; decide, fun d hd1 hdlt hdd => ?_⟩
    rw [hlen131] at hdlt hdd
    have hd_mem : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 := by
      interval_cases d <;> omega
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨0, by decide⟩
  have hrot := (composite_primitive_rotation_fixed_points_distinct (by decide : (13 : ℤ) ≠ 0) hprim131).2
  exact ⟨by simp [blockFixedPtQ],
    ⟨by norm_num [blockFixedPtQ, blockCarry, blockDenom, blockOnes],
      by norm_num [blockFixedPtQ, blockCarry, blockDenom, blockOnes]⟩,
    ⟨by decide, by decide, by norm_num [blockFixedPtQ, blockCarry, blockDenom, blockOnes],
      by norm_num [blockFixedPtQ, blockCarry, blockDenom, blockOnes]⟩,
    fun i j hij hjlt => hrot i j hij (by omega),
    ⟨by norm_num [blockFixedPtQ, blockCarry, blockDenom, blockOnes],
      by norm_num [blockFixedPtQ, blockCarry, blockDenom, blockOnes]⟩⟩

end CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742

/- APAF Bioinformatics | CompositePrimitiveInjectivityAndZeroHypSB742.lean | Approved | 2026-12-30 -/
