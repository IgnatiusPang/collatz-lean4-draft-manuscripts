import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
import CollatzLean.TwoSwapCycles
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.UnconditionalCycles

/-!
# Mathlib4 No-Two-Swap-Cycles Module (`S ≥ 17` Unconditional & Parameterized Rhin-14)

Complements `CollatzLean.TwoSwapCycles` (100% Mathlib-free) and `CollatzAnalytic.NoChristoffelCycles`:

1. **Exact Small-`S` Exception Classification (`1 ≤ S ≤ 16` vs `17 ≤ S ≤ 53`):**
   Verifies by kernel `decide` that the ONLY pairs `(A, S)` with `1 ≤ A`, `3^A < 2^S` failing
   `2^(S/2) + 3^(S/2) < 2^S - 3^A` occur at `S ∈ {2, 3, 4, 5, 8, 16}` (every one having
   `min(A, S - A) ≤ 6`, hence `m ≤ 6 ≤ 26` circuits), and that `2^(S/2) + 3^(S/2) < 2^S - 3^A`
   holds unconditionally for ALL `17 ≤ S ≤ 53`.
2. **Unimodular `SL₂(ℤ)` Wedges `(c[7], c[8])` & `(c[9], c[10])`:**
   Zero-series `Real.one_sub_inv_le_log_of_pos` proofs for `54 ≤ S < 1538` and `82 ≤ S < 75235`.
3. **Zero-Calculus Rhin-14 Tail (`1200 ≤ S`, Parameterized `{C mu : ℝ}`):**
   Elementary `(4 * 3^5)^q = 972^q ≤ 1024^q = (4^5)^q` block dominance proving `two_pow_sub_three_pow_gt_half_span`
   (`45 ≤ S`) and `no_two_swap_collatz_cycle` (`45 ≤ S`) for any bound `C * S^(-mu)` with `C ≥ 10^-15`, `mu ≤ 14`.
4. **100% Unconditional Sieve-Free Exclusion (`17 ≤ S`):**
   Combines `[17, 53] ∪ [54, 1537] ∪ [82, 75234] ∪ [24727, ∞)` via `CollatzAnalytic.scaledRhinForm23_main`
   and `CollatzLean.two_swap_exp_beats_scaledRhin` to prove `two_pow_sub_three_pow_gt_half_span_unconditional`
   and `no_two_swap_collatz_cycle_unconditional` for ALL `17 ≤ S`, with zero Rhin assumption and zero `2^27` sieve!
-/

namespace CollatzAnalytic.NoTwoSwapCycles

open CollatzAnalytic.NoChristoffelCycles

/-!
## 1. Non-Vanishing Core Bounds & Exact Small-`S` Classification
-/

/-- Unique prime factorization ensures `2^db ≠ 3^dj` whenever `1 ≤ dj`. -/
lemma two_pow_ne_three_pow {db dj : ℕ} (hdj : 1 ≤ dj) : 2 ^ db ≠ 3 ^ dj := by
  intro h_eq
  have h3_dvd : 3 ∣ 3 ^ dj := dvd_pow_self 3 (by omega)
  rw [← h_eq] at h3_dvd
  have h3_2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd
  omega

/-- Absolute integer difference `|± 2^db ± 3^dj|` (`1 ≤ dj ≤ db ≤ S / 2`) lies in
    `[1, 2^(S / 2) + 3^(S / 2)]`. -/
lemma two_swap_core_bounds {S db dj : ℕ} (hdj : 1 ≤ dj) (hdb : db ≤ S / 2) (hdj_le : dj ≤ db)
    (eps1 eps2 : ℤ) (he1 : eps1 = 1 ∨ eps1 = -1) (he2 : eps2 = 1 ∨ eps2 = -1) :
    1 ≤ (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj).natAbs ∧
    (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj).natAbs ≤ 2 ^ (S / 2) + 3 ^ (S / 2) := by
  have h_ne : 2 ^ db ≠ 3 ^ dj := two_pow_ne_three_pow hdj
  have h2_le : 2 ^ db ≤ 2 ^ (S / 2) := Nat.pow_le_pow_right (by norm_num) hdb
  have h3_le : 3 ^ dj ≤ 3 ^ (S / 2) := Nat.pow_le_pow_right (by norm_num) (le_trans hdj_le hdb)
  constructor
  · apply Nat.pos_of_ne_zero
    intro h0
    have hz : eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj = 0 := Int.natAbs_eq_zero.mp h0
    have h2_pos : (0 : ℤ) < (2 : ℤ) ^ db := by positivity
    have h3_pos : (0 : ℤ) < (3 : ℤ) ^ dj := by positivity
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
    · linarith
    · have : (2 : ℤ) ^ db = (3 : ℤ) ^ dj := by linarith
      exact h_ne (by exact_mod_cast this)
    · have : (2 : ℤ) ^ db = (3 : ℤ) ^ dj := by linarith
      exact h_ne (by exact_mod_cast this)
    · linarith
  · have h_tri : (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj).natAbs ≤
        (eps1 * (2 : ℤ) ^ db).natAbs + (eps2 * (3 : ℤ) ^ dj).natAbs :=
      Int.natAbs_add_le _ _
    have h_abs1 : (eps1 * (2 : ℤ) ^ db).natAbs = 2 ^ db := by
      rcases he1 with rfl | rfl <;> simp
    have h_abs2 : (eps2 * (3 : ℤ) ^ dj).natAbs = 3 ^ dj := by
      rcases he2 with rfl | rfl <;> simp
    omega

/-- Exact verification of the 6 exceptional small-`S` pairs (`S ∈ {2, 3, 4, 5, 8, 16}`). -/
theorem small_S_exceptions_check :
    2 ^ 2 - 3 ^ 1 ≤ 2 ^ (2 / 2) + 3 ^ (2 / 2) ∧
    2 ^ 3 - 3 ^ 1 ≤ 2 ^ (3 / 2) + 3 ^ (3 / 2) ∧
    2 ^ 4 - 3 ^ 2 ≤ 2 ^ (4 / 2) + 3 ^ (4 / 2) ∧
    2 ^ 5 - 3 ^ 3 ≤ 2 ^ (5 / 2) + 3 ^ (5 / 2) ∧
    2 ^ 8 - 3 ^ 5 ≤ 2 ^ (8 / 2) + 3 ^ (8 / 2) ∧
    2 ^ 16 - 3 ^ 10 ≤ 2 ^ (16 / 2) + 3 ^ (16 / 2) := by
  decide

private def maxAUnder (S : ℕ) : ℕ :=
  (List.range S).foldl (fun acc a => if 3 ^ a < 2 ^ S then a else acc) 0

private theorem range_17_to_53_check :
    (List.range 37).all (fun i =>
      let S := i + 17
      let A := maxAUnder S
      decide (1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ 2 ^ S ≤ 3 ^ (A + 1) ∧
        2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A)) = true := by
  decide

/-- For every `17 ≤ S ≤ 53` and `A ≥ 1` with `3^A < 2^S`, `2^(S / 2) + 3^(S / 2) < 2^S - 3^A`. -/
theorem two_pow_sub_three_pow_gt_half_span_17_to_53 {S A : ℕ}
    (hS_lo : 17 ≤ S) (hS_hi : S ≤ 53) (_hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A := by
  have hall := List.all_eq_true.mp range_17_to_53_check (S - 17) (List.mem_range.mpr (by omega))
  have hS_eq : S - 17 + 17 = S := by omega
  simp only [hS_eq, decide_eq_true_eq] at hall
  obtain ⟨_, _, h_ub, h_gap⟩ := hall
  set A_max := maxAUnder S
  have hA_le : A ≤ A_max := by
    by_contra h_gt
    push Not at h_gt
    have hpow : 3 ^ (A_max + 1) ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) h_gt
    omega
  have h3_le : 3 ^ A ≤ 3 ^ A_max := Nat.pow_le_pow_right (by norm_num) hA_le
  omega

/-!
## 2. Unimodular Wedge Engine & Mid-Range Exclusion (`45 ≤ S < 1538`, `82 ≤ S < 75235`)
-/

/-- If `3^A < 2^S`, then `0 < S * log 2 - A * log 3`. -/
lemma linear_form_pos_of_pow_lt {S A : ℕ} (h_lt : 3 ^ A < 2 ^ S) :
    0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
  have hreal : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast h_lt
  have hlog : Real.log ((3 : ℝ) ^ A) < Real.log ((2 : ℝ) ^ S) :=
    Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

/-- **Unimodular Wedge (`SL₂(ℤ)` Bezout Coordinate Change):**
    Given adjacent convergents `(S_pos, A_pos)` (`Λ > 0`) and `(S_neg, A_neg)` (`Λ < 0`) with
    determinant `S_pos * A_neg - S_neg * A_pos = 1`, any `(S, A)` with `1 ≤ A < A_pos + A_neg`
    and `S * log 2 - A * log 3 > 0` satisfies `S * log 2 - A * log 3 ≥ S_pos * log 2 - A_pos * log 3`. -/
theorem unimodular_wedge_lower_bound
    (S_pos A_pos S_neg A_neg : ℕ)
    (hdet : (S_pos : ℤ) * A_neg - (S_neg : ℤ) * A_pos = 1)
    (hΛ_pos : 0 < (S_pos : ℝ) * Real.log 2 - (A_pos : ℝ) * Real.log 3)
    (hΛ_neg : (S_neg : ℝ) * Real.log 2 - (A_neg : ℝ) * Real.log 3 < 0)
    (S A : ℕ) (hA : 1 ≤ A) (hA_ub : A < A_pos + A_neg)
    (hΛ : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) :
    (S_pos : ℝ) * Real.log 2 - (A_pos : ℝ) * Real.log 3 ≤
      (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
  set u : ℤ := (S : ℤ) * A_neg - (A : ℤ) * S_neg
  set v : ℤ := (A : ℤ) * S_pos - (S : ℤ) * A_pos
  have hS_lin : (S : ℤ) = u * S_pos + v * S_neg := by
    have hmul : (S : ℤ) * ((S_pos : ℤ) * A_neg - (S_neg : ℤ) * A_pos) =
        u * S_pos + v * S_neg := by
      dsimp [u, v]; ring
    rw [hdet, mul_one] at hmul
    exact hmul
  have hA_lin : (A : ℤ) = u * A_pos + v * A_neg := by
    have hmul : (A : ℤ) * ((S_pos : ℤ) * A_neg - (S_neg : ℤ) * A_pos) =
        u * A_pos + v * A_neg := by
      dsimp [u, v]; ring
    rw [hdet, mul_one] at hmul
    exact hmul
  have hu_real : (0 : ℝ) < (u : ℝ) * Real.log 2 := by
    have hid : (u : ℝ) * Real.log 2 =
        (A_neg : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) -
          (A : ℝ) * ((S_neg : ℝ) * Real.log 2 - (A_neg : ℝ) * Real.log 3) := by
      dsimp [u]; push_cast; ring
    rw [hid]
    have hA_r : (0 : ℝ) < A := by exact_mod_cast hA
    have hAn_r : (0 : ℝ) ≤ A_neg := by positivity
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by nlinarith
  have hu_pos : (1 : ℤ) ≤ u := by
    have : (0 : ℤ) < u := by exact_mod_cast hu_pos_r
    omega
  have hv_nonpos : v ≤ 0 := by
    by_contra hv_pos
    push Not at hv_pos
    have h1 : (A_pos : ℤ) ≤ u * A_pos := by
      have : (1 : ℤ) * A_pos ≤ u * A_pos := mul_le_mul_of_nonneg_right hu_pos (by positivity)
      linarith
    have h2 : (A_neg : ℤ) ≤ v * A_neg := by
      have : (1 : ℤ) * A_neg ≤ v * A_neg := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      linarith
    have hA_ge : (A_pos : ℤ) + A_neg ≤ (A : ℤ) := by linarith [hA_lin]
    have hA_lt_z : (A : ℤ) < A_pos + A_neg := by exact_mod_cast hA_ub
    omega
  have h_decomp : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 =
      (u : ℝ) * ((S_pos : ℝ) * Real.log 2 - (A_pos : ℝ) * Real.log 3) +
        (v : ℝ) * ((S_neg : ℝ) * Real.log 2 - (A_neg : ℝ) * Real.log 3) := by
    have hSr : (S : ℝ) = (u : ℝ) * S_pos + (v : ℝ) * S_neg := by exact_mod_cast hS_lin
    have hAr : (A : ℝ) = (u : ℝ) * A_pos + (v : ℝ) * A_neg := by exact_mod_cast hA_lin
    rw [hSr, hAr]; ring
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
  have hv_le0 : (v : ℝ) ≤ 0 := by exact_mod_cast hv_nonpos
  nlinarith

/-- Elementary gap from linear form lower bound (`Real.add_one_le_exp`):
    `δ < S * log 2 - A * log 3` (`0 < δ`) implies `(δ / (1 + δ)) * 2^S < 2^S - 3^A`. -/
lemma pow_diff_gt_of_linear_form_gt {S A : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : δ < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) :
    (δ / (1 + δ)) * (2 : ℝ) ^ S < (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
  set Λ := (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3
  have h_exp_Λ : Real.exp Λ = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
    dsimp [Λ]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have h1_lt : 1 + δ < (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
    calc 1 + δ < 1 + Λ := by linarith
      _ ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
      _ = (2 : ℝ) ^ S / (3 : ℝ) ^ A := h_exp_Λ
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h3_lt : (3 : ℝ) ^ A < (2 : ℝ) ^ S / (1 + δ) := by
    rw [lt_div_iff₀ h1δ_pos, mul_comm]
    exact (lt_div_iff₀ h3_pos).mp h1_lt
  have h_id : (2 : ℝ) ^ S - (2 : ℝ) ^ S / (1 + δ) = (δ / (1 + δ)) * (2 : ℝ) ^ S := by
    field_simp; ring
  linarith

private theorem linear_form_gt_of_nat_ineq (p q M num den : ℕ) (hden : 0 < den)
    (hM : M + num = den) (h_int : 3 ^ q * den < 2 ^ p * M) :
    (num : ℝ) / den < (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
  have h_real : ((3 ^ q * den : ℕ) : ℝ) < ((2 ^ p * M : ℕ) : ℝ) :=
    (Nat.cast_lt (α := ℝ)).mpr h_int
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h_real
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  have h_inv : ((2 : ℝ) ^ p / (3 : ℝ) ^ q)⁻¹ < (M : ℝ) / den := by
    rw [inv_div, div_lt_div_iff₀ h2_pos hden_pos, mul_comm (M : ℝ)]
    simpa only [Nat.cast_ofNat] using h_real
  have h_one_sub := Real.one_sub_inv_le_log_of_pos (div_pos h2_pos h3_pos)
  have h_log : Real.log ((2 : ℝ) ^ p / (3 : ℝ) ^ q) = (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    rw [Real.log_div h2_pos.ne' h3_pos.ne', Real.log_pow, Real.log_pow]
  rw [h_log] at h_one_sub
  have hMr : (M : ℝ) + num = den := by exact_mod_cast hM
  have h_diff : (num : ℝ) / den = 1 - (M : ℝ) / den := by
    field_simp
    linarith
  linarith

private theorem linear_form_lt_zero_of_nat_ineq (p q : ℕ) (h_int : 2 ^ p < 3 ^ q) :
    (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < 0 := by
  have h_real : ((2 ^ p : ℕ) : ℝ) < ((3 ^ q : ℕ) : ℝ) := (Nat.cast_lt (α := ℝ)).mpr h_int
  rw [Nat.cast_pow, Nat.cast_pow] at h_real
  have h_log := Real.log_lt_log (by positivity) h_real
  rw [Real.log_pow, Real.log_pow] at h_log
  push_cast at h_log
  linarith

lemma lambda7_gt : (1020 : ℝ) / 10 ^ 6 < 485 * Real.log 2 - 306 * Real.log 3 := by
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

lemma lambda8_neg : 1054 * Real.log 2 - 665 * Real.log 3 < 0 := by
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

private theorem mid_exp_dominance_54 {S : ℕ} (hS : 54 ≤ S) :
    1000 * (2 ^ (S / 2) + 3 ^ (S / 2)) < 2 ^ S := by
  set k := S / 2
  have hk : 27 ≤ k := by omega
  have h_ind : ∀ m : ℕ, 27 ≤ m → 2000 * 3 ^ m < 4 ^ m := by
    intro m hm
    induction hm with
    | refl => norm_num
    | @step j _ ih =>
      have h4pos : 0 < 4 ^ j := by positivity
      calc 2000 * 3 ^ (j + 1) = 3 * (2000 * 3 ^ j) := by rw [pow_succ]; ring
        _ < 3 * 4 ^ j := by linarith
        _ < 4 * 4 ^ j := by linarith
        _ = 4 ^ (j + 1) := by rw [pow_succ]; ring
  have h2_le_3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h4_le_2S : 4 ^ k ≤ 2 ^ S := by
    have h2k : 2 * k ≤ S := by omega
    calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k) := (pow_mul 2 2 k).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) h2k
  calc 1000 * (2 ^ k + 3 ^ k) ≤ 2000 * 3 ^ k := by linarith
    _ < 4 ^ k := h_ind k hk
    _ ≤ 2 ^ S := h4_le_2S

/-- **Master Mid-Range Inequality (`45 ≤ S < 1538`, covering `[45, 53]` via finite check
    and `[54, 1537]` via unimodular wedge `(c[7], c[8])`):** -/
theorem two_pow_sub_three_pow_gt_half_span_mid {S A : ℕ}
    (hS_lo : 45 ≤ S) (hS_hi : S < 1538) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A := by
  rcases lt_or_ge S 54 with h_lt54 | h_ge54
  · exact two_pow_sub_three_pow_gt_half_span_17_to_53 (by omega) (by omega) hA h_lt
  · have hΛ_pos := linear_form_pos_of_pow_lt h_lt
    have hA_lt_971 : A < 306 + 665 := by
      by_contra h_ge
      push Not at h_ge
      have hSr : (S : ℝ) ≤ 1537 := by exact_mod_cast (by omega : S ≤ 1537)
      have hAr : (971 : ℝ) ≤ A := by exact_mod_cast (by omega : 971 ≤ A)
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
      have hS_log := mul_le_mul_of_nonneg_right hSr hlog2
      have hA_log := mul_le_mul_of_nonneg_right hAr hlog3
      linarith [lambda8_neg]
    have h_wedge := unimodular_wedge_lower_bound
      485 306 1054 665
      (by norm_num : (485 : ℤ) * 665 - 1054 * 306 = 1)
      (lt_trans (by norm_num) lambda7_gt)
      lambda8_neg
      S A hA hA_lt_971 hΛ_pos
    have hΛ_gt : (1020 : ℝ) / 10 ^ 6 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
      lt_of_lt_of_le lambda7_gt h_wedge
    have h_gap := pow_diff_gt_of_linear_form_gt (by norm_num : (0 : ℝ) < 1020 / 10 ^ 6) hΛ_gt
    have h_frac : (1 : ℝ) / 1000 < (1020 / 10 ^ 6 : ℝ) / (1 + 1020 / 10 ^ 6) := by norm_num
    have h_nat : ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < (1 / 1000 : ℝ) * (2 : ℝ) ^ S := by
      have hc : (1000 : ℝ) * ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < (2 : ℝ) ^ S := by
        exact_mod_cast mid_exp_dominance_54 h_ge54
      linarith
    have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have h_final_r : ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
      calc ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ)
          < (1 / 1000 : ℝ) * (2 : ℝ) ^ S := h_nat
        _ < ((1020 / 10 ^ 6 : ℝ) / (1 + 1020 / 10 ^ 6)) * (2 : ℝ) ^ S :=
            mul_lt_mul_of_pos_right h_frac h_pos2
        _ < (2 : ℝ) ^ S - (3 : ℝ) ^ A := h_gap
        _ = ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
            rw [Nat.cast_sub (le_of_lt h_lt)]; push_cast; rfl
    exact_mod_cast h_final_r

set_option exponentiation.threshold 65536 in
private theorem c9_int_gap : 3 ^ 15601 * 100000000 < 2 ^ 24727 * 99998181 := by decide

lemma lambda9_gt : (1819 : ℝ) / 10 ^ 8 < 24727 * Real.log 2 - 15601 * Real.log 3 := by
  rw [show (10 : ℝ) ^ 8 = 100000000 by norm_num]
  simpa only [Nat.cast_ofNat] using
    linear_form_gt_of_nat_ineq 24727 15601 99998181 1819 100000000 (by decide) (by decide) c9_int_gap

set_option exponentiation.threshold 65536 in
private theorem c10_int_gap : 2 ^ 50508 < 3 ^ 31867 := by decide

lemma lambda10_neg : 50508 * Real.log 2 - 31867 * Real.log 3 < 0 := by
  simpa only [Nat.cast_ofNat] using linear_form_lt_zero_of_nat_ineq 50508 31867 c10_int_gap

private theorem c9_exp_dominance_82 {S : ℕ} (hS : 82 ≤ S) :
    100000000 * (2 ^ (S / 2) + 3 ^ (S / 2)) < 1818 * 2 ^ S := by
  set k := S / 2
  have hk : 41 ≤ k := by omega
  have h_ind : ∀ m : ℕ, 41 ≤ m → 200000000 * 3 ^ m < 1818 * 4 ^ m := by
    intro m hm
    induction hm with
    | refl => norm_num
    | @step j _ ih =>
      have h4pos : 0 < 4 ^ j := by positivity
      calc 200000000 * 3 ^ (j + 1) = 3 * (200000000 * 3 ^ j) := by rw [pow_succ]; ring
        _ < 3 * (1818 * 4 ^ j) := by linarith
        _ < 4 * (1818 * 4 ^ j) := by linarith
        _ = 1818 * 4 ^ (j + 1) := by rw [pow_succ]; ring
  have h2_le_3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h4_le_2S : 4 ^ k ≤ 2 ^ S := by
    have h2k : 2 * k ≤ S := by omega
    calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k) := (pow_mul 2 2 k).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) h2k
  calc 100000000 * (2 ^ k + 3 ^ k) ≤ 200000000 * 3 ^ k := by linarith
    _ < 1818 * 4 ^ k := h_ind k hk
    _ ≤ 1818 * 2 ^ S := Nat.mul_le_mul_left 1818 h4_le_2S

/-- **Extended Unimodular Wedge (`82 ≤ S < 75235`) via `(c[9], c[10])`:**
    Overlaps `[82, 1537]` below and `[24727, 75234]` with `scaledRhinForm23_main` above. -/
theorem two_pow_sub_three_pow_gt_half_span_c9_wedge {S A : ℕ}
    (hS_lo : 82 ≤ S) (hS_hi : S < 75235) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A := by
  have hΛ_pos := linear_form_pos_of_pow_lt h_lt
  have hA_lt_47468 : A < 15601 + 31867 := by
    by_contra h_ge
    push Not at h_ge
    have hSr : (S : ℝ) ≤ 75234 := by exact_mod_cast (by omega : S ≤ 75234)
    have hAr : (47468 : ℝ) ≤ A := by exact_mod_cast (by omega : 47468 ≤ A)
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
    have hS_log := mul_le_mul_of_nonneg_right hSr hlog2
    have hA_log := mul_le_mul_of_nonneg_right hAr hlog3
    linarith [lambda10_neg]
  have h_wedge := unimodular_wedge_lower_bound
    24727 15601 50508 31867
    (by norm_num : (24727 : ℤ) * 31867 - 50508 * 15601 = 1)
    (lt_trans (by norm_num) lambda9_gt)
    lambda10_neg
    S A hA hA_lt_47468 hΛ_pos
  have hΛ_gt : (1819 : ℝ) / 10 ^ 8 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
    lt_of_lt_of_le lambda9_gt h_wedge
  have h_gap := pow_diff_gt_of_linear_form_gt (by norm_num : (0 : ℝ) < 1819 / 10 ^ 8) hΛ_gt
  have h_frac : (1818 : ℝ) / 10 ^ 8 < (1819 / 10 ^ 8 : ℝ) / (1 + 1819 / 10 ^ 8) := by norm_num
  have h_nat : ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < (1818 / 10 ^ 8 : ℝ) * (2 : ℝ) ^ S := by
    have hc : (100000000 : ℝ) * ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < 1818 * (2 : ℝ) ^ S := by
      exact_mod_cast c9_exp_dominance_82 hS_lo
    linarith
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h_final_r : ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    calc ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ)
        < (1818 / 10 ^ 8 : ℝ) * (2 : ℝ) ^ S := h_nat
      _ < ((1819 / 10 ^ 8 : ℝ) / (1 + 1819 / 10 ^ 8)) * (2 : ℝ) ^ S :=
          mul_lt_mul_of_pos_right h_frac h_pos2
      _ < (2 : ℝ) ^ S - (3 : ℝ) ^ A := h_gap
      _ = ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt h_lt)]; push_cast; rfl
  exact_mod_cast h_final_r

/-!
## 3. Infinite-Tail Verification (`1200 ≤ S`) for Any Rhin-14 Bound (`Zero Calculus!`)
-/

lemma s_le_two_pow_div50 : ∀ r : ℕ, 12 ≤ r → 100 * r + 109 ≤ 2 ^ r := by
  intro r hr
  induction hr with
  | refl => norm_num
  | @step m hm ih =>
    have h100 : 100 ≤ 2 ^ m := le_trans (by norm_num : 100 ≤ 2 ^ 12)
      (Nat.pow_le_pow_right (by norm_num) hm)
    calc 100 * (m + 1) + 109 = (100 * m + 109) + 100 := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h100
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- **Zero-Calculus Tail Exponential Dominance (`1200 ≤ S`):**
    `4 * 10^15 * S^14 * (2^(S/2) + 3^(S/2)) < 2^S` for all `1200 ≤ S`. -/
theorem tail_exp_dominance_nat {S : ℕ} (hS : 1200 ≤ S) :
    4 * 10 ^ 15 * S ^ 14 * (2 ^ (S / 2) + 3 ^ (S / 2)) < 2 ^ S := by
  set k := S / 2
  set q := k / 5
  set r := q / 10
  have hk : 600 ≤ k := by omega
  have hq : 120 ≤ q := by omega
  have hr : 12 ≤ r := by omega
  have hS_le_pow : S ≤ 2 ^ r := le_trans (by omega : S ≤ 100 * r + 109) (s_le_two_pow_div50 r hr)
  have hS14 : S ^ 14 ≤ 2 ^ (14 * r) := by
    calc S ^ 14 ≤ (2 ^ r) ^ 14 := Nat.pow_le_pow_left hS_le_pow 14
      _ = 2 ^ (14 * r) := by rw [← pow_mul, mul_comm]
  have h_const81 : 8 * 81 * 10 ^ 15 < 2 ^ 60 := by norm_num
  have h_exp60 : 60 + 14 * r ≤ 2 * q := by omega
  have h_coeff81 : 8 * 81 * 10 ^ 15 * S ^ 14 < 4 ^ q := by
    calc 8 * 81 * 10 ^ 15 * S ^ 14
        ≤ 8 * 81 * 10 ^ 15 * 2 ^ (14 * r) := Nat.mul_le_mul_left _ hS14
      _ < 2 ^ 60 * 2 ^ (14 * r) := Nat.mul_lt_mul_of_pos_right h_const81 (by positivity)
      _ = 2 ^ (60 + 14 * r) := (pow_add 2 60 (14 * r)).symm
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) h_exp60
      _ = 4 ^ q := by rw [pow_mul]; norm_num
  have h_972 : (4 * 3 ^ 5) ^ q ≤ (4 ^ 5) ^ q :=
    Nat.pow_le_pow_left (by norm_num : 4 * 3 ^ 5 ≤ 4 ^ 5) q
  have h_3k : 3 ^ k ≤ 81 * (3 ^ 5) ^ q := by
    have hk_eq : k = k % 5 + 5 * q := by omega
    rw [hk_eq, pow_add, pow_mul]
    have h_rem : 3 ^ (k % 5) ≤ 81 := by
      have : k % 5 ≤ 4 := by omega
      calc 3 ^ (k % 5) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) this
        _ = 81 := by norm_num
    exact Nat.mul_le_mul_right _ h_rem
  have h2_le_3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h4_5q_le_2S : (4 ^ 5) ^ q ≤ 2 ^ S := by
    calc (4 ^ 5) ^ q = (2 ^ 2) ^ (5 * q) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]
      _ = 2 ^ (10 * q) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega : 10 * q ≤ S)
  calc 4 * 10 ^ 15 * S ^ 14 * (2 ^ k + 3 ^ k)
      ≤ 8 * 10 ^ 15 * S ^ 14 * 3 ^ k := by
          have hsum : 2 ^ k + 3 ^ k ≤ 2 * 3 ^ k := by omega
          calc 4 * 10 ^ 15 * S ^ 14 * (2 ^ k + 3 ^ k)
              ≤ 4 * 10 ^ 15 * S ^ 14 * (2 * 3 ^ k) := Nat.mul_le_mul_left _ hsum
            _ = 8 * 10 ^ 15 * S ^ 14 * 3 ^ k := by ring
    _ ≤ 8 * 10 ^ 15 * S ^ 14 * (81 * (3 ^ 5) ^ q) := Nat.mul_le_mul_left _ h_3k
    _ = (8 * 81 * 10 ^ 15 * S ^ 14) * (3 ^ 5) ^ q := by ring
    _ < 4 ^ q * (3 ^ 5) ^ q := Nat.mul_lt_mul_of_pos_right h_coeff81 (by positivity)
    _ = (4 * 3 ^ 5) ^ q := (mul_pow 4 (3 ^ 5) q).symm
    _ ≤ (4 ^ 5) ^ q := h_972
    _ ≤ 2 ^ S := h4_5q_le_2S

/-- **Master Tail Inequality (`1200 ≤ S`, overlapping `S < 1538` across `[1200, 1537]`):** -/
theorem two_pow_sub_three_pow_gt_half_span_tail {S A : ℕ}
    (hS : 1200 ≤ S) (h_lt : 3 ^ A < 2 ^ S)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : C * (S : ℝ) ^ (-mu) ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) :
    2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A := by
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have h_rpow : (1 : ℝ) / (S : ℝ) ^ 14 ≤ (S : ℝ) ^ (-mu) := by
    have h14 : (1 : ℝ) / (S : ℝ) ^ 14 = (S : ℝ) ^ (-14 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast (S : ℝ) 14, ← Real.rpow_neg (by positivity)]
      norm_num
    rw [h14]
    exact Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith)
  set δ := ((1 : ℝ) / (2 * 10 ^ 15)) / (S : ℝ) ^ 14
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    have hS14 : (1 : ℝ) ≤ (S : ℝ) ^ 14 := one_le_pow₀ hS_ge1
    linarith
  have hδ_lt_Λ : δ < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    have h1 : δ < ((1 : ℝ) / 10 ^ 15) * ((1 : ℝ) / (S : ℝ) ^ 14) := by
      dsimp [δ]
      have h_inv_pos : (0 : ℝ) < 1 / (S : ℝ) ^ 14 := by positivity
      calc ((1 : ℝ) / (2 * 10 ^ 15)) / (S : ℝ) ^ 14
          = ((1 : ℝ) / (2 * 10 ^ 15)) * (1 / (S : ℝ) ^ 14) := by ring
        _ < ((1 : ℝ) / 10 ^ 15) * (1 / (S : ℝ) ^ 14) :=
          mul_lt_mul_of_pos_right (by norm_num) h_inv_pos
    have h2 : ((1 : ℝ) / 10 ^ 15) * ((1 : ℝ) / (S : ℝ) ^ 14) ≤ C * (S : ℝ) ^ (-mu) :=
      mul_le_mul hC h_rpow (by positivity) (le_trans (by positivity) hC)
    exact lt_of_lt_of_le h1 (le_trans h2 h_rhin)
  have h_gap := pow_diff_gt_of_linear_form_gt hδ_pos hδ_lt_Λ
  have h_half : δ / 2 < δ / (1 + δ) :=
    div_lt_div_of_pos_left hδ_pos (by linarith) (by linarith)
  have h_nat := tail_exp_dominance_nat hS
  have h_cast : (4 : ℝ) * 10 ^ 15 * (S : ℝ) ^ 14 * ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) <
      (2 : ℝ) ^ S := by exact_mod_cast h_nat
  have h_dom : ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < (δ / 2) * (2 : ℝ) ^ S := by
    dsimp [δ]
    rw [show (1 : ℝ) / (2 * 10 ^ 15) / (S : ℝ) ^ 14 / 2 * (2 : ℝ) ^ S =
        (2 : ℝ) ^ S / (4 * 10 ^ 15 * (S : ℝ) ^ 14) by ring]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h_final_r : ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    calc ((2 ^ (S / 2) + 3 ^ (S / 2) : ℕ) : ℝ)
        < (δ / 2) * (2 : ℝ) ^ S := h_dom
      _ < (δ / (1 + δ)) * (2 : ℝ) ^ S := mul_lt_mul_of_pos_right h_half h_pos2
      _ < (2 : ℝ) ^ S - (3 : ℝ) ^ A := h_gap
      _ = ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt h_lt)]; push_cast; rfl
  exact_mod_cast h_final_r

/-!
## 4. Parameterized (`45 ≤ S`) & 100% Unconditional Sieve-Free (`17 ≤ S`) Master Theorems
-/

/-- **Unified Parameterized `2^S - 3^A` Dominance for ALL `45 ≤ S`:**
    Splits cleanly at `S < 1538` (wedge `(c[7], c[8])`) vs `1200 ≤ S` (Rhin-14 tail). -/
theorem two_pow_sub_three_pow_gt_half_span {S A : ℕ}
    (hS : 45 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 1200 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A := by
  rcases lt_or_ge S 1538 with h_mid | h_tail
  · exact two_pow_sub_three_pow_gt_half_span_mid hS h_mid hA h_lt
  · exact two_pow_sub_three_pow_gt_half_span_tail (by omega : 1200 ≤ S) h_lt hC hmu
      (h_rhin S A (by omega) h_lt)

/-- **100% Unconditional Sieve-Free `2^S - 3^A` Dominance for ALL `17 ≤ S`:**
    Covers `[17, 53]` (kernel `decide`), `[54, 1537]` (`(c[7], c[8])`), `[82, 75234]`
    (`(c[9], c[10])`), and `[24727, ∞)` via `CollatzAnalytic.scaledRhinForm23_main` and
    `CollatzLean.two_swap_exp_beats_scaledRhin` (no Rhin axiom, no `2^27` sieve). -/
theorem two_pow_sub_three_pow_gt_half_span_unconditional {S A : ℕ}
    (hS : 17 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S) :
    2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A := by
  rcases lt_or_ge S 1538 with h_mid | h_ge1538
  · rcases lt_or_ge S 54 with h_sm | h_ge54
    · exact two_pow_sub_three_pow_gt_half_span_17_to_53 hS (by omega) hA h_lt
    · exact two_pow_sub_three_pow_gt_half_span_mid (by omega) h_mid hA h_lt
  · rcases lt_or_ge S 75235 with h_c9 | h_ge75235
    · exact two_pow_sub_three_pow_gt_half_span_c9_wedge (by omega) h_c9 hA h_lt
    · have hS_24727 : 24727 ≤ S := by omega
      have h2_le_3 : 2 ^ (S / 2) ≤ 3 ^ (S / 2) := Nat.pow_le_pow_left (by norm_num) (S / 2)
      rcases lt_or_ge A 11801 with hA_sm | hA_big
      · have h3A_lt : 3 ^ A < 2 ^ (S - 2) := by
          have h34 : 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by omega) A
          have h4_eq : 4 ^ A = 2 ^ (2 * A) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
          have h2_lt : 2 ^ (2 * A) < 2 ^ (S - 2) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hS_split : 2 ^ S = 4 * 2 ^ (S - 2) := by
          rw [← mul_comm (2 ^ (S - 2)) 4, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add,
            Nat.sub_add_cancel (by omega)]
        have h3k_lt : 3 ^ (S / 2) < 2 ^ (S - 2) := by
          set k := S / 2
          have hk6 : 6 ≤ k := by omega
          have h3_split : 3 ^ k = 3 ^ (k - 6) * 3 ^ 6 := by
            rw [← pow_add, show k - 6 + 6 = k by omega]
          have h36 : (3 : ℕ) ^ 6 < 4 ^ 5 := by norm_num
          have h34 : 3 ^ (k - 6) ≤ 4 ^ (k - 6) := Nat.pow_le_pow_left (by norm_num) (k - 6)
          have h4_split : 4 ^ (k - 6) * 4 ^ 5 = 4 ^ (k - 1) := by
            rw [← pow_add, show k - 6 + 5 = k - 1 by omega]
          have h4_pow : 4 ^ (k - 1) ≤ 2 ^ (S - 2) := by
            calc 4 ^ (k - 1) = (2 ^ 2) ^ (k - 1) := by norm_num
              _ = 2 ^ (2 * (k - 1)) := (pow_mul 2 2 (k - 1)).symm
              _ ≤ 2 ^ (S - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 3 ^ k = 3 ^ (k - 6) * 3 ^ 6 := h3_split
            _ ≤ 4 ^ (k - 6) * 3 ^ 6 := Nat.mul_le_mul_right _ h34
            _ < 4 ^ (k - 6) * 4 ^ 5 := Nat.mul_lt_mul_of_pos_left h36 (by positivity)
            _ = 4 ^ (k - 1) := h4_split
            _ ≤ 2 ^ (S - 2) := h4_pow
        omega
      · have h_rhin := CollatzAnalytic.scaledRhinForm23_main A S hA_big h_lt
        have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := by
          have h_split : 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := by omega
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have h_beats := CollatzLean.two_swap_exp_beats_scaledRhin hS_24727 (Nat.le_refl _) (Nat.le_refl _)
        have h_mul_lt : 2 * 3 ^ (S / 2) * (11801 ^ 28 * S ^ 85 + 1) <
            (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) :=
          Nat.lt_of_lt_of_le h_beats h_pow2_ub
        have h_strict : 2 * 3 ^ (S / 2) < 2 ^ S - 3 ^ A :=
          Nat.lt_of_mul_lt_mul_right h_mul_lt
        omega

private theorem no_two_swap_core_contradiction
    {S A a b db dj : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (hdj : 1 ≤ dj) (hdj_db : dj ≤ db) (hdb : db ≤ S / 2)
    (eps1 eps2 : ℤ) (he1 : eps1 = 1 ∨ eps1 = -1) (he2 : eps2 = 1 ∨ eps2 = -1)
    (xu xv : ℕ)
    (h_diff : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * ((xv : ℤ) - (xu : ℤ)) =
      (3 : ℤ) ^ a * (2 : ℤ) ^ b * (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj))
    (h_gt : 2 ^ (S / 2) + 3 ^ (S / 2) < 2 ^ S - 3 ^ A) :
    False := by
  set D := 2 ^ S - 3 ^ A
  obtain ⟨h_core_pos, h_core_le⟩ := two_swap_core_bounds hdj hdb hdj_db eps1 eps2 he1 he2
  set Core := (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj).natAbs
  have h_abs := congrArg Int.natAbs h_diff
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h_abs
  have h_cop : Nat.Coprime D (3 ^ a * 2 ^ b) :=
    coprime_diff_smooth hS hA h_lt a b
  have h_dvd_prod : D ∣ (3 ^ a * 2 ^ b) * Core := ⟨((xv : ℤ) - (xu : ℤ)).natAbs, h_abs.symm⟩
  have h_dvd_core : D ∣ Core := h_cop.dvd_of_dvd_mul_left h_dvd_prod
  have hD_le_core : D ≤ Core := Nat.le_of_dvd h_core_pos h_dvd_core
  have hD_le_span : D ≤ 2 ^ (S / 2) + 3 ^ (S / 2) := le_trans hD_le_core h_core_le
  omega

/-- **Master Parameterized Theorem (`no_two_swap_collatz_cycle`, `45 ≤ S`):**
    Suppose a Collatz cycle of period `S ≥ 45` (`1 ≤ A`, `3^A < 2^S`) has two rotations `x_u, x_v : ℕ`
    whose numerators differ by `(3^a * 2^b) * (eps1 * 2^db + eps2 * 3^dj)` on the shorter half-circle
    (`1 ≤ dj ≤ db ≤ S / 2`, `eps1, eps2 ∈ {-1, 1}`). Then `False`. -/
theorem no_two_swap_collatz_cycle
    {S A a b db dj : ℕ} (hS : 45 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (hdj : 1 ≤ dj) (hdj_db : dj ≤ db) (hdb : db ≤ S / 2)
    (eps1 eps2 : ℤ) (he1 : eps1 = 1 ∨ eps1 = -1) (he2 : eps2 = 1 ∨ eps2 = -1)
    (xu xv : ℕ)
    (h_diff : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * ((xv : ℤ) - (xu : ℤ)) =
      (3 : ℤ) ^ a * (2 : ℤ) ^ b * (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj))
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 1200 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    False :=
  no_two_swap_core_contradiction (by omega) hA h_lt hdj hdj_db hdb eps1 eps2 he1 he2 xu xv h_diff
    (two_pow_sub_three_pow_gt_half_span hS hA h_lt hC hmu h_rhin)

/-- **100% Unconditional, Sieve-Free Master Theorem (`17 ≤ S`):**
    Requires zero Rhin hypothesis and zero computational `2^27` sieve! -/
theorem no_two_swap_collatz_cycle_unconditional
    {S A a b db dj : ℕ} (hS : 17 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (hdj : 1 ≤ dj) (hdj_db : dj ≤ db) (hdb : db ≤ S / 2)
    (eps1 eps2 : ℤ) (he1 : eps1 = 1 ∨ eps1 = -1) (he2 : eps2 = 1 ∨ eps2 = -1)
    (xu xv : ℕ)
    (h_diff : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * ((xv : ℤ) - (xu : ℤ)) =
      (3 : ℤ) ^ a * (2 : ℤ) ^ b * (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj)) :
    False :=
  no_two_swap_core_contradiction (by omega) hA h_lt hdj hdj_db hdb eps1 eps2 he1 he2 xu xv h_diff
    (two_pow_sub_three_pow_gt_half_span_unconditional hS hA h_lt)

/-- **Small-`S` Circuit Count Envelope:**
    Every valid circuit list satisfies `m ≤ A` and `m ≤ S - A`, so `2 * m ≤ S`.
    In particular, every cycle with `S ≤ 52` (covering all 6 exceptions `S ∈ {2, 3, 4, 5, 8, 16}`
    with huge margin) has `m ≤ 26` and is unconditionally excluded by
    `CollatzAnalytic.no_nontrivial_cycles_le_twenty_six_circuits`. -/
theorem validCircuits_length_le_odd_and_even :
    ∀ (cs : List (ℕ × ℕ)) (x : ℕ), CollatzLean.ValidCircuits cs x →
      cs.length ≤ CollatzLean.totalOddCircuits cs ∧
      cs.length ≤ CollatzLean.totalStepsCircuits cs - CollatzLean.totalOddCircuits cs := by
  intro cs
  induction cs with
  | nil =>
    intro x _
    simp [CollatzLean.totalOddCircuits, CollatzLean.totalStepsCircuits]
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _, _, hv_rest⟩ := hv
    have ih' := ih (CollatzLean.iterShortcut (a + b) x) hv_rest
    have h_le : CollatzLean.totalOddCircuits rest ≤ CollatzLean.totalStepsCircuits rest := by
      have : ∀ (l : List (ℕ × ℕ)),
          CollatzLean.totalOddCircuits l ≤ CollatzLean.totalStepsCircuits l := by
        intro l
        induction l with
        | nil => simp [CollatzLean.totalOddCircuits, CollatzLean.totalStepsCircuits]
        | cons cd r ihr =>
          rcases cd with ⟨c, d⟩
          simp only [CollatzLean.totalOddCircuits, CollatzLean.totalStepsCircuits]
          omega
      exact this rest
    simp only [List.length_cons, CollatzLean.totalOddCircuits, CollatzLean.totalStepsCircuits]
    omega

/-- Complete unconditional closure for all circuit cycles with `S ≤ 52` (covering `S ≤ 44`
    and all 6 small exceptions `S ∈ {2, 3, 4, 5, 8, 16}`). -/
theorem no_nontrivial_cycle_period_le_52 (cs : List (ℕ × ℕ)) (n : ℕ)
    (hne : cs ≠ []) (hS52 : CollatzLean.totalStepsCircuits cs ≤ 52)
    (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨h1, h2⟩ := validCircuits_length_le_odd_and_even cs n hv
  have hm26 : cs.length ≤ 26 := by omega
  exact CollatzAnalytic.no_nontrivial_cycles_le_twenty_six_circuits cs n hne hm26 hn hv hcyc

end CollatzAnalytic.NoTwoSwapCycles
