/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.BallotTrapezoidDiscrepancyBase
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/-!
# Exact Dyadic-Shell Parseval Short-Interval Variance & Equidistribution (`#611` Base 2)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Theorem 2A (`ballotWindowRelVar_eq_parseval_and_shell_annihilation`):**
   - Exact finite Parseval identity for the relative translate variance of
     `ballotWindowCount L (2^(L - K)) a` over `a : ZMod (2^L)`:
     `ballotWindowRelVar L K = ∑ r ∈ Finset.univ.erase 0, ‖normWindowHat L (2^(L - K)) r‖^2 * ‖ballotNu 0 0 L r‖^2`.
   - Exact dyadic-shell annihilation: for `1 ≤ K ≤ L`, `r ≠ 0`, and `2^K ∣ r.val`,
     `normWindowHat L (2^(L - K)) r = 0`.
2. **Theorem 2B (`unconditional_actual_ballot_short_interval_equidistribution`):**
   For every fixed `K ≥ 1`, `ballotWindowRelVar L K → 0` as `L → ∞` (via `#605` on low
   frequencies and `‖normWindowHat‖^2 ≤ C / |r|^2` tail), implying via Chebyshev that for every
   `ε > 0`, eventually at least `(1 - ε) * 2^L` translates `a : ZMod (2^L)` satisfy
   `|ballotWindowCount L (2^(L - K)) a / ballotCount 0 0 L - 2^(-K)| ≤ ε * 2^(-K)`.
-/

namespace CollatzAnalytic.ActualBallotShortIntervalVarianceBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotTrapezoidDiscrepancyBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/-! ## 1. Window Counts, Normalised Window Fourier Transform, & Relative Variance -/

/-- Number of words `w ∈ C_L` with `zPreimage L w ∈ [a, a + W) (mod 2^L)`. -/
def ballotWindowCount (L W : ℕ) (a : ZMod (2 ^ L)) : ℕ :=
  ((ballotFinset 0 0 L).filter (fun w => (zPreimage L w - a).val < W)).card

/-- Normalised Fourier transform of the interval indicator `[0, W) ⊆ ZMod (2^L)`. -/
def normWindowHat (L W : ℕ) (r : ZMod (2 ^ L)) : ℂ :=
  (∑ j ∈ Finset.range W, addCharB L (r * (j : ZMod (2 ^ L)))) / ((W : ℝ) : ℂ)

/-- Relative translate variance `E_a[(N_L([a, a + 2^{L-K})) / (|C_L| / 2^K) - 1)^2]`. -/
def ballotWindowRelVar (L K : ℕ) : ℝ :=
  (∑ a : ZMod (2 ^ L),
    ((ballotWindowCount L (2 ^ (L - K)) a : ℝ) /
      ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1) ^ 2) / (2 : ℝ) ^ L

lemma sum_addCharB_zmod_eq (L : ℕ) (x : ZMod (2 ^ L)) :
    ∑ a : ZMod (2 ^ L), addCharB L (a * x) = if x = 0 then ((2 ^ L : ℕ) : ℂ) else 0 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  by_cases hx : x = 0
  · subst hx; simp [addCharB_zero]
  · simp only [hx, ↓reduceIte]
    have hsum : ∑ a : ZMod (2 ^ L), addCharB L (a * x) =
        ∑ k ∈ Finset.range (2 ^ L), (eReal ((x.val : ℝ) / (2 : ℝ) ^ L)) ^ k := by
      refine Finset.sum_bij (fun a _ => a.val)
        (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a₁ _ a₂ _ h => ZMod.val_injective _ h)
        (fun k hk => ⟨(k : ZMod (2 ^ L)), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩) ?_
      intro a _
      have hrw : a * x = ((a.val * x.val : ℕ) : ZMod (2 ^ L)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val x]
        rw [Nat.cast_mul]
      rw [hrw, addCharB_natCast]; unfold e2Pow eReal; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum]
    set ζ := eReal ((x.val : ℝ) / (2 : ℝ) ^ L)
    have hζ_pow : ζ ^ (2 ^ L) = 1 := by
      dsimp only [ζ]; unfold eReal; rw [← Complex.exp_nat_mul]
      have : ((2 ^ L : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((x.val : ℝ) / (2 : ℝ) ^ L)) =
          (x.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; unfold eReal at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : (x.val : ℝ) / (2 : ℝ) ^ L = (k : ℝ) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        nlinarith only [him, hpi]
      have hxv : (x.val : ℝ) = (2 : ℝ) ^ L * (k : ℝ) := by
        rw [div_eq_iff (by positivity : (2 : ℝ) ^ L ≠ 0)] at hre; linarith
      have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ (x.val : ℤ) := ⟨k, by exact_mod_cast hxv⟩
      have hzero : x = 0 := by
        rw [← ZMod.natCast_zmod_val x]
        exact (ZMod.natCast_eq_zero_iff x.val (2 ^ L)).mpr (Int.natCast_dvd_natCast.mp hdvd)
      exact hx hzero
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

lemma addCharB_neg_eq_conj (L : ℕ) (x : ZMod (2 ^ L)) :
    addCharB L (-x) = starRingEnd ℂ (addCharB L x) := by
  have h1 : addCharB L (-x) * addCharB L x = 1 := by
    rw [← addCharB_add, neg_add_cancel, addCharB_zero]
  have h2 : starRingEnd ℂ (addCharB L x) * addCharB L x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addCharB]; norm_num
  have hne : addCharB L x ≠ 0 := fun hz => by rw [hz, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma normWindowHat_zero {L W : ℕ} (hW : 1 ≤ W) : normWindowHat L W 0 = 1 := by
  unfold normWindowHat
  simp only [zero_mul, addCharB_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))

private lemma norm_normWindowHat_le_one {L W : ℕ} (hW : 1 ≤ W) (r : ZMod (2 ^ L)) :
    ‖normWindowHat L W r‖ ≤ 1 := by
  unfold normWindowHat
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (W : ℝ))]
  rw [div_le_one (by positivity)]
  calc ‖∑ j ∈ Finset.range W, addCharB L (r * (j : ZMod (2 ^ L)))‖
      ≤ ∑ j ∈ Finset.range W, ‖addCharB L (r * (j : ZMod (2 ^ L)))‖ := norm_sum_le _ _
    _ = (W : ℝ) := by simp [norm_addCharB]

/-- Exact finite Fourier inversion for the normalised window excess at translate `a`. -/
private lemma ballotWindowCount_fourier_expansion {L W : ℕ} (hW : 1 ≤ W) (hW_le : W ≤ 2 ^ L)
    (a : ZMod (2 ^ L)) :
    ((ballotWindowCount L W a : ℝ) / ((ballotCount 0 0 L : ℝ) * (W : ℝ) / (2 : ℝ) ^ L) - 1 : ℂ) =
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
        addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hC_pos : 0 < ballotCount 0 0 L := ballotCount_pos_of_ge (by simp)
  have hC_ne : ((ballotCount 0 0 L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hW_ne : ((W : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2_ne : ((2 : ℝ) ^ L : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ L ≠ 0)
  have hind : ∀ w : Fin L → Bool,
      ((if (zPreimage L w - a).val < W then (1 : ℕ) else 0) : ℂ) =
      (∑ r : ZMod (2 ^ L), ∑ j ∈ Finset.range W,
        addCharB L (r * ((j : ZMod (2 ^ L)) - (zPreimage L w - a)))) / ((2 ^ L : ℕ) : ℂ) := by
    intro w
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range W,
        ∑ r : ZMod (2 ^ L), addCharB L (r * ((j : ZMod (2 ^ L)) - (zPreimage L w - a))) =
        if (j : ZMod (2 ^ L)) = zPreimage L w - a then ((2 ^ L : ℕ) : ℂ) else 0 := fun j _ => by
      rw [sum_addCharB_zmod_eq L]; simp [sub_eq_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hlt : (zPreimage L w - a).val < W
    · have hval : ∑ j ∈ Finset.range W,
          (if (j : ZMod (2 ^ L)) = zPreimage L w - a then ((2 ^ L : ℕ) : ℂ) else 0) =
          ((2 ^ L : ℕ) : ℂ) := by
        have hmem : (zPreimage L w - a).val ∈ Finset.range W := Finset.mem_range.mpr hlt
        rw [Finset.sum_eq_single (zPreimage L w - a).val]
        · simp
        · intro j hj hne
          refine ite_eq_right fun heq => hne ?_
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hW_le)] at hv
          exact hv
        · intro hn; exact absurd hmem hn
      simp only [hlt, ↓reduceIte, hval]
      exact (div_self (Nat.cast_ne_zero.mpr (by positivity))).symm
    · have hzero : ∑ j ∈ Finset.range W,
          (if (j : ZMod (2 ^ L)) = zPreimage L w - a then ((2 ^ L : ℕ) : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun heq => hlt ?_
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hW_le)] at hv
        rw [← hv]; exact Finset.mem_range.mp hj
      simp only [hlt, ↓reduceIte, hzero, zero_div]
  -- Replace r by -r in the sum over ZMod (2^L) to match addCharB(r * zPreimage).
  have hsum_w : (ballotWindowCount L W a : ℂ) =
      ((ballotCount 0 0 L : ℝ) : ℂ) * ((W : ℝ) : ℂ) / ((2 : ℝ) ^ L : ℂ) *
        ∑ r : ZMod (2 ^ L), addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r := by
    have hcard_eq : (ballotWindowCount L W a : ℂ) =
        ∑ w ∈ ballotFinset 0 0 L, ((if (zPreimage L w - a).val < W then (1 : ℕ) else 0) : ℂ) := by
      unfold ballotWindowCount; rw [Finset.card_filter]; push_cast; rfl
    rw [hcard_eq, Finset.sum_congr rfl fun w _ => hind w, ← Finset.sum_div, Finset.sum_comm]
    have hswap_r : ∑ r : ZMod (2 ^ L), ∑ w ∈ ballotFinset 0 0 L,
          ∑ j ∈ Finset.range W, addCharB L (r * ((j : ZMod (2 ^ L)) - (zPreimage L w - a))) =
        ∑ r : ZMod (2 ^ L), ∑ w ∈ ballotFinset 0 0 L,
          ∑ j ∈ Finset.range W, addCharB L ((-r) * ((j : ZMod (2 ^ L)) - (zPreimage L w - a))) :=
      (Equiv.sum_comp (Equiv.neg (ZMod (2 ^ L))) (fun r : ZMod (2 ^ L) =>
        ∑ w ∈ ballotFinset 0 0 L,
          ∑ j ∈ Finset.range W, addCharB L (r * ((j : ZMod (2 ^ L)) - (zPreimage L w - a))))).symm
    rw [hswap_r]
    have hfactor : ∀ r : ZMod (2 ^ L),
        ∑ w ∈ ballotFinset 0 0 L,
          ∑ j ∈ Finset.range W, addCharB L ((-r) * ((j : ZMod (2 ^ L)) - (zPreimage L w - a))) =
        ((ballotCount 0 0 L : ℝ) : ℂ) * ((W : ℝ) : ℂ) *
          (addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r) := by
      intro r
      have hcell : ∀ (w : Fin L → Bool) (j : ℕ),
          addCharB L ((-r) * ((j : ZMod (2 ^ L)) - (zPreimage L w - a))) =
          addCharB L (-(r * a)) * addCharB L (-(r * (j : ZMod (2 ^ L)))) * addCharB L (r * zPreimage L w) := by
        intro w j
        have ha_eq : (-r) * ((j : ZMod (2 ^ L)) - (zPreimage L w - a)) =
            -(r * a) + -(r * (j : ZMod (2 ^ L))) + r * zPreimage L w := by ring
        rw [ha_eq, addCharB_add, addCharB_add]
      have hconj : (∑ j ∈ Finset.range W, addCharB L (-(r * (j : ZMod (2 ^ L))))) =
          ((W : ℝ) : ℂ) * starRingEnd ℂ (normWindowHat L W r) := by
        unfold normWindowHat
        rw [map_div₀, Complex.conj_ofReal, map_sum, mul_div_cancel₀ _ hW_ne]
        exact Finset.sum_congr rfl fun j _ => addCharB_neg_eq_conj L _
      calc ∑ w ∈ ballotFinset 0 0 L, ∑ j ∈ Finset.range W,
              addCharB L ((-r) * ((j : ZMod (2 ^ L)) - (zPreimage L w - a)))
          = ∑ w ∈ ballotFinset 0 0 L, ∑ j ∈ Finset.range W,
              addCharB L (-(r * a)) * addCharB L (-(r * (j : ZMod (2 ^ L)))) * addCharB L (r * zPreimage L w) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => hcell w j
        _ = addCharB L (-(r * a)) * (∑ j ∈ Finset.range W, addCharB L (-(r * (j : ZMod (2 ^ L))))) *
              (∑ w ∈ ballotFinset 0 0 L, addCharB L (r * zPreimage L w)) := by
            calc ∑ w ∈ ballotFinset 0 0 L, ∑ j ∈ Finset.range W,
                    addCharB L (-(r * a)) * addCharB L (-(r * (j : ZMod (2 ^ L)))) * addCharB L (r * zPreimage L w)
                = ∑ w ∈ ballotFinset 0 0 L,
                    (addCharB L (-(r * a)) * (∑ j ∈ Finset.range W, addCharB L (-(r * (j : ZMod (2 ^ L)))))) *
                      addCharB L (r * zPreimage L w) := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
              _ = _ := (Finset.mul_sum _ _ _).symm
        _ = addCharB L (-(r * a)) * (((W : ℝ) : ℂ) * starRingEnd ℂ (normWindowHat L W r)) *
              (((ballotCount 0 0 L : ℝ) : ℂ) * ballotNu 0 0 L r) := by
            rw [hconj]; congr 1; unfold ballotNu ballotFourierSum
            rw [mul_div_cancel₀ _ hC_ne]
        _ = ((ballotCount 0 0 L : ℝ) : ℂ) * ((W : ℝ) : ℂ) *
              (addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r) := by ring
    simp_rw [hfactor, ← Finset.mul_sum]; push_cast; ring
  have hden_ne : ((ballotCount 0 0 L : ℝ) : ℂ) * ((W : ℝ) : ℂ) / ((2 : ℝ) ^ L : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hC_ne hW_ne) h2_ne
  have hdiv : (ballotWindowCount L W a : ℂ) /
      (((ballotCount 0 0 L : ℝ) : ℂ) * ((W : ℝ) : ℂ) / ((2 : ℝ) ^ L : ℂ)) =
      ∑ r : ZMod (2 ^ L), addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r := by
    rw [hsum_w, mul_div_cancel_left₀ _ hden_ne]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun r : ZMod (2 ^ L) => addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r)
    (Finset.mem_univ (0 : ZMod (2 ^ L)))
  have h0 : addCharB L (-((0 : ZMod (2 ^ L)) * a)) * starRingEnd ℂ (normWindowHat L W 0) * ballotNu 0 0 L 0 = 1 := by
    rw [zero_mul, neg_zero, addCharB_zero, normWindowHat_zero hW, map_one, ballotNu_zero_freq (by norm_num)]
    norm_num
  rw [← hsplit, h0] at hdiv
  push_cast at hdiv ⊢
  linear_combination hdiv

/-- **Theorem 2A (`0` Axioms):** Exact dyadic-shell Parseval variance & `v_2(r) ≥ K` annihilation. -/
theorem ballotWindowRelVar_eq_parseval_and_shell_annihilation {L K : ℕ}
    (_hK1 : 1 ≤ K) (hKL : K ≤ L) :
    ballotWindowRelVar L K =
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
        ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 ∧
    ∀ r : ZMod (2 ^ L), r ≠ 0 → 2 ^ K ∣ r.val → normWindowHat L (2 ^ (L - K)) r = 0 := by
  set W := 2 ^ (L - K)
  have hW1 : 1 ≤ W := Nat.one_le_two_pow
  have hWL : W ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Nat.sub_le L K)
  constructor
  · have h_expect : (2 : ℝ) ^ L * ballotWindowRelVar L K =
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
          ((2 : ℝ) ^ L * (‖normWindowHat L W r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)) := by
      have hc_eq : ((∑ a : ZMod (2 ^ L),
          ((ballotWindowCount L W a : ℝ) / ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1) ^ 2 : ℝ) : ℂ) =
          ∑ a : ZMod (2 ^ L),
            (∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r) *
            starRingEnd ℂ (∑ s ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(s * a)) * starRingEnd ℂ (normWindowHat L W s) * ballotNu 0 0 L s) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmu_c : (ballotCount 0 0 L : ℂ) * (W : ℂ) / (2 : ℂ) ^ L =
            (ballotCount 0 0 L : ℂ) / (2 : ℂ) ^ K := by
          have hpow : (2 : ℂ) ^ L = (W : ℂ) * (2 : ℂ) ^ K := by
            dsimp only [W]; push_cast; rw [← pow_add, Nat.sub_add_cancel hKL]
          have hW_ne_c : (W : ℂ) ≠ 0 := by exact_mod_cast (by omega : W ≠ 0)
          have h2K_ne_c : (2 : ℂ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
          rw [hpow]; field_simp [hW_ne_c, h2K_ne_c]
        have hf := ballotWindowCount_fourier_expansion hW1 hWL a
        push_cast at hf
        rw [hmu_c] at hf
        have hf' : (((ballotWindowCount L W a : ℝ) / ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1 : ℝ) : ℂ) =
            ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r := by
          simpa using hf
        rw [← hf', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
      have hswap : ∑ a : ZMod (2 ^ L),
            (∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r) *
            starRingEnd ℂ (∑ s ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(s * a)) * starRingEnd ℂ (normWindowHat L W s) * ballotNu 0 0 L s) =
          ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
            ((2 : ℝ) ^ L * (‖normWindowHat L W r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2) : ℝ) := by
        have hexp : ∀ a : ZMod (2 ^ L),
            (∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r) *
            starRingEnd ℂ (∑ s ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              addCharB L (-(s * a)) * starRingEnd ℂ (normWindowHat L W s) * ballotNu 0 0 L s) =
            ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
              ∑ s ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
                addCharB L (a * (s - r)) *
                  (starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r *
                    starRingEnd ℂ (starRingEnd ℂ (normWindowHat L W s) * ballotNu 0 0 L s)) := fun a => by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_mul, map_mul, ← addCharB_neg_eq_conj, neg_neg]
          have heq_a : addCharB L (-(r * a)) * addCharB L (s * a) = addCharB L (a * (s - r)) := by
            rw [← addCharB_add]; congr 1; ring
          calc addCharB L (-(r * a)) * starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r *
                (addCharB L (s * a) * starRingEnd ℂ (starRingEnd ℂ (normWindowHat L W s)) *
                  starRingEnd ℂ (ballotNu 0 0 L s))
              = (addCharB L (-(r * a)) * addCharB L (s * a)) *
                  (starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r *
                    (starRingEnd ℂ (starRingEnd ℂ (normWindowHat L W s)) * starRingEnd ℂ (ballotNu 0 0 L s))) := by ring
            _ = _ := by rw [heq_a, map_mul]
        simp_rw [hexp]
        rw [Finset.sum_comm, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.sum_comm]
        have hinner : ∀ s ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
            ∑ a : ZMod (2 ^ L), addCharB L (a * (s - r)) *
              (starRingEnd ℂ (normWindowHat L W r) * ballotNu 0 0 L r *
                starRingEnd ℂ (starRingEnd ℂ (normWindowHat L W s) * ballotNu 0 0 L s)) =
            if s = r then ((2 ^ L : ℕ) : ℂ) *
              ((‖normWindowHat L W r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro s _
          rw [← Finset.sum_mul, sum_addCharB_zmod_eq L (s - r)]
          by_cases hsr : s = r
          · subst hsr; simp only [sub_self, ↓reduceIte]
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_pow]
          · have hne : s - r ≠ 0 := sub_ne_zero.mpr hsr
            simp [hne, hsr]
        rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single r]
        · simp [Complex.ofReal_mul]
        · intro s _ hne; simp only [hne, ↓reduceIte]
        · intro hnr; exact absurd hr hnr
      have hre := congrArg Complex.re (hc_eq.trans hswap)
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      unfold ballotWindowRelVar
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      rw [mul_div_cancel₀ _ h2pos.ne']; exact hre
    rw [← Finset.mul_sum] at h_expect
    exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ L ≠ 0) h_expect
  · intro r hr hdvd
    unfold normWindowHat
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : ¬ (2 ^ (L - K) ∣ q) := by
      intro ⟨t, ht⟩
      apply hr
      have hpow : 2 ^ L = 2 ^ K * 2 ^ (L - K) := by rw [← pow_add, Nat.add_sub_cancel' hKL]
      have : r.val = 2 ^ L * t := by rw [hq, ht, hpow]; ring
      rw [← ZMod.natCast_zmod_val r, this]
      simp
    have hsum : ∑ j ∈ Finset.range W, addCharB L (r * (j : ZMod (2 ^ L))) =
        ∑ j ∈ Finset.range W, (eReal ((q : ℝ) / (2 : ℝ) ^ (L - K))) ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrw : r * (j : ZMod (2 ^ L)) = ((r.val * j : ℕ) : ZMod (2 ^ L)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val r]
        rw [← Nat.cast_mul]
      rw [hrw, addCharB_natCast, hq]; unfold e2Pow eReal; rw [← Complex.exp_nat_mul]
      congr 1
      have hpow : (2 : ℂ) ^ L = (2 : ℂ) ^ K * (2 : ℂ) ^ (L - K) := by
        rw [← pow_add, Nat.add_sub_cancel' hKL]
      push_cast; rw [hpow]; field_simp
    rw [hsum]
    set ζ := eReal ((q : ℝ) / (2 : ℝ) ^ (L - K))
    have hζ_pow : ζ ^ W = 1 := by
      dsimp only [ζ, W]; unfold eReal; rw [← Complex.exp_nat_mul]
      have : ((2 ^ (L - K) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((q : ℝ) / (2 : ℝ) ^ (L - K))) =
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; unfold eReal at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : (q : ℝ) / (2 : ℝ) ^ (L - K) = (k : ℝ) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        nlinarith only [him, hpi]
      have hqr : (q : ℝ) = (2 : ℝ) ^ (L - K) * (k : ℝ) := by
        rw [div_eq_iff (by positivity : (2 : ℝ) ^ (L - K) ≠ 0)] at hre; linarith
      exact hq_pos (Int.natCast_dvd_natCast.mp ⟨k, by exact_mod_cast hqr⟩)
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, zero_div]

/-! ## 2. Theorem 2B: Unconditional Short-Interval Translate Equidistribution on `C_L` -/

lemma normWindowHat_sq_le_of_le_half {L K s : ℕ}
    (hL1 : 1 ≤ L) (hKL : K ≤ L) (hs1 : 1 ≤ s) (hs_hi : s ≤ 2 ^ (L - 1)) :
    ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ^ 2 ≤ (4 : ℝ) ^ K / (4 * (s : ℝ) ^ 2) := by
  have hgs : ‖∑ j ∈ Finset.range (2 ^ (L - K)), addCharB L ((s : ZMod (2 ^ L)) * (j : ZMod (2 ^ L)))‖ ≤
      (2 : ℝ) ^ L / (2 * (s : ℝ)) := by
    have hraw := norm_geom_sum_addCharB_le (L := L) (r := s) (M := 2 ^ (L - K)) hL1 hs1 hs_hi
    have hsum_comm : ∑ j ∈ Finset.range (2 ^ (L - K)), addCharB L ((s : ZMod (2 ^ L)) * (j : ZMod (2 ^ L))) =
        ∑ j ∈ Finset.range (2 ^ (L - K)), addCharB L ((s * j : ℕ) : ZMod (2 ^ L)) :=
      Finset.sum_congr rfl fun j _ => congrArg (addCharB L) (Nat.cast_mul s j).symm
    rw [hsum_comm]
    exact hraw
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (L - K) := by positivity
  have h1 : ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ≤
      ((2 : ℝ) ^ L / (2 * (s : ℝ))) / (2 : ℝ) ^ (L - K) := by
    rw [normWindowHat, norm_div, Complex.norm_real, Real.norm_eq_abs, Nat.cast_pow, Nat.cast_ofNat,
      abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hgs hden_pos.le
  have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - K) * (2 : ℝ) ^ K := by
    rw [← pow_add, Nat.sub_add_cancel hKL]
  have hsimp : ((2 : ℝ) ^ L / (2 * (s : ℝ))) / (2 : ℝ) ^ (L - K) = (2 : ℝ) ^ K / (2 * (s : ℝ)) := by
    rw [hpow]; field_simp
  rw [hsimp] at h1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq_r : ((2 : ℝ) ^ K / (2 * (s : ℝ))) ^ 2 = (4 : ℝ) ^ K / (4 * (s : ℝ) ^ 2) := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm K 2, pow_mul]; norm_num
  linarith

lemma normWindowHat_neg_eq (L W s : ℕ) :
    ‖normWindowHat L W ((-(s : ℤ)) : ZMod (2 ^ L))‖ = ‖normWindowHat L W (s : ZMod (2 ^ L))‖ := by
  have hnum : ∑ j ∈ Finset.range W, addCharB L (((-(s : ℤ)) : ZMod (2 ^ L)) * (j : ZMod (2 ^ L))) =
      starRingEnd ℂ (∑ j ∈ Finset.range W, addCharB L ((s : ZMod (2 ^ L)) * (j : ZMod (2 ^ L)))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← addCharB_neg_eq_conj]
    have harg : ((-(s : ℤ)) : ZMod (2 ^ L)) * (j : ZMod (2 ^ L)) =
        -((s : ZMod (2 ^ L)) * (j : ZMod (2 ^ L))) := by
      simp only [Int.cast_natCast, neg_mul]
    rw [harg]
  have hconj : normWindowHat L W ((-(s : ℤ)) : ZMod (2 ^ L)) =
      starRingEnd ℂ (normWindowHat L W (s : ZMod (2 ^ L))) := by
    unfold normWindowHat
    rw [map_div₀, Complex.conj_ofReal, hnum]
  rw [hconj, Complex.norm_conj]

lemma norm_ballotNu_sq_le_one (L : ℕ) (r : ZMod (2 ^ L)) :
    ‖ballotNu 0 0 L r‖ ^ 2 ≤ 1 := by
  have hb : ‖ballotNu 0 0 L r‖ ≤ 1 := by
    unfold ballotNu ballotFourierSum
    have hC : 0 < ballotCount 0 0 L := ballotCount_pos_of_ge (by simp)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    exact (norm_sum_le _ _).trans (by simp [norm_addCharB, ballotCount])
  nlinarith [norm_nonneg (ballotNu 0 0 L r)]

lemma sum_inv_sq_Icc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ s ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have htele : ∀ c : ℕ, a ≤ c →
      ∑ s ∈ Finset.Icc (a + 1) c, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / (c : ℝ) := by
    intro c hac
    induction c with
    | zero => omega
    | succ k ih =>
        by_cases hka : a ≤ k
        · rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ k + 1)]
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            rw [div_sub_div _ _ hk_pos.ne' (by positivity), one_mul, mul_one]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith
          linarith [ih hka]
        · have heq : a = k + 1 := by omega
          subst heq; simp
  have h1 := htele b hab
  have hnn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  linarith

/-- **Theorem 2B (`0` Axioms):** For every fixed `K ≥ 1`, `ballotWindowRelVar L K → 0` and
`(1 - ε)`-almost-all translates `a : ZMod (2^L)` are `ε`-equidistributed on `C_L`. -/
theorem unconditional_actual_ballot_short_interval_equidistribution {K : ℕ} (hK : 1 ≤ K) :
    Filter.Tendsto (fun L : ℕ => ballotWindowRelVar L K) Filter.atTop (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
      (1 - ε) * (2 : ℝ) ^ L ≤
        (((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
          |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
            (2 : ℝ) ^ (-(K : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K : ℤ)))).card : ℝ) := by
  have htend : Filter.Tendsto (fun L : ℕ => ballotWindowRelVar L K) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    -- Choose frequency cutoff R so tail sum `4^K * 4 / R < η / 2`.
    set R := max 1 (Nat.ceil (8 * (4 : ℝ) ^ K / η) + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have htail_lt : 4 * (4 : ℝ) ^ K / (R : ℝ) < η / 2 := by
      have hR_gt : 8 * (4 : ℝ) ^ K / η < (R : ℝ) := by
        have h1 : Nat.ceil (8 * (4 : ℝ) ^ K / η) < R := by
          have : Nat.ceil (8 * (4 : ℝ) ^ K / η) + 1 ≤ R := le_max_right _ _
          omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
      have hpos_R : (0 : ℝ) < (R : ℝ) := by positivity
      rw [div_lt_div_iff₀ hpos_R (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hη).mp hR_gt
      linarith
    -- On low frequencies 1 ≤ s ≤ R (both +s and -s), each ‖ballotNu 0 0 L (±s)‖^2 → 0 by #605.
    have hlow_zero : Filter.Tendsto
        (fun L : ℕ => ∑ s ∈ Finset.Icc 1 R,
          (‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 +
           ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2))
        Filter.atTop (nhds 0) := by
      have hterm : ∀ s ∈ Finset.Icc 1 R,
          Filter.Tendsto
            (fun L : ℕ => ‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 +
              ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2)
            Filter.atTop (nhds 0) := fun s hs => by
        have hs_pos : (s : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
        have h1 : Filter.Tendsto (fun L : ℕ => ‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2)
            Filter.atTop (nhds 0) := by
          have ht := (unconditional_actual_ballot_tree_fourier_tendsto_zero hs_pos).norm
          simpa [Int.cast_natCast] using ht.pow 2
        have h2 : Filter.Tendsto (fun L : ℕ => ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2)
            Filter.atTop (nhds 0) := by
          have ht := (unconditional_actual_ballot_tree_fourier_tendsto_zero (neg_ne_zero.mpr hs_pos)).norm
          simpa using ht.pow 2
        simpa using h1.add h2
      have hsum : Filter.Tendsto
          (fun L : ℕ => ∑ s ∈ Finset.Icc 1 R,
            (‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 +
             ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2))
          Filter.atTop (nhds (∑ _s ∈ Finset.Icc 1 R, (0 : ℝ))) :=
        Finset.induction_on (Finset.Icc 1 R)
          (by simp)
          (fun a s ha ih hsub => by
            simp only [Finset.sum_insert ha]
            simpa using (hsub a (Finset.mem_insert_self a s)).add
              (ih fun x hx => hsub x (Finset.mem_insert_of_mem hx)))
          hterm
      simp only [Finset.sum_const_zero] at hsum; exact hsum
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlow_zero (η / 2) (by linarith)
    set N₀ := max (max N₁ (K + 2)) (Nat.log 2 (2 * R) + 2)
    refine ⟨N₀, fun L hL => ?_⟩
    have hKL : K ≤ L := by omega
    have hL1 : 1 ≤ L := by omega
    have hL_N1 : N₁ ≤ L := by omega
    have hR_half : R < 2 ^ (L - 1) := by
      have hlog : Nat.log 2 (2 * R) + 1 ≤ L - 1 := by omega
      have hpow : 2 * R < 2 ^ (Nat.log 2 (2 * R) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact lt_of_lt_of_le (by omega : R < 2 * R)
        (hpow.le.trans (Nat.pow_le_pow_right (by decide) hlog))
    have hpar := (ballotWindowRelVar_eq_parseval_and_shell_annihilation hK hKL).1
    have hnn_v : 0 ≤ ballotWindowRelVar L K :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_v, hpar]
    -- Split sum over ZMod(2^L) \ {0} into low (1..R and -(1..R)) and tail (R+1..2^(L-1)).
    set lowSet : Finset (ZMod (2 ^ L)) :=
      (Finset.Icc 1 R).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∪
      (Finset.Icc 1 R).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L)))
    have hlow_sub : lowSet ⊆ Finset.univ.erase (0 : ZMod (2 ^ L)) := by
      intro r hr
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hr with hpos | hneg
      · rcases Finset.mem_image.mp hpos with ⟨s, hs, rfl⟩
        have := Finset.mem_Icc.mp hs
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff s (2 ^ L)).mp hz
        have := Nat.le_of_dvd (by omega) hd
        have : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · rcases Finset.mem_image.mp hneg with ⟨s, hs, rfl⟩
        have := Finset.mem_Icc.mp hs
        intro hz
        have hposz : (s : ZMod (2 ^ L)) = 0 := by simpa using congrArg Neg.neg hz
        have hd := (ZMod.natCast_eq_zero_iff s (2 ^ L)).mp hposz
        have := Nat.le_of_dvd (by omega) hd
        have : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hsplit_sum : ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
          ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 =
        (∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2) +
        (∑ r ∈ (Finset.univ.erase (0 : ZMod (2 ^ L))) \ lowSet,
          ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hlow_sub]
    rw [hsplit_sum]
    have hlow_lt : ∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 < η / 2 := by
      have h1 : ∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 ≤
          ∑ s ∈ Finset.Icc 1 R,
            (‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 +
             ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2) := by
        calc _ ≤ ∑ r ∈ (Finset.Icc 1 R).image (fun s : ℕ => (s : ZMod (2 ^ L))),
                    ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 +
                  ∑ r ∈ (Finset.Icc 1 R).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))),
                    ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 := by
                have hu := Finset.sum_union_inter (s₁ := (Finset.Icc 1 R).image (fun s : ℕ => (s : ZMod (2 ^ L))))
                  (s₂ := (Finset.Icc 1 R).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))))
                  (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
                have hnn : 0 ≤ ∑ r ∈ (Finset.Icc 1 R).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∩
                    (Finset.Icc 1 R).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))),
                    ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 :=
                  Finset.sum_nonneg fun _ _ => by positivity
                linarith
          _ ≤ ∑ s ∈ Finset.Icc 1 R, ‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 +
              ∑ s ∈ Finset.Icc 1 R, ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2 := by
                refine add_le_add ?_ ?_
                · refine Finset.sum_image_le_of_nonneg (fun _ _ => by positivity) |>.trans ?_
                  refine Finset.sum_le_sum fun s _ => ?_
                  have h1 := norm_normWindowHat_le_one (L := L) (W := 2 ^ (L - K)) Nat.one_le_two_pow (s : ZMod (2 ^ L))
                  have hsq : ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ^ 2 ≤ 1 := by
                    nlinarith [h1, norm_nonneg (normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L)))]
                  exact mul_le_of_le_one_left (sq_nonneg _) hsq
                · refine Finset.sum_image_le_of_nonneg (fun _ _ => by positivity) |>.trans ?_
                  refine Finset.sum_le_sum fun s _ => ?_
                  have h1 := norm_normWindowHat_le_one (L := L) (W := 2 ^ (L - K)) Nat.one_le_two_pow ((-(s : ℤ)) : ZMod (2 ^ L))
                  have hsq : ‖normWindowHat L (2 ^ (L - K)) ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2 ≤ 1 := by
                    nlinarith [h1, norm_nonneg (normWindowHat L (2 ^ (L - K)) ((-(s : ℤ)) : ZMod (2 ^ L)))]
                  exact mul_le_of_le_one_left (sq_nonneg _) hsq
          _ = _ := (Finset.sum_add_distrib).symm
      have h2 := hN₁ L hL_N1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h2
      linarith
    have htail_le : ∑ r ∈ (Finset.univ.erase (0 : ZMod (2 ^ L))) \ lowSet,
          ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 ≤ 4 * (4 : ℝ) ^ K / (R : ℝ) := by
      have hsub_t : (Finset.univ.erase (0 : ZMod (2 ^ L))) \ lowSet ⊆
          (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∪
          (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))) := by
        intro r hr
        rcases Finset.mem_sdiff.mp hr with ⟨hr0, hrn⟩
        have hv_pos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_erase.mp hr0).1 (ZMod.val_injective _ (by simpa using h0))
        have hv_lt : r.val < 2 ^ L := ZMod.val_lt r
        by_cases hh : r.val ≤ 2 ^ (L - 1)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r.val, Finset.mem_Icc.mpr ⟨?_, hh⟩, ZMod.natCast_zmod_val r⟩)
          by_contra hlt; push Not at hlt
          exact hrn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r.val, Finset.mem_Icc.mpr ⟨hv_pos, by omega⟩, ZMod.natCast_zmod_val r⟩))
        · push Not at hh
          set s := 2 ^ L - r.val
          have hs_le : s ≤ 2 ^ (L - 1) := by
            have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
            dsimp only [s]; omega
          have hs_pos : 1 ≤ s := by omega
          have hreq : ((-(s : ℤ)) : ZMod (2 ^ L)) = r := by
            push_cast; dsimp only [s]
            rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, hs_le⟩, hreq⟩)
          by_contra hlt; push Not at hlt
          exact hrn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs_pos, by omega⟩, hreq⟩))
      calc _ ≤ ∑ r ∈ (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∪
                (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))),
                ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_t (fun _ _ _ => by positivity)
        _ ≤ 2 * ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ^ 2 := by
              have hU := Finset.sum_union_inter
                (s₁ := (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))))
                (s₂ := (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))))
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
              have hnn_i : 0 ≤ ∑ r ∈ (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∩
                  (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))),
                  ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ => by positivity
              have h2 := Finset.sum_image_le_of_nonneg (s := Finset.Icc (R + 1) (2 ^ (L - 1)))
                (g := fun s : ℕ => (s : ZMod (2 ^ L)))
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
                (fun _ _ => by positivity)
              have h3 := Finset.sum_image_le_of_nonneg (s := Finset.Icc (R + 1) (2 ^ (L - 1)))
                (g := fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L)))
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
                (fun _ _ => by positivity)
              have h4 : ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)),
                  ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ^ 2 * ‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 ≤
                  ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ^ 2 :=
                Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (sq_nonneg _) (norm_ballotNu_sq_le_one L _)
              have h5 : ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)),
                  ‖normWindowHat L (2 ^ (L - K)) ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2 *
                    ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2 ≤
                  ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ‖normWindowHat L (2 ^ (L - K)) (s : ZMod (2 ^ L))‖ ^ 2 :=
                Finset.sum_le_sum fun s _ => by
                  rw [normWindowHat_neg_eq]; exact mul_le_of_le_one_right (sq_nonneg _) (norm_ballotNu_sq_le_one L _)
              linarith [hU, hnn_i, h2, h3, h4, h5]
        _ ≤ 2 * ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ((4 : ℝ) ^ K / (4 * (s : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs =>
                normWindowHat_sq_le_of_le_half hL1 hKL
                  (by have := (Finset.mem_Icc.mp hs).1; omega) (Finset.mem_Icc.mp hs).2) (by norm_num)
        _ = ((4 : ℝ) ^ K / 2) * ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), (1 : ℝ) / (s : ℝ) ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        _ ≤ ((4 : ℝ) ^ K / 2) * (1 / (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hR1 hR_half.le) (by positivity)
        _ ≤ 4 * (4 : ℝ) ^ K / (R : ℝ) := by
              have hnn_t : (0 : ℝ) ≤ (4 : ℝ) ^ K / (R : ℝ) := by positivity
              have heq_t : ((4 : ℝ) ^ K / 2) * (1 / (R : ℝ)) = (1 / 2) * ((4 : ℝ) ^ K / (R : ℝ)) := by ring
              have heq_r : 4 * (4 : ℝ) ^ K / (R : ℝ) = 4 * ((4 : ℝ) ^ K / (R : ℝ)) := by ring
              rw [heq_t, heq_r]; linarith
    linarith
  refine ⟨htend, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 3) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (max N K)] with L hL
  have hvar_lt : ballotWindowRelVar L K < ε ^ 3 := by
    have h := hN L (by omega)
    have hnn : 0 ≤ ballotWindowRelVar L K := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using h
  set bad := (Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
    ε * (2 : ℝ) ^ (-(K : ℤ)) <
      |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) - (2 : ℝ) ^ (-(K : ℤ))|)
  have hC_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by simp)
  have hbad_le : (bad.card : ℝ) * ε ^ 2 ≤ (2 : ℝ) ^ L * ballotWindowRelVar L K := by
    have hterm : ∀ a ∈ bad, ε ^ 2 ≤
        ((ballotWindowCount L (2 ^ (L - K)) a : ℝ) / ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1) ^ 2 := by
      intro a ha
      have hgt := (Finset.mem_filter.mp ha).2
      have h2K : (2 : ℝ) ^ (-(K : ℤ)) = ((2 : ℝ) ^ K)⁻¹ := by rw [zpow_neg, zpow_natCast]
      have hscaled : ε < |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) /
          ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1| := by
        rw [h2K] at hgt
        have hmul := mul_lt_mul_of_pos_right hgt (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)
        have hl : ε * ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K = ε := by field_simp
        have hr : |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K)⁻¹| *
            (2 : ℝ) ^ K = |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) /
              ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1| := by
          have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          have hinner : ((ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K)⁻¹) *
              (2 : ℝ) ^ K = (ballotWindowCount L (2 ^ (L - K)) a : ℝ) /
                ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1 := by
            rw [sub_mul, inv_mul_cancel₀ h2K_pos.ne', div_div_eq_mul_div, mul_div_right_comm]
          calc |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K)⁻¹| * (2 : ℝ) ^ K
              = |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K)⁻¹| * |(2 : ℝ) ^ K| := by
                  rw [abs_of_pos h2K_pos]
            _ = |((ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K)⁻¹) * (2 : ℝ) ^ K| :=
                  (abs_mul _ _).symm
            _ = _ := by rw [hinner]
        linarith
      rw [← sq_abs ((ballotWindowCount L (2 ^ (L - K)) a : ℝ) / ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1)]
      exact pow_le_pow_left₀ hε.le hscaled.le 2
    calc (bad.card : ℝ) * ε ^ 2
        = ∑ _a ∈ bad, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ bad, ((ballotWindowCount L (2 ^ (L - K)) a : ℝ) /
            ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ a : ZMod (2 ^ L), ((ballotWindowCount L (2 ^ (L - K)) a : ℝ) /
            ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K) - 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = (2 : ℝ) ^ L * ballotWindowRelVar L K := by
          unfold ballotWindowRelVar
          have hne : (2 : ℝ) ^ L ≠ 0 := by positivity
          exact (mul_div_cancel₀ _ hne).symm
  have hbad_lt : (bad.card : ℝ) ≤ ε * (2 : ℝ) ^ L := by
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith [hbad_le, hvar_lt, (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
  have hcompl : (bad.card : ℝ) +
      (((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
        |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
          (2 : ℝ) ^ (-(K : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K : ℤ)))).card : ℝ) = (2 : ℝ) ^ L := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (2 ^ L))))
      (p := fun a => |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
        (2 : ℝ) ^ (-(K : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K : ℤ)))
    have hb_eq : (Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
        ¬ (|(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
          (2 : ℝ) ^ (-(K : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K : ℤ)))) = bad := by
      ext a; simp [bad, not_le]
    rw [hb_eq, Finset.card_univ, ZMod.card] at h
    exact_mod_cast (by linarith : bad.card + _ = 2 ^ L)
  linarith

end

end CollatzAnalytic.ActualBallotShortIntervalVarianceBase

/- APAF Bioinformatics | ActualBallotShortIntervalVarianceBase.lean | Approved | 2026-12-20 -/
