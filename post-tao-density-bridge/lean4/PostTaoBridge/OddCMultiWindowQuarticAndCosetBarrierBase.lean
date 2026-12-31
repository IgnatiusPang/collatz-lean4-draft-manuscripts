import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCTwoWindowFixedSliceFourierBase

/-!
# OddCMultiWindowQuarticAndCosetBarrierBase

Pure-Mathlib analytic and algebraic foundation for Pillar 1 of Wave 128
(Option B Milestone B3 Part 2, PT #339). Zero `OddCTier3*` imports, zero
`MeasureTheory` or Bochner integrals, zero `Mathlib.NumberTheory.Padics`,
and zero legacy hub imports.

Reuses `eChar`, `eChar_add`, `star_eChar`, `norm_eChar`, `sum_eChar_eq`,
`wCount`, `sliceWords`, and `card_wCount_eq` directly from
`PostTaoBridge.OddCTwoWindowFixedSliceFourierBase`.

Covers:
1. `DE-0670(a)`: exact 2-adic odd-frequency `L^2`/`L^4` pairing, trivial
   fourth-moment identity, two-window affine congruence and uniqueness mod
   `2^m2`, signed `y0SignedC` recurrence and foil separation (`3x+1`, `3x-1`,
   `3x+5`), Cramer-tilt binary-entropy inequality, and universal un-excised
   `p' >= 2` ridge barrier.
2. `DE-0673(c)`: exact `k = 1` Coset-Parseval parallelogram law, exact all-`k`
   (`k <= m`) Coset-Parseval satellite identity, strict satellite growth
   factor, zero-Stirling binomial max-term pigeonhole, excised-coset
   fourth-moment Cauchy-Schwarz floor, and universal sub-exponential excision
   blocking theorem.
3. Compact companions: closed-form odd Fejer kernel identity
   `F_{2U}(a) - F_U(2a) = cos(2*pi*a) * F_U(2a)` and `pillar1_nonvacuity_witness`.

External attributions: rStation `collatz_55`, `collatz_67`, `collatz_93`,
`collatz_102`, `collatz_448`, `collatz_484`, `collatz_498`, `post/235`;
Terence Tao (`arXiv:1909.03562`); Idris Ali Shaik (`LossTransport.lean`);
Hiroyuki Nashida; Lech Mazur; Naoufal El Jaouhari; Akram Younso.
-/

namespace PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierBase

open scoped BigOperators
open PostTaoBridge.OddCTwoWindowFixedSliceFourierBase

/-! ## Section 1: Exact 2-adic Fourier pairing and two-window affine split (`DE-0670(a)`) -/

private lemma norm_sq_add_sub_re (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (star u * v).re ∧
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := by
  have h1 : ‖u + v‖ ^ 2 = Complex.normSq (u + v) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖u - v‖ ^ 2 = Complex.normSq (u - v) := (Complex.normSq_eq_norm_sq _).symm
  have hu : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq _).symm
  have hv : ‖v‖ ^ 2 = Complex.normSq v := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, hu, hv]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

private lemma two_mul_re_sq (z : ℂ) : 2 * z.re ^ 2 = ‖z‖ ^ 2 + (z ^ 2).re := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq, Complex.mul_re]
  ring

/-- Exact 2-adic odd-frequency `L^2` pairing identity. -/
theorem fourier_pair_L2 (a b w : ℂ) (hw : ‖w‖ = 1) :
    (‖a + w * b‖ ^ 2 + ‖a - w * b‖ ^ 2) / 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨hp, hm⟩ := norm_sq_add_sub_re a (w * b)
  have hwb : ‖w * b‖ = ‖b‖ := by rw [norm_mul, hw, one_mul]
  rw [hp, hm, hwb]; ring

/-- Exact 2-adic odd-frequency `L^4` pairing identity. -/
theorem fourier_pair_L4 (a b w : ℂ) (hw : ‖w‖ = 1) :
    (‖a + w * b‖ ^ 4 + ‖a - w * b‖ ^ 4) / 2 =
      ‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2 +
        2 * (w ^ 2 * (star a) ^ 2 * b ^ 2).re := by
  obtain ⟨hp, hm⟩ := norm_sq_add_sub_re a (w * b)
  have hwb : ‖w * b‖ = ‖b‖ := by rw [norm_mul, hw, one_mul]
  have havg : (‖a + w * b‖ ^ 4 + ‖a - w * b‖ ^ 4) / 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 + 4 * (star a * (w * b)).re ^ 2 := by
    have hp4 : ‖a + w * b‖ ^ 4 = (‖a + w * b‖ ^ 2) ^ 2 := by ring
    have hm4 : ‖a - w * b‖ ^ 4 = (‖a - w * b‖ ^ 2) ^ 2 := by ring
    rw [hp4, hm4, hp, hm, hwb]; ring
  have hre := two_mul_re_sq (star a * (w * b))
  have hnz : ‖star a * (w * b)‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_mul, norm_star, hwb, mul_pow]
  have hsq : (star a * (w * b)) ^ 2 = w ^ 2 * (star a) ^ 2 * b ^ 2 := by ring
  rw [havg]; rw [hnz, hsq] at hre; linarith

/-- Exact trivial fourth-moment base identity. -/
theorem trivial_fourth_moment_half_sum_eq (lam : ℝ) :
    1 + 6 * lam ^ 2 + lam ^ 4 = ((1 + lam) ^ 4 + (1 - lam) ^ 4) / 2 := by
  ring

/-- Exact two-window affine propagation and congruence equivalence mod `2^m2`. -/
theorem two_window_affine_congruence (m1 m2 k1 x0u x0v t : ℕ) (y0u c : ℤ)
    (hy0 : (3 : ℤ) ^ k1 * (x0u : ℤ) + c = (2 : ℤ) ^ m1 * y0u) :
    ((3 : ℤ) ^ k1 * ((x0u + 2 ^ m1 * t : ℕ) : ℤ) + c =
        (2 : ℤ) ^ m1 * (y0u + (3 : ℤ) ^ k1 * (t : ℤ))) ∧
    ((y0u + (3 : ℤ) ^ k1 * (t : ℤ) ≡ (x0v : ℤ) [ZMOD ((2 ^ m2 : ℕ) : ℤ)]) ↔
        ((3 : ℤ) ^ k1 * (t : ℤ) ≡ (x0v : ℤ) - y0u [ZMOD ((2 ^ m2 : ℕ) : ℤ)])) := by
  constructor
  · push_cast; linarith
  · constructor <;> intro h
    · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h.sub_right y0u
    · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h.add_left y0u

/-- Uniqueness of the two-window quotient `t` modulo `2^m2`. -/
theorem two_window_affine_unique_mod (m2 k1 : ℕ) (t1 t2 rhs : ℤ)
    (h1 : (3 : ℤ) ^ k1 * t1 ≡ rhs [ZMOD ((2 ^ m2 : ℕ) : ℤ)])
    (h2 : (3 : ℤ) ^ k1 * t2 ≡ rhs [ZMOD ((2 ^ m2 : ℕ) : ℤ)]) :
    t1 ≡ t2 [ZMOD ((2 ^ m2 : ℕ) : ℤ)] := by
  have hdiff : ((2 ^ m2 : ℕ) : ℤ) ∣ (3 : ℤ) ^ k1 * (t2 - t1) := by
    have hsub := h1.trans h2.symm
    rw [Int.modEq_iff_dvd] at hsub
    simpa [mul_sub] using hsub
  have hcop : IsCoprime ((2 ^ m2 : ℕ) : ℤ) ((3 : ℤ) ^ k1) := by
    have hnat : Nat.Coprime (2 ^ m2) (3 ^ k1) := (by decide : Nat.Coprime 2 3).pow m2 k1
    exact (Int.isCoprime_iff_nat_coprime (a := ((2 ^ m2 : ℕ) : ℤ)) (b := (3 : ℤ) ^ k1)).mpr
      (by simpa using hnat)
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiff)

/-- Minimal residue `ε ∈ {0, 1, 2}` solving `2 * x0 + ε * 2^(m+1) ≡ c (mod 3)`. -/
def epsBaseC (c : ℤ) (m : ℕ) (x0 : ℤ) : ℤ :=
  let r := (c - 2 * x0) % 3
  if r = 0 then 0 else if (2 : ℤ) ^ (m + 1) % 3 = r then 1 else 2

/-- Exact integer shift `ε` ensuring `x0_new ∈ [0, 2^(m+1))` for all odd `c : ℤ`. -/
def epsSignedC (c : ℤ) (m : ℕ) (x0 : ℤ) : ℤ :=
  let e0 := epsBaseC c m x0
  let xRaw := (2 * x0 + e0 * (2 : ℤ) ^ (m + 1) - c) / 3
  e0 - 3 * (xRaw / (2 : ℤ) ^ (m + 1))

/-- Canonical signed `x₀(w) ∈ [0, 2^w.length)` via iterative odd-`c` reverse lift. -/
def x0SignedC (c : ℤ) : List Bool → ℤ
  | [] => 0
  | false :: u => 2 * x0SignedC c u
  | true :: u =>
      let m := u.length
      let x0 := x0SignedC c u
      let e := epsSignedC c m x0
      (2 * x0 + e * (2 : ℤ) ^ (m + 1) - c) / 3

/-- Signed dual offset `y₀(w)` governed by the exact reverse recurrence
`y0(false :: u) = y0(u)` and `y0(true :: u) = y0(u) + ε(u) * 3^{|u|_1}`. -/
def y0SignedC (c : ℤ) : List Bool → ℤ
  | [] => 0
  | false :: u => y0SignedC c u
  | true :: u => y0SignedC c u + epsSignedC c u.length (x0SignedC c u) * (3 : ℤ) ^ (u.count true)

/-- List-level affine constant `C(w)` matching `x ↦ (3x + c)/2`. -/
def cWordListC (c : ℤ) : List Bool → ℤ
  | [] => 0
  | false :: u => 2 * cWordListC c u
  | true :: u => c * (3 : ℤ) ^ (u.count true) + 2 * cWordListC c u

private lemma three_dvd_epsBaseC_num (c : ℤ) (m : ℕ) (x0 : ℤ) :
    (3 : ℤ) ∣ 2 * x0 + epsBaseC c m x0 * (2 : ℤ) ^ (m + 1) - c := by
  have h2m : (2 : ℤ) ^ (m + 1) % 3 = 1 ∨ (2 : ℤ) ^ (m + 1) % 3 = 2 := by
    induction m with
    | zero => right; norm_num
    | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by rfl, pow_succ]
      rcases ih with h | h <;> omega
  unfold epsBaseC
  dsimp only
  split_ifs with h0 h1 <;> rcases h2m with hm1 | hm2 <;> omega

/-- Exact range and shortcut equation for `(x0SignedC, y0SignedC)` on all odd `c : ℤ`. -/
theorem x0_y0_signedC_spec (c : ℤ) (w : List Bool) :
    (0 ≤ x0SignedC c w ∧ x0SignedC c w < (2 : ℤ) ^ w.length) ∧
    (3 : ℤ) ^ (w.count true) * x0SignedC c w + cWordListC c w =
      (2 : ℤ) ^ w.length * y0SignedC c w := by
  induction w with
  | nil => simp [x0SignedC, y0SignedC, cWordListC]
  | cons b u ih =>
    obtain ⟨⟨hx0_lo, hx0_hi⟩, heq⟩ := ih
    cases b with
    | false =>
      simp only [x0SignedC, y0SignedC, cWordListC, List.length_cons,
        List.count_cons_of_ne (Bool.false_ne_true)]
      refine ⟨⟨by linarith, by rw [pow_succ]; linarith⟩, ?_⟩
      rw [pow_succ]; linarith
    | true =>
      simp only [x0SignedC, y0SignedC, cWordListC, List.length_cons, List.count_cons_self]
      set m : ℕ := u.length
      set x0 : ℤ := x0SignedC c u
      set e0 : ℤ := epsBaseC c m x0
      set M : ℤ := (2 : ℤ) ^ (m + 1)
      have hM_pos : 0 < M := by positivity
      have hdvd0 : (3 : ℤ) ∣ 2 * x0 + e0 * M - c := three_dvd_epsBaseC_num c m x0
      set xRaw : ℤ := (2 * x0 + e0 * M - c) / 3
      have hxRaw_mul : 3 * xRaw = 2 * x0 + e0 * M - c := Int.mul_ediv_cancel' hdvd0
      have hnum : 2 * x0 + epsSignedC c m x0 * M - c = 3 * (xRaw - (xRaw / M) * M) := by
        unfold epsSignedC
        change 2 * x0 + (e0 - 3 * (xRaw / M)) * M - c = _
        linarith
      have hdiv_eq : (2 * x0 + epsSignedC c m x0 * M - c) / 3 = xRaw % M := by
        rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
        have hmod := Int.mul_ediv_add_emod xRaw M
        linarith
      have hx_lo : 0 ≤ (2 * x0 + epsSignedC c m x0 * M - c) / 3 := by
        rw [hdiv_eq]; exact Int.emod_nonneg _ (ne_of_gt hM_pos)
      have hx_hi : (2 * x0 + epsSignedC c m x0 * M - c) / 3 < M := by
        rw [hdiv_eq]; exact Int.emod_lt_of_pos _ hM_pos
      have h3x : 3 * ((2 * x0 + epsSignedC c m x0 * M - c) / 3) + c =
          2 * x0 + epsSignedC c m x0 * M := by
        rw [hdiv_eq]
        have hmod := Int.mul_ediv_add_emod xRaw M
        unfold epsSignedC
        change 3 * (xRaw % M) + c = 2 * x0 + (e0 - 3 * (xRaw / M)) * M
        linarith
      refine ⟨⟨hx_lo, hx_hi⟩, ?_⟩
      have hpow2 : (2 : ℤ) ^ (m + 1) = M := rfl
      rw [pow_succ (3 : ℤ) (u.count true)]
      calc
        (3 : ℤ) ^ u.count true * 3 * ((2 * x0 + epsSignedC c m x0 * M - c) / 3) +
            (c * (3 : ℤ) ^ u.count true + 2 * cWordListC c u)
            = (3 : ℤ) ^ u.count true *
                (3 * ((2 * x0 + epsSignedC c m x0 * M - c) / 3) + c) + 2 * cWordListC c u := by ring
        _ = (3 : ℤ) ^ u.count true * (2 * x0 + epsSignedC c m x0 * M) + 2 * cWordListC c u := by
              rw [h3x]
        _ = 2 * ((3 : ℤ) ^ u.count true * x0 + cWordListC c u) +
              M * (epsSignedC c m x0 * (3 : ℤ) ^ u.count true) := by ring
        _ = 2 * ((2 : ℤ) ^ m * y0SignedC c u) +
              M * (epsSignedC c m x0 * (3 : ℤ) ^ u.count true) := by rw [heq]
        _ = M * (y0SignedC c u + epsSignedC c m x0 * (3 : ℤ) ^ u.count true) := by
              rw [show M = 2 * (2 : ℤ) ^ m by rw [← hpow2, pow_succ]; ring]; ring

/-- Exact foil separation of `y0SignedC` across `3x + 1`, `3x - 1`, and `3x + 5`. -/
theorem y0SignedC_foil_separation :
    y0SignedC 1 [true] = 2 ∧
    y0SignedC (-1) [true] = 1 ∧
    y0SignedC 5 [true] = 4 ∧
    y0SignedC 1 [true, true] = 8 ∧
    y0SignedC (-1) [true, true] = 1 ∧
    y0SignedC 5 [true, true] = 13 := by
  decide

/-! ## Section 2: Cramer-tilt entropy bound and universal `p' >= 2` ridge barrier -/

/-- Exact KL-divergence inequality: for all `p0 ∈ (0, 1)` and `lam > 0`,
`logb 2 (1 + lam) - p0 * logb 2 lam >= binEntropy p0 / log 2`. -/
theorem cramer_tilt_ge_binEntropy {p0 lam : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1) (hlam : 0 < lam) :
    Real.binEntropy p0 / Real.log 2 ≤
      Real.logb 2 (1 + lam) - p0 * Real.logb 2 lam := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1lam : 0 < 1 + lam := by linarith
  have h1p0 : 0 < 1 - p0 := by linarith
  set q : ℝ := lam / (1 + lam)
  have hq : 0 < q := div_pos hlam h1lam
  have h1q : 0 < 1 - q := by
    have : 1 - q = 1 / (1 + lam) := by simp [q]; field_simp [ne_of_gt h1lam]; ring
    rw [this]; positivity
  have hlog_q : Real.log (q / p0) ≤ q / p0 - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp0)
  have hlog_1q : Real.log ((1 - q) / (1 - p0)) ≤ (1 - q) / (1 - p0) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1q h1p0)
  have hkl : 0 ≤ -(p0 * Real.log (q / p0) + (1 - p0) * Real.log ((1 - q) / (1 - p0))) := by
    have hmul1 : p0 * Real.log (q / p0) ≤ q - p0 := by
      have := mul_le_mul_of_nonneg_left hlog_q (le_of_lt hp0)
      have hsimp : p0 * (q / p0 - 1) = q - p0 := by field_simp [ne_of_gt hp0]
      linarith
    have hmul2 : (1 - p0) * Real.log ((1 - q) / (1 - p0)) ≤ (1 - q) - (1 - p0) := by
      have := mul_le_mul_of_nonneg_left hlog_1q (le_of_lt h1p0)
      have hsimp : (1 - p0) * ((1 - q) / (1 - p0) - 1) = (1 - q) - (1 - p0) := by
        field_simp [ne_of_gt h1p0]
      linarith
    linarith
  have h1q_eq : 1 - q = (1 + lam)⁻¹ := by simp [q]; field_simp [ne_of_gt h1lam]; ring
  have hlog_diff :
      Real.log (1 + lam) - p0 * Real.log lam - Real.binEntropy p0 =
        -(p0 * Real.log (q / p0) + (1 - p0) * Real.log ((1 - q) / (1 - p0))) := by
    have hbe : Real.binEntropy p0 =
        -p0 * Real.log p0 - (1 - p0) * Real.log (1 - p0) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp [Real.negMulLog]; ring
    rw [hbe, Real.log_div (ne_of_gt hq) (ne_of_gt hp0),
      Real.log_div (ne_of_gt h1q) (ne_of_gt h1p0),
      show Real.log q = Real.log lam - Real.log (1 + lam) from
        Real.log_div (ne_of_gt hlam) (ne_of_gt h1lam),
      h1q_eq, Real.log_inv]
    ring
  rw [Real.logb, Real.logb,
    show Real.log (1 + lam) / Real.log 2 - p0 * (Real.log lam / Real.log 2) =
      (Real.log (1 + lam) - p0 * Real.log lam) / Real.log 2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2)

/-- Universal un-excised `p' >= 2` ridge barrier (`DE-0670(a)`). -/
theorem unexcised_ridge_barrier_p_ge_two {p' lam delta p0 mu : ℝ}
    (hp' : 2 ≤ p') (hlam : 0 < lam) (hdelta : 0 < delta)
    (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hc0_lt : 1 - Real.binEntropy p0 / Real.log 2 < 1 / 2)
    (hmu : Real.logb 2 (1 + lam) - 1 / p' ≤ mu / p') :
    1 - (1 - Real.binEntropy p0 / Real.log 2) <
      1 / p' + (1 + delta) * (mu / p' - p0 * Real.logb 2 lam) := by
  have hp'_pos : 0 < p' := by linarith
  have hinv_le : 1 / p' ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp'
  have hent := cramer_tilt_ge_binEntropy hp0 hp1 hlam
  have hsub : Real.binEntropy p0 / Real.log 2 - 1 / p' ≤ mu / p' - p0 * Real.logb 2 lam := by
    linarith
  have hgap : 0 < Real.binEntropy p0 / Real.log 2 - 1 / p' := by linarith
  nlinarith

/-! ## Section 3: Exact all-`k` Coset-Parseval satellite cascade (`DE-0673(c)`) -/

/-- Coset embedding `t ↦ v0 + t.val * 2^(m-k)` of `ZMod (2^k)` into `ZMod (2^m)`. -/
def cosetPoint (m k : ℕ) (v0 : ZMod (2 ^ m)) (t : ZMod (2 ^ k)) : ZMod (2 ^ m) :=
  v0 + (t.val : ZMod (2 ^ m)) * ((2 ^ (m - k) : ℕ) : ZMod (2 ^ m))

/-- Injectivity of the coset embedding `cosetPoint m k v0` for all `k <= m`. -/
theorem cosetPoint_injective {m k : ℕ} (hk : k ≤ m) (v0 : ZMod (2 ^ m)) :
    Function.Injective (cosetPoint m k v0) := by
  intro t1 t2 h
  unfold cosetPoint at h
  have hmul : (t1.val : ZMod (2 ^ m)) * ((2 ^ (m - k) : ℕ) : ZMod (2 ^ m)) =
      (t2.val : ZMod (2 ^ m)) * ((2 ^ (m - k) : ℕ) : ZMod (2 ^ m)) := add_left_cancel h
  have hcast : ((t1.val * 2 ^ (m - k) : ℕ) : ZMod (2 ^ m)) =
      ((t2.val * 2 ^ (m - k) : ℕ) : ZMod (2 ^ m)) := by simpa [Nat.cast_mul] using hmul
  have hlt1 : t1.val * 2 ^ (m - k) < 2 ^ m := by
    calc
      t1.val * 2 ^ (m - k) < 2 ^ k * 2 ^ (m - k) :=
        Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t1) (by positivity)
      _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hlt2 : t2.val * 2 ^ (m - k) < 2 ^ m := by
    calc
      t2.val * 2 ^ (m - k) < 2 ^ k * 2 ^ (m - k) :=
        Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t2) (by positivity)
      _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  exact ZMod.val_injective (2 ^ k) (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (m - k)) hval)

/-- Exact `k = 1` Coset-Parseval parallelogram law (`DE-0673(c)`). -/
theorem coset_parseval_parallelogram_k1 (g0 g1 w : ℂ) (lam : ℝ) (hw : ‖w‖ = 1) :
    ‖g0 + (lam : ℂ) * w * g1‖ ^ 2 + ‖g0 - (lam : ℂ) * w * g1‖ ^ 2 =
      2 * ‖g0‖ ^ 2 + 2 * lam ^ 2 * ‖g1‖ ^ 2 := by
  have h := fourier_pair_L2 g0 ((lam : ℂ) * g1) w hw
  have hrhs : ‖(lam : ℂ) * g1‖ ^ 2 = lam ^ 2 * ‖g1‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show w * ((lam : ℂ) * g1) = (lam : ℂ) * w * g1 by ring, hrhs] at h
  linarith

/-- Exact all-`k` (`k <= m`) Coset-Parseval satellite identity (`DE-0673(c)`). -/
theorem coset_parseval_satellite_identity (m k : ℕ) (_hk : k ≤ m) (lam : ℝ)
    (v0 : ZMod (2 ^ m)) (shift : ℕ → ZMod (2 ^ m) → ZMod (2 ^ m))
    (phi : (Fin k → Bool) → ZMod (2 ^ k)) (hphi : Function.Bijective phi)
    (phase : (Fin k → Bool) → ℂ) (hphase : ∀ w1, ‖phase w1‖ = 1)
    (Gm Gsub : ZMod (2 ^ m) → ℂ)
    (hG : ∀ t : ZMod (2 ^ k),
      Gm (cosetPoint m k v0 t) =
        ∑ w1 : Fin k → Bool,
          ((lam ^ wCount w1 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w1) *
            phase w1 * Gsub (shift (wCount w1) v0)) :
    ((2 : ℝ) ^ k)⁻¹ * ∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2 =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * lam ^ (2 * j) * ‖Gsub (shift j v0)‖ ^ 2 := by
  have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  let coef : (Fin k → Bool) → ℂ := fun w1 =>
    ((lam ^ wCount w1 : ℝ) : ℂ) * phase w1 * Gsub (shift (wCount w1) v0)
  have hC : ((∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ k * ∑ w1 : Fin k → Bool, ‖coef w1‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ((∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2 : ℝ) : ℂ)
          = ∑ t : ZMod (2 ^ k), Gm (cosetPoint m k v0 t) * star (Gm (cosetPoint m k v0 t)) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun t _ => by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ t : ZMod (2 ^ k), ∑ w1 : Fin k → Bool, ∑ w2 : Fin k → Bool,
            coef w1 * star (coef w2) * eChar (2 ^ k) ((phi w1 - phi w2) * t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hG t, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w2 _ => ?_
            have hterm1 : ((lam ^ wCount w1 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w1) *
                phase w1 * Gsub (shift (wCount w1) v0) =
                coef w1 * eChar (2 ^ k) (t * phi w1) := by dsimp [coef]; ring
            have hterm2 : star (((lam ^ wCount w2 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w2) *
                phase w2 * Gsub (shift (wCount w2) v0)) =
                star (coef w2) * eChar (2 ^ k) (-(t * phi w2)) := by
              rw [show ((lam ^ wCount w2 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w2) *
                  phase w2 * Gsub (shift (wCount w2) v0) =
                  coef w2 * eChar (2 ^ k) (t * phi w2) by dsimp [coef]; ring,
                star_mul, star_eChar, mul_comm]
            rw [hterm1, hterm2]
            have he : eChar (2 ^ k) (t * phi w1) * eChar (2 ^ k) (-(t * phi w2)) =
                eChar (2 ^ k) ((phi w1 - phi w2) * t) := by
              rw [← eChar_add]; congr 1; ring
            linear_combination coef w1 * star (coef w2) * he
      _ = ∑ w1 : Fin k → Bool, ∑ w2 : Fin k → Bool,
            coef w1 * star (coef w2) * ∑ t : ZMod (2 ^ k), eChar (2 ^ k) ((phi w1 - phi w2) * t) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w2 _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ w1 : Fin k → Bool, coef w1 * star (coef w1) * ((2 ^ k : ℕ) : ℂ) := by
            refine Finset.sum_congr rfl fun w1 _ => ?_
            have hinner : ∑ w2 : Fin k → Bool,
                coef w1 * star (coef w2) *
                  ∑ t : ZMod (2 ^ k), eChar (2 ^ k) ((phi w1 - phi w2) * t) =
                ∑ w2 : Fin k → Bool,
                  if w1 = w2 then coef w1 * star (coef w2) * ((2 ^ k : ℕ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun w2 _ => ?_
              rw [sum_eChar_eq]
              simp only [sub_eq_zero]
              by_cases hw : w1 = w2
              · subst hw; simp
              · have hne : phi w1 ≠ phi w2 := fun h => hw (hphi.injective h)
                simp [hw, hne]
            rw [hinner, Finset.sum_ite_eq]; simp
      _ = (((2 : ℝ) ^ k * ∑ w1 : Fin k → Bool, ‖coef w1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
  have hreal : ∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2 =
      (2 : ℝ) ^ k * ∑ w1 : Fin k → Bool, ‖coef w1‖ ^ 2 := by exact_mod_cast hC
  have hnorm_coef : ∀ w1 : Fin k → Bool,
      ‖coef w1‖ ^ 2 = lam ^ (2 * wCount w1) * ‖Gsub (shift (wCount w1) v0)‖ ^ 2 := fun w1 => by
    dsimp [coef]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase w1, mul_one,
      mul_pow, sq_abs, ← pow_mul, mul_comm (wCount w1) 2]
  have hgroup : ∑ w1 : Fin k → Bool, ‖coef w1‖ ^ 2 =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * lam ^ (2 * j) * ‖Gsub (shift j v0)‖ ^ 2 := by
    have hmap : ∀ w1 ∈ (Finset.univ : Finset (Fin k → Bool)), wCount w1 ∈ Finset.range (k + 1) := by
      intro w1 _
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      unfold wCount
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun w1 => ‖coef w1‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∑ w1 ∈ Finset.univ.filter (fun w1 : Fin k → Bool => wCount w1 = j),
        ‖coef w1‖ ^ 2 =
        ∑ _w1 ∈ sliceWords k j, (lam ^ (2 * j) * ‖Gsub (shift j v0)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun w1 hw1 => ?_
      rw [hnorm_coef w1, (Finset.mem_filter.mp hw1).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_wCount_eq]
    ring
  rw [hreal, hgroup, ← mul_assoc, inv_mul_cancel₀ h2k_ne, one_mul]

/-- Strict satellite growth factor `2 * (1 + lam^2) / (1 + lam)^2 > 1` for all `lam > 0, lam != 1`. -/
theorem coset_growth_factor_gt_one {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1) :
    1 < 2 * (1 + lam ^ 2) / (1 + lam) ^ 2 := by
  have hden : 0 < (1 + lam) ^ 2 := by positivity
  rw [one_lt_div hden]
  have hsq : 0 < (1 - lam) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  nlinarith

/-- Zero-Stirling binomial maximum-term pigeonhole lower bound. -/
theorem exists_binomial_max_term_ge_avg (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ j ∈ Finset.range (k + 1),
      (1 + lam ^ 2) ^ k / ((k : ℝ) + 1) ≤ (Nat.choose k j : ℝ) * lam ^ (2 * j) := by
  have _hlam := hlam
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (k + 1))
    (fun i => (Nat.choose k i : ℝ) * lam ^ (2 * i)) hne
  refine ⟨j, hj, ?_⟩
  have hbin : (1 + lam ^ 2) ^ k =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * lam ^ (2 * i) := by
    rw [show 1 + lam ^ 2 = lam ^ 2 + 1 by ring, add_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul]; ring
  have hsum_le : (1 + lam ^ 2) ^ k ≤ ((k : ℝ) + 1) * ((Nat.choose k j : ℝ) * lam ^ (2 * j)) := by
    rw [hbin]
    calc
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * lam ^ (2 * i)
          ≤ ∑ _i ∈ Finset.range (k + 1), ((Nat.choose k j : ℝ) * lam ^ (2 * j)) :=
            Finset.sum_le_sum hmax
      _ = ((Finset.range (k + 1)).card : ℝ) * ((Nat.choose k j : ℝ) * lam ^ (2 * j)) := by simp
      _ = ((k : ℝ) + 1) * ((Nat.choose k j : ℝ) * lam ^ (2 * j)) := by
            rw [Finset.card_range]; push_cast; ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  linarith

/-- Excised-coset fourth-moment Cauchy-Schwarz lower bound (`DE-0673(c)`). -/
theorem coset_excision_fourth_moment_cs {α : Type*} [DecidableEq α]
    (C E : Finset α) (G : α → ℂ) (Mcos U : ℝ)
    (hM : 0 ≤ Mcos) (hU : 0 ≤ U)
    (hmass : Mcos ≤ ∑ v ∈ C, ‖G v‖ ^ 2)
    (hexc : ∀ v ∈ C ∩ E, ‖G v‖ ^ 2 ≤ U ^ 2)
    (hsmall : ((C ∩ E).card : ℝ) * U ^ 2 ≤ Mcos / 2) :
    Mcos ^ 2 / (4 * (C.card : ℝ)) ≤ ∑ v ∈ C \ E, ‖G v‖ ^ 4 := by
  have _hU := hU
  have hsplit : ∑ v ∈ C, ‖G v‖ ^ 2 = ∑ v ∈ C \ E, ‖G v‖ ^ 2 + ∑ v ∈ C ∩ E, ‖G v‖ ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter C E), Finset.sdiff_union_inter]
  have hE_le : ∑ v ∈ C ∩ E, ‖G v‖ ^ 2 ≤ Mcos / 2 := by
    calc
      ∑ v ∈ C ∩ E, ‖G v‖ ^ 2 ≤ ∑ _v ∈ C ∩ E, U ^ 2 := Finset.sum_le_sum hexc
      _ = ((C ∩ E).card : ℝ) * U ^ 2 := by simp
      _ ≤ Mcos / 2 := hsmall
  have hsurv : Mcos / 2 ≤ ∑ v ∈ C \ E, ‖G v‖ ^ 2 := by linarith
  have hcs : (∑ v ∈ C \ E, ‖G v‖ ^ 2) ^ 2 ≤
      ((C \ E).card : ℝ) * ∑ v ∈ C \ E, ‖G v‖ ^ 4 := by
    calc
      (∑ v ∈ C \ E, ‖G v‖ ^ 2) ^ 2
          = (∑ v ∈ C \ E, (1 : ℝ) * ‖G v‖ ^ 2) ^ 2 := by simp
      _ ≤ (∑ _v ∈ C \ E, (1 : ℝ) ^ 2) * ∑ v ∈ C \ E, (‖G v‖ ^ 2) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq (C \ E) (fun _ => (1 : ℝ)) (fun v => ‖G v‖ ^ 2)
      _ = ((C \ E).card : ℝ) * ∑ v ∈ C \ E, ‖G v‖ ^ 4 := by
            simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hcard_le : ((C \ E).card : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : C \ E ⊆ C)
  have hsq : Mcos ^ 2 / 4 ≤ (C.card : ℝ) * ∑ v ∈ C \ E, ‖G v‖ ^ 4 := by
    calc
      Mcos ^ 2 / 4 = (Mcos / 2) ^ 2 := by ring
      _ ≤ (∑ v ∈ C \ E, ‖G v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hsurv 2
      _ ≤ ((C \ E).card : ℝ) * ∑ v ∈ C \ E, ‖G v‖ ^ 4 := hcs
      _ ≤ (C.card : ℝ) * ∑ v ∈ C \ E, ‖G v‖ ^ 4 :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => by positivity)
  by_cases hC0 : C.card = 0
  · simp [hC0]; exact Finset.sum_nonneg fun _ _ => by positivity
  · have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (C.card : ℝ))]
    linarith

/-- Fixed-coset ridge-spike instantiation of the sub-exponential excision blocking bound. -/
theorem coset_fixed_v0_excision_fourth_moment_lower_bound (m k jStar : ℕ) (hk : k ≤ m)
    (hjStar : jStar ∈ Finset.range (k + 1)) (lam c_pk U : ℝ)
    (hlam : 0 < lam) (hcpk : 0 < c_pk) (hU : 0 ≤ U)
    (v0 : ZMod (2 ^ m)) (shift : ℕ → ZMod (2 ^ m) → ZMod (2 ^ m))
    (phi : (Fin k → Bool) → ZMod (2 ^ k)) (hphi : Function.Bijective phi)
    (phase : (Fin k → Bool) → ℂ) (hphase : ∀ w1, ‖phase w1‖ = 1)
    (Gm Gsub : ZMod (2 ^ m) → ℂ)
    (hG : ∀ t : ZMod (2 ^ k),
      Gm (cosetPoint m k v0 t) =
        ∑ w1 : Fin k → Bool,
          ((lam ^ wCount w1 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w1) *
            phase w1 * Gsub (shift (wCount w1) v0))
    (hjMax : (1 + lam ^ 2) ^ k / ((k : ℝ) + 1) ≤ (Nat.choose k jStar : ℝ) * lam ^ (2 * jStar))
    (hspike : c_pk * (1 + lam) ^ (m - k) ≤ ‖Gsub (shift jStar v0)‖)
    (E : Finset (ZMod (2 ^ m)))
    (hexc : ∀ v ∈ (Finset.univ.image (cosetPoint m k v0)) ∩ E, ‖Gm v‖ ^ 2 ≤ U ^ 2)
    (hsmall : (((Finset.univ.image (cosetPoint m k v0)) ∩ E).card : ℝ) * U ^ 2 ≤
      ((2 : ℝ) ^ k * ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) *
        c_pk ^ 2 * (1 + lam) ^ (2 * (m - k))) / 2) :
    (c_pk ^ 4 / (4 * ((k : ℝ) + 1) ^ 2)) *
        ((1 + lam) ^ 4 / (2 * (1 + lam ^ 2) ^ 2)) ^ (m - k) ≤
      ((2 : ℝ) ^ m * (1 + lam ^ 2) ^ (2 * m))⁻¹ *
        ∑ v ∈ (Finset.univ.image (cosetPoint m k v0)) \ E, ‖Gm v‖ ^ 4 := by
  set C : Finset (ZMod (2 ^ m)) := Finset.univ.image (cosetPoint m k v0)
  have hCcard : C.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ (cosetPoint_injective hk v0), Finset.card_univ, ZMod.card]
  have hCsum : ∑ v ∈ C, ‖Gm v‖ ^ 2 = ∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2 :=
    Finset.sum_image fun _ _ _ _ h => cosetPoint_injective hk v0 h
  have hpars := coset_parseval_satellite_identity m k hk lam v0 shift phi hphi phase hphase Gm Gsub hG
  set Mcos : ℝ := (2 : ℝ) ^ k * ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) *
    c_pk ^ 2 * (1 + lam) ^ (2 * (m - k))
  have hM_nonneg : 0 ≤ Mcos := by positivity
  have hterm_ge : ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) * c_pk ^ 2 * (1 + lam) ^ (2 * (m - k)) ≤
      (Nat.choose k jStar : ℝ) * lam ^ (2 * jStar) * ‖Gsub (shift jStar v0)‖ ^ 2 := by
    have hsp2 : c_pk ^ 2 * (1 + lam) ^ (2 * (m - k)) ≤ ‖Gsub (shift jStar v0)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hspike 2
      rw [mul_pow, ← pow_mul, mul_comm (m - k) 2] at h; exact h
    calc
      ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) * c_pk ^ 2 * (1 + lam) ^ (2 * (m - k))
          = ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) * (c_pk ^ 2 * (1 + lam) ^ (2 * (m - k))) := by ring
      _ ≤ ((Nat.choose k jStar : ℝ) * lam ^ (2 * jStar)) * ‖Gsub (shift jStar v0)‖ ^ 2 :=
            mul_le_mul hjMax hsp2 (by positivity) (by positivity)
  have hsum_ge : ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) * c_pk ^ 2 * (1 + lam) ^ (2 * (m - k)) ≤
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * lam ^ (2 * j) * ‖Gsub (shift j v0)‖ ^ 2 :=
    hterm_ge.trans (Finset.single_le_sum
      (f := fun j => (Nat.choose k j : ℝ) * lam ^ (2 * j) * ‖Gsub (shift j v0)‖ ^ 2)
      (fun _ _ => by positivity) hjStar)
  have hmass : Mcos ≤ ∑ v ∈ C, ‖Gm v‖ ^ 2 := by
    rw [hCsum]
    have hmul := mul_le_mul_of_nonneg_left (hsum_ge.trans_eq hpars.symm)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * ∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2) =
      ∑ t : ZMod (2 ^ k), ‖Gm (cosetPoint m k v0 t)‖ ^ 2 by
        rw [← mul_assoc, mul_inv_cancel₀ h2k_ne, one_mul]] at hmul
    dsimp [Mcos]; linarith
  have hcs := coset_excision_fourth_moment_cs C E Gm Mcos U hM_nonneg hU hmass hexc hsmall
  rw [hCcard, Nat.cast_pow, Nat.cast_ofNat] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs
    (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m * (1 + lam ^ 2) ^ (2 * m))⁻¹)
  have hident :
      ((2 : ℝ) ^ m * (1 + lam ^ 2) ^ (2 * m))⁻¹ * (Mcos ^ 2 / (4 * (2 : ℝ) ^ k)) =
        (c_pk ^ 4 / (4 * ((k : ℝ) + 1) ^ 2)) *
          ((1 + lam) ^ 4 / (2 * (1 + lam ^ 2) ^ 2)) ^ (m - k) := by
    have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hlm : (1 + lam ^ 2) ^ (2 * m) =
        (1 + lam ^ 2) ^ (2 * k) * (1 + lam ^ 2) ^ (2 * (m - k)) := by
      rw [← pow_add, show 2 * k + 2 * (m - k) = 2 * m by omega]
    have h4mk : (1 + lam) ^ (4 * (m - k)) = ((1 + lam) ^ 4) ^ (m - k) := by rw [← pow_mul]
    have h2lm : (2 : ℝ) ^ (m - k) * (1 + lam ^ 2) ^ (2 * (m - k)) =
        (2 * (1 + lam ^ 2) ^ 2) ^ (m - k) := by rw [mul_pow, ← pow_mul]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hl_ne : (1 + lam ^ 2) ≠ 0 := by positivity
    have hl2k_ne : (1 + lam ^ 2) ^ (2 * k) ≠ 0 := by positivity
    have hden_ne : (2 * (1 + lam ^ 2) ^ 2) ^ (m - k) ≠ 0 := by positivity
    rw [h2m, hlm, div_pow, show Mcos ^ 2 =
      ((2 : ℝ) ^ k) ^ 2 * ((1 + lam ^ 2) ^ (2 * k) / ((k : ℝ) + 1) ^ 2) *
        c_pk ^ 4 * (1 + lam) ^ (4 * (m - k)) by
          dsimp [Mcos]
          rw [mul_pow, mul_pow, mul_pow, div_pow,
            show ((1 + lam ^ 2) ^ k) ^ 2 = (1 + lam ^ 2) ^ (2 * k) by rw [← pow_mul, mul_comm],
            show ((1 + lam) ^ (2 * (m - k))) ^ 2 = (1 + lam) ^ (4 * (m - k)) by
              rw [← pow_mul]; congr 1; ring]
          ring, h4mk, ← h2lm]
    field_simp [h2k_ne, hk1_ne, hl_ne, hl2k_ne, hden_ne]
  rw [← hident]; exact hmul

/-- Universal sub-exponential excision blocking theorem (`DE-0673(c)`):
for every `k <= m`, every ridge spike `uStar` with `‖Gsub uStar‖ >= c_pk * (1 + lam)^(m - k)`,
and every excision set `E` satisfying `|E| * U^2 <= Mcos / 2`, there exists a coset
`C = cosetPoint m k v0` of size `2^k` whose un-excised fourth moment stays bounded below
by `(c_pk^4 / (4 * (k + 1)^2)) * ((1 + lam)^4 / (2 * (1 + lam^2)^2))^(m - k)`. -/
theorem coset_subexp_excision_fourth_moment_lower_bound (m k E_max : ℕ) (hk : k ≤ m)
    (lam c_pk U : ℝ) (hlam : 0 < lam) (hcpk : 0 < c_pk) (hU : 0 ≤ U)
    (shift : ℕ → ZMod (2 ^ m) → ZMod (2 ^ m))
    (phi : (Fin k → Bool) → ZMod (2 ^ k)) (hphi : Function.Bijective phi)
    (phase : ZMod (2 ^ m) → (Fin k → Bool) → ℂ) (hphase : ∀ v0 w1, ‖phase v0 w1‖ = 1)
    (Gm Gsub : ZMod (2 ^ m) → ℂ)
    (hG : ∀ v0 : ZMod (2 ^ m), ∀ t : ZMod (2 ^ k),
      Gm (cosetPoint m k v0 t) =
        ∑ w1 : Fin k → Bool,
          ((lam ^ wCount w1 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w1) *
            phase v0 w1 * Gsub (shift (wCount w1) v0))
    (uStar : ZMod (2 ^ m))
    (hspike : c_pk * (1 + lam) ^ (m - k) ≤ ‖Gsub uStar‖)
    (hshift_hit : ∀ j ∈ Finset.range (k + 1), ∃ v0 : ZMod (2 ^ m), shift j v0 = uStar)
    (E : Finset (ZMod (2 ^ m))) (hEcard : E.card ≤ E_max)
    (hexc : ∀ v ∈ E, ‖Gm v‖ ^ 2 ≤ U ^ 2)
    (hsmall : (E_max : ℝ) * U ^ 2 ≤
      ((2 : ℝ) ^ k * ((1 + lam ^ 2) ^ k / ((k : ℝ) + 1)) *
        c_pk ^ 2 * (1 + lam) ^ (2 * (m - k))) / 2) :
    ∃ v0 : ZMod (2 ^ m),
      (c_pk ^ 4 / (4 * ((k : ℝ) + 1) ^ 2)) *
          ((1 + lam) ^ 4 / (2 * (1 + lam ^ 2) ^ 2)) ^ (m - k) ≤
        ((2 : ℝ) ^ m * (1 + lam ^ 2) ^ (2 * m))⁻¹ *
          ∑ v ∈ (Finset.univ.image (cosetPoint m k v0)) \ E, ‖Gm v‖ ^ 4 := by
  obtain ⟨jStar, hjStar, hjMax⟩ := exists_binomial_max_term_ge_avg k (le_of_lt hlam)
  obtain ⟨v0, hv0⟩ := hshift_hit jStar hjStar
  refine ⟨v0, ?_⟩
  have hcard_inter : (((Finset.univ.image (cosetPoint m k v0)) ∩ E).card : ℝ) ≤ (E_max : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hEcard
  exact coset_fixed_v0_excision_fourth_moment_lower_bound m k jStar hk hjStar lam c_pk U
    hlam hcpk hU v0 shift phi hphi (phase v0) (hphase v0) Gm Gsub (hG v0) hjMax
    (hv0.symm ▸ hspike) E (fun v hv => hexc v (Finset.mem_inter.mp hv).2)
    ((mul_le_mul_of_nonneg_right hcard_inter (sq_nonneg U)).trans hsmall)

/-! ## Section 4: Compact odd Fejer kernel identity and non-vacuity witness -/

/-- Closed-form discrete Fejer kernel `F_N(a) = sin(pi*N*a)^2 / (N * sin(pi*a)^2)`. -/
noncomputable def fejerKernel (N : ℕ) (a : ℝ) : ℝ :=
  if Real.sin (Real.pi * a) = 0 then (N : ℝ)
  else Real.sin (Real.pi * (N : ℝ) * a) ^ 2 / ((N : ℝ) * Real.sin (Real.pi * a) ^ 2)

private lemma sin_nat_mul_eq_zero_of_sin_eq_zero (n : ℕ) {x : ℝ} (hx : Real.sin x = 0) :
    Real.sin ((n : ℝ) * x) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, ih, hx]; ring

/-- Exact closed-form odd Fejer kernel identity (`DE-0673(b)`):
`F_{2U}(a) - F_U(2a) = cos(2*pi*a) * F_U(2a)` for all `U : Nat` and `a : Real`. -/
theorem oddFejerKernel_eq_sub_and_cos (U : ℕ) (a : ℝ) :
    fejerKernel (2 * U) a - fejerKernel U (2 * a) =
      Real.cos (2 * Real.pi * a) * fejerKernel U (2 * a) := by
  by_cases hU : U = 0
  · subst hU; simp [fejerKernel]
  have hU_ne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  unfold fejerKernel
  by_cases hs : Real.sin (Real.pi * a) = 0
  · have hs2 : Real.sin (Real.pi * (2 * a)) = 0 := by
      rw [show Real.pi * (2 * a) = 2 * (Real.pi * a) by ring, Real.sin_two_mul, hs]; ring
    have hc2 : Real.cos (2 * Real.pi * a) = 1 := by
      rw [show 2 * Real.pi * a = 2 * (Real.pi * a) by ring, Real.cos_two_mul,
        show Real.cos (Real.pi * a) ^ 2 = 1 - Real.sin (Real.pi * a) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (Real.pi * a)], hs]; ring
    simp [hs, hs2, hc2]; ring
  · by_cases hc : Real.cos (Real.pi * a) = 0
    · have hs2 : Real.sin (Real.pi * (2 * a)) = 0 := by
        rw [show Real.pi * (2 * a) = 2 * (Real.pi * a) by ring, Real.sin_two_mul, hc]; ring
      have hs2U : Real.sin (Real.pi * ((2 * U : ℕ) : ℝ) * a) = 0 := by
        rw [show Real.pi * ((2 * U : ℕ) : ℝ) * a = (U : ℝ) * (Real.pi * (2 * a)) by
          push_cast; ring]
        exact sin_nat_mul_eq_zero_of_sin_eq_zero U hs2
      have hc2 : Real.cos (2 * Real.pi * a) = -1 := by
        rw [show 2 * Real.pi * a = 2 * (Real.pi * a) by ring, Real.cos_two_mul, hc]; ring
      simp only [hs, hs2, ↓reduceIte, hc2, hs2U, zero_pow two_ne_zero, zero_div]
      ring
    · have hs2_eq : Real.sin (Real.pi * (2 * a)) =
          2 * Real.sin (Real.pi * a) * Real.cos (Real.pi * a) := by
        rw [show Real.pi * (2 * a) = 2 * (Real.pi * a) by ring, Real.sin_two_mul]
      have hs2_ne : Real.sin (Real.pi * (2 * a)) ≠ 0 := by
        rw [hs2_eq]; exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hc
      have harg : Real.pi * ((2 * U : ℕ) : ℝ) * a = Real.pi * (U : ℝ) * (2 * a) := by
        push_cast; ring
      have hc2 : Real.cos (2 * Real.pi * a) = 2 * Real.cos (Real.pi * a) ^ 2 - 1 := by
        rw [show 2 * Real.pi * a = 2 * (Real.pi * a) by ring, Real.cos_two_mul]
      simp only [hs, hs2_ne, ↓reduceIte]
      rw [harg, hs2_eq, hc2]
      push_cast
      field_simp [hU_ne, hs, hc]

/-- Pillar 1 explicit non-vacuity witness exercising pairing, affine congruence,
`y0SignedC` foils, Coset-Parseval, growth factor, pigeonhole, and odd Fejer identity. -/
theorem pillar1_nonvacuity_witness :
    (‖(1 : ℂ) + Complex.I * 1‖ ^ 2 + ‖(1 : ℂ) - Complex.I * 1‖ ^ 2) / 2 = 2 ∧
    1 + 6 * (2 : ℝ) ^ 2 + (2 : ℝ) ^ 4 = ((1 + (2 : ℝ)) ^ 4 + (1 - (2 : ℝ)) ^ 4) / 2 ∧
    (y0SignedC 1 [true] = 2 ∧ y0SignedC (-1) [true] = 1 ∧ y0SignedC 5 [true] = 4) ∧
    (1 : ℝ) < 2 * (1 + (2 : ℝ) ^ 2) / (1 + (2 : ℝ)) ^ 2 ∧
    (∃ j ∈ Finset.range 3,
      (1 + (2 : ℝ) ^ 2) ^ 2 / ((2 : ℝ) + 1) ≤ (Nat.choose 2 j : ℝ) * (2 : ℝ) ^ (2 * j)) ∧
    fejerKernel 2 0 - fejerKernel 1 0 = Real.cos 0 * fejerKernel 1 0 := by
  refine ⟨?_, trivial_fourth_moment_half_sum_eq 2, ?_,
    coset_growth_factor_gt_one (by norm_num) (by norm_num),
    exists_binomial_max_term_ge_avg 2 (by norm_num), ?_⟩
  · have h := fourier_pair_L2 (1 : ℂ) 1 Complex.I (by simp)
    norm_num at h; simpa using h
  · exact ⟨y0SignedC_foil_separation.1, y0SignedC_foil_separation.2.1,
      y0SignedC_foil_separation.2.2.1⟩
  · simpa using oddFejerKernel_eq_sub_and_cos 1 0

end PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierBase

/- APAF Bioinformatics | OddCMultiWindowQuarticAndCosetBarrierBase.lean | Approved | 2026-12-31 -/
