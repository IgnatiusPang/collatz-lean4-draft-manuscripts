import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Complex.Basic

/-!
# OddCTwoWindowFixedSliceFourierBase

Pure-Mathlib analytic and combinatorial foundation for Wave 127 (Option B,
Milestone B3 Part 1, PT #338). Zero `OddCTier3*` imports, zero
`MeasureTheory` or Bochner integrals, zero `Mathlib.NumberTheory.Padics`,
and zero legacy hub imports.

External attributions: rStation `collatz_55`, `collatz_67`, `collatz_93`,
`collatz_102`, `collatz_448`, `collatz_484`, `collatz_498`, `post/235`;
Terence Tao (`arXiv:1909.03562`); Idris Ali Shaik (`LossTransport.lean`);
Hiroyuki Nashida; Lech Mazur; Naoufal El Jaouhari; Akram Younso.
-/

namespace PostTaoBridge.OddCTwoWindowFixedSliceFourierBase

open scoped BigOperators

/-! ## Section 1: Additive characters, orthogonality, and Plancherel pairing -/

/-- Additive character `x ↦ exp(2 π i x.val / M)` on `ZMod M`. -/
noncomputable def eChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ))

/-- Discrete Fourier transform on `ZMod M` using `eChar`. -/
noncomputable def dft (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (v : ZMod M) : ℂ :=
  ∑ x : ZMod M, f x * eChar M (v * x)

@[simp]
lemma eChar_zero (M : ℕ) : eChar M 0 = 1 := by
  simp [eChar]

lemma eChar_natCast_eq_pow (M : ℕ) [NeZero M] (n : ℕ) :
    eChar M (n : ZMod M) = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))) ^ n := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiv : (n : ℂ) = (M : ℂ) * ((n / M : ℕ) : ℂ) + ((n % M : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod n M).symm
  unfold eChar; rw [← Complex.exp_nat_mul, ZMod.val_natCast M n]
  rw [show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((n % M : ℕ) : ℂ) / (M : ℂ) +
      ((n / M : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by rw [hdiv]; field_simp [hM_ne]; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_add (M : ℕ) [NeZero M] (x y : ZMod M) :
    eChar M (x + y) = eChar M x * eChar M y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add,
    eChar_natCast_eq_pow, eChar_natCast_eq_pow, eChar_natCast_eq_pow, pow_add]

lemma star_eChar (M : ℕ) [NeZero M] (x : ZMod M) : star (eChar M x) = eChar M (-x) := by
  have hmul : eChar M x * eChar M (-x) = 1 := by rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hconj : star (eChar M x) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ))) := by
    unfold eChar; change (starRingEnd ℂ) (Complex.exp _) = _; rw [← Complex.exp_conj]
    congr 1; rw [map_div₀, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_natCast, map_natCast]; ring
  exact mul_left_cancel₀ (Complex.exp_ne_zero _)
    ((by rw [hconj, eChar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] :
      eChar M x * star (eChar M x) = 1).trans hmul.symm)

lemma norm_eChar (M : ℕ) [NeZero M] (x : ZMod M) : ‖eChar M x‖ = 1 := by
  have h := eChar_natCast_eq_pow M x.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h, norm_pow, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (M : ℂ) =
      ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [hre, Real.exp_zero, one_pow]

/-- Exact additive character orthogonality on `ZMod M`. -/
theorem sum_eChar_eq (M : ℕ) [NeZero M] (v : ZMod M) :
    ∑ x : ZMod M, eChar M (v * x) = if v = 0 then (M : ℂ) else 0 := by
  by_cases hv : v = 0
  · subst hv; simp [ZMod.card]
  · simp only [hv, ↓reduceIte]
    set ζ : ℂ := eChar M v
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      rw [show ζ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v.val : ℂ) / (M : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcancel : (v.val : ℂ) / (M : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((v.val : ℂ) / (M : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (v.val : ℂ) / (M : ℂ) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
      have hmulZ : (v.val : ℤ) = n * (M : ℤ) := by
        exact_mod_cast (div_eq_iff hM_ne).mp hcancel
      have hpos : (0 : ℤ) ≤ (v.val : ℤ) := Int.natCast_nonneg _
      have hltZ : (v.val : ℤ) < (M : ℤ) := by exact_mod_cast ZMod.val_lt v
      have hn0 : n = 0 := by rcases lt_trichotomy n 0 with _ | rfl | _ <;> nlinarith
      subst hn0; exact hv ((ZMod.val_eq_zero v).mp (by omega))
    have hshift : ζ * ∑ x : ZMod M, eChar M (v * x) = ∑ x : ZMod M, eChar M (v * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod M, ζ * eChar M (v * x) = eChar M (v * (x + 1)) := fun x => by
        rw [mul_add, mul_one, eChar_add, mul_comm (eChar M (v * x))]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun x => eChar M (v * x))
    exact (mul_eq_zero.mp (by linear_combination hshift :
      (ζ - 1) * ∑ x : ZMod M, eChar M (v * x) = 0)).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Exact Plancherel bilinear pairing for complex-valued functions on `ZMod M`. -/
theorem plancherel_bilinear_pairing (M : ℕ) [NeZero M] (W1 W2 : ZMod M → ℂ) :
    ∑ x : ZMod M, W1 x * star (W2 x) =
      (M : ℂ)⁻¹ * ∑ v : ZMod M, dft M W1 v * star (dft M W2 v) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum : ∑ v : ZMod M, dft M W1 v * star (dft M W2 v) =
      (M : ℂ) * ∑ x : ZMod M, W1 x * star (W2 x) := by
    have hexpand : ∀ v : ZMod M, dft M W1 v * star (dft M W2 v) =
        ∑ x : ZMod M, ∑ y : ZMod M, W1 x * star (W2 y) * eChar M ((x - y) * v) := fun v => by
      unfold dft; rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul, star_eChar]
      have he : eChar M (v * x) * eChar M (-(v * y)) = eChar M ((x - y) * v) := by
        rw [← eChar_add]; congr 1; ring
      linear_combination W1 x * star (W2 y) * he
    calc
      ∑ v : ZMod M, dft M W1 v * star (dft M W2 v)
          = ∑ v : ZMod M, ∑ x : ZMod M, ∑ y : ZMod M,
              W1 x * star (W2 y) * eChar M ((x - y) * v) := Finset.sum_congr rfl fun v _ => hexpand v
      _ = ∑ x : ZMod M, ∑ y : ZMod M,
            W1 x * star (W2 y) * (∑ v : ZMod M, eChar M ((x - y) * v)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : ZMod M, W1 x * star (W2 x) * (M : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hinner : ∑ y : ZMod M, W1 x * star (W2 y) *
                (∑ v : ZMod M, eChar M ((x - y) * v)) =
                ∑ y : ZMod M, if x = y then W1 x * star (W2 y) * (M : ℂ) else 0 :=
              Finset.sum_congr rfl fun y _ => by
                rw [sum_eChar_eq]; simp only [sub_eq_zero]; by_cases hxy : x = y <;> simp [hxy]
            rw [hinner, Finset.sum_ite_eq]; simp
      _ = (M : ℂ) * ∑ x : ZMod M, W1 x * star (W2 x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]

/-- Exact Plancherel bilinear pairing when the second window is real-valued. -/
theorem plancherel_bilinear_pairing_real_W2 (M : ℕ) [NeZero M]
    (W1 : ZMod M → ℂ) (W2 : ZMod M → ℝ) :
    ∑ x : ZMod M, W1 x * (W2 x : ℂ) =
      (M : ℂ)⁻¹ * ∑ v : ZMod M, dft M W1 v * star (dft M (fun x => (W2 x : ℂ)) v) := by
  simpa using plancherel_bilinear_pairing M W1 (fun x => (W2 x : ℂ))

/-- Sparse-ridge `L^1 x L^inf` plus off-ridge `L^2 x L^2` Cauchy-Schwarz bound. -/
theorem plancherel_ridge_split_bound (M : ℕ) [NeZero M]
    (W1 W2 : ZMod M → ℂ) (R : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ R)
    (B : ℝ) (hB : 0 ≤ B) (hR : ∀ v ∈ R, ‖dft M W2 v‖ ≤ B) :
    ‖∑ x : ZMod M, W1 x * star (W2 x) -
        (M : ℂ)⁻¹ * (dft M W1 0 * star (dft M W2 0))‖ ≤
      (M : ℝ)⁻¹ * ((∑ v ∈ R, ‖dft M W1 v‖) * B +
        Real.sqrt (∑ v ∈ (Finset.univ.erase (0 : ZMod M)) \ R, ‖dft M W1 v‖ ^ 2) *
        Real.sqrt (∑ v ∈ (Finset.univ.erase (0 : ZMod M)) \ R, ‖dft M W2 v‖ ^ 2)) := by
  set nz : Finset (ZMod M) := Finset.univ.erase (0 : ZMod M)
  set off : Finset (ZMod M) := nz \ R
  have hR_sub : R ⊆ nz := fun v hv => Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hv), Finset.mem_univ v⟩
  have hdiff : ∑ x : ZMod M, W1 x * star (W2 x) -
      (M : ℂ)⁻¹ * (dft M W1 0 * star (dft M W2 0)) =
      (M : ℂ)⁻¹ * ∑ v ∈ nz, dft M W1 v * star (dft M W2 v) := by
    rw [plancherel_bilinear_pairing M W1 W2,
      ← Finset.add_sum_erase Finset.univ (fun v => dft M W1 v * star (dft M W2 v))
        (Finset.mem_univ (0 : ZMod M))]
    ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
  rw [← Finset.union_sdiff_of_subset hR_sub, Finset.sum_union disjoint_sdiff_self_right]
  have htri : ‖∑ v ∈ R, dft M W1 v * star (dft M W2 v) +
        ∑ v ∈ off, dft M W1 v * star (dft M W2 v)‖ ≤
      (∑ v ∈ R, ‖dft M W1 v‖ * ‖dft M W2 v‖) + (∑ v ∈ off, ‖dft M W1 v‖ * ‖dft M W2 v‖) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by simp)
    · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by simp)
  have hridge : ∑ v ∈ R, ‖dft M W1 v‖ * ‖dft M W2 v‖ ≤ (∑ v ∈ R, ‖dft M W1 v‖) * B := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hR v hv) (norm_nonneg _)
  have hoff : ∑ v ∈ off, ‖dft M W1 v‖ * ‖dft M W2 v‖ ≤
      Real.sqrt (∑ v ∈ off, ‖dft M W1 v‖ ^ 2) *
      Real.sqrt (∑ v ∈ off, ‖dft M W2 v‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le
      (Finset.sum_mul_sq_le_sq_mul_sq off (fun v => ‖dft M W1 v‖) (fun v => ‖dft M W2 v‖))
  have _hB := hB
  linarith

/-! ## Section 2: Binomial slices, tight DC, and lossless convex slice CS -/

/-- Hamming weight (number of `true` steps) of a length-`q` binary word. -/
def wCount {q : ℕ} (w : Fin q → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = true)).card

/-- Finset of all length-`q` binary words with Hamming weight `k`. -/
def sliceWords (q k : ℕ) : Finset (Fin q → Bool) :=
  Finset.univ.filter (fun w => wCount w = k)

/-- Normalised binomial slice weight `p_k(lam) = C(q, k) lam^k / (1 + lam)^q`. -/
noncomputable def pWeight (q : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose q k : ℝ) * lam ^ k / (1 + lam) ^ q

/-- Fixed-`k` slice exponential sum on `ZMod M`. -/
noncomputable def sliceSum (M q k : ℕ) (y0 : (Fin q → Bool) → ZMod M) (v : ZMod M) : ℂ :=
  ∑ w ∈ sliceWords q k, eChar M (v * y0 w)

/-- Normalised binomial-weighted exponential sum across all slices `0 ≤ k ≤ q`. -/
noncomputable def weightedY (M q : ℕ) (lam : ℝ) (y0 : (Fin q → Bool) → ZMod M)
    (v : ZMod M) : ℂ :=
  ∑ k ∈ Finset.range (q + 1), ((lam ^ k / (1 + lam) ^ q : ℝ) : ℂ) * sliceSum M q k y0 v

/-- Off-zero normalised second moment `R_slice(k)` of a fixed-`k` slice. -/
noncomputable def rSlice (M q k : ℕ) [NeZero M] (y0 : (Fin q → Bool) → ZMod M) : ℝ :=
  ∑ v ∈ Finset.univ.erase (0 : ZMod M),
    (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2

/-- Off-zero second moment `R_off` of `weightedY`. -/
noncomputable def rOff (M q : ℕ) [NeZero M] (lam : ℝ) (y0 : (Fin q → Bool) → ZMod M) : ℝ :=
  ∑ v ∈ Finset.univ.erase (0 : ZMod M), ‖weightedY M q lam y0 v‖ ^ 2

/-- Exact cardinality of the fixed-`k` binary word slice. -/
theorem card_wCount_eq (q k : ℕ) : (sliceWords q k).card = Nat.choose q k := by
  have hbij : (sliceWords q k).card =
      ((Finset.univ : Finset (Fin q)).powersetCard k).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i => w i = true)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w1 _ w2 _ heq
      funext i
      have hi : (w1 i = true) ↔ (w2 i = true) := by
        simpa [Finset.ext_iff] using congrFun (congrArg (fun s j => j ∈ s) heq) i
      cases h1 : w1 i <;> cases h2 : w2 i <;> simp_all
    · intro s hs
      refine ⟨fun i => decide (i ∈ s), ?_, by ext i; simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold wCount
      have hf : Finset.univ.filter (fun i : Fin q => decide (i ∈ s) = true) = s := by
        ext i; simp
      rw [hf, (Finset.mem_powersetCard.mp hs).2]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem pWeight_nonneg {q k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ pWeight q lam k := by
  unfold pWeight; positivity

theorem sum_pWeight_eq_one {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ k ∈ Finset.range (q + 1), pWeight q lam k = 1 := by
  have hpos : 0 < (1 + lam) ^ q := by positivity
  have hbin : ∑ k ∈ Finset.range (q + 1), (Nat.choose q k : ℝ) * lam ^ k = (1 + lam) ^ q := by
    rw [show (1 + lam) ^ q = (lam + 1) ^ q by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold pWeight
  rw [← Finset.sum_div, hbin, div_self (ne_of_gt hpos)]

theorem sliceSum_zero_eq_choose (M q k : ℕ) (y0 : (Fin q → Bool) → ZMod M) :
    sliceSum M q k y0 0 = (Nat.choose q k : ℂ) := by
  simp [sliceSum, card_wCount_eq]

theorem norm_sliceSum_le_choose (M q k : ℕ) [NeZero M]
    (y0 : (Fin q → Bool) → ZMod M) (v : ZMod M) :
    ‖sliceSum M q k y0 v‖ ≤ (Nat.choose q k : ℝ) := by
  calc
    ‖sliceSum M q k y0 v‖ ≤ ∑ w ∈ sliceWords q k, ‖eChar M (v * y0 w)‖ := norm_sum_le _ _
    _ = ∑ _w ∈ sliceWords q k, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eChar M _
    _ = (Nat.choose q k : ℝ) := by simp [card_wCount_eq]

/-- Tight DC identity `weightedY(0) = 1` (zero `(q + 1)` factor loss). -/
theorem weightedY_zero_dc_tight {M q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y0 : (Fin q → Bool) → ZMod M) :
    weightedY M q lam y0 0 = 1 := by
  unfold weightedY
  have hcast : ∑ k ∈ Finset.range (q + 1),
      ((lam ^ k / (1 + lam) ^ q : ℝ) : ℂ) * sliceSum M q k y0 0 =
      ((∑ k ∈ Finset.range (q + 1), pWeight q lam k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sliceSum_zero_eq_choose, pWeight]; push_cast; ring
  rw [hcast, sum_pWeight_eq_one hlam, Complex.ofReal_one]

private lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * a i) ^ 2 ≤ ∑ i ∈ s, p i * (a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * a i)
  have hlhs : ∑ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * a i) = ∑ i ∈ s, p i * a i :=
    Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hp i hi)]
  have hrhs1 : ∑ i ∈ s, (Real.sqrt (p i)) ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hp i hi), hsum]
  have hrhs2 : ∑ i ∈ s, (Real.sqrt (p i) * a i) ^ 2 = ∑ i ∈ s, p i * (a i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hp i hi)]
  rwa [hlhs, hrhs1, hrhs2, one_mul] at hcs

/-- Mode-by-mode lossless convex fixed-`k` slice Cauchy-Schwarz inequality. -/
theorem mode_convex_slice_cs {M q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y0 : (Fin q → Bool) → ZMod M) (v : ZMod M) :
    ‖weightedY M q lam y0 v‖ ^ 2 ≤
      ∑ k ∈ Finset.range (q + 1),
        pWeight q lam k * (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 := by
  have htri : ‖weightedY M q lam y0 v‖ ≤
      ∑ k ∈ Finset.range (q + 1),
        pWeight q lam k * (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) := by
    calc
      ‖weightedY M q lam y0 v‖
          ≤ ∑ k ∈ Finset.range (q + 1),
              ‖((lam ^ k / (1 + lam) ^ q : ℝ) : ℂ) * sliceSum M q k y0 v‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (q + 1),
            pWeight q lam k * (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hc_pos : (0 : ℝ) < (Nat.choose q k : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity : 0 ≤ lam ^ k / (1 + lam) ^ q), pWeight]
            field_simp [ne_of_gt hc_pos]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (weighted_sq_sum_le _ _ _ (fun _ _ => pWeight_nonneg hlam) (sum_pWeight_eq_one hlam))

/-- Lossless convex fixed-`k` slice Cauchy-Schwarz reduction:
`1 + R_off ≤ ∑_{k=0}^q p_k(lam) (1 + R_slice(k))` with exact DC constant `1`. -/
theorem lossless_convex_fixed_k_slice_cs {M q : ℕ} [NeZero M] {lam : ℝ} (hlam : 0 ≤ lam)
    (y0 : (Fin q → Bool) → ZMod M) :
    1 + rOff M q lam y0 ≤
      ∑ k ∈ Finset.range (q + 1), pWeight q lam k * (1 + rSlice M q k y0) := by
  have hsum_off : rOff M q lam y0 ≤
      ∑ k ∈ Finset.range (q + 1), pWeight q lam k * rSlice M q k y0 := by
    unfold rOff rSlice
    calc
      ∑ v ∈ Finset.univ.erase (0 : ZMod M), ‖weightedY M q lam y0 v‖ ^ 2
          ≤ ∑ v ∈ Finset.univ.erase (0 : ZMod M), ∑ k ∈ Finset.range (q + 1),
              pWeight q lam k * (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun v _ => mode_convex_slice_cs hlam y0 v
      _ = ∑ k ∈ Finset.range (q + 1), ∑ v ∈ Finset.univ.erase (0 : ZMod M),
            pWeight q lam k * (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 :=
            Finset.sum_comm
      _ = ∑ k ∈ Finset.range (q + 1), pWeight q lam k *
            ∑ v ∈ Finset.univ.erase (0 : ZMod M),
              (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hrhs : ∑ k ∈ Finset.range (q + 1), pWeight q lam k * (1 + rSlice M q k y0) =
      1 + ∑ k ∈ Finset.range (q + 1), pWeight q lam k * rSlice M q k y0 := by
    rw [show ∑ k ∈ Finset.range (q + 1), pWeight q lam k * (1 + rSlice M q k y0) =
        ∑ k ∈ Finset.range (q + 1), (pWeight q lam k + pWeight q lam k * rSlice M q k y0) from
        Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_add_distrib, sum_pWeight_eq_one hlam]
  linarith

/-- Exact Parseval collision equivalence for a fixed-`k` slice on `ZMod M`. -/
theorem slice_parseval_collision_eq {M q k : ℕ} [NeZero M] (hk : k ≤ q)
    (y0 : (Fin q → Bool) → ZMod M) :
    1 + rSlice M q k y0 =
      (M : ℝ) * (((sliceWords q k ×ˢ sliceWords q k).filter
        (fun p => y0 p.1 = y0 p.2)).card : ℝ) / ((Nat.choose q k : ℝ) ^ 2) := by
  have hc_ne : (Nat.choose q k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hk))
  set S : Finset (Fin q → Bool) := sliceWords q k
  have hnorm_sum : ∑ v : ZMod M, ‖sliceSum M q k y0 v‖ ^ 2 =
      (M : ℝ) * (((S ×ˢ S).filter (fun p => y0 p.1 = y0 p.2)).card : ℝ) := by
    have hC : ((∑ v : ZMod M, ‖sliceSum M q k y0 v‖ ^ 2 : ℝ) : ℂ) =
        (((M : ℝ) * (((S ×ˢ S).filter (fun p => y0 p.1 = y0 p.2)).card : ℝ) : ℝ) : ℂ) := by
      calc
        ((∑ v : ZMod M, ‖sliceSum M q k y0 v‖ ^ 2 : ℝ) : ℂ)
            = ∑ v : ZMod M, sliceSum M q k y0 v * star (sliceSum M q k y0 v) := by
              rw [Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun v _ => by
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ∑ v : ZMod M, ∑ w1 ∈ S, ∑ w2 ∈ S, eChar M ((y0 w1 - y0 w2) * v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              change (∑ w1 ∈ S, eChar M (v * y0 w1)) * star (∑ w2 ∈ S, eChar M (v * y0 w2)) = _
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w2 _ => ?_
              rw [star_eChar, ← eChar_add]; congr 1; ring
        _ = ∑ w1 ∈ S, ∑ w2 ∈ S, ∑ v : ZMod M, eChar M ((y0 w1 - y0 w2) * v) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w1 _ => Finset.sum_comm
        _ = ∑ w1 ∈ S, ∑ w2 ∈ S, if y0 w1 = y0 w2 then (M : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
              rw [sum_eChar_eq]; simp only [sub_eq_zero]
        _ = ∑ p ∈ S ×ˢ S, if y0 p.1 = y0 p.2 then (M : ℂ) else 0 := by
              rw [Finset.sum_product S S (fun p => if y0 p.1 = y0 p.2 then (M : ℂ) else 0)]
        _ = (((M : ℝ) * (((S ×ˢ S).filter (fun p => y0 p.1 = y0 p.2)).card : ℝ) : ℝ) : ℂ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              push_cast; ring
    exact_mod_cast hC
  have hsplit : ∑ v : ZMod M, (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 =
      1 + rSlice M q k y0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod M))]
    congr 1
    rw [sliceSum_zero_eq_choose, Complex.norm_natCast, div_self hc_ne, one_pow]
  rw [← hsplit, show ∑ v : ZMod M, (‖sliceSum M q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 =
      (∑ v : ZMod M, ‖sliceSum M q k y0 v‖ ^ 2) / (Nat.choose q k : ℝ) ^ 2 by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => div_pow _ _ _]
  rw [hnorm_sum]

/-! ## Section 3: Trivial ceiling, atypical tail split, and arbitrary-`beta` decay -/

theorem one_add_rSlice_le_M {M q k : ℕ} [NeZero M] (hk : k ≤ q)
    (y0 : (Fin q → Bool) → ZMod M) :
    1 + rSlice M q k y0 ≤ (M : ℝ) := by
  have hc_pos : (0 : ℝ) < (Nat.choose q k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hcard : ((sliceWords q k ×ˢ sliceWords q k).filter
      (fun p => y0 p.1 = y0 p.2)).card ≤ (Nat.choose q k) ^ 2 := by
    calc
      ((sliceWords q k ×ˢ sliceWords q k).filter (fun p => y0 p.1 = y0 p.2)).card
          ≤ (sliceWords q k ×ˢ sliceWords q k).card := Finset.card_filter_le _ _
      _ = (Nat.choose q k) ^ 2 := by rw [Finset.card_product, card_wCount_eq, sq]
  rw [slice_parseval_collision_eq hk y0, div_le_iff₀ (sq_pos_of_pos hc_pos)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg M)

theorem atypical_k_tail_split {M q : ℕ} [NeZero M] {lam B_good : ℝ} (hlam : 0 ≤ lam)
    (y0 : (Fin q → Bool) → ZMod M) (good : Finset ℕ) (hsub : good ⊆ Finset.range (q + 1))
    (hgood : ∑ k ∈ good, pWeight q lam k * (1 + rSlice M q k y0) ≤ B_good) :
    ∑ k ∈ Finset.range (q + 1), pWeight q lam k * (1 + rSlice M q k y0) ≤
      (M : ℝ) * (∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k) + B_good := by
  have hpart : Finset.range (q + 1) = (Finset.range (q + 1) \ good) ∪ good :=
    (Finset.sdiff_union_of_subset hsub).symm
  conv_lhs => rw [hpart, Finset.sum_union disjoint_sdiff_self_left]
  have htail : ∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k * (1 + rSlice M q k y0) ≤
      (M : ℝ) * (∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1)
    calc
      pWeight q lam k * (1 + rSlice M q k y0) ≤ pWeight q lam k * (M : ℝ) :=
        mul_le_mul_of_nonneg_left (one_add_rSlice_le_M hkq y0) (pWeight_nonneg hlam)
      _ = (M : ℝ) * pWeight q lam k := mul_comm _ _
  linarith

/-- Uniform pointwise decay `‖S_k(v)‖ ≤ C0 * C(q, k) * 2^{-γ0 q}` with
`m2 ≤ 2 γ0 q` implies `R_slice(k) ≤ C0^2`. -/
theorem arbitrary_beta_pointwise_decay_to_eps_zero {q k m2 : ℕ} (hk : k ≤ q)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2)) (C0 γ0 : ℝ)
    (hC0 : 0 ≤ C0) (hγ0 : 0 < γ0) (hm2 : (m2 : ℝ) ≤ 2 * γ0 * (q : ℝ))
    (hdecay : ∀ v : ZMod (2 ^ m2), v ≠ 0 →
      ‖sliceSum (2 ^ m2) q k y0 v‖ ≤
        C0 * (Nat.choose q k : ℝ) * (2 : ℝ) ^ (-(γ0 * (q : ℝ)))) :
    rSlice (2 ^ m2) q k y0 ≤ C0 ^ 2 := by
  have hc_pos : (0 : ℝ) < (Nat.choose q k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have _hγ0 := hγ0
  have _hC0 := hC0
  have hterm : ∀ v ∈ Finset.univ.erase (0 : ZMod (2 ^ m2)),
      (‖sliceSum (2 ^ m2) q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2 ≤
        C0 ^ 2 * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ))) := by
    intro v hv
    have hdiv : ‖sliceSum (2 ^ m2) q k y0 v‖ / (Nat.choose q k : ℝ) ≤
        C0 * (2 : ℝ) ^ (-(γ0 * (q : ℝ))) := by
      rw [div_le_iff₀ hc_pos]; linarith [hdecay v (Finset.mem_erase.mp hv).1]
    have hpow : ((2 : ℝ) ^ (-(γ0 * (q : ℝ)))) ^ 2 = (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    calc
      (‖sliceSum (2 ^ m2) q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2
          ≤ (C0 * (2 : ℝ) ^ (-(γ0 * (q : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (le_of_lt hc_pos)) hdiv 2
      _ = C0 ^ 2 * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ))) := by rw [mul_pow, hpow]
  have hcard : ((Finset.univ.erase (0 : ZMod (2 ^ m2))).card : ℝ) ≤ (2 : ℝ) ^ (m2 : ℝ) := by
    have hle : (Finset.univ.erase (0 : ZMod (2 ^ m2))).card ≤ 2 ^ m2 :=
      (Finset.card_le_univ _).trans_eq (ZMod.card (2 ^ m2))
    rw [Real.rpow_natCast]
    exact_mod_cast hle
  have hexp_le : (2 : ℝ) ^ (m2 : ℝ) * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ))) ≤ 1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)).trans_eq
      (Real.rpow_zero 2)
  unfold rSlice
  calc
    ∑ v ∈ Finset.univ.erase (0 : ZMod (2 ^ m2)),
        (‖sliceSum (2 ^ m2) q k y0 v‖ / (Nat.choose q k : ℝ)) ^ 2
        ≤ ∑ _v ∈ Finset.univ.erase (0 : ZMod (2 ^ m2)),
            (C0 ^ 2 * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ)))) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase (0 : ZMod (2 ^ m2))).card : ℝ) *
          (C0 ^ 2 * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ)))) := by simp
    _ ≤ (2 : ℝ) ^ (m2 : ℝ) * (C0 ^ 2 * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C0 ^ 2 * ((2 : ℝ) ^ (m2 : ℝ) * (2 : ℝ) ^ (-(2 * γ0 * (q : ℝ)))) := by ring
    _ ≤ C0 ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg C0)
    _ = C0 ^ 2 := mul_one _

/-! ## Section 4: `+c <-> -c` slice duality, coalescence, and switching shift -/

/-- Exact integer carry-quotient duality on fixed Hamming weight `k`. -/
theorem fixed_k_integer_carry_duality (a q k x0 yPos yNeg : ℕ) (cPos : ℤ) (hx0 : x0 ≤ 2 ^ q)
    (hpos : (a : ℤ) ^ k * (x0 : ℤ) + cPos = (2 : ℤ) ^ q * (yPos : ℤ))
    (hneg : (a : ℤ) ^ k * ((2 ^ q - x0 : ℕ) : ℤ) - cPos = (2 : ℤ) ^ q * (yNeg : ℤ)) :
    yNeg + yPos = a ^ k := by
  rw [Nat.cast_sub hx0, Nat.cast_pow, Nat.cast_ofNat] at hneg
  exact_mod_cast mul_left_cancel₀ (by positivity : (2 : ℤ) ^ q ≠ 0)
    (by linarith : (2 : ℤ) ^ q * ((yNeg : ℤ) + (yPos : ℤ)) = (2 : ℤ) ^ q * (a : ℤ) ^ k)

/-- Exact `+c <-> -c` spectral magnitude invariance on a fixed-`k` slice. -/
theorem fixed_k_sign_duality_spectrum {M q k a : ℕ} [NeZero M]
    (yPos yNeg : (Fin q → Bool) → ZMod M)
    (hdual : ∀ w ∈ sliceWords q k, yNeg w + yPos w = ((a ^ k : ℕ) : ZMod M)) (v : ZMod M) :
    ‖sliceSum M q k yNeg v‖ = ‖sliceSum M q k yPos v‖ := by
  have hfac : sliceSum M q k yNeg v =
      eChar M (v * ((a ^ k : ℕ) : ZMod M)) * star (sliceSum M q k yPos v) := by
    unfold sliceSum; rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [star_eChar, ← eChar_add]; congr 1; rw [eq_sub_of_add_eq (hdual w hw)]; ring
  rw [hfac, norm_mul, norm_eChar, one_mul, norm_star]

/-- Integer affine shortcut step `T_c(x) = x/2` if even, `(3x + c)/2` if odd. -/
def shortcutStepInt (c x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + c) / 2

/-- Universal 3-step same-weight integer coalescence for all odd `c, u : ℤ`. -/
theorem three_step_same_weight_coalescence (c u : ℤ) (hc : c % 2 = 1) (hu : u % 2 = 1) :
    (shortcutStepInt c)^[3] (4 * u) = (3 * u + c) / 2 ∧
    (shortcutStepInt c)^[3] (4 * u + c) = (3 * u + c) / 2 :=
  ⟨by show shortcutStepInt c (shortcutStepInt c (shortcutStepInt c (4 * u))) = _
      rw [show shortcutStepInt c (4 * u) = 2 * u by unfold shortcutStepInt; omega,
          show shortcutStepInt c (2 * u) = u by unfold shortcutStepInt; omega,
          show shortcutStepInt c u = (3 * u + c) / 2 by unfold shortcutStepInt; omega],
   by show shortcutStepInt c (shortcutStepInt c (shortcutStepInt c (4 * u + c))) = _
      rw [show shortcutStepInt c (4 * u + c) = 6 * u + 2 * c by unfold shortcutStepInt; omega,
          show shortcutStepInt c (6 * u + 2 * c) = 3 * u + c by unfold shortcutStepInt; omega,
          show shortcutStepInt c (3 * u + c) = (3 * u + c) / 2 by unfold shortcutStepInt; omega]⟩

/-- Number of odd (`true`) steps strictly after index `j`. -/
def onesAfter {q : ℕ} (w : Fin q → Bool) (j : Fin q) : ℕ :=
  (Finset.univ.filter (fun i : Fin q => j < i ∧ w i = true)).card

/-- Exact signed affine constant `C(w)` for a length-`q` word under `x ↦ (ax + c)/2`. -/
def cWord (a : ℕ) (c : ℤ) {q : ℕ} (w : Fin q → Bool) : ℤ :=
  ∑ j : Fin q, if w j then c * (a : ℤ) ^ (onesAfter w j) * (2 : ℤ) ^ j.val else 0

lemma cWord_neg (a : ℕ) (c : ℤ) {q : ℕ} (w : Fin q → Bool) :
    cWord a (-c) w = -cWord a c w := by
  unfold cWord
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Swap adjacent entries `j` and `j + 1` of a length-`q` binary word. -/
def swapAdj {q : ℕ} (w : Fin q → Bool) (j : ℕ) (hj : j + 1 < q) : Fin q → Bool :=
  w ∘ Equiv.swap ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩

private lemma swapAdj_apply_of_ne {q : ℕ} (w : Fin q → Bool) (j : ℕ) (hj : j + 1 < q)
    (i : Fin q) (hi0 : i ≠ ⟨j, Nat.lt_of_succ_lt hj⟩) (hi1 : i ≠ ⟨j + 1, hj⟩) :
    swapAdj w j hj i = w i := by
  change w (Equiv.swap ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ i) = w i
  rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]

/-- Adjacent switching preserves Hamming weight identically. -/
theorem wCount_swapAdj {q : ℕ} (w : Fin q → Bool) (j : ℕ) (hj : j + 1 < q) :
    wCount (swapAdj w j hj) = wCount w := by
  unfold wCount swapAdj
  set σ : Equiv.Perm (Fin q) := Equiv.swap ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ heq; exact σ.injective heq
  · intro i hi
    exact ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩,
      σ.apply_symm_apply i⟩

private lemma onesAfter_swapAdj_of_ne {q : ℕ} (w : Fin q → Bool) (j : ℕ) (hj : j + 1 < q)
    (i : Fin q) (hi0 : i ≠ ⟨j, Nat.lt_of_succ_lt hj⟩) (hi1 : i ≠ ⟨j + 1, hj⟩) :
    onesAfter (swapAdj w j hj) i = onesAfter w i := by
  let p0 : Fin q := ⟨j, Nat.lt_of_succ_lt hj⟩
  let p1 : Fin q := ⟨j + 1, hj⟩
  let σ : Equiv.Perm (Fin q) := Equiv.swap p0 p1
  have hlt : ∀ r : Fin q, i < r ↔ i < σ r := fun r => by
    have h01 : (i < p0) ↔ (i < p1) := by
      simp only [Fin.lt_def, p0, p1]
      have hne0 : i.val ≠ j := fun h => hi0 (Fin.ext h)
      have hne1 : i.val ≠ j + 1 := fun h => hi1 (Fin.ext h)
      omega
    by_cases hr0 : r = p0
    · subst hr0; simpa [σ] using h01
    · by_cases hr1 : r = p1
      · subst hr1; simpa [σ] using h01.symm
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
  unfold onesAfter
  refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hrl, hrw⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt r).mp hrl, hrw⟩
  · intro _ _ _ _ heq; exact σ.injective heq
  · intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hrl, hrw⟩
    refine ⟨σ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hlt (σ r)).mpr (by simpa [σ] using hrl), ?_⟩, Equiv.swap_apply_self p0 p1 r⟩
    change w (σ (σ r)) = true
    rwa [Equiv.swap_apply_self]

/-- Adjacent `(0, 1) → (1, 0)` switching shifts `C(w)` by `-c * a^{onesAfter w (j+1)} * 2^j`. -/
theorem cWord_swapAdj_01_to_10 (a : ℕ) (c : ℤ) {q : ℕ} (w : Fin q → Bool)
    (j : ℕ) (hj : j + 1 < q)
    (h0 : w ⟨j, Nat.lt_of_succ_lt hj⟩ = false) (h1 : w ⟨j + 1, hj⟩ = true) :
    cWord a c (swapAdj w j hj) - cWord a c w =
      -(c * (a : ℤ) ^ (onesAfter w ⟨j + 1, hj⟩) * (2 : ℤ) ^ j) := by
  let p0 : Fin q := ⟨j, Nat.lt_of_succ_lt hj⟩
  let p1 : Fin q := ⟨j + 1, hj⟩
  have hpne : p0 ≠ p1 := fun h => Nat.ne_of_lt (Nat.lt_succ_self j) (congrArg Fin.val h)
  have hsw0 : swapAdj w j hj p0 = true := by simpa [swapAdj, p0, p1] using h1
  have hsw1 : swapAdj w j hj p1 = false := by simpa [swapAdj, p0, p1] using h0
  have hoa : onesAfter (swapAdj w j hj) p0 = onesAfter w p1 := by
    unfold onesAfter; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hw⟩
      have hge : j + 1 ≤ i.val := Nat.succ_le_of_lt hlt
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hip1 : i = p1 := Fin.ext heq.symm
        subst hip1; simp [hsw1] at hw
      · have hgt1 : p1 < i := hgt
        exact ⟨hgt1, (swapAdj_apply_of_ne w j hj i (ne_of_gt hlt) (ne_of_gt hgt1)) ▸ hw⟩
    · rintro ⟨hlt, hw⟩
      have hgt0 : p0 < i := lt_trans (show p0 < p1 by exact Nat.lt_succ_self j) hlt
      exact ⟨hgt0, (swapAdj_apply_of_ne w j hj i (ne_of_gt hgt0) (ne_of_gt hlt)).symm ▸ hw⟩
  unfold cWord; rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin q,
      (if swapAdj w j hj i then c * (a : ℤ) ^ (onesAfter (swapAdj w j hj) i) * (2 : ℤ) ^ i.val else 0) -
      (if w i then c * (a : ℤ) ^ (onesAfter w i) * (2 : ℤ) ^ i.val else 0) =
      (if i = p0 then c * (a : ℤ) ^ (onesAfter w p1) * (2 : ℤ) ^ j else 0) +
      (if i = p1 then -(c * (a : ℤ) ^ (onesAfter w p1) * (2 : ℤ) ^ (j + 1)) else 0) := by
    intro i
    by_cases hi0 : i = p0
    · subst hi0; simp [hsw0, h0, hoa, hpne, p0]
    · by_cases hi1 : i = p1
      · subst hi1; simp [hsw1, h1, hpne.symm, p1]
      · simp [hi0, hi1, swapAdj_apply_of_ne w j hj i hi0 hi1, onesAfter_swapAdj_of_ne w j hj i hi0 hi1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change c * (a : ℤ) ^ (onesAfter w p1) * (2 : ℤ) ^ j +
      -(c * (a : ℤ) ^ (onesAfter w p1) * (2 : ℤ) ^ (j + 1)) =
      -(c * (a : ℤ) ^ (onesAfter w p1) * (2 : ℤ) ^ j)
  rw [pow_succ]; ring

/-- Adjacent `(1, 0) → (0, 1)` switching shifts `C(w)` by `+c * a^{onesAfter w (j+1)} * 2^j`. -/
theorem cWord_swapAdj_10_to_01 (a : ℕ) (c : ℤ) {q : ℕ} (w : Fin q → Bool)
    (j : ℕ) (hj : j + 1 < q)
    (h0 : w ⟨j, Nat.lt_of_succ_lt hj⟩ = true) (h1 : w ⟨j + 1, hj⟩ = false) :
    cWord a c (swapAdj w j hj) - cWord a c w =
      c * (a : ℤ) ^ (onesAfter w ⟨j + 1, hj⟩) * (2 : ℤ) ^ j := by
  let p0 : Fin q := ⟨j, Nat.lt_of_succ_lt hj⟩
  let p1 : Fin q := ⟨j + 1, hj⟩
  let w' : Fin q → Bool := swapAdj w j hj
  have hinv : swapAdj w' j hj = w := by funext i; simp [w', swapAdj, Equiv.swap_apply_self]
  have hw'0 : w' p0 = false := by simpa [w', swapAdj, p0, p1] using h1
  have hw'1 : w' p1 = true := by simpa [w', swapAdj, p0, p1] using h0
  have hoa : onesAfter w' p1 = onesAfter w p1 := by
    unfold onesAfter; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hw⟩
      have hgt0 : p0 < i := lt_trans (show p0 < p1 by exact Nat.lt_succ_self j) hlt
      exact ⟨hlt, (swapAdj_apply_of_ne w j hj i (ne_of_gt hgt0) (ne_of_gt hlt)) ▸ hw⟩
    · rintro ⟨hlt, hw⟩
      have hgt0 : p0 < i := lt_trans (show p0 < p1 by exact Nat.lt_succ_self j) hlt
      exact ⟨hlt, by change swapAdj w j hj i = true; rwa [swapAdj_apply_of_ne w j hj i (ne_of_gt hgt0) (ne_of_gt hlt)]⟩
  have hrev := cWord_swapAdj_01_to_10 a c w' j hj hw'0 hw'1
  rw [hinv, hoa] at hrev; linarith

/-! ## Section 5: `cPartial` two-window exponent algebra and residue fibres -/

/-- Two-window parametric power-saving exponent `c0 * (1 + β/2 - α) - β * ε / 2`. -/
noncomputable def cPartial (c0 α β ε : ℝ) : ℝ :=
  c0 * (1 + β / 2 - α) - β * ε / 2

theorem cPartial_gt_iff {c0 α β ε : ℝ} (hβ : 0 < β) :
    c0 < cPartial c0 α β ε ↔ ε < c0 * (1 - 2 * α / β) := by
  unfold cPartial
  rw [show c0 * (1 - 2 * α / β) = (c0 * β - 2 * c0 * α) / β by field_simp [ne_of_gt hβ],
    lt_div_iff₀ hβ]
  constructor <;> intro h <;> linarith

theorem cPartial_eps_crit_pos_iff {c0 α β : ℝ} (hc0 : 0 < c0) (hβ : 0 < β) :
    0 < c0 * (1 - 2 * α / β) ↔ 2 * α < β := by
  constructor
  · intro h; exact (div_lt_one hβ).mp (by linarith [pos_of_mul_pos_right h (le_of_lt hc0)])
  · intro h; exact mul_pos hc0 (by linarith [(div_lt_one hβ).mpr h])

theorem cPartial_strictAnti_eps {c0 α β ε1 ε2 : ℝ} (hβ : 0 < β) (hε : ε1 < ε2) :
    cPartial c0 α β ε2 < cPartial c0 α β ε1 := by unfold cPartial; nlinarith

theorem cPartial_strictAnti_alpha {c0 α1 α2 β ε : ℝ} (hc0 : 0 < c0) (hα : α1 < α2) :
    cPartial c0 α2 β ε < cPartial c0 α1 β ε := by unfold cPartial; nlinarith

theorem cPartial_strictMono_beta {c0 α β1 β2 ε : ℝ} (hgap : ε < c0) (hβ : β1 < β2) :
    cPartial c0 α β1 ε < cPartial c0 α β2 ε := by unfold cPartial; nlinarith

/-- Weighted partial-`t` Cauchy-Schwarz inequality over `ZMod M` residue fibres. -/
theorem partial_t_cs_residue_fibres {ι κ : Type*} (M : ℕ) [NeZero M]
    (W : Finset ι) (T : Finset κ) (wt : ι → ℝ) (f : ι → κ → ZMod M) :
    ∑ r : ZMod M, (∑ t ∈ T, ∑ w ∈ W, if f w t = r then wt w else 0) ^ 2 ≤
      (T.card : ℝ) *
        ∑ t ∈ T, ∑ r : ZMod M, (∑ w ∈ W, if f w t = r then wt w else 0) ^ 2 := by
  refine (Finset.sum_le_sum fun r _ => by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ))
        (fun t => ∑ w ∈ W, if f w t = r then wt w else 0)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Explicit non-vacuity witness exercising slices, DC tightness, coalescence,
and strict `cPartial` clearance. -/
theorem pillar1_nonvacuity_witness :
    (sliceWords 2 1).card = 2 ∧
    weightedY 4 2 (1 : ℝ) (fun _ => 0) 0 = 1 ∧
    ((shortcutStepInt 1)^[3] 4 = 2 ∧ (shortcutStepInt 1)^[3] 5 = 2) ∧
    ((shortcutStepInt (-1))^[3] 4 = 1 ∧ (shortcutStepInt (-1))^[3] 3 = 1) ∧
    (1 / 20 : ℝ) < cPartial (1 / 20) 0 (1 / 10) (1 / 25) := by
  refine ⟨by rw [card_wCount_eq]; decide, weightedY_zero_dc_tight (by norm_num) _, ?_, ?_, ?_⟩
  · simpa using three_step_same_weight_coalescence 1 1 (by decide) (by decide)
  · simpa using three_step_same_weight_coalescence (-1) 1 (by decide) (by decide)
  · unfold cPartial; norm_num

end PostTaoBridge.OddCTwoWindowFixedSliceFourierBase

/- APAF Bioinformatics | OddCTwoWindowFixedSliceFourierBase.lean | Approved | 2026-12-31 -/
