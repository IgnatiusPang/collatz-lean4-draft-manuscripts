/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.Section7PascalCore

/-!
# `CollatzAnalytic.Section7P5PascalAndPairCore`

Stage A foundation (1 of 3) for `SB #729`: general-`q₀` `p = 5` arithmetic in
`ZMod (5 ^ n)`, the `5x + 1` Syracuse offset and twisted characteristic functions,
general-`q₀` Pascal pair-sum combinators, prefix stopping, MGF identities, stage
division recurrences, and the concrete non-vacuity witness placing the twin root
`a_*` of `2 ^ a - 1 = 5 ^ (a - 1)` inside `q₀ = 2 ^ (-a_*) ∈ [163/256, 327/512]`.

Exports: `halfMod5Pow`, `projMod5Pow`, `syracIterOffsetP5`, `syracTwistedCharAtP5`,
`pascalWQ0`, `geomPairExpectQ0`, `geomPairTupleExpectQ0`,
`geomPairTupleExpectQ0_prefix_stopping_le`, `pascalWQ0_mgf_eq`, `stageKDiv`,
`tao_twisted_proposition_1_17_p5_twin_interval_nonvacuity_witness`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Stage A foundation only; Stage B completes principal `SB #729` in Wave 38.
Pure discrete `tsum` and `Finset.sum` definitions; zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology
noncomputable section
open Classical

/-! ## 1. Arithmetic in `ZMod (5 ^ n)` and the `5x + 1` Offset Map -/

theorem five_pow_mod_two (n : ℕ) : 5 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem neZero_five_pow (k : ℕ) : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-- Modular inverse of `2` in `ZMod (5 ^ n)`. -/
def halfMod5Pow (n : ℕ) : ZMod (5 ^ n) :=
  ((5 ^ n + 1) / 2 : ℕ)

theorem two_mul_halfMod5Pow (n : ℕ) : (2 : ZMod (5 ^ n)) * halfMod5Pow n = 1 := by
  have hodd : 5 ^ n % 2 = 1 := five_pow_mod_two n
  have hnat : 2 * ((5 ^ n + 1) / 2) = 5 ^ n + 1 := by omega
  have hcast : ((2 * ((5 ^ n + 1) / 2) : ℕ) : ZMod (5 ^ n)) =
      ((5 ^ n + 1 : ℕ) : ZMod (5 ^ n)) := congrArg (Nat.cast : ℕ → ZMod (5 ^ n)) hnat
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one] at hcast
  simpa [halfMod5Pow] using hcast

theorem halfMod5Pow_sub_sq (n : ℕ) :
    halfMod5Pow n - (halfMod5Pow n) ^ 2 = (halfMod5Pow n) ^ 2 := by
  have h1 : (2 : ZMod (5 ^ n)) * halfMod5Pow n = 1 := two_mul_halfMod5Pow n
  calc
    halfMod5Pow n - (halfMod5Pow n) ^ 2
        = 1 * halfMod5Pow n - (halfMod5Pow n) ^ 2 := by rw [one_mul]
    _ = ((2 : ZMod (5 ^ n)) * halfMod5Pow n) * halfMod5Pow n - (halfMod5Pow n) ^ 2 := by rw [h1]
    _ = (halfMod5Pow n) ^ 2 := by ring

/-- Canonical projection `ZMod (5 ^ n) →+* ZMod (5 ^ k)` for `k ≤ n`. -/
def projMod5Pow (n k : ℕ) (h : k ≤ n) : ZMod (5 ^ n) →+* ZMod (5 ^ k) :=
  ZMod.castHom (pow_dvd_pow 5 h) (ZMod (5 ^ k))

theorem projMod5Pow_halfMod5Pow (n k : ℕ) (h : k ≤ n) :
    projMod5Pow n k h (halfMod5Pow n) = halfMod5Pow k := by
  let φ := projMod5Pow n k h
  have hmul : φ (2 * halfMod5Pow n) = φ 1 := congrArg φ (two_mul_halfMod5Pow n)
  rw [map_mul, map_ofNat, map_one] at hmul
  calc
    φ (halfMod5Pow n) = (halfMod5Pow k * 2) * φ (halfMod5Pow n) := by
      rw [mul_comm (halfMod5Pow k) 2, two_mul_halfMod5Pow, one_mul]
    _ = halfMod5Pow k * (2 * φ (halfMod5Pow n)) := mul_assoc _ _ _
    _ = halfMod5Pow k := by rw [hmul, mul_one]

theorem projMod5Pow_comp {n k₁ k₂ : ℕ} (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ ≤ n) (z : ZMod (5 ^ n)) :
    ZMod.castHom (pow_dvd_pow 5 hk₂₁) (ZMod (5 ^ k₂)) (projMod5Pow n k₁ hk₁ z) =
      projMod5Pow n k₂ (le_trans hk₂₁ hk₁) z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  simp only [projMod5Pow, map_natCast]

/-- Forward `5x + 1` Syracuse offset map `F(a₁..a_n) = ∑_{i=1}^n 5^(i-1) * h^(a₁+..+a_i)`. -/
def syracIterOffsetP5 {R : Type*} [CommRing R] (h : R) : List ℕ → R
  | [] => 0
  | a :: l => h ^ a * (1 + 5 * syracIterOffsetP5 h l)

theorem syracIterOffsetP5_cons {R : Type*} [CommRing R] (h : R) (a : ℕ) (l : List ℕ) :
    syracIterOffsetP5 h (a :: l) = h ^ a * (1 + 5 * syracIterOffsetP5 h l) := rfl

theorem map_syracIterOffsetP5 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h : R)
    (l : List ℕ) : f (syracIterOffsetP5 h l) = syracIterOffsetP5 (f h) l := by
  induction l with
  | nil => simp [syracIterOffsetP5]
  | cons a l ih => simp [syracIterOffsetP5_cons, ih, map_ofNat]

theorem syracIterOffsetP5_append {R : Type*} [CommRing R] (h : R) (l₁ l₂ : List ℕ) :
    syracIterOffsetP5 h (l₁ ++ l₂) =
      syracIterOffsetP5 h l₁ + 5 ^ l₁.length * h ^ l₁.sum * syracIterOffsetP5 h l₂ := by
  induction l₁ with
  | nil => simp [syracIterOffsetP5]
  | cons a l₁ ih =>
    simp only [List.cons_append, syracIterOffsetP5_cons, ih, List.length_cons, List.sum_cons,
      pow_add, pow_succ]
    ring

/-! ## 2. General-`q₀` Geometric Expectations and Twisted `p = 5` Characters -/

theorem hasSum_q0_geom {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) :
    HasSum (fun k : ℕ => (1 - q₀) * q₀ ^ k) 1 := by
  simpa [mul_inv_cancel₀ (sub_ne_zero.mpr hq1.ne')] using (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q₀)

theorem summable_q0_geom_shift {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (c : ℝ) (k : ℕ) :
    Summable (fun r : ℕ => c * ((1 - q₀) * q₀ ^ (r + k))) :=
  ((summable_geometric_of_lt_one hq0 hq1).mul_left (c * (1 - q₀) * q₀ ^ k)).congr fun r => by
    rw [pow_add]; ring

/-- Geometric `Geom(1 - q₀)` expectation `∑_{a ≥ 1} (1 - q₀) * q₀ ^ (a - 1) * g(a)`. -/
def geomExpectQ0 (q₀ : ℝ) (g : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, (((1 - q₀) * q₀ ^ k : ℝ) : ℂ) * g (k + 1)

theorem geomExpectQ0_norm_le_one {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (g : ℕ → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) : ‖geomExpectQ0 q₀ g‖ ≤ 1 := by
  unfold geomExpectQ0
  have hsum := hasSum_q0_geom hq0 hq1
  have hsn : Summable (fun k : ℕ => ‖(((1 - q₀) * q₀ ^ k : ℝ) : ℂ) * g (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum.summable
    have hw : 0 ≤ (1 - q₀) * q₀ ^ k := mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hg _)
  refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
  have hts := hsn.tsum_le_tsum (fun k => by
    have hw : 0 ≤ (1 - q₀) * q₀ ^ k := mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hg _)) hsum.summable
  exact hts.trans_eq hsum.tsum_eq

/-- Iterated `Geom(1 - q₀)^m` expectation over `m`-tuples `List ℕ`. -/
def geomTupleExpectQ0 (q₀ : ℝ) : ℕ → (List ℕ → ℂ) → ℂ
  | 0, G => G []
  | m + 1, G => geomExpectQ0 q₀ (fun a => geomTupleExpectQ0 q₀ m (fun l => G (a :: l)))

theorem geomTupleExpectQ0_congr_len (q₀ : ℝ) (m : ℕ) (G₁ G₂ : List ℕ → ℂ)
    (h : ∀ l, l.length = m → G₁ l = G₂ l) :
    geomTupleExpectQ0 q₀ m G₁ = geomTupleExpectQ0 q₀ m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [geomTupleExpectQ0]
    congr 1; funext a
    exact ih (fun l => G₁ (a :: l)) (fun l => G₂ (a :: l)) (fun l hl => h (a :: l) (by simp [hl]))

theorem geomTupleExpectQ0_mul_left (q₀ : ℝ) (m : ℕ) (c : ℂ) (G : List ℕ → ℂ) :
    geomTupleExpectQ0 q₀ m (fun l => c * G l) = c * geomTupleExpectQ0 q₀ m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpectQ0, geomExpectQ0]
    simp_rw [ih]
    have hfn : (fun k : ℕ => (((1 - q₀) * q₀ ^ k : ℝ) : ℂ) *
        (c * geomTupleExpectQ0 q₀ m (fun l => G ((k + 1) :: l)))) =
        fun k => c * ((((1 - q₀) * q₀ ^ k : ℝ) : ℂ) *
          geomTupleExpectQ0 q₀ m (fun l => G ((k + 1) :: l))) := by
      funext k; ring
    rw [hfn, tsum_mul_left]

theorem geomTupleExpectQ0_norm_le_one {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (m : ℕ) (G : List ℕ → ℂ) (hG : ∀ l, l.length = m → ‖G l‖ ≤ 1) :
    ‖geomTupleExpectQ0 q₀ m G‖ ≤ 1 := by
  induction m generalizing G with
  | zero => exact hG [] rfl
  | succ m ih =>
    simp only [geomTupleExpectQ0]
    exact geomExpectQ0_norm_le_one hq0 hq1 _ fun a => ih _ fun l hl => hG _ (by simp [hl])

/-- Shifted `len`-step `p = 5` Syracuse characteristic function twisted by `exp(i * θ * l.sum)`. -/
def syracTwistedShiftCharP5 (q₀ θ : ℝ) (n t L len : ℕ) (ξ : ZMod (5 ^ n)) : ℂ :=
  geomTupleExpectQ0 q₀ len (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (5 ^ n) (ξ * (5 : ZMod (5 ^ n)) ^ t * (halfMod5Pow n) ^ L *
        syracIterOffsetP5 (halfMod5Pow n) l))

/-- Top-level `m`-step `p = 5` twisted Syracuse characteristic function at scale `5 ^ N`. -/
def syracTwistedCharAtP5 (q₀ θ : ℝ) (N m : ℕ) (ξ : ZMod (5 ^ N)) : ℂ :=
  geomTupleExpectQ0 q₀ m (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (5 ^ N) (ξ * syracIterOffsetP5 (halfMod5Pow N) l))

theorem syracTwistedCharAtP5_eq_shift (q₀ θ : ℝ) (N m : ℕ) (ξ : ZMod (5 ^ N)) :
    syracTwistedCharAtP5 q₀ θ N m ξ = syracTwistedShiftCharP5 q₀ θ N 0 0 m ξ := by
  simp [syracTwistedCharAtP5, syracTwistedShiftCharP5]

theorem norm_syracTwistedShiftCharP5_le_one {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (θ : ℝ) (n t L len : ℕ) (ξ : ZMod (5 ^ n)) :
    ‖syracTwistedShiftCharP5 q₀ θ n t L len ξ‖ ≤ 1 :=
  geomTupleExpectQ0_norm_le_one hq0 hq1 len _ fun _ _ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_stdChar]

/-! ## 3. General-`q₀` Pascal Weights and Pair-Sum Expectations -/

/-- General-`q₀` Pascal pair-sum weight: `(b - 1) * (1 - q₀)^2 * q₀^(b - 2)` for `b ≥ 2`. -/
def pascalWQ0 (q₀ : ℝ) (b : ℕ) : ℝ :=
  if 2 ≤ b then ((b - 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ (b - 2) else 0

theorem pascalWQ0_nonneg {q₀ : ℝ} (hq0 : 0 ≤ q₀) (b : ℕ) : 0 ≤ pascalWQ0 q₀ b := by
  unfold pascalWQ0
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg hq0 _)
  · exact le_rfl

@[simp] theorem pascalWQ0_zero (q₀ : ℝ) : pascalWQ0 q₀ 0 = 0 := by unfold pascalWQ0; norm_num

@[simp] theorem pascalWQ0_one (q₀ : ℝ) : pascalWQ0 q₀ 1 = 0 := by unfold pascalWQ0; norm_num

@[simp] theorem pascalWQ0_three (q₀ : ℝ) : pascalWQ0 q₀ 3 = 2 * (1 - q₀) ^ 2 * q₀ := by
  unfold pascalWQ0; norm_num

theorem hasSum_pascalWQ0 {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) :
    HasSum (pascalWQ0 q₀) 1 := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalWQ0 q₀ i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun k : ℕ => pascalWQ0 q₀ (k + 2)) =
      fun k => (1 - q₀) ^ 2 * (((k + 1 : ℕ) : ℝ) * q₀ ^ k) := by
    ext k; unfold pascalWQ0; rw [ite_eq_left (by omega)]
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]; ring
  rw [hfn]
  have hbase := (hasSum_coe_add_one_mul_pow hq0 hq1).mul_left ((1 - q₀) ^ 2)
  have hne : (1 - q₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq1.ne')
  convert hbase using 1
  field_simp [hne]

private theorem sum_range_coe_add_one_sq_mul_pow_q0 (r : ℝ) (N : ℕ) :
    (1 - r) ^ 3 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) =
      1 + r - ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2) := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r N, pow_succ r (N + 1), pow_succ r (N + 2)]
    ring

theorem hasSum_coe_add_one_sq_mul_pow_q0 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) ((1 + r) / (1 - r) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))]
  have hne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt hr1))
  have h2 := tendsto_nat_pow_mul_pow_zero 2 r hr0 hr1
  have h1 := tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have htA : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N) atTop (nhds 0) := by
    have hs : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N + 2 * ((N : ℝ) ^ 1 * r ^ N) +
        (N : ℝ) ^ 0 * r ^ N) atTop (nhds 0) := by simpa using (h2.add (h1.const_mul 2)).add h0
    exact hs.congr fun N => by push_cast; ring
  have htB : Tendsto (fun N : ℕ => (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1))
      atTop (nhds 0) := by
    have hcomb := (((h2.const_mul 2).add (h1.const_mul 2)).sub h0).mul_const r
    simpa [pow_succ, add_mul, sub_mul, mul_assoc] using
      hcomb.congr (fun N => by simp [pow_succ]; ring)
  have htC : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ (N + 2)) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using (h2.mul_const (r ^ 2)).congr (fun N => by simp [pow_succ]; ring)
  have hnum : Tendsto (fun N : ℕ =>
      (1 + r - ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2)) / (1 - r) ^ 3)
      atTop (nhds ((1 + r) / (1 - r) ^ 3)) := by
    simpa using (((tendsto_const_nhds.sub htA).add htB).sub htC).div_const ((1 - r) ^ 3)
  refine hnum.congr fun N => ?_
  rw [← sum_range_coe_add_one_sq_mul_pow_q0 r N, mul_div_cancel_left₀ _ hne]

/-- Exact mean of `pascalWQ0 q₀`: `2 / (1 - q₀)`. -/
theorem hasSum_mul_pascalWQ0 {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) :
    HasSum (fun b : ℕ => (b : ℝ) * pascalWQ0 q₀ b) (2 / (1 - q₀)) := by
  have hne : 1 - q₀ ≠ 0 := sub_ne_zero.mpr hq1.ne'
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, (i : ℝ) * pascalWQ0 q₀ i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * pascalWQ0 q₀ (k + 2)) =
      fun k => (1 - q₀) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * q₀ ^ k +
        ((k + 1 : ℕ) : ℝ) * q₀ ^ k) := by
    ext k; unfold pascalWQ0; rw [ite_eq_left (by omega)]
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast; ring
  rw [hfn]
  have hsq := hasSum_coe_add_one_sq_mul_pow_q0 hq0 hq1
  have h1 := hasSum_coe_add_one_mul_pow hq0 hq1
  convert (hsq.add h1).mul_left ((1 - q₀) ^ 2) using 1
  field_simp [hne]; ring

/-- Real pair-sum `c = a₁ + a₂` expectation under `Geom(1 - q₀)`. -/
def geomPairExpectQ0 (q₀ : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ s) * g (s + 2)

/-- Iterated i.i.d. pair-sum expectation over `m`-tuples `List ℕ` (`c_j ≥ 2`). -/
def geomPairTupleExpectQ0 (q₀ : ℝ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomPairExpectQ0 q₀ (fun c => geomPairTupleExpectQ0 q₀ m (fun cs => G (c :: cs)))

theorem geomPairExpectQ0_eq_pascal_tsum (q₀ : ℝ) (g : ℕ → ℝ) :
    geomPairExpectQ0 q₀ g = ∑' b : ℕ, pascalWQ0 q₀ b * g b := by
  unfold geomPairExpectQ0
  let f : ℕ → ℝ := fun b => pascalWQ0 q₀ b * g b
  have hshift : (fun s : ℕ => (((s + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ s) * g (s + 2)) =
      fun s => f (s + 2) := by
    ext s
    have h2 : 2 ≤ s + 2 := by omega
    simp only [f, pascalWQ0, h2, ↓reduceIte]
    rw [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega]
  rw [hshift]
  by_cases hsum : Summable (fun s : ℕ => f (s + 2))
  · have hf_sum : HasSum f (∑' s : ℕ, f (s + 2)) := by
      rw [← hasSum_nat_add_iff' 2]
      have h01 : ∑ i ∈ Finset.range 2, f i = 0 := by simp [f, Finset.sum_range_succ]
      rw [h01, sub_zero]
      exact hsum.hasSum
    exact hf_sum.tsum_eq.symm
  · have hnf : ¬ Summable f := fun hf => hsum ((summable_nat_add_iff 2).mpr hf)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnf]

theorem summable_diag_pair_weights_q0 {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (K : ℝ) :
    Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ s) * K) := by
  have hbase := ((hasSum_coe_add_one_mul_pow hq0 hq1).mul_left ((1 - q₀) ^ 2)).summable.mul_right K
  exact hbase.congr fun s => by ring

theorem geomPairExpectQ0_const_one {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) :
    geomPairExpectQ0 q₀ (fun _ => 1) = 1 := by
  rw [geomPairExpectQ0_eq_pascal_tsum]
  simpa [mul_one] using (hasSum_pascalWQ0 hq0 hq1).tsum_eq

theorem geomPairExpectQ0_mul_left (q₀ : ℝ) (c : ℝ) (g : ℕ → ℝ) :
    geomPairExpectQ0 q₀ (fun a => c * g a) = c * geomPairExpectQ0 q₀ g := by
  unfold geomPairExpectQ0
  have h : (fun s : ℕ => (((s + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ s) * (c * g (s + 2))) =
      fun s => c * ((((s + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ s) * g (s + 2)) := by
    funext s; ring
  rw [h, tsum_mul_left]

theorem geomPairExpectQ0_const {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (C : ℝ) :
    geomPairExpectQ0 q₀ (fun _ => C) = C := by
  have h := geomPairExpectQ0_mul_left q₀ C (fun _ => 1)
  simpa [geomPairExpectQ0_const_one hq0 hq1] using h

theorem geomPairExpectQ0_nonneg {q₀ : ℝ} (hq0 : 0 ≤ q₀) (g : ℕ → ℝ)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c) : 0 ≤ geomPairExpectQ0 q₀ g :=
  tsum_nonneg fun s => mul_nonneg (by positivity) (hg (s + 2) (by omega))

private theorem summable_pascalWQ0_mul_of_bd {q₀ C : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    {f : ℕ → ℝ} (hf : ∀ c, 2 ≤ c → 0 ≤ f c ∧ f c ≤ C) :
    Summable (fun b : ℕ => pascalWQ0 q₀ b * f b) :=
  Summable.of_nonneg_of_le
    (fun b => by by_cases hb : 2 ≤ b <;> [exact mul_nonneg (pascalWQ0_nonneg hq0 b) (hf b hb).1; simp [pascalWQ0, hb]])
    (fun b => by by_cases hb : 2 ≤ b <;> [exact mul_le_mul_of_nonneg_left (hf b hb).2 (pascalWQ0_nonneg hq0 b); simp [pascalWQ0, hb]])
    ((hasSum_pascalWQ0 hq0 hq1).summable.mul_right C)

theorem geomPairExpectQ0_le_const {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (C : ℝ)
    (g : ℕ → ℝ) (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) : geomPairExpectQ0 q₀ g ≤ C := by
  rw [geomPairExpectQ0_eq_pascal_tsum]
  refine ((summable_pascalWQ0_mul_of_bd hq0 hq1 hg).tsum_le_tsum (fun b => by
    by_cases hb : 2 ≤ b
    · exact mul_le_mul_of_nonneg_left (hg b hb).2 (pascalWQ0_nonneg hq0 b)
    · simp [pascalWQ0, hb]) ((hasSum_pascalWQ0 hq0 hq1).summable.mul_right C)).trans_eq
    (by rw [tsum_mul_right, (hasSum_pascalWQ0 hq0 hq1).tsum_eq, one_mul])

theorem geomPairExpectQ0_mono_of_bd {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (C : ℝ)
    {f g : ℕ → ℝ} (hf0 : ∀ c, 2 ≤ c → 0 ≤ f c) (hfg : ∀ c, 2 ≤ c → f c ≤ g c)
    (hgC : ∀ c, 2 ≤ c → g c ≤ C) :
    geomPairExpectQ0 q₀ f ≤ geomPairExpectQ0 q₀ g := by
  have hsf := summable_pascalWQ0_mul_of_bd hq0 hq1 (C := C) fun c hc => ⟨hf0 c hc, (hfg c hc).trans (hgC c hc)⟩
  have hsg := summable_pascalWQ0_mul_of_bd hq0 hq1 (C := C) fun c hc => ⟨(hf0 c hc).trans (hfg c hc), hgC c hc⟩
  rw [geomPairExpectQ0_eq_pascal_tsum, geomPairExpectQ0_eq_pascal_tsum]
  exact hsf.tsum_le_tsum (fun b => by
    by_cases hb : 2 ≤ b
    · exact mul_le_mul_of_nonneg_left (hfg b hb) (pascalWQ0_nonneg hq0 b)
    · simp [pascalWQ0, hb]) hsg

theorem geomPairExpectQ0_add_of_bd {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (C : ℝ)
    {f g : ℕ → ℝ} (hf : ∀ c, 2 ≤ c → 0 ≤ f c ∧ f c ≤ C)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) :
    geomPairExpectQ0 q₀ (fun c => f c + g c) = geomPairExpectQ0 q₀ f + geomPairExpectQ0 q₀ g := by
  have hsf := summable_pascalWQ0_mul_of_bd hq0 hq1 hf
  have hsg := summable_pascalWQ0_mul_of_bd hq0 hq1 hg
  rw [geomPairExpectQ0_eq_pascal_tsum, geomPairExpectQ0_eq_pascal_tsum, geomPairExpectQ0_eq_pascal_tsum]
  exact (tsum_congr fun b => mul_add (pascalWQ0 q₀ b) (f b) (g b)).trans (hsf.tsum_add hsg)

theorem geomPairTupleExpectQ0_congr_len (q₀ : ℝ) (m : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs = G₂ cs) :
    geomPairTupleExpectQ0 q₀ m G₁ = geomPairTupleExpectQ0 q₀ m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hc => by simp at hc
  | succ m ih =>
    simp only [geomPairTupleExpectQ0, geomPairExpectQ0]
    congr 1; funext s; congr 1
    exact ih (fun cs => G₁ ((s + 2) :: cs)) (fun cs => G₂ ((s + 2) :: cs)) fun cs hlen h2 =>
      h ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpectQ0_const {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (m : ℕ) (C : ℝ) :
    geomPairTupleExpectQ0 q₀ m (fun _ => C) = C := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [geomPairTupleExpectQ0, ih]; exact geomPairExpectQ0_const hq0 hq1 C

theorem geomPairTupleExpectQ0_mul_const (q₀ : ℝ) (m : ℕ) (a : ℝ) (G : List ℕ → ℝ) :
    geomPairTupleExpectQ0 q₀ m (fun cs => a * G cs) = a * geomPairTupleExpectQ0 q₀ m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpectQ0]
    have hr : (fun c => geomPairTupleExpectQ0 q₀ m (fun cs => a * G (c :: cs))) =
        fun c => a * geomPairTupleExpectQ0 q₀ m (fun cs => G (c :: cs)) := by
      funext c; exact ih (fun cs => G (c :: cs))
    rw [hr, geomPairExpectQ0_mul_left]

private theorem mem_cons_ge2 {c : ℕ} {cs : List ℕ} (hc : 2 ≤ c) (hcs : ∀ x ∈ cs, 2 ≤ x) :
    ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (hcs x)

theorem geomPairTupleExpectQ0_nonneg {q₀ : ℝ} (hq0 : 0 ≤ q₀) {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs) : 0 ≤ geomPairTupleExpectQ0 q₀ m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl (fun _ hc => by simp at hc)
  | succ m ih =>
    exact geomPairExpectQ0_nonneg hq0 _ fun c hc =>
      ih fun cs hl h2 => hG (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2)

theorem geomPairTupleExpectQ0_le_const {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (m : ℕ) (C : ℝ) (G : List ℕ → ℝ)
    (hG : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs ∧ G cs ≤ C) :
    geomPairTupleExpectQ0 q₀ m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl (fun _ hc => by simp at hc)).2
  | succ m ih =>
    exact geomPairExpectQ0_le_const hq0 hq1 C _ fun c hc =>
      ⟨geomPairTupleExpectQ0_nonneg hq0 fun cs hl h2 => (hG (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2)).1,
        ih _ fun cs hl h2 => hG (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2)⟩

theorem geomPairTupleExpectQ0_mono_of_bd {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (m : ℕ) (C : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs)
    (h12 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs ≤ G₂ cs)
    (h2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₂ cs ≤ C) :
    geomPairTupleExpectQ0 q₀ m G₁ ≤ geomPairTupleExpectQ0 q₀ m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h12 [] rfl fun _ hc => by simp at hc
  | succ m ih =>
    refine geomPairExpectQ0_mono_of_bd hq0 hq1 C
      (fun c hc => geomPairTupleExpectQ0_nonneg hq0 fun cs hl h2c => h1 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c))
      (fun c hc => ih _ _ (fun cs hl h2c => h1 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c))
        (fun cs hl h2c => h12 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c))
        (fun cs hl h2c => h2 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)))
      (fun c hc => geomPairTupleExpectQ0_le_const hq0 hq1 m C _ fun cs hl h2c =>
        ⟨(h1 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)).trans (h12 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)),
         h2 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)⟩)

theorem geomPairTupleExpectQ0_add_of_bd {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (m : ℕ) (C : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs ∧ G₁ cs ≤ C)
    (h2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₂ cs ∧ G₂ cs ≤ C) :
    geomPairTupleExpectQ0 q₀ m (fun cs => G₁ cs + G₂ cs) =
      geomPairTupleExpectQ0 q₀ m G₁ + geomPairTupleExpectQ0 q₀ m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    have heq_s : geomPairExpectQ0 q₀
        (fun c => geomPairTupleExpectQ0 q₀ m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
        geomPairExpectQ0 q₀ (fun c => geomPairTupleExpectQ0 q₀ m (fun cs => G₁ (c :: cs)) +
          geomPairTupleExpectQ0 q₀ m (fun cs => G₂ (c :: cs))) := by
      unfold geomPairExpectQ0; congr 1; funext s; congr 1
      exact ih _ _ (fun cs hl h2c => h1 ((s + 2) :: cs) (by simp [hl]) (mem_cons_ge2 (by omega) h2c))
        (fun cs hl h2c => h2 ((s + 2) :: cs) (by simp [hl]) (mem_cons_ge2 (by omega) h2c))
    rw [geomPairTupleExpectQ0, heq_s]
    exact geomPairExpectQ0_add_of_bd hq0 hq1 C
      (fun c hc => ⟨geomPairTupleExpectQ0_nonneg hq0 fun cs hl h2c => (h1 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)).1,
        geomPairTupleExpectQ0_le_const hq0 hq1 m C _ fun cs hl h2c => h1 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)⟩)
      (fun c hc => ⟨geomPairTupleExpectQ0_nonneg hq0 fun cs hl h2c => (h2 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)).1,
        geomPairTupleExpectQ0_le_const hq0 hq1 m C _ fun cs hl h2c => h2 (c :: cs) (by simp [hl]) (mem_cons_ge2 hc h2c)⟩)

/-! ## 4. Prefix Stopping and MGF Identities -/

/-- General-`q₀` prefix stopping inequality for pair-sum expectations. -/
theorem geomPairTupleExpectQ0_prefix_stopping_le {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (m : ℕ) (stop : List ℕ → Bool) (P : List ℕ → Prop)
    (huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false)
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ pref, pref.length ≤ m → (∀ c ∈ pref, 2 ≤ c) → stop pref = true →
      geomPairTupleExpectQ0 q₀ (m - pref.length) (fun rem => if P (pref ++ rem) then 1 else 0) ≤ p) :
    geomPairTupleExpectQ0 q₀ m
      (fun cs => if P cs ∧ ∃ j ≤ m, stop (cs.take j) = true then 1 else 0) ≤ p := by
  induction m generalizing stop P with
  | zero =>
    by_cases h0 : stop [] = true
    · have hbase := hp [] le_rfl (fun _ hc => by simp at hc) h0
      simp only [List.nil_append] at hbase
      simpa [geomPairTupleExpectQ0, h0] using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp [geomPairTupleExpectQ0, hf, hp0]
  | succ m ih =>
    by_cases h0 : stop [] = true
    · have hcongr : geomPairTupleExpectQ0 q₀ (m + 1)
          (fun cs => if P cs ∧ ∃ j ≤ m + 1, stop (cs.take j) = true then 1 else 0) =
          geomPairTupleExpectQ0 q₀ (m + 1) (fun cs => if P ([] ++ cs) then 1 else 0) := by
        refine geomPairTupleExpectQ0_congr_len q₀ (m + 1) _ _ fun cs _ _ => ?_
        have hex : ∃ j ≤ m + 1, stop (cs.take j) = true := ⟨0, Nat.zero_le _, by simp [h0]⟩
        simp [hex]
      rw [hcongr]
      simpa using hp [] (Nat.zero_le _) (fun _ hc => by simp at hc) h0
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp only [geomPairTupleExpectQ0]
      have hpt : ∀ c, 2 ≤ c →
          geomPairTupleExpectQ0 q₀ m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) ≤ p := by
        intro c hc
        let stop' : List ℕ → Bool := fun l => stop (c :: l)
        let P' : List ℕ → Prop := fun l => P (c :: l)
        have huniq' : ∀ a b, stop' a = true → b ≠ [] → stop' (a ++ b) = false :=
          fun a b ha hb => huniq (c :: a) b ha hb
        have hp' : ∀ pref, pref.length ≤ m → (∀ x ∈ pref, 2 ≤ x) → stop' pref = true →
            geomPairTupleExpectQ0 q₀ (m - pref.length) (fun rem => if P' (pref ++ rem) then 1 else 0) ≤ p := by
          intro pref hlen h2pref hst
          have hbig := hp (c :: pref) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2pref x hm]) hst
          simpa [P', List.length_cons, Nat.succ_sub_succ] using hbig
        have hih := ih stop' P' huniq' hp'
        have hcongr : geomPairTupleExpectQ0 q₀ m (fun rem =>
              if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) =
            geomPairTupleExpectQ0 q₀ m (fun rem =>
              if P' rem ∧ ∃ j ≤ m, stop' (rem.take j) = true then (1 : ℝ) else 0) := by
          refine geomPairTupleExpectQ0_congr_len q₀ m _ _ fun rem _ _ => ?_
          have heq_ex : (∃ j ≤ m + 1, stop ((c :: rem).take j) = true) ↔
              ∃ j ≤ m, stop' (rem.take j) = true := by
            constructor
            · rintro ⟨j, hj, hst⟩
              cases j with
              | zero => simp [hf] at hst
              | succ j' => exact ⟨j', by omega, by simpa [stop', List.take_succ_cons] using hst⟩
            · rintro ⟨j', hj', hst⟩
              exact ⟨j' + 1, by omega, by simpa [stop', List.take_succ_cons] using hst⟩
          simp only [P', heq_ex]
        rw [hcongr]
        exact hih
      have hmono := geomPairExpectQ0_mono_of_bd hq0 hq1 (max 1 p)
        (fun c _ => geomPairTupleExpectQ0_nonneg hq0 fun _ _ _ => by split_ifs <;> norm_num)
        hpt (fun _ _ => le_max_right 1 p)
      exact hmono.trans_eq (geomPairExpectQ0_const hq0 hq1 p)

/-- Closed-form MGF of `pascalWQ0 q₀`: `((1 - q₀) * t / (1 - q₀ * t)) ^ 2` for `q₀ * t < 1`. -/
theorem pascalWQ0_mgf_eq {q₀ t : ℝ} (hq0 : 0 ≤ q₀) (ht0 : 0 < t) (hqt : q₀ * t < 1) :
    HasSum (fun b : ℕ => pascalWQ0 q₀ b * t ^ b) (((1 - q₀) * t / (1 - q₀ * t)) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalWQ0 q₀ i * t ^ i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun s : ℕ => pascalWQ0 q₀ (s + 2) * t ^ (s + 2)) =
      fun s => ((1 - q₀) * t) ^ 2 * (((s + 1 : ℕ) : ℝ) * (q₀ * t) ^ s) := by
    ext s; unfold pascalWQ0; rw [ite_eq_left (by omega)]
    rw [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega, mul_pow, pow_add]; ring
  rw [hfn]
  have hbase := (hasSum_coe_add_one_mul_pow (mul_nonneg hq0 ht0.le) hqt).mul_left (((1 - q₀) * t) ^ 2)
  have hne : 1 - q₀ * t ≠ 0 := sub_ne_zero.mpr hqt.ne'
  convert hbase using 1
  field_simp [hne]

theorem geomPairTupleExpectQ0_exp_mul {q₀ t : ℝ} (hq0 : 0 ≤ q₀) (ht0 : 0 < t) (hqt : q₀ * t < 1)
    (m : ℕ) : geomPairTupleExpectQ0 q₀ m (fun cs => t ^ cs.sum) =
      (((1 - q₀) * t / (1 - q₀ * t)) ^ 2) ^ m := by
  induction m with
  | zero => simp [geomPairTupleExpectQ0]
  | succ m ih =>
    simp only [geomPairTupleExpectQ0]
    have hcon : (fun c : ℕ => geomPairTupleExpectQ0 q₀ m (fun cs => t ^ (c :: cs).sum)) =
        fun c => (((1 - q₀) * t / (1 - q₀ * t)) ^ 2) ^ m * t ^ c := by
      funext c
      have hpow : (fun cs : List ℕ => t ^ (c :: cs).sum) = fun cs => t ^ c * t ^ cs.sum := by
        ext cs; rw [List.sum_cons, pow_add]
      rw [hpow, geomPairTupleExpectQ0_mul_const, ih, mul_comm]
    rw [hcon, geomPairExpectQ0_mul_left, geomPairExpectQ0_eq_pascal_tsum,
      (pascalWQ0_mgf_eq hq0 ht0 hqt).tsum_eq, pow_succ]
    ring

theorem geomPairExpectQ0_jump_gt_le {q₀ t : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (ht1 : 1 < t) (hqt : q₀ * t < 1) (J : ℕ) :
    geomPairExpectQ0 q₀ (fun c => if J < c then (1 : ℝ) else 0) ≤
      (((1 - q₀) * t / (1 - q₀ * t)) ^ 2) * (t⁻¹) ^ J := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have hsum_mgf := pascalWQ0_mgf_eq hq0 ht0 hqt
  have hsum_ind : Summable (fun b : ℕ => pascalWQ0 q₀ b * if J < b then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (pascalWQ0_nonneg hq0 b) (by split_ifs <;> norm_num))
      (fun b => mul_le_of_le_one_right (pascalWQ0_nonneg hq0 b) (by split_ifs <;> norm_num))
      (hasSum_pascalWQ0 hq0 hq1).summable
  have hpt : ∀ b : ℕ, pascalWQ0 q₀ b * (if J < b then (1 : ℝ) else 0) ≤
      (t⁻¹) ^ J * (pascalWQ0 q₀ b * t ^ b) := by
    intro b
    split_ifs with hb
    · rw [mul_one]
      have hpow : t ^ J ≤ t ^ b := pow_le_pow_right₀ ht1.le hb.le
      have h1 : (1 : ℝ) ≤ (t⁻¹) ^ J * t ^ b := by
        rw [inv_pow]
        calc (1 : ℝ) = (t ^ J)⁻¹ * t ^ J := (inv_mul_cancel₀ (pow_pos ht0 J).ne').symm
          _ ≤ (t ^ J)⁻¹ * t ^ b := mul_le_mul_of_nonneg_left hpow (by positivity)
      calc pascalWQ0 q₀ b = 1 * pascalWQ0 q₀ b := (one_mul _).symm
        _ ≤ ((t⁻¹) ^ J * t ^ b) * pascalWQ0 q₀ b :=
            mul_le_mul_of_nonneg_right h1 (pascalWQ0_nonneg hq0 b)
        _ = (t⁻¹) ^ J * (pascalWQ0 q₀ b * t ^ b) := by ring
    · rw [mul_zero]; exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ht0.le) J)
        (mul_nonneg (pascalWQ0_nonneg hq0 b) (pow_nonneg ht0.le b))
  rw [geomPairExpectQ0_eq_pascal_tsum]
  have hres := hsum_ind.tsum_le_tsum hpt (hsum_mgf.summable.mul_left ((t⁻¹) ^ J))
  rw [tsum_mul_left, hsum_mgf.tsum_eq] at hres
  exact hres.trans_eq (mul_comm _ _)

/-! ## 5. Stage Division Recurrence (`stageKDiv`) -/

/-- General stage-remaining-length recurrence with step ratio `num / den`. -/
def stageKDiv (num den N : ℕ) : ℕ → ℕ
  | 0 => N
  | s + 1 => stageKDiv num den N s - 2 * ((num * stageKDiv num den N s) / den)

def stageMDiv (num den N s : ℕ) : ℕ := (num * stageKDiv num den N s) / den

def stageTDiv (num den N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageTDiv num den N s + 2 * stageMDiv num den N s

def stageSumMDiv (num den N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageSumMDiv num den N s + stageMDiv num den N s

theorem stageTDiv_eq_two_mul_stageSumMDiv (num den N s : ℕ) :
    stageTDiv num den N s = 2 * stageSumMDiv num den N s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [stageTDiv, stageSumMDiv]; omega

theorem stageTDiv_add_stageKDiv (num den N s : ℕ) (h2 : 2 * num ≤ den) :
    stageTDiv num den N s + stageKDiv num den N s = N := by
  induction s with
  | zero => simp [stageTDiv, stageKDiv]
  | succ s ih =>
    simp only [stageTDiv, stageKDiv, stageMDiv]
    have hle : 2 * ((num * stageKDiv num den N s) / den) ≤ stageKDiv num den N s := by
      have hdm : den * ((num * stageKDiv num den N s) / den) ≤ num * stageKDiv num den N s :=
        Nat.mul_div_le _ _
      have hmul : 2 * num * ((num * stageKDiv num den N s) / den) ≤
          den * ((num * stageKDiv num den N s) / den) := Nat.mul_le_mul_right _ h2
      by_cases hnum : num = 0
      · subst hnum; simp
      · have hpos : 0 < num := Nat.pos_of_ne_zero hnum
        exact Nat.le_of_mul_le_mul_left (by linarith) hpos
    omega

theorem N_le_hundred_pow_mul_stageKDiv_99_200 (N s : ℕ) :
    N ≤ 100 ^ s * stageKDiv 99 200 N s := by
  induction s with
  | zero => simp [stageKDiv]
  | succ s ih =>
    have hstep : stageKDiv 99 200 N s ≤ 100 * stageKDiv 99 200 N (s + 1) := by
      simp only [stageKDiv]; omega
    calc N ≤ 100 ^ s * stageKDiv 99 200 N s := ih
      _ ≤ 100 ^ s * (100 * stageKDiv 99 200 N (s + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 100 ^ (s + 1) * stageKDiv 99 200 N (s + 1) := by rw [pow_succ]; ring

/-! ## 6. Concrete Non-Vacuity Witness for `p5_twin` inside `[163/256, 327/512]` -/

/-- Exact rational-bracket IVT witness proving the twin root `a_*` of
    `2 ^ a - 1 = 5 ^ (a - 1)` lies in `(0, 1)` with `2 ^ (-a_*) ∈ [163/256, 327/512]`. -/
theorem tao_twisted_proposition_1_17_p5_twin_interval_nonvacuity_witness :
    ∃ a_star : ℝ, 0 < a_star ∧ a_star < 1 ∧
      (2 : ℝ) ^ a_star - 1 = (5 : ℝ) ^ (a_star - 1) ∧
      163 / 256 ≤ (2 : ℝ) ^ (-a_star) ∧ (2 : ℝ) ^ (-a_star) ≤ 327 / 512 := by
  let aLo : ℝ := 13 / 20
  let aHi : ℝ := 28 / 43
  let r1 : ℝ := 3923 / 2500
  let r2 : ℝ := 223 / 142
  let f : ℝ → ℝ := fun a => (2 : ℝ) ^ a - 1 - (5 : ℝ) ^ (a - 1)
  have hcont : ContinuousOn f (Set.Icc aLo aHi) := by
    have h2 : Continuous fun a : ℝ => (2 : ℝ) ^ a :=
      Real.continuous_const_rpow (by norm_num)
    have h5 : Continuous fun a : ℝ => (5 : ℝ) ^ (a - 1) :=
      (Real.continuous_const_rpow (by norm_num)).comp (continuous_id.sub continuous_const)
    exact ((h2.sub continuous_const).sub h5).continuousOn
  have h2lo_lt : (2 : ℝ) ^ aLo < r1 := lt_of_pow_lt_pow_left₀ 20 (by dsimp [r1]; norm_num) (by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ aLo) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show aLo * ((20 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) by dsimp [aLo]; norm_num, Real.rpow_natCast]
    dsimp [r1]; norm_num)
  have hr1_lt_5lo : r1 - 1 < (5 : ℝ) ^ (aLo - 1) := lt_of_pow_lt_pow_left₀ 20 (Real.rpow_pos_of_pos (by norm_num) _).le (by
    rw [← Real.rpow_natCast ((5 : ℝ) ^ (aLo - 1)) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
      show (aLo - 1) * ((20 : ℕ) : ℝ) = -((7 : ℕ) : ℝ) by dsimp [aLo]; norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_natCast]
    dsimp [r1]; norm_num)
  have h2hi_gt : r2 < (2 : ℝ) ^ aHi := lt_of_pow_lt_pow_left₀ 43 (Real.rpow_pos_of_pos (by norm_num) _).le (by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ aHi) 43, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show aHi * ((43 : ℕ) : ℝ) = ((28 : ℕ) : ℝ) by dsimp [aHi]; norm_num, Real.rpow_natCast]
    dsimp [r2]; norm_num)
  have h5hi_lt : (5 : ℝ) ^ (aHi - 1) < r2 - 1 := lt_of_pow_lt_pow_left₀ 43 (by dsimp [r2]; norm_num) (by
    rw [← Real.rpow_natCast ((5 : ℝ) ^ (aHi - 1)) 43, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
      show (aHi - 1) * ((43 : ℕ) : ℝ) = -((15 : ℕ) : ℝ) by dsimp [aHi]; norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_natCast]
    dsimp [r2]; norm_num)
  have hmem : (0 : ℝ) ∈ Set.Icc (f aLo) (f aHi) := ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  obtain ⟨a_star, ⟨ha_lo, ha_hi⟩, hfa⟩ := intermediate_value_Icc (by dsimp [aLo, aHi]; norm_num) hcont hmem
  have h2lo_ge : (512 / 327 : ℝ) ≤ (2 : ℝ) ^ aLo := le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (Real.rpow_nonneg (by norm_num) _) (by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ aLo) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show aLo * ((20 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) by dsimp [aLo]; norm_num, Real.rpow_natCast]; norm_num)
  have h2hi_le : (2 : ℝ) ^ aHi ≤ (256 / 163 : ℝ) := le_of_pow_le_pow_left₀ (by decide : 43 ≠ 0) (by norm_num) (by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ aHi) 43, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show aHi * ((43 : ℕ) : ℝ) = ((28 : ℕ) : ℝ) by dsimp [aHi]; norm_num, Real.rpow_natCast]; norm_num)
  have h2a_lo : (512 / 327 : ℝ) ≤ (2 : ℝ) ^ a_star :=
    h2lo_ge.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha_lo)
  have h2a_hi : (2 : ℝ) ^ a_star ≤ (256 / 163 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha_hi).trans h2hi_le
  have hq_lo : 163 / 256 ≤ (2 : ℝ) ^ (-a_star) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [one_div] using inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h2a_hi
  have hq_hi : (2 : ℝ) ^ (-a_star) ≤ 327 / 512 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 512 / 327) h2a_lo
  refine ⟨a_star, by dsimp [aLo] at ha_lo; linarith, by dsimp [aHi] at ha_hi; linarith, ?_, hq_lo, hq_hi⟩
  dsimp [f] at hfa
  linarith

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5PascalAndPairCore.lean | Approved | 2026-12-28 -/
