/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base

/-!
# Symmetric Triangular Fejer Kernel, Non-Negative DFT, & Discrepancy Bounds (`SB #708` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; reusing
`CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base` (`SB #678` Base) and
`CollatzAnalytic.KrasikovConductorFourierCocycleBase` (`SB #674`) cleanly without duplicating
helpers or importing legacy `#613`/`#614`/`#689`/`#686` hubs):

1. **Boxcar kernel & symmetric triangular Fejer kernel on `ZMod N` (`1 ≤ J`, `2 * J - 1 ≤ N`):**
   - Defines `cycDist`, `boxcarKernel`, and the autocorrelation kernel
     `fejerKernel N J := (B_J * B_J^{rev})`.
   - Proves unconditionally: `0 ≤ fejerKernel`, symmetry `fejerKernel (-m) = fejerKernel m`,
     explicit triangular formula `fejerKernel N J m = max 0 (J - cycDist N m) / J ^ 2`,
     unit mass `∑ m, fejerKernel N J m = 1`, exact `L²` norm
     `∑ m, (fejerKernel N J m) ^ 2 = (2 * J ^ 2 + 1) / (3 * J ^ 3)`, and exact non-negative DFT
     `probAddFT N (fejerKernelC N J) r = (‖probAddFT N (boxcarKernelC N J) r‖ ^ 2 : ℂ)` with
     value `1` at `r = 0`.
2. **Mean-normalised DFT, Parseval, causal-to-symmetric shift, & discrepancy lower bounds:**
   - Reuses `#674`'s `addDFT` and `#678`'s `probAddFT`, `addConv`, `parseval_probAddFT`,
     `fourier_inversion_probAddFT`, and `probAddFT_addConv` to prove the exact Parseval identity
     `∑ r, ‖addDFT N f r‖ ^ 2 = N⁻¹ * ∑ n, ‖f n‖ ^ 2`, convolution theorem
     `addDFT N (addConv N k f) r = probAddFT N k r * addDFT N f r`, and exact
     causal-to-symmetric shift identity for `fejerKernelCausal`.
   - Proves the exact Fejer-discrepancy lower bound
     `(1 - fejerDiscrepancy N f J) * zmodMean N f ≤ realConv N (fejerKernel N J) f c`,
     the Cauchy-Schwarz bound `fejerDiscrepancy ≤ fejerDiscrepancyCS`, the Parseval formula
     `∑_{r ≠ 0} (fejerHat N J r) ^ 2 = N * (2 * J ^ 2 + 1) / (3 * J ^ 3) - 1`, and the exact
     geometric Wiener lower bound
     `(1 - geomWienerRatio N f q) * zmodMean N f ≤ realConv N (geomKernel N q) f c`.
3. **Certified exact rational checks matching Wave L28's stdlib `Fraction` oracle:**
   - `certified_fejer_rational_checks` for `(N, J) ∈ {(9, 2), (9, 3), (9, 4), (25, 2), (25, 3)}`.
-/

namespace CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic.KrasikovConductorFourierCocycleBase
open CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base

/-! ## 1. Cyclic Distance, Boxcar Kernel, & Symmetric Triangular Fejer Kernel -/

/-- Cyclic distance `min(m.val, N - m.val)` to `0` on `ZMod N`. -/
def cycDist (N : ℕ) (m : ZMod N) : ℕ :=
  min m.val (N - m.val)

/-- Real-valued cyclic mean `μ(f) = N⁻¹ * ∑ n : ZMod N, f n`. -/
def zmodMean (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : ZMod N, f n

/-- Real-valued cyclic convolution `(k * f)(c) = ∑ m : ZMod N, k m * f (c - m)`. -/
def realConv (N : ℕ) [NeZero N] (k f : ZMod N → ℝ) (c : ZMod N) : ℝ :=
  ∑ m : ZMod N, k m * f (c - m)

/-- Reversed real kernel `k^{rev}(m) = k(-m)`. -/
def revKernel (N : ℕ) (k : ZMod N → ℝ) (m : ZMod N) : ℝ :=
  k (-m)

/-- Normalised boxcar kernel `B_J(m) = 1 / J` for `0 ≤ m.val < J`, else `0`. -/
def boxcarKernel (N J : ℕ) (m : ZMod N) : ℝ :=
  if m.val < J then (J : ℝ)⁻¹ else 0

/-- Symmetric triangular Fejer kernel `K_J := B_J * B_J^{rev}` on `ZMod N`. -/
def fejerKernel (N J : ℕ) [NeZero N] (m : ZMod N) : ℝ :=
  realConv N (boxcarKernel N J) (revKernel N (boxcarKernel N J)) m

/-- Causal Fejer weight `K_J^{causal}(j) = min(j + 1, 2J - 1 - j) / J ^ 2` for `j < 2J - 1`. -/
def fejerKernelCausal (J j : ℕ) : ℝ :=
  ((min (j + 1) (2 * J - 1 - j) : ℕ) : ℝ) / (J : ℝ) ^ 2

/-- Non-negative Fejer DFT coefficient `K̂_J(r) = ‖B̂_J(r)‖ ^ 2`. -/
def fejerHat (N J : ℕ) [NeZero N] (r : ZMod N) : ℝ :=
  ‖probAddFT N (fun m => (boxcarKernel N J m : ℂ)) r‖ ^ 2

/-- Mean-normalised DFT of a real signal `f : ZMod N → ℝ`, reusing `#674`'s `addDFT`. -/
def realAddDFT (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (r : ZMod N) : ℂ :=
  addDFT N (fun n => (f n : ℂ)) r

/-- Symmetric Fejer discrepancy `D(f, J) := μ(f)⁻¹ * ∑_{r ≠ 0} ‖f̂(r)‖ * K̂_J(r)`. -/
def fejerDiscrepancy (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (J : ℕ) : ℝ :=
  (zmodMean N f)⁻¹ * ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖realAddDFT N f r‖ * fejerHat N J r

/-- Cauchy-Schwarz upper bound `D^{(2)}(f, J)` on `fejerDiscrepancy`. -/
def fejerDiscrepancyCS (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (J : ℕ) : ℝ :=
  (zmodMean N f)⁻¹ *
    Real.sqrt (∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖realAddDFT N f r‖ ^ 2) *
    Real.sqrt (∑ r ∈ Finset.univ.erase (0 : ZMod N), (fejerHat N J r) ^ 2)

/-- Periodic normalised geometric kernel `g(m) = (1 - q) * q^{m.val} / (1 - q^N)` on `ZMod N`. -/
def geomKernel (N : ℕ) (q : ℝ) (m : ZMod N) : ℝ :=
  (1 - q) * q ^ m.val / (1 - q ^ N)

/-- Geometric-convolution Wiener ratio `W(f, q)`. -/
def geomWienerRatio (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (q : ℝ) : ℝ :=
  ((1 - q) / zmodMean N f) *
    ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖realAddDFT N f r‖ / ‖1 - (q : ℂ) * addCharNeg N r‖

lemma cycDist_neg {N : ℕ} [NeZero N] (m : ZMod N) : cycDist N (-m) = cycDist N m := by
  by_cases hm : m = 0
  · subst hm; simp [cycDist]
  · have hlt : m.val < N := ZMod.val_lt m
    have hval : (-m).val = N - m.val := by
      rw [ZMod.neg_val, ite_eq_right hm]
    unfold cycDist
    rw [hval, Nat.sub_sub_self hlt.le, min_comm]

lemma cycDist_natCast_of_le {N k : ℕ} (hk : 2 * k ≤ N) : cycDist N (k : ZMod N) = k := by
  by_cases h0 : k = 0
  · subst h0; simp [cycDist]
  · unfold cycDist
    rw [ZMod.val_natCast_of_lt (by omega : k < N)]
    exact min_eq_left (by omega)

lemma boxcarKernel_nonneg (N J : ℕ) (m : ZMod N) : 0 ≤ boxcarKernel N J m := by
  unfold boxcarKernel
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg J)
  · exact le_rfl

lemma boxcarKernel_sum_eq_one {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : J ≤ N) :
    ∑ m : ZMod N, boxcarKernel N J m = 1 := by
  unfold boxcarKernel
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun m : ZMod N => m.val < J).card = J := by
    have heq : (Finset.univ.filter fun m : ZMod N => m.val < J).card = (Finset.range J).card := by
      refine Finset.card_bij (fun m _ => m.val)
        (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
        (fun _ _ _ _ h => ZMod.val_injective N h)
        (fun k hk => ⟨(k : ZMod N),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hJN)]
               exact Finset.mem_range.mp hk⟩,
          ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hJN)⟩)
    simpa [Finset.card_range] using heq
  rw [hcard]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

lemma fejerKernel_nonneg {N J : ℕ} [NeZero N] (m : ZMod N) : 0 ≤ fejerKernel N J m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (boxcarKernel_nonneg N J _) (boxcarKernel_nonneg N J _)

/-- Count of `a : ZMod N` with `a.val < J` and `(a - m).val < J` under `2 * J - 1 ≤ N`. -/
private lemma sub_val_of_lt {N : ℕ} [NeZero N] {a m : ZMod N} (h : a.val < m.val) :
    (a - m).val = N + a.val - m.val := by
  have ha := ZMod.val_lt a; have hm := ZMod.val_lt m
  have : a - m = ((N + a.val - m.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [this, ZMod.val_natCast_of_lt (by omega)]

lemma boxcar_overlap_card {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) (m : ZMod N) :
    (Finset.univ.filter fun a : ZMod N => a.val < J ∧ (a - m).val < J).card = J - cycDist N m := by
  have hm_lt : m.val < N := ZMod.val_lt m
  by_cases h1 : m.val < J
  · rw [show cycDist N m = m.val from min_eq_left (by omega)]
    have heq : (Finset.univ.filter fun a : ZMod N => a.val < J ∧ (a - m).val < J).card =
        (Finset.Ico m.val J).card :=
      Finset.card_bij (fun a _ => a.val)
        (fun a ha => by
          rcases (Finset.mem_filter.mp ha).2 with ⟨haJ, hamJ⟩
          refine Finset.mem_Ico.mpr ⟨?_, haJ⟩
          by_contra hlt; push Not at hlt
          have := sub_val_of_lt hlt; omega)
        (fun _ _ _ _ h => ZMod.val_injective N h)
        (fun k hk => by
          rw [Finset.mem_Ico] at hk
          refine ⟨(k : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [ZMod.val_natCast_of_lt (by omega)]; exact hk.2,
            by have : ((k : ZMod N) - m) = ((k - m.val : ℕ) : ZMod N) := by
                 rw [Nat.cast_sub hk.1, ZMod.natCast_zmod_val]
               rw [this, ZMod.val_natCast_of_lt (by omega)]; omega⟩,
            ZMod.val_natCast_of_lt (by omega)⟩)
    rw [heq, Nat.card_Ico]
  · by_cases h2 : N - m.val < J
    · set k : ℕ := N - m.val
      rw [show cycDist N m = k from min_eq_right (by omega)]
      have hneg_val : (-m) = (k : ZMod N) := by
        rw [show (k : ZMod N) = (N : ZMod N) - (m.val : ZMod N) from Nat.cast_sub hm_lt.le,
            ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have heq : (Finset.univ.filter fun a : ZMod N => a.val < J ∧ (a - m).val < J).card =
          (Finset.range (J - k)).card :=
        Finset.card_bij (fun a _ => a.val)
          (fun a ha => by
            rcases (Finset.mem_filter.mp ha).2 with ⟨haJ, hamJ⟩
            have hval : (a - m).val = a.val + k := by
              rw [show a - m = ((a.val + k : ℕ) : ZMod N) by
                    rw [sub_eq_add_neg, hneg_val, Nat.cast_add, ZMod.natCast_zmod_val],
                  ZMod.val_natCast_of_lt (by omega)]
            rw [Finset.mem_range]; omega)
          (fun _ _ _ _ h => ZMod.val_injective N h)
          (fun t ht => by
            rw [Finset.mem_range] at ht
            refine ⟨(t : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [ZMod.val_natCast_of_lt (by omega)]; omega,
              by rw [show ((t : ZMod N) - m) = ((t + k : ℕ) : ZMod N) by
                       rw [sub_eq_add_neg, hneg_val, Nat.cast_add],
                     ZMod.val_natCast_of_lt (by omega)]; omega⟩,
              ZMod.val_natCast_of_lt (by omega)⟩)
      rw [heq, Finset.card_range]
    · have hd : J ≤ cycDist N m := by unfold cycDist; omega
      rw [Nat.sub_eq_zero_of_le hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ⟨haJ, hamJ⟩
      have := sub_val_of_lt (a := a) (m := m) (by omega); omega

/-- **Exact explicit triangular formula for the symmetric Fejer kernel `K_J = B_J * B_J^{rev}`:**
`K_J(m) = max(0, J - |m|_cyc) / J ^ 2` for every `m : ZMod N` (`1 ≤ J`, `2 * J - 1 ≤ N`). -/
theorem fejerKernel_eq_triangular {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N)
    (m : ZMod N) :
    fejerKernel N J m = max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ)) / (J : ℝ) ^ 2 := by
  have hprod : ∀ a : ZMod N,
      boxcarKernel N J a * revKernel N (boxcarKernel N J) (m - a) =
        if a.val < J ∧ (a - m).val < J then ((J : ℝ) ^ 2)⁻¹ else 0 := fun a => by
    unfold boxcarKernel revKernel
    rw [show -(m - a) = a - m by ring]
    by_cases h1 : a.val < J <;> by_cases h2 : (a - m).val < J <;>
      simp [h1, h2, pow_two, mul_inv_rev]
  unfold fejerKernel realConv
  simp_rw [hprod]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, boxcar_overlap_card hJ1 hJN m]
  have hmax : ((J - cycDist N m : ℕ) : ℝ) = max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ)) := by
    by_cases hle : cycDist N m ≤ J
    · rw [Nat.cast_sub hle, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    · push Not at hle
      rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero,
          max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hle.le))]
  rw [hmax, div_eq_mul_inv]

/-- Exact symmetry `K_J(-m) = K_J(m)` on `ZMod N`. -/
theorem fejerKernel_symm {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) (m : ZMod N) :
    fejerKernel N J (-m) = fejerKernel N J m := by
  rw [fejerKernel_eq_triangular hJ1 hJN (-m), fejerKernel_eq_triangular hJ1 hJN m, cycDist_neg]

/-- Exact unit mass `∑ m, K_J(m) = 1` on `ZMod N`. -/
theorem fejerKernel_sum_eq_one {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) :
    ∑ m : ZMod N, fejerKernel N J m = 1 := by
  have hJN' : J ≤ N := by omega
  unfold fejerKernel realConv revKernel
  rw [Finset.sum_comm]
  calc ∑ a : ZMod N, ∑ m : ZMod N, boxcarKernel N J a * boxcarKernel N J (-(m - a))
      = ∑ a : ZMod N, boxcarKernel N J a * ∑ m : ZMod N, boxcarKernel N J (a - m) :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by rw [show -(m - a) = a - m by ring]
    _ = ∑ a : ZMod N, boxcarKernel N J a * ∑ b : ZMod N, boxcarKernel N J b :=
          Finset.sum_congr rfl fun a _ =>
            congrArg _ (Equiv.sum_comp (Equiv.subLeft a) (boxcarKernel N J))
    _ = (∑ a : ZMod N, boxcarKernel N J a) * (∑ b : ZMod N, boxcarKernel N J b) :=
          (Finset.sum_mul _ _ _).symm
    _ = 1 := by rw [boxcarKernel_sum_eq_one hJ1 hJN', mul_one]

private lemma three_mul_fejer_sq_nat_sum (J : ℕ) :
    3 * (J ^ 2 + 2 * ∑ k ∈ Finset.range J, k ^ 2) = J * (2 * J ^ 2 + 1) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [ih]

/-- Exact `L²` norm `∑ m, K_J(m) ^ 2 = (2 * J ^ 2 + 1) / (3 * J ^ 3)` on `ZMod N`. -/
theorem fejerKernel_sum_sq_eq {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) :
    ∑ m : ZMod N, (fejerKernel N J m) ^ 2 =
      (2 * (J : ℝ) ^ 2 + 1) / (3 * (J : ℝ) ^ 3) := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [fejerKernel_eq_triangular hJ1 hJN, div_pow, ← pow_mul]
  rw [← Finset.sum_div]
  have hnum : ∑ m : ZMod N, (max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ))) ^ 2 =
      (J : ℝ) ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 J, ((J - k : ℕ) : ℝ) ^ 2 := by
    let Spos : Finset (ZMod N) := (Finset.Ico 1 J).image (fun k : ℕ => (k : ZMod N))
    let Sneg : Finset (ZMod N) := (Finset.Ico 1 J).image (fun k : ℕ => -(k : ZMod N))
    have hinj_pos : Set.InjOn (fun k : ℕ => (k : ZMod N)) (Finset.Ico 1 J) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have hv := congr_arg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hinj_neg : Set.InjOn (fun k : ℕ => -(k : ZMod N)) (Finset.Ico 1 J) := by
      intro a ha b hb hab
      exact hinj_pos ha hb (neg_injective hab)
    have h0_pos : (0 : ZMod N) ∉ Spos := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨k, hk, hk0⟩
      rw [Finset.mem_Ico] at hk
      have hv := congr_arg ZMod.val hk0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h0_neg : (0 : ZMod N) ∉ Sneg := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨k, hk, hk0⟩
      exact h0_pos (Finset.mem_image.mpr ⟨k, hk, neg_eq_zero.mp hk0⟩)
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, hb, hba⟩
      rw [Finset.mem_Ico] at ha hb
      have hsum0 : ((a + b : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_add]; linear_combination -hba
      have hv := congr_arg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    let Supp : Finset (ZMod N) := insert 0 (Spos ∪ Sneg)
    have hzero_out : ∀ m : ZMod N, m ∉ Supp →
        (max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ))) ^ 2 = 0 := by
      intro m hm
      have hm_lt : m.val < N := ZMod.val_lt m
      have hne0 : m ≠ 0 := fun h => hm (h ▸ Finset.mem_insert_self _ _)
      have hmv_pos : 1 ≤ m.val := Nat.pos_of_ne_zero fun h => hne0 ((ZMod.val_eq_zero m).mp h)
      have hge1 : J ≤ m.val := by
        by_contra hlt; push Not at hlt
        exact hm (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m.val, Finset.mem_Ico.mpr ⟨hmv_pos, hlt⟩, ZMod.natCast_zmod_val m⟩)))
      have hge2 : J ≤ N - m.val := by
        by_contra hlt; push Not at hlt
        have hk : -( (N - m.val : ℕ) : ZMod N) = m := by
          rw [Nat.cast_sub hm_lt.le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
        exact hm (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨N - m.val, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hk⟩)))
      have hd : J ≤ cycDist N m := by unfold cycDist; omega
      rw [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hd)), zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ Supp) (fun m _ hm => hzero_out m hm),
        Finset.sum_insert (by simp [h0_pos, h0_neg]), Finset.sum_union hdisj]
    have hval0 : (max (0 : ℝ) ((J : ℝ) - (cycDist N (0 : ZMod N) : ℝ))) ^ 2 = (J : ℝ) ^ 2 := by
      simp [cycDist]
    have hpos_sum : ∑ m ∈ Spos, (max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ))) ^ 2 =
        ∑ k ∈ Finset.Ico 1 J, ((J - k : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj_pos]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [cycDist_natCast_of_le (by omega), Nat.cast_sub hk.2.le,
          max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hk.2.le))]
    have hneg_sum : ∑ m ∈ Sneg, (max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ))) ^ 2 =
        ∑ k ∈ Finset.Ico 1 J, ((J - k : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj_neg]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [cycDist_neg, cycDist_natCast_of_le (by omega), Nat.cast_sub hk.2.le,
          max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hk.2.le))]
    rw [hval0, hpos_sum, hneg_sum]; ring
  have hrev_sum : ∑ k ∈ Finset.Ico 1 J, ((J - k : ℕ) : ℝ) ^ 2 =
      ∑ k ∈ Finset.range J, (k : ℝ) ^ 2 := by
    have h0 : ∑ k ∈ Finset.range J, (k : ℝ) ^ 2 = ∑ k ∈ Finset.Ico 1 J, (k : ℝ) ^ 2 := by
      have : Finset.range J = insert 0 (Finset.Ico 1 J) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp)]; simp
    rw [h0]
    refine Finset.sum_bij (fun k _ => J - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ico]; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro t ht; rw [Finset.mem_Ico] at ht
      exact ⟨J - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hnum, hrev_sum]
  have hnat : (3 : ℝ) * ((J : ℝ) ^ 2 + 2 * ∑ k ∈ Finset.range J, (k : ℝ) ^ 2) =
      (J : ℝ) * (2 * (J : ℝ) ^ 2 + 1) := by
    exact_mod_cast three_mul_fejer_sq_nat_sum J
  have hS : (J : ℝ) ^ 2 + 2 * ∑ k ∈ Finset.range J, (k : ℝ) ^ 2 =
      (J : ℝ) * (2 * (J : ℝ) ^ 2 + 1) / 3 := by linarith [hnat]
  rw [hS, show (2 * 2 : ℕ) = 4 by norm_num]
  field_simp [hJ0]

/-- Exact DFT conjugation identity for the reversed real kernel `revKernel N k`. -/
lemma probAddFT_revKernel {N : ℕ} [NeZero N] (k : ZMod N → ℝ) (r : ZMod N) :
    probAddFT N (fun m => (revKernel N k m : ℂ)) r =
      star (probAddFT N (fun m => (k m : ℂ)) r) := by
  unfold probAddFT revKernel
  have h : ∑ x : ZMod N, (k (-x) : ℂ) * addCharNeg N (r * x) =
      ∑ y : ZMod N, (k y : ℂ) * addCharNeg N (r * (-y)) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun x => ?_
    simp
  rw [h, star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_neg, addCharNeg_neg, Complex.star_def]

/-- **Exact non-negative DFT of the symmetric Fejer kernel:**
`probAddFT N (fejerKernel N J) r = ‖probAddFT N (boxcarKernel N J) r‖ ^ 2 ≥ 0`. -/
theorem probAddFT_fejerKernel_eq_norm_sq {N J : ℕ} [NeZero N] (r : ZMod N) :
    probAddFT N (fun m => (fejerKernel N J m : ℂ)) r = (fejerHat N J r : ℂ) := by
  have hconv : (fun m => (fejerKernel N J m : ℂ)) =
      addConv N (fun m => (boxcarKernel N J m : ℂ))
        (fun m => (revKernel N (boxcarKernel N J) m : ℂ)) := by
    funext m; unfold fejerKernel realConv addConv; push_cast; rfl
  rw [hconv, probAddFT_addConv, probAddFT_revKernel, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  unfold fejerHat
  push_cast
  rfl

lemma fejerHat_nonneg {N J : ℕ} [NeZero N] (r : ZMod N) : 0 ≤ fejerHat N J r :=
  sq_nonneg _

lemma fejerHat_zero {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : J ≤ N) :
    fejerHat N J 0 = 1 := by
  have h := probAddFT_fejerKernel_eq_norm_sq (N := N) (J := J) 0
  rw [probAddFT_zero] at h
  have hs : (∑ m : ZMod N, (fejerKernel N J m : ℂ)) =
      ((∑ m : ZMod N, fejerKernel N J m : ℝ) : ℂ) := by push_cast; rfl
  rw [hs] at h
  by_cases h2 : 2 * J - 1 ≤ N
  · rw [fejerKernel_sum_eq_one hJ1 h2] at h
    exact_mod_cast h.symm
  · -- Direct from boxcarKernel_sum_eq_one
    unfold fejerHat
    rw [probAddFT_zero]
    have hb : (∑ m : ZMod N, (boxcarKernel N J m : ℂ)) =
        ((∑ m : ZMod N, boxcarKernel N J m : ℝ) : ℂ) := by push_cast; rfl
    rw [hb, boxcarKernel_sum_eq_one hJ1 hJN, Complex.ofReal_one, norm_one, one_pow]

/-! ## 2. Parseval, Convolution, Shift, & Discrepancy Lower Bounds -/

/-- Exact mean-normalised Parseval identity: `∑ r, ‖f̂(r)‖ ^ 2 = N⁻¹ * ∑ n, (f n) ^ 2`. -/
theorem parseval_realAddDFT {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ r : ZMod N, ‖realAddDFT N f r‖ ^ 2 = (N : ℝ)⁻¹ * ∑ n : ZMod N, (f n) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrel : ∀ r : ZMod N,
      ‖realAddDFT N f r‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ‖probAddFT N (fun n => (f n : ℂ)) r‖ ^ 2 := by
    intro r
    have h := probAddFT_eq_mul_addDFT (fun n => (f n : ℂ)) r
    unfold realAddDFT
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hadd : addDFT N (fun n => (f n : ℂ)) r =
        (N : ℂ)⁻¹ * probAddFT N (fun n => (f n : ℂ)) r := by
      rw [h, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    rw [hadd, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  simp_rw [hrel]
  rw [← Finset.mul_sum, parseval_probAddFT]
  have hfn : ∑ n : ZMod N, ‖(f n : ℂ)‖ ^ 2 = ∑ n : ZMod N, (f n) ^ 2 :=
    Finset.sum_congr rfl fun n _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hfn]
  field_simp [hN_ne]

/-- Exact mean-normalised DFT value at `r = 0`: `f̂(0) = μ(f)`. -/
lemma realAddDFT_zero {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    realAddDFT N f 0 = (zmodMean N f : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := probAddFT_eq_mul_addDFT (fun n => (f n : ℂ)) 0
  unfold realAddDFT zmodMean
  rw [show addDFT N (fun n => (f n : ℂ)) 0 = (N : ℂ)⁻¹ * probAddFT N (fun n => (f n : ℂ)) 0 by
      rw [h, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul],
      probAddFT_zero]
  push_cast; rfl

/-- Exact convolution theorem for `realConv` and `realAddDFT`. -/
theorem realAddDFT_realConv {N : ℕ} [NeZero N] (k f : ZMod N → ℝ) (r : ZMod N) :
    realAddDFT N (realConv N k f) r = probAddFT N (fun m => (k m : ℂ)) r * realAddDFT N f r := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc : (fun x => (realConv N k f x : ℂ)) =
      addConv N (fun m => (k m : ℂ)) (fun n => (f n : ℂ)) := by
    funext x; unfold realConv addConv; push_cast; rfl
  unfold realAddDFT
  have h1 := probAddFT_eq_mul_addDFT (fun x => (realConv N k f x : ℂ)) r
  have h2 := probAddFT_eq_mul_addDFT (fun n => (f n : ℂ)) r
  rw [show addDFT N (fun x => (realConv N k f x : ℂ)) r =
        (N : ℂ)⁻¹ * probAddFT N (fun x => (realConv N k f x : ℂ)) r by
        rw [h1, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul],
      hc, probAddFT_addConv, h2]
  field_simp [hN0]

/-- Exact Fourier inversion for a real signal using `realAddDFT`. -/
theorem fourier_inversion_realConv {N : ℕ} [NeZero N] (k f : ZMod N → ℝ) (c : ZMod N) :
    realConv N k f c =
      ∑ r : ZMod N,
        (probAddFT N (fun m => (k m : ℂ)) r * realAddDFT N f r * addCharNeg N (-(r * c))).re := by
  have hinv := congr_arg Complex.re
    (fourier_inversion_probAddFT (fun x => (realConv N k f x : ℂ)) c)
  rw [Complex.ofReal_re] at hinv
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ r : ZMod N,
      (N : ℂ)⁻¹ * (probAddFT N (fun x => (realConv N k f x : ℂ)) r * addCharNeg N (-(r * c))) =
        probAddFT N (fun m => (k m : ℂ)) r * realAddDFT N f r * addCharNeg N (-(r * c)) := by
    intro r
    rw [probAddFT_eq_mul_addDFT, show addDFT N (fun x => (realConv N k f x : ℂ)) r =
          realAddDFT N (realConv N k f) r from rfl,
        realAddDFT_realConv]
    field_simp [hN0]
  rw [hinv, Finset.mul_sum]
  simp_rw [hterm]
  rw [Complex.re_sum]

/-- **General Fourier-discrepancy lower bound on `realConv`:**
If `∑ m, k m = 1`, then for every `c : ZMod N`,
`μ(f) - ∑_{r ≠ 0} ‖f̂(r)‖ * ‖k̂(r)‖ ≤ (k * f)(c)`. -/
theorem realConv_fourier_lower_bound {N : ℕ} [NeZero N] (k f : ZMod N → ℝ)
    (hk_sum : ∑ m : ZMod N, k m = 1) (c : ZMod N) :
    zmodMean N f -
      ∑ r ∈ Finset.univ.erase (0 : ZMod N),
        ‖realAddDFT N f r‖ * ‖probAddFT N (fun m => (k m : ℂ)) r‖ ≤
      realConv N k f c := by
  rw [fourier_inversion_realConv,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N))]
  have h0 : (probAddFT N (fun m => (k m : ℂ)) 0 * realAddDFT N f 0 *
      addCharNeg N (-((0 : ZMod N) * c))).re = zmodMean N f := by
    rw [zero_mul, neg_zero, addCharNeg_zero, mul_one, probAddFT_zero, realAddDFT_zero]
    have hks : (∑ m : ZMod N, (k m : ℂ)) = ((∑ m : ZMod N, k m : ℝ) : ℂ) := by push_cast; rfl
    rw [hks, hk_sum, Complex.ofReal_one, one_mul, Complex.ofReal_re]
  rw [h0]
  have htail : -(∑ r ∈ Finset.univ.erase (0 : ZMod N),
      ‖realAddDFT N f r‖ * ‖probAddFT N (fun m => (k m : ℂ)) r‖) ≤
      ∑ r ∈ Finset.univ.erase (0 : ZMod N),
        (probAddFT N (fun m => (k m : ℂ)) r * realAddDFT N f r *
          addCharNeg N (-(r * c))).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hle := Complex.abs_re_le_norm
      (probAddFT N (fun m => (k m : ℂ)) r * realAddDFT N f r * addCharNeg N (-(r * c)))
    have hnorm : ‖probAddFT N (fun m => (k m : ℂ)) r * realAddDFT N f r *
        addCharNeg N (-(r * c))‖ =
        ‖realAddDFT N f r‖ * ‖probAddFT N (fun m => (k m : ℂ)) r‖ := by
      rw [norm_mul, norm_mul, addCharNeg_norm, mul_one, mul_comm]
    exact neg_le_of_abs_le (hle.trans_eq hnorm)
  linarith

/-- **Exact Fejer-discrepancy lower bound:**
For any `f : ZMod N → ℝ` with `μ(f) > 0`, `1 ≤ J`, `2 * J - 1 ≤ N`, and every `c : ZMod N`,
`(1 - D(f, J)) * μ(f) ≤ (K_J * f)(c)`. -/
theorem fejerConv_discrepancy_lower_bound {N J : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) (hμ : 0 < zmodMean N f) (c : ZMod N) :
    (1 - fejerDiscrepancy N f J) * zmodMean N f ≤ realConv N (fejerKernel N J) f c := by
  have h := realConv_fourier_lower_bound (fejerKernel N J) f (fejerKernel_sum_eq_one hJ1 hJN) c
  have hnorm : ∀ r : ZMod N,
      ‖probAddFT N (fun m => (fejerKernel N J m : ℂ)) r‖ = fejerHat N J r := fun r => by
    rw [probAddFT_fejerKernel_eq_norm_sq, Complex.norm_real,
        Real.norm_of_nonneg (fejerHat_nonneg r)]
  simp_rw [hnorm] at h
  unfold fejerDiscrepancy
  have heq : (1 - (zmodMean N f)⁻¹ *
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖realAddDFT N f r‖ * fejerHat N J r) *
        zmodMean N f =
      zmodMean N f -
        ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖realAddDFT N f r‖ * fejerHat N J r := by
    field_simp [hμ.ne']
  rw [heq]
  exact h

/-- **Exact causal-to-symmetric Fejer shift identity:**
`∑_{j=0}^{2J-2} K_J^{causal}(j) * f(n₀ + j) = (K_J * f)(n₀ + J - 1)`. -/
theorem fejer_causal_eq_sym_conv {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N)
    (f : ZMod N → ℝ) (n₀ : ZMod N) :
    ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f (n₀ + (j : ZMod N)) =
      realConv N (fejerKernel N J) f (n₀ + ((J - 1 : ℕ) : ZMod N)) := by
  let c : ZMod N := n₀ + ((J - 1 : ℕ) : ZMod N)
  have hconv_eq : realConv N (fejerKernel N J) f c =
      ∑ m : ZMod N, fejerKernel N J m * f (c + m) := by
    unfold realConv
    calc ∑ m : ZMod N, fejerKernel N J m * f (c - m)
        = ∑ m : ZMod N, fejerKernel N J (-m) * f (c - (-m)) :=
            (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun m => fejerKernel N J m * f (c - m))).symm
      _ = ∑ m : ZMod N, fejerKernel N J m * f (c + m) :=
            Finset.sum_congr rfl fun m _ => by
              rw [fejerKernel_symm hJ1 hJN m, sub_neg_eq_add]
  rw [hconv_eq]
  have hshift_eq : ∀ j : ℕ, j < 2 * J - 1 →
      fejerKernelCausal J j = fejerKernel N J ((j : ZMod N) - ((J - 1 : ℕ) : ZMod N)) := by
    intro j hj
    rw [fejerKernel_eq_triangular hJ1 hJN]
    by_cases hle : j ≤ J - 1
    · have hk : ((j : ZMod N) - ((J - 1 : ℕ) : ZMod N)) = -(((J - 1 - j : ℕ) : ZMod N)) := by
        rw [Nat.cast_sub hle]; ring
      rw [hk, cycDist_neg, cycDist_natCast_of_le (by omega)]
      unfold fejerKernelCausal
      have hmin : min (j + 1) (2 * J - 1 - j) = j + 1 := by omega
      have hsub : (J : ℝ) - ((J - 1 - j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hJ1]; push_cast; ring
      rw [hmin, hsub, max_eq_right (Nat.cast_nonneg _)]
    · push Not at hle
      have hk : ((j : ZMod N) - ((J - 1 : ℕ) : ZMod N)) = (((j - (J - 1) : ℕ) : ZMod N)) := by
        rw [Nat.cast_sub hle.le]
      rw [hk, cycDist_natCast_of_le (by omega)]
      unfold fejerKernelCausal
      have hmin : min (j + 1) (2 * J - 1 - j) = 2 * J - 1 - j := by omega
      have hsub : (J : ℝ) - ((j - (J - 1) : ℕ) : ℝ) = ((2 * J - 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * J - 1), Nat.cast_sub (by omega : 1 ≤ 2 * J),
            Nat.cast_sub (by omega : J - 1 ≤ j), Nat.cast_sub hJ1]
        push_cast; ring
      rw [hmin, hsub, max_eq_right (Nat.cast_nonneg _)]
  let S : Finset (ZMod N) :=
    (Finset.range (2 * J - 1)).image (fun j : ℕ => (j : ZMod N) - ((J - 1 : ℕ) : ZMod N))
  have hinj : Set.InjOn (fun j : ℕ => (j : ZMod N) - ((J - 1 : ℕ) : ZMod N))
      (Finset.range (2 * J - 1)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hab' : (a : ZMod N) = (b : ZMod N) := by linear_combination hab
    have hv := congr_arg ZMod.val hab'
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hzero_out : ∀ m : ZMod N, m ∉ S → fejerKernel N J m * f (c + m) = 0 := by
    intro m hm
    rw [fejerKernel_eq_triangular hJ1 hJN]
    have hm_lt : m.val < N := ZMod.val_lt m
    have hd : J ≤ cycDist N m := by
      by_contra hlt; push Not at hlt
      unfold cycDist at hlt
      by_cases h1 : m.val < J
      · refine hm (Finset.mem_image.mpr ⟨m.val + (J - 1),
          Finset.mem_range.mpr (by omega), ?_⟩)
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
      · have h2 : N - m.val < J := by omega
        refine hm (Finset.mem_image.mpr ⟨J - 1 - (N - m.val),
          Finset.mem_range.mpr (by omega), ?_⟩)
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm_lt.le, ZMod.natCast_self, zero_sub,
            ZMod.natCast_zmod_val]; ring
    rw [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hd)), zero_div, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun m _ hm => hzero_out m hm),
      Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hshift_eq j (Finset.mem_range.mp hj)]
  congr 2; show n₀ + (j : ZMod N) = n₀ + ((J - 1 : ℕ) : ZMod N) + ((j : ZMod N) - ((J - 1 : ℕ) : ZMod N))
  ring

/-- **Exact Cauchy-Schwarz bound:** `D(f, J) ≤ D^{(2)}(f, J)`. -/
theorem fejerDiscrepancy_le_CS {N J : ℕ} [NeZero N] (f : ZMod N → ℝ) (hμ : 0 < zmodMean N f) :
    fejerDiscrepancy N f J ≤ fejerDiscrepancyCS N f J := by
  unfold fejerDiscrepancy fejerDiscrepancyCS
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ.le)
  exact Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ.erase (0 : ZMod N))
    (fun r => ‖realAddDFT N f r‖) (fun r => fejerHat N J r)

/-- **Exact Fejer DFT `L²` identity via Parseval:**
`∑_{r ≠ 0} (K̂_J(r)) ^ 2 = N * (2 * J ^ 2 + 1) / (3 * J ^ 3) - 1`. -/
theorem sum_fejerHat_sq_erase_zero {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) :
    ∑ r ∈ Finset.univ.erase (0 : ZMod N), (fejerHat N J r) ^ 2 =
      (N : ℝ) * ((2 * (J : ℝ) ^ 2 + 1) / (3 * (J : ℝ) ^ 3)) - 1 := by
  have hp := parseval_probAddFT (fun m => (fejerKernel N J m : ℂ))
  have hlhs : ∑ r : ZMod N, ‖probAddFT N (fun m => (fejerKernel N J m : ℂ)) r‖ ^ 2 =
      ∑ r : ZMod N, (fejerHat N J r) ^ 2 :=
    Finset.sum_congr rfl fun r _ => by
      rw [probAddFT_fejerKernel_eq_norm_sq, Complex.norm_real,
          Real.norm_of_nonneg (fejerHat_nonneg r)]
  have hrhs : ∑ m : ZMod N, ‖(fejerKernel N J m : ℂ)‖ ^ 2 =
      (2 * (J : ℝ) ^ 2 + 1) / (3 * (J : ℝ) ^ 3) := by
    rw [← fejerKernel_sum_sq_eq (N := N) hJ1 hJN]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs, hrhs] at hp
  rw [← Finset.add_sum_erase Finset.univ (fun r => (fejerHat N J r) ^ 2)
        (Finset.mem_univ (0 : ZMod N)),
      fejerHat_zero hJ1 (by omega), one_pow] at hp
  linarith

/-- Exact unit mass of `geomKernel N q` (`0 ≤ q < 1`). -/
lemma geomKernel_sum_eq_one {N : ℕ} [NeZero N] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ m : ZMod N, geomKernel N q m = 1 := by
  have hqN : 1 - q ^ N ≠ 0 := sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hq0 hq1 (NeZero.ne N)))
  have hsum : ∑ m : ZMod N, q ^ m.val = ∑ j ∈ Finset.range N, q ^ j :=
    Finset.sum_bij (fun m _ => m.val)
      (fun m _ => Finset.mem_range.mpr (ZMod.val_lt m))
      (fun _ _ _ _ h => ZMod.val_injective N h)
      (fun j hj => ⟨(j : ZMod N), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun _ _ => rfl)
  unfold geomKernel
  rw [← Finset.sum_div, ← Finset.mul_sum, hsum, geom_sum_eq hq1.ne]
  have h1q : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
  field_simp [hqN, h1q]
  ring

/-- Exact DFT of `geomKernel N q`: `ĝ(r) = (1 - q) / (1 - q * addCharNeg N r)`. -/
theorem probAddFT_geomKernel_eq {N : ℕ} [NeZero N] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (r : ZMod N) :
    probAddFT N (fun m => (geomKernel N q m : ℂ)) r =
      (1 - (q : ℂ)) / (1 - (q : ℂ) * addCharNeg N r) := by
  set z : ℂ := (q : ℂ) * addCharNeg N r
  have hz_norm : ‖z‖ = q := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, addCharNeg_norm, mul_one]
  have hz_ne : z ≠ 1 := fun h => by
    have : ‖z‖ = 1 := by rw [h, norm_one]
    linarith
  have hchar_pow : ∀ j : ℕ, addCharNeg N (r * (j : ZMod N)) = (addCharNeg N r) ^ j := by
    intro j; induction j with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, addCharNeg_add, ih, pow_succ]
  have hzN : z ^ N = ((q ^ N : ℝ) : ℂ) := by
    rw [mul_pow, show (addCharNeg N r) ^ N = addCharNeg N (r * (N : ZMod N)) from
        (hchar_pow N).symm, ZMod.natCast_self, mul_zero, addCharNeg_zero, mul_one]
    push_cast; rfl
  have h1qN : (1 : ℂ) - ((q ^ N : ℝ) : ℂ) ≠ 0 := by
    have hlt : q ^ N < 1 := pow_lt_one₀ hq0 hq1 (NeZero.ne N)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hlt))
  unfold probAddFT geomKernel
  have hbij : ∑ m : ZMod N, (((1 - q) * q ^ m.val / (1 - q ^ N) : ℝ) : ℂ) *
        addCharNeg N (r * m) =
      ((1 - (q : ℂ)) / (1 - ((q ^ N : ℝ) : ℂ))) * ∑ j ∈ Finset.range N, z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m.val)
      (fun m _ => Finset.mem_range.mpr (ZMod.val_lt m))
      (fun _ _ _ _ h => ZMod.val_injective N h)
      (fun j hj => ⟨(j : ZMod N), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun m _ => ?_)
    have hch : addCharNeg N (r * m) = (addCharNeg N r) ^ m.val := by
      have := hchar_pow m.val
      rwa [ZMod.natCast_zmod_val] at this
    rw [hch, mul_pow]
    push_cast; ring
  rw [hbij, geom_sum_eq hz_ne, hzN]
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne)
  field_simp [h1qN, h1z]
  ring

/-- Exact algebraic identity expanding `(1 - W(f, q)) * μ(f)`. -/
lemma geomWienerRatio_mul_eq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (q : ℝ)
    (hμ : 0 < zmodMean N f) :
    (1 - geomWienerRatio N f q) * zmodMean N f =
      zmodMean N f -
        ∑ r ∈ Finset.univ.erase (0 : ZMod N),
          ‖realAddDFT N f r‖ * ((1 - q) / ‖1 - (q : ℂ) * addCharNeg N r‖) := by
  unfold geomWienerRatio
  have hsum_eq : (1 - q) * ∑ r ∈ Finset.univ.erase (0 : ZMod N),
      ‖realAddDFT N f r‖ / ‖1 - (q : ℂ) * addCharNeg N r‖ =
      ∑ r ∈ Finset.univ.erase (0 : ZMod N),
        ‖realAddDFT N f r‖ * ((1 - q) / ‖1 - (q : ℂ) * addCharNeg N r‖) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  calc (1 - (1 - q) / zmodMean N f *
          ∑ r ∈ Finset.univ.erase (0 : ZMod N),
            ‖realAddDFT N f r‖ / ‖1 - (q : ℂ) * addCharNeg N r‖) * zmodMean N f
      = zmodMean N f - (1 - q) *
          ∑ r ∈ Finset.univ.erase (0 : ZMod N),
            ‖realAddDFT N f r‖ / ‖1 - (q : ℂ) * addCharNeg N r‖ := by field_simp [hμ.ne']
    _ = _ := by rw [hsum_eq]

/-- **Exact geometric Wiener lower bound:** `(1 - W(f, q)) * μ(f) ≤ (g * f)(c)`. -/
theorem geomConv_wiener_lower_bound {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hμ : 0 < zmodMean N f) (c : ZMod N) :
    (1 - geomWienerRatio N f q) * zmodMean N f ≤ realConv N (geomKernel N q) f c := by
  have h := realConv_fourier_lower_bound (geomKernel N q) f (geomKernel_sum_eq_one hq0 hq1) c
  have hnorm : ∀ r : ZMod N,
      ‖probAddFT N (fun m => (geomKernel N q m : ℂ)) r‖ =
        (1 - q) / ‖1 - (q : ℂ) * addCharNeg N r‖ := fun r => by
    rw [probAddFT_geomKernel_eq hq0 hq1 r, norm_div,
        show ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q by
          rw [show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
  simp_rw [hnorm] at h
  rwa [geomWienerRatio_mul_eq f q hμ]

/-! ## 3. Certified Exact Rational Checks (Matching Wave L28's `Fraction` Oracle) -/

/-- Exact rational symmetric Fejer kernel value `max(0, J - |m|_cyc) / J ^ 2`. -/
def fejerKernelQ (N J : ℕ) (m : ZMod N) : ℚ :=
  max (0 : ℚ) ((J : ℚ) - (cycDist N m : ℚ)) / (J : ℚ) ^ 2

/-- Cast compatibility between `fejerKernelQ` and `fejerKernel`. -/
lemma fejerKernel_eq_ratCast {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N)
    (m : ZMod N) :
    fejerKernel N J m = (fejerKernelQ N J m : ℝ) := by
  rw [fejerKernel_eq_triangular hJ1 hJN m]
  unfold fejerKernelQ
  push_cast
  rfl

/-- Exact rational `L²` norm formula for `fejerKernelQ` matching Wave L28's `Fraction` oracle. -/
theorem fejerKernelQ_sum_sq_eq {N J : ℕ} [NeZero N] (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) :
    ∑ m : ZMod N, (fejerKernelQ N J m) ^ 2 = (2 * (J : ℚ) ^ 2 + 1) / (3 * (J : ℚ) ^ 3) := by
  have hreal := fejerKernel_sum_sq_eq (N := N) (J := J) hJ1 hJN
  simp_rw [fejerKernel_eq_ratCast hJ1 hJN] at hreal
  have hcast : ((∑ m : ZMod N, (fejerKernelQ N J m) ^ 2 : ℚ) : ℝ) =
      (((2 * (J : ℚ) ^ 2 + 1) / (3 * (J : ℚ) ^ 3) : ℚ) : ℝ) := by
    push_cast; exact hreal
  exact_mod_cast hcast

/-- Certified exact rational checks for `(N, J) ∈ {(9, 2), (9, 3), (9, 4), (25, 2), (25, 3)}`
matching Wave L28's stdlib `Fraction` oracle (`exact_odometer_fejer_verify.json`). -/
theorem certified_fejer_rational_checks :
    (∑ m : ZMod 9, fejerKernelQ 9 2 m = 1 ∧
     ∑ m : ZMod 9, (fejerKernelQ 9 2 m) ^ 2 = 3 / 8) ∧
    (∑ m : ZMod 9, fejerKernelQ 9 3 m = 1 ∧
     ∑ m : ZMod 9, (fejerKernelQ 9 3 m) ^ 2 = 19 / 81) ∧
    (∑ m : ZMod 9, fejerKernelQ 9 4 m = 1 ∧
     ∑ m : ZMod 9, (fejerKernelQ 9 4 m) ^ 2 = 11 / 64) ∧
    (∑ m : ZMod 25, fejerKernelQ 25 2 m = 1 ∧
     ∑ m : ZMod 25, (fejerKernelQ 25 2 m) ^ 2 = 3 / 8) ∧
    (∑ m : ZMod 25, fejerKernelQ 25 3 m = 1 ∧
     ∑ m : ZMod 25, (fejerKernelQ 25 3 m) ^ 2 = 19 / 81) := by
  have hsum_q : ∀ {N J : ℕ} [NeZero N], 1 ≤ J → 2 * J - 1 ≤ N →
      ∑ m : ZMod N, fejerKernelQ N J m = 1 := fun {N J} _ h1 h2 => by
    have hr := fejerKernel_sum_eq_one (N := N) (J := J) h1 h2
    simp_rw [fejerKernel_eq_ratCast h1 h2] at hr
    exact_mod_cast hr
  exact ⟨⟨hsum_q (by omega) (by omega),
          by rw [fejerKernelQ_sum_sq_eq (by omega) (by omega)]; norm_num⟩,
         ⟨hsum_q (by omega) (by omega),
          by rw [fejerKernelQ_sum_sq_eq (by omega) (by omega)]; norm_num⟩,
         ⟨hsum_q (by omega) (by omega),
          by rw [fejerKernelQ_sum_sq_eq (by omega) (by omega)]; norm_num⟩,
         ⟨hsum_q (by omega) (by omega),
          by rw [fejerKernelQ_sum_sq_eq (by omega) (by omega)]; norm_num⟩,
         ⟨hsum_q (by omega) (by omega),
          by rw [fejerKernelQ_sum_sq_eq (by omega) (by omega)]; norm_num⟩⟩

end

end CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyBase

-- APAF Bioinformatics | KrasikovPoleCappedOdometerFejerDiscrepancyBase.lean | Approved | 2026-12-27
