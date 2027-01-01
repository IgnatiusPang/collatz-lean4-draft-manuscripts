/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCIntervalCompressionBase

/-!
# Odd-`c` Interval Compression & Conditional Super-Cramér Upgrade (`PT #340`, File 2/2)

Standalone, `MeasureTheory`-free, `native_decide`-free, `sorryAx`-free formalisation of:
1. Unconditional all-odd `c >= 1` (`3 ∤ c`), uniform-in-translate (`∀ x0 : ℕ`) depth-shifted
   elementary interval compression across `J` consecutive `n`-step chunks (`h = n * J`), bounding
   labelled image counts of surviving sets cleanly by the Cramér envelope
   `C * 2 ^ ((1 - cramerPowerSavingCeiling) * n)` (strictly independent of `x0` and `J`).
2. Finite Walsh-Hadamard Fourier orthogonality, Parseval identity, and exact total-variation
   (TV) bound on `{0, 1} ^ s` (zero `MeasureTheory`).
3. Conditional super-Cramér Fourier-orthogonality upgrade interface: given an explicit TV bound
   `delta` (or Walsh-Fourier `L^2` bound) on the next `s` parity bits `V_s` conditioned on
   chunk-endpoint barrier survival (ready for Wave 140/141 `PT #341` separated-carry discharge),
   deduce an explicit multiplicative compression factor strictly below `1` over the Cramér
   envelope uniformly over all translates `x0 : ℕ`, plus multi-step compounding across `r` blocks.
4. Concrete `c = 1` (`3n + 1`) and `c = 5` (`3n + 5`) non-vacuity and sharpness witnesses (zero
   `native_decide`).
5. Principal bundle `pt340_odd_c_interval_compression_and_translate_core`.

## External Attribution
- `hailstone_trio` / `rStation collatz_518`: uniform interval labelled-image compression
  (`PT #340`), depth-shifted Cramér envelope, and super-Cramér TV upgrade pathway.

## Scope & Closure Posture
`collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCIntervalCompressionCore

open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCIntervalCompressionBase

/-! ## 1. Depth-Shifted Multi-Chunk Elementary Interval Compression (Uniform in `x0`) -/

/-- Set of starts in `[x0, x0 + 2 ^ n)` remaining above a depth-dependent logarithmic barrier
`shift : ℕ → ℝ` at every chunk endpoint `1 <= j <= J` (total horizon `h = n * J`). -/
noncomputable def multiChunkSurvivingC (c n J x0 : ℕ) (shift : ℕ → ℝ) : Finset ℕ :=
  (Finset.Ico x0 (x0 + 2 ^ n)).filter fun x =>
    ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ((n * j : ℕ) : ℝ) / logTwoThree - shift j ≤ (oddCountC c x (n * j) : ℝ)

/-- Multi-chunk surviving set is contained in the chunk-1 surviving set whenever `1 <= J`. -/
theorem multiChunkSurvivingC_subset_first (c n J x0 : ℕ) (shift : ℕ → ℝ) (hJ : 1 ≤ J) :
    multiChunkSurvivingC c n J x0 shift ⊆
      survivingAboveC c n ((n : ℝ) / logTwoThree - shift 1) (Finset.Ico x0 (x0 + 2 ^ n)) := by
  intro x hx
  have hmem := Finset.mem_filter.mp hx
  have h1 := hmem.2 1 le_rfl hJ
  simpa [survivingAboveC] using And.intro hmem.1 h1

/-- **Unconditional Depth-Shifted Elementary Interval Compression Theorem (`PT #340`)**:
For every odd `c >= 1` (`3 ∤ c`), every chunk size `n`, every depth `J >= 1` (`h = n * J`),
every non-negative shift profile `shift : ℕ → ℝ` with `0 <= shift 1`, and EVERY translate
`x0 : ℕ`, the labelled image count of `multiChunkSurvivingC c n J x0 shift` at horizon
`n * J` is bounded by `2 ^ (shift 1) * 2 ^ ((1 - cramerPowerSavingCeiling) * n)`,
strictly independent of `x0` and `J`. -/
theorem multiChunk_interval_compression_cramer_uniform
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (n J x0 : ℕ) (hJ : 1 ≤ J) (shift : ℕ → ℝ) (hshift1 : 0 ≤ shift 1) :
    (labelledImageCountOnC c (n * J) (multiChunkSurvivingC c n J x0 shift) : ℝ) ≤
      (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) := by
  have _ := hc3
  have hle_horiz : n ≤ n * J := Nat.le_mul_of_pos_right n hJ
  have h1 : labelledImageCountOnC c (n * J) (multiChunkSurvivingC c n J x0 shift) ≤
      labelledImageCountOnC c n (multiChunkSurvivingC c n J x0 shift) :=
    labelledImageCountOnC_mono_horizon hle_horiz _
  have h2 : labelledImageCountOnC c n (multiChunkSurvivingC c n J x0 shift) ≤
      (multiChunkSurvivingC c n J x0 shift).card :=
    labelledImageCountOnC_le_card c n _
  have h3 : (multiChunkSurvivingC c n J x0 shift).card ≤
      (survivingAboveC c n ((n : ℝ) / logTwoThree - shift 1) (Finset.Ico x0 (x0 + 2 ^ n))).card :=
    Finset.card_le_card (multiChunkSurvivingC_subset_first c n J x0 shift hJ)
  have hnat : (labelledImageCountOnC c (n * J) (multiChunkSurvivingC c n J x0 shift) : ℝ) ≤
      ((survivingAboveC c n ((n : ℝ) / logTwoThree - shift 1)
        (Finset.Ico x0 (x0 + 2 ^ n))).card : ℝ) := by
    exact_mod_cast (h1.trans h2).trans h3
  exact hnat.trans (card_survivingAboveC_shifted_le_cramer hc n x0 hshift1)

/-- Corollary: constant barrier shift `Delta >= 0` gives uniform prefactor `C := 2 ^ Delta`
independent of `x0`, `n`, `J`, and `c`. -/
theorem multiChunk_interval_compression_const_shift
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (Delta : ℝ) (hDelta : 0 ≤ Delta) :
    ∃ C : ℝ, 0 < C ∧ ∀ n J x0 : ℕ, 1 ≤ J →
      (labelledImageCountOnC c (n * J) (multiChunkSurvivingC c n J x0 (fun _ => Delta)) : ℝ) ≤
        C * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) :=
  ⟨(2 : ℝ) ^ Delta, Real.rpow_pos_of_pos (by norm_num) Delta,
    fun n J x0 hJ => multiChunk_interval_compression_cramer_uniform hc hc3 n J x0 hJ
      (fun _ => Delta) hDelta⟩

/-- Full-interval chunk-1 decomposition across horizon `h = n * J` (`J >= 1`): splits
`[x0, x0 + 2 ^ n)` into strictly dropping words (`3 ^ k < 2 ^ n`) and Cramér-bounded survivors. -/
theorem full_interval_chunk1_decomposition_cramer
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) (n J x0 : ℕ) (hJ : 1 ≤ J) :
    (labelledImageCountC c (n * J) x0 (2 ^ n) : ℝ) ≤
      (labelledImageCountOnC c (n * J)
        (droppingBelowC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))) : ℝ) +
      (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) := by
  have _ := hc3
  have hsplit := labelledImageCountC_chunk_barrier_le c (n * J) n x0 (2 ^ n) ((n : ℝ) / logTwoThree)
  have hsurv : labelledImageCountOnC c (n * J)
      (survivingAboveC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))) ≤
      (survivingAboveC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))).card :=
    labelledImageCountOnC_le_card c (n * J) _
  have hreal : (labelledImageCountC c (n * J) x0 (2 ^ n) : ℝ) ≤
      (labelledImageCountOnC c (n * J)
        (droppingBelowC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))) : ℝ) +
      ((survivingAboveC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))).card : ℝ) := by
    exact_mod_cast hsplit.trans (Nat.add_le_add_left hsurv _)
  have _ := hJ
  exact hreal.trans (add_le_add_right (card_survivingAboveC_le_cramer hc n x0) _)

/-- Exact slope-drop property of the chunk-1 dropping set: every `x` in `droppingBelowC` satisfies
`3 ^ (oddCountC c x n) < 2 ^ n`. -/
theorem mem_droppingBelowC_slope_lt_one {c n x0 m x : ℕ}
    (hx : x ∈ droppingBelowC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + m))) :
    3 ^ (oddCountC c x n) < 2 ^ n := by
  have hlt := (Finset.mem_filter.mp hx).2
  by_contra hge
  push Not at hge
  have := (two_pow_le_three_pow_iff_oddCount_ge n (oddCountC c x n)).mp hge
  linarith

/-- Specialisation to literal standard `3n + 1` (`c = 1`). -/
theorem multiChunk_interval_compression_three_x_plus_1
    (n J x0 : ℕ) (hJ : 1 ≤ J) (shift : ℕ → ℝ) (hshift1 : 0 ≤ shift 1) :
    (labelledImageCountOnC 1 (n * J) (multiChunkSurvivingC 1 n J x0 shift) : ℝ) ≤
      (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) :=
  multiChunk_interval_compression_cramer_uniform (by decide) (by decide) n J x0 hJ shift hshift1

/-! ## 2. Finite Walsh-Hadamard Fourier Orthogonality & Total-Variation Distance -/

/-- Total variation distance from the uniform distribution on `{0, 1} ^ s`. -/
noncomputable def tvDistUnif {s : ℕ} (μ : (Fin s → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : Fin s → Bool, |μ v - (1 / (2 : ℝ) ^ s)|

/-- Empirical distribution of a map `V : ℕ → (Fin s → Bool)` on a finite set `S`. -/
noncomputable def empiricalLaw {s : ℕ} (S : Finset ℕ) (V : ℕ → (Fin s → Bool))
    (v : Fin s → Bool) : ℝ :=
  ((S.filter (fun x => V x = v)).card : ℝ) / (S.card : ℝ)

/-- Next-`s` parity-bit continuation `V_s` starting from horizon `h`. -/
def nextParityBitsC (c h s x : ℕ) : Fin s → Bool :=
  boolParityWordC c s (orbitC c h x)

/-- Walsh-Hadamard character `χ_T(v) = ∏_{i ∈ T} (-1)^{v_i}` on `{0, 1} ^ s`. -/
def walshChar {s : ℕ} (T : Finset (Fin s)) (v : Fin s → Bool) : ℝ :=
  ∏ i ∈ T, if v i then (-1 : ℝ) else 1

/-- Unnormalised Walsh-Fourier coefficient `∑_v g(v) χ_T(v)` on `{0, 1} ^ s`. -/
def walshCoeff {s : ℕ} (g : (Fin s → Bool) → ℝ) (T : Finset (Fin s)) : ℝ :=
  ∑ v : Fin s → Bool, g v * walshChar T v

/-- Total variation bound controls the deviation on every event `E ⊆ {0, 1} ^ s`. -/
theorem abs_sum_sub_unif_le_tv {s : ℕ} {μ : (Fin s → Bool) → ℝ}
    (hsum : ∑ v : Fin s → Bool, μ v = 1) (E : Finset (Fin s → Bool)) :
    |∑ v ∈ E, μ v - (E.card : ℝ) / (2 : ℝ) ^ s| ≤ tvDistUnif μ := by
  let g : (Fin s → Bool) → ℝ := fun v => μ v - 1 / (2 : ℝ) ^ s
  have hsum_g : ∑ v : Fin s → Bool, g v = 0 := by
    simp only [g, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    field_simp [h2]
    ring
  have hE : ∑ v ∈ E, g v = ∑ v ∈ E, μ v - (E.card : ℝ) / (2 : ℝ) ^ s := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
  have hsplit : ∑ v ∈ E, g v + ∑ v ∈ Eᶜ, g v = 0 := by
    rw [Finset.sum_add_sum_compl E g, hsum_g]
  have hneg : ∑ v ∈ Eᶜ, g v = - ∑ v ∈ E, g v := by linarith
  have habs : 2 * |∑ v ∈ E, g v| ≤ ∑ v : Fin s → Bool, |g v| := by
    calc 2 * |∑ v ∈ E, g v|
        = |∑ v ∈ E, g v| + |∑ v ∈ Eᶜ, g v| := by rw [hneg, abs_neg]; ring
      _ ≤ ∑ v ∈ E, |g v| + ∑ v ∈ Eᶜ, |g v| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ v : Fin s → Bool, |g v| := Finset.sum_add_sum_compl E (fun v => |g v|)
  rw [← hE]
  unfold tvDistUnif
  linarith

/-- Dual Walsh-Hadamard orthogonality: `∑_T χ_T(v) χ_T(w) = 2 ^ s` if `v = w`, else `0`. -/
theorem sum_walshChar_mul_eq {s : ℕ} (v w : Fin s → Bool) :
    ∑ T : Finset (Fin s), walshChar T v * walshChar T w =
      if v = w then (2 : ℝ) ^ s else 0 := by
  let a : Fin s → ℝ := fun i => (if v i then (-1 : ℝ) else 1) * (if w i then (-1 : ℝ) else 1)
  have hmul : ∀ T : Finset (Fin s), walshChar T v * walshChar T w = ∏ i ∈ T, a i := fun T => by
    unfold walshChar
    rw [← Finset.prod_mul_distrib]
  calc ∑ T : Finset (Fin s), walshChar T v * walshChar T w
      = ∑ T ∈ (Finset.univ : Finset (Fin s)).powerset, ∏ i ∈ T, a i := by
        rw [Finset.powerset_univ]; exact Finset.sum_congr rfl fun T _ => hmul T
    _ = ∏ i : Fin s, (1 + a i) := by
        simpa [add_comm] using (Finset.prod_add (fun i : Fin s => a i) (fun _ => (1 : ℝ)) Finset.univ).symm
    _ = if v = w then (2 : ℝ) ^ s else 0 := by
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte, a]
          have h1 : ∀ i : Fin s,
              1 + (if v i then (-1 : ℝ) else 1) * (if v i then (-1 : ℝ) else 1) = 2 := by
            intro i; by_cases h : v i <;> simp [h] <;> norm_num
          calc ∏ i : Fin s, (1 + (if v i then (-1 : ℝ) else 1) * (if v i then (-1 : ℝ) else 1))
              = ∏ _i : Fin s, (2 : ℝ) := Finset.prod_congr rfl fun i _ => h1 i
            _ = (2 : ℝ) ^ s := by simp
        · simp only [hvw, ↓reduceIte]
          have hex : ∃ i : Fin s, v i ≠ w i := by
            by_contra hall; push Not at hall; exact hvw (funext hall)
          obtain ⟨i, hi⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [a]
          cases hv : v i <;> cases hw : w i <;> simp_all

/-- Exact finite Parseval identity on `{0, 1} ^ s`. -/
theorem walsh_parseval {s : ℕ} (g : (Fin s → Bool) → ℝ) :
    ∑ T : Finset (Fin s), (walshCoeff g T) ^ 2 = (2 : ℝ) ^ s * ∑ v : Fin s → Bool, (g v) ^ 2 := by
  have hexpand : ∀ T : Finset (Fin s),
      (walshCoeff g T) ^ 2 =
        ∑ v : Fin s → Bool, ∑ w : Fin s → Bool,
          g v * g w * (walshChar T v * walshChar T w) := fun T => by
    unfold walshCoeff
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  calc ∑ T : Finset (Fin s), (walshCoeff g T) ^ 2
      = ∑ T : Finset (Fin s), ∑ v : Fin s → Bool, ∑ w : Fin s → Bool,
          g v * g w * (walshChar T v * walshChar T w) :=
        Finset.sum_congr rfl fun T _ => hexpand T
    _ = ∑ v : Fin s → Bool, ∑ w : Fin s → Bool,
          g v * g w * ∑ T : Finset (Fin s), walshChar T v * walshChar T w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ v : Fin s → Bool, ∑ w : Fin s → Bool,
          g v * g w * (if v = w then (2 : ℝ) ^ s else 0) :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [sum_walshChar_mul_eq]
    _ = (2 : ℝ) ^ s * ∑ v : Fin s → Bool, (g v) ^ 2 := by
        simp [sq, Finset.mul_sum, mul_comm]

/-- For `T ≠ ∅`, `walshChar T` sums to zero over `{0, 1} ^ s`. -/
theorem sum_walshChar_eq_zero_of_nonempty {s : ℕ} {T : Finset (Fin s)} (hT : T.Nonempty) :
    ∑ v : Fin s → Bool, walshChar T v = 0 := by
  obtain ⟨i0, hi0⟩ := hT
  have hflip : ∑ v : Fin s → Bool, walshChar T (Function.update v i0 (!(v i0))) =
      - ∑ v : Fin s → Bool, walshChar T v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold walshChar
    rw [← Finset.mul_prod_erase T _ hi0, ← Finset.mul_prod_erase T _ hi0]
    have hrest : ∏ i ∈ T.erase i0, (if Function.update v i0 (!(v i0)) i then (-1 : ℝ) else 1) =
        ∏ i ∈ T.erase i0, (if v i then (-1 : ℝ) else 1) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, Function.update_self]
    cases hv : v i0 <;> simp
  let e : (Fin s → Bool) ≃ (Fin s → Bool) :=
    { toFun := fun v => Function.update v i0 (!(v i0))
      invFun := fun v => Function.update v i0 (!(v i0))
      left_inv := fun v => by funext i; by_cases h : i = i0 <;> simp [h]
      right_inv := fun v => by funext i; by_cases h : i = i0 <;> simp [h] }
  have heq : ∑ v : Fin s → Bool, walshChar T (e v) = ∑ v : Fin s → Bool, walshChar T v :=
    Equiv.sum_comp e (walshChar T)
  change ∑ v : Fin s → Bool, walshChar T (e v) = - ∑ v : Fin s → Bool, walshChar T v at hflip
  linarith

/-- Exact Fourier-orthogonality to TV inequality on `{0, 1} ^ s`:
`tvDistUnif μ <= (1 / 2) * √(∑_{T ≠ ∅} (walshCoeff μ T) ^ 2)`. -/
theorem tvDistUnif_le_half_sqrt_walsh {s : ℕ} {μ : (Fin s → Bool) → ℝ}
    (hsum : ∑ v : Fin s → Bool, μ v = 1) :
    tvDistUnif μ ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (walshCoeff μ T) ^ 2) := by
  let g : (Fin s → Bool) → ℝ := fun v => μ v - 1 / (2 : ℝ) ^ s
  have hzero : walshCoeff g ∅ = 0 := by
    simp only [walshCoeff, walshChar, Finset.prod_empty, mul_one, g, Finset.sum_sub_distrib,
      hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    field_simp [h2]
    ring
  have hcoeff_eq : ∀ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      walshCoeff g T = walshCoeff μ T := fun T hT => by
    have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
    simp only [walshCoeff, g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_walshChar_eq_zero_of_nonempty hne, mul_zero, sub_zero]
  have hparseval : (2 : ℝ) ^ s * ∑ v : Fin s → Bool, (g v) ^ 2 =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, (walshCoeff μ T) ^ 2 := by
    rw [← walsh_parseval g, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin s))),
      hzero, sq, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun T hT => by rw [hcoeff_eq T hT]
  have hcs : (∑ v : Fin s → Bool, |g v|) ^ 2 ≤
      ((Finset.univ : Finset (Fin s → Bool)).card : ℝ) * ∑ v : Fin s → Bool, (g v) ^ 2 := by
    simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s → Bool)))
      (f := fun v => |g v|)
  have hcard : ((Finset.univ : Finset (Fin s → Bool)).card : ℝ) = (2 : ℝ) ^ s := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hsq : (∑ v : Fin s → Bool, |g v|) ^ 2 ≤
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, (walshCoeff μ T) ^ 2 := by
    rw [hcard] at hcs
    exact hcs.trans_eq hparseval
  have hsqrt : ∑ v : Fin s → Bool, |g v| ≤
      Real.sqrt (∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, (walshCoeff μ T) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  unfold tvDistUnif
  linarith

/-! ## 3. Conditional Super-Cramér Fourier-Orthogonality Upgrade Interface (`PT #341` Hook) -/

/-- Exact empirical mass identity for any continuation event `E ⊆ {0, 1} ^ s`. -/
theorem empirical_event_card_eq_sum {s : ℕ} (S : Finset ℕ) (V : ℕ → (Fin s → Bool))
    (E : Finset (Fin s → Bool)) :
    ((S.filter (fun x => V x ∈ E)).card : ℝ) =
      ∑ v ∈ E, ((S.filter (fun x => V x = v)).card : ℝ) := by
  have hbi : S.filter (fun x => V x ∈ E) = E.biUnion (fun v => S.filter (fun x => V x = v)) := by
    ext x; simp [and_comm]
  have hdisj : Set.PairwiseDisjoint (E : Set (Fin s → Bool)) (fun v => S.filter (fun x => V x = v)) :=
    fun v _ w _ hvw => Finset.disjoint_left.mpr fun x h1 h2 =>
      hvw ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbi, Finset.card_biUnion hdisj]
  push_cast
  rfl

/-- The empirical law on any nonempty finite set sums to `1`. -/
theorem sum_empiricalLaw_eq_one {s : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (V : ℕ → (Fin s → Bool)) :
    ∑ v : Fin s → Bool, empiricalLaw S V v = 1 := by
  have hpos : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  unfold empiricalLaw
  rw [← Finset.sum_div, ← empirical_event_card_eq_sum S V Finset.univ]
  have hfilt : S.filter (fun x => V x ∈ Finset.univ) = S := by ext x; simp
  rw [hfilt, div_self hpos]

/-- Explicit multiplicative compression factor for an `s`-bit lookahead at TV error `delta`. -/
noncomputable def superCramerFactor (s : ℕ) (delta : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) + delta

/-- Strict super-Cramér contraction (`superCramerFactor s delta < 1`) whenever
`delta < 1 - 2 ^ (-cramerPowerSavingCeiling * s)`. -/
theorem superCramerFactor_lt_one {s : ℕ} {delta : ℝ}
    (hδ : delta < 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ)))) :
    superCramerFactor s delta < 1 := by
  unfold superCramerFactor
  linarith

/-- One-step conditional super-Cramér upgrade from any TV bound `delta` on the next `s` parity
bits `nextParityBitsC c h s` conditioned on `S`. -/
theorem conditional_superCramer_step_from_tv
    {c h s : ℕ} {S : Finset ℕ} {delta : ℝ} (_hδ0 : 0 ≤ delta)
    (htv : S.Nonempty → tvDistUnif (empiricalLaw S (nextParityBitsC c h s)) ≤ delta) :
    ((S.filter (fun x => (s : ℝ) / logTwoThree ≤
        (oddCountC c (orbitC c h x) s : ℝ))).card : ℝ) ≤
      superCramerFactor s delta * (S.card : ℝ) := by
  by_cases hS : S.Nonempty
  · let A : Finset (Fin s → Bool) :=
      Finset.univ.filter (fun v => (s : ℝ) / logTwoThree ≤ (boolWordWeight v : ℝ))
    have hfilt : S.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c h x) s : ℝ)) =
        S.filter (fun x => nextParityBitsC c h s x ∈ A) := by
      ext x
      simp [A, nextParityBitsC, boolWordWeight_boolParityWordC]
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    have hprob := abs_sum_sub_unif_le_tv (sum_empiricalLaw_eq_one hS (nextParityBitsC c h s)) A
    have hsum_eq : ∑ v ∈ A, empiricalLaw S (nextParityBitsC c h s) v =
        ((S.filter (fun x => nextParityBitsC c h s x ∈ A)).card : ℝ) / (S.card : ℝ) := by
      unfold empiricalLaw
      rw [← Finset.sum_div, ← empirical_event_card_eq_sum]
    have hratio : ((S.filter (fun x => nextParityBitsC c h s x ∈ A)).card : ℝ) / (S.card : ℝ) ≤
        (A.card : ℝ) / (2 : ℝ) ^ s + delta := by
      rw [hsum_eq] at hprob
      linarith [(abs_le.mp hprob).2, htv hS]
    have hA_le : (A.card : ℝ) / (2 : ℝ) ^ s ≤
        (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) := by
      have hcard := card_boolWords_cramer_le s
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
      calc (A.card : ℝ)
          ≤ (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (s : ℝ)) := hcard
        _ = (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) * (2 : ℝ) ^ s := by
            rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
    rw [hfilt]
    have hfin := hratio.trans (add_le_add_left hA_le delta)
    rw [div_le_iff₀ hScard_pos] at hfin
    simpa [superCramerFactor] using hfin
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- **Conditional Super-Cramér Fourier-Orthogonality Upgrade Interface (`PT #340` → `PT #341`)**:
For every odd `c >= 1` (`3 ∤ c`), every translate `x0 : ℕ`, every chunk depth `J >= 1` (`h = n * J`),
every lookahead `s`, and every explicit non-negative `delta < 1 - 2 ^ (-cramerPowerSavingCeiling * s)`:
if the empirical law of the next `s` parity bits `V_s` conditioned on `S := multiChunkSurvivingC`
satisfies the Walsh-Fourier `L^2` bound `∑_{T ≠ ∅} (walshCoeff μ T)^2 <= 4 * delta^2` (or directly
`tvDistUnif μ <= delta`), then the labelled image count of the `(h + s)`-step surviving set achieves
a strict multiplicative saving `superCramerFactor s delta < 1` over the Cramér envelope
`2 ^ (shift 1) * 2 ^ ((1 - cramerPowerSavingCeiling) * n)`, uniformly over all `x0 : ℕ`. -/
theorem conditional_superCramer_upgrade_from_walsh_uniform
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (n J s x0 : ℕ) (hJ : 1 ≤ J) (shift : ℕ → ℝ) (hshift1 : 0 ≤ shift 1)
    {delta : ℝ} (hδ0 : 0 ≤ delta)
    (hδlt : delta < 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))))
    (hwalsh : let S := multiChunkSurvivingC c n J x0 shift
      S.Nonempty →
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (walshCoeff (empiricalLaw S (nextParityBitsC c (n * J) s)) T) ^ 2 ≤ 4 * delta ^ 2) :
    superCramerFactor s delta < 1 ∧
    (labelledImageCountOnC c (n * J + s)
      ((multiChunkSurvivingC c n J x0 shift).filter
        (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (n * J) x) s : ℝ))) : ℝ) ≤
      superCramerFactor s delta *
        ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ))) := by
  have _ := hc3
  let S := multiChunkSurvivingC c n J x0 shift
  have htv : S.Nonempty → tvDistUnif (empiricalLaw S (nextParityBitsC c (n * J) s)) ≤ delta :=
    fun hS => by
      have h1 := tvDistUnif_le_half_sqrt_walsh (sum_empiricalLaw_eq_one hS (nextParityBitsC c (n * J) s))
      have hsq : Real.sqrt (∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          (walshCoeff (empiricalLaw S (nextParityBitsC c (n * J) s)) T) ^ 2) ≤ 2 * delta := by
        calc Real.sqrt _ ≤ Real.sqrt ((2 * delta) ^ 2) :=
              Real.sqrt_le_sqrt ((hwalsh hS).trans_eq (by ring))
          _ = 2 * delta := Real.sqrt_sq (by linarith)
      linarith
  have hstep := conditional_superCramer_step_from_tv hδ0 htv
  have hcard : (labelledImageCountOnC c (n * J + s)
      (S.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (n * J) x) s : ℝ))) : ℝ) ≤
      ((S.filter (fun x => (s : ℝ) / logTwoThree ≤
        (oddCountC c (orbitC c (n * J) x) s : ℝ))).card : ℝ) := by
    exact_mod_cast labelledImageCountOnC_le_card c (n * J + s) _
  have hS_le : (S.card : ℝ) ≤
      (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) := by
    have hsub := Finset.card_le_card (multiChunkSurvivingC_subset_first c n J x0 shift hJ)
    exact (by exact_mod_cast hsub : (S.card : ℝ) ≤ _).trans
      (card_survivingAboveC_shifted_le_cramer hc n x0 hshift1)
  have hfac_nn : 0 ≤ superCramerFactor s delta := by
    unfold superCramerFactor; positivity
  exact ⟨superCramerFactor_lt_one hδlt,
    hcard.trans (hstep.trans (mul_le_mul_of_nonneg_left hS_le hfac_nn))⟩

/-- Multi-block geometric compounding: `r` consecutive `s`-bit lookahead steps each with TV error
at most `delta` compound to `(superCramerFactor s delta) ^ r`. -/
theorem conditional_superCramer_multiblock_compounding
    {c h0 s : ℕ} {S0 : Finset ℕ} {delta : ℝ} (hδ0 : 0 ≤ delta)
    (r : ℕ)
    (htv : ∀ j : ℕ, j < r →
      let Sj := S0.filter (fun x => ∀ i : ℕ, i < j →
        (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (h0 + i * s) x) s : ℝ))
      Sj.Nonempty → tvDistUnif (empiricalLaw Sj (nextParityBitsC c (h0 + j * s) s)) ≤ delta) :
    ((S0.filter (fun x => ∀ i : ℕ, i < r →
        (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (h0 + i * s) x) s : ℝ))).card : ℝ) ≤
      (superCramerFactor s delta) ^ r * (S0.card : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let Sr := S0.filter (fun x => ∀ i : ℕ, i < r →
      (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (h0 + i * s) x) s : ℝ))
    have hsplit : S0.filter (fun x => ∀ i : ℕ, i < r + 1 →
        (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (h0 + i * s) x) s : ℝ)) =
      Sr.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (h0 + r * s) x) s : ℝ)) := by
      ext x; simp only [Sr, Finset.mem_filter]
      constructor
      · intro ⟨hx, hall⟩; exact ⟨⟨hx, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall r (Nat.lt_succ_self r)⟩
      · intro ⟨⟨hx, hall⟩, hlast⟩
        exact ⟨hx, fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact hall i h
          · exact hlast⟩
    rw [hsplit]
    have hstep := conditional_superCramer_step_from_tv hδ0 (htv r (Nat.lt_succ_self r))
    have hih := ih (fun j hj => htv j (Nat.lt_succ_of_lt hj))
    have hfac_nn : 0 ≤ superCramerFactor s delta := by unfold superCramerFactor; positivity
    calc ((Sr.filter _).card : ℝ)
        ≤ superCramerFactor s delta * (Sr.card : ℝ) := hstep
      _ ≤ superCramerFactor s delta * ((superCramerFactor s delta) ^ r * (S0.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hih hfac_nn
      _ = (superCramerFactor s delta) ^ (r + 1) * (S0.card : ℝ) := by rw [pow_succ]; ring

/-! ## 4. Concrete Non-Vacuity & Sharpness Witnesses (`3n + 1` and `3n + 5`, Pure-Kernel Verification) -/

/-- Concrete `c = 1` (`3n + 1`) and `c = 5` (`3n + 5`) non-vacuity and sharpness witnesses. -/
theorem pt340_nonvacuity_and_sharpness_witnesses :
    Function.Bijective (intervalParityWordC 1 4 100) ∧
    Function.Bijective (intervalParityWordC 5 4 100) ∧
    labelledImageCountC 1 2 0 4 = 4 ∧
    labelledImageCountC 5 2 0 4 = 4 ∧
    (0 < superCramerFactor 1 (1 / 100) ∧ superCramerFactor 1 (1 / 100) < 1) ∧
    (orbitC 1 2 1 = 1 ∧ orbitC 5 5 19 = 19) := by
  have hc1 : (1 : ℕ) % 2 = 1 := by decide
  have hc5 : (5 : ℕ) % 2 = 1 := by decide
  have hρ_pos : 0 < superCramerFactor 1 (1 / 100) := by unfold superCramerFactor; positivity
  have hρ_lt1 : superCramerFactor 1 (1 / 100) < 1 := by
    apply superCramerFactor_lt_one
    have hbound : (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (1 : ℝ))) ≤
        Real.exp (-(5 / 100 * Real.log 2)) := by
      rw [mul_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc : (5 / 100 : ℝ) < cramerPowerSavingCeiling :=
        lt_of_lt_of_le (by norm_num) cramerPowerSavingCeiling_rational_bounds.1
      nlinarith
    have hexp : Real.exp (-(5 / 100 * Real.log 2)) < (99 / 100 : ℝ) := by
      have hlog : Real.log (99 / 100 : ℝ) > -(5 / 100 * Real.log 2) := by
        have hl2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [log_two_artanh_bounds.1]
        have h99 : (-(1 / 99 : ℝ)) ≤ Real.log (99 / 100 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
          rw [show (100 / 99 : ℝ) = (99 / 100 : ℝ)⁻¹ by norm_num, Real.log_inv] at this
          linarith
        linarith
      calc Real.exp (-(5 / 100 * Real.log 2))
          < Real.exp (Real.log (99 / 100 : ℝ)) := Real.exp_lt_exp.mpr hlog
        _ = 99 / 100 := Real.exp_log (by norm_num)
    linarith
  refine ⟨intervalParityWordC_bijective hc1 4 100,
    intervalParityWordC_bijective hc5 4 100,
    by decide, by decide, ⟨hρ_pos, hρ_lt1⟩, by decide, by decide⟩

/-! ## 5. Principal Declaration (`PT #340`) -/

/-- Principal Declaration (`PT #340`): bundled unconditional uniform-in-translate interval
labelled-image compression core for all odd `c >= 1` (`3 ∤ c`), depth-shifted Cramér envelope,
conditional super-Cramér Walsh-Fourier/TV upgrade interface (ready for `PT #341`), and concrete
`3n + 1` / `3n + 5` non-vacuity witnesses. Credits `hailstone_trio` / `rStation collatz_518`.
Closure posture: `collatz_conjecture_closed = false`. -/
theorem pt340_odd_c_interval_compression_and_translate_core :
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n x0 : ℕ, Function.Bijective (intervalParityWordC c n x0)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n x q : ℕ,
      orbitC c n (x + q * 2 ^ n) = orbitC c n x + q * 3 ^ (oddCountC c x n) ∧
      oddCountC c (x + q * 2 ^ n) n = oddCountC c x n) ∧
    (∀ c h x0 n : ℕ, labelledImageCountC c h x0 (2 ^ n) ≤ 2 ^ n) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ n J x0 : ℕ, 1 ≤ J → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
      (labelledImageCountOnC c (n * J) (multiChunkSurvivingC c n J x0 shift) : ℝ) ≤
        (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ n J s x0 : ℕ, 1 ≤ J → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
      ∀ delta : ℝ, 0 ≤ delta →
      delta < 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) →
      (let S := multiChunkSurvivingC c n J x0 shift
       S.Nonempty →
       ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
         (walshCoeff (empiricalLaw S (nextParityBitsC c (n * J) s)) T) ^ 2 ≤ 4 * delta ^ 2) →
      superCramerFactor s delta < 1 ∧
      (labelledImageCountOnC c (n * J + s)
        ((multiChunkSurvivingC c n J x0 shift).filter
          (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (n * J) x) s : ℝ))) : ℝ) ≤
        superCramerFactor s delta *
          ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)))) ∧
    (Function.Bijective (intervalParityWordC 1 4 100) ∧
      Function.Bijective (intervalParityWordC 5 4 100) ∧
      labelledImageCountC 1 2 0 4 = 4 ∧
      labelledImageCountC 5 2 0 4 = 4 ∧
      (0 < superCramerFactor 1 (1 / 100) ∧ superCramerFactor 1 (1 / 100) < 1) ∧
      (orbitC 1 2 1 = 1 ∧ orbitC 5 5 19 = 19)) :=
  ⟨fun hc n x0 => intervalParityWordC_bijective hc n x0,
   fun hc n x q => orbitC_word_translate_exact hc n x q,
   fun c h x0 n => labelledImageCountC_le_two_pow c h x0 n,
   fun hc hc3 n J x0 hJ shift hs1 =>
     multiChunk_interval_compression_cramer_uniform hc hc3 n J x0 hJ shift hs1,
   fun hc hc3 n J s x0 hJ shift hs1 _delta hδ0 hδlt hwalsh =>
     conditional_superCramer_upgrade_from_walsh_uniform hc hc3 n J s x0 hJ shift hs1 hδ0 hδlt hwalsh,
   pt340_nonvacuity_and_sharpness_witnesses⟩

end PostTaoBridge.OddCIntervalCompressionCore

-- <!-- APAF Bioinformatics | OddCIntervalCompressionCore.lean | Approved | 2027-01-01 -->
