/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SchlickeweiOrderedSlackBase
import CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore

/-!
# `2`-Adic Peeling Subspace Non-Degeneracy & Super-Logarithmic Zero-Run Discharge (`#598`)

Synthesises the Round-4 Front-A structural advance building on `#597`,
`TwoAdicValuationPeelingBase`, `OrderedUnitBlockMergeBase`, and `SchlickeweiOrderedSlackBase`:

1. **Pillar 1 (`multirun_pos_offset_height_bound_and_primitive_gcd`):**
   Exact positive-offset coordinate height bound `|X_j| < 2 * 2^{T_d} * q_d` from `#597`'s `d`-step
   run-pair elimination, plus primitive `gcd`-safety preserving odd `y_0` and `max |y_j| ≤ max |X_j|`.
2. **Pillar 2 (`schlickewei_discharges_ordered_slack_system` in `SchlickeweiOrderedSlackBase`):**
   Strong induction on term count `n = cs.length` discharging every ordered `K`-slack system from
   textbook Schlickewei (1977) with **zero** Collatz-specific non-degeneracy hypotheses.
3. **Pillar 3 (`schlickewei_discharges_hblock_and_superlog_zero_runs`):**
   Discharges `#597`'s `hblock` (`A((m+1)d) ≤ 2 A(md) + C'_d` and `S((m+1)d) ≤ S(md) + 2 A(md) + C'_d`)
   yielding `A_n = O_γ(γ^n)` for every `γ > 1` and `k(L) / log L → ∞`.

Scientific scope: `Side A` unconditional `0`-axiom `2`-adic peeling non-degeneracy (Theorems A & B)
and textbook Schlickewei (1977) discharge of `#597`'s `hblock`; explicitly **NOT** a closure of
the open Regime-B aperiodic bulk (`DE-0247`--`DE-0254`).

Principal Declaration (`#598`):
- `two_adic_peeling_subspace_nondegeneracy_and_superlog_zero_run_core`
-/

namespace CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore

/-! ## 1. Positive-Offset Coordinate Height Bound & Primitive `gcd`-Safety -/

/-- **Pillar 1 (`c > 0` Height Bound & Primitive `gcd`-Safety):**
For any `d`-step positive-offset run-pair chain (`c ≥ 1, q₀ ≥ 1, r_i ≥ 1`), every pair summand is
strictly positive, every coordinate satisfies `|X_j| < 2 * 2^{T_d} * q_d`, and dividing any
integer vector with odd `v 0` by its `gcd` yields a primitive vector preserving odd `y 0` and
non-increasing `ℓ∞` height. -/
theorem multirun_pos_offset_height_bound_and_primitive_gcd
    {d : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ}
    (hc : 1 ≤ c) (hq0 : 1 ≤ q 0)
    (hr : ∀ i < d, 1 ≤ r i)
    (hrec : ∀ i < d,
      (2 : ℤ) ^ (r i + u (i + 1)) * q (i + 1) - (3 : ℤ) ^ (u i) * q i =
        c * ((2 : ℤ) ^ (r i) - 1)) :
    let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
    let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
    (0 < (3 : ℤ) ^ U d * q 0 ∧
      (3 : ℤ) ^ U d * q 0 ≤ (2 : ℤ) ^ T d * q d ∧
      ∀ i < d,
        |-(c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i)| <
          |c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i)| ∧
        |c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i)| <
          2 * ((2 : ℤ) ^ T d * q d)) ∧
    (∀ (n : ℕ) (v : Fin (n + 1) → ℤ), v 0 % 2 ≠ 0 →
      let g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
      1 ≤ g ∧ g % 2 = 1 ∧
        (∀ i : Fin (n + 1), v i = (g : ℤ) * (v i / (g : ℤ))) ∧
        (v 0 / (g : ℤ)) % 2 ≠ 0 ∧
        (∀ i : Fin (n + 1), |v i / (g : ℤ)| ≤ |v i|)) := by
  intro U T
  constructor
  · have helim := (multirun_d_step_elimination_and_exact_s_adic_product hrec).1
    dsimp only at helim
    have hterm_pos : ∀ i ∈ Finset.range d,
        0 < c * ((3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1)) := by
      intro i hi
      have hri := hr i (Finset.mem_range.mp hi)
      have h2r : (2 : ℤ) ≤ (2 : ℤ) ^ r i := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hri
      exact mul_pos (by linarith) (mul_pos (mul_pos (by positivity) (by positivity)) (by linarith))
    have hsum_nn : 0 ≤ c * ∑ i ∈ Finset.range d,
        (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_nonneg fun i hi => le_of_lt (hterm_pos i hi)
    have hX0_pos : 0 < (3 : ℤ) ^ U d * q 0 := mul_pos (by positivity) (by linarith)
    refine ⟨hX0_pos, by linarith, fun i hi => ?_⟩
    have hri : 1 ≤ r i := hr i hi
    have h2r : (2 : ℤ) ≤ (2 : ℤ) ^ r i := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hri
    have hbase_pos : 0 < c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i :=
      mul_pos (mul_pos (by linarith) (by positivity)) (by positivity)
    have hneg_abs : |-(c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i)| =
        c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i := by
      rw [abs_neg, abs_of_pos hbase_pos]
    have hpos_eq : c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i) =
        (c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i) * (2 : ℤ) ^ r i := by
      rw [pow_add]; ring
    have hpos_abs : |c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i)| =
        (c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i) * (2 : ℤ) ^ r i := by
      rw [hpos_eq, abs_of_pos (mul_pos hbase_pos (by positivity))]
    have hsingle_le : c * ((3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1)) ≤
        c * ∑ j ∈ Finset.range d,
          (3 : ℤ) ^ (U d - U (j + 1)) * (2 : ℤ) ^ T j * ((2 : ℤ) ^ r j - 1) := by
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (fun j hj => le_of_lt (hterm_pos j hj)) (Finset.mem_range.mpr hi)
    have hdiff_lt : (c * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i) * ((2 : ℤ) ^ r i - 1) <
        (2 : ℤ) ^ T d * q d := by linarith
    refine ⟨by rw [hneg_abs, hpos_abs]; nlinarith, by rw [hpos_abs]; nlinarith⟩
  · intro n v hv0
    dsimp only
    set g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
    have hgv0 : g ∣ (v 0).natAbs := Finset.gcd_dvd (Finset.mem_univ 0)
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hgv0 (Int.natAbs_pos.mpr (by omega))
    have hg_odd : g % 2 = 1 := by
      by_contra hnot
      have h2v0 : 2 ∣ (v 0).natAbs := dvd_trans (by omega : 2 ∣ g) hgv0
      omega
    have hdiv_eq : ∀ i : Fin (n + 1), v i = (g : ℤ) * (v i / (g : ℤ)) := fun i =>
      (Int.mul_ediv_cancel'
        (Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ i)))).symm
    refine ⟨hg_pos, hg_odd, hdiv_eq, ?_, fun i => ?_⟩
    · intro hev
      have hmod : v 0 % 2 = 0 := by rw [hdiv_eq 0, Int.mul_emod, hev]; norm_num
      exact hv0 hmod
    · have habs : |v i| = (g : ℤ) * |v i / (g : ℤ)| := by
        conv_lhs => rw [hdiv_eq i]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (g : ℤ))]
      rw [habs]
      have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
      nlinarith [abs_nonneg (v i / (g : ℤ))]

/-! ## 2. Discharge of `#597`'s `hblock`, `A_n = O_γ(γ^n)`, & `k(L) / log L → ∞` -/

/-- **Pillar 3 (Textbook Schlickewei Discharges `#597`'s `hblock` -> `A_n = O_γ(γ^n)` & `k(L) / log L → ∞`):**
From any fixed-`d` `ε = 1/20` ordered-system horizon bound
`(19/20) * (u(md) + T_d) ≤ A(md) + (1/20) * A((m+1)d) + C_d`, both `#597`'s `hblock` inequalities
follow unconditionally, yielding `A_n = O_γ(γ^n)` for every `γ > 1` and `k(L) / log L → ∞`. -/
theorem schlickewei_discharges_hblock_and_superlog_zero_runs
    (A S u r δ : ℕ → ℝ) (hA0 : 0 ≤ A 0) (hS0 : 0 ≤ S 0)
    (hAn : ∀ j : ℕ, 0 ≤ A j)
    (hu0 : ∀ j : ℕ, 0 ≤ u j) (huA : ∀ j : ℕ, u j ≤ A j)
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hδ1 : ∀ j : ℕ, δ j ≤ 1)
    (hstepA : ∀ j : ℕ, A (j + 1) = A j + (Real.log 3 / Real.log 2 - 1) * u j - r j + δ j)
    (hstepS : ∀ j : ℕ, S (j + 1) = S j + r j + u (j + 1))
    (hsub_block : ∀ d : ℕ, 1 ≤ d → ∃ C_d : ℝ, 0 ≤ C_d ∧
      ∀ m : ℕ,
        (19 / 20 : ℝ) * (u (m * d) + ∑ i ∈ Finset.range d, (r (m * d + i) + u (m * d + i + 1))) ≤
          A (m * d) + (1 / 20 : ℝ) * A ((m + 1) * d) + C_d) :
    (∀ d : ℕ, 1 ≤ d → ∃ C'_d : ℝ, 0 ≤ C'_d ∧
      (∀ m : ℕ, A ((m + 1) * d) ≤ 2 * A (m * d) + C'_d) ∧
      (∀ m : ℕ, S ((m + 1) * d) ≤ S (m * d) + 2 * A (m * d) + C'_d)) ∧
    (∀ γ : ℝ, 1 < γ → ∃ C_γ : ℝ, 0 ≤ C_γ ∧ ∀ n : ℕ, A n ≤ C_γ * γ ^ n) ∧
    (∀ K : ℝ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (L : ℝ) (M d : ℕ), L₀ ≤ L → d = Nat.ceil (max 0 K) + 1 →
        L ≤ S (M * d) → K * (Real.log L / Real.log 2) ≤ ((M * d : ℕ) : ℝ)) := by
  set α : ℝ := Real.log 3 / Real.log 2
  set β : ℝ := α - 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt_32 : (3 / 2 : ℝ) < α := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have hlg := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg; linarith
  have hα_lt : α < (16 / 10 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have hlg := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg; linarith
  have hα_gt : (1 : ℝ) < α := by linarith
  have hβ_gt : (1 / 2 : ℝ) < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt : β < 6 / 10 := by linarith
  have hA_tel : ∀ (d m : ℕ),
      A ((m + 1) * d) - A (m * d) ≤ β * (∑ i ∈ Finset.range d, u (m * d + i)) + (d : ℝ) := by
    intro d m
    have htel : ∀ k : ℕ,
        A (m * d + k) - A (m * d) ≤ β * (∑ i ∈ Finset.range k, u (m * d + i)) + (k : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
          have hs := hstepA (m * d + k); have hd := hδ1 (m * d + k); have hrk := hr0 (m * d + k)
          rw [show m * d + (k + 1) = (m * d + k) + 1 by omega, Finset.sum_range_succ]
          push_cast; linarith
    simpa [show (m + 1) * d = m * d + d by ring] using htel d
  have hS_tel : ∀ (d m : ℕ),
      S ((m + 1) * d) - S (m * d) =
        ∑ i ∈ Finset.range d, (r (m * d + i) + u (m * d + i + 1)) := by
    intro d m
    have htel : ∀ k : ℕ,
        S (m * d + k) - S (m * d) = ∑ i ∈ Finset.range k, (r (m * d + i) + u (m * d + i + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
          rw [show m * d + (k + 1) = (m * d + k) + 1 by omega, Finset.sum_range_succ]
          linarith [hstepS (m * d + k)]
    simpa [show (m + 1) * d = m * d + d by ring] using htel d
  have hsum_u_le : ∀ (d m : ℕ), 1 ≤ d →
      ∑ i ∈ Finset.range d, u (m * d + i) ≤
        u (m * d) + ∑ i ∈ Finset.range d, (r (m * d + i) + u (m * d + i + 1)) := by
    intro d m hd
    cases d with
    | zero => omega
    | succ d' =>
        have hshift : ∑ i ∈ Finset.range (d' + 1), u (m * (d' + 1) + i) =
            u (m * (d' + 1)) + ∑ i ∈ Finset.range d', u (m * (d' + 1) + i + 1) := by
          rw [Finset.sum_range_succ', add_zero, add_comm]
          simp only [add_assoc]
        have hle_tail : ∑ i ∈ Finset.range d', u (m * (d' + 1) + i + 1) ≤
            ∑ i ∈ Finset.range (d' + 1), (r (m * (d' + 1) + i) + u (m * (d' + 1) + i + 1)) := by
          rw [Finset.sum_range_succ]
          have h1 : ∑ i ∈ Finset.range d', u (m * (d' + 1) + i + 1) ≤
              ∑ i ∈ Finset.range d', (r (m * (d' + 1) + i) + u (m * (d' + 1) + i + 1)) :=
            Finset.sum_le_sum fun i _ => by linarith [hr0 (m * (d' + 1) + i)]
          linarith [hr0 (m * (d' + 1) + d'), hu0 (m * (d' + 1) + d' + 1)]
        linarith
  have hblock : ∀ d : ℕ, 1 ≤ d → ∃ C'_d : ℝ, 0 ≤ C'_d ∧
      (∀ m : ℕ, A ((m + 1) * d) ≤ 2 * A (m * d) + C'_d) ∧
      (∀ m : ℕ, S ((m + 1) * d) ≤ S (m * d) + 2 * A (m * d) + C'_d) := by
    intro d hd
    obtain ⟨C_d, hCd_nn, hsub⟩ := hsub_block d hd
    refine ⟨2 * C_d + 2 * (d : ℝ), by positivity, fun m => ?_, fun m => ?_⟩
    · nlinarith [hA_tel d m, hsum_u_le d m hd, hsub m, hAn (m * d), hAn ((m + 1) * d)]
    · nlinarith [hS_tel d m, hA_tel d m, hsum_u_le d m hd, hsub m, hu0 (m * d),
        hAn (m * d), hAn ((m + 1) * d)]
  refine ⟨hblock, ?_, fixed_d_subspace_forces_superlogarithmic_zero_runs A S hA0 hS0 hblock⟩
  intro γ hγ
  have hinv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  obtain ⟨d₀, hd₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)) hinv_lt
  let d : ℕ := max 1 d₀
  have hd_ge1 : 1 ≤ d := le_max_left 1 d₀
  have h2_lt_γd : (2 : ℝ) ≤ γ ^ d := by
    have hlt : (γ⁻¹) ^ d < (1 / 2 : ℝ) := lt_of_le_of_lt
      (pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith)) hinv_lt.le (le_max_right 1 d₀)) hd₀
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (by positivity : 0 < γ ^ d) (by norm_num)] at hlt
    linarith
  obtain ⟨C'_d, hCd_nn, hAb, _⟩ := hblock d hd_ge1
  have hA_mul : ∀ m : ℕ, A (m * d) ≤ (A 0 + C'_d) * (2 : ℝ) ^ m := by
    intro m
    have hgen : ∀ m : ℕ, A (m * d) + C'_d ≤ (A 0 + C'_d) * (2 : ℝ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ]; linarith [hAb m]
    linarith [hgen m]
  have hA_1step : ∀ j : ℕ, A (j + 1) + 2 ≤ α * (A j + 2) := fun j => by
    nlinarith [hstepA j, huA j, hr0 j, hδ1 j, hAn j, hβ_gt]
  have hA_rem : ∀ m k : ℕ, A (m * d + k) ≤ α ^ k * (A (m * d) + 2) := fun m k => by
    have hgen : ∀ k : ℕ, A (m * d + k) + 2 ≤ α ^ k * (A (m * d) + 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show m * d + (k + 1) = (m * d + k) + 1 by omega, pow_succ]
          nlinarith [hA_1step (m * d + k), ih, hα_gt]
    linarith [hgen k]
  set C_γ : ℝ := α ^ d * (A 0 + C'_d + 2)
  refine ⟨C_γ, by positivity, fun n => ?_⟩
  let m : ℕ := n / d
  let k : ℕ := n % d
  have hdiv : m * d + k = n := by rw [mul_comm]; exact Nat.div_add_mod n d
  have hk_lt : k ≤ d := le_of_lt (Nat.mod_lt n (by omega))
  have h3 : (2 : ℝ) ^ m ≤ γ ^ (m * d) := by
    calc (2 : ℝ) ^ m ≤ (γ ^ d) ^ m := pow_le_pow_left₀ (by norm_num) h2_lt_γd m
      _ = γ ^ (m * d) := by rw [← pow_mul, mul_comm]
  have h4 : γ ^ (m * d) ≤ γ ^ (m * d + k) := pow_le_pow_right₀ hγ.le (by omega)
  have h5 : α ^ k ≤ α ^ d := pow_le_pow_right₀ hα_gt.le hk_lt
  have hm_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  rw [← hdiv]
  calc A (m * d + k)
      ≤ α ^ k * (A (m * d) + 2) := hA_rem m k
    _ ≤ α ^ d * ((A 0 + C'_d) * (2 : ℝ) ^ m + 2) :=
        mul_le_mul h5 (by linarith [hA_mul m]) (by linarith [hAn (m * d)]) (by positivity)
    _ ≤ α ^ d * ((A 0 + C'_d + 2) * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hm_ge1]) (by positivity)
    _ = C_γ * (2 : ℝ) ^ m := by ring
    _ ≤ C_γ * γ ^ (m * d) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ C_γ * γ ^ (m * d + k) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ## 3. Principal Declaration (`#598`) -/

/-- **Principal Declaration (`#598`):** Elementary `2`-adic valuation peeling non-degeneracy
(Theorems A & B, `0` axioms), exact `c > 0` coordinate height bound and primitive `gcd`-safety,
and textbook Schlickewei (1977) discharge of `#597`'s `hblock` yielding `A_n = O_γ(γ^n)` for every
`γ > 1` and `k(L) / log L → ∞`. -/
theorem two_adic_peeling_subspace_nondegeneracy_and_superlog_zero_run_core :
    (∀ (cs : List ℤ) (K : ℕ), cs ≠ [] → (∀ c ∈ cs, c ≠ 0) →
      ∃ M : ℕ, ∀ (T : ℕ) (rhs : ℤ) (ts : List OrderedUnitTerm),
        ts.map (·.coeff) = cs → IsOrderedSlack K T ts → rhs ≠ 0 →
        unitSum ts = (2 : ℤ) ^ T * rhs →
        ∃ hl : ts.length - 1 < ts.length,
          (2 : ℤ) ^ (T - (ts[ts.length - 1]'hl).E) * |rhs| ≤ M) ∧
    (∀ (cs : List ℤ) (K : ℕ), cs ≠ [] → (∀ c ∈ cs, c ≠ 0) →
      ∃ M : ℕ, ∀ (T : ℕ) (ts : List OrderedUnitTerm),
        ts.map (·.coeff) = cs → IsOrderedSlack K T ts → unitSum ts = 0 →
        ∃ m : ℕ, 2 ≤ m ∧ m ≤ ts.length ∧ unitSum (ts.take m) = 0 ∧
          (∃ (h0 : 0 < ts.length) (hm : m - 1 < ts.length),
            (ts[m - 1]'hm).E - (ts[0]'h0).E ≤ M ∧
            (ts[0]'h0).e - (ts[m - 1]'hm).e ≤ M)) ∧
    (SchlickeweiSAdicSubspaceProp →
      ∀ (cs : List ℤ) (K : ℕ) (B_ht ε : ℝ),
        cs ≠ [] → (∀ c ∈ cs, c ≠ 0) → 1 ≤ B_ht → 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (T : ℕ) (X₀ q_d q₀ : ℤ) (ts : List OrderedUnitTerm),
            1 ≤ T → X₀ % 2 = 1 → 1 ≤ |q₀| → 1 ≤ |q_d| →
            (∃ e₀ : ℕ, X₀ = (3 : ℤ) ^ e₀ * q₀) →
            ts.map (·.coeff) = cs → IsOrderedSlack K T ts →
            (∀ h : 0 < ts.length, (ts[0]'h).E = 0) →
            X₀ + unitSum ts = (2 : ℤ) ^ T * q_d →
            (∀ t ∈ ts, |(t.eval : ℝ)| ≤ B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) →
            (∃ hl : ts.length - 1 < ts.length,
              ((2 : ℝ) ^ (T - (ts[ts.length - 1]'hl).E)) * |(q_d : ℝ)| ≤ C) ∨
            (2 : ℝ) ^ T ≤ C * |(q₀ : ℝ)| * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε) ∧
    (∀ (A S u r δ : ℕ → ℝ), 0 ≤ A 0 → 0 ≤ S 0 →
      (∀ j, 0 ≤ A j) → (∀ j, 0 ≤ u j) → (∀ j, u j ≤ A j) →
      (∀ j, 0 ≤ r j) → (∀ j, δ j ≤ 1) →
      (∀ j, A (j + 1) = A j + (Real.log 3 / Real.log 2 - 1) * u j - r j + δ j) →
      (∀ j, S (j + 1) = S j + r j + u (j + 1)) →
      (∀ d, 1 ≤ d → ∃ C_d, 0 ≤ C_d ∧
        ∀ m, (19 / 20 : ℝ) * (u (m * d) + ∑ i ∈ Finset.range d, (r (m * d + i) + u (m * d + i + 1))) ≤
          A (m * d) + (1 / 20 : ℝ) * A ((m + 1) * d) + C_d) →
      (∀ γ : ℝ, 1 < γ → ∃ C_γ : ℝ, 0 ≤ C_γ ∧ ∀ n : ℕ, A n ≤ C_γ * γ ^ n) ∧
      (∀ K : ℝ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
        ∀ (L : ℝ) (M d : ℕ), L₀ ≤ L → d = Nat.ceil (max 0 K) + 1 →
          L ≤ S (M * d) → K * (Real.log L / Real.log 2) ≤ ((M * d : ℕ) : ℝ))) :=
  ⟨alpha0_ne_zero_altitude_collapse,
    alpha0_eq_zero_bounded_vanishing_prefix,
    schlickewei_discharges_ordered_slack_system,
    fun A S u r δ hA0 hS0 hAn hu0 huA hr0 hδ1 hsA hsS hsb =>
      (schlickewei_discharges_hblock_and_superlog_zero_runs A S u r δ hA0 hS0 hAn hu0 huA hr0 hδ1
        hsA hsS hsb).2⟩

end

end CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore

/- APAF Bioinformatics | SubspaceNonDegeneracyAndSuperlogZeroRunCore.lean | Approved | 2026-12-19 -/
