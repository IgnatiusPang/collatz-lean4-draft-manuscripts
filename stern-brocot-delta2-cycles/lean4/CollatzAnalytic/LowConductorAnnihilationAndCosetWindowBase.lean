/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
import CollatzAnalytic.HammingSliceOddShellAndVConservationBase
import CollatzAnalytic.DiscreteLogAndShortCharSumBase

/-!
# Unconditional Coset-Window Mellin Clearance (`91.8%` / `93.2%`, `#593` Base 2b)

Proves:
1. Scale-down consistency `e2Pow_scale_down`, `shortCharSum_scale_down`, and
   `dirichletEnergyE_scale_down` across dyadic conductor shells.
2. Exact coset-average bridge `coset_avg_eq_three_pow_sum_even` and master Mellin
   Cauchy-Schwarz clearance theorem `mellin_coset_window_master_le`.
3. Unconditional `μ_B` coset-averaged Wall 1 window bound (`91.82%` bit clearance)
   `sum_odd_window_additiveCosetAvg_le_uncond`.
4. Unconditional Hamming-slice generating energy `V_B` coset-averaged window bound
   (`93.18%` bit clearance) `sum_odd_window_weightedCosetAvgV_le_uncond`.
-/

namespace CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
open CollatzAnalytic.HammingSliceOddShellAndVConservationBase
open CollatzAnalytic.DiscreteLogAndShortCharSumBase

/-! ## 1. Dyadic Conductor Scale-Down & Master Coset-Window Mellin Bound -/

lemma e2Pow_scale_down {l L x : ℕ} (hlL : l ≤ L) :
    e2Pow L (x * 2 ^ (L - l)) = e2Pow l x := by
  have h2L : 2 ^ L = 2 ^ l * 2 ^ (L - l) := by rw [← pow_add]; congr 1; omega
  have h2Lc : ((2 ^ L : ℕ) : ℂ) = ((2 ^ l : ℕ) : ℂ) * ((2 ^ (L - l) : ℕ) : ℂ) := by
    exact_mod_cast h2L
  have hnz : ((2 ^ (L - l) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  unfold e2Pow; rw [Nat.cast_mul, h2Lc]; congr 1
  field_simp [hnz]

theorem shortCharSum_scale_down {k l L u : ℕ} (hl : 1 ≤ l) (hlL : l ≤ L) :
    shortCharSum k L (u * 2 ^ (L - l)) = shortCharSum k l u := by
  unfold shortCharSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show u * 2 ^ (L - l) * dlogMod L (2 * j + 1) =
      (u * dlogMod L (2 * j + 1)) * 2 ^ (L - l) by ring, e2Pow_scale_down hlL]
  refine e2Pow_congr ?_
  rw [dlogMod_proj hl hlL ⟨j, rfl⟩, Nat.mul_mod, Nat.mul_mod u (dlogMod L (2 * j + 1) % 2 ^ l),
    Nat.mod_mod]

theorem dirichletEnergyE_scale_down {p : ℝ} {B l L u : ℕ} (hlL : l ≤ L) :
    dirichletEnergyE p B L (u * 2 ^ (L - l)) = dirichletEnergyE p B l u := by
  unfold dirichletEnergyE
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show u * 2 ^ (L - l) * m = (u * m) * 2 ^ (L - l) by ring, e2Pow_scale_down hlL]

private lemma sum_range_shift_mod_eq (N a : ℕ) (ha : a < N) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range N, f ((a + t) % N)) = ∑ t ∈ Finset.range N, f t := by
  have hmod : ∀ x : ℕ, x < N → (a + x) % N = if a + x < N then a + x else a + x - N := by
    intro x hx
    by_cases h : a + x < N
    · simp [Nat.mod_eq_of_lt h, h]
    · simp only [h, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine Finset.sum_bij (fun t _ => (a + t) % N)
    (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun t₁ ht₁ t₂ ht₂ heq => ?_) (fun t' ht' => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_range] at ht₁ ht₂
    have hm : (a + t₁) % N = (a + t₂) % N := heq
    rw [hmod t₁ ht₁, hmod t₂ ht₂] at hm
    split_ifs at hm <;> omega
  · rw [Finset.mem_range] at ht'
    by_cases hle : a ≤ t'
    · exact ⟨t' - a, Finset.mem_range.mpr (by omega), by
        rw [Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt ht']⟩
    · refine ⟨N + t' - a, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show a + (N + t' - a) = t' + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht']

theorem coset_avg_eq_three_pow_sum_even (B L r : ℕ) (hL : 1 ≤ L) (hLB : L + 2 ≤ B)
    (hr : Odd r) (h : ZMod (2 ^ B) → ℝ) (heven : ∀ x, h (-x) = h x) :
    (∑ j ∈ Finset.range (2 ^ (B - L - 2)),
        h ((r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)))) =
      ∑ t ∈ Finset.range (2 ^ (B - 2 - L)),
        h ((3 : ZMod (2 ^ B)) ^ (dlogMod L r + t * 2 ^ L)) := by
  have hexp_eq : B - L - 2 = B - 2 - L := by omega
  rw [← mult_coset_eq_add_coset_zmod B L r hL hLB hr h, hexp_eq]
  have hB3 : 3 ≤ B := by omega
  set B2 := B - 2
  have hB2_pos : 1 ≤ B2 := by omega
  have hB2_add : B2 + 2 = B := by omega
  set m := dlogMod B2 r
  have hm_lt : m < 2 ^ B2 := dlogMod_lt hB2_pos hr
  have hspec := dlogMod_spec hB2_pos hr
  rw [hB2_add] at hspec
  have hstep1 : ∀ t : ℕ,
      h ((r : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ (t * 2 ^ L)) =
        h ((3 : ZMod (2 ^ B)) ^ (m + t * 2 ^ L)) := fun t => by
    rcases hspec with hp | hn
    · rw [hp, ← pow_add]
    · rw [hn, neg_mul, heven, ← pow_add]
  rw [Finset.sum_congr rfl fun t _ => hstep1 t]
  have hproj : dlogMod L r = m % 2 ^ L := dlogMod_proj hL (by omega : L ≤ B2) hr
  have hm_eq : m = dlogMod L r + (m / 2 ^ L) * 2 ^ L := by
    rw [hproj, add_comm, mul_comm]; exact (Nat.div_add_mod m (2 ^ L)).symm
  set N := 2 ^ (B - 2 - L)
  have hN_pos : 0 < N := by positivity
  have hm_div_lt : m / 2 ^ L < N := by
    have hmul : 2 ^ B2 = 2 ^ L * N := by rw [← pow_add]; congr 1; omega
    exact Nat.div_lt_of_lt_mul (hm_lt.trans_eq hmul)
  have hord : (3 : ZMod (2 ^ B)) ^ 2 ^ B2 = 1 := three_pow_two_pow_eq_one_zmod B hB3
  have hper : ∀ t : ℕ, (3 : ZMod (2 ^ B)) ^ (m + t * 2 ^ L) =
      (3 : ZMod (2 ^ B)) ^ (dlogMod L r + ((m / 2 ^ L + t) % N) * 2 ^ L) := fun t => by
    have hdiv := Nat.div_add_mod (m / 2 ^ L + t) N
    have hpow_add : dlogMod L r + (m / 2 ^ L + t) * 2 ^ L =
        dlogMod L r + ((m / 2 ^ L + t) % N) * 2 ^ L + ((m / 2 ^ L + t) / N) * 2 ^ B2 := by
      have hmul : N * 2 ^ L = 2 ^ B2 := by rw [← pow_add]; congr 1; omega
      calc dlogMod L r + (m / 2 ^ L + t) * 2 ^ L
          = dlogMod L r + (N * ((m / 2 ^ L + t) / N) + (m / 2 ^ L + t) % N) * 2 ^ L := by
              rw [hdiv]
        _ = dlogMod L r + ((m / 2 ^ L + t) % N) * 2 ^ L +
              ((m / 2 ^ L + t) / N) * (N * 2 ^ L) := by ring
        _ = dlogMod L r + ((m / 2 ^ L + t) % N) * 2 ^ L +
              ((m / 2 ^ L + t) / N) * 2 ^ B2 := by rw [hmul]
    conv_lhs =>
      rw [hm_eq, add_assoc, ← add_mul, hpow_add, pow_add,
        mul_comm ((m / 2 ^ L + t) / N) (2 ^ B2), pow_mul, hord, one_pow, mul_one]
  rw [Finset.sum_congr rfl fun t _ => by rw [hper t]]
  exact sum_range_shift_mod_eq N (m / 2 ^ L) hm_div_lt
    (fun t => h ((3 : ZMod (2 ^ B)) ^ (dlogMod L r + t * 2 ^ L)))

private lemma sum_coset_dft_eq (B L : ℕ) (hLB : L + 2 ≤ B) (F : ZMod (2 ^ B) → ℝ) (u : ℕ) :
    (∑ a ∈ Finset.range (2 ^ L),
        ((∑ t ∈ Finset.range (2 ^ (B - 2 - L)),
            F ((3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L)) : ℝ) : ℂ) * e2Pow L (u * a)) =
      ∑ m ∈ Finset.range (2 ^ (B - 2)), (F ((3 : ZMod (2 ^ B)) ^ m) : ℂ) * e2Pow L (u * m) := by
  have hpow : 2 ^ (B - 2) = 2 ^ L * 2 ^ (B - 2 - L) := by rw [← pow_add]; congr 1; omega
  have hswap : ∀ A K (f : ℕ → ℂ), (∑ m ∈ Finset.range (A * K), f m) =
      ∑ a ∈ Finset.range A, ∑ t ∈ Finset.range K, f (a + t * A) := fun A K f => by
    induction K with
    | zero => simp
    | succ K' ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => by rw [mul_comm A K', add_comm (K' * A) a]
  rw [hpow, hswap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg (((F ((3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L)) : ℝ) : ℂ) * ·)
    (e2Pow_congr (by
      rw [show u * (a + t * 2 ^ L) = u * a + (u * t) * 2 ^ L by ring, Nat.add_mul_mod_self_right])).symm

theorem mellin_coset_window_master_le {B L_star k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L_star)
    (hLB : L_star + 2 ≤ B) (F : ZMod (2 ^ B) → ℝ) (heven : ∀ x, F (-x) = F x)
    (E_shell : ℕ → ℕ → ℂ) (main_ub : ℝ) (shell_ub : ℕ → ℝ)
    (hE_eq : ∀ u : ℕ,
      (∑ m ∈ Finset.range (2 ^ (B - 2)),
          (F ((3 : ZMod (2 ^ B)) ^ m) : ℂ) * e2Pow L_star (u * m)) = E_shell L_star u)
    (hE_scale : ∀ l ∈ Finset.Icc k L_star, ∀ u : ℕ,
      E_shell L_star (u * 2 ^ (L_star - l)) = E_shell l u)
    (hmain : (E_shell L_star 0 * ((2 ^ (k - 1) : ℕ) : ℂ)).re ≤ (2 ^ (B - 2) : ℝ) * main_ub)
    (hshell : ∀ l ∈ Finset.Icc k L_star,
      Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖E_shell l (2 * j + 1)‖ ^ 2) *
        Real.sqrt ((2 ^ (l - 1) : ℝ) * (2 ^ (k - 1) : ℝ)) ≤
        (2 ^ (B - 2) : ℝ) * shell_ub l) :
    (∑ j ∈ Finset.range (2 ^ (k - 1)),
      (1 / (2 ^ (B - L_star - 2) : ℝ)) *
        ∑ i ∈ Finset.range (2 ^ (B - L_star - 2)),
          F (((2 * j + 1 : ℕ) : ZMod (2 ^ B)) +
            (i : ZMod (2 ^ B)) * ((2 ^ (L_star + 2) : ℕ) : ZMod (2 ^ B)))) ≤
      main_ub + ∑ l ∈ Finset.Icc k L_star, shell_ub l := by
  have hLs_pos : 1 ≤ L_star := by omega
  let g : ℕ → ℝ := fun a =>
    ∑ t ∈ Finset.range (2 ^ (B - 2 - L_star)), F ((3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L_star))
  have hlhs_eq : (∑ j ∈ Finset.range (2 ^ (k - 1)),
      (1 / (2 ^ (B - L_star - 2) : ℝ)) *
        ∑ i ∈ Finset.range (2 ^ (B - L_star - 2)),
          F (((2 * j + 1 : ℕ) : ZMod (2 ^ B)) +
            (i : ZMod (2 ^ B)) * ((2 ^ (L_star + 2) : ℕ) : ZMod (2 ^ B)))) =
      (1 / (2 ^ (B - 2 - L_star) : ℝ)) *
        ∑ j ∈ Finset.range (2 ^ (k - 1)), g (dlogMod L_star (2 * j + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coset_avg_eq_three_pow_sum_even B L_star (2 * j + 1) hLs_pos hLB ⟨j, rfl⟩ F heven,
      show B - L_star - 2 = B - 2 - L_star by omega]
  rw [hlhs_eq, sum_odd_window_eq_mellin_generic k L_star hLs_pos g]
  have hdft_g : ∀ t : ℕ, (∑ a ∈ Finset.range (2 ^ L_star), (g a : ℂ) * e2Pow L_star (t * a)) =
      E_shell L_star t := fun t => (sum_coset_dft_eq B L_star hLB F t).trans (hE_eq t)
  rw [Finset.sum_congr rfl fun t _ => by rw [hdft_g t], sum_range_dyadic_shells_r L_star]
  have hc0 : shortCharSum k L_star 0 = ((2 ^ (k - 1) : ℕ) : ℂ) := by
    unfold shortCharSum; simp [e2Pow]
  have hzero_shells : ∀ l ∈ Finset.Icc 1 (k - 1),
      (∑ j ∈ Finset.range (2 ^ (l - 1)),
        (E_shell L_star ((2 * j + 1) * 2 ^ (L_star - l)) *
          starRingEnd ℂ (shortCharSum k L_star ((2 * j + 1) * 2 ^ (L_star - l)))).re) = 0 := by
    intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlk⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [shortCharSum_scale_down hl1 (by omega : l ≤ L_star),
      shortCharSum_eq_zero_of_le_pred hk hl1 hlk ⟨j, rfl⟩, map_zero, mul_zero, Complex.zero_re]
  have hIcc_split : Finset.Icc 1 L_star = Finset.Icc 1 (k - 1) ∪ Finset.Icc k L_star := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc k L_star) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a := (Finset.mem_Icc.mp h1).2
    have b := (Finset.mem_Icc.mp h2).1
    omega
  rw [hc0, Complex.conj_natCast, hIcc_split, Finset.sum_union hIcc_disj,
    Finset.sum_eq_zero hzero_shells, zero_add]
  have hshells_le : (∑ l ∈ Finset.Icc k L_star, ∑ j ∈ Finset.range (2 ^ (l - 1)),
      (E_shell L_star ((2 * j + 1) * 2 ^ (L_star - l)) *
        starRingEnd ℂ (shortCharSum k L_star ((2 * j + 1) * 2 ^ (L_star - l)))).re) ≤
      ∑ l ∈ Finset.Icc k L_star, (2 ^ (B - 2) : ℝ) * shell_ub l := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl1 : 1 ≤ l := by have := (Finset.mem_Icc.mp hl).1; omega
    have hlL : l ≤ L_star := (Finset.mem_Icc.mp hl).2
    have hrew : (∑ j ∈ Finset.range (2 ^ (l - 1)),
        (E_shell L_star ((2 * j + 1) * 2 ^ (L_star - l)) *
          starRingEnd ℂ (shortCharSum k L_star ((2 * j + 1) * 2 ^ (L_star - l)))).re) =
        ∑ j ∈ Finset.range (2 ^ (l - 1)),
          (E_shell l (2 * j + 1) * starRingEnd ℂ (shortCharSum k l (2 * j + 1))).re :=
      Finset.sum_congr rfl fun j _ => by
        rw [hE_scale l hl (2 * j + 1), shortCharSum_scale_down hl1 hlL]
    rw [hrew]
    have hcs := sum_re_mul_conj_le_cs (2 ^ (l - 1))
      (fun j => E_shell l (2 * j + 1)) (fun j => shortCharSum k l (2 * j + 1))
    rw [shortCharSum_odd_shell_l2_eq hk (Finset.mem_Icc.mp hl).1] at hcs
    exact hcs.trans (hshell l hl)
  have h2_eq : (2 ^ (B - 2 - L_star) : ℝ) * (2 ^ L_star : ℝ) = (2 ^ (B - 2) : ℝ) := by
    rw [← pow_add]; congr 1; omega
  have h2_pos : (0 : ℝ) < (2 ^ (B - 2) : ℝ) := by positivity
  have hcomb : (E_shell L_star 0 * ((2 ^ (k - 1) : ℕ) : ℂ)).re +
      ∑ l ∈ Finset.Icc k L_star, ∑ j ∈ Finset.range (2 ^ (l - 1)),
        (E_shell L_star ((2 * j + 1) * 2 ^ (L_star - l)) *
          starRingEnd ℂ (shortCharSum k L_star ((2 * j + 1) * 2 ^ (L_star - l)))).re ≤
      (2 ^ (B - 2) : ℝ) * (main_ub + ∑ l ∈ Finset.Icc k L_star, shell_ub l) := by
    calc _ ≤ (2 ^ (B - 2) : ℝ) * main_ub + ∑ l ∈ Finset.Icc k L_star, (2 ^ (B - 2) : ℝ) * shell_ub l :=
          add_le_add hmain hshells_le
      _ = (2 ^ (B - 2) : ℝ) * (main_ub + ∑ l ∈ Finset.Icc k L_star, shell_ub l) := by
          rw [← Finset.mul_sum, mul_add]
  have hmul_nonneg : (0 : ℝ) ≤ 1 / (2 ^ (B - 2) : ℝ) := by positivity
  calc (1 / (2 ^ (B - 2 - L_star) : ℝ)) * ((1 / (2 ^ L_star : ℝ)) * _)
      = (1 / (2 ^ (B - 2) : ℝ)) * _ := by rw [← mul_assoc, div_mul_div_comm, one_mul, h2_eq]
    _ ≤ (1 / (2 ^ (B - 2) : ℝ)) *
          ((2 ^ (B - 2) : ℝ) * (main_ub + ∑ l ∈ Finset.Icc k L_star, shell_ub l)) :=
        mul_le_mul_of_nonneg_left hcomb hmul_nonneg
    _ = main_ub + ∑ l ∈ Finset.Icc k L_star, shell_ub l := by
        have hnz : (2 ^ (B - 2) : ℝ) ≠ 0 := h2_pos.ne'
        field_simp [hnz]

/-! ## 2. Unconditional `μ_B` Coset-Window Bound (`91.82%` Clearance) -/

/-- Coset-averaged Wall 1 energy `additiveCosetAvg p B L r` over `r + j * 2^(L+2)`. -/
def additiveCosetAvg (p : ℝ) (B L r : ℕ) : ℝ :=
  (1 / (2 ^ (B - L - 2) : ℝ)) *
    ∑ j ∈ Finset.range (2 ^ (B - L - 2)),
      ‖muTwoAdic p B ((r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)))‖ ^ 2

/-- Fourth-moment sibling difference `S_4^{diff}(B)` on the odd shell. -/
def s4DiffOdd (p : ℝ) (B : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ (B - 3)),
    (‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 -
      ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))‖ ^ 2) ^ 2

theorem sum_odd_shell_dirichletEnergyE_sq_eq (p : ℝ) (L : ℕ) (hL : 1 ≤ L) :
    (∑ j ∈ Finset.range (2 ^ (L - 1)), ‖dirichletEnergyE p (L + 2) L (2 * j + 1)‖ ^ 2) =
      (2 ^ (L - 1) : ℝ) * s4DiffOdd p (L + 2) := by
  have h1 : (∑ j ∈ Finset.range (2 ^ (L - 1)), ‖dirichletEnergyE p (L + 2) L (2 * j + 1)‖ ^ 2) =
      ∑ j ∈ Finset.range (2 ^ (L - 1)),
        ‖∑ m ∈ Finset.range (2 ^ L),
          ((‖muTwoAdic p (L + 2) ((3 : ZMod (2 ^ (L + 2))) ^ m)‖ ^ 2 : ℝ) : ℂ) *
            e2Pow L ((2 * j + 1) * m)‖ ^ 2 := by
    unfold dirichletEnergyE; rw [show L + 2 - 2 = L by omega]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => ‖z‖ ^ 2)
      (Finset.sum_congr rfl fun m _ => by rw [← Complex.ofReal_pow])
  rw [h1, sum_odd_shell_dft_diff_sq_eq L hL
    (fun m => ‖muTwoAdic p (L + 2) ((3 : ZMod (2 ^ (L + 2))) ^ m)‖ ^ 2)]
  unfold s4DiffOdd; rw [show L + 2 - 3 = L - 1 by omega]

theorem norm_muTwoAdic_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (B : ℕ) (r : ZMod (2 ^ B)), ‖muTwoAdic p B r‖ ≤ 1 := by
  intro B
  induction B with
  | zero =>
      intro r
      have hr0 : r = 0 := by
        have hlt : r.val < 2 ^ 0 := ZMod.val_lt r
        have hv : r.val = 0 := by omega
        rw [← ZMod.natCast_zmod_val r, hv, Nat.cast_zero]
      rw [hr0, muTwoAdic_zero]; norm_num
  | succ B' ih =>
      intro r
      rw [muTwoAdic_succ]
      have h1 : ‖((1 - p : ℝ) : ℂ) * muTwoAdic p B'
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B')) r)‖ ≤ 1 - p := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hp1) (ih _)
      have h2 : ‖((p : ℝ) : ℂ) * addCharB (B' + 1) (-((3 : ZMod (2 ^ (B' + 1)))⁻¹ * r)) *
          muTwoAdic p B' (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B'))
            ((3 : ZMod (2 ^ (B' + 1)))⁻¹ * r))‖ ≤ p := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0, norm_addCharB, mul_one]
        exact mul_le_of_le_one_right hp0 (ih _)
      exact (norm_add_le _ _).trans (by linarith)

theorem norm_mellinLambda_le {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (L u : ℕ) :
    ‖mellinLambda p L u‖ ≤ 2 * (p ^ 2 + (1 - p) ^ 2) := by
  unfold mellinLambda
  have h1 : ‖((2 * (1 - p) ^ 2 : ℝ) : ℂ)‖ = 2 * (1 - p) ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖((2 * p ^ 2 : ℝ) : ℂ) * e2Pow L u‖ = 2 * p ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show ‖e2Pow L u‖ = 1 from by rw [← addCharB_natCast]; exact norm_addCharB L _, mul_one]
  exact (norm_add_le _ _).trans (by linarith)

private lemma sum_odd_mu_three_pow_eq {p : ℝ} {B : ℕ} (hB : 3 ≤ B) :
    (∑ m ∈ Finset.range (2 ^ (B - 2)), ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2) =
      (2 ^ (B - 2) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) := by
  have hbij := odd_shell_pm_three_pow_bij B hB (fun r => ‖muTwoAdic p B r‖ ^ 2)
  have heven : (∑ m ∈ Finset.range (2 ^ (B - 2)),
      (‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 +
        ‖muTwoAdic p B (-((3 : ZMod (2 ^ B)) ^ m))‖ ^ 2)) =
      2 * ∑ m ∈ Finset.range (2 ^ (B - 2)), ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [muTwoAdic_neg_norm]; ring
  have hodd := muTwoAdic_odd_shell_l2_eq p (by omega : 1 ≤ B)
  have h2_sum : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      ‖muTwoAdic p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
      (2 ^ (B - 1) : ℝ) * ((2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1)) := by
    have hnz : (2 ^ (B - 1) : ℝ) ≠ 0 := by positivity
    rw [← hodd]; field_simp [hnz]
  have h2B1 : (2 ^ (B - 1) : ℝ) = 2 * (2 ^ (B - 2) : ℝ) := by
    have hnat : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
      have : B - 1 = (B - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    exact_mod_cast hnat
  rw [hbij, heven] at h2_sum
  rw [h2B1] at h2_sum
  linarith

private lemma sub_sq_le_bound_mul_add {M x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M) : (x - y) ^ 2 ≤ M * (x + y) := by
  by_cases h : y ≤ x
  · have hxy : 0 ≤ x - y := sub_nonneg.mpr h
    have h1 : x - y ≤ M := by linarith
    have h2 : x - y ≤ x + y := by linarith
    nlinarith
  · have hyx : 0 ≤ y - x := by linarith
    have h1 : y - x ≤ M := by linarith
    have h2 : y - x ≤ x + y := by linarith
    nlinarith

private lemma sum_half_split_r (N : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range N, (f m + f (m + N))) = ∑ m ∈ Finset.range (2 * N), f m := by
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [add_comm]

private lemma two_pow_sub_mul_pred_eq_half {B l : ℕ} (hl1 : 1 ≤ l) (hlB : l + 2 ≤ B) :
    (2 : ℝ) ^ (B - l - 2) * (2 ^ (l - 1) : ℝ) = (1 / 2 : ℝ) * (2 ^ (B - 2) : ℝ) := by
  have hnat : 2 * (2 ^ (B - l - 2) * 2 ^ (l - 1)) = 2 ^ (B - 2) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hr : 2 * ((2 : ℝ) ^ (B - l - 2) * (2 ^ (l - 1) : ℝ)) = (2 ^ (B - 2) : ℝ) := by
    exact_mod_cast hnat
  linarith

theorem s4DiffOdd_le_half_odd_shell_l2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {B : ℕ} (hB : 3 ≤ B) :
    s4DiffOdd p B ≤ (1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * (p ^ 2 + (1 - p) ^ 2)) ^ (B - 1) := by
  unfold s4DiffOdd
  have hle_sum : (∑ m ∈ Finset.range (2 ^ (B - 3)),
      (‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 -
        ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))‖ ^ 2) ^ 2) ≤
      ∑ m ∈ Finset.range (2 ^ (B - 3)),
        (‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 +
          ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))‖ ^ 2) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hx1 := norm_muTwoAdic_le_one hp0 hp1 B ((3 : ZMod (2 ^ B)) ^ m)
    have hy1 := norm_muTwoAdic_le_one hp0 hp1 B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))
    have hx2 : ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m))]
    have hy2 : ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3))))]
    simpa [one_mul] using sub_sq_le_bound_mul_add (sq_nonneg _) (sq_nonneg _) hx2 hy2
  have h2nat : 2 ^ (B - 2) = 2 * 2 ^ (B - 3) := by
    have : B - 2 = (B - 3) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsplit := sum_half_split_r (2 ^ (B - 3))
    (fun m => ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2)
  rw [← h2nat, sum_odd_mu_three_pow_eq hB] at hsplit
  rw [hsplit] at hle_sum
  have h2eq : (2 ^ (B - 2) : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (B - 1) := by
    have hnat : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
      have : B - 1 = (B - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hr : (2 ^ (B - 1) : ℝ) = 2 * (2 ^ (B - 2) : ℝ) := by exact_mod_cast hnat
    linarith
  calc _ ≤ (2 ^ (B - 2) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) := hle_sum
    _ = (1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * (p ^ 2 + (1 - p) ^ 2)) ^ (B - 1) := by
        rw [h2eq, mul_pow]; ring

/-- **Unconditional `μ_B` Coset-Averaged Wall 1 Window Bound (`91.82%` Clearance):**
For all `0 ≤ p ≤ 1`, `2 ≤ k ≤ L_star`, and `L_star + 2 ≤ B`, the additive coset-averaged
Wall 1 energy over `r ∈ [1, 2^k)` odd is unconditionally bounded by the zero-mode main term plus
contracting conductor-shell Cauchy-Schwarz errors (`l = k .. L_star`). -/
theorem sum_odd_window_additiveCosetAvg_le_uncond {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B L_star k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L_star) (hLB : L_star + 2 ≤ B) :
    (∑ j ∈ Finset.range (2 ^ (k - 1)), additiveCosetAvg p B L_star (2 * j + 1)) ≤
      (2 ^ (k - 1) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) +
        ∑ l ∈ Finset.Icc k L_star,
          (1 / 2 : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * (p ^ 2 + (1 - p) ^ 2)) ^ (l + 1)) := by
  unfold additiveCosetAvg
  have heven : ∀ x : ZMod (2 ^ B), ‖muTwoAdic p B (-x)‖ ^ 2 = ‖muTwoAdic p B x‖ ^ 2 := fun x => by
    rw [muTwoAdic_neg_norm]
  refine mellin_coset_window_master_le hk hkL hLB (fun x => ‖muTwoAdic p B x‖ ^ 2) heven
    (fun l u => dirichletEnergyE p B l u)
    ((2 ^ (k - 1) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1))
    (fun l => (1 / 2 : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
      Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * (p ^ 2 + (1 - p) ^ 2)) ^ (l + 1)))
    (fun _ => by unfold dirichletEnergyE; simp_rw [← Complex.ofReal_pow])
    (fun l hl u => dirichletEnergyE_scale_down (Finset.mem_Icc.mp hl).2)
    ?_ ?_
  · have h0 : dirichletEnergyE p B L_star 0 =
        (((2 ^ (B - 2) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) : ℝ) : ℂ) := by
      unfold dirichletEnergyE
      simp only [zero_mul, e2Pow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_sum]
      exact congrArg (fun x : ℝ => (x : ℂ)) (sum_odd_mu_three_pow_eq (by omega : 3 ≤ B))
    rw [h0, show ((2 ^ (k - 1) : ℕ) : ℂ) = (((2 ^ (k - 1) : ℕ) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast; nlinarith [le_refl (2 ^ (B - 2) : ℝ)]
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hlk, hlL⟩
    have hl1 : 1 ≤ l := by omega
    have hlB : l + 2 ≤ B := by omega
    set rho := p ^ 2 + (1 - p) ^ 2
    have hrho0 : 0 ≤ rho := by positivity
    have hlam_sq : ∀ j : ℕ, ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2 ≤
        (2 * rho) ^ (2 * (B - l - 2)) * ‖dirichletEnergyE p (l + 2) l (2 * j + 1)‖ ^ 2 := fun j => by
      rw [dirichletEnergyE_eq_lambda_pow_mul p B l (2 * j + 1) hl1 hlB, norm_mul, norm_pow, mul_pow]
      have hlam := norm_mellinLambda_le hp0 hp1 l (2 * j + 1)
      rw [← pow_mul, mul_comm (B - l - 2) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlam _) (sq_nonneg _)
    have hsum_le : (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2) ≤
        (2 * rho) ^ (2 * (B - l - 2)) *
          ((2 ^ (l - 1) : ℝ) * s4DiffOdd p (l + 2)) := by
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (l - 1)),
            (2 * rho) ^ (2 * (B - l - 2)) * ‖dirichletEnergyE p (l + 2) l (2 * j + 1)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hlam_sq j
        _ = (2 * rho) ^ (2 * (B - l - 2)) *
              ∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p (l + 2) l (2 * j + 1)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 * rho) ^ (2 * (B - l - 2)) * ((2 ^ (l - 1) : ℝ) * s4DiffOdd p (l + 2)) := by
            rw [sum_odd_shell_dirichletEnergyE_sq_eq p l hl1]
    have hs4 := s4DiffOdd_le_half_odd_shell_l2 hp0 hp1 (by omega : 3 ≤ l + 2)
    rw [show l + 2 - 1 = l + 1 by omega] at hs4
    have hsqrt_le : Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2) ≤
        (2 * rho) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) *
          Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * rho) ^ (l + 1)) := by
      have hsub1 := (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (by positivity), mul_comm 2 (B - l - 2), pow_mul,
          Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), ← mul_assoc])
      have hs4_r := Real.sqrt_le_sqrt hs4
      exact hsub1.trans (mul_le_mul_of_nonneg_left hs4_r (by positivity))
    have h2_match := two_pow_sub_mul_pred_eq_half hl1 hlB
    calc Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2) *
          Real.sqrt ((2 ^ (l - 1) : ℝ) * (2 ^ (k - 1) : ℝ))
        ≤ ((2 * rho) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) *
            Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * rho) ^ (l + 1))) *
            (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ = ((2 : ℝ) ^ (B - l - 2) * (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (l - 1) : ℝ))) *
            (rho ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
              Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * rho) ^ (l + 1))) := by
          rw [mul_pow]; ring
      _ = (2 ^ (B - 2) : ℝ) * ((1 / 2 : ℝ) * rho ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * rho) ^ (l + 1))) := by
          rw [Real.mul_self_sqrt (by positivity), h2_match]; ring

/-! ## 3. Unconditional Hamming-Slice `V_B` Coset-Window Bound (`93.18%` Clearance) -/

/-- Coset-averaged Hamming generating energy `V_B` over `r + j * 2^(L+2)`. -/
def weightedCosetAvgV (p : ℝ) (B L r : ℕ) : ℝ :=
  (1 / (2 ^ (B - L - 2) : ℝ)) *
    ∑ j ∈ Finset.range (2 ^ (B - L - 2)),
      weightedHammingV p B
        ((r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)))

theorem hammingSliceMu_neg_norm (B m : ℕ) (r : ZMod (2 ^ B)) :
    ‖hammingSliceMu B m (-r)‖ = ‖hammingSliceMu B m r‖ := by
  have hconj : hammingSliceMu B m (-r) = starRingEnd ℂ (hammingSliceMu B m r) := by
    unfold hammingSliceMu; rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [← addCharB_neg_zmod, neg_mul]
    · simp
  rw [hconj, Complex.norm_conj]

theorem weightedHammingV_neg (p : ℝ) (B : ℕ) (r : ZMod (2 ^ B)) :
    weightedHammingV p B (-r) = weightedHammingV p B r := by
  unfold weightedHammingV
  exact Finset.sum_congr rfl fun m _ => by rw [hammingSliceMu_neg_norm]

theorem norm_hammingSliceMu_le_choose (B m : ℕ) (r : ZMod (2 ^ B)) :
    ‖hammingSliceMu B m r‖ ≤ (B.choose m : ℝ) := by
  unfold hammingSliceMu
  calc ‖∑ w : Fin B → Bool, if finOnes B w = m then addCharB B (r * zPreimage B w) else 0‖
      ≤ ∑ w : Fin B → Bool, ‖if finOnes B w = m then addCharB B (r * zPreimage B w) else 0‖ :=
        norm_sum_le _ _
    _ = ∑ w : Fin B → Bool, if finOnes B w = m then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun w _ => by split_ifs <;> simp [norm_addCharB]
    _ = (B.choose m : ℝ) := by rw [Finset.sum_boole, card_finOnes_eq]

theorem weightedHammingV_le_saddle {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : ℕ) (r : ZMod (2 ^ B)) :
    weightedHammingV p B r ≤ (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * B) := by
  unfold weightedHammingV
  have hle : (∑ m ∈ Finset.range (B + 1),
      p ^ m * (1 - p) ^ (B - m) * ‖hammingSliceMu B m r‖ ^ 2) ≤
      ∑ m ∈ Finset.range (B + 1), p ^ m * (1 - p) ^ (B - m) * (B.choose m : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pow_nonneg hp0 m) (pow_nonneg (sub_nonneg.mpr hp1) _))
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_hammingSliceMu_le_choose B m r) 2
  exact hle.trans (weighted_choose_sq_le_sqrt_sum_pow hp0 hp1 B)

/-- Dirichlet-character moment of `V_B`: `E_B^V(u / 2^L) = ∑_{m < 2^(B-2)} V_B(3^m) e(u m / 2^L)`. -/
def dirichletEnergyEV (p : ℝ) (B L u : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (2 ^ (B - 2)),
    (weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m) : ℂ) * e2Pow L (u * m)

/-- Transfer eigenvalue of `V_B`: `Λ_V(z) = 2*(1 - p) + 2*p * z`. -/
def mellinLambdaV (p : ℝ) (L u : ℕ) : ℂ :=
  ((2 * (1 - p) : ℝ) : ℂ) + ((2 * p : ℝ) : ℂ) * e2Pow L u

theorem dirichletEnergyEV_succ (p : ℝ) (B L u : ℕ) (hB : 3 ≤ B) (hLB : L + 2 ≤ B) :
    dirichletEnergyEV p (B + 1) L u = mellinLambdaV p L u * dirichletEnergyEV p B L u := by
  unfold dirichletEnergyEV
  have hB1 : B + 1 - 2 = B - 2 + 1 := by omega
  have hpow : 2 ^ (B + 1 - 2) = 2 * 2 ^ (B - 2) := by rw [hB1, pow_succ']
  have hdvd : 2 ^ L ∣ 2 ^ (B - 2) := pow_dvd_pow 2 (by omega)
  rw [hpow]
  have hgen := dirichlet_twin_step_gen (2 * (1 - p)) (2 * p) L u (2 ^ (B - 2)) hdvd (by positivity)
    (fun m => weightedHammingV p (B + 1) ((3 : ZMod (2 ^ (B + 1))) ^ m))
    (fun m => weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m))
    (fun m => weightedHammingV p B ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ m))
    (fun m => e2Pow L (u * m))
    (fun m => e2Pow_congr (by
      rw [mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u), add_zero,
        Nat.mod_mod]))
    (fun m => by rw [show u * (m + 1) = u + u * m by ring, e2Pow_add])
    (e2Pow_congr (by rw [mul_zero, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u)))
    (fun m _ => by
      have hpar := weightedHammingV_twin_conservation p B ((3 : ZMod (2 ^ (B + 1))) ^ m)
      have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1))) ^ m) = (3 : ZMod (2 ^ B)) ^ m := castHom_three_pow B m
      have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (3 : ZMod (2 ^ (B + 1))) ^ m) =
          (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ m := by
        rw [map_mul, castHom_three_inv, castHom_three_pow]
      rw [twin_three_pow_half B m hB, hpar, hc1, hc2])
    (fun m _ => by rw [inv_three_mul_three_pow_succ])
    (by rw [three_pow_two_pow_eq_one_zmod B hB, pow_zero])
  simpa [mellinLambdaV] using hgen

theorem dirichletEnergyEV_eq_lambda_pow_mul (p : ℝ) (B L u : ℕ) (hL : 1 ≤ L) (hLB : L + 2 ≤ B) :
    dirichletEnergyEV p B L u =
      mellinLambdaV p L u ^ (B - L - 2) * dirichletEnergyEV p (L + 2) L u := by
  obtain ⟨k, hk⟩ : ∃ k, B = (L + 2) + k := ⟨B - (L + 2), by omega⟩
  subst hk; clear hLB
  rw [show L + 2 + k - L - 2 = k by omega]
  induction k with
  | zero => simp
  | succ k' ih =>
      rw [show L + 2 + (k' + 1) = (L + 2 + k') + 1 by omega,
        dirichletEnergyEV_succ p (L + 2 + k') L u (by omega) (by omega), ih, pow_succ']
      ring

theorem norm_mellinLambdaV_le_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L u : ℕ) :
    ‖mellinLambdaV p L u‖ ≤ 2 := by
  unfold mellinLambdaV
  have h1 : ‖((2 * (1 - p) : ℝ) : ℂ)‖ = 2 * (1 - p) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖((2 * p : ℝ) : ℂ) * e2Pow L u‖ = 2 * p := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show ‖e2Pow L u‖ = 1 from by rw [← addCharB_natCast]; exact norm_addCharB L _, mul_one]
  exact (norm_add_le _ _).trans (by linarith)

/-- Sibling difference fourth moment `S_4^{V, diff}(B)` for `V_B` on the odd shell. -/
def s4DiffOddV (p : ℝ) (B : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ (B - 3)),
    (weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m) -
      weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))) ^ 2

private lemma sum_odd_v_three_pow_eq (p : ℝ) {B : ℕ} (hB : 3 ≤ B) :
    (∑ m ∈ Finset.range (2 ^ (B - 2)), weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m)) =
      (2 ^ (B - 2) : ℝ) := by
  have hbij := odd_shell_pm_three_pow_bij B hB (weightedHammingV p B)
  have heven : (∑ m ∈ Finset.range (2 ^ (B - 2)),
      (weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m) +
        weightedHammingV p B (-((3 : ZMod (2 ^ B)) ^ m)))) =
      2 * ∑ m ∈ Finset.range (2 ^ (B - 2)), weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [weightedHammingV_neg]; ring
  have hmean := weightedHammingV_odd_shell_avg_eq_one p (by omega : 1 ≤ B)
  have hodd_sum : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      weightedHammingV p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) = (2 ^ (B - 1) : ℝ) := by
    have hnz : (2 ^ (B - 1) : ℝ) ≠ 0 := by positivity
    rw [← mul_one (2 ^ (B - 1) : ℝ), ← hmean]; field_simp [hnz]
  have h2B1 : (2 ^ (B - 1) : ℝ) = 2 * (2 ^ (B - 2) : ℝ) := by
    have hnat : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
      have : B - 1 = (B - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    exact_mod_cast hnat
  rw [hbij, heven, h2B1] at hodd_sum
  linarith

theorem s4DiffOddV_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {B : ℕ} (hB : 3 ≤ B) :
    s4DiffOddV p B ≤ (2 ^ (B - 2) : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * B) := by
  unfold s4DiffOddV
  set M := (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * B)
  have hM0 : 0 ≤ M := pow_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _
  have hle_sum : (∑ m ∈ Finset.range (2 ^ (B - 3)),
      (weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m) -
        weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))) ^ 2) ≤
      M * ∑ m ∈ Finset.range (2 ^ (B - 3)),
        (weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m) +
          weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ (m + 2 ^ (B - 3)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ =>
      sub_sq_le_bound_mul_add
        (weightedHammingV_nonneg hp0 hp1 B _) (weightedHammingV_nonneg hp0 hp1 B _)
        (weightedHammingV_le_saddle hp0 hp1 B _) (weightedHammingV_le_saddle hp0 hp1 B _)
  have h2nat : 2 ^ (B - 2) = 2 * 2 ^ (B - 3) := by
    have : B - 2 = (B - 3) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsplit := sum_half_split_r (2 ^ (B - 3))
    (fun m => weightedHammingV p B ((3 : ZMod (2 ^ B)) ^ m))
  rw [← h2nat, sum_odd_v_three_pow_eq p hB] at hsplit
  rw [hsplit] at hle_sum
  exact hle_sum.trans_eq (mul_comm M _)

/-- **Unconditional Hamming-Slice `V_B` Coset-Averaged Window Bound (`93.18%` Clearance):**
For all `0 ≤ p ≤ 1`, `2 ≤ k ≤ L_star`, and `L_star + 2 ≤ B`, the `V_B` coset-averaged window sum
is bounded unconditionally by `2^(k - 1)` plus the Binomial saddle conductor-shell errors. -/
theorem sum_odd_window_weightedCosetAvgV_le_uncond {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B L_star k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L_star) (hLB : L_star + 2 ≤ B) :
    (∑ j ∈ Finset.range (2 ^ (k - 1)), weightedCosetAvgV p B L_star (2 * j + 1)) ≤
      (2 ^ (k - 1) : ℝ) +
        ∑ l ∈ Finset.Icc k L_star,
          (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2))) := by
  unfold weightedCosetAvgV
  refine mellin_coset_window_master_le hk hkL hLB (weightedHammingV p B) (weightedHammingV_neg p B)
    (fun l u => dirichletEnergyEV p B l u)
    (2 ^ (k - 1) : ℝ)
    (fun l => (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
      Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2))))
    (fun _ => rfl)
    (fun l hl u => by
      unfold dirichletEnergyEV
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show u * 2 ^ (L_star - l) * m = (u * m) * 2 ^ (L_star - l) by ring,
        e2Pow_scale_down (Finset.mem_Icc.mp hl).2])
    ?_ ?_
  · have h0 : dirichletEnergyEV p B L_star 0 = ((2 ^ (B - 2) : ℝ) : ℂ) := by
      unfold dirichletEnergyEV
      simp only [zero_mul, e2Pow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
        ← Complex.ofReal_sum]
      exact congrArg (fun x : ℝ => (x : ℂ)) (sum_odd_v_three_pow_eq p (by omega : 3 ≤ B))
    rw [h0, show ((2 ^ (k - 1) : ℕ) : ℂ) = (((2 ^ (k - 1) : ℕ) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast; exact le_rfl
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hlk, hlL⟩
    have hl1 : 1 ≤ l := by omega
    have hlB : l + 2 ≤ B := by omega
    have hlam_sq : ∀ j : ℕ, ‖dirichletEnergyEV p B l (2 * j + 1)‖ ^ 2 ≤
        (2 : ℝ) ^ (2 * (B - l - 2)) * ‖dirichletEnergyEV p (l + 2) l (2 * j + 1)‖ ^ 2 := fun j => by
      rw [dirichletEnergyEV_eq_lambda_pow_mul p B l (2 * j + 1) hl1 hlB, norm_mul, norm_pow, mul_pow]
      have hlam := norm_mellinLambdaV_le_two hp0 hp1 l (2 * j + 1)
      rw [← pow_mul, mul_comm (B - l - 2) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlam _) (sq_nonneg _)
    have hdft_v : (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEV p (l + 2) l (2 * j + 1)‖ ^ 2) =
        (2 ^ (l - 1) : ℝ) * s4DiffOddV p (l + 2) := by
      unfold dirichletEnergyEV s4DiffOddV
      rw [show l + 2 - 2 = l by omega, show l + 2 - 3 = l - 1 by omega]
      exact sum_odd_shell_dft_diff_sq_eq l hl1
        (fun m => weightedHammingV p (l + 2) ((3 : ZMod (2 ^ (l + 2))) ^ m))
    have hsum_le : (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEV p B l (2 * j + 1)‖ ^ 2) ≤
        (2 : ℝ) ^ (2 * (B - l - 2)) * ((2 ^ (l - 1) : ℝ) * s4DiffOddV p (l + 2)) := by
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (l - 1)),
            (2 : ℝ) ^ (2 * (B - l - 2)) * ‖dirichletEnergyEV p (l + 2) l (2 * j + 1)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hlam_sq j
        _ = (2 : ℝ) ^ (2 * (B - l - 2)) *
              ∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEV p (l + 2) l (2 * j + 1)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 : ℝ) ^ (2 * (B - l - 2)) * ((2 ^ (l - 1) : ℝ) * s4DiffOddV p (l + 2)) := by
            rw [hdft_v]
    have hs4 := s4DiffOddV_le hp0 hp1 (by omega : 3 ≤ l + 2)
    rw [show l + 2 - 2 = l by omega] at hs4
    have hsqrt_le : Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEV p B l (2 * j + 1)‖ ^ 2) ≤
        (2 : ℝ) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) *
          Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2))) := by
      have hsub1 := (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (by positivity), mul_comm 2 (B - l - 2), pow_mul,
          Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), ← mul_assoc])
      exact hsub1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs4) (by positivity))
    have h2_match := two_pow_sub_mul_pred_eq_half hl1 hlB
    calc Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEV p B l (2 * j + 1)‖ ^ 2) *
          Real.sqrt ((2 ^ (l - 1) : ℝ) * (2 ^ (k - 1) : ℝ))
        ≤ ((2 : ℝ) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) *
            Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2)))) *
            (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ = ((2 : ℝ) ^ (B - l - 2) * (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (l - 1) : ℝ))) *
            (Real.sqrt (2 ^ (k - 1) : ℝ) *
              Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2)))) := by ring
      _ = (2 ^ (B - 2) : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2)))) := by
          rw [Real.mul_self_sqrt (by positivity), h2_match]; ring

end

end CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

/- APAF Bioinformatics | LowConductorAnnihilationAndCosetWindowBase.lean | Approved | 2026-12-19 -/
