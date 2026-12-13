/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
import CollatzAnalytic.SeedInvariantKrasikovCert

/-!
# Odd-Slice Dyadic Inversion & Multi-Generation Krasikov Constant Amplification (`Track 37B`)

Formalises Track 37B on top of `TriadicSyracuseSpineAndMultigenTreeCore`,
`BackwardTreeKirchhoffAndOddCore`, and `SeedInvariantKrasikovCert`:

1. **`seedReachCount_eq_oddReachCount_add_half_and_dyadic_sum`:**
   Establishes the exact dyadic odd-slice decomposition
   `seedReachCount (ReachesSeed u) X = oddReachCount u X + seedReachCount (ReachesSeed u) (X / 2)`
   and its dyadic-tower identity `∑ k ≤ Nat.log 2 X, oddReachCount u (X / 2^k)`, extracting an
   explicit odd-preimage shell `oddReachCount u (X / 2^k) ≥ C_u X^(81/100) / (Nat.log 2 X + 1)`.
2. **`multigenSyracuseNode_growth_and_disjoint_k9_lower_bounds`:**
   Proves generation growth ceilings (`< 22^G * u` everywhere and `< 6^G * u` along a small branch),
   combines the `2^G` disjoint subtrees with `seed_invariant_count_k9_lower_bound`, and proves an
   explicit `183 / 100` (`> 9 / 5`) constant amplification on `u % 9 = 2` roots.
-/

namespace CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore

/-! ## 1. Exact Odd-Slice Dyadic Inversion & `log₂ X` Odd-Shell Lower Bound -/

/-- Count of odd positive integers `1 ≤ n ≤ X` whose shortcut orbit hits `u`. -/
noncomputable def oddReachCount (u X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ReachesSeed u n)).card

private lemma odyad_seedReachCount_eq_odd_add_half {u : ℕ} (hu_odd : u % 2 = 1) (X : ℕ) :
    seedReachCount (ReachesSeed u) X = oddReachCount u X + seedReachCount (ReachesSeed u) (X / 2) := by
  unfold seedReachCount oddReachCount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 X).filter (ReachesSeed u)) (p := fun n => n % 2 = 1)
  have hodd_eq :
      ((Finset.Icc 1 X).filter (ReachesSeed u)).filter (fun n => n % 2 = 1) =
        (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ReachesSeed u n) := by
    ext n
    simp only [Finset.mem_filter]
    tauto
  have heven_eq :
      (((Finset.Icc 1 X).filter (ReachesSeed u)).filter (fun n => ¬ n % 2 = 1)).card =
        ((Finset.Icc 1 (X / 2)).filter (ReachesSeed u)).card := by
    refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have h2_eq : n = 2 * (n / 2) := by omega
      have hreach_half : ReachesSeed u (n / 2) := by
        have hiff := odd_target_reachesSeed_two_pow_iff.1 hu_odd 1 (n / 2)
        rw [pow_one, ← h2_eq] at hiff
        exact hiff.mp hn.1.2
      exact ⟨⟨by omega, by omega⟩, hreach_half⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨2 * m, ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩, by omega⟩
      have hiff := odd_target_reachesSeed_two_pow_iff.1 hu_odd 1 m
      rw [pow_one] at hiff
      exact hiff.mpr hm.2
  rw [← hsplit, hodd_eq, heven_eq]

private lemma odyad_seedReachCount_sum_prefix {u : ℕ} (hu_odd : u % 2 = 1) :
    ∀ m X : ℕ,
      seedReachCount (ReachesSeed u) X =
        (∑ k ∈ Finset.range m, oddReachCount u (X / 2 ^ k)) +
          seedReachCount (ReachesSeed u) (X / 2 ^ m)
  | 0, X => by simp
  | m + 1, X => by
      have ih := odyad_seedReachCount_sum_prefix hu_odd m X
      have hstep := odyad_seedReachCount_eq_odd_add_half hu_odd (X / 2 ^ m)
      have hdiv_eq : (X / 2 ^ m) / 2 = X / 2 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      rw [hdiv_eq] at hstep
      rw [Finset.sum_range_succ, add_assoc, ← hstep]
      exact ih

/-- **Odd-Slice Dyadic Inversion & `X^(81/100) / (log₂ X + 1)` Odd-Preimage Shell:**
Decomposes `seedReachCount (ReachesSeed u) X` into odd-only shells `X / 2^k` (`0 ≤ k ≤ log₂ X`),
forcing at least one dyadic scale `k` with `oddReachCount u (X / 2^k)` meeting the Krasikov-Lagarias
`X^(81/100)` density up to a `1 / (Nat.log 2 X + 1)` logarithmic factor. -/
theorem seedReachCount_eq_oddReachCount_add_half_and_dyadic_sum {u : ℕ} (hu_odd : u % 2 = 1) :
    (∀ X : ℕ, seedReachCount (ReachesSeed u) X =
      oddReachCount u X + seedReachCount (ReachesSeed u) (X / 2)) ∧
    (∀ X : ℕ, 1 ≤ X → seedReachCount (ReachesSeed u) X =
      ∑ k ∈ Finset.range (Nat.log 2 X + 1), oddReachCount u (X / 2 ^ k)) ∧
    (∀ X : ℕ, 1 ≤ u → u % 3 ≠ 0 → u ≤ X →
      ∃ k ≤ Nat.log 2 X,
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
          (oddReachCount u (X / 2 ^ k) : ℝ)) := by
  refine ⟨odyad_seedReachCount_eq_odd_add_half hu_odd, ?_, ?_⟩
  · intro X _
    have hlt : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hzero : X / 2 ^ (Nat.log 2 X + 1) = 0 := Nat.div_eq_of_lt hlt
    have hcard0 : seedReachCount (ReachesSeed u) 0 = 0 := by unfold seedReachCount; simp
    have hpref := odyad_seedReachCount_sum_prefix hu_odd (Nat.log 2 X + 1) X
    rwa [hzero, hcard0, add_zero] at hpref
  · intro X hu1 hu3 huX
    have hlt : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hzero : X / 2 ^ (Nat.log 2 X + 1) = 0 := Nat.div_eq_of_lt hlt
    have hcard0 : seedReachCount (ReachesSeed u) 0 = 0 := by unfold seedReachCount; simp
    have hsum_eq : seedReachCount (ReachesSeed u) X =
        ∑ k ∈ Finset.range (Nat.log 2 X + 1), oddReachCount u (X / 2 ^ k) := by
      have hp := odyad_seedReachCount_sum_prefix hu_odd (Nat.log 2 X + 1) X
      rwa [hzero, hcard0, add_zero] at hp
    have hk9 := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed u) hu1 hu3
      (reachesSeed_self u) huX
    let avg : ℝ :=
      ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
        (X : ℝ) ^ ((81 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ)
    by_contra hnone
    have hlt_all : ∀ k ∈ Finset.range (Nat.log 2 X + 1), (oddReachCount u (X / 2 ^ k) : ℝ) < avg := by
      intro k hk
      have hk_le : k ≤ Nat.log 2 X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_contra hnot
      exact hnone ⟨k, hk_le, le_of_not_gt hnot⟩
    have hne : (Finset.range (Nat.log 2 X + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt_all
    have hsum_rhs : (∑ _k ∈ Finset.range (Nat.log 2 X + 1), avg) =
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
          (X : ℝ) ^ ((81 : ℝ) / 100) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hden_ne : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [avg]; field_simp [hden_ne]
    have hsum_cast : (seedReachCount (ReachesSeed u) X : ℝ) =
        ∑ k ∈ Finset.range (Nat.log 2 X + 1), (oddReachCount u (X / 2 ^ k) : ℝ) := by
      rw [hsum_eq]; push_cast; rfl
    linarith

/-! ## 2. Generation Growth Ceilings & Mod-`9` Krasikov Constant Amplification -/

private lemma odyad_syracuseSpineBranch_zero_two_bound {u : ℕ} (hu : 1 ≤ u) (_hu3 : u % 3 ≠ 0) :
    3 * syracuseSpineBranch u 0 < 16 * u ∧
    3 * syracuseSpineBranch u 1 < 16 * u ∧
    3 * syracuseSpineBranch u 2 < 64 * u := by
  unfold syracuseSpineBranch
  by_cases hu1 : u % 3 = 1 <;> simp only [hu1, ↓reduceIte] <;> omega

private lemma odyad_triadicLiveChild_growth {u : ℕ} (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0) :
    (∀ b : Bool, 3 * triadicLiveChild b u < 64 * u ∧ triadicLiveChild b u < 22 * u) ∧
    (∃ b : Bool, 3 * triadicLiveChild b u < 16 * u ∧ triadicLiveChild b u < 6 * u) := by
  have hbnds := odyad_syracuseSpineBranch_zero_two_bound hu hu3
  have hb0 : 3 * syracuseSpineBranch u 0 < 16 * u := hbnds.1
  have hb1 : 3 * syracuseSpineBranch u 1 < 16 * u := hbnds.2.1
  have hb2 : 3 * syracuseSpineBranch u 2 < 64 * u := hbnds.2.2
  have hsingle : ∀ b : Bool, 3 * triadicLiveChild b u < 64 * u := by
    intro b
    unfold triadicLiveChild triadicLiveIdx
    by_cases h0 : syracuseSpineBranch u 0 % 3 = (if b then 2 else 1)
    · simp only [h0, ↓reduceIte]
      exact lt_trans hb0 (by omega)
    · by_cases h1 : syracuseSpineBranch u 1 % 3 = (if b then 2 else 1)
      · simp only [h0, h1, ↓reduceIte]
        exact lt_trans hb1 (by omega)
      · simp only [h0, h1, ↓reduceIte]; exact hb2
  have hall : ∀ b : Bool, 3 * triadicLiveChild b u < 64 * u ∧ triadicLiveChild b u < 22 * u := fun b =>
    ⟨hsingle b, by have := hsingle b; omega⟩
  have hsm : ∃ b : Bool, 3 * triadicLiveChild b u < 16 * u ∧ triadicLiveChild b u < 6 * u := by
    by_cases h01 : syracuseSpineBranch u 0 % 3 = 1
    · refine ⟨false, ?_⟩
      have heq : triadicLiveChild false u = syracuseSpineBranch u 0 := by
        unfold triadicLiveChild triadicLiveIdx; simp [h01]
      rw [heq]; exact ⟨hb0, by omega⟩
    · by_cases h02 : syracuseSpineBranch u 0 % 3 = 2
      · refine ⟨true, ?_⟩
        have heq : triadicLiveChild true u = syracuseSpineBranch u 0 := by
          unfold triadicLiveChild triadicLiveIdx; simp [h02]
        rw [heq]; exact ⟨hb0, by omega⟩
      · by_cases h11 : syracuseSpineBranch u 1 % 3 = 1
        · refine ⟨false, ?_⟩
          have heq : triadicLiveChild false u = syracuseSpineBranch u 1 := by
            unfold triadicLiveChild triadicLiveIdx; simp [h01, h11]
          rw [heq]; exact ⟨hb1, by omega⟩
        · by_cases h12 : syracuseSpineBranch u 1 % 3 = 2
          · refine ⟨true, ?_⟩
            have heq : triadicLiveChild true u = syracuseSpineBranch u 1 := by
              unfold triadicLiveChild triadicLiveIdx; simp [h02, h12]
            rw [heq]; exact ⟨hb1, by omega⟩
          · have h0_lt : syracuseSpineBranch u 0 % 3 < 3 := Nat.mod_lt _ (by decide)
            have h1_lt : syracuseSpineBranch u 1 % 3 < 3 := Nat.mod_lt _ (by decide)
            have h0_eq : syracuseSpineBranch u 0 % 3 = 0 := by omega
            have h1_eq : syracuseSpineBranch u 1 % 3 = 0 := by omega
            exfalso
            unfold syracuseSpineBranch at h0_eq h1_eq
            by_cases hu1 : u % 3 = 1 <;> simp only [hu1, ↓reduceIte] at h0_eq h1_eq <;> omega
  exact ⟨hall, hsm⟩

private lemma odyad_rpow_81_100_lb {a b c d : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c) (_hd : 1 ≤ d)
    (hnat : a ^ 100 * d ^ 81 ≤ b ^ 100 * c ^ 81) :
    ((a : ℝ) / (b : ℝ)) ≤ ((c : ℝ) / (d : ℝ)) ^ ((81 : ℝ) / 100) := by
  have hab_nn : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
  have hcd_nn : 0 ≤ (c : ℝ) / (d : ℝ) := by positivity
  have hpow : ((a : ℝ) / (b : ℝ)) ^ (100 : ℕ) ≤ ((c : ℝ) / (d : ℝ)) ^ (81 : ℕ) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnatR : (a : ℝ) ^ 100 * (d : ℝ) ^ 81 ≤ (b : ℝ) ^ 100 * (c : ℝ) ^ 81 := by exact_mod_cast hnat
    linarith only [hnatR]
  have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul hab_nn,
    show ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast _ 81, ← Real.rpow_mul hcd_nn,
    show ((81 : ℕ) : ℝ) * (1 / 100 : ℝ) = (81 : ℝ) / 100 by norm_num] at hr
  exact hr

private lemma odyad_mod9_two_children_eq {u : ℕ} (hu2 : u % 9 = 2) :
    triadicLiveChild false u = (2 * u - 1) / 3 ∧
    triadicLiveChild true u = (8 * u - 1) / 3 := by
  have hu3 : u % 3 ≠ 1 := by omega
  have hb0 : syracuseSpineBranch u 0 = (2 * u - 1) / 3 := by
    unfold syracuseSpineBranch; simp [hu3]
  have hb1 : syracuseSpineBranch u 1 = (8 * u - 1) / 3 := by
    unfold syracuseSpineBranch; simp [hu3]
  have hb0_m : syracuseSpineBranch u 0 % 3 = 1 := by rw [hb0]; omega
  have hb1_m : syracuseSpineBranch u 1 % 3 = 2 := by rw [hb1]; omega
  have hc0 : triadicLiveChild false u = (2 * u - 1) / 3 := by
    unfold triadicLiveChild triadicLiveIdx
    simp only [Bool.false_eq_true, ↓reduceIte, hb0_m]
    exact hb0
  have hc1 : triadicLiveChild true u = (8 * u - 1) / 3 := by
    unfold triadicLiveChild triadicLiveIdx
    have hne : syracuseSpineBranch u 0 % 3 ≠ 2 := by rw [hb0_m]; decide
    simp only [↓reduceIte, hne, hb1_m]
    exact hb1
  exact ⟨hc0, hc1⟩

/-- **Multi-Generation Syracuse Spine Growth Ceilings, `2^G` Joint `k = 9` Lower Bounds, & `u % 9 = 2` Constant Amplification (`Track 37B`):**
Bounds every generation-`G` live node by `< 22^G * u` (and a small branch by `< 6^G * u`), pairs all
`2^G` disjoint subtrees with `seed_invariant_count_k9_lower_bound`, and proves an explicit
`183 / 100` (`> 9 / 5`) amplification of the single-root `k = 9` lower bound for `u % 9 = 2`. -/
theorem multigenSyracuseNode_growth_and_disjoint_k9_lower_bounds {u : ℕ}
    (hu : 1 ≤ u) (hodd : u % 2 = 1) (hu3 : u % 3 ≠ 0)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) :
    (∀ b : Bool, 3 * triadicLiveChild b u < 64 * u ∧ triadicLiveChild b u < 22 * u) ∧
    (∃ b_small : Bool, 3 * triadicLiveChild b_small u < 16 * u ∧ triadicLiveChild b_small u < 6 * u) ∧
    (∀ G : ℕ, 1 ≤ G →
      (∀ f : Fin G → Bool, multigenSyracuseNode u (List.ofFn f) < 22 ^ G * u) ∧
      (∃ f_min : Fin G → Bool, multigenSyracuseNode u (List.ofFn f_min) < 6 ^ G * u)) ∧
    (∀ G X : ℕ, 22 ^ G * u ≤ X → ∀ f : Fin G → Bool,
      ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 ^ G * u : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
          (X : ℝ) ^ ((81 : ℝ) / 100) ≤
        (seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X : ℝ)) ∧
    (u % 9 = 2 → ∀ X : ℕ, 3 * u ≤ X →
      ((183 : ℝ) / 100) *
        (((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
          (X : ℝ) ^ ((81 : ℝ) / 100)) ≤
        (seedReachCount (ReachesSeed u) X : ℝ)) := by
  have hg1 := odyad_triadicLiveChild_growth hu hu3
  have hgen : ∀ G u0 : ℕ, 1 ≤ u0 → u0 % 2 = 1 → u0 % 3 ≠ 0 → (∀ t : ℕ, 1 ≤ t → iterShortcut t u0 ≠ u0) →
      1 ≤ G →
      (∀ f : Fin G → Bool, multigenSyracuseNode u0 (List.ofFn f) < 22 ^ G * u0) ∧
      (∃ f_min : Fin G → Bool, multigenSyracuseNode u0 (List.ofFn f_min) < 6 ^ G * u0) := by
    intro G
    induction G with
    | zero => intro _ _ _ _ _ hG0; omega
    | succ G ih =>
        intro u0 hu0 hodd0 hu30 hnp0 _
        rcases eq_or_lt_of_le (Nat.zero_le G) with rfl | hG_pos
        · have hg_u0 := odyad_triadicLiveChild_growth hu0 hu30
          refine ⟨fun f => ?_, ?_⟩
          · have hnode : multigenSyracuseNode u0 (List.ofFn f) = triadicLiveChild (f 0) u0 := by
              rw [List.ofFn_succ, List.ofFn_zero]; rfl
            rw [hnode, pow_one]
            exact (hg_u0.1 (f 0)).2
          · rcases hg_u0.2 with ⟨bsm, _, hbsm_lt⟩
            refine ⟨fun _ => bsm, ?_⟩
            have hnode : multigenSyracuseNode u0 (List.ofFn (fun _ : Fin 1 => bsm)) = triadicLiveChild bsm u0 := by
              rw [List.ofFn_succ, List.ofFn_zero]; rfl
            rw [hnode, pow_one]
            exact hbsm_lt
        · have htr := live_syracuseSpineBranch_nonperiodic_and_multigen_tree 1 u0 hu0 hodd0 hu30 hnp0
          have hch : ∀ b : Bool,
              1 ≤ triadicLiveChild b u0 ∧ triadicLiveChild b u0 % 2 = 1 ∧
              triadicLiveChild b u0 % 3 ≠ 0 ∧
              ∀ t : ℕ, 1 ≤ t → iterShortcut t (triadicLiveChild b u0) ≠ triadicLiveChild b u0 := fun b => by
            let f : Fin 1 → Bool := fun _ => b
            have hv := htr.2.1 f
            have hnode : multigenSyracuseNode u0 (List.ofFn f) = triadicLiveChild b u0 := by
              simp [List.ofFn_succ, multigenSyracuseNode, f]
            rw [hnode] at hv
            exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
          have hg_u0 := odyad_triadicLiveChild_growth hu0 hu30
          refine ⟨fun f => ?_, ?_⟩
          · let b0 := f 0
            let f' : Fin G → Bool := fun i => f i.succ
            have hstep_node : multigenSyracuseNode u0 (List.ofFn f) =
                multigenSyracuseNode (triadicLiveChild b0 u0) (List.ofFn f') := by
              rw [List.ofFn_succ]; rfl
            rw [hstep_node]
            have hc0 := hch b0
            have hsub := (ih (triadicLiveChild b0 u0) hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2 hG_pos).1 f'
            have h22 : triadicLiveChild b0 u0 < 22 * u0 := (hg_u0.1 b0).2
            calc multigenSyracuseNode (triadicLiveChild b0 u0) (List.ofFn f')
                < 22 ^ G * triadicLiveChild b0 u0 := hsub
              _ ≤ 22 ^ G * (22 * u0) := Nat.mul_le_mul_left _ h22.le
              _ = 22 ^ (G + 1) * u0 := by rw [pow_succ']; ring
          · rcases hg_u0.2 with ⟨bsm, _, hbsm_lt⟩
            have hcs := hch bsm
            rcases (ih (triadicLiveChild bsm u0) hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2 hG_pos).2 with ⟨f', hf'⟩
            refine ⟨Fin.cons bsm f', ?_⟩
            have hstep_node : multigenSyracuseNode u0 (List.ofFn (Fin.cons bsm f')) =
                multigenSyracuseNode (triadicLiveChild bsm u0) (List.ofFn f') := by
              rw [List.ofFn_succ]; rfl
            rw [hstep_node]
            calc multigenSyracuseNode (triadicLiveChild bsm u0) (List.ofFn f')
                < 6 ^ G * triadicLiveChild bsm u0 := hf'
              _ ≤ 6 ^ G * (6 * u0) := Nat.mul_le_mul_left _ hbsm_lt.le
              _ = 6 ^ (G + 1) * u0 := by rw [pow_succ']; ring
  refine ⟨hg1.1, hg1.2, fun G hG => hgen G u hu hodd hu3 hnp hG, ?_, ?_⟩
  · intro G X hGX f
    have htr := live_syracuseSpineBranch_nonperiodic_and_multigen_tree G u hu hodd hu3 hnp
    have hv := htr.2.1 f
    let v := multigenSyracuseNode u (List.ofFn f)
    have hv_le : v ≤ 22 ^ G * u := by
      rcases eq_or_lt_of_le (Nat.zero_le G) with rfl | hG_pos
      · dsimp [v]; rw [List.ofFn_zero]; simp [multigenSyracuseNode]
      · exact ((hgen G u hu hodd hu3 hnp hG_pos).1 f).le
    have hk9 := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed v) hv.1 hv.2.2.1
      (reachesSeed_self v) (le_trans hv_le hGX)
    have hv_leR : (v : ℝ) ^ ((81 : ℝ) / 100) ≤ ((22 ^ G * u : ℕ) : ℝ) ^ ((81 : ℝ) / 100) :=
      Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast hv_le) (by norm_num)
    have hinv : ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 ^ G * u : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) ≤
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (v : ℝ) ^ ((81 : ℝ) / 100))) := by
      have hv_pos : 0 < (v : ℝ) ^ ((81 : ℝ) / 100) := Real.rpow_pos_of_pos (by exact_mod_cast hv.1) _
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hv_leR (by positivity))
    exact le_trans (mul_le_mul_of_nonneg_right hinv (by positivity)) hk9
  · intro hu2 X h3uX
    have htr := live_syracuseSpineBranch_nonperiodic_and_multigen_tree 1 u hu hodd hu3 hnp
    let f0 : Fin 1 → Bool := fun _ => false
    let f1 : Fin 1 → Bool := fun _ => true
    have hf01 : f0 ≠ f1 := fun h => by have := congrFun h 0; simp [f0, f1] at this
    have hv0 := htr.2.1 f0
    have hv1 := htr.2.1 f1
    have hnd0 : multigenSyracuseNode u (List.ofFn f0) = triadicLiveChild false u := by
      simp [List.ofFn_succ, multigenSyracuseNode, f0]
    have hnd1 : multigenSyracuseNode u (List.ofFn f1) = triadicLiveChild true u := by
      simp [List.ofFn_succ, multigenSyracuseNode, f1]
    have hm9 := odyad_mod9_two_children_eq hu2
    let v0 := triadicLiveChild false u
    let v1 := triadicLiveChild true u
    have hv0_pos : 1 ≤ v0 := by dsimp [v0]; rw [← hnd0]; exact hv0.1
    have hv0_3 : v0 % 3 ≠ 0 := by dsimp [v0]; rw [← hnd0]; exact hv0.2.2.1
    have hv1_pos : 1 ≤ v1 := by dsimp [v1]; rw [← hnd1]; exact hv1.1
    have hv1_3 : v1 % 3 ≠ 0 := by dsimp [v1]; rw [← hnd1]; exact hv1.2.2.1
    have hv0_X : v0 ≤ X := by dsimp [v0]; rw [hm9.1]; omega
    have hv1_X : v1 ≤ X := by dsimp [v1]; rw [hm9.2]; omega
    have hk9_0 := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed v0) hv0_pos hv0_3
      (reachesSeed_self v0) hv0_X
    have hk9_1 := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed v1) hv1_pos hv1_3
      (reachesSeed_self v1) hv1_X
    have hsum_le :
        (seedReachCount (ReachesSeed v0) X : ℝ) + (seedReachCount (ReachesSeed v1) X : ℝ) ≤
          (seedReachCount (ReachesSeed u) X : ℝ) := by
      have hdisj := htr.2.2.2.2 X
      have hsub : seedReachCount (ReachesSeed v0) X + seedReachCount (ReachesSeed v1) X ≤
          ∑ f : (Fin 1 → Bool), seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X := by
        have hpair : ({f0, f1} : Finset (Fin 1 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun f : (Fin 1 → Bool) => seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X)
          hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hf01, hnd0, hnd1] at hle
        exact hle
      exact_mod_cast le_trans hsub hdisj
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hv0R : (0 : ℝ) < (v0 : ℝ) := by exact_mod_cast hv0_pos
    have hv1R : (0 : ℝ) < (v1 : ℝ) := by exact_mod_cast hv1_pos
    have hv0_le : (v0 : ℝ) ≤ ((2 : ℝ) / 3) * (u : ℝ) := by
      have : 3 * v0 ≤ 2 * u := by dsimp [v0]; rw [hm9.1]; omega
      have : 3 * (v0 : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast this
      linarith
    have hv1_le : (v1 : ℝ) ≤ ((8 : ℝ) / 3) * (u : ℝ) := by
      have : 3 * v1 ≤ 8 * u := by dsimp [v1]; rw [hm9.2]; omega
      have : 3 * (v1 : ℝ) ≤ 8 * (u : ℝ) := by exact_mod_cast this
      linarith
    have hpow0_le := Real.rpow_le_rpow hv0R.le hv0_le (by norm_num : (0 : ℝ) ≤ 81 / 100)
    have hpow1_le := Real.rpow_le_rpow hv1R.le hv1_le (by norm_num : (0 : ℝ) ≤ 81 / 100)
    rw [Real.mul_rpow (by norm_num) huR.le] at hpow0_le hpow1_le
    have hlb0 : (69 / 50 : ℝ) ≤ ((3 : ℝ) / 2) ^ ((81 : ℝ) / 100) :=
      odyad_rpow_81_100_lb (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have hlb1 : (9 / 20 : ℝ) ≤ ((3 : ℝ) / 8) ^ ((81 : ℝ) / 100) :=
      odyad_rpow_81_100_lb (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have hinv0 : ((2 : ℝ) / 3) ^ ((81 : ℝ) / 100) = (((3 : ℝ) / 2) ^ ((81 : ℝ) / 100))⁻¹ := by
      rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
    have hinv1 : ((8 : ℝ) / 3) ^ ((81 : ℝ) / 100) = (((3 : ℝ) / 8) ^ ((81 : ℝ) / 100))⁻¹ := by
      rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 8)]; norm_num
    let base : ℝ :=
      ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
        (X : ℝ) ^ ((81 : ℝ) / 100)
    have hbase_nn : 0 ≤ base := by dsimp [base]; positivity
    have hratio0 : (69 / 50 : ℝ) * base ≤ (seedReachCount (ReachesSeed v0) X : ℝ) := by
      have hp : 0 < (1000000 : ℝ) * (63673 : ℝ) * (v0 : ℝ) ^ ((81 : ℝ) / 100) := by positivity
      have hfrac := one_div_le_one_div_of_le hp
        (mul_le_mul_of_nonneg_left hpow0_le (by positivity : 0 ≤ (1000000 : ℝ) * 63673))
      have hreq : ((3 : ℝ) / 2) ^ ((81 : ℝ) / 100) * base =
          ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (((2 : ℝ) / 3) ^ ((81 : ℝ) / 100) * (u : ℝ) ^ ((81 : ℝ) / 100)))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) := by
        dsimp [base]; rw [hinv0]; have h32 : 0 < ((3 : ℝ) / 2) ^ ((81 : ℝ) / 100) := by positivity
        field_simp [h32.ne']
      calc (69 / 50 : ℝ) * base ≤ ((3 : ℝ) / 2) ^ ((81 : ℝ) / 100) * base :=
            mul_le_mul_of_nonneg_right hlb0 hbase_nn
        _ = _ := hreq
        _ ≤ ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (v0 : ℝ) ^ ((81 : ℝ) / 100))) *
              (X : ℝ) ^ ((81 : ℝ) / 100) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ ≤ (seedReachCount (ReachesSeed v0) X : ℝ) := hk9_0
    have hratio1 : (9 / 20 : ℝ) * base ≤ (seedReachCount (ReachesSeed v1) X : ℝ) := by
      have hp : 0 < (1000000 : ℝ) * (63673 : ℝ) * (v1 : ℝ) ^ ((81 : ℝ) / 100) := by positivity
      have hfrac := one_div_le_one_div_of_le hp
        (mul_le_mul_of_nonneg_left hpow1_le (by positivity : 0 ≤ (1000000 : ℝ) * 63673))
      have hreq : ((3 : ℝ) / 8) ^ ((81 : ℝ) / 100) * base =
          ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (((8 : ℝ) / 3) ^ ((81 : ℝ) / 100) * (u : ℝ) ^ ((81 : ℝ) / 100)))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) := by
        dsimp [base]; rw [hinv1]; have h38 : 0 < ((3 : ℝ) / 8) ^ ((81 : ℝ) / 100) := by positivity
        field_simp [h38.ne']
      calc (9 / 20 : ℝ) * base ≤ ((3 : ℝ) / 8) ^ ((81 : ℝ) / 100) * base :=
            mul_le_mul_of_nonneg_right hlb1 hbase_nn
        _ = _ := hreq
        _ ≤ ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (v1 : ℝ) ^ ((81 : ℝ) / 100))) *
              (X : ℝ) ^ ((81 : ℝ) / 100) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ ≤ (seedReachCount (ReachesSeed v1) X : ℝ) := hk9_1
    have hcomb : ((183 : ℝ) / 100) * base = (69 / 50 : ℝ) * base + (9 / 20 : ℝ) * base := by ring
    dsimp [base] at hcomb hratio0 hratio1
    linarith only [hcomb, hratio0, hratio1, hsum_le]

end CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore

-- APAF Bioinformatics | OddSliceDyadicInversionAndMultigenKrasikovCore.lean | Approved | 2026-12-12
