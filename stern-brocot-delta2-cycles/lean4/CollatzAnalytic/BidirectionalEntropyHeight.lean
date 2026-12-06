/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import CollatzAnalytic.BidirectionalCrtViseCore

namespace CollatzAnalytic.BidirectionalSubwordCollisionVise

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.MultiBlockTandemRunFiniteness
open CollatzAnalytic.CycleWordFoundations

/-! ## 3. Adversarial Hamming-Shell Entropy Pigeonhole -/

private lemma shortcutOnes_map_range (f : ℕ → Bool) (L : ℕ) :
    shortcutOnes ((List.range L).map f) = ∑ j ∈ Finset.range L, if f j then 1 else 0 := by
  induction L with
  | zero => simp [shortcutOnes]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, shortcutOnes_append,
      Finset.sum_range_succ, ih]
    simp [shortcutOnes]

private lemma shortcutOnes_eq_sum_wordAt (w : List Bool) :
    shortcutOnes w = ∑ t ∈ Finset.range w.length, if wordAt w t then 1 else 0 := by
  induction w with
  | nil => simp [shortcutOnes]
  | cons b bs ih =>
    rw [shortcutOnes, List.length_cons, Finset.sum_range_succ']
    simp only [wordAt, Nat.add_comm]
    rw [ih, add_comm]
    congr 1

private lemma word_list_card_eq_choose (L M : ℕ) :
    ∃ s : Finset (List Bool),
      (∀ u : List Bool, u.length = L → shortcutOnes u = M → u ∈ s) ∧
      s.card = Nat.choose L M := by
  let toFinset : List Bool → Finset (Fin L) :=
    fun u => Finset.univ.filter (fun i : Fin L => u.getD i.1 false = true)
  let fromFinset : Finset (Fin L) → List Bool :=
    fun A => (List.finRange L).map (fun i => decide (i ∈ A))
  refine ⟨(Finset.univ.powersetCard M).image fromFinset, ?_, ?_⟩
  · intro u hu hM
    refine Finset.mem_image.mpr ⟨toFinset u, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard_eq : (toFinset u).card = shortcutOnes u := by
        have h1 : (toFinset u).card = ∑ i : Fin L, if u.getD i.1 false = true then 1 else 0 := by
          rw [Finset.card_filter]
        have h2 : (∑ i : Fin L, if u.getD i.1 false = true then 1 else 0) =
            ∑ k ∈ Finset.range L, if u.getD k false = true then 1 else 0 :=
          Fin.sum_univ_eq_sum_range (fun k => if u.getD k false = true then 1 else 0) L
        rw [h1, h2, shortcutOnes_eq_sum_wordAt u, hu]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hget : u.getD k false = wordAt u k := by
          clear h1 h2 hM
          have hgen : ∀ (v : List Bool) (j : ℕ), j < v.length → v.getD j false = wordAt v j := by
            intro v
            induction v with
            | nil => intro j hj; simp at hj
            | cons b bs ih =>
              intro j hj
              cases j with
              | zero => rfl
              | succ j =>
                rw [List.length_cons] at hj
                exact ih j (by omega)
          exact hgen u k (by rw [hu]; exact Finset.mem_range.mp hk)
        rw [hget]
      rw [hcard_eq, hM]
    · apply List.ext_getElem
      · simp [fromFinset, hu]
      · intro i hi1 hi2
        simp only [fromFinset, List.getElem_map, List.getElem_finRange]
        have hiL : i < L := by simpa [fromFinset] using hi1
        have hmem : (⟨i, hiL⟩ : Fin L) ∈ toFinset u ↔ u[i] = true := by
          simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          have hget : u.getD i false = u[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
          rw [hget]
        cases hu_i : u[i]
        · simp [hmem, hu_i]
        · simp [hmem, hu_i]
  · have hinj : Set.InjOn fromFinset
        ((Finset.univ : Finset (Fin L)).powersetCard M : Set (Finset (Fin L))) := by
      intro A _ B _ hab
      ext i
      have hget := congrArg (fun l : List Bool => l[i.1]?) hab
      have hlen : (List.finRange L).length = L := List.length_finRange
      simp only [fromFinset, List.getElem?_map] at hget
      rw [List.getElem?_eq_getElem (by omega : i.1 < (List.finRange L).length),
        List.getElem_finRange] at hget
      simpa using hget
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_fin]

private lemma cyclic_shift_sum_eq (S j : ℕ) (hS : 1 ≤ S) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range S, f ((t + j) % S)) = ∑ t ∈ Finset.range S, f t := by
  refine Finset.sum_bij (fun t _ => (t + j) % S)
    (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ hS))
    (fun t₁ ht1 t₂ ht2 heq => ?_)
    (fun u hu => ?_)
    (fun t _ => rfl)
  · have ht1' := Finset.mem_range.mp ht1
    have ht2' := Finset.mem_range.mp ht2
    have hz : (((t₁ : ℤ) + (j : ℤ)) - ((t₂ : ℤ) + (j : ℤ))) % (S : ℤ) = 0 := by
      have hmod : (((t₁ + j : ℕ) : ℤ) % (S : ℤ)) = (((t₂ + j : ℕ) : ℤ) % (S : ℤ)) := by
        exact_mod_cast heq
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
      push_cast at hsub
      exact hsub
    have hdiff : ((t₁ : ℤ) - (t₂ : ℤ)) % (S : ℤ) = 0 := by
      simpa [show (t₁ : ℤ) + j - ((t₂ : ℤ) + j) = (t₁ : ℤ) - t₂ by ring] using hz
    have hdvd : (S : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) := Int.dvd_of_emod_eq_zero hdiff
    rcases hdvd with ⟨q, hq⟩
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · have : (S : ℤ) * q ≤ -(S : ℤ) := by nlinarith
      omega
    · omega
    · have : (S : ℤ) ≤ (S : ℤ) * q := by nlinarith
      omega
  · have hu' := Finset.mem_range.mp hu
    refine ⟨(u + (S - j % S)) % S, Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩
    have hj_lt : j % S ≤ S := (Nat.mod_lt j hS).le
    calc ((u + (S - j % S)) % S + j) % S
        = ((u + (S - j % S)) + j) % S := Nat.mod_add_mod _ _ _
      _ = ((u + (S - j % S)) + j % S) % S := (Nat.add_mod_mod _ _ _).symm
      _ = (u + S) % S := by rw [Nat.add_assoc, Nat.sub_add_cancel hj_lt]
      _ = u % S := Nat.add_mod_right u S
      _ = u := Nat.mod_eq_of_lt hu'

/-- **Adversarial Hamming-Shell Entropy Pigeonhole:**
1. Exact cyclic window weight identity:
   `∑ t ∈ Finset.range w.length, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w`.
2. If `M₀ ≤ L` and `L * shortcutOnes w > (M₀ - 1) * w.length + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M`,
   then two distinct cyclic positions `t₁ ≠ t₂ < w.length` share the same length-`L` subword
   in some Hamming shell `M₀ ≤ shortcutOnes (cyclicSubword w t₁ L)`. -/
theorem adversarial_weight_shell_entropy_pigeonhole :
    (∀ (w : List Bool) (L : ℕ), 1 ≤ w.length →
      ∑ t ∈ Finset.range w.length, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w) ∧
    (∀ (w : List Bool) (L M₀ : ℕ), 1 ≤ w.length → M₀ ≤ L →
      (M₀ - 1) * w.length + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M < L * shortcutOnes w →
      ∃ t₁ t₂, t₁ < w.length ∧ t₂ < w.length ∧ t₁ ≠ t₂ ∧
        cyclicSubword w t₁ L = cyclicSubword w t₂ L ∧
        M₀ ≤ shortcutOnes (cyclicSubword w t₁ L)) := by
  have hsum_id : ∀ (w : List Bool) (L : ℕ), 1 ≤ w.length →
      ∑ t ∈ Finset.range w.length, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w := by
    intro w L hw
    have h1 : ∀ t, shortcutOnes (cyclicSubword w t L) =
        ∑ j ∈ Finset.range L, if wordAt w ((t + j) % w.length) then 1 else 0 :=
      fun t => shortcutOnes_map_range (fun j => wordAt w ((t + j) % w.length)) L
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range L,
        (∑ t ∈ Finset.range w.length, if wordAt w ((t + j) % w.length) then 1 else 0) =
          shortcutOnes w := by
      intro j _
      rw [shortcutOnes_eq_sum_wordAt]
      exact cyclic_shift_sum_eq w.length j hw (fun t => if wordAt w t then 1 else 0)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨hsum_id, ?_⟩
  intro w L M₀ hw hM0 hstrict
  by_contra hnocoll
  push Not at hnocoll
  set S := w.length
  set A_lo := (Finset.range S).filter (fun t => shortcutOnes (cyclicSubword w t L) < M₀)
  set A_hi := (Finset.range S).filter (fun t => M₀ ≤ shortcutOnes (cyclicSubword w t L))
  have hinj : Set.InjOn (fun t => cyclicSubword w t L) (A_hi : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    by_contra hne
    have h1 := Finset.mem_filter.mp ht1
    have h2 := Finset.mem_filter.mp ht2
    exact Nat.not_lt_of_ge h1.2
      (hnocoll t₁ t₂ (Finset.mem_range.mp h1.1) (Finset.mem_range.mp h2.1) hne heq)
  choose sM hsM_mem hsM_card using word_list_card_eq_choose L
  have himg_sub : A_hi.image (fun t => cyclicSubword w t L) ⊆
      (Finset.Icc M₀ L).biUnion sM := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have htf := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨shortcutOnes (cyclicSubword w t L), ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨htf.2, ?_⟩
      simpa [cyclicSubword_length] using shortcutOnes_le_length (cyclicSubword w t L)
    · exact hsM_mem (shortcutOnes (cyclicSubword w t L)) (cyclicSubword w t L)
        (cyclicSubword_length w t L) rfl
  have hcard_hi : A_hi.card ≤ ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M := by
    calc A_hi.card = (A_hi.image (fun t => cyclicSubword w t L)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc M₀ L).biUnion sM).card := Finset.card_le_card himg_sub
      _ ≤ ∑ M ∈ Finset.Icc M₀ L, (sM M).card := Finset.card_biUnion_le
      _ = ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M := Finset.sum_congr rfl fun M _ => hsM_card M
  have hsum_split : L * shortcutOnes w =
      (∑ t ∈ A_lo, shortcutOnes (cyclicSubword w t L)) +
      (∑ t ∈ A_hi, shortcutOnes (cyclicSubword w t L)) := by
    rw [← hsum_id w L hw]
    have heq := Finset.sum_filter_add_sum_filter_not (Finset.range S)
      (fun t => shortcutOnes (cyclicSubword w t L) < M₀)
      (fun t => shortcutOnes (cyclicSubword w t L))
    have hA_hi : A_hi = (Finset.range S).filter (fun t => ¬ shortcutOnes (cyclicSubword w t L) < M₀) := by
      ext t; simp [A_hi]
    rw [← hA_hi] at heq
    exact heq.symm
  have hlo_le : ∑ t ∈ A_lo, shortcutOnes (cyclicSubword w t L) ≤ (M₀ - 1) * S := by
    have h1 : ∑ t ∈ A_lo, shortcutOnes (cyclicSubword w t L) ≤ ∑ _t ∈ A_lo, (M₀ - 1) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hlt := (Finset.mem_filter.mp ht).2
      omega
    have h2 : A_lo.card ≤ S := by
      calc A_lo.card ≤ (Finset.range S).card := Finset.card_filter_le _ _
        _ = S := Finset.card_range S
    rw [Finset.sum_const, smul_eq_mul, mul_comm A_lo.card (M₀ - 1)] at h1
    exact le_trans h1 (Nat.mul_le_mul_left (M₀ - 1) h2)
  have hhi_le : ∑ t ∈ A_hi, shortcutOnes (cyclicSubword w t L) ≤
      L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M := by
    have h1 : ∑ t ∈ A_hi, shortcutOnes (cyclicSubword w t L) ≤ ∑ _t ∈ A_hi, L := by
      refine Finset.sum_le_sum fun t _ => ?_
      simpa [cyclicSubword_length] using shortcutOnes_le_length (cyclicSubword w t L)
    rw [Finset.sum_const, smul_eq_mul, mul_comm A_hi.card L] at h1
    exact le_trans h1 (Nat.mul_le_mul_left L hcard_hi)
  omega

/-! ## 4. Binary Entropy Bound & Unconditional Superlinear Cycle Height Floor -/

/-- Binary Shannon entropy `H_2(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2

lemma binEntropy_strictAntiOn :
    StrictAntiOn binEntropy (Set.Ico (1 / 2 : ℝ) 1) := by
  have hconv : Convex ℝ (Set.Ico (1 / 2 : ℝ) 1) := convex_Ico _ _
  have hcont : ContinuousOn binEntropy (Set.Ico (1 / 2 : ℝ) 1) := by
    unfold binEntropy
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul continuousOn_id.neg ?_
      exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [hx.1]))
    · refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_
      refine ContinuousOn.comp Real.continuousOn_log (continuousOn_const.sub continuousOn_id)
        (fun x hx => ne_of_gt (by linarith [hx.2]))
  refine strictAntiOn_of_deriv_neg hconv hcont ?_
  intro p hp
  rw [interior_Ico] at hp
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log p - 1) p := by
    convert (hasDerivAt_id' p).neg.mul (Real.hasDerivAt_log hp0.ne') using 1
    simp only [Pi.neg_apply]; field_simp [hp0.ne']; ring
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-Real.log (1 - p) - 1) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p) using 1
      norm_num
    have hlog := HasDerivAt.comp p (Real.hasDerivAt_log hp1.ne') hsub
    convert hsub.mul hlog using 1
    · funext x; rfl
    · dsimp only [Function.comp_def]; field_simp [hp1.ne']; ring
  have hbin : HasDerivAt binEntropy ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
    convert (hd1.sub hd2).div_const (Real.log 2) using 1
    · funext x; unfold binEntropy; rfl
    · ring
  rw [hbin.deriv]
  refine div_neg_of_neg_of_pos ?_ hlog2_pos
  exact sub_neg.mpr (Real.log_lt_log hp1 (by linarith [hp.1]))

lemma binEntropy_p0_bounds :
    0 < binEntropy (Real.log 2 / Real.log 3) ∧
    (10526 / 10000 : ℝ) < 1 / binEntropy (Real.log 2 / Real.log 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p₀ : ℝ := Real.log 2 / Real.log 3
  have hp0_gt_q : (306 / 485 : ℝ) < p₀ := by
    dsimp only [p₀]
    rw [div_lt_div_iff₀ (by norm_num) hlog3_pos]
    have hnat : ((3 ^ 17) ^ 6) ^ 3 < ((2 ^ 11) ^ 11) ^ 4 * 2 := by
      set_option exponentiation.threshold 512 in decide
    have hR : (((3 : ℝ) ^ 17) ^ 6) ^ 3 < (((2 : ℝ) ^ 11) ^ 11) ^ 4 * 2 := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl]
  have hp0_lt_1 : p₀ < 1 := by
    dsimp only [p₀]
    rw [div_lt_one hlog3_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hlog2_pos hlog3_pos
  have h1p0_pos : 0 < 1 - p₀ := by linarith
  have hH_pos : 0 < binEntropy p₀ := by
    unfold binEntropy
    refine div_pos ?_ hlog2_pos
    have h1 : 0 < -p₀ * Real.log p₀ := by
      have hl : Real.log p₀ < 0 := Real.log_neg hp0_pos hp0_lt_1
      nlinarith
    have h2 : 0 < -(1 - p₀) * Real.log (1 - p₀) := by
      have hl : Real.log (1 - p₀) < 0 := Real.log_neg h1p0_pos (by linarith)
      nlinarith
    linarith
  have hH_lt_q : binEntropy p₀ < binEntropy (306 / 485 : ℝ) := by
    apply binEntropy_strictAntiOn
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by linarith, hp0_lt_1⟩
    · exact hp0_gt_q
  have hlog_b1 : Real.log (485 / 306 : ℝ) < 4606 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4606 / 10000) 6
    have hnum : (485 / 306 : ℝ) < ∑ i ∈ Finset.range 6, (4606 / 10000 : ℝ) ^ i / i.factorial := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hlog_b2 : Real.log (485 / 179 : ℝ) < 9968 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9968 / 10000) 8
    have hnum : (485 / 179 : ℝ) < ∑ i ∈ Finset.range 8, (9968 / 10000 : ℝ) ^ i / i.factorial := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hHq_lt : binEntropy (306 / 485 : ℝ) < 10000 / 10526 := by
    unfold binEntropy
    have hinv1 : -Real.log (306 / 485 : ℝ) = Real.log (485 / 306 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hinv2 : -Real.log (1 - 306 / 485 : ℝ) = Real.log (485 / 179 : ℝ) := by
      rw [show (1 - 306 / 485 : ℝ) = 179 / 485 by norm_num, ← Real.log_inv]; norm_num
    have hnum_eq : -(306 / 485 : ℝ) * Real.log (306 / 485 : ℝ) -
        (1 - 306 / 485 : ℝ) * Real.log (1 - 306 / 485 : ℝ) =
        (306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) +
          (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ) := by
      calc -(306 / 485 : ℝ) * Real.log (306 / 485 : ℝ) -
            (1 - 306 / 485 : ℝ) * Real.log (1 - 306 / 485 : ℝ)
          = (306 / 485 : ℝ) * (-Real.log (306 / 485 : ℝ)) +
              (179 / 485 : ℝ) * (-Real.log (1 - 306 / 485 : ℝ)) := by ring
        _ = (306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) +
              (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ) := by rw [hinv1, hinv2]
    rw [hnum_eq, div_lt_iff₀ hlog2_pos]
    have hlog2_gt := Real.log_two_gt_d9
    have hnum_lt : (306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) +
        (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ) <
        (306 / 485 : ℝ) * (4606 / 10000) + (179 / 485 : ℝ) * (9968 / 10000) := by
      linarith
    have hnum2 : (306 / 485 : ℝ) * (4606 / 10000 : ℝ) + (179 / 485 : ℝ) * (9968 / 10000) <
        (10000 / 10526 : ℝ) * 0.6931471803 := by norm_num
    nlinarith
  have hH_lt : binEntropy p₀ < 10000 / 10526 := lt_trans hH_lt_q hHq_lt
  refine ⟨hH_pos, ?_⟩
  rw [lt_div_iff₀ hH_pos]
  linarith

lemma two_pow_le_three_pow_mul_max_add_two
    (S x₀ x_max : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (hx_max : ∀ t < S, iterShortcut t x₀ ≤ x_max) :
    2 ^ S ≤ 3 ^ shortcutOnes (parityVec S x₀) * (x_max + 2) := by
  set O := (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 = 1)
  have hm_eq : O.card = shortcutOnes (parityVec S x₀) := by
    have h1 : shortcutOnes (parityVec S x₀) =
        ∑ t ∈ Finset.range S, if iterShortcut t x₀ % 2 = 1 then 1 else 0 := by
      rw [shortcutOnes_eq_sum_wordAt, parityVec_length]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [wordAt_parityVec S x₀ t (Finset.mem_range.mp ht)]
      simp
    rw [h1, Finset.card_filter]
  set m := shortcutOnes (parityVec S x₀)
  have hprod_step : 2 ^ S * ∏ t ∈ Finset.range S, iterShortcut (t + 1) x₀ =
      (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
      (∏ t ∈ O, (3 * iterShortcut t x₀ + 1)) := by
    have h2 : 2 ^ S * ∏ t ∈ Finset.range S, iterShortcut (t + 1) x₀ =
        ∏ t ∈ Finset.range S, (2 * iterShortcut (t + 1) x₀) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h2]
    have hstep_eq : ∀ t, 2 * iterShortcut (t + 1) x₀ =
        if iterShortcut t x₀ % 2 = 1 then 3 * iterShortcut t x₀ + 1 else iterShortcut t x₀ := by
      intro t
      rw [iterShortcut_succ_right]
      unfold shortcutStep
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · omega
    have heq1 : (∏ t ∈ Finset.range S, (2 * iterShortcut (t + 1) x₀)) =
        (∏ t ∈ Finset.range S,
          if iterShortcut t x₀ % 2 = 1 then 3 * iterShortcut t x₀ + 1 else iterShortcut t x₀) :=
      Finset.prod_congr rfl fun t _ => hstep_eq t
    rw [heq1, ← Finset.prod_filter_mul_prod_filter_not (Finset.range S)
      (fun t => iterShortcut t x₀ % 2 = 1)]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
  have hprod_shift : ∏ t ∈ Finset.range S, iterShortcut (t + 1) x₀ =
      ∏ t ∈ Finset.range S, iterShortcut t x₀ := by
    have hS1 : S = (S - 1) + 1 := by omega
    conv_lhs => rw [hS1, Finset.prod_range_succ, show (S - 1) + 1 = S by omega, hcyc]
    conv_rhs => rw [hS1, Finset.prod_range_succ']
    simp only [iterShortcut]
  have hprod_split : ∏ t ∈ Finset.range S, iterShortcut t x₀ =
      (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
      (∏ t ∈ O, iterShortcut t x₀) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range S)
      (fun t => iterShortcut t x₀ % 2 = 1), mul_comm]
  rw [hprod_shift, hprod_split] at hprod_step
  have heven_pos : 0 < ∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1),
      iterShortcut t x₀ :=
    Finset.prod_pos fun t _ => iterShortcut_pos hx t
  have hcycle_prod : 2 ^ S * ∏ t ∈ O, iterShortcut t x₀ = ∏ t ∈ O, (3 * iterShortcut t x₀ + 1) := by
    have hmul : (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
        (2 ^ S * ∏ t ∈ O, iterShortcut t x₀) =
        (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
        (∏ t ∈ O, (3 * iterShortcut t x₀ + 1)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left heven_pos hmul
  have hinj_O : Set.InjOn (fun t => iterShortcut t x₀) (O : Set ℕ) := by
    intro a ha b hb hab
    exact primitive_cycle_orbit_injOn hcyc hprim
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  set O_vals := O.image (fun t => iterShortcut t x₀)
  have hO_card : O_vals.card = m := by
    rw [Finset.card_image_of_injOn hinj_O, hm_eq]
  have hvals_sub : O_vals ⊆ Finset.Icc 1 x_max := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    exact Finset.mem_Icc.mpr ⟨iterShortcut_pos hx t, hx_max t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)⟩
  have hm_le_xmax : m ≤ x_max := by
    calc m = O_vals.card := hO_card.symm
      _ ≤ (Finset.Icc 1 x_max).card := Finset.card_le_card hvals_sub
      _ = x_max := by simp
  have hcycle_vals : 2 ^ S * ∏ y ∈ O_vals, y = ∏ y ∈ O_vals, (3 * y + 1) := by
    rw [Finset.prod_image hinj_O, Finset.prod_image hinj_O]
    exact hcycle_prod
  let f := O_vals.orderEmbOfFin hO_card
  have hf_pos : ∀ k : Fin m, k.1 + 1 ≤ f k := by
    intro k
    have h1 : ∀ i : ℕ, (hi : i < m) → i + 1 ≤ f ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hmem : f ⟨0, hi⟩ ∈ O_vals := Finset.orderEmbOfFin_mem O_vals hO_card ⟨0, hi⟩
        exact (Finset.mem_Icc.mp (hvals_sub hmem)).1
      | succ i ih =>
        intro hi
        have hi' : i < m := by omega
        have ih' := ih hi'
        have hlt : f ⟨i, hi'⟩ < f ⟨i + 1, hi⟩ := f.strictMono (by simp [Fin.lt_def])
        omega
    exact h1 k.1 k.2
  have hterm : ∀ k : Fin m, (3 * f k + 1) * (k.1 + 2) ≤ 3 * (k.1 + 3) * f k := by
    intro k
    have hk := hf_pos k
    nlinarith
  have hO_eq : O_vals = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hmem : y ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin O_vals hO_card]
        exact hy
      exact hmem
    · rintro ⟨k, rfl⟩
      exact Finset.orderEmbOfFin_mem O_vals hO_card k
  have hprod_ord : (∏ y ∈ O_vals, (3 * y + 1)) = ∏ k : Fin m, (3 * f k + 1) := by
    rw [hO_eq, Finset.prod_image (fun a _ b _ h => f.injective h)]
  have hprod_ord2 : (∏ y ∈ O_vals, y) = ∏ k : Fin m, f k := by
    rw [hO_eq, Finset.prod_image (fun a _ b _ h => f.injective h)]
  have hprod_ineq : (∏ k : Fin m, (3 * f k + 1)) * (∏ k : Fin m, (k.1 + 2)) ≤
      3 ^ m * (∏ k : Fin m, (k.1 + 3)) * (∏ k : Fin m, f k) := by
    calc (∏ k : Fin m, (3 * f k + 1)) * (∏ k : Fin m, (k.1 + 2))
        = ∏ k : Fin m, ((3 * f k + 1) * (k.1 + 2)) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ k : Fin m, (3 * (k.1 + 3) * f k) := Finset.prod_le_prod fun k _ => hterm k
      _ = (∏ k : Fin m, (3 * (k.1 + 3))) * (∏ k : Fin m, f k) := Finset.prod_mul_distrib
      _ = (3 ^ m * ∏ k : Fin m, (k.1 + 3)) * (∏ k : Fin m, f k) := by
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htel : ∀ n : ℕ, 2 * ∏ k ∈ Finset.range n, (k + 3) =
      (n + 2) * ∏ k ∈ Finset.range n, (k + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc 2 * ((∏ k ∈ Finset.range n, (k + 3)) * (n + 3))
          = (2 * ∏ k ∈ Finset.range n, (k + 3)) * (n + 3) := by ring
        _ = ((n + 2) * ∏ k ∈ Finset.range n, (k + 2)) * (n + 3) := by rw [ih]
        _ = (n + 1 + 2) * ((∏ k ∈ Finset.range n, (k + 2)) * (n + 2)) := by ring
  have htel_fin : 2 * ∏ k : Fin m, (k.1 + 3) = (m + 2) * ∏ k : Fin m, (k.1 + 2) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => k + 3) m,
      Fin.prod_univ_eq_prod_range (fun k => k + 2) m]
    exact htel m
  have hden_pos : 0 < ∏ k : Fin m, (k.1 + 2) := Finset.prod_pos fun k _ => by omega
  have hvals_pos : 0 < ∏ k : Fin m, f k := by
    rw [← hprod_ord2]
    exact Finset.prod_pos fun y hy => (Finset.mem_Icc.mp (hvals_sub hy)).1
  have h2_mul : 2 * 2 ^ S * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k) ≤
      3 ^ m * (m + 2) * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k) := by
    calc 2 * 2 ^ S * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k)
        = 2 * ((2 ^ S * ∏ k : Fin m, f k) * ∏ k : Fin m, (k.1 + 2)) := by ring
      _ = 2 * ((∏ k : Fin m, (3 * f k + 1)) * ∏ k : Fin m, (k.1 + 2)) := by
          rw [← hprod_ord, ← hprod_ord2, hcycle_vals]
      _ ≤ 2 * (3 ^ m * (∏ k : Fin m, (k.1 + 3)) * ∏ k : Fin m, f k) :=
          Nat.mul_le_mul_left 2 hprod_ineq
      _ = 3 ^ m * (2 * ∏ k : Fin m, (k.1 + 3)) * ∏ k : Fin m, f k := by ring
      _ = 3 ^ m * ((m + 2) * ∏ k : Fin m, (k.1 + 2)) * ∏ k : Fin m, f k := by rw [htel_fin]
      _ = 3 ^ m * (m + 2) * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k) := by ring
  have h2_le : 2 * 2 ^ S ≤ 3 ^ m * (m + 2) := by
    have h1 := Nat.le_of_mul_le_mul_right h2_mul hvals_pos
    exact Nat.le_of_mul_le_mul_right h1 hden_pos
  have hm2_le : m + 2 ≤ 2 * (x_max + 2) := by omega
  have h2_le2 : 2 * 2 ^ S ≤ 2 * (3 ^ m * (x_max + 2)) := by
    calc 2 * 2 ^ S ≤ 3 ^ m * (m + 2) := h2_le
      _ ≤ 3 ^ m * (2 * (x_max + 2)) := Nat.mul_le_mul_left _ hm2_le
      _ = 2 * (3 ^ m * (x_max + 2)) := by ring
  exact Nat.le_of_mul_le_mul_left h2_le2 (by decide)

private lemma choose_antitone_tail (L M : ℕ) (hML : L ≤ 2 * M + 1) :
    Nat.choose L (M + 1) ≤ Nat.choose L M := by
  by_cases hM : M < L
  · have h1 := Nat.choose_succ_right_eq L M
    have h2 : Nat.choose L M * (L - M) ≤ Nat.choose L M * (M + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos M)
  · have hge : L < M + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hge]
    exact Nat.zero_le _

lemma sum_Icc_choose_le (L M₀ : ℕ) (hM0 : M₀ ≤ L) (hhalf : L ≤ 2 * M₀) :
    ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M ≤ (L + 1) * Nat.choose L M₀ := by
  have hmono_d : ∀ d, M₀ + d ≤ L → Nat.choose L (M₀ + d) ≤ Nat.choose L M₀ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : Nat.choose L (M₀ + d + 1) ≤ Nat.choose L (M₀ + d) :=
        choose_antitone_tail L (M₀ + d) (by omega)
      exact le_trans h1 (ih (by omega))
  have hmono : ∀ M ∈ Finset.Icc M₀ L, Nat.choose L M ≤ Nat.choose L M₀ := by
    intro M hM
    have hM' := Finset.mem_Icc.mp hM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM'.1
    exact hmono_d d hM'.2
  calc ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M
      ≤ ∑ _M ∈ Finset.Icc M₀ L, Nat.choose L M₀ := Finset.sum_le_sum hmono
    _ = (Finset.Icc M₀ L).card * Nat.choose L M₀ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (L + 1) * Nat.choose L M₀ := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]
        omega

lemma choose_le_two_pow_binEntropy (L M : ℕ) (hM_pos : 1 ≤ M) (hML : M < L) :
    (Nat.choose L M : ℝ) ≤
      Real.exp ((L : ℝ) * binEntropy ((M : ℝ) / (L : ℝ)) * Real.log 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set p : ℝ := (M : ℝ) / (L : ℝ)
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hM_pos) hL_pos
  have hp_lt1 : p < 1 := by
    rw [div_lt_one hL_pos]; exact_mod_cast hML
  have h1p_pos : 0 < 1 - p := by linarith
  have hsum_one : ∑ k ∈ Finset.range (L + 1),
      (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k) = 1 := by
    calc ∑ k ∈ Finset.range (L + 1), (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k)
        = ∑ k ∈ Finset.range (L + 1), p ^ k * (1 - p) ^ (L - k) * (Nat.choose L k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
      _ = (p + (1 - p)) ^ L := (add_pow p (1 - p) L).symm
      _ = 1 := by simp
  have hsingle : (Nat.choose L M : ℝ) * p ^ M * (1 - p) ^ (L - M) ≤ 1 := by
    have hs := Finset.single_le_sum
      (f := fun k => (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k))
      (fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _))
        (pow_nonneg h1p_pos.le _))
      (Finset.mem_range.mpr (by omega : M < L + 1))
    rwa [hsum_one] at hs
  have hprod_pos : 0 < p ^ M * (1 - p) ^ (L - M) := by positivity
  have hle_inv : (Nat.choose L M : ℝ) ≤ (p ^ M * (1 - p) ^ (L - M))⁻¹ := by
    rw [← one_mul ((p ^ M * (1 - p) ^ (L - M))⁻¹)]
    refine (le_mul_inv_iff₀ hprod_pos).mpr ?_
    calc (Nat.choose L M : ℝ) * (p ^ M * (1 - p) ^ (L - M))
        = (Nat.choose L M : ℝ) * p ^ M * (1 - p) ^ (L - M) := by ring
      _ ≤ 1 := hsingle
  have hexp_eq : (p ^ M * (1 - p) ^ (L - M))⁻¹ =
      Real.exp ((L : ℝ) * binEntropy p * Real.log 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hML_real : ((L - M : ℕ) : ℝ) = (L : ℝ) - (M : ℝ) := by
      rw [Nat.cast_sub hML.le]
    have hL_p : (L : ℝ) * p = (M : ℝ) := by
      dsimp only [p]; field_simp [hL_pos.ne']
    have hL_1p : (L : ℝ) * (1 - p) = (L : ℝ) - (M : ℝ) := by
      dsimp only [p]; field_simp [hL_pos.ne']
    rw [← Real.exp_log (inv_pos.mpr hprod_pos)]
    congr 1
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      hML_real]
    unfold binEntropy
    calc -((M : ℝ) * Real.log p + ((L : ℝ) - (M : ℝ)) * Real.log (1 - p))
        = -((L : ℝ) * p * Real.log p + (L : ℝ) * (1 - p) * Real.log (1 - p)) := by
            rw [hL_p, hL_1p]
      _ = (L : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)) := by ring
      _ = (L : ℝ) * ((-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
  exact le_trans hle_inv (le_of_eq hexp_eq)

lemma mod_sub_add_cancel_left (t L S : ℕ) (hS : 0 < S) :
    ((t + L) % S + L * S - L) % S = t % S := by
  have h1 : (t + L) % S + L * S - L + L = (t + L) % S + L * S := by
    have : L ≤ L * S := Nat.le_mul_of_pos_right L hS
    omega
  have hz : ((((t + L) % S + L * S - L : ℕ) : ℤ) - (t : ℤ)) % (S : ℤ) = 0 := by
    have hmod_eq : ((t + L) % S + L * S - L + L) % S = (t + L) % S := by
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hmod : (((((t + L) % S + L * S - L + L : ℕ) : ℤ)) % (S : ℤ)) =
        (((t + L : ℕ) : ℤ) % (S : ℤ)) := by exact_mod_cast hmod_eq
    have hs := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
    push_cast at hs
    simpa [show (((t + L) % S + L * S - L : ℕ) : ℤ) + L - (t + L) =
      (((t + L) % S + L * S - L : ℕ) : ℤ) - t by ring] using hs
  exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz

lemma add_mod_ne_add_mod (t₁ t₂ L S : ℕ) (h1 : t₁ < S) (h2 : t₂ < S) (hne : t₁ ≠ t₂) :
    (t₁ + L) % S ≠ (t₂ + L) % S := by
  intro heq
  have hmod : (((t₁ + L : ℕ) : ℤ) % (S : ℤ)) = (((t₂ + L : ℕ) : ℤ) % (S : ℤ)) := by
    exact_mod_cast heq
  have hs := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  push_cast at hs
  have hdiff : ((t₁ : ℤ) - (t₂ : ℤ)) % (S : ℤ) = 0 := by
    simpa [show (t₁ : ℤ) + L - ((t₂ : ℤ) + L) = (t₁ : ℤ) - t₂ by ring] using hs
  rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · have hq1 : q ≤ -1 := by omega
    have := Int.mul_le_mul_of_nonneg_left hq1 (by omega : (0 : ℤ) ≤ S)
    omega
  · apply hne; omega
  · have hq1 : 1 ≤ q := by omega
    have := Int.mul_le_mul_of_nonneg_left hq1 (by omega : (0 : ℤ) ≤ S)
    omega

private lemma h3_algebra (p₀ δ' h₀ δ log2 log3 logS η : ℝ)
    (hp0 : p₀ = log2 / log3) (hl2 : log2 ≠ 0) (hl3 : log3 ≠ 0) (hh : h₀ + δ ≠ 0) :
    (p₀ - 2 * η) * (((1 - δ') / (log2 * (h₀ + δ))) * logS) * log3 =
      (((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) * logS := by
  subst hp0; field_simp

lemma one_third_rpow_le_three_pow
    (S L M₀ : ℕ) (α p₀ η δ' h₀ δ L_real A_L : ℝ)
    (hS : 1 ≤ S) (hp0 : p₀ = Real.log 2 / Real.log 3)
    (hAL : A_L = (1 - δ') / (Real.log 2 * (h₀ + δ)))
    (hLreal : L_real = A_L * Real.log (S : ℝ))
    (hH_pos : 0 < h₀) (hδ_pos : 0 < δ)
    (hη_half : 1 / 2 < p₀ - 2 * η) (hp0_lt1 : p₀ < 1) (hη_pos : 0 < η)
    (hM0_ge : (p₀ - 2 * η) * (L : ℝ) ≤ (M₀ : ℝ))
    (hL_lb : L_real - 1 ≤ (L : ℝ))
    (hexp : α ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) :
    (1 / 3 : ℝ) * (S : ℝ) ^ α ≤ (3 : ℝ) ^ M₀ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have h_exp : α * Real.log (S : ℝ) - Real.log 3 ≤ (M₀ : ℝ) * Real.log 3 := by
    have h1 : (p₀ - 2 * η) * (L : ℝ) * Real.log 3 ≤ (M₀ : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hM0_ge hlog3_pos.le
    have hnn : 0 ≤ (p₀ - 2 * η) * Real.log 3 :=
      mul_nonneg (by linarith only [hη_half]) hlog3_pos.le
    have h2 : (p₀ - 2 * η) * (L_real - 1) * Real.log 3 ≤ (p₀ - 2 * η) * (L : ℝ) * Real.log 3 := by
      have hmul := mul_le_mul_of_nonneg_left hL_lb hnn
      linarith only [hmul]
    have h3 : (p₀ - 2 * η) * L_real * Real.log 3 =
        (((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) * Real.log (S : ℝ) := by
      rw [hLreal, hAL]
      exact h3_algebra p₀ δ' h₀ δ (Real.log 2) (Real.log 3) (Real.log (S : ℝ)) η
        hp0 hlog2_pos.ne' hlog3_pos.ne' (by linarith only [hH_pos, hδ_pos])
    have h4 : α * Real.log (S : ℝ) ≤
        (((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) * Real.log (S : ℝ) :=
      mul_le_mul_of_nonneg_right hexp (Real.log_nonneg (by exact_mod_cast hS))
    have h5 : (p₀ - 2 * η) * Real.log 3 ≤ Real.log 3 := by
      have hle1 : p₀ - 2 * η ≤ 1 := by linarith only [hp0_lt1, hη_pos]
      calc (p₀ - 2 * η) * Real.log 3 ≤ 1 * Real.log 3 := mul_le_mul_of_nonneg_right hle1 hlog3_pos.le
        _ = Real.log 3 := one_mul _
    linarith only [h1, h2, h3, h4, h5]
  have h_exps := Real.exp_le_exp.mpr h_exp
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3), mul_comm α (Real.log (S : ℝ)),
    ← Real.rpow_def_of_pos hS_posR, mul_comm (M₀ : ℝ) (Real.log 3)] at h_exps
  have h3pow : Real.exp (Real.log 3 * (M₀ : ℝ)) = (3 : ℝ) ^ M₀ := by
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
  rw [h3pow] at h_exps
  linarith only [h_exps, show (S : ℝ) ^ α / 3 = (1 / 3 : ℝ) * (S : ℝ) ^ α by ring]


end CollatzAnalytic.BidirectionalSubwordCollisionVise
