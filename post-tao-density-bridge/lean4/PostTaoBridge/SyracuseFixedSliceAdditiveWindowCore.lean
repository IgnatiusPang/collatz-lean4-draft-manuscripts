/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.SyracuseFixedSliceCombinatoricsBase
import PostTaoBridge.TwistedMultiscaleL1Decay
import PostTaoBridge.DoubleExpStationaryLp

/-!
# Track A6 (Module 2B, #215): Fixed-`S` Syracuse Additive Pair-Capacity Depth

Combines:
1. Central-band stars-and-bars lower bound `((4 : ℝ)^n) / (2 * (2n + 1)) ≤ choose (S - 1) (n - 1)`;
2. Exact half-tail mass `negBin_ge_two_n_eq_half` + `V = 2` Chebyshev upper-tail concentration
   giving `1 / 4 ≤ ∑_{S ∈ [2n, 2n + n/20]} P(S)`;
3. **Principal Declaration #215 (`syracuse_fixed_slice_additive_pair_depth`):**
   Applying `three_adic_finite_law_pair_bound` (`#214`) at `k = 12` on the additive window
   `Ico ((11 * n) / 10) (2 * n)` yields linear pair-capacity mass `c_pair * n ≤ ∑ pairCap3`.
-/

namespace PostTaoBridge.SyracuseFixedSliceAdditiveWindowCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ThreeAdicEntropyPairCalculus
open PostTaoBridge.SyracuseFixedSliceCombinatoricsBase
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.DoubleExpStationaryLp

noncomputable section

/-! ## 1. Stars-and-Bars Central Lower Bound & Half-Tail Mass Identity -/

theorem central_choose_lower_bound {n S : ℕ} (hn : 1 ≤ n) (hS : 2 * n ≤ S) :
    ((4 : ℝ) ^ n) / (2 * (2 * (n : ℝ) + 1)) ≤ (Nat.choose (S - 1) (n - 1) : ℝ) := by
  have h1 : 2 * n - 1 ≤ S - 1 := by omega
  have hmono : Nat.choose (2 * n - 1) (n - 1) ≤ Nat.choose (S - 1) (n - 1) :=
    Nat.choose_le_choose (n - 1) h1
  have hsym : Nat.choose (2 * n - 1) (n - 1) = Nat.choose (2 * n - 1) n := by
    have heq := Nat.choose_symm (show n - 1 ≤ 2 * n - 1 by omega)
    rw [show 2 * n - 1 - (n - 1) = n by omega] at heq
    exact heq.symm
  have h2n : 2 * Nat.choose (2 * n - 1) (n - 1) = Nat.choose (2 * n) n := by
    have hsucc : Nat.choose ((2 * n - 1) + 1) ((n - 1) + 1) =
        Nat.choose (2 * n - 1) (n - 1) + Nat.choose (2 * n - 1) ((n - 1) + 1) :=
      Nat.choose_succ_succ (2 * n - 1) (n - 1)
    rw [show (2 * n - 1) + 1 = 2 * n by omega, show (n - 1) + 1 = n by omega] at hsucc
    linarith [hsym]
  have hsum_4 : ∑ j ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) j = 4 ^ n := by
    rw [Nat.sum_range_choose, show 2 ^ (2 * n) = (2 ^ 2) ^ n by rw [← pow_mul]]
    norm_num
  have hmid : ∀ j ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) j ≤ Nat.choose (2 * n) n :=
    fun j _ => by
      have hm := Nat.choose_le_middle j (2 * n)
      rwa [show (2 * n) / 2 = n by omega] at hm
  have hpow_le : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
    calc 4 ^ n = ∑ j ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) j := hsum_4.symm
      _ ≤ ∑ _j ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := Finset.sum_le_sum hmid
      _ = (2 * n + 1) * Nat.choose (2 * n) n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hreal : (4 : ℝ) ^ n ≤ 2 * (2 * (n : ℝ) + 1) * (Nat.choose (S - 1) (n - 1) : ℝ) := by
    have hnat : 4 ^ n ≤ 2 * (2 * n + 1) * Nat.choose (S - 1) (n - 1) := by
      calc 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := hpow_le
        _ = 2 * (2 * n + 1) * Nat.choose (2 * n - 1) (n - 1) := by rw [← h2n]; ring
        _ ≤ 2 * (2 * n + 1) * Nat.choose (S - 1) (n - 1) :=
            Nat.mul_le_mul_left _ hmono
    exact_mod_cast hnat
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem negBin_ge_two_n_eq_half {n : ℕ} (hn : 1 ≤ n) :
    1 - ∑ ks ∈ posTuplesLe n (2 * n - 1), (1 / 2 : ℝ) ^ ks.sum = 1 / 2 := by
  rw [posTuplesLe_sum_weight]
  have hsym : ∑ j ∈ Finset.range n, Nat.choose (2 * n - 1) j =
      ∑ j ∈ Finset.Ico n (2 * n), Nat.choose (2 * n - 1) j := by
    refine Finset.sum_bij (fun j _ => 2 * n - 1 - j)
      (fun j hj => by rw [Finset.mem_Ico]; have := Finset.mem_range.mp hj; omega)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega)
      (fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact ⟨2 * n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj => by
        have := Finset.mem_range.mp hj
        exact (Nat.choose_symm (n := 2 * n - 1) (k := j) (by omega)).symm)
  have hsplit : ∑ j ∈ Finset.range (2 * n), Nat.choose (2 * n - 1) j =
      (∑ j ∈ Finset.range n, Nat.choose (2 * n - 1) j) +
        ∑ j ∈ Finset.Ico n (2 * n), Nat.choose (2 * n - 1) j := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) (by omega),
      Nat.Ico_zero_eq_range]
  have htot : ∑ j ∈ Finset.range (2 * n), Nat.choose (2 * n - 1) j = 2 ^ (2 * n - 1) := by
    have hsum := Nat.sum_range_choose (2 * n - 1)
    rwa [show (2 * n - 1) + 1 = 2 * n by omega] at hsum
  have hhalf_nat : 2 * ∑ j ∈ Finset.range n, Nat.choose (2 * n - 1) j = 2 ^ (2 * n - 1) := by
    linarith [hsym, hsplit, htot]
  have hhalf_real : ∑ j ∈ Finset.range n, (Nat.choose (2 * n - 1) j : ℝ) =
      (2 : ℝ) ^ (2 * n - 1) / 2 := by
    have hR : 2 * ∑ j ∈ Finset.range n, (Nat.choose (2 * n - 1) j : ℝ) = (2 : ℝ) ^ (2 * n - 1) := by
      exact_mod_cast hhalf_nat
    linarith
  rw [hhalf_real]
  have hpow : (1 / 2 : ℝ) ^ (2 * n - 1) * (2 : ℝ) ^ (2 * n - 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (2 * n - 1) * ((2 : ℝ) ^ (2 * n - 1) / 2)
      = ((1 / 2 : ℝ) ^ (2 * n - 1) * (2 : ℝ) ^ (2 * n - 1)) / 2 := by ring
    _ = 1 / 2 := by rw [hpow]

/-! ## 2. Central Right-Band Mass Lower Bound (`1 / 4`) -/

private lemma posTuplesLe_sum_eq_band (n M : ℕ) :
    ∑ ks ∈ posTuplesLe n M, (1 / 2 : ℝ) ^ ks.sum =
      ∑ a ∈ Finset.range (M + 1), ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a := by
  have hsplit : posTuplesLe n M =
      (Finset.range (M + 1)).biUnion fun a => posTuplesEq n a := by
    ext ks
    simp only [posTuplesLe_mem_iff, Finset.mem_biUnion, Finset.mem_range, posTuplesEq_mem_iff]
    constructor
    · rintro ⟨hlen, hpos, hsum⟩
      exact ⟨ks.sum, by omega, hlen, hpos, rfl⟩
    · rintro ⟨a, ha, hlen, hpos, rfl⟩
      exact ⟨hlen, hpos, by omega⟩
  rw [hsplit, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hterm : ∑ ks ∈ posTuplesEq n a, (1 / 2 : ℝ) ^ ks.sum =
        ∑ _ks ∈ posTuplesEq n a, (1 / 2 : ℝ) ^ a :=
      Finset.sum_congr rfl fun ks hks => by rw [(posTuplesEq_mem_iff.mp hks).2.2]
    rw [hterm, Finset.sum_const, nsmul_eq_mul]
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ks h1 h2
    exact hne ((posTuplesEq_mem_iff.mp h1).2.2.symm.trans (posTuplesEq_mem_iff.mp h2).2.2)

private lemma syrSliceQ_eq_posTuplesEq_mass {n M a : ℕ} (F : Finset ℕ)
    (_haF : a ∈ F) (haM : a ≤ M) :
    syrSliceQ n F (syrTupleJointLaw n M) a = ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a := by
  unfold syrSliceQ syrTupleJointLaw
  have hset : (posTuplesLe n M).filter (fun ks => ks.sum = a) = posTuplesEq n a := by
    ext ks
    simp only [Finset.mem_filter, posTuplesLe_mem_iff, posTuplesEq_mem_iff]
    exact ⟨fun ⟨⟨hlen, hpos, _⟩, heq⟩ => ⟨hlen, hpos, heq⟩,
      fun ⟨hlen, hpos, heq⟩ => ⟨⟨hlen, hpos, by omega⟩, heq⟩⟩
  have hinner : ∑ ks ∈ posTuplesLe n M,
      ∑ w : ZMod (3 ^ n), (if ks.sum = a ∧ foldSyrZMod n ks 0 = w then (1 / 2 : ℝ) ^ ks.sum else 0) =
      ∑ ks ∈ (posTuplesLe n M).filter (fun ks => ks.sum = a),
        ∑ w : ZMod (3 ^ n), (if foldSyrZMod n ks 0 = w then (1 / 2 : ℝ) ^ ks.sum else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ks _ => ?_
    by_cases hsum : ks.sum = a
    · simp [hsum]
    · simp [hsum]
  have hsum_comm : (∑ w : ZMod (3 ^ n), ∑ ks ∈ posTuplesLe n M with ks.sum = a ∧ foldSyrZMod n ks 0 = w,
      (1 / 2 : ℝ) ^ ks.sum) =
      ∑ ks ∈ posTuplesLe n M, ∑ w : ZMod (3 ^ n),
        if ks.sum = a ∧ foldSyrZMod n ks 0 = w then (1 / 2 : ℝ) ^ ks.sum else 0 := by
    have hrhs : ∀ w : ZMod (3 ^ n),
        (∑ ks ∈ (posTuplesLe n M).filter (fun ks => ks.sum = a ∧ foldSyrZMod n ks 0 = w),
          (1 / 2 : ℝ) ^ ks.sum) =
        ∑ ks ∈ posTuplesLe n M,
          if ks.sum = a ∧ foldSyrZMod n ks 0 = w then (1 / 2 : ℝ) ^ ks.sum else 0 :=
      fun w => Finset.sum_filter _ _
    simp_rw [hrhs]
    exact Finset.sum_comm
  rw [hsum_comm, hinner, hset]
  have hcollapse : ∀ ks ∈ posTuplesEq n a,
      ∑ w : ZMod (3 ^ n), (if foldSyrZMod n ks 0 = w then (1 / 2 : ℝ) ^ ks.sum else 0) =
        (1 / 2 : ℝ) ^ a := by
    intro ks hks
    have hsum : ks.sum = a := (posTuplesEq_mem_iff.mp hks).2.2
    rw [hsum]
    refine Eq.trans (Finset.sum_eq_single (foldSyrZMod n ks 0)
      (fun w _ hw => by split_ifs with heq <;> [exact absurd heq.symm hw; rfl])
      (fun h => absurd (Finset.mem_univ _) h)) ?_
    split_ifs with heq <;> [rfl; exact absurd rfl heq]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_const, nsmul_eq_mul]

private lemma upper_tail_le_one_quarter {n : ℕ} (hn : 6600 ≤ n) :
    1 - ∑ ks ∈ posTuplesLe n (2 * n + n / 20), (1 / 2 : ℝ) ^ ks.sum ≤ 1 / 4 := by
  let Mmax : ℕ := 2 * n + n / 20
  have hn_pos : 0 < n := by omega
  have hdev : ∀ M : ℕ, Mmax < M →
      (∑ a ∈ Finset.Ioc Mmax M, ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a) ≤ 1 / 8 := by
    intro M hMM
    let F : Finset ℕ := Finset.range (M + 1)
    have hvar := syrSliceQ_central_variance_le_two_s n M F
    have hsub : Finset.Ioc Mmax M ⊆ F := fun a ha => by
      rw [Finset.mem_Ioc] at ha
      exact Finset.mem_range.mpr (by omega)
    have hd_pos : 0 < ((n / 20 : ℕ) : ℝ) ^ 2 := by
      have : 1 ≤ n / 20 := by omega
      positivity
    have hterm : ∀ a ∈ Finset.Ioc Mmax M,
        (((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a) * (((n / 20 : ℕ) : ℝ) ^ 2) ≤
          syrSliceQ n F (syrTupleJointLaw n M) a * ((a : ℝ) - 2 * (n : ℝ)) ^ 2 := by
      intro a ha
      have ha_mem := Finset.mem_Ioc.mp ha
      have haF : a ∈ F := hsub ha
      rw [syrSliceQ_eq_posTuplesEq_mass F haF (by omega)]
      have hdiff : ((n / 20 : ℕ) : ℝ) ≤ (a : ℝ) - 2 * (n : ℝ) := by
        have hnat : 2 * n + n / 20 ≤ a := by omega
        have hR : (2 : ℝ) * (n : ℝ) + ((n / 20 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnat
        linarith
      have hsq : ((n / 20 : ℕ) : ℝ) ^ 2 ≤ ((a : ℝ) - 2 * (n : ℝ)) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hsum_bd : (∑ a ∈ Finset.Ioc Mmax M, ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a) *
        (((n / 20 : ℕ) : ℝ) ^ 2) ≤ 2 * (n : ℝ) := by
      rw [Finset.sum_mul]
      calc ∑ a ∈ Finset.Ioc Mmax M,
            (((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a) * (((n / 20 : ℕ) : ℝ) ^ 2)
          ≤ ∑ a ∈ Finset.Ioc Mmax M,
              syrSliceQ n F (syrTupleJointLaw n M) a * ((a : ℝ) - 2 * (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ a ∈ F,
              syrSliceQ n F (syrTupleJointLaw n M) a * ((a : ℝ) - 2 * (n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => ?_
            refine mul_nonneg ?_ (sq_nonneg _)
            unfold syrSliceQ syrTupleJointLaw
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ ≤ 2 * (n : ℝ) := hvar
    have hdiv : (∑ a ∈ Finset.Ioc Mmax M, ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a) ≤
        2 * (n : ℝ) / (((n / 20 : ℕ) : ℝ) ^ 2) := (le_div_iff₀ hd_pos).mpr hsum_bd
    have hn20 : (n : ℝ) ≤ 20 * ((n / 20 : ℕ) : ℝ) + 19 := by
      have hmod := Nat.div_add_mod n 20
      have hlt : n % 20 ≤ 19 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by decide))
      have hR : (20 : ℝ) * ((n / 20 : ℕ) : ℝ) + ((n % 20 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hmod
      have h19 : ((n % 20 : ℕ) : ℝ) ≤ 19 := by exact_mod_cast hlt
      linarith
    have h330 : (330 : ℝ) ≤ ((n / 20 : ℕ) : ℝ) := by
      have : 330 ≤ n / 20 := by omega
      exact_mod_cast this
    have hk_le : 2 * (n : ℝ) ≤ 41 * ((n / 20 : ℕ) : ℝ) := by linarith
    have hk_sq : 41 * ((n / 20 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * (((n / 20 : ℕ) : ℝ) ^ 2) := by nlinarith
    have h800 : 2 * (n : ℝ) ≤ (1 / 8 : ℝ) * (((n / 20 : ℕ) : ℝ) ^ 2) := hk_le.trans hk_sq
    exact hdiv.trans ((div_le_iff₀ hd_pos).mpr h800)
  let Cpoly : ℝ := (2 * (1 + (n : ℝ) / (1 - (2 / 3 : ℝ)))) ^ n
  have hC_pos : 0 < Cpoly := by dsimp [Cpoly]; positivity
  have hnc_pos : 0 < (n : ℝ) * Cpoly := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 8) hnc_pos)
    (by norm_num : (3 / 4 : ℝ) < 1)
  let M : ℕ := max (Mmax + 1) M₀
  have htail_M : 1 - ∑ ks ∈ posTuplesLe n M, (1 / 2 : ℝ) ^ ks.sum ≤ 1 / 8 := by
    rw [posTuplesLe_sum_weight]
    have hchoose : ∑ j ∈ Finset.range n, (Nat.choose M j : ℝ) ≤ (n : ℝ) * ((M + 1 : ℕ) : ℝ) ^ n := by
      calc ∑ j ∈ Finset.range n, (Nat.choose M j : ℝ)
          ≤ ∑ _j ∈ Finset.range n, ((M + 1 : ℕ) : ℝ) ^ n := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ n := (Finset.mem_range.mp hj).le
            have hdesc : Nat.choose M j ≤ Nat.descFactorial M j := by
              have hfac := Nat.descFactorial_eq_factorial_mul_choose M j
              have hpos : 1 ≤ Nat.factorial j := Nat.factorial_pos j
              nlinarith
            have hc_le : Nat.choose M j ≤ (M + 1) ^ n :=
              hdesc.trans ((Nat.descFactorial_le_pow M j).trans
                ((Nat.pow_le_pow_left (Nat.le_succ M) j).trans
                  (Nat.pow_le_pow_right (by omega) hj_le)))
            exact_mod_cast hc_le
        _ = (n : ℝ) * ((M + 1 : ℕ) : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpoly := de_poly_mul_geom_bound (2 / 3 : ℝ) (by norm_num) (by norm_num) n M
    have hhalf_eq : (1 / 2 : ℝ) ^ M = (2 / 3 : ℝ) ^ M * (3 / 4 : ℝ) ^ M := by
      rw [← mul_pow]; norm_num
    have hpow34 : (3 / 4 : ℝ) ^ M ≤ (3 / 4 : ℝ) ^ M₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    calc (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range n, (Nat.choose M j : ℝ)
        ≤ (1 / 2 : ℝ) ^ M * ((n : ℝ) * ((M + 1 : ℕ) : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = (n : ℝ) * (((M + 1 : ℕ) : ℝ) ^ n * (2 / 3 : ℝ) ^ M) * (3 / 4 : ℝ) ^ M := by
          rw [hhalf_eq]; ring
      _ ≤ ((n : ℝ) * Cpoly) * (3 / 4 : ℝ) ^ M := by
          gcongr
      _ ≤ ((n : ℝ) * Cpoly) * (3 / 4 : ℝ) ^ M₀ := by
          gcongr
      _ ≤ 1 / 8 := by
          rw [lt_div_iff₀ hnc_pos] at hM₀
          linarith
  have hdiff_eq : (∑ ks ∈ posTuplesLe n M, (1 / 2 : ℝ) ^ ks.sum) -
      (∑ ks ∈ posTuplesLe n Mmax, (1 / 2 : ℝ) ^ ks.sum) =
      ∑ a ∈ Finset.Ioc Mmax M, ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a := by
    rw [posTuplesLe_sum_eq_band n M, posTuplesLe_sum_eq_band n Mmax, ← Nat.Ico_zero_eq_range,
      ← Nat.Ico_zero_eq_range]
    have hcon := Finset.sum_Ico_consecutive
      (fun a => ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a)
      (Nat.zero_le (Mmax + 1)) (show Mmax + 1 ≤ M + 1 by omega)
    rw [← hcon, add_sub_cancel_left]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega)
      (fun _ _ => rfl)
  have hdev_M := hdev M (by omega)
  linarith

theorem negBin_central_right_band_mass_ge_quarter {n : ℕ} (hn : 6600 ≤ n) :
    (1 / 4 : ℝ) ≤ ∑ S ∈ Finset.Icc (2 * n) (2 * n + n / 20),
      ((posTuplesEq n S).card : ℝ) * (1 / 2 : ℝ) ^ S := by
  have hn1 : 1 ≤ n := by omega
  have hhalf := negBin_ge_two_n_eq_half hn1
  have htail := upper_tail_le_one_quarter hn
  have hsplit : (∑ ks ∈ posTuplesLe n (2 * n + n / 20), (1 / 2 : ℝ) ^ ks.sum) -
      (∑ ks ∈ posTuplesLe n (2 * n - 1), (1 / 2 : ℝ) ^ ks.sum) =
      ∑ S ∈ Finset.Icc (2 * n) (2 * n + n / 20),
        ((posTuplesEq n S).card : ℝ) * (1 / 2 : ℝ) ^ S := by
    rw [posTuplesLe_sum_eq_band, posTuplesLe_sum_eq_band, ← Nat.Ico_zero_eq_range,
      ← Nat.Ico_zero_eq_range]
    have hcon := Finset.sum_Ico_consecutive
      (fun a => ((posTuplesEq n a).card : ℝ) * (1 / 2 : ℝ) ^ a)
      (Nat.zero_le (2 * n)) (show 2 * n ≤ 2 * n + n / 20 + 1 by omega)
    have h2n_eq : (2 * n - 1) + 1 = 2 * n := by omega
    rw [h2n_eq, ← hcon, add_sub_cancel_left]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
      (fun _ _ => rfl)
  linarith

/-! ## 3. Exact `k = 12` Margin & Principal Declaration #215 -/

lemma track_a6_k12_margin :
    (1 / 4 : ℝ) <
      12 * (2 * Real.log 2 - (11 / 10 : ℝ) * Real.log 3) -
        ((21 / 20 : ℝ) * Real.log 2 + Real.log 3) := by
  have hexp5 : Real.exp 5 < (272 / 100 : ℝ) ^ 5 := by
    have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he5]
    exact pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (by positivity) (by decide)
  have hb1 : (138 / 100 : ℝ) * (3 : ℝ) ^ 18 < (2 : ℝ) ^ 29 := by norm_num
  have hb2 : (35 / 10 : ℝ) * (3 : ℝ) ^ 14 < (2 : ℝ) ^ 24 := by norm_num
  have hcmp : (272 / 100 : ℝ) ^ 5 < (138 / 100 : ℝ) ^ 15 * (35 / 10 : ℝ) := by norm_num
  have hlog_exp : 5 < 15 * Real.log (138 / 100) + Real.log (35 / 10) := by
    have hl5 : (5 : ℝ) < Real.log ((272 / 100 : ℝ) ^ 5) := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp5
    have hlc : Real.log ((272 / 100 : ℝ) ^ 5) < Real.log ((138 / 100 : ℝ) ^ 15 * (35 / 10 : ℝ)) :=
      Real.log_lt_log (by positivity) hcmp
    rw [Real.log_pow] at hl5
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlc
    push_cast at hl5 hlc
    linarith
  have hlog_b1 : Real.log (138 / 100) + 18 * Real.log 3 < 29 * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) hb1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl
    exact hl
  have hlog_b2 : Real.log (35 / 10) + 14 * Real.log 3 < 24 * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) hb2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl
    exact hl
  linarith

private lemma log_linear_gt_of_large {n : ℕ} (hn : 6600 ≤ n) :
    Real.log 12 + 12 * Real.log (2 * (2 * (n : ℝ) + 1)) ≤ (15 / 100 : ℝ) * (n : ℝ) := by
  have hn_ge : (6600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hexp3 : (12 : ℝ) < Real.exp 3 := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have h1 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
    linarith [show (12 : ℝ) < (27 / 10 : ℝ) ^ 3 by norm_num]
  have hlog12 : Real.log 12 ≤ 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3 |>.le
  have hexp7 : (500 : ℝ) < Real.exp 7 := by
    have he7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he7]
    have h1 : (27 / 10 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
    linarith [show (500 : ℝ) < (27 / 10 : ℝ) ^ 7 by norm_num]
  have hlog500 : Real.log 500 ≤ 7 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp7 |>.le
  have h4n : 2 * (2 * (n : ℝ) + 1) ≤ 5 * (n : ℝ) := by linarith
  have hlog5n : Real.log (2 * (2 * (n : ℝ) + 1)) ≤ Real.log (5 * (n : ℝ)) :=
    Real.log_le_log (by positivity) h4n
  have hsub : Real.log (5 * (n : ℝ)) ≤ Real.log 500 + (n : ℝ) / 100 - 1 := by
    have hdiv : 5 * (n : ℝ) = 500 * ((n : ℝ) / 100) := by ring
    rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 100 by positivity)]
  linarith

private lemma log_three_lt_six_fifths : Real.log 3 ≤ 6 / 5 := by
  have hexp : (3 : ℝ) ^ 5 < (Real.exp (6 / 5)) ^ 5 := by
    have h5 : (Real.exp (6 / 5)) ^ 5 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    rw [h5]
    have h1 : (27 / 10 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
    linarith [show (3 : ℝ) ^ 5 < (27 / 10 : ℝ) ^ 6 by norm_num]
  have hlt : (3 : ℝ) < Real.exp (6 / 5) :=
    lt_of_not_ge fun hge => not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge 5) hexp
  exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt).le

/-- **Principal Declaration #215 (`syracuse_fixed_slice_additive_pair_depth`):**
Applying the `ZMod (3^s)` entropy pair calculus (`three_adic_finite_law_pair_bound`, `#214`)
at `k = 12` to any fixed-halving-sum Syracuse block `syrFixedSliceLaw s n S` in the central
right band `2 * n ≤ S ≤ 2 * n + n / 20` (`6400 ≤ n`, `2 * n ≤ s`) forces an additive-window
total pair capacity `∑_{ℓ ∈ Ico ((11 * n) / 10) (2 * n)} pairCap3 s ℓ ≥ (1 / 2500) * n`. -/
theorem syracuse_fixed_slice_additive_pair_depth {s n S : ℕ} (hn : 6600 ≤ n)
    (hS_lo : 2 * n ≤ S) (hS_hi : S ≤ 2 * n + n / 20) (hs : 2 * n ≤ s) :
    (1 / 2500 : ℝ) * (n : ℝ) ≤
      ∑ ℓ ∈ Finset.Ico ((11 * n) / 10) (2 * n),
        if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0 := by
  have hn1 : 1 ≤ n := by omega
  have hnS : n ≤ S := by omega
  let s₀ : ℕ := 2 * n
  let ℓ₀ : ℕ := (11 * n) / 10
  have hℓ₀ : ℓ₀ ≤ s₀ := by dsimp [ℓ₀, s₀]; omega
  let ν₀ := syrFixedSliceLaw s₀ n S
  have hν₀_nn : ∀ x, 0 ≤ ν₀ x := fun x => syrFixedSliceLaw_nonneg s₀ n S x
  have hν₀_sum : ∑ x : ZMod (3 ^ s₀), ν₀ x = 1 := syrFixedSliceLaw_sum_eq_one hn1 hnS
  have hν₀_supp : ∀ x, ν₀ x ≠ 0 → x ∈ syrFixedSliceSupport s₀ n S :=
    fun x hx => syrFixedSliceLaw_support hx
  have hbound := three_adic_finite_law_pair_bound s₀ ℓ₀ 12 hℓ₀ (by decide) ν₀ hν₀_nn hν₀_sum
    (syrFixedSliceSupport s₀ n S) hν₀_supp
  have hce := syracuse_fixed_slice_condEntropy_ge (s := s₀) hℓ₀ hn1 hnS hS_hi le_rfl
  rw [posTuplesEq_card_eq_choose hn1 hnS] at hce
  have hchoose := central_choose_lower_bound hn1 hS_lo
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1)) := by positivity
  have hlog_choose : (2 : ℝ) * (n : ℝ) * Real.log 2 - Real.log (2 * (2 * (n : ℝ) + 1)) ≤
      Real.log (Nat.choose (S - 1) (n - 1) : ℝ) := by
    have hl := Real.log_le_log h4n_pos hchoose
    rw [Real.log_div (by positivity) (by positivity),
      show (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n by norm_num, ← pow_mul, Real.log_pow] at hl
    push_cast at hl
    linarith
  have hℓ₀_real : (ℓ₀ : ℝ) ≤ (11 / 10 : ℝ) * (n : ℝ) := by
    have hnat : 10 * ℓ₀ ≤ 11 * n := by dsimp [ℓ₀]; omega
    have hR : (10 : ℝ) * (ℓ₀ : ℝ) ≤ (11 : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hce_lb : (2 * Real.log 2 - (11 / 10 : ℝ) * Real.log 3) * (n : ℝ) -
      Real.log (2 * (2 * (n : ℝ) + 1)) ≤ condEntropy3 s₀ ℓ₀ hℓ₀ ν₀ := by
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hmul3 : (ℓ₀ : ℝ) * Real.log 3 ≤ (11 / 10 : ℝ) * (n : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hℓ₀_real hlog3_nn
    linarith
  have hsumset_nat := syracuse_fixed_slice_sumset_bound s₀ n S 12 (by decide)
  have hsumset_pos : (0 : ℝ) < ((kFoldSumset 12 (syrFixedSliceSupport s₀ n S)).card : ℝ) := by
    obtain ⟨w₀, hw₀⟩ : ∃ w : ZMod (3 ^ s₀), ν₀ w ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ w : ZMod (3 ^ s₀), ν₀ w = 0 := Finset.sum_eq_zero fun w _ => hall w
      linarith [hν₀_sum]
    have hs₀_mem : w₀ ∈ syrFixedSliceSupport s₀ n S := hν₀_supp w₀ hw₀
    have hk_mem : (∑ _i : Fin 12, w₀) ∈ kFoldSumset 12 (syrFixedSliceSupport s₀ n S) := by
      unfold kFoldSumset
      exact Finset.mem_image.mpr ⟨fun _ => w₀, Fintype.mem_piFinset.mpr fun _ => hs₀_mem, rfl⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, hk_mem⟩
  have hsumset_log : Real.log ((kFoldSumset 12 (syrFixedSliceSupport s₀ n S)).card : ℝ) ≤
      Real.log 12 + ((21 / 20 : ℝ) * Real.log 2 + Real.log 3) * (n : ℝ) := by
    have hR : ((kFoldSumset 12 (syrFixedSliceSupport s₀ n S)).card : ℝ) ≤
        (12 : ℝ) * (2 : ℝ) ^ (S - n) * (3 : ℝ) ^ n := by exact_mod_cast hsumset_nat
    have hl := Real.log_le_log hsumset_pos hR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at hl
    have hSn : ((S - n : ℕ) : ℝ) ≤ (21 / 20 : ℝ) * (n : ℝ) := by
      have hnat : 20 * (S - n) ≤ 21 * n := by omega
      have hR' : (20 : ℝ) * ((S - n : ℕ) : ℝ) ≤ (21 : ℝ) * (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmul2 : ((S - n : ℕ) : ℝ) * Real.log 2 ≤ (21 / 20 : ℝ) * (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hSn hlog2_nn
    linarith
  have hmargin := track_a6_k12_margin
  have hlog_lin := log_linear_gt_of_large hn
  have hpc_eq : ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
      (if h : ℓ + 1 ≤ s₀ then pairCap3 s₀ ℓ h ν₀ else 0) =
      ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
        (if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ_lt : ℓ + 1 ≤ s₀ := (Finset.mem_Ico.mp hℓ).2
    have hℓ_s : ℓ + 1 ≤ s := hℓ_lt.trans hs
    split_ifs
    have hmrg := marginal3_syrFixedSliceLaw s s₀ n S hs
    have hproj := pairCap3_projective hℓ_lt hs (syrFixedSliceLaw s n S)
    dsimp [ν₀]
    rw [← hmrg]
    exact hproj.symm
  have hpc_nn : 0 ≤ ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
      (if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0) := by
    refine Finset.sum_nonneg fun ℓ _ => ?_
    split_ifs with h
    · exact pairCap3_nonneg h _ (fun x => syrFixedSliceLaw_nonneg s n S x)
    · exact le_rfl
  have hcoef : (4 / 3 : ℝ) * (12 : ℝ) * (1 + (12 : ℝ) * Real.log 3) ≤ 250 := by
    linarith [log_three_lt_six_fifths]
  have hrhs_lb : (1 / 10 : ℝ) * (n : ℝ) ≤
      (4 / 3 : ℝ) * (12 : ℝ) * (1 + (12 : ℝ) * Real.log 3) *
        ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
          (if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0) := by
    rw [← hpc_eq]
    push_cast at hbound ⊢
    nlinarith
  have h250 : (1 / 10 : ℝ) * (n : ℝ) ≤
      250 * ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
        (if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0) := by
    have hmul : (4 / 3 : ℝ) * (12 : ℝ) * (1 + (12 : ℝ) * Real.log 3) *
        ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
          (if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0) ≤
        250 * ∑ ℓ ∈ Finset.Ico ℓ₀ s₀,
          (if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0) :=
      mul_le_mul_of_nonneg_right hcoef hpc_nn
    linarith
  linarith

end
end PostTaoBridge.SyracuseFixedSliceAdditiveWindowCore

/- APAF Bioinformatics | SyracuseFixedSliceAdditiveWindowCore.lean | Approved | 2026-12-13 -/

