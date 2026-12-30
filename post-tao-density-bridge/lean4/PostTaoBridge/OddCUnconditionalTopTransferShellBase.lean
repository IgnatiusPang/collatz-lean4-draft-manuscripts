/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCTwistedFixedSumDFTBase
import PostTaoBridge.OddCFirstPassageStabilizationMainCore
import PostTaoBridge.OddCUnconditionalOneStepRecursionCore
import PostTaoBridge.OddCUnconditionalTopTransferBase

/-!
# Odd-`c` Unconditional Top-Transfer Shell Base (`PT #330b`, Wave 104)

Lower bound on `K_coarseA` via `oddShell`, backward Syracuse step helper lemmas, and bad
trajectory bound on dyadic odd shells, feeding `OddCUnconditionalTopTransferCore` (`PT #330`).
Zero custom axioms, zero Rhin, zero Mazur, zero `MeasureTheory`, zero `sorryAx`,
zero `native_decide`, zero `maxHeartbeats`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`), Terence Tao (`arXiv:1909.03562`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCUnconditionalTopTransferShellBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCTwistedProposition117Core PostTaoBridge.OddCTwistedFixedSumDFTBase
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCUnconditionalTopTransferBase

noncomputable section


/-! ## 4. One-Sided `oddShell` Lower Bound, Fixed-`S` Dyadic Upper Bound, & Top Transfer -/

lemma fineTupleGoodA_forward {A c B z m' : ℕ} {l₁ l₂ : List ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hL : 2 ^ 32 ≤ Nat.log 2 B)
    (hgap : Nat.log 2 c + 1 + dJA A (Nat.log 2 B) + 2 * dPA A (Nat.log 2 B) + 30 ≤ Nat.log 2 B / 2000) (hcv : CoarseValidA A c B z hc3 l₁) (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B)) (hfg : FineTupleGoodA A (Nat.log 2 B) m' l₂)
    (hmod : letI := neZero_three_pow m'; (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂) :
    let z_mid := zMidOfC c (Nat.log 2 B) z l₁; let n := nBackOfC c z_mid m' l₂
    1 ≤ n ∧ n % 2 = 1 ∧ (syrHalvingTupleC c m' n).reverse = l₂ ∧ (syrOddStepC c)^[m'] n = z_mid ∧ passOptC c B n = some z ∧ (∀ s < m' + tk_coarse (Nat.log 2 B), B < (syrOddStepC c)^[s] n) ∧
      2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n ∧ 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid ∧ 0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum := by
  set L := Nat.log 2 B; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁; set n := nBackOfC c z_mid m' l₂
  have hzp := coarseValidA_zMid_props hc_odd hc3 hL hgap hcv; have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero (by intro h0; subst h0; exact absurd hL (by decide))
  have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hm_pow : m' * 2 ^ dPA A L ≤ 2 ^ (dPA A L + tt_log L) := by
    have : L + 2 < 2 ^ tt_log L := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (L + 2)) (Nat.pow_le_pow_right (by decide) (by dsimp [tt_log]; omega))
    rw [pow_add, mul_comm (2 ^ dPA A L)]; exact Nat.mul_le_mul_right _ (by omega)
  have h14 : 2 * (m' * 2 ^ dPA A L) ≤ 2 ^ (2 * dPA A L + 14) := by
    have htt34 := tt_log_ge_34 hL
    have hdPA_ge : tt_log L ≤ dPA A L := by dsimp [dPA]; exact Nat.le_mul_of_pos_left _ (by omega)
    calc 2 * (m' * 2 ^ dPA A L) ≤ 2 * 2 ^ (dPA A L + tt_log L) := Nat.mul_le_mul_left 2 hm_pow
      _ = 2 ^ (dPA A L + tt_log L + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (2 * dPA A L + 14) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsc1 : syracIterScaledNat l₂.sum l₂ ≤ m' * 2 ^ dPA A L * 2 ^ l₂.sum := by simpa [hfg.1] using syracIterScaledNat_le_of_prefixGood hfg.2.2.2.1
  have h2m_le : 2 * (c * (m' * 2 ^ dPA A L)) ≤ z_mid :=
    (by ring : 2 * (c * (m' * 2 ^ dPA A L)) = c * (2 * (m' * 2 ^ dPA A L))).le.trans
      ((Nat.mul_le_mul_left c h14).trans ((Nat.le_mul_of_pos_right _ hB_pos).trans hzp.2.2.2.2.2.1))
  have hsc_lt : syracuseTupleCC c l₂.reverse < 2 ^ l₂.reverse.sum * z_mid := by
    rw [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.reverse_reverse, List.sum_reverse]
    have hpos_m : 0 < c * (m' * 2 ^ dPA A L) := Nat.mul_pos (by omega) (Nat.mul_pos hm_lo (Nat.pow_pos (by decide)))
    have hm_lt : c * (m' * 2 ^ dPA A L) < z_mid := by omega
    calc c * syracIterScaledNat l₂.sum l₂ ≤ c * (m' * 2 ^ dPA A L * 2 ^ l₂.sum) := Nat.mul_le_mul_left c hsc1
      _ = 2 ^ l₂.sum * (c * (m' * 2 ^ dPA A L)) := by ring
      _ < 2 ^ l₂.sum * z_mid := Nat.mul_lt_mul_of_pos_left hm_lt (Nat.pow_pos (by decide))
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hm_lo hzp.1 hzp.2.1 l₂.reverse (by rw [List.length_reverse, hfg.1]) (fun a ha => hfg.2.1 a (List.mem_reverse.mp ha))
  obtain ⟨u, hu_pos, hu_odd, hu_tup, hu_iter⟩ := hbij.1.mpr ⟨by simpa using hmod, hsc_lt⟩
  have hu_eq : u = n := by simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, n, nBackOfC] using hbij.2 u hu_pos hu_odd hu_tup hu_iter
  rw [hu_eq] at hu_pos hu_odd hu_tup hu_iter; have hrev : (syrHalvingTupleC c m' n).reverse = l₂ := by simpa using congrArg List.reverse hu_tup
  have hfwd : 2 ^ l₂.sum * z_mid = 3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ := by have h := forward_syracuse_scaled_eq_odd_c c m' n hu_pos; rwa [hu_tup, hu_iter, List.sum_reverse, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.sum_reverse, List.reverse_reverse] at h
  have h2zm : 2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n := by
    have h2sc : 2 * (c * syracIterScaledNat l₂.sum l₂) ≤ 2 ^ l₂.sum * z_mid :=
      calc 2 * (c * syracIterScaledNat l₂.sum l₂) ≤ 2 * (c * (m' * 2 ^ dPA A L * 2 ^ l₂.sum)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hsc1)
        _ = 2 ^ l₂.sum * (2 * (c * (m' * 2 ^ dPA A L))) := by ring
        _ ≤ 2 ^ l₂.sum * z_mid := Nat.mul_le_mul_left _ h2m_le
    linarith [hfwd, h2sc]
  have hmin : ∀ s < m' + k_c, B < (syrOddStepC c)^[s] n := fun s hs => by
    by_cases hsm : s < m'
    · set u := m' - s; have hpg_u := prefixGood_take (u := u) hfg.2.2.2.1; have hlen_u : (l₂.take u).length = u := by rw [List.length_take, hfg.1]; omega
      have h3u := pow_le_pow_two_of_prefixGood hpg_u (by intro hn; have := congrArg List.length hn; simp [hlen_u] at this; omega); rw [hlen_u] at h3u
      have hsc_u : syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ u * 2 ^ dPA A L * 2 ^ (l₂.take u).sum := by simpa [hlen_u] using syracIterScaledNat_le_of_prefixGood hpg_u
      have htup_u : (syrHalvingTupleC c u ((syrOddStepC c)^[s] n)).reverse = l₂.take u := by rw [syrHalvingTupleC_reverse_sub_take, show s + u = m' by omega, hrev]
      have hf_u : 2 ^ (l₂.take u).sum * z_mid = 3 ^ u * (syrOddStepC c)^[s] n + c * syracIterScaledNat (l₂.take u).sum (l₂.take u) := by
        have h := forward_syracuse_scaled_eq_odd_c c u ((syrOddStepC c)^[s] n) (syrOddStepC_iter_pos hu_pos)
        rwa [show (syrOddStepC c)^[u] ((syrOddStepC c)^[s] n) = z_mid by rw [← Function.iterate_add_apply, show u + s = m' by omega, hu_iter], syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, show (syrHalvingTupleC c u ((syrOddStepC c)^[s] n)).sum = (l₂.take u).sum by rw [← List.sum_reverse, htup_u], htup_u] at h
      have h2sc_u : 2 * (c * syracIterScaledNat (l₂.take u).sum (l₂.take u)) ≤ 2 ^ (l₂.take u).sum * z_mid := by
        calc 2 * (c * syracIterScaledNat (l₂.take u).sum (l₂.take u)) ≤ 2 * (c * (u * 2 ^ dPA A L * 2 ^ (l₂.take u).sum)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hsc_u)
          _ ≤ 2 * (c * (m' * 2 ^ dPA A L * 2 ^ (l₂.take u).sum)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
          _ = 2 ^ (l₂.take u).sum * (2 * (c * (m' * 2 ^ dPA A L))) := by ring
          _ ≤ 2 ^ (l₂.take u).sum * z_mid := Nat.mul_le_mul_left _ h2m_le
      have hlt_u : 2 * 3 ^ u * B < z_mid * 2 ^ (l₂.take u).sum := by
        have h2p : 2 * 3 ^ u * B ≤ 2 ^ (dPA A L + 1) * B * 2 ^ (l₂.take u).sum := by
          have := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 h3u)
          calc 2 * 3 ^ u * B ≤ 2 * (2 ^ dPA A L * 2 ^ (l₂.take u).sum) * B := this
            _ = 2 ^ (dPA A L + 1) * B * 2 ^ (l₂.take u).sum := by rw [pow_succ']; ring
        have hlt_pow : 2 ^ (dPA A L + 1) < 2 ^ (2 * dPA A L + 14) := Nat.pow_lt_pow_right (by decide) (by omega)
        have hlt_z : 2 ^ (dPA A L + 1) * B < z_mid :=
          (Nat.mul_lt_mul_of_pos_right hlt_pow hB_pos).trans_le
            ((Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left _ (by omega : 0 < c))).trans hzp.2.2.2.2.2.1)
        exact h2p.trans_lt (Nat.mul_lt_mul_of_pos_right hlt_z (Nat.pow_pos (by decide)))
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (hlt_u.trans_eq (mul_comm _ _)) (by linarith [hf_u, h2sc_u] : 2 ^ (l₂.take u).sum * z_mid ≤ 2 * 3 ^ u * (syrOddStepC c)^[s] n))
    · rw [show s = (s - m') + m' by omega, Function.iterate_add_apply, hu_iter]
      exact hcv.2.2.2.2.2.2 (s - m') (by dsimp [k_c, L] at hs ⊢; omega)
  have h3m_le : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := by rw [hfwd]; exact Nat.le_add_right _ _
  have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum := by
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hu_pos
    have hzr : (0 : ℝ) < z_mid := Nat.cast_pos.mpr hzp.1
    rw [sub_nonneg, one_div, inv_pow, show (3 : ℝ) ^ m' / z_mid * ((2 : ℝ) ^ l₂.sum)⁻¹ = (3 : ℝ) ^ m' / ((2 : ℝ) ^ l₂.sum * z_mid) by field_simp, show (n : ℝ)⁻¹ = 1 / n by ring, div_le_div_iff₀ (by positivity) hnr, one_mul]
    exact_mod_cast h3m_le
  exact ⟨hu_pos, hu_odd, hrev, hu_iter, passOptC_eq_some_of_first (t := m' + k_c) (by rw [add_comm, Function.iterate_add_apply, hu_iter, hzp.2.2.2.1]) hcv.2.1 hmin, hmin, h2zm, h3m_le, hdiff_nn⟩


/-! ## 4. Fixed-`S` Dyadic-Shell Upper Bound via Lane 2 DFT + Renewal -/

def dyadOdd (r : ℕ) : Finset ℕ := (Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter (fun n => n % 2 = 1)
def pinSet (L r zm m' : ℕ) : Finset ℕ := (Finset.range (tK_sum L + 1)).filter (fun S => 2 ^ r * 3 ^ m' ≤ 2 ^ S * zm ∧ 2 ^ S * zm < 2 ^ (r + 2) * 3 ^ m')

lemma sum_geomPairProb_le_syracIterDist (k Q : ℕ) (w : ZMod (3 ^ k)) :
    have := neZero_three_pow k
    ∑ u ∈ Finset.range Q, geomPairProb k u w ≤ syracIterDist k k w := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  have h1 : ∑ u ∈ Finset.range Q, geomPairProb k u w = ∑ u ∈ Finset.range Q, ∑ l ∈ (boundedLists k Q).filter (fun l => syracIterOffset (halfMod3Pow k) l = w ∧ l.sum = u), (1 / 2 : ℝ) ^ l.sum :=
    Finset.sum_congr rfl fun u hu => (sum_boundedLists_eq_geomPairProb (Nat.le_of_lt (Finset.mem_range.mp hu)) w).symm
  rw [h1]
  have hdisj : (Finset.range Q : Set ℕ).PairwiseDisjoint (fun u => (boundedLists k Q).filter (fun l => syracIterOffset (halfMod3Pow k) l = w ∧ l.sum = u)) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [← Finset.sum_biUnion hdisj]
  calc _ ≤ ∑ l ∈ boundedLists k Q, (1 / 2 : ℝ) ^ l.sum * (if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (s := _ ) (t := (boundedLists k Q).filter (fun l => syracIterOffset (halfMod3Pow k) l = w))
            (Finset.biUnion_subset.mpr fun _ _ l hl => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.1⟩) (fun _ _ _ => by positivity)).trans_eq ?_
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ ≤ syracIterDist k k w := sum_boundedLists_le_geomRealTupleExpect k Q _ (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)



private lemma oddShell_card_interior_ge {A c B z : ℕ} {x : ℝ} {l₁ : List ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx0 : X₀_stab ≤ x) (hB : B = ⌊x⌋₊)
    (hL : 2 ^ 32 ≤ Nat.log 2 B)
    (hgap : Nat.log 2 c + 1 + dJA A (Nat.log 2 B) + 2 * dPA A (Nat.log 2 B) + 30 ≤ Nat.log 2 B / 2000)
    (h4800 : 4800 * tDelta_S (Nat.log 2 B) ≤ Nat.log 2 B)
    (hcv : CoarseValidA A c B z hc3 l₁) :
    let L := Nat.log 2 B; let Y := x ^ α_stab
    oddShellWeight Y α_stab / (2 * Real.log (4 / 3)) ≤
      ((InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOfC c L z l₁) L).card : ℝ) := by
  subst hB
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L
  set Y := x ^ α_stab; set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊; set W := oddShellWeight Y α_stab
  have h4 : (4 : ℝ) ≤ X₀_stab := by dsimp [X₀_stab]; exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hYhi : Y ≤ x ^ (α_stab ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
  have hf := two_pow_32_shell_facts hx0 le_rfl hYhi
  have hw_ge : (1 / 400 : ℝ) * L ≤ W := (oddShellWeight_shell_ge hx0 le_rfl hYhi).1
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hzp := coarseValidA_zMid_props hc_odd hc3 hL hgap hcv
  have hzm_pos : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr hzp.1
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (fun h0 => by simp [L, h0] at hL)
  have hBlt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hz_hi : (zMidOfC c L z l₁) ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := Nat.le_of_mul_le_mul_left (by
    have h3z := Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans (hzp.2.2.2.2.1.le.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcv.2.2.2.2.1.2.2.2.2.2) hcv.2.1))) 2
    calc (3 ^ k_c) ^ 2 * _ = (3 ^ k_c * zMidOfC c L z l₁) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ (2 ^ (2 * k_c)) ^ 2 * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by simpa [mul_pow, pow_add, ← pow_mul, mul_comm] using h3z
      _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ (k_c + 1)) * 2 ^ (2 * tDelta_1 L) * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((nat_two_sq_pow_le k_c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))))
      _ = _ := by rw [pow_add]; ring) (by positivity)
  have ha_sq : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    exact_mod_cast two_pow_L50_B_sq_le_sq hL h2L hBlt (Nat.floor_le (by linarith)) (Nat.le_ceil Y)
  have ha_pos : (0 : ℝ) < a := by linarith [Nat.le_ceil Y, hf.2.2.1]
  have hb_pos : (0 : ℝ) < b := by linarith [show (a : ℝ) + 4 ≤ b by exact_mod_cast hf.2.2.2.1]
  have hY_pos : 0 < Y := by linarith [hf.2.2.1]
  have hba_log : 2 * W - 5 ≤ Real.log ((b : ℝ) / a) := by
    have hwb := oddShellWeight_bounds hf.2.2.1 (by norm_num [α_stab]) hf.2.2.2.1
    have hdiv_le : (Y ^ α_stab / Y) / (1 + 1 / Y) ≤ (b : ℝ) / a := by
      have heq : (Y ^ α_stab / Y) / (1 + 1 / Y) = Y ^ α_stab / (Y + 1) := by field_simp [hY_pos.ne']
      rw [heq]; exact div_le_div₀ (by positivity) (Nat.le_ceil _) ha_pos (Nat.ceil_lt_add_one hY_pos.le).le
    have h1 := Real.log_le_log (div_pos (div_pos (Real.rpow_pos_of_pos hY_pos _) hY_pos) (by positivity)) hdiv_le
    rw [Real.log_div (div_pos (Real.rpow_pos_of_pos hY_pos _) hY_pos).ne' (by positivity),
      Real.log_div (Real.rpow_pos_of_pos hY_pos _).ne' hY_pos.ne', Real.log_rpow hY_pos] at h1
    have hlog1 : Real.log (1 + 1 / Y) ≤ 1 / Y := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y)]
    have h1Y : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hf.2.2.1
    have h4Y : 4 / Y ≤ 2 := by rw [div_le_iff₀ hY_pos]; linarith [hf.2.2.1]
    linarith [hwb.2, h1, hlog1, h1Y, h4Y]
  have hzm_le_a : zMidOfC c L z l₁ ≤ a := by
    have hle_k : k_c + 1 + 2 * tDelta_1 L ≤ L / 50 := by
      have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); have := Nat.mul_div_le L 800
      have := tDelta_1_le_div_800 hL; have := Nat.mul_div_le L 200; dsimp [k_c, tk_coarse] at *; omega
    exact Nat.mul_self_le_mul_self_iff.mp (by rw [← sq, ← sq]; exact hz_hi.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle_k)).trans ha_sq))
  let lo_r : ℝ := (Real.log ((a : ℝ) / zMidOfC c L z l₁) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  let hi_r : ℝ := (Real.log ((b : ℝ) / zMidOfC c L z l₁) - (tDelta_S L : ℝ) * Real.log 2) / Real.log (4 / 3)
  have hlog2_343 : Real.log 2 ≤ 3 * Real.log (4 / 3) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num); rwa [Real.log_pow] at h
  have hlo_nn : 0 ≤ lo_r := div_nonneg (add_nonneg (Real.log_nonneg ((one_le_div hzm_pos).mpr (by exact_mod_cast hzm_le_a))) (by positivity)) hc43.le
  have hgap_r : W / (2 * Real.log (4 / 3)) + 1 ≤ hi_r - lo_r := by
    have hdiff_eq : hi_r - lo_r = (Real.log ((b : ℝ) / a) - ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3) := by
      dsimp [hi_r, lo_r]; rw [← sub_div]; congr 1
      rw [Real.log_div hb_pos.ne' hzm_pos.ne', Real.log_div ha_pos.ne' hzm_pos.ne', Real.log_div hb_pos.ne' ha_pos.ne']; push_cast; ring
    have hrhs_eq : W / (2 * Real.log (4 / 3)) + 1 = (W / 2 + Real.log (4 / 3)) / Real.log (4 / 3) := by field_simp [hc43.ne']
    rw [hdiff_eq, hrhs_eq, div_le_div_iff_of_pos_right hc43]
    have h4800_r : (4800 : ℝ) * tDelta_S L ≤ L := by exact_mod_cast h4800
    have h12d : (12 : ℝ) * tDelta_S L ≤ W := by linarith
    have hc43_le1 : Real.log (4 / 3) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have hL32_r : (2 : ℝ) ^ 32 ≤ L := by exact_mod_cast hL
    have h2t_log2 : ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 ≤ (6 * (tDelta_S L : ℝ) + 3) * Real.log (4 / 3) := by push_cast; nlinarith
    nlinarith [hba_log, h12d, hc43_le1, hL32_r, h2t_log2]
  have hIco : Finset.Ico (Nat.ceil lo_r) (Nat.ceil hi_r) ⊆ InteriorSteps a b (zMidOfC c L z l₁) L := fun m' hm' => by
    have h1 : lo_r ≤ m' := Nat.ceil_le.mp (Finset.mem_Ico.mp hm').1
    have h2 : (m' : ℝ) < hi_r := by by_contra hg; exact absurd (Nat.ceil_le.mpr (not_lt.mp hg)) (not_le_of_gt (Finset.mem_Ico.mp hm').2)
    have hlog43 : (m' : ℝ) * Real.log (4 / 3) = Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') := by rw [← show ((4 / 3 : ℝ) ^ m') = (2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m' by rw [div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul], Real.log_pow]
    have hlo_n : 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * zMidOfC c L z l₁ := by
      dsimp [lo_r] at h1; rw [div_le_iff₀ hc43, hlog43] at h1
      have hlhs : Real.log ((a : ℝ) / zMidOfC c L z l₁) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (tDelta_S L + 1) * a / zMidOfC c L z l₁) := by
        rw [Real.log_div (mul_ne_zero (by positivity) ha_pos.ne') hzm_pos.ne', Real.log_mul (by positivity : (2 : ℝ) ^ (tDelta_S L + 1) ≠ 0) ha_pos.ne', Real.log_pow, Real.log_div ha_pos.ne' hzm_pos.ne']; ring
      rw [hlhs, Real.log_le_log_iff (by positivity) (by positivity), div_le_div_iff₀ hzm_pos (by positivity)] at h1
      have h1_n : (3 : ℝ) ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ (2 : ℝ) ^ (2 * m') * zMidOfC c L z l₁ := by linarith
      exact_mod_cast h1_n
    have hhi_n : 2 ^ (2 * m' + tDelta_S L) * zMidOfC c L z l₁ < 3 ^ m' * b := by
      dsimp [hi_r] at h2; rw [lt_div_iff₀ hc43, hlog43, lt_sub_iff_add_lt] at h2
      have hlhs : Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') + (tDelta_S L : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 * m' + tDelta_S L) / (3 : ℝ) ^ m') := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      rw [hlhs, Real.log_lt_log_iff (by positivity) (div_pos hb_pos hzm_pos), div_lt_div_iff₀ (by positivity) hzm_pos] at h2
      have h2_n : (2 : ℝ) ^ (2 * m' + tDelta_S L) * zMidOfC c L z l₁ < (3 : ℝ) ^ m' * b := by linarith
      exact_mod_cast h2_n
    have hlo_ge : k_c + 1 ≤ m' := by
      have hstep_sq : 2 ^ (L / 50) * B ^ 2 ≤ (2 ^ (tDelta_S L + 1) * a) ^ 2 := by
        rw [mul_pow]; calc 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := ha_sq
          _ = 1 * a ^ 2 := (one_mul _).symm
          _ ≤ (2 ^ (tDelta_S L + 1)) ^ 2 * a ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
      have hsq_chain : (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ m') ^ 2 * (2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) * B ^ 2) := calc
        (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ m') ^ 2 * (2 ^ (tDelta_S L + 1) * a) ^ 2 := Nat.mul_le_mul_left _ hstep_sq
        _ = (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) ^ 2 := by ring
        _ ≤ (2 ^ (2 * m') * zMidOfC c L z l₁) ^ 2 := Nat.pow_le_pow_left hlo_n 2
        _ = (2 ^ (2 * m')) ^ 2 * (zMidOfC c L z l₁) ^ 2 := mul_pow _ _ 2
        _ ≤ ((3 ^ m') ^ 2 * 2 ^ m') * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := Nat.mul_le_mul (nat_two_sq_pow_le m') hz_hi
        _ = (3 ^ m') ^ 2 * (2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) * B ^ 2) := by rw [pow_add]; ring
      have hB_pos : 0 < B := lt_of_lt_of_le (Nat.pow_pos (by decide)) h2L
      have hpow := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hsq_chain (by positivity)) (pow_pos hB_pos 2))
      have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); have := Nat.mul_div_le L 800
      have := tDelta_1_le_div_800 hL; have := Nat.mul_div_le L 200; dsimp [k_c, tk_coarse] at *; omega
    have hhi_le : m' ≤ M - k_c := by
      have hb5 : b ^ 5 ≤ 2 ^ (54 * L / 10 + 16) := by
        have hbp : (b : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith [mul_le_mul_of_nonneg_left hf.2.2.2.2.2.2 (by norm_num : (0 : ℝ) ≤ 2), hf.2.2.2.2.2.1]
        have h5e : 5 * ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) ≤ ((54 * L / 10 + 16 : ℕ) : ℝ) := by
          have hdiv10 : (54 * (L : ℝ)) < ((54 * L / 10 : ℕ) : ℝ) * 10 + 10 := by exact_mod_cast Nat.lt_div_mul_add (by decide : 0 < 10) (a := 54 * L)
          have hL32 : (2 ^ 32 : ℝ) ≤ L := by exact_mod_cast hL
          push_cast; linarith
        have hb5_r : (b : ℝ) ^ 5 ≤ (2 : ℝ) ^ (54 * L / 10 + 16) := calc
          (b : ℝ) ^ 5 ≤ ((2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbp 5
          _ = (2 : ℝ) ^ (((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) * 5) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ ((54 * L / 10 + 16 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ (54 * L / 10 + 16) := Real.rpow_natCast 2 _
        exact_mod_cast hb5_r
      have hz5 : 2 ^ (5 * L) ≤ (zMidOfC c L z l₁) ^ 5 := by
        rw [show 2 ^ (5 * L) = (2 ^ L) ^ 5 by rw [← pow_mul, mul_comm L 5]]
        exact Nat.pow_le_pow_left (h2L.trans ((Nat.le_mul_of_pos_left B (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))).trans hzp.2.2.2.2.2.1)) 5
      have hlt_b5 : (3 ^ m') ^ 5 * (2 ^ (2 * m') * (zMidOfC c L z l₁) ^ 5) < (3 ^ m') ^ 5 * b ^ 5 := calc
        (3 ^ m') ^ 5 * (2 ^ (2 * m') * (zMidOfC c L z l₁) ^ 5) = ((3 ^ m') ^ 5 * 2 ^ (2 * m')) * (zMidOfC c L z l₁) ^ 5 := by ring
        _ ≤ (2 ^ (2 * m')) ^ 5 * (zMidOfC c L z l₁) ^ 5 := Nat.mul_le_mul_right _ (nat_three_pow_five_mul_le m')
        _ = (2 ^ (2 * m') * zMidOfC c L z l₁) ^ 5 := (mul_pow _ _ 5).symm
        _ ≤ (2 ^ (2 * m' + tDelta_S L) * zMidOfC c L z l₁) ^ 5 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) 5
        _ < (3 ^ m' * b) ^ 5 := Nat.pow_lt_pow_left hhi_n (by decide)
        _ = (3 ^ m') ^ 5 * b ^ 5 := mul_pow _ _ 5
      have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [pow_add]; exact (Nat.mul_le_mul_left _ hz5).trans_lt ((Nat.lt_of_mul_lt_mul_left hlt_b5).trans_le hb5) : 2 ^ (2 * m' + 5 * L) < 2 ^ (54 * L / 10 + 16))
      have := Nat.mul_div_le (54 * L) 10; have := Nat.mul_div_le L 200; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max, k_c, tk_coarse] at *; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo_ge, hhi_le⟩, hlo_n, hhi_n⟩
  have hc_le : ((Nat.ceil hi_r - Nat.ceil lo_r : ℕ) : ℝ) ≤ (InteriorSteps a b (zMidOfC c L z l₁) L).card := by exact_mod_cast (by simpa [Nat.card_Ico] using Finset.card_le_card hIco)
  have hlo_le_hi : lo_r ≤ hi_r := by linarith [hgap_r, div_nonneg (show 0 ≤ W by linarith) (by positivity : (0 : ℝ) ≤ 2 * Real.log (4 / 3))]
  rw [Nat.cast_sub (Nat.ceil_mono hlo_le_hi)] at hc_le; linarith [Nat.le_ceil hi_r, Nat.ceil_lt_add_one hlo_nn, hgap_r, hc_le]

lemma oddShell_K_coarseA_le_passDistC {A c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ (x : ℝ) (N0 : ℕ), X₀_stab_c c ≤ x → 2 ^ 46 ≤ Nat.log 2 ⌊x⌋₊ →
      Nat.log 2 c + 1 + dJA A (Nat.log 2 ⌊x⌋₊) + 2 * dPA A (Nat.log 2 ⌊x⌋₊) + 30 ≤ Nat.log 2 ⌊x⌋₊ / 2000 →
      2 * A + 30 ≤ tt_log (Nat.log 2 ⌊x⌋₊) → dPA A (Nat.log 2 ⌊x⌋₊) ≤ Nat.log 2 ⌊x⌋₊ / 4000 → 4800 * tDelta_S (Nat.log 2 ⌊x⌋₊) ≤ Nat.log 2 ⌊x⌋₊ →
      let B := ⌊x⌋₊; let L := Nat.log 2 B; let badZ (z : ℕ) : Prop := ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
      (∑ z ∈ Finset.Icc 0 B, if badZ z then K_coarseA A c B z hc3 else 0) ≤ (2 * Real.log (4 / 3)) * pWinC c N0 (x ^ α_stab) + C_lo * (L : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨C_o, hCo, hosc⟩ := syracIterDist_fine_scale_osc_decay tao_twisted_proposition_1_17_uncond (pDegA A)
  set C_lo : ℝ := 2 * Real.log (4 / 3) * (4 + 2 * (8 : ℝ) ^ (A + 25) * (201 : ℝ) ^ (pDegA A) * C_o)
  refine ⟨C_lo, by positivity, fun x N0 hx hL46 hgap hKA hdP h4800 => ?_⟩
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L; set Y := x ^ α_stab
  set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊; set W := oddShellWeight Y α_stab
  have hL : 2 ^ 32 ≤ L := le_trans (by decide : 2 ^ 32 ≤ 2 ^ 46) hL46
  have hx0 : X₀_stab ≤ x := (X₀_stab_le_X₀_stab_c c).trans hx
  have h4 : (4 : ℝ) ≤ X₀_stab := by dsimp [X₀_stab]; exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hYhi : Y ≤ x ^ (α_stab ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
  have hf := two_pow_32_shell_facts hx0 le_rfl hYhi
  obtain ⟨hc_L, _, _, _⟩ := c_shell_log_facts hx
  have hw_pos : 0 < W := oddShellWeight_pos hf.2.2.1 (by have h : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1; omega)
  have hw_ge : (1 / 400 : ℝ) * L ≤ W := (oddShellWeight_shell_ge hx0 le_rfl hYhi).1
  have hw_ge1 : 1 ≤ W := by
    have : (2 ^ 32 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let IFine (m' zm : ℕ) := (boundedLists m' (tK_sum L)).filter fun l₂ => FineTupleGoodA A L m' l₂ ∧ (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zm : ℕ) : ZMod (3 ^ m')))
  let ITrip (z : ℕ) := (GoodCoarseA A c B z hc3).sigma fun l₁ => (InteriorSteps a b (zMidOfC c L z l₁) L).sigma fun m' => IFine m' (zMidOfC c L z l₁)
  have hf_in : ∀ z l₁ m' l₂, l₁ ∈ GoodCoarseA A c B z hc3 → m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L → l₂ ∈ IFine m' (zMidOfC c L z l₁) →
      let n := nBackOfC c (zMidOfC c L z l₁) m' l₂
      n ∈ oddShell Y α_stab ∧ passOptC c B n = some z ∧ (syrOddStepC c)^[m'] n = zMidOfC c L z l₁ ∧ (syrHalvingTupleC c m' n).reverse = l₂ ∧ (∀ s < m' + k_c, B < (syrOddStepC c)^[s] n) ∧ ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤ (n : ℝ)⁻¹ := fun z l₁ m' l₂ hl1 hm hl2 => by
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hlo, hhi⟩; rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hm2⟩; rcases Finset.mem_filter.mp hl2 with ⟨_, hfg, hmod⟩
    have hfr := fineTupleGoodA_forward hc_odd hc3 hL hgap (Finset.mem_filter.mp hl1).2 (by omega) (hm2.trans (Nat.sub_le _ _)) hfg hmod.symm
    have ha_n : a ≤ nBackOfC c (zMidOfC c L z l₁) m' l₂ := Nat.le_of_mul_le_mul_left (show 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 3 ^ m' * 2 ^ (tDelta_S L + 1) * nBackOfC c (zMidOfC c L z l₁) m' l₂ from
      calc 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * zMidOfC c L z l₁ := hlo
        _ ≤ 2 ^ tDelta_S L * (2 ^ l₂.sum * zMidOfC c L z l₁) := by rw [← mul_assoc, ← pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := hfg.2.2.2.2.1; omega))
        _ ≤ 2 ^ tDelta_S L * (2 * 3 ^ m' * nBackOfC c (zMidOfC c L z l₁) m' l₂) := Nat.mul_le_mul_left _ hfr.2.2.2.2.2.2.1
        _ = 3 ^ m' * 2 ^ (tDelta_S L + 1) * nBackOfC c (zMidOfC c L z l₁) m' l₂ := by rw [pow_succ']; ring) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have hn_b : _ < b := Nat.lt_of_mul_lt_mul_left (hfr.2.2.2.2.2.2.2.1.trans_lt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hfg.2.2.2.2.2)).trans_lt hhi))
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_n, hn_b⟩, hfr.2.1⟩, hfr.2.2.2.2.1, hfr.2.2.2.1, hfr.2.2.1, hfr.2.2.2.2.2.1, by linarith [hfr.2.2.2.2.2.2.2.2]⟩
  have hstep12 : ∀ z : ℕ, (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ∑ l₂ ∈ IFine m' (zMidOfC c L z l₁), ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum) / W ≤ passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) := fun z => by
    have hinj : Set.InjOn (fun p : Σ (_ : List ℕ) (_ : ℕ), List ℕ => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2) (ITrip z : Set _) := fun p1 hp1 p2 hp2 heq => by
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp1) with ⟨hl1_1, hp1'⟩; rcases Finset.mem_sigma.mp hp1' with ⟨hm1, hl2_1⟩; rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp2) with ⟨hl1_2, hp2'⟩; rcases Finset.mem_sigma.mp hp2' with ⟨hm2, hl2_2⟩
      have hf1 := hf_in z p1.1 p1.2.1 p1.2.2 hl1_1 hm1 hl2_1; have hf2 := hf_in z p2.1 p2.2.1 p2.2.2 hl1_2 hm2 hl2_2; dsimp only at heq hf1 hf2; rw [← heq] at hf2
      have hzp1 := coarseValidA_zMid_props hc_odd hc3 hL hgap (Finset.mem_filter.mp hl1_1).2; have hzp2 := coarseValidA_zMid_props hc_odd hc3 hL hgap (Finset.mem_filter.mp hl1_2).2
      have hm_eq : p1.2.1 = p2.2.1 := by
        have h1 : p1.2.1 + k_c ≤ p2.2.1 + k_c := by
          by_contra hgt
          have hlt := hf1.2.2.2.2.1 (p2.2.1 + k_c) (by omega)
          rw [add_comm, Function.iterate_add_apply, hf2.2.2.1, hzp2.2.2.2.1] at hlt
          exact absurd (Finset.mem_filter.mp hl1_2).2.2.1 (not_le_of_gt hlt)
        have h2 : p2.2.1 + k_c ≤ p1.2.1 + k_c := by
          by_contra hgt
          have hlt := hf2.2.2.2.2.1 (p1.2.1 + k_c) (by omega)
          rw [add_comm, Function.iterate_add_apply, hf1.2.2.1, hzp1.2.2.2.1] at hlt
          exact absurd (Finset.mem_filter.mp hl1_1).2.2.1 (not_le_of_gt hlt)
        omega
      rcases p1 with ⟨l1a, m1, l2a⟩; rcases p2 with ⟨l1b, m2, l2b⟩
      dsimp only at hm_eq heq hf1 hf2 hzp1 hzp2
      have hl2_eq : l2a = l2b := by rw [← hf1.2.2.2.1, ← hf2.2.2.2.1, hm_eq]
      have hl1_eq : l1a = l1b := by rw [← hzp1.2.2.1, ← hzp2.2.2.1, ← hf1.2.2.1, ← hf2.2.2.1, hm_eq]
      subst hl1_eq hm_eq hl2_eq; rfl
    rw [show passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) =
        (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹) / W by
      unfold passDistC oddShellPMF; rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hp : passOptC c B n = some z
      · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hn, div_eq_mul_inv]
      · rw [ite_eq_right hp, ite_eq_right hp, zero_div]]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun l₁ hl1 => Finset.sum_le_sum fun m' hm => Finset.sum_le_sum fun l₂ hl2 => (hf_in z l₁ m' l₂ hl1 hm hl2).2.2.2.2.2).trans ?_) hw_pos.le
    rw [show ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ∑ l₂ ∈ IFine m' (zMidOfC c L z l₁), (nBackOfC c (zMidOfC c L z l₁) m' l₂ : ℝ)⁻¹ = ∑ n ∈ (ITrip z).image (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ by rw [Finset.sum_image hinj]; dsimp [ITrip]; simp_rw [Finset.sum_sigma]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩; rcases Finset.mem_sigma.mp hp with ⟨hl1, hp'⟩; rcases Finset.mem_sigma.mp hp' with ⟨hm, hl2⟩; exact Finset.mem_filter.mpr ⟨(hf_in z p.1 p.2.1 p.2.2 hl1 hm hl2).1, (hf_in z p.1 p.2.1 p.2.2 hl1 hm hl2).2.1⟩) (fun _ _ _ => by positivity)
  have hcard_ge : ∀ z l₁, l₁ ∈ GoodCoarseA A c B z hc3 → W / (2 * Real.log (4 / 3)) ≤ ((InteriorSteps a b (zMidOfC c L z l₁) L).card : ℝ) := fun z l₁ hl1 =>
    oddShell_card_interior_ge hc_odd hc3 hx0 rfl hL hgap h4800 (Finset.mem_filter.mp hl1).2
  let sd (k u : ℕ) : ℝ := (have := neZero_three_pow k; syracIterDist k k ((mulOddCEquiv (c : ℤ) k (by omega)).symm (u : ZMod (3 ^ k))))
  let e3 (z : ℕ) (l₁ : List ℕ) (m' : ℕ) := ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (sd m' (zMidOfC c L z l₁) - ∑ l₂ ∈ IFine m' (zMidOfC c L z l₁), (1 / 2 : ℝ) ^ l₂.sum)
  have he3_nn : ∀ (z : ℕ) (l₁ : List ℕ) (m' : ℕ), 1 ≤ m' → m' ≤ M → 0 ≤ sd m' (zMidOfC c L z l₁) - ∑ l₂ ∈ IFine m' (zMidOfC c L z l₁), (1 / 2 : ℝ) ^ l₂.sum := fun _ _ m' h1 h2 => (fineTupleGoodA_tail_sum_le hL hKA hdP h1 h2).1 _
  have hsum_step34 : (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, e3 z l₁ m') +
      (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|) ≤
      (4 + 2 * (8 : ℝ) ^ (A + 25) * (201 : ℝ) ^ (pDegA A) * C_o) * (L : ℝ) ^ (-(A : ℝ)) := by
    have hM_le : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have h2dJ : (2 : ℝ) ^ dJA A L ≤ (8 : ℝ) ^ (A + 25) * (L : ℝ) ^ (A + 25) := two_pow_dJA_le (by omega)
    have h3 : (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, e3 z l₁ m') ≤ 4 * (L : ℝ) ^ (-(A : ℝ)) := by
      have hsw : (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, e3 z l₁ m') ≤
          ∑ m' ∈ Finset.Icc 1 M, 2 * (2 : ℝ) ^ dJA A L * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L)) := by
        refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc (by omega) (Nat.sub_le _ _))) fun m' hm' _ => mul_nonneg (by positivity) (he3_nn z l₁ m' (Finset.mem_Icc.mp hm').1 (Finset.mem_Icc.mp hm').2)).trans ?_
        rw [show (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc 1 M, e3 z l₁ m') = ∑ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, e3 z l₁ m' by simp_rw [Finset.sum_comm (s := GoodCoarseA A c B _ hc3)]; exact Finset.sum_comm]
        exact Finset.sum_le_sum fun m' hm' => by
          rcases Finset.mem_Icc.mp hm' with ⟨h1, h2⟩; have : NeZero (3 ^ m') := neZero_three_pow m'; have ft := fineTupleGoodA_tail_sum_le hL hKA hdP h1 h2
          let F (w : ZMod (3 ^ m')) : ℝ := syracIterDist m' m' w - ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum
          have hcomp : ∑ u : ZMod (3 ^ m'), F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u) = ∑ w : ZMod (3 ^ m'), F w :=
            Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm F
          exact (sum_z_l1_zmid_error_A_le hc_odd hc3 hL hc_L hgap h2 (fun u => F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => ft.1 _)).trans
            (by rw [hcomp]; exact mul_le_mul_of_nonneg_left ft.2 (by positivity))
      have hcan : (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) = (1 / 2 : ℝ) ^ ((A + 5) * tt_log L) := by dsimp [dJA]; rw [show (2 * A + 30) * tt_log L = (A + 25) * tt_log L + (A + 5) * tt_log L by ring, pow_add, ← mul_assoc, show (2 : ℝ) ^ ((A + 25) * tt_log L) * (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) = 1 by rw [← mul_pow]; norm_num, one_mul]
      have hp : (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((A + 5) * tt_log L) ≤ (L : ℝ) ^ (-(A : ℝ)) := by
        have h1 : (1 / 2 : ℝ) ^ ((A + 5) * tt_log L) ≤ (1 / ((L : ℝ) + 2)) ^ (A + 5) := by
          have h := pow_le_pow_left₀ (by positivity) (half_pow_tt_log_le L) (A + 5)
          rw [← pow_mul, mul_comm (tt_log L)] at h
          have hhalf : (1 : ℝ) / (2 * ((L : ℝ) + 2)) ≤ 1 / ((L : ℝ) + 2) :=
            one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (L : ℝ) + 2) (by linarith)
          exact h.trans (pow_le_pow_left₀ (by positivity) hhalf (A + 5))
        have hsq : (L : ℝ) * ((L : ℝ) + 2) ≤ ((L : ℝ) + 2) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hLp2 : (0 : ℝ) < (L : ℝ) + 2 := by linarith
        calc (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((A + 5) * tt_log L)
            ≤ ((L : ℝ) + 2) ^ 2 * (1 / ((L : ℝ) + 2)) ^ (A + 5) := mul_le_mul hsq h1 (by positivity) (by positivity)
          _ = (1 / ((L : ℝ) + 2)) ^ (A + 3) := by
              rw [show A + 5 = 2 + (A + 3) by omega, pow_add, one_div, inv_pow, ← mul_assoc,
                mul_inv_cancel₀ (by positivity), one_mul]
          _ ≤ (1 / (L : ℝ)) ^ A :=
              (pow_le_pow_of_le_one (by positivity) ((div_le_one hLp2).mpr (by linarith)) (by omega : A ≤ A + 3)).trans
                (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hL_pos (by linarith)) A)
          _ = (L : ℝ) ^ (-(A : ℝ)) := by rw [one_div, inv_pow, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
      calc _ ≤ (M : ℝ) * (2 * (2 : ℝ) ^ dJA A L * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L))) := hsw.trans_eq (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp)
        _ = 4 * ((M : ℝ) * ((L : ℝ) + 2) * ((2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L))) := by ring
        _ ≤ _ := by rw [hcan]; exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le) (by positivity)) (by positivity)).trans hp) (by norm_num)
    have h4s : (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|) ≤ 2 * (8 : ℝ) ^ (A + 25) * (201 : ℝ) ^ (pDegA A) * C_o * (L : ℝ) ^ (-(A : ℝ)) := by
      have hsw : (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|) ≤
          ∑ m' ∈ Finset.Icc (k_c + 1) M, 2 * (2 : ℝ) ^ dJA A L * (C_o * (k_c : ℝ) ^ (-(pDegA A : ℝ))) := by
        refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _))) fun _ _ _ => by positivity).trans ?_
        rw [show (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) M, _) = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, _ by simp_rw [Finset.sum_comm (s := GoodCoarseA A c B _ hc3)]; exact Finset.sum_comm]
        exact Finset.sum_le_sum fun m' hm' => by
          rcases Finset.mem_Icc.mp hm' with ⟨h1, h2⟩
          have hmk : k_c ≤ m' := by omega
          have : NeZero (3 ^ m') := neZero_three_pow m'
          have : NeZero (3 ^ k_c) := neZero_three_pow k_c
          let G (w : ZMod (3 ^ m')) : ℝ := |syracIterDist m' m' w - (1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist m' k_c (projMod3Pow m' k_c hmk w)|
          have hcomp : ∑ u : ZMod (3 ^ m'), G ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u) = ∑ w : ZMod (3 ^ m'), G w :=
            Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm G
          simp_rw [show ∀ z l₁, |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)| = G ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) from fun _ _ => by dsimp [sd, G]; rw [projMod3Pow_mulOddCEquiv_symm hc3 hmk, syracIterDist_eq_of_le hmk]]
          exact (sum_z_l1_zmid_error_A_le hc_odd hc3 hL hc_L hgap h2 (fun u => G ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => abs_nonneg _)).trans
            (by rw [hcomp]; exact mul_le_mul_of_nonneg_left (hosc k_c m' m' (by dsimp [k_c, tk_coarse]; omega) hmk le_rfl) (by positivity))
      have hkc_pow : (k_c : ℝ) ^ (-(pDegA A : ℝ)) ≤ (201 : ℝ) ^ (pDegA A) * (L : ℝ) ^ (-(pDegA A : ℝ)) := by
        have hk_ge : (L : ℝ) / 201 ≤ k_c := by
          have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L)
          have hk200 : 200 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
          have hLle : (L : ℝ) ≤ 201 * k_c := by exact_mod_cast (by dsimp [k_c, tk_coarse] at *; omega : L ≤ 201 * k_c)
          linarith
        exact (Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge (by simp)).trans_eq (by rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm, Real.rpow_natCast])
      have hLpow : (L : ℝ) * ((L : ℝ) ^ (A + 25) * (L : ℝ) ^ (-(pDegA A : ℝ))) ≤ (L : ℝ) ^ (-(A : ℝ)) := by
        rw [← Real.rpow_natCast (L : ℝ) (A + 25)]; conv_lhs => lhs; rw [show (L : ℝ) = (L : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by dsimp [pDegA]; push_cast; linarith)
      calc _ ≤ (M : ℝ) * (2 * (2 : ℝ) ^ dJA A L * (C_o * (k_c : ℝ) ^ (-(pDegA A : ℝ)))) := hsw.trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)) (by positivity))
        _ ≤ (L : ℝ) * (2 * ((8 : ℝ) ^ (A + 25) * (L : ℝ) ^ (A + 25)) * (C_o * ((201 : ℝ) ^ (pDegA A) * (L : ℝ) ^ (-(pDegA A : ℝ))))) := mul_le_mul (by exact_mod_cast hM_le) (mul_le_mul (mul_le_mul_of_nonneg_left h2dJ (by norm_num)) (mul_le_mul_of_nonneg_left hkc_pow hCo.le) (by positivity) (by positivity)) (by positivity) hL_pos.le
        _ = (2 * (8 : ℝ) ^ (A + 25) * (201 : ℝ) ^ (pDegA A) * C_o) * ((L : ℝ) * ((L : ℝ) ^ (A + 25) * (L : ℝ) ^ (-(pDegA A : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLpow (by positivity)
    linarith
  have hpoint_z : ∀ z ∈ Finset.Icc 0 B, K_coarseA A c B z hc3 ≤ (2 * Real.log (4 / 3)) * passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) + (2 * Real.log (4 / 3)) * ((∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, e3 z l₁ m') + (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|)) := fun z _ => by
    have hosc_ge : (W / (2 * Real.log (4 / 3))) * K_coarseA A c B z hc3 ≤ ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ((1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)) := by
      rw [K_coarseA, Finset.mul_sum]; refine Finset.sum_le_sum fun l₁ hl1 => ?_
      rw [show ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ((1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)) = ((InteriorSteps a b (zMidOfC c L z l₁) L).card : ℝ) * (sd k_c (zMidOfC c L z l₁) * ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))) by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun m' hm' => ?_; have hkm : k_c ≤ m' := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1; omega
        rw [show (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c by rw [← pow_add, Nat.sub_add_cancel hkm]]; field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0)]]
      exact (by ring : _ = (W / (2 * Real.log (4 / 3))) * (sd k_c (zMidOfC c L z l₁) * ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)))).le.trans (mul_le_mul_of_nonneg_right (hcard_ge z l₁ hl1) (mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)))
    have hsplit : (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ((1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁))) ≤ (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ∑ l₂ ∈ IFine m' (zMidOfC c L z l₁), ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum) + (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, e3 z l₁ m') + (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun m' _ => ?_
      dsimp only [e3]; rw [← Finset.mul_sum, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hna : -(sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)) ≤
          |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)| := neg_le_abs _
      linarith [hna]
    have hdiv := div_le_div_of_nonneg_right (hosc_ge.trans hsplit) hw_pos.le
    rw [show (W / (2 * Real.log (4 / 3))) * K_coarseA A c B z hc3 / W = K_coarseA A c B z hc3 / (2 * Real.log (4 / 3)) by field_simp [hw_pos.ne', hc43.ne'], add_div, add_div] at hdiv
    have hmul := mul_le_mul_of_nonneg_left (hdiv.trans (add_le_add (add_le_add (hstep12 z) (div_le_self (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun m' hm' => mul_nonneg (by positivity) (he3_nn _ _ m' (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1; omega) ((Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2.trans (Nat.sub_le _ _)))) hw_ge1)) (div_le_self (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hw_ge1))) (by positivity : 0 ≤ 2 * Real.log (4 / 3))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    linarith [hmul]
  let badZ (z : ℕ) : Prop := ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  let errZ (z : ℕ) : ℝ :=
    (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L, e3 z l₁ m') +
    (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ InteriorSteps a b (zMidOfC c L z l₁) L,
      ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|)
  have herrZ_nn : ∀ z, 0 ≤ errZ z := fun z =>
    add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun m' hm' => mul_nonneg (by positivity)
        (he3_nn _ _ m' (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1; omega)
          ((Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2.trans (Nat.sub_le _ _))))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hsum_z : ∑ z ∈ Finset.Icc 0 B, (if badZ z then K_coarseA A c B z hc3 else 0) ≤
      (2 * Real.log (4 / 3)) * (∑ z ∈ Finset.Icc 0 B, if badZ z then passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) else 0) +
      (2 * Real.log (4 / 3)) * ∑ z ∈ Finset.Icc 0 B, errZ z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    by_cases hbz : badZ z
    · rw [ite_eq_left hbz, ite_eq_left hbz]; exact hpoint_z z hz
    · rw [ite_eq_right hbz, ite_eq_right hbz, mul_zero, zero_add]; exact mul_nonneg (by positivity) (herrZ_nn z)
  have hpwin : (∑ z ∈ Finset.Icc 0 B, if badZ z then passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) else 0) ≤ pWinC c N0 Y := by
    by_cases hNB : N0 ≤ B
    · have hid := pWinC_passOptC_identity c N0 B hNB Y
      have hnone : 0 ≤ passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) none :=
        Finset.sum_nonneg fun _ _ => by split_ifs; exact oddShellPMF_nonneg _ _ _; exact le_rfl
      linarith
    · rw [Finset.sum_eq_zero fun z hz => ite_eq_right (fun h => by have h0 := h 0; simp at h0; have := (Finset.mem_Icc.mp hz).2; omega)]
      exact pWinC_nonneg _ _ _
  have hsum_errZ : ∑ z ∈ Finset.Icc 0 B, errZ z ≤
      (4 + 2 * (8 : ℝ) ^ (A + 25) * (201 : ℝ) ^ (pDegA A) * C_o) * (L : ℝ) ^ (-(A : ℝ)) := by
    dsimp only [errZ]; rw [Finset.sum_add_distrib]; exact hsum_step34
  exact hsum_z.trans (add_le_add (mul_le_mul_of_nonneg_left hpwin (by positivity))
    ((mul_le_mul_of_nonneg_left hsum_errZ (by positivity)).trans_eq (by dsimp [C_lo]; ring)))


lemma syr_backward_step_data {c m z u : ℕ} {l : List ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hm : 1 ≤ m) (hz_pos : 1 ≤ z) (hz_odd : z % 2 = 1) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1)
    (hl : l.length = m) (hpos : ∀ a ∈ l, 1 ≤ a) (htup : (syrHalvingTupleC c m u).reverse = l)
    (hit : (syrOddStepC c)^[m] u = z) :
    (have := neZero_three_pow m; (mulOddCEquiv (c : ℤ) m (by omega)).symm ((z : ℕ) : ZMod (3 ^ m)) = syracIterOffset (halfMod3Pow m) l) ∧
    u = (2 ^ l.sum * z - c * syracIterScaledNat l.sum l) / 3 ^ m := by
  let := neZero_three_pow m
  have hrev : syrHalvingTupleC c m u = l.reverse := by rw [← htup, List.reverse_reverse]
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hm hz_pos hz_odd l.reverse
    (by rw [List.length_reverse, hl]) (fun a ha => hpos a (List.mem_reverse.mp ha))
  have hmod := (hbij.1.mp ⟨u, hu_pos, hu_odd, hrev, hit⟩).1
  rw [List.reverse_reverse] at hmod
  have heq := hbij.2 u hu_pos hu_odd hrev hit
  have hsc : syracuseTupleCC c l.reverse = c * syracIterScaledNat l.sum l := by
    simpa only [List.reverse_reverse, List.sum_reverse] using
      syracuseTupleCC_eq_mul_syracIterScaledNat_reverse c l.reverse
  rw [List.sum_reverse, hsc] at heq
  exact ⟨hmod, heq⟩

lemma syrHalvingTupleC_getElem (c u k x : ℕ) (hk : k < u) :
    (syrHalvingTupleC c u x)[k]'(by simp [hk]) = v2 (3 * (syrOddStepC c)^[k] x + c) := by
  induction u generalizing k x with
  | zero => omega
  | succ u ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k _ (by omega)

lemma dyadOdd_badT_div_le {A c L r : ℕ} (hc_odd : c % 2 = 1) (hL46 : 2 ^ 46 ≤ L)
    (hKA : 2 * A + 30 ≤ tt_log L) (hdP : dPA A L ≤ L / 4000) (hr_ge_L : L + 1 ≤ r) :
    ((((dyadOdd r).filter (fun n => ¬ TrajTupleGoodA A L (syrHalvingTupleC c (tM_max L) n))).card : ℝ) / (2 : ℝ) ^ r) ≤
      (L : ℝ) ^ (-(A : ℝ)) := by
  set M := tM_max L
  set BadT := (dyadOdd r).filter (fun n => ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n))
  have hL : 2 ^ 32 ≤ L := le_trans (by decide : 2 ^ 32 ≤ 2 ^ 46) hL46
  have hM_le : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hM_ge4 : L ≤ 4 * M := by have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max]; omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hsum_inv : (BadT.card : ℝ) / (2 : ℝ) ^ r ≤ 2 * ∑ n ∈ BadT, (n : ℝ)⁻¹ := by
    rw [Finset.mul_sum, div_le_iff₀ h2r_pos]
    have hcard : (BadT.card : ℝ) = ∑ _ ∈ BadT, (1 : ℝ) := by simp
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have hlt : (n : ℝ) < 2 * (2 : ℝ) ^ r := by
      have hlt_n : n < 2 * 2 ^ r := by rw [pow_succ'] at hn_ico; exact hn_ico.2
      exact_mod_cast hlt_n
    have hpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pow_pos (n := r) (by decide : 0 < 2)).trans_le hn_ico.1
    rw [show 2 * (n : ℝ)⁻¹ * (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ r / n by ring, one_le_div hpos]; exact hlt.le
  have hbt := oddShell_bad_tuple_weight_le_odd_c hc_odd (a := 2 ^ r) (b := 2 ^ (r + 1)) (m := M) (M_max := M) (Nat.pow_pos (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl (fun l => ¬ TrajTupleGoodA A L l)
  have hlog2 : (1 / 2 : ℝ) * Real.log (((2 ^ (r + 1) : ℕ) : ℝ) / ((2 ^ r : ℕ) : ℝ)) ≤ 1 / 2 := by
    push_cast; rw [pow_succ', mul_div_cancel_right₀ _ h2r_pos.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq_dPA : (A + 25) * tt_log L ≤ dPA A L := by dsimp [dPA]; exact Nat.mul_le_mul_right _ (by omega)
  have h27 : (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) := by
    have h5 : (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (M / 5) := ((pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.mul_div_le M 5)).trans_eq (by rw [pow_mul])).trans (pow_le_pow_left₀ (by positivity) (by norm_num : (27 / 32 : ℝ) ^ 5 ≤ 1 / 2) _)
    have hdiv5 : (A + 25) * tt_log L ≤ M / 5 := by
      have h1 := Nat.mul_div_le L 4000; have h2 := Nat.lt_div_mul_add (by decide : 0 < 5) (a := M)
      dsimp [M, tM_max] at *; omega
    exact h5.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv5)
  have hov : (2 : ℝ) ^ (3 * M + 1) / (2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) := by
    have hle_r : 3 * M + 1 + (A + 25) * tt_log L ≤ r := by
      have h1 := Nat.mul_div_le L 4000; have h2 := Nat.mul_div_le L 33
      dsimp [M, tM_max] at *; omega
    rw [div_le_iff₀ h2r_pos, one_div, inv_pow, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((A + 25) * tt_log L))]
    have hpow_nat : 2 ^ ((A + 25) * tt_log L) * 2 ^ (3 * M + 1) ≤ 2 ^ r := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hpow_nat
  have hE_bd : (5 * (L : ℝ) ^ 2 + 12) * (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) ≤ (L : ℝ) ^ (-(A : ℝ)) := by
    have h16 : (5 : ℝ) * (L : ℝ) ^ 2 + 12 ≤ 17 * (L : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
      nlinarith
    have hL23 : (17 : ℝ) ≤ (L : ℝ) ^ 23 := by
      have h46 : (2 : ℝ) ^ 46 ≤ (L : ℝ) := by exact_mod_cast hL46
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ 23 := le_self_pow₀ (by linarith) (by decide)
      linarith [show (17 : ℝ) ≤ (2 : ℝ) ^ 46 by norm_num]
    calc (5 * (L : ℝ) ^ 2 + 12) * (1 / 2 : ℝ) ^ ((A + 25) * tt_log L)
        ≤ (17 * (L : ℝ) ^ 2) * (1 / (L : ℝ)) ^ (A + 25) := mul_le_mul h16 (half_pow_tt_log_mul_le (by omega)) (by positivity) (by positivity)
      _ = (17 / (L : ℝ) ^ 23) * (L : ℝ) ^ (-(A : ℝ)) := by rw [one_div, inv_pow, Real.rpow_neg hL_pos.le, Real.rpow_natCast, show (A + 25 : ℕ) = A + 2 + 23 by omega, pow_add, pow_add]; field_simp [hL_pos.ne']
      _ ≤ 1 * (L : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hL23) (by positivity)
      _ = (L : ℝ) ^ (-(A : ℝ)) := one_mul _
  have htr := geomRealTupleExpect_trajBadA_le hL hKA hdP
  calc (BadT.card : ℝ) / (2 : ℝ) ^ r
      ≤ 2 * (((M : ℝ) * (27 / 32 : ℝ) ^ M + geomRealTupleExpect M (fun l => if ¬ TrajTupleGoodA A L l then 1 else 0)) * (1 / 2) + (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (2 : ℝ) ^ r)) := by
          have hge0 : 0 ≤ geomRealTupleExpect M (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0) := geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
          have hBT_eq : BadT = (Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter (fun n => n % 2 = 1 ∧ ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n)) := by ext n; simp [BadT, dyadOdd, and_assoc]
          have hbt' : ∑ n ∈ BadT, (n : ℝ)⁻¹ ≤ ((M : ℝ) * (27 / 32 : ℝ) ^ M + geomRealTupleExpect M (fun l => if ¬ TrajTupleGoodA A L l then 1 else 0)) * (1 / 2) + (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (2 : ℝ) ^ r) := by
            rw [hBT_eq]; exact_mod_cast hbt.trans (add_le_add (mul_le_mul_of_nonneg_left hlog2 (add_nonneg (by positivity) hge0)) le_rfl)
          exact hsum_inv.trans (mul_le_mul_of_nonneg_left hbt' (by norm_num))
    _ ≤ (5 * (L : ℝ) ^ 2 + 12) * (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) := by
          set E := (1 / 2 : ℝ) ^ ((A + 25) * tt_log L)
          have hE_nn : 0 ≤ E := by positivity
          have hM27 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (L : ℝ) * E := mul_le_mul (by exact_mod_cast hM_le) h27 (by positivity) hL_pos.le
          have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
          have hM27_1 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ 1 := by
            have hA1 : (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) ≤ 1 / (L : ℝ) := by
              have h1 := half_pow_tt_log_mul_le (k := A + 25) (by omega : 1 ≤ L)
              have h2 : (1 / (L : ℝ)) ^ (A + 25) ≤ (1 / (L : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) ((div_le_one hL_pos).mpr hL1) (by omega)
              exact h1.trans (by simpa using h2)
            calc (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (L : ℝ) * (1 / (L : ℝ)) := hM27.trans (mul_le_mul_of_nonneg_left hA1 hL_pos.le)
              _ = 1 := by field_simp [hL_pos.ne']
          have htr' : geomRealTupleExpect M (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0) ≤ (4 * (L : ℝ) ^ 2 + 8) * E := by
            have heq_f : (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0) = (fun l => if TrajTupleGoodA A L l then (0 : ℝ) else 1) := by ext l; by_cases h : TrajTupleGoodA A L l <;> simp [h]
            simpa [heq_f] using htr
          have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
          have hpart1 : ((M : ℝ) * (27 / 32 : ℝ) ^ M + geomRealTupleExpect M (fun l => if ¬ TrajTupleGoodA A L l then 1 else 0)) ≤ (4 * (L : ℝ) ^ 2 + 8 + L) * E := by linarith
          have hpart2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (2 : ℝ) ^ r) ≤ 2 * E := mul_le_mul (by linarith) hov (by positivity) (by norm_num)
          have hLE : (L : ℝ) * E ≤ (L : ℝ) ^ 2 * E := mul_le_mul_of_nonneg_right hL2 hE_nn
          linarith
    _ ≤ _ := hE_bd


end
end PostTaoBridge.OddCUnconditionalTopTransferShellBase

/- APAF Bioinformatics | OddCUnconditionalTopTransferShellBase.lean | Approved | 2026-12-30 -/
