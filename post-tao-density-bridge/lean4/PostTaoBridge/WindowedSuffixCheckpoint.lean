/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SuffixMomentAndPointwiseFiber

/-!
# Campaign 11 Part 1: Windowed Suffix Checkpoints & Joint Across-`S` Fiber Collapse

Eliminates the Kesten-Pareto endpoint barrier (`C(ks)/2^S ≈ (3/2)^u` on terminal `v_j = 1` runs)
and proves the joint across-halving-sum fiber cap via two unconditional machines:
1. **`checkpoint_window_telescoping_and_tail_bound`:**
   Pure `ℕ` concatenation telescoping (`49^8 ≤ 2^13 * 16^8`) over trailing checkpoint window
   `s ∈ [t - W, t]` (`W = 8 * (m / 512)`), plus an explicit `(2 * m + 40) * 2^m * 2^(-m / 2^15)`
   tail bound on `oddDyadicShell (m + 1)` failing a good checkpoint `C(s) < 16 * 2^S_s` inside the
   Chernoff halving-sum band `[2*s - B_s, 2*s + B_s]`.
2. **`syracuse_joint_across_sum_pointwise_fiber_bound`:**
   For `5 ≤ k < m` and `y ∈ oddDyadicShell (k + 1)`, proves that any preimage `u ∈ oddDyadicShell (m + 1)`
   reaching `y` in `s` steps with `C(ks) < 16 * 2^S` has halving sum in `{S₀ + 1, S₀ + 2, S₀ + 3}`,
   bounding the total preimage fiber summed across all `S` simultaneously by `115 * 2^(m - k)`.
-/

namespace PostTaoBridge.WindowedSuffixCheckpoint

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber

/-! ## 1. Pure `ℕ` Concatenation Telescoping Across Checkpoint Windows -/

private lemma syracuseTupleC_snoc (u : List ℕ) (a : ℕ) :
    syracuseTupleC (u ++ [a]) = 3 * syracuseTupleC u + 2 ^ u.sum := by
  have h1 := syracuseTupleC_append u [a]
  simpa [syracuseTupleC, Nat.mul_comm] using h1

private lemma syracuseTupleC_step_le_49_16 (u : List ℕ) (a : ℕ)
    (h16 : 16 * 2 ^ u.sum ≤ syracuseTupleC u) :
    16 * syracuseTupleC (u ++ [a]) ≤ 49 * syracuseTupleC u := by
  rw [syracuseTupleC_snoc]
  omega

private lemma list_take_succ_eq_append (ks : List ℕ) (j : ℕ) (hj : j < ks.length) :
    ks.take (j + 1) = ks.take j ++ [ks[j]] := by
  induction j generalizing ks with
  | zero =>
    cases ks with
    | nil => simp at hj
    | cons a _ => simp
  | succ j ih =>
    cases ks with
    | nil => simp at hj
    | cons a tl =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (List.cons a) (ih tl hj)

private lemma syracuseTupleC_window_mult_bound (ks : List ℕ) (t₀ : ℕ) :
    ∀ k : ℕ, t₀ + k ≤ ks.length →
      (∀ j : ℕ, j < k → 16 * 2 ^ (ks.take (t₀ + j)).sum ≤ syracuseTupleC (ks.take (t₀ + j))) →
      16 ^ k * syracuseTupleC (ks.take (t₀ + k)) ≤ 49 ^ k * syracuseTupleC (ks.take t₀) := by
  intro k hk_le hge
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le' : t₀ + k ≤ ks.length := Nat.le_trans (Nat.le_succ _) hk_le
    have hge' : ∀ j < k, 16 * 2 ^ (ks.take (t₀ + j)).sum ≤ syracuseTupleC (ks.take (t₀ + j)) :=
      fun j hj => hge j (Nat.lt_succ_of_lt hj)
    have ih_k := ih hk_le' hge'
    have hstep := syracuseTupleC_step_le_49_16 (ks.take (t₀ + k)) (ks[t₀ + k]'(by omega))
      (hge k (Nat.lt_succ_self k))
    have htake : ks.take (t₀ + (k + 1)) = ks.take (t₀ + k) ++ [ks[t₀ + k]] := by
      rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
      exact list_take_succ_eq_append ks (t₀ + k) (by omega)
    rw [htake]
    calc 16 ^ (k + 1) * syracuseTupleC (ks.take (t₀ + k) ++ [ks[t₀ + k]])
        = 16 ^ k * (16 * syracuseTupleC (ks.take (t₀ + k) ++ [ks[t₀ + k]])) := by
          rw [pow_succ']; ring
      _ ≤ 16 ^ k * (49 * syracuseTupleC (ks.take (t₀ + k))) := Nat.mul_le_mul_left _ hstep
      _ = 49 * (16 ^ k * syracuseTupleC (ks.take (t₀ + k))) := by ring
      _ ≤ 49 * (49 ^ k * syracuseTupleC (ks.take t₀)) := Nat.mul_le_mul_left _ ih_k
      _ = 49 ^ (k + 1) * syracuseTupleC (ks.take t₀) := by rw [pow_succ']; ring

private lemma forty_nine_pow_eight_le : (49 : ℕ) ^ 8 ≤ 2 ^ 13 * 16 ^ 8 := by decide

lemma checkpoint_window_telescoping_nat (ks : List ℕ) (t₀ w : ℕ) (hfit : t₀ + 8 * w ≤ ks.length)
    (hinit : syracuseTupleC (ks.take t₀) < 2 ^ ((ks.take t₀).sum + 2 * w))
    (hmiss : ∀ s ∈ Finset.Icc t₀ (t₀ + 8 * w),
      16 * 2 ^ (ks.take s).sum ≤ syracuseTupleC (ks.take s)) :
    ((ks.drop t₀).take (8 * w)).sum + 4 < 15 * w := by
  have hmult := syracuseTupleC_window_mult_bound ks t₀ (8 * w) hfit fun j hj =>
    hmiss (t₀ + j) (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  have hlast : 16 * 2 ^ (ks.take (t₀ + 8 * w)).sum ≤ syracuseTupleC (ks.take (t₀ + 8 * w)) :=
    hmiss (t₀ + 8 * w) (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, le_rfl⟩)
  have h49 : 49 ^ (8 * w) ≤ 2 ^ (13 * w) * 16 ^ (8 * w) := by
    calc 49 ^ (8 * w) = (49 ^ 8) ^ w := by rw [pow_mul]
      _ ≤ (2 ^ 13 * 16 ^ 8) ^ w := Nat.pow_le_pow_left forty_nine_pow_eight_le w
      _ = 2 ^ (13 * w) * 16 ^ (8 * w) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have h16_pos : 0 < 16 ^ (8 * w) := by positivity
  have hpow_cmp : 16 ^ (8 * w) * (16 * 2 ^ (ks.take (t₀ + 8 * w)).sum) <
      16 ^ (8 * w) * (2 ^ (13 * w) * 2 ^ ((ks.take t₀).sum + 2 * w)) := by
    calc 16 ^ (8 * w) * (16 * 2 ^ (ks.take (t₀ + 8 * w)).sum)
        ≤ 16 ^ (8 * w) * syracuseTupleC (ks.take (t₀ + 8 * w)) := Nat.mul_le_mul_left _ hlast
      _ ≤ 49 ^ (8 * w) * syracuseTupleC (ks.take t₀) := hmult
      _ < 49 ^ (8 * w) * 2 ^ ((ks.take t₀).sum + 2 * w) :=
          Nat.mul_lt_mul_of_pos_left hinit (by positivity)
      _ ≤ (2 ^ (13 * w) * 16 ^ (8 * w)) * 2 ^ ((ks.take t₀).sum + 2 * w) :=
          Nat.mul_le_mul_right _ h49
      _ = 16 ^ (8 * w) * (2 ^ (13 * w) * 2 ^ ((ks.take t₀).sum + 2 * w)) := by ring
  have hpow2_lt : 2 ^ ((ks.take (t₀ + 8 * w)).sum + 4) <
      2 ^ ((ks.take t₀).sum + 15 * w) := by
    have hcancel := Nat.lt_of_mul_lt_mul_left hpow_cmp
    have hlhs : 16 * 2 ^ (ks.take (t₀ + 8 * w)).sum = 2 ^ ((ks.take (t₀ + 8 * w)).sum + 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, add_comm]
    have hrhs : 2 ^ (13 * w) * 2 ^ ((ks.take t₀).sum + 2 * w) =
        2 ^ ((ks.take t₀).sum + 15 * w) := by
      rw [← pow_add]; congr 1; omega
    rwa [← hlhs, ← hrhs]
  have hexp_lt : (ks.take (t₀ + 8 * w)).sum + 4 < (ks.take t₀).sum + 15 * w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow2_lt
  have hsplit_sum : (ks.take (t₀ + 8 * w)).sum =
      (ks.take t₀).sum + ((ks.drop t₀).take (8 * w)).sum := by
    have h1 : (ks.take (t₀ + 8 * w)).take t₀ = ks.take t₀ := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right t₀ (8 * w))]
    have h2 : (ks.take (t₀ + 8 * w)).drop t₀ = (ks.drop t₀).take (8 * w) := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    have hlist : ks.take (t₀ + 8 * w) = ks.take t₀ ++ (ks.drop t₀).take (8 * w) := by
      rw [← h1, ← h2]
      exact (List.take_append_drop t₀ (ks.take (t₀ + 8 * w))).symm
    rw [hlist, List.sum_append]
  omega

/-! ## 2. Checkpoint Window Failure Bound on `oddDyadicShell` -/

private lemma posTuplesLe_two_part_weight_bound (t₀ W M₁ M₂ : ℕ) (S_bad : Finset (List ℕ))
    (hmap : ∀ ks ∈ S_bad, ks.take t₀ ∈ posTuplesLe t₀ M₁ ∧ ks.drop t₀ ∈ posTuplesLe W M₂) :
    ∑ ks ∈ S_bad, (1 / 2 : ℝ) ^ ks.sum ≤
      (∑ ks₁ ∈ posTuplesLe t₀ M₁, (1 / 2 : ℝ) ^ ks₁.sum) *
        (∑ ks₂ ∈ posTuplesLe W M₂, (1 / 2 : ℝ) ^ ks₂.sum) := by
  let f : List ℕ → List ℕ × List ℕ := fun ks => (ks.take t₀, ks.drop t₀)
  have hf_inj : Set.InjOn f (S_bad : Set (List ℕ)) := by
    intro a _ b _ hab
    have h1 : a.take t₀ = b.take t₀ := congrArg Prod.fst hab
    have h2 : a.drop t₀ = b.drop t₀ := congrArg Prod.snd hab
    calc a = a.take t₀ ++ a.drop t₀ := (List.take_append_drop t₀ a).symm
      _ = b.take t₀ ++ b.drop t₀ := by rw [h1, h2]
      _ = b := List.take_append_drop t₀ b
  have hle_prod : ∑ ks ∈ S_bad, (1 / 2 : ℝ) ^ ks.sum ≤
      ∑ p ∈ S_bad.image f, (1 / 2 : ℝ) ^ (p.1.sum + p.2.sum) := by
    rw [Finset.sum_image hf_inj]
    refine Finset.sum_le_sum fun ks _ => ?_
    have hsum : ks.sum = (ks.take t₀).sum + (ks.drop t₀).sum := by
      conv_lhs => rw [← List.take_append_drop t₀ ks, List.sum_append]
    rw [hsum]
  have hsub_prod : S_bad.image f ⊆ posTuplesLe t₀ M₁ ×ˢ posTuplesLe W M₂ := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨ks, hks, rfl⟩
    exact Finset.mem_product.mpr (hmap ks hks)
  have hsum_sub : ∑ p ∈ S_bad.image f, (1 / 2 : ℝ) ^ (p.1.sum + p.2.sum) ≤
      ∑ p ∈ posTuplesLe t₀ M₁ ×ˢ posTuplesLe W M₂, (1 / 2 : ℝ) ^ (p.1.sum + p.2.sum) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_prod (fun _ _ _ => by positivity)
  have hprod_eq : ∑ p ∈ posTuplesLe t₀ M₁ ×ˢ posTuplesLe W M₂, (1 / 2 : ℝ) ^ (p.1.sum + p.2.sum) =
      (∑ ks₁ ∈ posTuplesLe t₀ M₁, (1 / 2 : ℝ) ^ ks₁.sum) *
        (∑ ks₂ ∈ posTuplesLe W M₂, (1 / 2 : ℝ) ^ ks₂.sum) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ks₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ks₂ _ => by rw [pow_add]
  exact hle_prod.trans (hsum_sub.trans hprod_eq.le)

private lemma syrHalvingTuple_take_sum_mono (j k x : ℕ) (hjk : j ≤ k) :
    (syrHalvingTuple j x).sum ≤ (syrHalvingTuple k x).sum := by
  have htake : syrHalvingTuple j x = (syrHalvingTuple k x).take j :=
    (syrHalvingTuple_take k j x hjk).symm
  rw [htake]
  conv_rhs => rw [← List.take_append_drop j (syrHalvingTuple k x), List.sum_append]
  omega

lemma oddDyadicShell_suffix_drop_tail (m t₀ w : ℕ) (hm : 4096 ≤ m)
    (_ht_le : t₀ + 8 * w ≤ m - 1) (hw : 2 ≤ w) :
    let W := 8 * w
    let S := oddDyadicShell (m + 1)
    let E_drop := S.filter (fun u =>
      (syrHalvingTuple (t₀ + W) u).sum ≤ m - 1 ∧
      ((syrHalvingTuple (t₀ + W) u).drop t₀).sum + 4 < 15 * w)
    (E_drop.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (w / 64) := by
  intro W S E_drop
  let B_w := w
  have hBW_le : 15 * w ≤ 2 * W - B_w := by dsimp [W, B_w]; omega
  let badWords := (posTuplesLe (t₀ + W) (m - 1)).filter
    (fun ks => (ks.drop t₀).sum + 4 < 15 * w)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have hc : S.card = 2 ^ (m - 1) := oddDyadicShell_card_local (by omega)
    rw [hc]; positivity
  have hsub : E_drop ⊆ badWords.biUnion (fun ks => S.filter (fun u => syrHalvingTuple (t₀ + W) u = ks)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_mem := hu.1
    dsimp only [S, oddDyadicShell] at hu_mem
    rw [Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
    rw [Finset.mem_biUnion]
    refine ⟨syrHalvingTuple (t₀ + W) u, ?_, Finset.mem_filter.mpr ⟨hu.1, rfl⟩⟩
    rw [Finset.mem_filter, posTuplesLe_mem_iff]
    exact ⟨⟨syrHalvingTuple_length _ _, syrHalvingTuple_pos hu_pos hu_mem.2, hu.2.1⟩, hu.2.2⟩
  have hdisj : Set.PairwiseDisjoint (badWords : Set (List ℕ))
      (fun ks => S.filter (fun u => syrHalvingTuple (t₀ + W) u = ks)) := by
    intro ks₁ _ ks₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hcard_eq : (∑ ks ∈ badWords, ((S.filter (fun u => syrHalvingTuple (t₀ + W) u = ks)).card : ℝ)) =
      (S.card : ℝ) * ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ks hks => ?_
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy (m + 1) (by omega) ks hks.1.2.1
      (by omega)
    have hratio := hdisc.2.2.1
    rw [hks.1.1] at hratio
    have hpow : (2 : ℝ) ^ (-(ks.sum : ℝ)) = (1 / 2 : ℝ) ^ ks.sum := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) ks.sum, one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hpow] at hratio
    rw [div_eq_iff hS_pos.ne'] at hratio
    rw [hratio, mul_comm]
  have hmap : ∀ ks ∈ badWords,
      ks.take t₀ ∈ posTuplesLe t₀ (m - 1) ∧ ks.drop t₀ ∈ posTuplesLe W (2 * W - B_w) := by
    intro ks hks
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    rcases hks with ⟨⟨hlen, hpos, hsum⟩, hdrop_lt⟩
    refine ⟨?_, ?_⟩
    · rw [posTuplesLe_mem_iff]
      refine ⟨?_, fun c hc => hpos c (List.mem_of_mem_take hc), ?_⟩
      · rw [List.length_take, hlen]; omega
      · have htake_le : (ks.take t₀).sum ≤ ks.sum := by
          conv_rhs => rw [← List.take_append_drop t₀ ks, List.sum_append]
          exact Nat.le_add_right _ _
        exact le_trans htake_le hsum
    · rw [posTuplesLe_mem_iff]
      refine ⟨?_, fun c hc => hpos c (List.mem_of_mem_drop hc), ?_⟩
      · rw [List.length_drop, hlen]; omega
      · dsimp only [W, B_w] at hBW_le ⊢
        exact le_trans (by omega : (ks.drop t₀).sum ≤ 15 * w) hBW_le
  have hwt_split := posTuplesLe_two_part_weight_bound t₀ W (m - 1) (2 * W - B_w) badWords hmap
  have hpref1 : ∑ ks₁ ∈ posTuplesLe t₀ (m - 1), (1 / 2 : ℝ) ^ ks₁.sum ≤ 1 := by
    have h := posTuplesLe_lower_tail_bound 1 zero_lt_one le_rfl t₀ (m - 1)
    norm_num at h
    exact h
  have hsuf_bd : ∑ ks₂ ∈ posTuplesLe W (2 * W - B_w), (1 / 2 : ℝ) ^ ks₂.sum ≤
      (1 : ℝ) / (2 : ℝ) ^ (w / 64) := by
    have hlow := posTuplesLe_lower_tail_bound (1 - 1 / (2 * (8 : ℝ)))
      (by norm_num) (by norm_num) W (2 * W - B_w)
    have hrew : ((1 - (1 / (2 * (8 : ℝ)))) / (2 - (1 - (1 / (2 * (8 : ℝ)))))) ^ W /
          (1 - (1 / (2 * (8 : ℝ)))) ^ (2 * W - B_w) =
        (1 / (1 - (1 / (2 * (8 : ℝ))) ^ 2)) ^ W * (1 - (1 / (2 * (8 : ℝ)))) ^ B_w := by
      have hBt : B_w ≤ 2 * W := by dsimp [B_w, W]; omega
      have hsub1 : (2 : ℝ) - (1 - 1 / (2 * 8)) = 1 + 1 / (2 * 8) := by norm_num
      have hmu2 : 1 - (1 / (2 * (8 : ℝ))) ^ 2 =
          (1 - 1 / (2 * (8 : ℝ))) * (1 + 1 / (2 * (8 : ℝ))) := by ring
      have ha : (1 - 1 / (2 * (8 : ℝ))) ^ W * (1 - 1 / (2 * (8 : ℝ))) ^ W =
          (1 - 1 / (2 * (8 : ℝ))) ^ (2 * W - B_w) * (1 - 1 / (2 * (8 : ℝ))) ^ B_w := by
        rw [← pow_add, ← pow_add, ← two_mul, Nat.sub_add_cancel hBt]
      rw [hsub1, hmu2, div_pow, div_pow, one_pow, mul_pow, div_div]
      have hrhs : 1 / ((1 - 1 / (2 * (8 : ℝ))) ^ W * (1 + 1 / (2 * (8 : ℝ))) ^ W) *
            (1 - 1 / (2 * (8 : ℝ))) ^ B_w =
          (1 - 1 / (2 * (8 : ℝ))) ^ B_w /
            ((1 - 1 / (2 * (8 : ℝ))) ^ W * (1 + 1 / (2 * (8 : ℝ))) ^ W) := by ring
      rw [hrhs, div_eq_div_iff (by positivity) (by positivity)]
      calc (1 - 1 / (2 * (8 : ℝ))) ^ W * ((1 - 1 / (2 * (8 : ℝ))) ^ W * (1 + 1 / (2 * (8 : ℝ))) ^ W)
          = ((1 - 1 / (2 * (8 : ℝ))) ^ W * (1 - 1 / (2 * (8 : ℝ))) ^ W) * (1 + 1 / (2 * (8 : ℝ))) ^ W := by ring
        _ = ((1 - 1 / (2 * (8 : ℝ))) ^ (2 * W - B_w) * (1 - 1 / (2 * (8 : ℝ))) ^ B_w) * (1 + 1 / (2 * (8 : ℝ))) ^ W := by rw [ha]
        _ = (1 - 1 / (2 * (8 : ℝ))) ^ B_w * ((1 + 1 / (2 * (8 : ℝ))) ^ W * (1 - 1 / (2 * (8 : ℝ))) ^ (2 * W - B_w)) := by ring
    have h1mu_le_inv : (1 - 1 / (2 * (8 : ℝ))) ^ B_w ≤ 1 / (1 + 1 / (2 * (8 : ℝ))) ^ B_w := by
      have h1 : (1 - 1 / (2 * (8 : ℝ))) ≤ 1 / (1 + 1 / (2 * (8 : ℝ))) := by norm_num
      simpa [div_pow, one_pow] using pow_le_pow_left₀ (by norm_num) h1 B_w
    have hmul_le : (1 / (1 - (1 / (2 * (8 : ℝ))) ^ 2)) ^ W * (1 - (1 / (2 * (8 : ℝ)))) ^ B_w ≤
        (1 / (1 - (1 / (2 * (8 : ℝ))) ^ 2)) ^ W / (1 + 1 / (2 * (8 : ℝ))) ^ B_w := by
      rw [div_eq_mul_one_div ((1 / (1 - (1 / (2 * (8 : ℝ))) ^ 2)) ^ W)]
      have hnn : 0 ≤ (1 / (1 - (1 / (2 * (8 : ℝ))) ^ 2)) ^ W := by norm_num
      exact mul_le_mul_of_nonneg_left h1mu_le_inv hnn
    have hbern := chernoff_bernoulli_exp_bound W B_w 8 (by decide) (by dsimp [W, B_w]; omega)
    have hdiv_w : B_w / (8 * 8) = w / 64 := rfl
    rw [hdiv_w] at hbern
    exact hlow.trans (hrew ▸ hmul_le.trans hbern)
  have hwt_bd : ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum ≤ (1 : ℝ) / (2 : ℝ) ^ (w / 64) := by
    have h1 : (∑ ks₁ ∈ posTuplesLe t₀ (m - 1), (1 / 2 : ℝ) ^ ks₁.sum) *
          (∑ ks₂ ∈ posTuplesLe W (2 * W - B_w), (1 / 2 : ℝ) ^ ks₂.sum) ≤
        1 * ((1 : ℝ) / (2 : ℝ) ^ (w / 64)) :=
      mul_le_mul hpref1 hsuf_bd (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith [hwt_split, h1]
  have hcard_le : (E_drop.card : ℝ) ≤ (S.card : ℝ) * ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum := by
    have hnat : E_drop.card ≤ ∑ ks ∈ badWords, (S.filter (fun u => syrHalvingTuple (t₀ + W) u = ks)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hR : (E_drop.card : ℝ) ≤
        ∑ ks ∈ badWords, ((S.filter (fun u => syrHalvingTuple (t₀ + W) u = ks)).card : ℝ) := by
      exact_mod_cast hnat
    linarith [hR, hcard_eq]
  have hm_ge := hm
  have hstep := mul_le_mul_of_nonneg_left hwt_bd (Nat.cast_nonneg S.card)
  rw [← mul_div_assoc, mul_one] at hstep
  exact hcard_le.trans hstep

/-- **Principal Declaration 1 (`checkpoint_window_telescoping_and_tail_bound`):**
Unconditional odd-shell checkpoint window concentration for all `4096 ≤ m` (`q = m / 22`,
`t = 10 * q`, `w = m / 512`, `W = 8 * w`): every `u ∈ oddDyadicShell (m + 1)` outside an
exceptional set of cardinality `≤ (2 * m + 40) * 2 ^ m * 2 ^ (-(m : ℝ) / 2 ^ 15)` possesses a
valid checkpoint `s ∈ Finset.Icc (t - W) t` satisfying:
- halving sum inside `[2*s - B_s, 2*s + B_s]` (`B_s = s / 16 + 1`, `≤ m - 2`), and
- bounded suffix numerator `syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum`. -/
theorem checkpoint_window_telescoping_and_tail_bound (m : ℕ) (hm : 4096 ≤ m) :
    let q := m / 22
    let t := 10 * q
    let w := m / 512
    let W := 8 * w
    let S := oddDyadicShell (m + 1)
    ((S.filter (fun u => ¬ (
      (∀ s ∈ Finset.Icc (t - W) t,
        2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
      (∃ s ∈ Finset.Icc (t - W) t,
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)))).card : ℝ) ≤
      ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
  intro q t w W S
  let t₀ := t - W
  have htw : t₀ + W = t := by dsimp [t₀, t, W, w, q]; omega
  have hw2 : 2 ≤ w := by dsimp [w]; omega
  have ht_le_m1 : t ≤ m - 1 := by dsimp [t, q]; omega
  have ht_le_m2 : 2 * t + (t / 16 + 1) ≤ m - 2 := by dsimp [t, q]; omega
  let E_all := S.filter (fun u => ¬ (
    (∀ s ∈ Finset.Icc t₀ t,
      2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
      (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
    (∃ s ∈ Finset.Icc t₀ t,
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)))
  let E_sum : ℕ → Finset ℕ := fun s =>
    S.filter (fun u => ¬ (2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
      (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)))
  let E_init := S.filter (fun u =>
    (syrHalvingTuple t₀ u).sum ≤ m - 1 ∧
    2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) ≤ syracuseTupleC (syrHalvingTuple t₀ u))
  let E_drop := S.filter (fun u =>
    (syrHalvingTuple t u).sum ≤ m - 1 ∧
    ((syrHalvingTuple t u).drop t₀).sum + 4 < 15 * w)
  have hpart : E_all ⊆ ((Finset.Icc t₀ t).biUnion E_sum) ∪ E_init ∪ E_drop := by
    intro u hu
    dsimp only [E_all] at hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hsum_all : ∀ s ∈ Finset.Icc t₀ t,
        2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)
    · have ht0_in : t₀ ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [t₀, W, t, w, q]; omega⟩
      have ht_in : t ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨by dsimp [t₀, W, t, w, q]; omega, le_rfl⟩
      have hsum_t0 : (syrHalvingTuple t₀ u).sum ≤ m - 1 := by
        have := (hsum_all t₀ ht0_in).2
        have hst0 : t₀ ≤ t := by dsimp [t₀, W, t, w, q]; omega
        omega
      have hsum_t : (syrHalvingTuple t u).sum ≤ m - 1 := by
        have := (hsum_all t ht_in).2
        omega
      by_cases hinit : 2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) ≤ syracuseTupleC (syrHalvingTuple t₀ u)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hu.1, hsum_t0, hinit⟩))
      · right
        have hinit_lt : syracuseTupleC (syrHalvingTuple t₀ u) < 2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) :=
          Nat.not_le.mp hinit
        have hmiss : ∀ s ∈ Finset.Icc t₀ t,
            16 * 2 ^ (syrHalvingTuple s u).sum ≤ syracuseTupleC (syrHalvingTuple s u) := by
          intro s hs
          by_contra hlt
          exact hu.2 ⟨hsum_all, s, hs, Nat.not_le.mp hlt⟩
        have hmiss' : ∀ s ∈ Finset.Icc t₀ (t₀ + 8 * w),
            16 * 2 ^ ((syrHalvingTuple t u).take s).sum ≤ syracuseTupleC ((syrHalvingTuple t u).take s) := by
          intro s hs
          rw [htw] at hs
          have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
          rw [syrHalvingTuple_take t s u hs_le]
          exact hmiss s (Finset.mem_Icc.mpr (Finset.mem_Icc.mp hs))
        have hinit' : syracuseTupleC ((syrHalvingTuple t u).take t₀) <
            2 ^ (((syrHalvingTuple t u).take t₀).sum + 2 * w) := by
          rw [syrHalvingTuple_take t t₀ u (by omega)]
          exact hinit_lt
        have htel := checkpoint_window_telescoping_nat (syrHalvingTuple t u) t₀ w
          (by rw [syrHalvingTuple_length]; omega) hinit' hmiss'
        have hlen_drop : ((syrHalvingTuple t u).drop t₀).length ≤ 8 * w := by
          rw [List.length_drop, syrHalvingTuple_length]; omega
        rw [List.take_of_length_le hlen_drop] at htel
        exact Finset.mem_filter.mpr ⟨hu.1, hsum_t, htel⟩
    · left; left
      obtain ⟨s, hsbad⟩ := not_forall.mp hsum_all
      obtain ⟨hs, hsbad'⟩ := not_imp.mp hsbad
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hu.1, hsbad'⟩⟩
  have hS_card : (S.card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    rw [oddDyadicShell_card_local (by omega)]; push_cast; rfl
  have hpow2_m : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ ((m - 1) + 1) := (pow_succ (2 : ℝ) (m - 1)).symm
      _ = (2 : ℝ) ^ m := by rw [hm1]
  have hexp_le : ∀ e : ℕ, m / 2 ^ 15 ≤ e →
      (1 : ℝ) / (2 : ℝ) ^ e ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
    intro e he
    have he_ge : (m : ℝ) / ((2 ^ 15 : ℕ) : ℝ) - 1 ≤ (e : ℝ) := by
      have hdm := Nat.div_add_mod m (2 ^ 15)
      have hmod := Nat.mod_lt m (by decide : 0 < 2 ^ 15)
      have hnat : m ≤ (m / 2 ^ 15) * 2 ^ 15 + 2 ^ 15 := by omega
      have hnat' : m ≤ e * 2 ^ 15 + 2 ^ 15 :=
        le_trans hnat (Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ 15) he) (2 ^ 15))
      have hR : (m : ℝ) ≤ (e : ℝ) * ((2 ^ 15 : ℕ) : ℝ) + ((2 ^ 15 : ℕ) : ℝ) := by exact_mod_cast hnat'
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he_ge
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at h2
    have hinv := one_div_le_one_div_of_le (by positivity) h2
    have hrneg : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) =
        1 / (2 : ℝ) ^ ((m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by norm_num), ← one_div]
    rw [hrneg]
    calc (1 : ℝ) / (2 : ℝ) ^ e
        ≤ 1 / ((2 : ℝ) ^ ((m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) / 2) := hinv
      _ = 2 * (1 / (2 : ℝ) ^ ((m : ℝ) / ((2 ^ 15 : ℕ) : ℝ))) := by ring
  have hsum_term : ∀ s ∈ Finset.Icc t₀ t,
      ((E_sum s).card : ℝ) ≤ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hhor : 2 * s + (s / 16 + 1) ≤ m - 1 := by omega
    have hot := oddDyadicShell_sum_outside_window_tail m s (by omega) hhor
    have hexp_s : m / 2 ^ 15 ≤ (s / 16 + 1) / 128 := by
      have hs_lo : m / 3 ≤ s := by dsimp [t₀, t, W, w, q] at hs ⊢; omega
      omega
    have h1 := hexp_le ((s / 16 + 1) / 128) hexp_s
    calc ((E_sum s).card : ℝ) ≤ (S.card : ℝ) * (2 / (2 : ℝ) ^ ((s / 16 + 1) / 128)) := hot
      _ ≤ (2 : ℝ) ^ (m - 1) * (2 * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)))) := by
          refine mul_le_mul hS_card ?_ (by positivity) (by positivity)
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 * ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by ring
      _ = 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by rw [hpow2_m]
  have hinit_bd : (E_init.card : ℝ) ≤ 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
    have ht_mom := oddDyadicShell_suffix_height_sqrt_moment_tail m t₀ (m - 1) w (by omega) le_rfl
    have hw_exp : m / 2 ^ 15 ≤ w := by dsimp [w]; omega
    have h1 := hexp_le w hw_exp
    calc (E_init.card : ℝ) ≤ (S.card : ℝ) * (14 / (2 : ℝ) ^ w) := ht_mom
      _ ≤ (2 : ℝ) ^ (m - 1) * (14 * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)))) := by
          refine mul_le_mul hS_card ?_ (by positivity) (by positivity)
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 14 * ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by ring
      _ = 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by rw [hpow2_m]
  have hdrop_bd : (E_drop.card : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
    have hd : (E_drop.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (w / 64) := by
      simpa [E_drop, S, W, htw] using oddDyadicShell_suffix_drop_tail m t₀ w hm (by omega) hw2
    have hw_exp : m / 2 ^ 15 ≤ w / 64 := by dsimp [w]; omega
    have h1 := hexp_le (w / 64) hw_exp
    calc (E_drop.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (w / 64) := hd
      _ ≤ (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ))) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul hS_card h1 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by ring
      _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by rw [hpow2_m]
  have hIcc_le : ((Finset.Icc t₀ t).card : ℝ) ≤ (m : ℝ) := by
    have hnat : (Finset.Icc t₀ t).card ≤ m := by
      rw [Nat.card_Icc]; dsimp [t₀, W, t, w, q]; omega
    exact_mod_cast hnat
  have hbi_bd : ∑ s ∈ Finset.Icc t₀ t, ((E_sum s).card : ℝ) ≤
      (2 * (m : ℝ)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
    calc ∑ s ∈ Finset.Icc t₀ t, ((E_sum s).card : ℝ)
        ≤ ∑ _s ∈ Finset.Icc t₀ t, 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hsum_term
      _ = ((Finset.Icc t₀ t).card : ℝ) *
            (2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hIcc_le (by positivity)
      _ = (2 * (m : ℝ)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by ring
  have htot_nat : E_all.card ≤
      (∑ s ∈ Finset.Icc t₀ t, (E_sum s).card) + E_init.card + E_drop.card := by
    have h1 := Finset.card_le_card hpart
    have h2 := Finset.card_union_le (((Finset.Icc t₀ t).biUnion E_sum) ∪ E_init) E_drop
    have h3 := Finset.card_union_le ((Finset.Icc t₀ t).biUnion E_sum) E_init
    have h4 := Finset.card_biUnion_le (s := Finset.Icc t₀ t) (t := E_sum)
    omega
  have htot_R : (E_all.card : ℝ) ≤
      (∑ s ∈ Finset.Icc t₀ t, ((E_sum s).card : ℝ)) + (E_init.card : ℝ) + (E_drop.card : ℝ) := by
    exact_mod_cast htot_nat
  calc (E_all.card : ℝ)
      ≤ (2 * (m : ℝ)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) +
          14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) +
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by linarith
    _ = ((2 * (m : ℝ) + 15) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by ring
    _ ≤ ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := by
        push_cast; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) by positivity]

/-! ## 3. Joint Across-`S` Pointwise Fiber Collapse (`3`-Value `S` Lock, `≤ 115 * 2^(m - k)`) -/

/-- **Principal Declaration 2 (`syracuse_joint_across_sum_pointwise_fiber_bound`):**
Proves the Probe 3B-2 discovery unconditionally: for `5 ≤ k < m` and any fixed target
`y ∈ oddDyadicShell (k + 1)`, every `u ∈ oddDyadicShell (m + 1)` reaching `y` in `s ≥ 1` odd
Syracuse steps with bounded suffix numerator `syracuseTupleC (syrHalvingTuple s u) < 16 * 2^S`
lies inside at most `3` halving-sum slices `S ∈ {S₀ + 1, S₀ + 2, S₀ + 3}`, capping the joint
preimage fiber across ALL halving counts `S` simultaneously by `115 * 2 ^ (m - k)`. -/
theorem syracuse_joint_across_sum_pointwise_fiber_bound
    (m s k y : ℕ) (hk : 5 ≤ k) (hkm : k < m) (_hs : 1 ≤ s)
    (hy : y ∈ oddDyadicShell (k + 1)) :
    let S₀ := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
    (∀ u ∈ oddDyadicShell (m + 1),
      Nat.iterate syrOddStep s u = y →
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum →
      (syrHalvingTuple s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3)) ∧
    (((oddDyadicShell (m + 1)).filter (fun u =>
        Nat.iterate syrOddStep s u = y ∧
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)).card ≤
      115 * 2 ^ (m - k)) := by
  intro S₀
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hy
  have hQ_pos : 0 < (3 ^ s * 2 ^ m) / 2 ^ (k + 1) := by
    have hle : 2 ^ (k + 1) ≤ 3 ^ s * 2 ^ m := by
      calc 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 1 * 2 ^ m := (one_mul _).symm
        _ ≤ 3 ^ s * 2 ^ m := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide))
    exact Nat.div_pos hle (by positivity)
  have hS0_lo : 2 ^ (S₀ + k + 1) ≤ 3 ^ s * 2 ^ m := by
    have hpow := Nat.pow_log_le_self 2 hQ_pos.ne'
    change 2 ^ S₀ ≤ (3 ^ s * 2 ^ m) / 2 ^ (k + 1) at hpow
    have hmul := (Nat.le_div_iff_mul_le (by positivity)).mp hpow
    calc 2 ^ (S₀ + k + 1) = 2 ^ S₀ * 2 ^ (k + 1) := by rw [show S₀ + k + 1 = S₀ + (k + 1) by omega, pow_add]
      _ ≤ 3 ^ s * 2 ^ m := hmul
  have hS0_hi : 3 ^ s * 2 ^ m < 2 ^ (S₀ + k + 2) := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
    change (3 ^ s * 2 ^ m) / 2 ^ (k + 1) < 2 ^ (S₀ + 1) at hpow
    have hdm := Nat.div_add_mod (3 ^ s * 2 ^ m) (2 ^ (k + 1))
    have hmod := Nat.mod_lt (3 ^ s * 2 ^ m) (by positivity : 0 < 2 ^ (k + 1))
    calc 3 ^ s * 2 ^ m = 2 ^ (k + 1) * ((3 ^ s * 2 ^ m) / 2 ^ (k + 1)) +
          (3 ^ s * 2 ^ m) % 2 ^ (k + 1) := hdm.symm
      _ < 2 ^ (k + 1) * 2 ^ (S₀ + 1) := by nlinarith
      _ = 2 ^ (S₀ + k + 2) := by rw [← pow_add]; congr 1; omega
  have hlock : ∀ u ∈ oddDyadicShell (m + 1),
      Nat.iterate syrOddStep s u = y →
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum →
      (syrHalvingTuple s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3) := by
    intro u hu hy_eq hC_lt
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hu
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1
    have haff := syracuse_word_affine_identity s u hu_pos
    rw [hy_eq] at haff
    set S_u := (syrHalvingTuple s u).sum
    have h2S_lo : 2 ^ (S₀ + k + 1) < 2 ^ (S_u + k + 1) := by
      calc 2 ^ (S₀ + k + 1) ≤ 3 ^ s * 2 ^ m := hS0_lo
        _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu.1.1
        _ < 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) :=
            Nat.lt_add_of_pos_right (by
              cases hks : syrHalvingTuple s u with
              | nil => have hlen := syrHalvingTuple_length s u; rw [hks, List.length_nil] at hlen; omega
              | cons k₀ tl => rw [syracuseTupleC]; positivity)
        _ = 2 ^ S_u * y := haff.symm
        _ < 2 ^ S_u * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hy.1.2 (by positivity)
        _ = 2 ^ (S_u + k + 1) := by rw [← pow_add, add_assoc]
    have hSu_ge : S₀ + 1 ≤ S_u := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S_lo
      omega
    have h16_le : 16 ≤ 2 ^ (k - 1) := by
      have : 4 ≤ k - 1 := by omega
      calc (16 : ℕ) = 2 ^ 4 := by decide
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) this
    have h2k_eq : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [pow_succ]; ring
    have h2S_hi : 2 ^ (S_u + k - 1) < 2 ^ (S₀ + k + 3) := by
      have hlhs : 2 ^ S_u * 2 ^ (k - 1) + 16 * 2 ^ S_u ≤ 2 ^ S_u * y := by
        calc 2 ^ S_u * 2 ^ (k - 1) + 16 * 2 ^ S_u
            ≤ 2 ^ S_u * 2 ^ (k - 1) + 2 ^ (k - 1) * 2 ^ S_u :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ h16_le) _
          _ = 2 ^ S_u * 2 ^ k := by rw [h2k_eq]; ring
          _ ≤ 2 ^ S_u * y := Nat.mul_le_mul_left _ hy.1.1
      have h3m_lt : 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) <
          3 ^ s * 2 ^ (m + 1) + 16 * 2 ^ S_u :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hu.1.2 (by positivity)) hC_lt
      have h3m_eq : 3 ^ s * 2 ^ (m + 1) = 2 * (3 ^ s * 2 ^ m) := by rw [pow_succ']; ring
      have hpow_l : 2 ^ S_u * 2 ^ (k - 1) = 2 ^ (S_u + k - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpow_r : 2 * 2 ^ (S₀ + k + 2) = 2 ^ (S₀ + k + 3) := by
        rw [← pow_succ']
      omega
    have hSu_le : S_u ≤ S₀ + 3 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S_hi
      omega
    exact Finset.mem_Icc.mpr ⟨hSu_ge, hSu_le⟩
  refine ⟨hlock, ?_⟩
  let F_tot := (oddDyadicShell (m + 1)).filter (fun u =>
    Nat.iterate syrOddStep s u = y ∧
    syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)
  let F_S : ℕ → Finset ℕ := fun S_val =>
    (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTuple s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val)
  have hpart_tot : F_tot ⊆ (Finset.Icc (S₀ + 1) (S₀ + 3)).biUnion
      (fun S_val => (F_S S_val).filter (fun u => Nat.iterate syrOddStep s u = y)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_biUnion]
    refine ⟨(syrHalvingTuple s u).sum, hlock u hu.1 hu.2.1 hu.2.2, ?_⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hu.1, rfl, hu.2.2⟩, hu.2.1⟩
  have hfib_S : ∀ S_val ∈ Finset.Icc (S₀ + 1) (S₀ + 3),
      ((F_S S_val).filter (fun u => Nat.iterate syrOddStep s u = y)).card ≤
        (16 * 2 ^ S_val) / 3 ^ s + 1 := by
    intro S_val _
    let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
    have hpos_slice : ∀ u ∈ F_S S_val, 1 ≤ u := by
      intro u hu
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
      exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
    have hsum_slice : ∀ u ∈ F_S S_val, (syrHalvingTuple s u).sum = S_val := by
      intro u hu; exact (Finset.mem_filter.mp hu).2.1
    have hlt_slice : ∀ u ∈ F_S S_val, syracuseTupleC (syrHalvingTuple s u) < M_cap * 3 ^ s := by
      intro u hu
      have h1 := (Finset.mem_filter.mp hu).2.2
      have hdm : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s + (16 * 2 ^ S_val) % 3 ^ s = 16 * 2 ^ S_val :=
        Nat.div_add_mod' _ _
      have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
      have hcap : 16 * 2 ^ S_val < M_cap * 3 ^ s := by
        dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
      exact lt_trans h1 hcap
    exact (syracuse_pointwise_fiber_bound (F_S S_val) {y} s S_val M_cap
      (Nat.succ_le_succ (Nat.zero_le _)) hpos_slice hsum_slice hlt_slice).1 y
  have hpow_S : ∀ j : ℕ, j ≤ 3 → (16 * 2 ^ (S₀ + j)) / 3 ^ s ≤ 2 ^ (j + 3) * 2 ^ (m - k) := by
    intro j _
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have h16_eq : 16 * 2 ^ (S₀ + j) = 2 ^ (j + 3) * 2 ^ (S₀ + 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]; congr 1; omega
    have hmul_le : 2 ^ (j + 3) * 2 ^ (S₀ + k + 1) ≤ 2 ^ (j + 3) * (3 ^ s * 2 ^ m) :=
      Nat.mul_le_mul_left _ hS0_lo
    have hlhs : 2 ^ (j + 3) * 2 ^ (S₀ + k + 1) = (16 * 2 ^ (S₀ + j)) * 2 ^ k := by
      rw [h16_eq, mul_assoc]; congr 1; rw [← pow_add]; congr 1; omega
    have hrhs : 2 ^ (j + 3) * (3 ^ s * 2 ^ m) = (2 ^ (j + 3) * 2 ^ (m - k) * 3 ^ s) * 2 ^ k := by
      have hmk : 2 ^ (m - k) * 2 ^ k = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm.le]
      calc 2 ^ (j + 3) * (3 ^ s * 2 ^ m) = 2 ^ (j + 3) * (3 ^ s * (2 ^ (m - k) * 2 ^ k)) := by rw [hmk]
        _ = (2 ^ (j + 3) * 2 ^ (m - k) * 3 ^ s) * 2 ^ k := by ring
    rw [hlhs, hrhs] at hmul_le
    have hcancel := Nat.le_of_mul_le_mul_right hmul_le (by positivity : 0 < 2 ^ k)
    rw [Nat.mul_comm (3 ^ s)]
    exact Nat.le_trans hcancel (Nat.le_add_right _ _)
  have hS1 := hfib_S (S₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hS2 := hfib_S (S₀ + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hS3 := hfib_S (S₀ + 3) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hp1 : (16 * 2 ^ (S₀ + 1)) / 3 ^ s ≤ 16 * 2 ^ (m - k) := by simpa using hpow_S 1 (by decide)
  have hp2 : (16 * 2 ^ (S₀ + 2)) / 3 ^ s ≤ 32 * 2 ^ (m - k) := by simpa using hpow_S 2 (by decide)
  have hp3 : (16 * 2 ^ (S₀ + 3)) / 3 ^ s ≤ 64 * 2 ^ (m - k) := by simpa using hpow_S 3 (by decide)
  have hIcc3 : Finset.Icc (S₀ + 1) (S₀ + 3) = {S₀ + 1, S₀ + 2, S₀ + 3} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hbi_le : F_tot.card ≤
      ((F_S (S₀ + 1)).filter (fun u => Nat.iterate syrOddStep s u = y)).card +
      ((F_S (S₀ + 2)).filter (fun u => Nat.iterate syrOddStep s u = y)).card +
      ((F_S (S₀ + 3)).filter (fun u => Nat.iterate syrOddStep s u = y)).card := by
    have h1 := (Finset.card_le_card hpart_tot).trans Finset.card_biUnion_le
    rw [hIcc3] at h1
    have hsum_3 : ∑ S_val ∈ ({S₀ + 1, S₀ + 2, S₀ + 3} : Finset ℕ),
        ((F_S S_val).filter (fun u => Nat.iterate syrOddStep s u = y)).card =
        ((F_S (S₀ + 1)).filter (fun u => Nat.iterate syrOddStep s u = y)).card +
        ((F_S (S₀ + 2)).filter (fun u => Nat.iterate syrOddStep s u = y)).card +
        ((F_S (S₀ + 3)).filter (fun u => Nat.iterate syrOddStep s u = y)).card := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      ring
    linarith [h1, hsum_3]
  have hpow2_mk : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow _ _ (by decide)
  change F_tot.card ≤ 115 * 2 ^ (m - k)
  linarith [hbi_le, hS1, hS2, hS3, hp1, hp2, hp3, hpow2_mk]

end PostTaoBridge.WindowedSuffixCheckpoint

/- APAF Bioinformatics | WindowedSuffixCheckpoint.lean | Approved | 2026-12-06 -/
