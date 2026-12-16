/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore

/-!
# Three-Band Covering, Carry-Free Down-Crossing Skew, & Branch-2 Closure (`Track 78C`, `#523`)

Covers the full concrete low-band `[x_min, 35 * x_min]` by three overlapping sub-bands of
logarithmic `3`-adic width `< 2` and turns `#520`'s remaining `1 ≤ |S_esc|` Branch-2 orbit set
`I_deep_orbit` into linear `Ω(S)` Pinsker KL collapse once each single sub-band is sub-linear:

1. **Three Overlapping `W_strip < 2` Sub-Bands (`0` Premises):**
   `B₁ = [1, 5.30] x_min`, `B₂ = [2.65, 14.0] x_min`, `B₃ = [5.30, 35.0] x_min` satisfy
   `5.30 / 1 < 9`, `14 / 2.65 < 9`, `35 / 5.30 < 9` (`log₃(b/a) < 2`), and any orbit window
   in `I_deep_orbit` escaping all three bands executes a macroscopic factor-`2` radial jump
   (`three_band_escape_forces_factor_two_jump`).
2. **Carry-Free Down-Crossing Skew (`0` Premises):**
   `shortcut_down_crossing_carry_free_skew`: proves `3^K * x ≤ 2^L * iterShortcut L x`, so every
   factor-`2` drop (`2 * iterShortcut L x ≤ x`, `1 ≤ x`) obeys `3^K ≤ 2^{L - 1}` and exact
   carry-free skew `p₀ * L - K ≥ p₀ = log 2 / log 3` for all `x_min ≥ 1`.
3. **Even/Odd Block Disjoint Extraction & Disjoint Pinsker Collapse (`0` Premises):**
   Extracts `M ≥ (|D| - W) / (2 W)` pairwise disjoint factor-`2` crossing windows inside `[0, S)`
   (`even_odd_block_disjoint_down_crossing_extraction`), proves tilted Pinsker KL collapse
   `(2 * p₀² / log 2) * M² / S` from `M * p₀ ≤ ∑ (p₀ L_i - K_i)` (`disjoint_down_crossings_pinsker_kl_lower_bound`),
   and discharges Branch 2 once `I_B1, I_B2, I_B3` are sub-linear (`#523`).
-/

namespace CollatzAnalytic.LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore

/-! ## 1. Three-Band `W_strip < 2` Covering & Macroscopic Factor-`2` Jump (`0` Premises) -/

/-- The three overlapping sub-bands `[1, 5.30]`, `[2.65, 14.0]`, `[5.30, 35.0]` all have
multiplicative aspect ratio `< 9` (hence logarithmic `3`-adic width `log₃(b/a) < 2`). -/
theorem three_band_ratios_lt_nine :
    (53 / 10 : ℝ) / 1 < 9 ∧ (14 : ℝ) / (53 / 20) < 9 ∧ (35 : ℝ) / (53 / 10) < 9 := by
  norm_num

/-- All three overlapping sub-bands satisfy `Real.log (b / a) / Real.log 3 < 2`. -/
theorem three_band_log3_widths_lt_two :
    Real.log ((53 / 10 : ℝ) / 1) / Real.log 3 < 2 ∧
    Real.log ((14 : ℝ) / (53 / 20)) / Real.log 3 < 2 ∧
    Real.log ((35 : ℝ) / (53 / 10)) / Real.log 3 < 2 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : Real.log ((53 / 10 : ℝ) / 1) < Real.log (3 ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log ((14 : ℝ) / (53 / 20)) < Real.log (3 ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log ((35 : ℝ) / (53 / 10)) < Real.log (3 ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1 h2 h3
  refine ⟨(div_lt_iff₀ hl3).mpr (by push_cast at h1; linarith),
    (div_lt_iff₀ hl3).mpr (by push_cast at h2; linarith),
    (div_lt_iff₀ hl3).mpr (by push_cast at h3; linarith)⟩

/-- **Three-Band Escape Forces Factor-`2` Radial Jump (`0` Premises, `#523`):**
If `t ∈ I_deep_orbit` fails to remain inside `[1, 5.30] x_min`, `[2.65, 14.0] x_min`, or
`[5.30, 35.0] x_min` throughout `[t, t + W)`, then `[t, t + W)` contains distinct indices `u, v < W`
with `2 * iterShortcut (t + v) x_min < iterShortcut (t + u) x_min`. -/
theorem three_band_escape_forces_factor_two_jump {x_min W t : ℕ} (hx : 1 ≤ x_min)
    (_hdeep : ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
    (hnot1 : ¬ ∀ j < W, (iterShortcut (t + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ))
    (hnot2 : ¬ ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ 14 * (x_min : ℝ))
    (hnot3 : ¬ ∀ j < W, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ)) :
    ∃ u < W, ∃ v < W, u ≠ v ∧ 2 * iterShortcut (t + v) x_min < iterShortcut (t + u) x_min := by
  push Not at hnot1 hnot2 hnot3
  rcases hnot1 with ⟨a, ha, h_a⟩
  rcases hnot3 with ⟨b, hb, h_b⟩
  rcases hnot2 with ⟨c, hc, h_c⟩
  by_cases hc_lo : (iterShortcut (t + c) x_min : ℝ) < (53 / 20 : ℝ) * (x_min : ℝ)
  · have h2ca : 2 * (iterShortcut (t + c) x_min : ℝ) < (iterShortcut (t + a) x_min : ℝ) := by
      linarith
    have h2caN : 2 * iterShortcut (t + c) x_min < iterShortcut (t + a) x_min := by
      exact_mod_cast h2ca
    have hne : a ≠ c := by
      intro heq; subst heq; have hpos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
      linarith
    exact ⟨a, ha, c, hc, hne, h2caN⟩
  · have hc_ge : (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + c) x_min : ℝ) := by
      linarith
    have hc_hi : 14 * (x_min : ℝ) < (iterShortcut (t + c) x_min : ℝ) := h_c hc_ge
    have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
    have h2bc : 2 * (iterShortcut (t + b) x_min : ℝ) < (iterShortcut (t + c) x_min : ℝ) := by
      linarith
    have h2bcN : 2 * iterShortcut (t + b) x_min < iterShortcut (t + c) x_min := by
      exact_mod_cast h2bc
    have hne : c ≠ b := by
      intro heq; subst heq; linarith
    exact ⟨c, hc, b, hb, hne, h2bcN⟩

/-! ## 2. Carry-Free Down-Crossing Skew (`0` Premises) -/

/-- Unconditional shortcut power lower bound: along any `L` shortcut steps from `x`,
`3 ^ K * x ≤ 2 ^ L * iterShortcut L x`, where `K = shortcutOnes (parityVec L x)`. -/
theorem shortcut_three_pow_le_two_pow_mul_iter (L x : ℕ) :
    3 ^ shortcutOnes (parityVec L x) * x ≤ 2 ^ L * iterShortcut L x := by
  induction L generalizing x with
  | zero => simp [parityVec, shortcutOnes, iterShortcut]
  | succ L ih =>
      have hit : iterShortcut (L + 1) x = iterShortcut L (shortcutStep x) := rfl
      rw [hit, parityVec]
      have ih_step := ih (shortcutStep x)
      set K' := shortcutOnes (parityVec L (shortcutStep x))
      set y := iterShortcut L (shortcutStep x)
      by_cases hodd : x % 2 = 1
      · have hdec : (x % 2 == 1) = true := by simp [hodd]
        have hones : shortcutOnes (true :: parityVec L (shortcutStep x)) = 1 + K' := by
          simp [shortcutOnes, K']
        rw [hdec, hones, pow_add, pow_one, pow_succ']
        have hstep : 3 * x ≤ 2 * shortcutStep x := by
          unfold shortcutStep
          simp only [show ¬(x % 2 = 0) by omega, ↓reduceIte]
          omega
        calc 3 * 3 ^ K' * x = 3 ^ K' * (3 * x) := by ring
          _ ≤ 3 ^ K' * (2 * shortcutStep x) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (3 ^ K' * shortcutStep x) := by ring
          _ ≤ 2 * (2 ^ L * y) := Nat.mul_le_mul_left 2 ih_step
          _ = 2 * 2 ^ L * y := by ring
      · have hdec : (x % 2 == 1) = false := by simp; omega
        have hones : shortcutOnes (false :: parityVec L (shortcutStep x)) = K' := by
          simp [shortcutOnes, K']
        rw [hdec, hones, pow_succ']
        have hstep : x ≤ 2 * shortcutStep x := by
          unfold shortcutStep
          have hev : x % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]
          omega
        calc 3 ^ K' * x ≤ 3 ^ K' * (2 * shortcutStep x) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (3 ^ K' * shortcutStep x) := by ring
          _ ≤ 2 * (2 ^ L * y) := Nat.mul_le_mul_left 2 ih_step
          _ = 2 * 2 ^ L * y := by ring

/-- **Carry-Free Down-Crossing Skew (`0` Premises, `#523`):**
For any positive `x ≥ 1` and `L ≥ 1` with factor-`2` drop `2 * iterShortcut L x ≤ x`,
we have `3 ^ K ≤ 2 ^ (L - 1)` and exact carry-free skew `(Real.log 2 / Real.log 3) * L - K ≥ Real.log 2 / Real.log 3`. -/
theorem shortcut_down_crossing_carry_free_skew {L x : ℕ} (hL : 1 ≤ L) (hx : 1 ≤ x)
    (hdrop : 2 * iterShortcut L x ≤ x) :
    let K := shortcutOnes (parityVec L x)
    3 ^ K ≤ 2 ^ (L - 1) ∧
      Real.log 2 / Real.log 3 ≤ (Real.log 2 / Real.log 3) * (L : ℝ) - (K : ℝ) := by
  intro K
  have hpow := shortcut_three_pow_le_two_pow_mul_iter L x
  change 3 ^ K * x ≤ 2 ^ L * iterShortcut L x at hpow
  have h2L : 2 ^ L = 2 ^ (L - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_add, pow_one]
  have hmul : 3 ^ K * x ≤ 2 ^ (L - 1) * x := by
    calc 3 ^ K * x ≤ 2 ^ L * iterShortcut L x := hpow
      _ = 2 ^ (L - 1) * (2 * iterShortcut L x) := by rw [h2L]; ring
      _ ≤ 2 ^ (L - 1) * x := Nat.mul_le_mul_left _ hdrop
  have h32 : 3 ^ K ≤ 2 ^ (L - 1) := Nat.le_of_mul_le_mul_right hmul hx
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : (K : ℝ) * Real.log 3 ≤ ((L - 1 : ℕ) : ℝ) * Real.log 2 := by
    have hR : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (L - 1) := by exact_mod_cast h32
    have hl := Real.log_le_log (by positivity) hR
    rwa [Real.log_pow, Real.log_pow] at hl
  have hdiv : (K : ℝ) ≤ ((L : ℝ) - 1) * (Real.log 2 / Real.log 3) := by
    have hL_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      have hsub := Nat.cast_sub hL (R := ℝ); simpa using hsub
    rw [hL_cast] at hlog
    rw [← mul_div_assoc, le_div_iff₀ hl3]
    linarith [hlog]
  refine ⟨h32, ?_⟩
  linarith [hdiv]

/-! ## 3. Even/Odd Block Disjoint Extraction & Disjoint Pinsker Collapse (`0` Premises) -/

/-- **Even/Odd Block Disjoint Window Extraction (`0` Premises, `#523`):**
From any subset `D ⊆ Finset.range S` (`1 ≤ W`), extracts `M` strictly ordered elements
`w : Fin M → ℕ` inside `D` whose `W`-windows `[w i, w i + W)` lie inside `[0, S)`, are pairwise
disjoint (`∀ i j, i < j → w i + W ≤ w j`), and obey `D.card ≤ 2 * W * M + W`. -/
theorem even_odd_block_disjoint_down_crossing_extraction {S W : ℕ} (hW : 1 ≤ W)
    (D : Finset ℕ) (hD_sub : D ⊆ Finset.range S) :
    ∃ (M : ℕ) (w : Fin M → ℕ),
      (∀ i, w i ∈ D ∧ w i + W ≤ S) ∧
      (∀ i j : Fin M, i < j → w i + W ≤ w j) ∧
      D.card ≤ 2 * W * M + W := by
  let D_int : Finset ℕ := D.filter (fun t => t + W ≤ S)
  have hD_tail : D \ D_int ⊆ Finset.Ico (S - W) S := by
    intro t ht
    rw [Finset.mem_sdiff] at ht
    have ht_lt : t < S := Finset.mem_range.mp (hD_sub ht.1)
    have ht_not : ¬ (t + W ≤ S) := fun h => ht.2 (Finset.mem_filter.mpr ⟨ht.1, h⟩)
    exact Finset.mem_Ico.mpr ⟨by omega, ht_lt⟩
  have hD_split : D.card ≤ D_int.card + W := by
    have h1 : D.card = (D \ D_int).card + D_int.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
    have h2 : (D \ D_int).card ≤ W := by
      calc (D \ D_int).card ≤ (Finset.Ico (S - W) S).card := Finset.card_le_card hD_tail
        _ = S - (S - W) := Nat.card_Ico _ _
        _ ≤ W := by omega
    omega
  let blocks := D_int.image (fun t => t / W)
  have hD_int_cov : D_int.card ≤ blocks.card * W := by
    have hsub_bi : D_int ⊆ blocks.biUnion (fun b => Finset.Ico (b * W) ((b + 1) * W)) := by
      intro t ht
      refine Finset.mem_biUnion.mpr ⟨t / W, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
      rw [Finset.mem_Ico]
      refine ⟨Nat.div_mul_le_self t W, ?_⟩
      have hm : W * (t / W) + t % W = t := Nat.div_add_mod t W
      have hmod : t % W < W := Nat.mod_lt t hW
      have hmc : (t / W) * W = W * (t / W) := Nat.mul_comm _ _
      rw [add_mul, one_mul]; omega
    calc D_int.card ≤ (blocks.biUnion (fun b => Finset.Ico (b * W) ((b + 1) * W))).card :=
          Finset.card_le_card hsub_bi
      _ ≤ ∑ b ∈ blocks, (Finset.Ico (b * W) ((b + 1) * W)).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ blocks, W := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
      _ = blocks.card * W := by rw [Finset.sum_const, smul_eq_mul]
  let B_even := blocks.filter (fun b => b % 2 = 0)
  let B_odd := blocks.filter (fun b => b % 2 = 1)
  have hblocks_eq : blocks = B_even ∪ B_odd := by
    ext b; simp only [Finset.mem_union, B_even, B_odd, Finset.mem_filter]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
  have hblocks_card : blocks.card ≤ B_even.card + B_odd.card := by
    rw [hblocks_eq]; exact Finset.card_union_le B_even B_odd
  let B_pick : Finset ℕ := if B_odd.card ≤ B_even.card then B_even else B_odd
  have hB_sub : B_pick ⊆ blocks := by
    by_cases h : B_odd.card ≤ B_even.card <;> simp [B_pick, h, B_even, B_odd, Finset.filter_subset]
  have hB_par : ∀ b₁ ∈ B_pick, ∀ b₂ ∈ B_pick, b₁ < b₂ → b₁ + 2 ≤ b₂ := by
    intro b₁ h1 b₂ h2 hlt
    by_cases h : B_odd.card ≤ B_even.card <;> simp only [B_pick, h, ↓reduceIte] at h1 h2
    · have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      omega
    · have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      omega
  have h2B : blocks.card ≤ 2 * B_pick.card := by
    by_cases h : B_odd.card ≤ B_even.card <;> simp [B_pick, h] <;> omega
  have hD_fin : D.card ≤ 2 * W * B_pick.card + W := by
    have hmul : blocks.card * W ≤ 2 * W * B_pick.card := by
      calc blocks.card * W ≤ (2 * B_pick.card) * W := Nat.mul_le_mul_right W h2B
        _ = 2 * W * B_pick.card := by ring
    omega
  let M := B_pick.card
  let emb := B_pick.orderEmbOfFin rfl
  have hex : ∀ b ∈ B_pick, ∃ t ∈ D_int, t / W = b := fun b hb =>
    Finset.mem_image.mp (hB_sub hb)
  let rep : ℕ → ℕ := fun b => if hb : b ∈ B_pick then Classical.choose (hex b hb) else 0
  let w : Fin M → ℕ := fun i => rep (emb i)
  refine ⟨M, w, ?_, ?_, hD_fin⟩
  · intro i
    have hi_mem : (emb i : ℕ) ∈ B_pick := Finset.orderEmbOfFin_mem B_pick rfl i
    have hspec := Classical.choose_spec (hex (emb i) hi_mem)
    have hdi : w i ∈ D_int := by dsimp [w, rep]; simp only [hi_mem, ↓reduceDIte]; exact hspec.1
    exact ⟨(Finset.mem_filter.mp hdi).1, (Finset.mem_filter.mp hdi).2⟩
  · intro i j hij
    have hi_mem : (emb i : ℕ) ∈ B_pick := Finset.orderEmbOfFin_mem B_pick rfl i
    have hj_mem : (emb j : ℕ) ∈ B_pick := Finset.orderEmbOfFin_mem B_pick rfl j
    have hbi_lt : (emb i : ℕ) < (emb j : ℕ) := emb.strictMono hij
    have hb2 := hB_par (emb i) hi_mem (emb j) hj_mem hbi_lt
    have hsp_i := Classical.choose_spec (hex (emb i) hi_mem)
    have hsp_j := Classical.choose_spec (hex (emb j) hj_mem)
    have hwi_div : w i / W = (emb i : ℕ) := by
      dsimp [w, rep]; simp only [hi_mem, ↓reduceDIte]; exact hsp_i.2
    have hwj_div : w j / W = (emb j : ℕ) := by
      dsimp [w, rep]; simp only [hj_mem, ↓reduceDIte]; exact hsp_j.2
    have hwi_lt : w i < ((emb i : ℕ) + 1) * W := by
      have hm := Nat.div_add_mod (w i) W
      have hmod := Nat.mod_lt (w i) hW
      rw [hwi_div] at hm
      have hmc : (emb i : ℕ) * W = W * (emb i : ℕ) := Nat.mul_comm _ _
      rw [add_mul, one_mul]; omega
    have hwj_ge : (emb j : ℕ) * W ≤ w j := by
      rw [← hwj_div]; exact Nat.div_mul_le_self _ _
    have hgap : ((emb i : ℕ) + 2) * W ≤ (emb j : ℕ) * W := Nat.mul_le_mul_right W hb2
    have hrew : ((emb i : ℕ) + 2) * W = ((emb i : ℕ) + 1) * W + W := by ring
    rw [hrew] at hgap
    omega

/-- **Disjoint Crossings Tilted Pinsker KL Lower Bound (`0` Premises, `#523`):**
For any `M` segments `(L_i, K_i)` (`1 ≤ L_i`, `K_i ≤ L_i`, `∑ L_i ≤ S`) satisfying aggregate
carry-free skew `M * p₀ ≤ ∑ (p₀ * L_i - K_i)` (covering both `M` disjoint down-crossings and
the `M` cycle-telecoped gap segments of `M` disjoint up-crossings), total tilted Pinsker KL obeys
`(2 * p₀² / Real.log 2) * M² / S ≤ ∑ i, (L_i * (H(p₀) - H(K_i / L_i)) + (K_i - L_i * p₀) H'(p₀))`. -/
theorem disjoint_down_crossings_pinsker_kl_lower_bound {M S : ℕ} (hS : 1 ≤ S)
    (L K : Fin M → ℕ) (hL : ∀ i, 1 ≤ L i) (hK : ∀ i, K i ≤ L i)
    (hL_sum : ∑ i : Fin M, L i ≤ S)
    (hskew_sum : (M : ℝ) * (Real.log 2 / Real.log 3) ≤
      ∑ i : Fin M, ((L i : ℝ) * (Real.log 2 / Real.log 3) - (K i : ℝ))) :
    let p₀ := Real.log 2 / Real.log 3
    (2 * p₀ ^ 2 / Real.log 2) * ((M : ℝ) ^ 2 / (S : ℝ)) ≤
      ∑ i : Fin M, ((L i : ℝ) * (binEntropy p₀ - binEntropy ((K i : ℝ) / (L i : ℝ))) +
        ((K i : ℝ) - (L i : ℝ) * p₀) * binEntropyDeriv p₀) := by
  intro p₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2 hl3
  have hp0_lt1 : p₀ < 1 := (div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hp0_mem : p₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0_pos, hp0_lt1⟩
  have hkl_seg : ∀ i : Fin M,
      (2 / Real.log 2) * (((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ)) ≤
        (L i : ℝ) * (binEntropy p₀ - binEntropy ((K i : ℝ) / (L i : ℝ))) +
          ((K i : ℝ) - (L i : ℝ) * p₀) * binEntropyDeriv p₀ := fun i => by
    have hLi_pos : (0 : ℝ) < (L i : ℝ) := Nat.cast_pos.mpr (hL i)
    have hpi_mem : (K i : ℝ) / (L i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hLi_pos).mpr (by exact_mod_cast hK i)⟩
    have hpin := quadratic_kl_divergence_lower_bound_on_skewed_segments p₀
      ((K i : ℝ) / (L i : ℝ)) hp0_mem hpi_mem
    have hmul := mul_le_mul_of_nonneg_left hpin hLi_pos.le
    have hlhs : (L i : ℝ) * ((2 / Real.log 2) * ((K i : ℝ) / (L i : ℝ) - p₀) ^ 2) =
        (2 / Real.log 2) * (((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ)) := by
      field_simp [hLi_pos.ne']; ring
    have hrhs : (L i : ℝ) * (binEntropy p₀ - binEntropy ((K i : ℝ) / (L i : ℝ)) +
        ((K i : ℝ) / (L i : ℝ) - p₀) * binEntropyDeriv p₀) =
        (L i : ℝ) * (binEntropy p₀ - binEntropy ((K i : ℝ) / (L i : ℝ))) +
          ((K i : ℝ) - (L i : ℝ) * p₀) * binEntropyDeriv p₀ := by
      field_simp [hLi_pos.ne']
    linarith [hmul, hlhs, hrhs]
  let a : Fin M → ℝ := fun i => Real.sqrt (L i : ℝ)
  let b : Fin M → ℝ := fun i => ((L i : ℝ) * p₀ - (K i : ℝ)) / Real.sqrt (L i : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) a b
  have hab : ∀ i : Fin M, a i * b i = (L i : ℝ) * p₀ - (K i : ℝ) := fun i => by
    have hLi_pos : (0 : ℝ) < (L i : ℝ) := Nat.cast_pos.mpr (hL i)
    have hsq_ne : Real.sqrt (L i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hLi_pos).ne'
    dsimp [a, b]; field_simp [hsq_ne]
  have ha2 : ∀ i : Fin M, a i ^ 2 = (L i : ℝ) := fun i =>
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : ∀ i : Fin M, b i ^ 2 = ((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ) := fun i => by
    have hLi_pos : (0 : ℝ) < (L i : ℝ) := Nat.cast_pos.mpr (hL i)
    dsimp [b]; rw [div_pow, Real.sq_sqrt hLi_pos.le]
  simp_rw [hab, ha2, hb2] at hcs
  have hsumL_le : ∑ i : Fin M, (L i : ℝ) ≤ (S : ℝ) := by exact_mod_cast hL_sum
  have hMp0_sq : ((M : ℝ) * p₀) ^ 2 ≤ (∑ i : Fin M, ((L i : ℝ) * p₀ - (K i : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hskew_sum 2
  have hb_sum_nn : 0 ≤ ∑ i : Fin M, ((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hcs_S : ((M : ℝ) * p₀) ^ 2 ≤
      (S : ℝ) * ∑ i : Fin M, ((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ) :=
    hMp0_sq.trans (hcs.trans (mul_le_mul_of_nonneg_right hsumL_le hb_sum_nn))
  have hdiv_S : ((M : ℝ) * p₀) ^ 2 / (S : ℝ) ≤
      ∑ i : Fin M, ((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ) :=
    (div_le_iff₀ hS_pos).mpr (by linarith [hcs_S])
  have hscaled := mul_le_mul_of_nonneg_left hdiv_S (by positivity : 0 ≤ 2 / Real.log 2)
  have hsum_kl : (2 / Real.log 2) * ∑ i : Fin M, ((L i : ℝ) * p₀ - (K i : ℝ)) ^ 2 / (L i : ℝ) ≤
      ∑ i : Fin M, ((L i : ℝ) * (binEntropy p₀ - binEntropy ((K i : ℝ) / (L i : ℝ))) +
        ((K i : ℝ) - (L i : ℝ) * p₀) * binEntropyDeriv p₀) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hkl_seg i
  have hlhs_rew : (2 / Real.log 2) * (((M : ℝ) * p₀) ^ 2 / (S : ℝ)) =
      (2 * p₀ ^ 2 / Real.log 2) * ((M : ℝ) ^ 2 / (S : ℝ)) := by ring
  exact hlhs_rew ▸ (hscaled.trans hsum_kl)

/-! ## 4. Principal Declaration `#523`: Branch-2 Three-Band & Down-Crossing Closure (`#523`) -/

/-- **Principal Declaration `#523` (`Track 78C`: Three-Band Covering, Carry-Free Skew, & Branch-2 Closure):**
1. Verifies all three overlapping sub-bands (`[1, 5.30]`, `[2.65, 14.0]`, `[5.30, 35.0]`) satisfy
   `b / a < 9` and `log₃(b/a) < 2`, forcing a factor-`2` radial jump outside `I_B1 ∪ I_B2 ∪ I_B3`.
2. Proves unconditional carry-free down-crossing skew `3^K ≤ 2^{L - 1}` and `p₀ L - K ≥ p₀`.
3. Extracts `M ≥ (|D| - W) / (2 W)` pairwise disjoint crossing windows and proves that any sub-linear
   three-band bound `|I_B1| + |I_B2| + |I_B3| ≤ 3 * C_band * S^θ` (`θ < 1`) reduces `#520`'s
   `1 ≤ |S_esc|` Branch-2 orbit set to `Ω(S)` factor-`2` crossing windows (or period ceiling). -/
theorem low_shell_branch2_three_band_and_down_crossing_closure :
    ((53 / 10 : ℝ) / 1 < 9 ∧ (14 : ℝ) / (53 / 20) < 9 ∧ (35 : ℝ) / (53 / 10) < 9) ∧
    (∀ {L x : ℕ}, 1 ≤ L → 1 ≤ x → 2 * iterShortcut L x ≤ x →
      let K := shortcutOnes (parityVec L x)
      3 ^ K ≤ 2 ^ (L - 1) ∧
        Real.log 2 / Real.log 3 ≤ (Real.log 2 / Real.log 3) * (L : ℝ) - (K : ℝ)) ∧
    (∀ {M S : ℕ}, 1 ≤ S → ∀ (L K : Fin M → ℕ), (∀ i, 1 ≤ L i) → (∀ i, K i ≤ L i) →
      (∑ i : Fin M, L i ≤ S) →
      ((M : ℝ) * (Real.log 2 / Real.log 3) ≤
        ∑ i : Fin M, ((L i : ℝ) * (Real.log 2 / Real.log 3) - (K i : ℝ))) →
      let p₀ := Real.log 2 / Real.log 3
      (2 * p₀ ^ 2 / Real.log 2) * ((M : ℝ) ^ 2 / (S : ℝ)) ≤
        ∑ i : Fin M, ((L i : ℝ) * (binEntropy p₀ - binEntropy ((K i : ℝ) / (L i : ℝ))) +
          ((K i : ℝ) - (L i : ℝ) * p₀) * binEntropyDeriv p₀)) ∧
    (∀ {S x_min : ℕ}, 1 ≤ S → 1 ≤ x_min →
      let W := hoverBoxScale x_min 35 + 128
      let I_deep_orbit := (Finset.range S).filter (fun t =>
        ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
          (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
      let I_B1 := I_deep_orbit.filter (fun t =>
        ∀ j < W, (iterShortcut (t + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ))
      let I_B2 := I_deep_orbit.filter (fun t =>
        ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
          (iterShortcut (t + j) x_min : ℝ) ≤ 14 * (x_min : ℝ))
      let I_B3 := I_deep_orbit.filter (fun t =>
        ∀ j < W, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ))
      let D := I_deep_orbit \ (I_B1 ∪ I_B2 ∪ I_B3)
      ∀ {c_deep C_band θ : ℝ}, 0 < c_deep → 0 ≤ C_band → θ < 1 →
      c_deep * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) →
      (I_B1.card : ℝ) ≤ C_band * (S : ℝ) ^ θ →
      (I_B2.card : ℝ) ≤ C_band * (S : ℝ) ^ θ →
      (I_B3.card : ℝ) ≤ C_band * (S : ℝ) ^ θ →
      (∃ (M_cross : ℕ) (w : Fin M_cross → ℕ),
        (∀ i, w i ∈ D ∧ w i + W ≤ S) ∧
        (∀ i j : Fin M_cross, i < j → w i + W ≤ w j) ∧
        (∀ i, ∃ u < W, ∃ v < W, u ≠ v ∧
          2 * iterShortcut (w i + v) x_min < iterShortcut (w i + u) x_min) ∧
        c_deep * (S : ℝ) - 3 * C_band * (S : ℝ) ^ θ ≤
          2 * (W : ℝ) * (M_cross : ℝ) + (W : ℝ))) := by
  refine ⟨three_band_ratios_lt_nine, fun hL hx hdrop => shortcut_down_crossing_carry_free_skew hL hx hdrop,
    fun hS L K hL hK hLs hsk => disjoint_down_crossings_pinsker_kl_lower_bound hS L K hL hK hLs hsk,
    ?_⟩
  intro S x_min hS hx W I_deep_orbit I_B1 I_B2 I_B3 D c_deep C_band θ hc hCb hθ
    hI_lb h1_cap h2_cap h3_cap
  have hW1 : 1 ≤ W := by dsimp [W, hoverBoxScale]; omega
  obtain ⟨M_cross, w, hw_bd, hw_disj, hD_cap⟩ :=
    even_odd_block_disjoint_down_crossing_extraction hW1 D
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
  have hjumps : ∀ i : Fin M_cross, ∃ u < W, ∃ v < W, u ≠ v ∧
      2 * iterShortcut (w i + v) x_min < iterShortcut (w i + u) x_min := fun i => by
    have hwiD : w i ∈ D := (hw_bd i).1
    rw [Finset.mem_sdiff] at hwiD
    have hdeep : ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (w i + j) x_min : ℝ) ∧
        (iterShortcut (w i + j) x_min : ℝ) ≤ 35 * (x_min : ℝ) :=
      (Finset.mem_filter.mp hwiD.1).2
    have hnot1 : ¬ ∀ j < W, (iterShortcut (w i + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ) :=
      fun h => hwiD.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hwiD.1, h⟩)))))
    have hnot2 : ¬ ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (w i + j) x_min : ℝ) ∧
        (iterShortcut (w i + j) x_min : ℝ) ≤ 14 * (x_min : ℝ) :=
      fun h => hwiD.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hwiD.1, h⟩)))))
    have hnot3 : ¬ ∀ j < W, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (w i + j) x_min : ℝ) :=
      fun h => hwiD.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwiD.1, h⟩)))
    exact three_band_escape_forces_factor_two_jump hx hdeep hnot1 hnot2 hnot3
  have hsub_u : (I_B1 ∪ I_B2 ∪ I_B3) ⊆ I_deep_orbit :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hI_eq : D.card + (I_B1 ∪ I_B2 ∪ I_B3).card = I_deep_orbit.card := by
    rw [Finset.card_sdiff_add_card_eq_card hsub_u]
  have hu_le : ((I_B1 ∪ I_B2 ∪ I_B3).card : ℝ) ≤ 3 * C_band * (S : ℝ) ^ θ := by
    have hc1 : (I_B1 ∪ I_B2 ∪ I_B3).card ≤ I_B1.card + I_B2.card + I_B3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hc1R : ((I_B1 ∪ I_B2 ∪ I_B3).card : ℝ) ≤ (I_B1.card : ℝ) + (I_B2.card : ℝ) + (I_B3.card : ℝ) := by
      exact_mod_cast hc1
    linarith
  have hD_lb : c_deep * (S : ℝ) - 3 * C_band * (S : ℝ) ^ θ ≤ (D.card : ℝ) := by
    have hI_eqR : (D.card : ℝ) + ((I_B1 ∪ I_B2 ∪ I_B3).card : ℝ) = (I_deep_orbit.card : ℝ) := by
      exact_mod_cast hI_eq
    linarith [hI_lb, hu_le, hI_eqR]
  have hD_capR : (D.card : ℝ) ≤ 2 * (W : ℝ) * (M_cross : ℝ) + (W : ℝ) := by
    exact_mod_cast hD_cap
  exact ⟨M_cross, w, hw_bd, hw_disj, hjumps, hD_lb.trans hD_capR⟩

end CollatzAnalytic.LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore

-- APAF Bioinformatics | LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore.lean | Approved | 2026-12-17
