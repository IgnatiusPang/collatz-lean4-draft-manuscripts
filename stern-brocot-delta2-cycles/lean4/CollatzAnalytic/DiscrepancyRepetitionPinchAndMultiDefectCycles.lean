/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BidirectionalCrtViseCore
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.DiophantineCycleCore
import CollatzAnalytic.Tier3AFrontierProblem

/-!
# Campaign 15 Track 15A-2: Discrepancy-Repetition Pinch & `k = o(√S)` Multi-Defect Cycles

Bypasses the `DE-0039` boundary-swap `3`-adic valuation barrier for separated `k ≥ 2` Christoffel
defects by coupling prefix discrepancy directly to the bidirectional `{2, 3}`-smooth subword
collision vise (`BidirectionalSubwordCollisionVise`), with **zero** `2^S < 2 * 3^A` hypothesis:

1. **`cycle_discrepancy_exponential_spread_bound`:**
   Along any parity trajectory with `3^A ≤ 2^S` and `prefixWordDiscrepancy (parityVec S x_min) Δ`,
   suffix discrepancy telescoping yields `iterShortcut r x_min ≤ 3 ^ (2 * Δ) * (x_min + S)` for all
   `r ≤ S` (and for all `t : ℕ` on a periodic cycle).
2. **`universal_discrepancy_repeated_subword_pinch`:**
   On any minimum-shifted primitive non-trivial positive cycle (`3 ≤ x_min`) with discrepancy `Δ`,
   any repeated cyclic subword `cyclicSubword w s₁ n = cyclicSubword w s₂ n` (`s₁ ≠ s₂ < S`) obeys
   `n ≤ 7 * Δ + 16 * Nat.log 2 S + 201`.
3. **`multi_defect_christoffel_sturmian_repeat_finiteness`:**
   Proves Sturmian mechanical factor complexity `≤ n + 1` via monotone jump-sum keys and combines
   double-counting clean-arc pigeonhole with Theorem 2 to prove
   `S < 14 * k ^ 2 + 32 * k * Nat.log 2 S + 420 * k` for every `k`-defect Christoffel cycle (`k ≥ 1`).
4. **`sublinear_complexity_bounded_discrepancy_cycle_exclusion`:**
   Forces maximal cyclic factor complexity `cyclicFactorComplexity w n = S` for all
   `n > 7 * Δ + 16 * Nat.log 2 S + 201`, excluding all sublinear-complexity bounded-discrepancy cycles.
-/

namespace CollatzAnalytic.DiscrepancyRepetitionPinch

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.Tier3AFrontierProblem

/-! ## 1. Prefix Discrepancy & Unconditional `3^(2Δ) * (x_min + S)` Spread Bound -/

/-- Integer-scaled prefix discrepancy bound `|S * ones(w.take r) - r * ones(w)| ≤ Δ * S`. -/
def prefixWordDiscrepancy (w : List Bool) (Δ : ℕ) : Prop :=
  ∀ r ≤ w.length,
    |(w.length : ℤ) * (shortcutOnes (w.take r) : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ)| ≤
      (Δ : ℤ) * (w.length : ℤ)

/-- Modulo-`S` mechanical Sturmian bit of slope `A / S` and intercept `b`. -/
def mechModBit (A S b k : ℕ) : Bool :=
  decide (S ≤ (k * A + b) % S + A)

/-- Number of distinct cyclic factors of length `n` in `w`. -/
def cyclicFactorComplexity (w : List Bool) (n : ℕ) : ℕ :=
  ((Finset.range w.length).image (fun t => cyclicSubword w t n)).card

private lemma discPinch_parityVec_take :
    ∀ (r S x : ℕ), r ≤ S → (parityVec S x).take r = parityVec r x
  | 0, _, _, _ => by simp [parityVec]
  | r + 1, 0, _, hr => by omega
  | r + 1, S + 1, x, hr => by
      simp [parityVec, discPinch_parityVec_take r S (shortcutStep x) (by omega)]

private lemma discPinch_onesTotal_wordAt_eq_take (w : List Bool) {r : ℕ} (hr : r ≤ w.length) :
    onesTotal r (wordAt w) = shortcutOnes (w.take r) := by
  have hlen : (w.take r).length = r := List.length_take_of_le hr
  have hcongr : onesTotal r (wordAt w) = onesTotal (w.take r).length (wordAt (w.take r)) := by
    rw [hlen]
    refine onesTotal_congr fun k hk => ?_
    conv_lhs => rw [← List.take_append_drop r w]
    exact wordAt_append_lt (by rw [hlen]; exact hk)
  rw [hcongr, onesTotal_eq_shortcutOnes]

private lemma discPinch_onesAfter_add_onesTotal {r : ℕ} (f : ℕ → Bool) {k : ℕ} (hk : k < r) :
    onesTotal (k + 1) f + onesAfter r f k = onesTotal r f := by
  unfold onesTotal onesAfter
  have hpart : Finset.range r = Finset.range (k + 1) ∪ Finset.Ioo k r := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ioo k r) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ioo] at hi1 hi2; omega
  rw [hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma discPinch_three_pow_le_of_mul {S A m t B : ℕ}
    (hS : 1 ≤ S) (h32 : 3 ^ A ≤ 2 ^ S) (hm : S * m ≤ t * A + B * S) :
    3 ^ m ≤ 2 ^ t * 3 ^ B := by
  have hpow : (3 ^ m) ^ S ≤ (2 ^ t * 3 ^ B) ^ S := by
    calc (3 ^ m) ^ S = 3 ^ (S * m) := by rw [← pow_mul, mul_comm]
      _ ≤ 3 ^ (t * A + B * S) := Nat.pow_le_pow_right (by decide) hm
      _ = (3 ^ A) ^ t * (3 ^ B) ^ S := by rw [pow_add, mul_comm t A, pow_mul, pow_mul]
      _ ≤ (2 ^ S) ^ t * (3 ^ B) ^ S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h32 t)
      _ = (2 ^ t * 3 ^ B) ^ S := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm S t]
  exact (Nat.pow_le_pow_iff_left (by omega : S ≠ 0)).mp hpow

/-- **Principal Declaration 1 (`cycle_discrepancy_exponential_spread_bound`):**
For any `S, x_min, Δ` with `1 ≤ S`, `3 ^ shortcutOnes (parityVec S x_min) ≤ 2 ^ S`, and
`prefixWordDiscrepancy (parityVec S x_min) Δ`:
1. Every prefix iterate `r ≤ S` satisfies `iterShortcut r x_min ≤ 3 ^ (2 * Δ) * (x_min + S)`.
2. If `iterShortcut S x_min = x_min`, every `t : ℕ` satisfies
   `iterShortcut t x_min ≤ 3 ^ (2 * Δ) * (x_min + S)` (with zero `2^S < 2 * 3^A` assumption). -/
theorem cycle_discrepancy_exponential_spread_bound (S x_min Δ : ℕ)
    (hS : 1 ≤ S)
    (h32 : 3 ^ shortcutOnes (parityVec S x_min) ≤ 2 ^ S)
    (hdisc : prefixWordDiscrepancy (parityVec S x_min) Δ) :
    (∀ r ≤ S, iterShortcut r x_min ≤ 3 ^ (2 * Δ) * (x_min + S)) ∧
    (iterShortcut S x_min = x_min → ∀ t : ℕ, iterShortcut t x_min ≤ 3 ^ (2 * Δ) * (x_min + S)) := by
  set w := parityVec S x_min
  have hw_len : w.length = S := parityVec_length S x_min
  have hprefix : ∀ r ≤ S, iterShortcut r x_min ≤ 3 ^ (2 * Δ) * (x_min + S) := by
    intro r hr
    have hdioph := parityVec_shortcut_diophantine r x_min
    have htake : w.take r = parityVec r x_min := discPinch_parityVec_take r S x_min hr
    have hmr_eq : shortcutOnes (parityVec r x_min) = onesTotal r (wordAt w) := by
      rw [← htake, ← discPinch_onesTotal_wordAt_eq_take w (by rw [hw_len]; exact hr)]
    have hdr_eq : shortcutWordDrift (parityVec r x_min) = wordC r (wordAt w) := by
      have hlen_r : (parityVec r x_min).length = r := parityVec_length r x_min
      rw [← wordC_eq_shortcutWordDrift (parityVec r x_min), hlen_r]
      refine wordC_congr fun k hk => ?_
      rw [← htake]
      conv_rhs => rw [← List.take_append_drop r w]
      exact (wordAt_append_lt (by rw [htake, hlen_r]; exact hk)).symm
    have hmr_ub : S * onesTotal r (wordAt w) ≤ r * shortcutOnes w + Δ * S := by
      have hd := hdisc r (by rw [hw_len]; exact hr)
      rw [hw_len, htake, hmr_eq] at hd
      have hhi := (abs_le.mp hd).2
      omega
    have h3mr : 3 ^ onesTotal r (wordAt w) ≤ 2 ^ r * 3 ^ (2 * Δ) :=
      (discPinch_three_pow_le_of_mul hS h32 hmr_ub).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    have hwc_le : wordC r (wordAt w) ≤ r * (2 ^ r * 3 ^ (2 * Δ)) := by
      unfold wordC
      have hterm : ∀ k ∈ Finset.range r,
          (if wordAt w k then 3 ^ onesAfter r (wordAt w) k * 2 ^ k else 0) ≤ 2 ^ r * 3 ^ (2 * Δ) := by
        intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        split_ifs with hwk
        · have hoa_add := discPinch_onesAfter_add_onesTotal (wordAt w) hkr
          have hmk1_lb : (k + 1) * shortcutOnes w ≤ S * onesTotal (k + 1) (wordAt w) + Δ * S := by
            have hd := hdisc (k + 1) (by rw [hw_len]; omega)
            rw [hw_len, ← discPinch_onesTotal_wordAt_eq_take w (by rw [hw_len]; omega)] at hd
            have hlo := (abs_le.mp hd).1
            omega
          have hoa_ub : S * onesAfter r (wordAt w) k ≤ (r - (k + 1)) * shortcutOnes w + (2 * Δ) * S := by
            have hsub : (r - (k + 1)) * shortcutOnes w = r * shortcutOnes w - (k + 1) * shortcutOnes w :=
              Nat.sub_mul r (k + 1) (shortcutOnes w)
            have hleA : (k + 1) * shortcutOnes w ≤ r * shortcutOnes w :=
              Nat.mul_le_mul_right (shortcutOnes w) (by omega)
            have h2d : (2 * Δ) * S = Δ * S + Δ * S := by ring
            have hSmul : S * onesTotal r (wordAt w) =
                S * onesTotal (k + 1) (wordAt w) + S * onesAfter r (wordAt w) k := by
              rw [← hoa_add, mul_add]
            omega
          have h3oa := discPinch_three_pow_le_of_mul hS h32 hoa_ub
          calc 3 ^ onesAfter r (wordAt w) k * 2 ^ k
              ≤ (2 ^ (r - (k + 1)) * 3 ^ (2 * Δ)) * 2 ^ k := Nat.mul_le_mul_right _ h3oa
            _ = 2 ^ (r - (k + 1) + k) * 3 ^ (2 * Δ) := by rw [mul_right_comm, ← pow_add]
            _ ≤ 2 ^ r * 3 ^ (2 * Δ) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        · exact Nat.zero_le _
      calc (∑ k ∈ Finset.range r, if wordAt w k then 3 ^ onesAfter r (wordAt w) k * 2 ^ k else 0)
          ≤ ∑ _k ∈ Finset.range r, (2 ^ r * 3 ^ (2 * Δ)) := Finset.sum_le_sum hterm
        _ = r * (2 ^ r * 3 ^ (2 * Δ)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hmul2 : 2 ^ r * iterShortcut r x_min ≤ 2 ^ r * (3 ^ (2 * Δ) * (x_min + S)) := by
      rw [hdioph, hmr_eq, hdr_eq]
      calc 3 ^ onesTotal r (wordAt w) * x_min + wordC r (wordAt w)
          ≤ (2 ^ r * 3 ^ (2 * Δ)) * x_min + r * (2 ^ r * 3 ^ (2 * Δ)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h3mr) hwc_le
        _ ≤ (2 ^ r * 3 ^ (2 * Δ)) * x_min + S * (2 ^ r * 3 ^ (2 * Δ)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
        _ = 2 ^ r * (3 ^ (2 * Δ) * (x_min + S)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul2 (Nat.pow_pos (by decide))
  refine ⟨hprefix, fun hcyc t => ?_⟩
  rw [iterShortcut_periodic_mod hcyc t]
  exact hprefix (t % S) (Nat.mod_lt t hS).le

/-! ## 2. Universal Discrepancy-Repetition Subword Pinch (`n ≤ 7Δ + 16 log₂ S + 201`) -/

private def discPinchPerOnes (w : List Bool) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, if wordAt w (j % w.length) then 1 else 0

private lemma discPinch_cyclicSubword_ones_eq (w : List Bool) (s n : ℕ) :
    discPinchPerOnes w s + shortcutOnes (cyclicSubword w s n) = discPinchPerOnes w (s + n) := by
  have hsub : shortcutOnes (cyclicSubword w s n) =
      ∑ j ∈ Finset.range n, if wordAt w ((s + j) % w.length) then 1 else 0 := by
    unfold cyclicSubword
    induction n with
    | zero => simp [shortcutOnes]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, shortcutOnes_append,
        Finset.sum_range_succ, ih]
      simp [shortcutOnes]
  rw [hsub]; unfold discPinchPerOnes; rw [Finset.sum_range_add]

private lemma discPinch_cyclic_shift_sum (S sh : ℕ) (hS : 1 ≤ S) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range S, f ((sh + j) % S)) = ∑ u ∈ Finset.range S, f u := by
  refine Finset.sum_bij (fun j _ => (sh + j) % S)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hS))
    (fun a ha b hb heq => ?_)
    (fun u hu => ?_)
    (fun _ _ => rfl)
  · have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hm : a ≡ b [MOD S] := Nat.ModEq.add_left_cancel' sh heq
    change a % S = b % S at hm
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hm
  · have hu' := Finset.mem_range.mp hu
    have hsh_le : sh % S ≤ S := (Nat.mod_lt sh hS).le
    refine ⟨(u + (S - sh % S)) % S, Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩
    calc (sh + (u + (S - sh % S)) % S) % S
        = (sh + (u + (S - sh % S))) % S := Nat.add_mod_mod _ _ _
      _ = (sh % S + (u + (S - sh % S))) % S := (Nat.mod_add_mod _ _ _).symm
      _ = (u + (S - sh % S + sh % S)) % S := by congr 1; ring
      _ = (u + S) % S := by rw [Nat.sub_add_cancel hsh_le]
      _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu']

private lemma discPinch_perOnes_mod_disc (w : List Bool) (Δ : ℕ)
    (hw : 1 ≤ w.length) (hdisc : prefixWordDiscrepancy w Δ) (t : ℕ) :
    |(w.length : ℤ) * (discPinchPerOnes w t : ℤ) - (t : ℤ) * (shortcutOnes w : ℤ)| ≤
      (Δ : ℤ) * (w.length : ℤ) := by
  have hbase : ∀ r ≤ w.length, discPinchPerOnes w r = shortcutOnes (w.take r) := by
    intro r hr
    rw [← discPinch_onesTotal_wordAt_eq_take w hr]
    unfold discPinchPerOnes onesTotal
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjS : j < w.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
    rw [Nat.mod_eq_of_lt hjS]
  have hS_full : discPinchPerOnes w w.length = shortcutOnes w := by
    rw [hbase w.length le_rfl, List.take_length]
  have hadd_per : ∀ q r : ℕ,
      discPinchPerOnes w (r + q * w.length) = discPinchPerOnes w r + q * shortcutOnes w := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      conv_lhs => unfold discPinchPerOnes; rw [Finset.sum_range_add]
      change discPinchPerOnes w (r + q * w.length) + _ = _
      have hblk : (∑ j ∈ Finset.range w.length,
          if wordAt w ((r + q * w.length + j) % w.length) then 1 else 0) = shortcutOnes w := by
        rw [discPinch_cyclic_shift_sum w.length (r + q * w.length) hw
          (fun u => if wordAt w u then 1 else 0), ← hS_full]
        unfold discPinchPerOnes
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hu)]
      rw [ih, hblk, add_assoc, ← Nat.succ_mul]
  have hdm : t % w.length + (t / w.length) * w.length = t := by
    rw [mul_comm]; exact Nat.mod_add_div t w.length
  set r := t % w.length
  set q := t / w.length
  have hr_le : r ≤ w.length := (Nat.mod_lt t hw).le
  have hper_t : discPinchPerOnes w t = shortcutOnes (w.take r) + q * shortcutOnes w := by
    conv_lhs => rw [← hdm]
    rw [hadd_per q r, hbase r hr_le]
  have hid : (w.length : ℤ) * (discPinchPerOnes w t : ℤ) - (t : ℤ) * (shortcutOnes w : ℤ) =
      (w.length : ℤ) * (shortcutOnes (w.take r) : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ) := by
    have htZ : (t : ℤ) = (r : ℤ) + (q : ℤ) * (w.length : ℤ) := by exact_mod_cast hdm.symm
    rw [hper_t, htZ]; push_cast; ring
  rw [hid]
  exact hdisc r hr_le

private lemma discPinch_cyclicSubword_ones_lb (w : List Bool) (Δ s n : ℕ)
    (hw : 1 ≤ w.length) (hdisc : prefixWordDiscrepancy w Δ) :
    n * shortcutOnes w ≤ w.length * shortcutOnes (cyclicSubword w s n) + 2 * Δ * w.length := by
  have h1 := discPinch_perOnes_mod_disc w Δ hw hdisc s
  have h2 := discPinch_perOnes_mod_disc w Δ hw hdisc (s + n)
  have heq := discPinch_cyclicSubword_ones_eq w s n
  have hhi1 := (abs_le.mp h1).2
  have hlo2 := (abs_le.mp h2).1
  push_cast at hlo2
  have heqZ : (discPinchPerOnes w (s + n) : ℤ) =
      (discPinchPerOnes w s : ℤ) + (shortcutOnes (cyclicSubword w s n) : ℤ) := by
    exact_mod_cast heq.symm
  have hZ : ((n * shortcutOnes w : ℕ) : ℤ) ≤
      ((w.length * shortcutOnes (cyclicSubword w s n) + 2 * Δ * w.length : ℕ) : ℤ) := by
    push_cast
    rw [heqZ] at hlo2
    nlinarith
  exact_mod_cast hZ

private lemma discPinch_five_e55_pow_lt_three (S : ℕ) :
    (5 * 10 ^ 55 * S ^ 15 + S) < 3 ^ (10 * Nat.log 2 S + 127) := by
  set k := Nat.log 2 S
  have hS_lt : S < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have hS15_le : S ^ 15 ≤ 2 ^ 15 * (2 ^ 15) ^ k := by
    calc S ^ 15 ≤ (2 ^ (k + 1)) ^ 15 := Nat.pow_le_pow_left hS_lt.le 15
      _ = 2 ^ (15 + 15 * k) := by rw [← pow_mul]; congr 1; ring
      _ = 2 ^ 15 * (2 ^ 15) ^ k := by rw [pow_add, pow_mul]
  have hS_le_S15 : S ≤ S ^ 15 := Nat.le_self_pow (by decide : 15 ≠ 0) S
  have h2_15_3 : (2 ^ 15) ^ k ≤ 3 ^ (10 * k) := by
    calc (2 ^ 15) ^ k ≤ (3 ^ 10) ^ k := Nat.pow_le_pow_left (by decide : 2 ^ 15 ≤ 3 ^ 10) k
      _ = 3 ^ (10 * k) := (pow_mul 3 10 k).symm
  have h10_50 : 10 ^ 50 ≤ 3 ^ 105 := by
    calc 10 ^ 50 = (10 ^ 10) ^ 5 := by norm_num
      _ ≤ (3 ^ 21) ^ 5 := Nat.pow_le_pow_left (by decide : 10 ^ 10 ≤ 3 ^ 21) 5
      _ = 3 ^ 105 := by norm_num
  have h5_12 : 5 * 10 ^ 5 + 1 ≤ 3 ^ 12 := by decide
  have hc_lt : (5 * 10 ^ 55 + 1) * 2 ^ 15 < 3 ^ 127 := by
    have h117 : 5 * 10 ^ 55 + 1 < 3 ^ 117 := by
      have hpos50 : 1 < 10 ^ 50 := by norm_num
      calc 5 * 10 ^ 55 + 1 < 5 * 10 ^ 55 + 10 ^ 50 := Nat.add_lt_add_left hpos50 _
        _ = (5 * 10 ^ 5 + 1) * 10 ^ 50 := by ring
        _ ≤ 3 ^ 12 * 3 ^ 105 := Nat.mul_le_mul h5_12 h10_50
        _ = 3 ^ 117 := by norm_num
    calc (5 * 10 ^ 55 + 1) * 2 ^ 15
        < 3 ^ 117 * 3 ^ 10 := Nat.mul_lt_mul_of_le_of_lt h117.le (by decide : 2 ^ 15 < 3 ^ 10) (by positivity)
      _ = 3 ^ 127 := by norm_num
  calc 5 * 10 ^ 55 * S ^ 15 + S
      ≤ 5 * 10 ^ 55 * S ^ 15 + S ^ 15 := Nat.add_le_add_left hS_le_S15 _
    _ = (5 * 10 ^ 55 + 1) * S ^ 15 := by ring
    _ ≤ (5 * 10 ^ 55 + 1) * (2 ^ 15 * (2 ^ 15) ^ k) := Nat.mul_le_mul_left _ hS15_le
    _ = ((5 * 10 ^ 55 + 1) * 2 ^ 15) * (2 ^ 15) ^ k := by ring
    _ ≤ ((5 * 10 ^ 55 + 1) * 2 ^ 15) * 3 ^ (10 * k) := Nat.mul_le_mul_left _ h2_15_3
    _ < 3 ^ 127 * 3 ^ (10 * k) := Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide))
    _ = 3 ^ (10 * k + 127) := by rw [← pow_add, add_comm]

/-- **Principal Declaration 2 (`universal_discrepancy_repeated_subword_pinch`):**
For every minimum-shifted primitive non-trivial positive cycle `(S, x_min)` (`3 ≤ x_min`)
satisfying `prefixWordDiscrepancy (parityVec S x_min) Δ`, any repeated cyclic subword
`cyclicSubword (parityVec S x_min) s₁ n = cyclicSubword (parityVec S x_min) s₂ n` at distinct
shifts `s₁ ≠ s₂ < S` obeys `n ≤ 7 * Δ + 16 * Nat.log 2 S + 201`. -/
theorem universal_discrepancy_repeated_subword_pinch
    (S x_min Δ s₁ s₂ n : ℕ) (hS : 1 ≤ S) (hx3 : 3 ≤ x_min)
    (hcyc : iterShortcut S x_min = x_min)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min)
    (hdisc : prefixWordDiscrepancy (parityVec S x_min) Δ)
    (hs1 : s₁ < S) (hs2 : s₂ < S) (hne : s₁ ≠ s₂)
    (hrep : cyclicSubword (parityVec S x_min) s₁ n = cyclicSubword (parityVec S x_min) s₂ n) :
    n ≤ 7 * Δ + 16 * Nat.log 2 S + 201 := by
  obtain ⟨W, hWS_le, t_hit, _, ht_hit⟩ :=
    nontrivial_cycle_reduces_to_frontier_witness S x_min hS (by omega) hcyc (by omega)
  have hcyc_WS : iterShortcut W.S x_min = x_min := by
    rw [← ht_hit, ← iterShortcut_add, add_comm, iterShortcut_add, W.hcyc]
  have hWS_eq : W.S = S := by
    by_contra hne_S
    exact hprim W.S W.hS (lt_of_le_of_ne hWS_le hne_S) hcyc_WS
  have hWmin_eq : W.x_min = x_min := by
    have h1 : W.x_min ≤ x_min := by rw [← ht_hit]; exact W.hmin t_hit
    have h2 : x_min ≤ W.x_min := by
      have hback : iterShortcut (W.S - t_hit % W.S) x_min = W.x_min := by
        have hlt_m : t_hit % W.S < W.S := Nat.mod_lt _ W.hS
        rw [← ht_hit, iterShortcut_periodic_mod W.hcyc t_hit, ← iterShortcut_add,
          Nat.add_sub_cancel' hlt_m.le, W.hcyc]
      rw [← hback]; exact hmin _
    omega
  have hpoly_min : x_min ≤ 5 * 10 ^ 55 * S ^ 15 := by
    simpa [hWS_eq, hWmin_eq] using W.hpoly_min
  set w := parityVec S x_min
  have hw_len : w.length = S := parityVec_length S x_min
  set A := shortcutOnes w
  have h3A_lt_2S : 3 ^ A < 2 ^ S := by
    have hones_eq : onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) = A := by
      have hc : onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) = onesTotal w.length (wordAt w) := by
        rw [hw_len]
        exact onesTotal_congr fun k hk => (wordAt_parityVec S x_min k hk).symm
      rw [hc, onesTotal_eq_shortcutOnes]
    have hW3 : 3 ^ onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) < 2 ^ S := by
      simpa [hWS_eq, hWmin_eq] using W.h3m_lt_2S
    rwa [hones_eq] at hW3
  have hslope : 17 * S < 27 * A := by
    by_contra hle
    have hle' : 27 * shortcutOnes w ≤ 17 * w.length := by rw [hw_len]; dsimp [A] at hle; omega
    have hcol := (no_nontrivial_cycle_of_slope_le_17_27 w (by rw [hw_len]; exact hS) hle').1
      (fun k => iterShortcut k x_min)
      (fun k => iterShortcut_pos (by omega) k)
      (fun k => by rw [hw_len]; exact iterShortcut_periodic_add hcyc k)
      (fun k => by
        rw [hw_len, wordAt_parityVec S x_min (k % S) (Nat.mod_lt k hS),
          ← iterShortcut_periodic_mod hcyc k, iterShortcut_succ_right]
        exact isCollatzStep_shortcutStep _) 0
    simp only [iterShortcut] at hcol; omega
  have hxmax_bd := (cycle_discrepancy_exponential_spread_bound S x_min Δ hS h3A_lt_2S.le hdisc).2 hcyc
  set x_max_ub := 3 ^ (2 * Δ) * (x_min + S)
  set t₁ := (s₁ + n) % S
  set t₂ := (s₂ + n) % S
  have ht1_lt : t₁ < S := Nat.mod_lt _ hS
  have ht2_lt : t₂ < S := Nat.mod_lt _ hS
  have ht_ne : t₁ ≠ t₂ := add_mod_ne_add_mod s₁ s₂ n S hs1 hs2 hne
  have hsub_mod : ∀ (u : List Bool) (t L : ℕ), cyclicSubword u (t % u.length) L = cyclicSubword u t L := by
    intro u t L; unfold cyclicSubword; congr 1; funext j; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hpast1 : cyclicSubword w (t₁ + n * S - n) n = cyclicSubword w s₁ n := by
    rw [← hsub_mod w (t₁ + n * S - n) n, hw_len]
    have hm := mod_sub_add_cancel_left s₁ n S hS
    dsimp only [t₁]; rw [hm, Nat.mod_eq_of_lt hs1]
  have hpast2 : cyclicSubword w (t₂ + n * S - n) n = cyclicSubword w s₁ n := by
    rw [← hsub_mod w (t₂ + n * S - n) n, hw_len]
    have hm := mod_sub_add_cancel_left s₂ n S hS
    dsimp only [t₂]; rw [hm, Nat.mod_eq_of_lt hs2, hrep]
  have hcoll := distinct_cycle_states_bidirectional_collision_floor S x_min n 0 t₁ t₂ x_max_ub
    hS (by omega) hcyc hprim ht1_lt ht2_lt ht_ne (fun t _ => hxmax_bd t)
    (cyclicSubword w s₁ n) [] (cyclicSubword_length w s₁ n) rfl hpast1 hpast2
    (by simp [cyclicSubword]) (by simp [cyclicSubword])
  set M := shortcutOnes (cyclicSubword w s₁ n)
  have h3M_lt : 3 ^ M < 3 ^ (2 * Δ + 10 * Nat.log 2 S + 127) := by
    have h1 : 3 ^ M < x_max_ub := by simpa using lt_of_lt_of_le hcoll.1 hcoll.2
    have h2 : x_min + S ≤ 5 * 10 ^ 55 * S ^ 15 + S := Nat.add_le_add_right hpoly_min S
    have h3 := discPinch_five_e55_pow_lt_three S
    calc 3 ^ M < 3 ^ (2 * Δ) * (x_min + S) := h1
      _ ≤ 3 ^ (2 * Δ) * (5 * 10 ^ 55 * S ^ 15 + S) := Nat.mul_le_mul_left _ h2
      _ < 3 ^ (2 * Δ) * 3 ^ (10 * Nat.log 2 S + 127) :=
          Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by decide))
      _ = 3 ^ (2 * Δ + 10 * Nat.log 2 S + 127) := by rw [← pow_add, add_assoc]
  have hM_le : M ≤ 2 * Δ + 10 * Nat.log 2 S + 126 := by
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3M_lt
    omega
  have hM_lb := discPinch_cyclicSubword_ones_lb w Δ s₁ n (by rw [hw_len]; exact hS) hdisc
  rw [hw_len] at hM_lb
  have h17 : 17 * S * n ≤ 27 * S * (M + 2 * Δ) := by
    calc 17 * S * n ≤ (27 * A) * n := Nat.mul_le_mul_right n hslope.le
      _ = 27 * (n * A) := by ring
      _ ≤ 27 * (S * M + 2 * Δ * S) := Nat.mul_le_mul_left 27 hM_lb
      _ = 27 * S * (M + 2 * Δ) := by ring
  have h17_div : 17 * n ≤ 27 * (M + 2 * Δ) := by
    have hmul : (17 * n) * S ≤ (27 * (M + 2 * Δ)) * S := by linarith
    exact Nat.le_of_mul_le_mul_right hmul hS
  omega

/-! ## 3. Sturmian Complexity `≤ n + 1` & `k = o(√S)` Multi-Defect Christoffel Finiteness -/

private lemma discPinch_add_div_step {S A M : ℕ} (hS : 1 ≤ S) (hAS : A ≤ S) :
    (M + A) / S = M / S + (if S ≤ M % S + A then 1 else 0) := by
  have hdm := Nat.div_add_mod M S
  have hrem := Nat.mod_lt M hS
  split_ifs with hge
  · have heq : M + A = (M % S + A - S) + (M / S + 1) * S := by
      have h1 : S * (M / S) = (M / S) * S := mul_comm _ _
      have h2 : (M / S + 1) * S = (M / S) * S + S := add_one_mul _ _
      omega
    rw [heq, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt (by omega), zero_add]
  · have heq : M + A = (M % S + A) + (M / S) * S := by
      have h1 : S * (M / S) = (M / S) * S := mul_comm _ _
      omega
    rw [heq, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt (by omega), zero_add, add_zero]

private lemma discPinch_mechModBit_eq_div_diff {A S b t j : ℕ} (hS : 1 ≤ S) (hAS : A ≤ S) :
    mechModBit A S b (t + j) =
      decide (((t * A + b) % S + (j + 1) * A) / S - ((t * A + b) % S + j * A) / S = 1) := by
  set u := (t * A + b) % S
  set q := (t * A + b) / S
  have hdm : q * S + u = t * A + b := by rw [mul_comm q S]; exact Nat.div_add_mod _ _
  have hmod_eq : ((t + j) * A + b) % S = (u + j * A) % S := by
    have heq : (t + j) * A + b = (u + j * A) + q * S := by nlinarith
    rw [heq, Nat.add_mul_mod_self_right]
  have hstep := discPinch_add_div_step (M := u + j * A) hS hAS
  rw [show u + j * A + A = u + (j + 1) * A by ring] at hstep
  unfold mechModBit
  rw [hmod_eq, hstep]
  split_ifs with hge <;> simp [hge]

private def discPinchJumpKey (A S n u : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, ((u + j * A) / S - (j * A) / S)

private lemma discPinch_jumpKey_le_and_inj {A S n u₁ u₂ : ℕ}
    (hS : 1 ≤ S) (hu1 : u₁ < S) (hu2 : u₂ < S) :
    discPinchJumpKey A S n u₁ ≤ n ∧
      (discPinchJumpKey A S n u₁ = discPinchJumpKey A S n u₂ →
        ∀ j ≤ n, (u₁ + j * A) / S = (u₂ + j * A) / S) := by
  have hterm_le1 : ∀ u < S, ∀ j, (u + j * A) / S - (j * A) / S ≤ 1 := by
    intro u hu j
    have heq : (j * A + S) / S = (j * A) / S + 1 := Nat.add_div_right (j * A) hS
    have hm := Nat.div_le_div_right (c := S) (by omega : u + j * A ≤ j * A + S)
    omega
  have hub : discPinchJumpKey A S n u₁ ≤ n := by
    unfold discPinchJumpKey
    calc ∑ j ∈ Finset.Icc 1 n, ((u₁ + j * A) / S - (j * A) / S)
        ≤ ∑ _j ∈ Finset.Icc 1 n, 1 := Finset.sum_le_sum fun j _ => hterm_le1 u₁ hu1 j
      _ = n := by simp
  refine ⟨hub, fun heq_sum j hj => ?_⟩
  cases j with
  | zero => simp [Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2]
  | succ m =>
    have hm_mem : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hj⟩
    have hmono : ∀ a b, a ≤ b → ∀ i ∈ Finset.Icc 1 n,
        (a + i * A) / S - (i * A) / S ≤ (b + i * A) / S - (i * A) / S := by
      intro a b hab i _
      have hd := Nat.div_le_div_right (c := S) (by omega : a + i * A ≤ b + i * A)
      omega
    have hbase_le : ∀ u i, (i * A) / S ≤ (u + i * A) / S := fun u i =>
      Nat.div_le_div_right (c := S) (by omega)
    rcases le_total u₁ u₂ with h12 | h21
    · have hall := (Finset.sum_eq_sum_iff_of_le (hmono u₁ u₂ h12)).mp heq_sum (m + 1) hm_mem
      have hb1 := hbase_le u₁ (m + 1); have hb2 := hbase_le u₂ (m + 1); omega
    · have hall := (Finset.sum_eq_sum_iff_of_le (hmono u₂ u₁ h21)).mp heq_sum.symm (m + 1) hm_mem
      have hb1 := hbase_le u₁ (m + 1); have hb2 := hbase_le u₂ (m + 1); omega

private lemma discPinch_mech_onesTotal_eq_div {A S b : ℕ}
    (hS : 1 ≤ S) (hAS : A ≤ S) (hb : b < S) (r : ℕ) :
    onesTotal r (mechModBit A S b) = (r * A + b) / S := by
  induction r with
  | zero => simp [onesTotal, Nat.div_eq_of_lt hb]
  | succ r ih =>
    rw [onesTotal_succ, ih]
    have hstep := discPinch_add_div_step (M := r * A + b) hS hAS
    rw [show r * A + b + A = (r + 1) * A + b by ring] at hstep
    unfold mechModBit
    simp only [decide_eq_true_eq]
    omega

private lemma discPinch_k_defects_prefix_discrepancy (w : List Bool) (b k : ℕ)
    (hw : 1 ≤ w.length) (hb : b < w.length)
    (hdef : ((Finset.range w.length).filter
      (fun i => wordAt w i ≠ mechModBit (shortcutOnes w) w.length b i)).card ≤ k) :
    prefixWordDiscrepancy w (k + 1) := by
  have hAS : shortcutOnes w ≤ w.length := shortcutOnes_le_length w
  intro r hr
  have hmech_r := discPinch_mech_onesTotal_eq_div hw hAS hb r
  have hw_r := discPinch_onesTotal_wordAt_eq_take w hr
  set D_r := (Finset.range r).filter (fun i => wordAt w i ≠ mechModBit (shortcutOnes w) w.length b i)
  have hDr_le : D_r.card ≤ k := by
    refine le_trans (Finset.card_le_card ?_) hdef
    intro i hi
    have hf := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hf.1) hr), hf.2⟩
  have hdiff_ones :
      |(onesTotal r (wordAt w) : ℤ) - (onesTotal r (mechModBit (shortcutOnes w) w.length b) : ℤ)| ≤ (k : ℤ) := by
    have h1 : ∀ u v : ℕ → Bool, onesTotal r u ≤ onesTotal r v +
        ((Finset.range r).filter (fun i => u i ≠ v i)).card := by
      intro u v
      unfold onesTotal
      have hsub : (Finset.range r).filter (fun i => u i = true) ⊆
          (Finset.range r).filter (fun i => v i = true) ∪
            (Finset.range r).filter (fun i => u i ≠ v i) := by
        intro i hi
        have hf := Finset.mem_filter.mp hi
        cases hvi : v i
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, by simp [hf.2, hvi]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hvi⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hub1 := h1 (wordAt w) (mechModBit (shortcutOnes w) w.length b)
    have hub2 := h1 (mechModBit (shortcutOnes w) w.length b) (wordAt w)
    have hsym : ((Finset.range r).filter (fun i => mechModBit (shortcutOnes w) w.length b i ≠ wordAt w i)) = D_r := by
      ext i; simp [D_r, ne_comm]
    rw [hsym] at hub2
    change onesTotal r (wordAt w) ≤ onesTotal r (mechModBit (shortcutOnes w) w.length b) + D_r.card at hub1
    rw [abs_le]; constructor <;> omega
  set q_div := (r * shortcutOnes w + b) / w.length
  have hmech_disc : |(w.length : ℤ) * (q_div : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ)| ≤ (w.length : ℤ) := by
    have hdm : w.length * q_div + (r * shortcutOnes w + b) % w.length = r * shortcutOnes w + b :=
      Nat.div_add_mod (r * shortcutOnes w + b) w.length
    have hrem := Nat.mod_lt (r * shortcutOnes w + b) hw
    have hdmZ : (w.length : ℤ) * (q_div : ℤ) + ((r * shortcutOnes w + b) % w.length : ℤ) =
        (r : ℤ) * (shortcutOnes w : ℤ) + (b : ℤ) := by exact_mod_cast hdm
    rw [abs_le]; constructor <;> omega
  rw [← hw_r]
  have htri := abs_add_le
    ((w.length : ℤ) * ((onesTotal r (wordAt w) : ℤ) - (q_div : ℤ)))
    ((w.length : ℤ) * (q_div : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ))
  have hmul_k : |(w.length : ℤ) * ((onesTotal r (wordAt w) : ℤ) - (q_div : ℤ))| ≤
      (k : ℤ) * (w.length : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hd : |(onesTotal r (wordAt w) : ℤ) - (q_div : ℤ)| ≤ (k : ℤ) := by
      simpa [hmech_r] using hdiff_ones
    linarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℤ) ≤ (w.length : ℤ))]
  have hid : (w.length : ℤ) * (onesTotal r (wordAt w) : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ) =
      (w.length : ℤ) * ((onesTotal r (wordAt w) : ℤ) - (q_div : ℤ)) +
        ((w.length : ℤ) * (q_div : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ)) := by ring
  rw [hid]
  calc |(w.length : ℤ) * ((onesTotal r (wordAt w) : ℤ) - (q_div : ℤ)) +
          ((w.length : ℤ) * (q_div : ℤ) - (r : ℤ) * (shortcutOnes w : ℤ))|
      ≤ (k : ℤ) * (w.length : ℤ) + (w.length : ℤ) := le_trans htri (add_le_add hmul_k hmech_disc)
    _ = ((k + 1 : ℕ) : ℤ) * (w.length : ℤ) := by push_cast; ring

private lemma discPinch_exists_clean_cyclic_arc {S M k : ℕ} (hS : 1 ≤ S)
    (D_set : Finset ℕ) (hsub : D_set ⊆ Finset.range S) (hcard : D_set.card ≤ k)
    (hMk : M * k < S) :
    ∃ t₀ < S, ∀ j < M, (t₀ + j) % S ∉ D_set := by
  by_contra hall_hit
  push Not at hall_hit
  have hsum_lb : S ≤ ∑ t ∈ Finset.range S, ∑ j ∈ Finset.range M,
      if (t + j) % S ∈ D_set then 1 else 0 := by
    have h1 : ∀ t ∈ Finset.range S,
        1 ≤ ∑ j ∈ Finset.range M, if (t + j) % S ∈ D_set then 1 else 0 := by
      intro t ht
      obtain ⟨j, hjM, hjD⟩ := hall_hit t (Finset.mem_range.mp ht)
      have hs := Finset.single_le_sum (f := fun i => if (t + i) % S ∈ D_set then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjM)
      simpa [hjD] using hs
    calc S = ∑ _t ∈ Finset.range S, 1 := by simp
      _ ≤ ∑ t ∈ Finset.range S, ∑ j ∈ Finset.range M, if (t + j) % S ∈ D_set then 1 else 0 :=
          Finset.sum_le_sum h1
  rw [Finset.sum_comm] at hsum_lb
  have hinner : ∀ j ∈ Finset.range M,
      (∑ t ∈ Finset.range S, if (t + j) % S ∈ D_set then 1 else 0) = D_set.card := by
    intro j _
    have hcomm : ∀ t, (t + j) % S = (j + t) % S := fun t => by rw [add_comm]
    simp_rw [hcomm]
    rw [discPinch_cyclic_shift_sum S j hS (fun u => if u ∈ D_set then 1 else 0),
      ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lb
  have hle_Mk : M * D_set.card ≤ M * k := Nat.mul_le_mul_left M hcard
  omega

/-- **Principal Declaration 3 (`multi_defect_christoffel_sturmian_repeat_finiteness`):**
1. **Sturmian Clean-Arc Complexity (`≤ n + 1`):** Along any mechanical sequence `mechModBit A S b`
   (`1 ≤ S`, `A ≤ S`), `n + 2` consecutive shifts generate at most `n + 1` distinct length-`n` words.
2. **Unconditional `k = o(√S)` Multi-Defect Cycle Finiteness:** Any minimum-shifted primitive
   non-trivial positive cycle `(S, x_min)` (`3 ≤ x_min`) whose parity word differs from an
   equal-weight mechanical word `mechModBit A S b` (`b < S`) at `≤ k` positions (`1 ≤ k`) obeys
   `S < 14 * k ^ 2 + 32 * k * Nat.log 2 S + 420 * k` (with zero `2^S < 2 * 3^A` assumption). -/
theorem multi_defect_christoffel_sturmian_repeat_finiteness :
    (∀ (A S b n t₀ : ℕ), 1 ≤ S → A ≤ S →
      ((Finset.range (n + 2)).image
        (fun r => (List.range n).map (fun j => mechModBit A S b (t₀ + r + j)))).card ≤ n + 1) ∧
    (∀ (S x_min b k : ℕ), 1 ≤ S → 3 ≤ x_min → 1 ≤ k → b < S →
      iterShortcut S x_min = x_min →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
      ((Finset.range S).filter (fun i =>
        wordAt (parityVec S x_min) i ≠
          mechModBit (shortcutOnes (parityVec S x_min)) S b i)).card ≤ k →
      S < 14 * k ^ 2 + 32 * k * Nat.log 2 S + 420 * k) := by
  have hsturm : ∀ (A S b n t₀ : ℕ), 1 ≤ S → A ≤ S →
      ((Finset.range (n + 2)).image
        (fun r => (List.range n).map (fun j => mechModBit A S b (t₀ + r + j)))).card ≤ n + 1 := by
    intro A S b n t₀ hS hAS
    set F_words := (Finset.range (n + 2)).image
      (fun r => (List.range n).map (fun j => mechModBit A S b (t₀ + r + j)))
    by_contra hgt
    have hcard_gt : (Finset.range (n + 1)).card < (Finset.range (n + 2)).card := by simp
    have hmaps : ∀ r ∈ Finset.range (n + 2),
        discPinchJumpKey A S n (((t₀ + r) * A + b) % S) ∈ Finset.range (n + 1) := by
      intro r _
      have hub := (discPinch_jumpKey_le_and_inj (u₁ := ((t₀ + r) * A + b) % S)
        (u₂ := 0) (A := A) (n := n) hS (Nat.mod_lt _ hS) hS).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hub)
    have hF_le : F_words.card ≤ (Finset.range (n + 2)).card := Finset.card_image_le
    simp only [Finset.card_range] at hF_le
    have hF_eq : F_words.card = (Finset.range (n + 2)).card := by simp; omega
    obtain ⟨r₁, hr1, r₂, hr2, hne_r, hkey_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_gt hmaps
    have hdiv_eq := (discPinch_jumpKey_le_and_inj hS (Nat.mod_lt _ hS) (Nat.mod_lt _ hS)).2 hkey_eq
    have hword_eq : (List.range n).map (fun j => mechModBit A S b (t₀ + r₁ + j)) =
        (List.range n).map (fun j => mechModBit A S b (t₀ + r₂ + j)) := by
      refine List.map_congr_left fun j hj => ?_
      have _ := List.mem_range.mp hj
      rw [discPinch_mechModBit_eq_div_diff hS hAS, discPinch_mechModBit_eq_div_diff hS hAS,
        hdiv_eq (j + 1) (by omega), hdiv_eq j (by omega)]
    exact hne_r ((Finset.card_image_iff.mp hF_eq) hr1 hr2 hword_eq)
  refine ⟨hsturm, ?_⟩
  intro S x_min b k hS hx3 hk1 hb hcyc hprim hmin hdef
  set w := parityVec S x_min
  have hw_len : w.length = S := parityVec_length S x_min
  set A := shortcutOnes w
  have hAS : A ≤ S := by simpa [hw_len] using shortcutOnes_le_length w
  let M := (S - 1) / k
  let n := (M - 1) / 2
  by_cases hn0 : n = 0
  · have hM_le2 : (S - 1) / k ≤ 2 := by dsimp [n, M] at hn0; omega
    have hS_le : S ≤ 3 * k := by
      have hdiv := Nat.div_add_mod (S - 1) k
      have hrem := Nat.mod_lt (S - 1) hk1
      have hm : k * ((S - 1) / k) ≤ k * 2 := Nat.mul_le_mul_left k hM_le2
      omega
    have hk_sq : 1 ≤ k ^ 2 := by nlinarith
    nlinarith
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have h2n1_le_M : 2 * n + 1 ≤ M := by dsimp [n]; omega
    have hMk_lt : (2 * n + 1) * k < S := by
      have h1 : (2 * n + 1) * k ≤ M * k := Nat.mul_le_mul_right k h2n1_le_M
      have h2 : M * k ≤ S - 1 := by dsimp [M]; rw [mul_comm]; exact Nat.mul_div_le (S - 1) k
      omega
    have hn2_le_S : n + 2 ≤ S := by
      have : 2 * n + 1 ≤ (2 * n + 1) * k := Nat.le_mul_of_pos_right _ hk1
      omega
    set D_set := (Finset.range S).filter (fun i => wordAt w i ≠ mechModBit A S b i)
    obtain ⟨t₀, ht0_lt, hclean⟩ := discPinch_exists_clean_cyclic_arc hS D_set
      (Finset.filter_subset _ _) hdef hMk_lt
    have hcard_lt : ((Finset.range (n + 2)).image
        (fun r => (List.range n).map (fun j => mechModBit A S b (t₀ + r + j)))).card <
        (Finset.range (n + 2)).card := by
      have hle := hsturm A S b n t₀ hS hAS
      simp only [Finset.card_range]; omega
    have hnot_inj : ¬ Set.InjOn
        (fun r => (List.range n).map (fun j => mechModBit A S b (t₀ + r + j)))
        (Finset.range (n + 2) : Set ℕ) := fun hinj => by
      rw [Finset.card_image_of_injOn hinj] at hcard_lt; exact lt_irrefl _ hcard_lt
    rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
    obtain ⟨r₁, hr1, r₂, hr2, hmech_eq, hne_r⟩ := hnot_inj
    have hr1_lt : r₁ < n + 2 := Finset.mem_range.mp hr1
    have hr2_lt : r₂ < n + 2 := Finset.mem_range.mp hr2
    have hmod_mech : ∀ m : ℕ, mechModBit A S b (m % S) = mechModBit A S b m := by
      intro m; unfold mechModBit
      have hcong : m % S * A + b ≡ m * A + b [MOD S] :=
        ((Nat.mod_modEq m S).mul_right A).add_right b
      change (m % S * A + b) % S = (m * A + b) % S at hcong
      rw [hcong]
    have hsub_eq_mech : ∀ r < n + 2,
        cyclicSubword w ((t₀ + r) % S) n =
          (List.range n).map (fun j => mechModBit A S b (t₀ + r + j)) := by
      intro r hr_lt
      unfold cyclicSubword; rw [hw_len]
      refine List.map_congr_left fun j hj => ?_
      have hjn : j < n := List.mem_range.mp hj
      have hmod_rj : ((t₀ + r) % S + j) % S = (t₀ + (r + j)) % S := by rw [Nat.mod_add_mod, add_assoc]
      rw [hmod_rj]
      have hnotD : (t₀ + (r + j)) % S ∉ D_set := hclean (r + j) (by omega)
      have hmem_S : (t₀ + (r + j)) % S ∈ Finset.range S := Finset.mem_range.mpr (Nat.mod_lt _ hS)
      have heq_bit : wordAt w ((t₀ + (r + j)) % S) = mechModBit A S b ((t₀ + (r + j)) % S) := by
        by_contra hne_b; exact hnotD (Finset.mem_filter.mpr ⟨hmem_S, hne_b⟩)
      rw [heq_bit, hmod_mech, add_assoc]
    set s₁ := (t₀ + r₁) % S
    set s₂ := (t₀ + r₂) % S
    have hs_ne : s₁ ≠ s₂ := by
      have h1 := add_mod_ne_add_mod r₁ r₂ t₀ S (by omega) (by omega) hne_r
      simpa [s₁, s₂, add_comm] using h1
    have hrep_w : cyclicSubword w s₁ n = cyclicSubword w s₂ n := by
      rw [hsub_eq_mech r₁ hr1_lt, hsub_eq_mech r₂ hr2_lt, hmech_eq]
    have hdisc_w : prefixWordDiscrepancy w (k + 1) :=
      discPinch_k_defects_prefix_discrepancy w b k (by rw [hw_len]; exact hS)
        (by rw [hw_len]; exact hb) (by simpa [w, A, hw_len] using hdef)
    have hn_ub := universal_discrepancy_repeated_subword_pinch S x_min (k + 1) s₁ s₂ n
      hS hx3 hcyc hprim hmin hdisc_w (Nat.mod_lt _ hS) (Nat.mod_lt _ hS) hs_ne hrep_w
    have hM_ub : (S - 1) / k ≤ 2 * n + 2 := by dsimp [n, M]; omega
    have hS_ub : S ≤ ((S - 1) / k + 1) * k := by
      have hdiv := Nat.div_add_mod (S - 1) k
      have hrem := Nat.mod_lt (S - 1) hk1
      have h1 : k * ((S - 1) / k) = ((S - 1) / k) * k := mul_comm _ _
      have h2 : ((S - 1) / k + 1) * k = ((S - 1) / k) * k + k := add_one_mul _ _
      omega
    have hS_le_n : S ≤ (2 * n + 3) * k :=
      le_trans hS_ub (Nat.mul_le_mul_right k (by omega))
    have hmul_ub : (2 * n + 3) * k ≤
        (2 * (7 * (k + 1) + 16 * Nat.log 2 S + 201) + 3) * k :=
      Nat.mul_le_mul_right k (by omega)
    nlinarith

/-! ## 4. Maximal Subword Complexity & Sublinear-Complexity Cycle Exclusion -/

/-- **Principal Declaration 4 (`sublinear_complexity_bounded_discrepancy_cycle_exclusion`):**
For every minimum-shifted primitive non-trivial positive cycle `(S, x_min)` (`3 ≤ x_min`)
with `prefixWordDiscrepancy (parityVec S x_min) Δ`:
1. Every factor length `n > 7 * Δ + 16 * Nat.log 2 S + 201` achieves full cyclic factor
   complexity `cyclicFactorComplexity (parityVec S x_min) n = S`.
2. Consequently, no primitive non-trivial positive cycle can satisfy
   `cyclicFactorComplexity (parityVec S x_min) (7 * Δ + 16 * Nat.log 2 S + 202) < S`. -/
theorem sublinear_complexity_bounded_discrepancy_cycle_exclusion
    (S x_min Δ : ℕ) (hS : 1 ≤ S) (hx3 : 3 ≤ x_min)
    (hcyc : iterShortcut S x_min = x_min)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min)
    (hdisc : prefixWordDiscrepancy (parityVec S x_min) Δ) :
    (∀ n : ℕ, 7 * Δ + 16 * Nat.log 2 S + 201 < n →
      cyclicFactorComplexity (parityVec S x_min) n = S) ∧
    (cyclicFactorComplexity (parityVec S x_min) (7 * Δ + 16 * Nat.log 2 S + 202) < S → False) := by
  have hmax : ∀ n : ℕ, 7 * Δ + 16 * Nat.log 2 S + 201 < n →
      cyclicFactorComplexity (parityVec S x_min) n = S := by
    intro n hn
    unfold cyclicFactorComplexity
    rw [parityVec_length]
    have hinj : Set.InjOn (fun t => cyclicSubword (parityVec S x_min) t n) (Finset.range S : Set ℕ) := by
      intro s₁ hs1 s₂ hs2 hrep
      by_contra hne
      have hub := universal_discrepancy_repeated_subword_pinch S x_min Δ s₁ s₂ n
        hS hx3 hcyc hprim hmin hdisc (Finset.mem_range.mp hs1) (Finset.mem_range.mp hs2) hne hrep
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hmax, fun hlt => ?_⟩
  rw [hmax (7 * Δ + 16 * Nat.log 2 S + 202) (by omega)] at hlt
  exact lt_irrefl S hlt

end CollatzAnalytic.DiscrepancyRepetitionPinch

/- APAF Bioinformatics | DiscrepancyRepetitionPinchAndMultiDefectCycles.lean | Approved | 2026-12-07 -/
