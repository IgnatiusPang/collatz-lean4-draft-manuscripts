/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzSynthesis.NarrowSpreadSwapBarrier
import CollatzSynthesis.NarrowSpreadSlipCycleExclusion
import CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier
import CollatzAnalytic.SynchronousBlockSubshiftClosure

/-!
# Barrier `B-66`, Stage 1 `blocksWord` Upgrade & Asynchronous `GL₂(ℤ)` Frontier

Combines Stage 1 (`SynchronousBlockSubshiftClosure`) and Stage 3 (`B-66`):

1. **Stage 1 Upgrade (`blocksWord_all_selectors_no_integer_cycle`):**
   Upgrades `wSlipFamily_no_integer_cycle` (`t = 2` periodic slips) to **every** selector `ts ≠ []`
   across all `2^N` words of `blocksWord ts` (`{block81Base, block81Slip}^N`, `SpreadLe 61 20`).
2. **Stage 3 (`B-66`: `positive_entropy_delta_two_self_shift_barrier`):**
   Razor-sharp classification of **self-shift Hamming distance** and **bounded-`k`-swap criteria**
   inside `Δ(w) ≤ 2` and narrow spread `< 4`:
   - **All-shift self-Hamming hardness inside `SpreadLe 61 20`:** using `golombSel (K_max + 2)`,
     for every `K_max : ℕ`, `w = blocksWord (golombSel (K_max + 2))` has `2^27 < cycleDen w`,
     `CycleSteps w`, `SpreadLe 61 20 w`, AND for **every** non-trivial cyclic shift `1 ≤ r < w.length`,
     `2 * K_max < hammingDist w (rotateWordLeft r w)` (refuting raw self-shift swap criteria
     uniformly across all cyclic offsets — though `w` itself is killed by `blocksWord_all_selectors_no_integer_cycle`).
   - **Coprime `58`-bit Paley witness `wLegendre58`:** `Nat.Coprime 58 35`, `2^27 < cycleDen wLegendre58`,
     `Δ_k = 2`, strict spread `< 4`, `12 ≤ hammingDist` across ALL `57` non-trivial cyclic shifts,
     AND killed symbolically (`¬ (cycleDen ∣ drift)`) by `five_three_coprime_subshift_all_selectors_no_integer_cycle`!
   - **Asynchronous unequal-length `GL₂(ℤ)` subshift `asyncWord85` (`{(8, 5), (5, 3)}^*`):**
     globally injective (`Function.Injective asyncWord85`) coprime subshift evading fixed-stride `selPoly`,
     witnessed above `2^27` by the `70`-bit word `wAsync70` (`gcd(70, 43) = 1`, `Δ_k = 2`,
     strict spread `< 4`, `min_rot_hamming ≥ 10`, `cycleDen ∤ drift`).
-/

namespace CollatzSynthesis.PositiveEntropyDeltaTwoBarrier

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzSynthesis.NarrowSpreadSwapBarrier
open CollatzSynthesis.NarrowSpreadSlipCycleExclusion
open CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

/-! ## 1. Stage 1 Complete Upgrade on `B-47`'s `blocksWord` -/

theorem blocksWord_eq_genBlocksWord (ts : List Bool) :
    blocksWord ts = genBlocksWord block81Base block81Slip ts := by
  induction ts with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [blocksWord, genBlocksWord, ih]

theorem block81_const_not_dvd :
    ¬ (d81 ∣ shortcutWordDrift block81Base) ∧
    ¬ (d81 ∣ shortcutWordDrift block81Slip) := by
  set_option exponentiation.threshold 256 in decide

/-- **Complete All-Selector Exclusion for `B-47`'s `{block81Base, block81Slip}^N` Subshift:**
every non-empty selector `ts` (`0 ≤ t ≤ N` transitions, all `2^N` words inside `SpreadLe 61 20`)
fails `cycleDen (blocksWord ts) ∣ shortcutWordDrift (blocksWord ts)`. -/
-- [Manuscript: Section 3, Theorem 3.2(1) (thm:sync-closure)]
theorem blocksWord_all_selectors_no_integer_cycle :
    ∀ ts : List Bool, ts ≠ [] →
      ¬ (cycleDen (blocksWord ts) ∣ shortcutWordDrift (blocksWord ts)) := by
  intro ts hts
  rw [blocksWord_eq_genBlocksWord]
  exact synchronous_subshift_all_selectors_no_integer_cycle 81 51 45 22 1
    (by decide) (by decide) block81_specs.2.2.2.2.1 (by decide) (by decide)
    block81Base block81Slip
    block81_specs.1 block81_specs.2.2.1
    block81_specs.2.1 block81_specs.2.2.2.1
    (Or.inl (by symm; simpa using block81_drift_diff_smooth))
    block81_const_not_dvd.1 block81_const_not_dvd.2 ts hts

/-! ## 2. Block-Slice, Rotation & Hamming Decomposition Helpers -/

private def blk81 (b : Bool) : List Bool := if b then block81Slip else block81Base

private theorem blk81_len (b : Bool) : (blk81 b).length = 81 := by
  cases b <;> simp [blk81, block81_specs.1, block81_specs.2.2.1]

private theorem rotateWordLeft_length_append (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
      List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

private theorem rotateWordLeft_nil : ∀ r : ℕ, rotateWordLeft r [] = []
  | 0 => rfl
  | r + 1 => by simp [rotateWordLeft, rotateWordLeft1, rotateWordLeft_nil r]

private theorem rotateWordLeft_81_exact (s : List Bool) :
    rotateWordLeft 81 (blocksWord s) = blocksWord (rotateWordLeft1 s) := by
  cases s with
  | nil => simp [blocksWord, rotateWordLeft1, rotateWordLeft_nil]
  | cons b bs =>
    let u := blk81 b
    have hlen : u.length = 81 := blk81_len b
    change rotateWordLeft 81 (u ++ blocksWord bs) = blocksWord (bs ++ [b])
    rw [← hlen, rotateWordLeft_length_append u (blocksWord bs), blocksWord_append]
    cases b <;> simp [u, blk81, blocksWord]

private theorem rotateWordLeft_81_mul_exact (s : List Bool) (q : ℕ) :
    rotateWordLeft (81 * q) (blocksWord s) = blocksWord (rotateWordLeft q s) := by
  induction q generalizing s with
  | zero => simp [rotateWordLeft]
  | succ q ih =>
    rw [show 81 * (q + 1) = 81 * q + 81 by ring, rotateWordLeft_add, rotateWordLeft_81_exact, ih]
    rfl

private theorem list_getElem_eq_wordAt (u : List Bool) (i : ℕ) (hi : i < u.length) :
    wordAt u i = u[i]! := by
  induction u generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [wordAt, List.getElem!_cons_succ]
      exact ih i (by simp at hi; omega)

private theorem rotateWordLeft_length' (r : ℕ) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    have h1 : ∀ u : List Bool, (rotateWordLeft1 u).length = u.length := fun u => by
      cases u <;> simp [rotateWordLeft1]
    simp only [rotateWordLeft, ih, h1]

private theorem rotateWordLeft_getElem_mod (s : List Bool) (q i : ℕ) (hi : i < s.length) :
    (rotateWordLeft q s)[i]! = s[(i + q) % s.length]! := by
  have hlen : (rotateWordLeft q s).length = s.length := rotateWordLeft_length' q s
  have hi_pos : 0 < s.length := lt_of_le_of_lt (Nat.zero_le _) hi
  rw [← list_getElem_eq_wordAt (rotateWordLeft q s) i (by rw [hlen]; exact hi)]
  rw [wordAt_rotateWordLeft q hi]
  exact list_getElem_eq_wordAt s ((i + q) % s.length) (Nat.mod_lt _ hi_pos)

private theorem hammingDist_pair_blk81 (a b : Bool) :
    hammingDist (blk81 a) (blk81 b) = if a != b then 2 else 0 := by
  cases a <;> cases b <;> decide

private theorem hammingDist_blocksWord_pair (s s' : List Bool) (hlen : s.length = s'.length) :
    hammingDist (blocksWord s) (blocksWord s') = 2 * hammingDist s s' := by
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil => simp [blocksWord, hammingDist]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases s' with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      change hammingDist (blk81 a ++ blocksWord as) (blk81 b ++ blocksWord bs) =
        2 * hammingDist (a :: as) (b :: bs)
      rw [hammingDist_append (by rw [blk81_len, blk81_len]), hammingDist_pair_blk81 a b,
        ih bs (by omega), hammingDist]
      cases a <;> cases b <;> simp <;> omega

/-! ## 3. Bitwise Hamming Lower Bound on Equal-Length Lists -/

private theorem hammingDist_ge_card_diff (u v : List Bool) (hlen : u.length = v.length) :
    (Finset.filter (fun k : Fin u.length => u[k.1]! ≠ v[k.1]!) Finset.univ).card ≤
      hammingDist u v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp [hammingDist]
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hsub := ih bs (by omega)
      rw [hammingDist]
      let P := Finset.filter (fun k : Fin (as.length + 1) =>
        (a :: as)[k.1]! ≠ (b :: bs)[k.1]!) Finset.univ
      let Ptail := Finset.filter (fun k : Fin as.length => as[k.1]! ≠ bs[k.1]!) Finset.univ
      let f : Fin as.length → Fin (as.length + 1) := Fin.succ
      have hinj : Function.Injective f := Fin.succ_injective as.length
      have hcard_tail : Ptail.card = (Ptail.image f).card := (Finset.card_image_of_injective Ptail hinj).symm
      by_cases hab : a = b
      · subst hab
        have hP_eq : P = Ptail.image f := by
          ext k
          simp only [P, Ptail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          cases k using Fin.cases with
          | zero => simp
          | succ j =>
            simp only [Fin.val_succ, Fin.succ_inj]
            exact ⟨fun h => ⟨j, h, rfl⟩, by rintro ⟨j', h', heq⟩; subst heq; exact h'⟩
        change P.card ≤ (if a != a then 1 else 0) + hammingDist as bs
        rw [hP_eq, ← hcard_tail]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hsub
      · have hP_sub : P ⊆ insert 0 (Ptail.image f) := by
          intro k hk
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          cases k using Fin.cases with
          | zero => exact Finset.mem_insert_self 0 _
          | succ j =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
            simpa [Ptail] using hk
        have hcle := Finset.card_le_card hP_sub
        have h0_notin : (0 : Fin (as.length + 1)) ∉ Ptail.image f := by
          simp [f]
        rw [Finset.card_insert_of_notMem h0_notin] at hcle
        have hbne : (a != b) = true := by cases a <;> cases b <;> simp_all
        change P.card ≤ (if a != b then 1 else 0) + hammingDist as bs
        simp only [hbne, ↓reduceIte]
        calc P.card ≤ (Ptail.image f).card + 1 := hcle
          _ = Ptail.card + 1 := by rw [← hcard_tail]
          _ ≤ hammingDist as bs + 1 := Nat.add_le_add_right hsub 1
          _ = 1 + hammingDist as bs := Nat.add_comm _ 1

/-! ## 4. Finite Offset Verification on `81`-Bit Block Slices -/

private theorem checkNon27Offsets_valid :
    (([false, true] : List Bool).all fun c =>
      ([false, true] : List Bool).all fun a =>
        ([false, true] : List Bool).all fun b =>
          (List.range 81).all fun t =>
            if t % 27 == 0 then true
            else decide (4 ≤ hammingDist (blk81 c) (((blk81 a ++ blk81 b).drop t).take 81))) = true := by
  set_option maxRecDepth 8192 in decide

private theorem checkNon27Offsets_sound {c a b : Bool} {t : ℕ} (ht : t < 81) (hnt : t % 27 ≠ 0) :
    4 ≤ hammingDist (blk81 c) (((blk81 a ++ blk81 b).drop t).take 81) := by
  have hchk := checkNon27Offsets_valid
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hchk
  have hc : c = false ∨ c = true := Bool.dichotomy c
  have ha : a = false ∨ a = true := Bool.dichotomy a
  have hb : b = false ∨ b = true := Bool.dichotomy b
  have hspec := hchk c hc a ha b hb t ht
  have hbeq : (t % 27 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact hnt
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hspec
  exact hspec

private theorem check27_54Offsets_valid :
    (([false, true] : List Bool).all fun a =>
      ([false, true] : List Bool).all fun b =>
        ([27, 54] : List ℕ).all fun t =>
          decide (2 ≤ hammingDist block81Slip (((blk81 a ++ blk81 b).drop t).take 81))) = true := by
  decide

private theorem check27_54Offsets_sound {a b : Bool} {t : ℕ} (ht : t = 27 ∨ t = 54) :
    2 ≤ hammingDist block81Slip (((blk81 a ++ blk81 b).drop t).take 81) := by
  have hchk := check27_54Offsets_valid
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hchk
  have ha : a = false ∨ a = true := Bool.dichotomy a
  have hb : b = false ∨ b = true := Bool.dichotomy b
  exact hchk a ha b hb t ht

/-! ## 5. Block-Slice Decomposition of `rotateWordLeft t (blocksWord s')` -/

private def slice81 (w : List Bool) (q : ℕ) : List Bool :=
  (w.drop (81 * q)).take 81

private theorem slice81_length {w : List Bool} {q N : ℕ} (hlen : w.length = 81 * N) (hq : q < N) :
    (slice81 w q).length = 81 := by
  unfold slice81
  rw [List.length_take, List.length_drop, hlen]
  have hle : 81 ≤ 81 * N - 81 * q := by
    have : 81 * (q + 1) ≤ 81 * N := Nat.mul_le_mul_left 81 hq
    omega
  exact min_eq_left hle

private theorem slice81_blocksWord {s : List Bool} {q : ℕ} (hq : q < s.length) :
    slice81 (blocksWord s) q = blk81 s[q]! := by
  induction s generalizing q with
  | nil => simp at hq
  | cons a as ih =>
    cases q with
    | zero =>
      unfold slice81
      change (((blk81 a ++ blocksWord as).drop 0).take 81) = blk81 a
      rw [List.drop_zero, List.take_append_of_le_length (by rw [blk81_len a]),
        ← blk81_len a, List.take_length]
    | succ q =>
      unfold slice81 at ih ⊢
      simp only [Nat.mul_succ, List.getElem!_cons_succ]
      change (((blk81 a ++ blocksWord as).drop (81 * q + 81)).take 81) = blk81 as[q]!
      rw [Nat.add_comm (81 * q) 81, ← List.drop_drop,
        List.drop_append_of_le_length (by rw [blk81_len a]),
        ← blk81_len a, List.drop_length, List.nil_append, blk81_len a]
      exact ih (by simp at hq; omega)

private theorem list_eq_of_len_of_getElem {u v : List Bool} (hlen : u.length = v.length)
    (hget : ∀ i, i < u.length → u[i]! = v[i]!) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have h0 := hget 0 (by simp)
      simp only [List.getElem!_cons_zero] at h0
      subst h0
      congr 1
      exact ih (by omega) fun i hi => by
        simpa [List.getElem!_cons_succ] using hget (i + 1) (by simp at hi ⊢; omega)

private theorem blocksWord_getElem! {s' : List Bool} (q i : ℕ) (hq : q < s'.length) (hi : i < 81) :
    (blocksWord s')[81 * q + i]! = (blk81 s'[q]!)[i]! := by
  have hlt : 81 * q + i < (blocksWord s').length := by
    rw [blocksWord_length]; nlinarith
  induction s' generalizing q with
  | nil => simp at hq
  | cons a as ih =>
    cases q with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem!_cons_zero]
      change (blk81 a ++ blocksWord as)[i]! = (blk81 a)[i]!
      have hlen : i < (blk81 a).length := by rw [blk81_len]; exact hi
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlen]
    | succ q =>
      change (blk81 a ++ blocksWord as)[81 * (q + 1) + i]! = (blk81 as[q]!)[i]!
      have hge : (blk81 a).length ≤ 81 * (q + 1) + i := by
        rw [blk81_len]; omega
      have hlen' : 81 * q + i < (blocksWord as).length := by
        rw [blocksWord_length]; simp at hq; nlinarith
      have happ : (blk81 a ++ blocksWord as)[81 * (q + 1) + i]! = (blocksWord as)[81 * q + i]! := by
        simp only [List.getElem!_eq_getElem?_getD]
        rw [List.getElem?_append_right hge, blk81_len]
        have hidx : 81 * (q + 1) + i - 81 = 81 * q + i := by omega
        rw [hidx]
      rw [happ]
      exact ih q (by simp at hq; omega) hlen'

private theorem drop_take_append_getElem! (u v : List Bool) (hu : u.length = 81) (hv : v.length = 81)
    (t i : ℕ) (ht : t < 81) (hi : i < 81) :
    (((u ++ v).drop t).take 81)[i]! = if i + t < 81 then u[i + t]! else v[i + t - 81]! := by
  have htot : (u ++ v).length = 162 := by rw [List.length_append, hu, hv]
  have hd_len : ((u ++ v).drop t).length = 162 - t := by rw [List.length_drop, htot]
  have ht_len : (((u ++ v).drop t).take 81).length = 81 := by
    rw [List.length_take, hd_len]; omega
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  by_cases hit : i + t < 81
  · simp only [hit, ↓reduceIte]
    have hlt_u : t + i < u.length := by omega
    rw [List.getElem?_append_left hlt_u, add_comm t i]
  · simp only [hit, ↓reduceIte]
    have hle_u : u.length ≤ t + i := by omega
    rw [List.getElem?_append_right hle_u, hu]
    have heq : t + i - 81 = i + t - 81 := by omega
    rw [heq]

private theorem slice81_rotate_blocksWord {s' : List Bool} {t q : ℕ}
    (hs' : 1 ≤ s'.length) (ht : t < 81) (hq : q < s'.length) :
    slice81 (rotateWordLeft t (blocksWord s')) q =
      ((blk81 s'[q]! ++ blk81 s'[(q + 1) % s'.length]!).drop t).take 81 := by
  set N := s'.length
  have hrot_len : (rotateWordLeft t (blocksWord s')).length = 81 * N := by
    rw [rotateWordLeft_length', blocksWord_length]
  have hlhs_len : (slice81 (rotateWordLeft t (blocksWord s')) q).length = 81 :=
    slice81_length hrot_len hq
  have hrhs_len : (((blk81 s'[q]! ++ blk81 s'[(q + 1) % N]!).drop t).take 81).length = 81 := by
    rw [List.length_take, List.length_drop, List.length_append, blk81_len, blk81_len]
    omega
  apply list_eq_of_len_of_getElem (by rw [hlhs_len, hrhs_len])
  intro i hi
  rw [hlhs_len] at hi
  have hlt_full : 81 * q + i < (rotateWordLeft t (blocksWord s')).length := by
    rw [hrot_len]; nlinarith
  have hget_lhs : (slice81 (rotateWordLeft t (blocksWord s')) q)[i]! =
      (rotateWordLeft t (blocksWord s'))[81 * q + i]! := by
    unfold slice81
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hlt_orig : 81 * q + i < (blocksWord s').length := by
    rw [blocksWord_length]; nlinarith
  have hget_rot : (rotateWordLeft t (blocksWord s'))[81 * q + i]! =
      (blocksWord s')[(81 * q + i + t) % (81 * N)]! := by
    rw [← list_getElem_eq_wordAt (rotateWordLeft t (blocksWord s')) (81 * q + i) hlt_full]
    rw [wordAt_rotateWordLeft t hlt_orig, blocksWord_length]
    exact list_getElem_eq_wordAt (blocksWord s') ((81 * q + i + t) % (81 * N))
      (by rw [blocksWord_length]; exact Nat.mod_lt _ (by nlinarith))
  have hget_rhs := drop_take_append_getElem! (blk81 s'[q]!) (blk81 s'[(q + 1) % N]!)
    (blk81_len _) (blk81_len _) t i ht hi
  rw [hget_lhs, hget_rot, hget_rhs]
  by_cases hit : i + t < 81
  · simp only [hit, ↓reduceIte]
    have hmod_lt : 81 * q + i + t < 81 * N := by
      have : 81 * (q + 1) ≤ 81 * N := Nat.mul_le_mul_left 81 hq
      omega
    rw [Nat.mod_eq_of_lt hmod_lt, show 81 * q + i + t = 81 * q + (i + t) by ring]
    exact blocksWord_getElem! q (i + t) hq hit
  · simp only [hit, ↓reduceIte]
    have hit_ge : 81 ≤ i + t := by omega
    have hmod_wrap : (81 * q + i + t) % (81 * N) = 81 * ((q + 1) % N) + (i + t - 81) := by
      rcases eq_or_lt_of_le (show q + 1 ≤ N from hq) with hlast | hltN
      · rw [hlast, Nat.mod_self, Nat.mul_zero, zero_add]
        have h1 : 81 * q + i + t = (i + t - 81) + 81 * N := by
          have : 81 * N = 81 * q + 81 := by rw [← hlast]; ring
          omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt hltN]
        have hlt_full2 : 81 * (q + 1) + (i + t - 81) < 81 * N := by
          have : 81 * (q + 2) ≤ 81 * N := Nat.mul_le_mul_left 81 hltN
          omega
        have h1 : 81 * q + i + t = 81 * (q + 1) + (i + t - 81) := by omega
        rw [h1, Nat.mod_eq_of_lt hlt_full2]
    rw [hmod_wrap]
    exact blocksWord_getElem! ((q + 1) % N) (i + t - 81) (Nat.mod_lt _ hs') (by omega)

private theorem hammingDist_eq_sum_slice81 {N : ℕ} (w₁ w₂ : List Bool)
    (h1 : w₁.length = 81 * N) (h2 : w₂.length = 81 * N) :
    hammingDist w₁ w₂ = ∑ q ∈ Finset.range N, hammingDist (slice81 w₁ q) (slice81 w₂ q) := by
  induction N generalizing w₁ w₂ with
  | zero =>
    have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
    have hw2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using h2)
    subst hw1; subst hw2; simp [hammingDist]
  | succ N ih =>
    have hw1_app : w₁ = w₁.take 81 ++ w₁.drop 81 := (List.take_append_drop 81 w₁).symm
    have hw2_app : w₂ = w₂.take 81 ++ w₂.drop 81 := (List.take_append_drop 81 w₂).symm
    have ht1 : (w₁.take 81).length = 81 := by rw [List.length_take, h1]; omega
    have ht2 : (w₂.take 81).length = 81 := by rw [List.length_take, h2]; omega
    have hd1 : (w₁.drop 81).length = 81 * N := by rw [List.length_drop, h1]; omega
    have hd2 : (w₂.drop 81).length = 81 * N := by rw [List.length_drop, h2]; omega
    have hsplit : hammingDist w₁ w₂ =
        hammingDist (w₁.take 81) (w₂.take 81) + hammingDist (w₁.drop 81) (w₂.drop 81) := by
      conv_lhs => rw [hw1_app, hw2_app]
      exact hammingDist_append (by rw [ht1, ht2])
    rw [hsplit, ih (w₁.drop 81) (w₂.drop 81) hd1 hd2, Finset.sum_range_succ']
    have hzero : slice81 w₁ 0 = w₁.take 81 ∧ slice81 w₂ 0 = w₂.take 81 := by
      simp [slice81]
    have hshift : ∀ k, slice81 (w₁.drop 81) k = slice81 w₁ (k + 1) ∧
        slice81 (w₂.drop 81) k = slice81 w₂ (k + 1) := fun k => by
      simp [slice81, List.drop_drop, show 81 + 81 * k = 81 * (k + 1) by ring]
    simp_rw [fun k => (hshift k).1, fun k => (hshift k).2]
    rw [hzero.1, hzero.2, add_comm]

/-! ## 6. Golomb Selector `golombSel` & All-Shift Self-Hamming Theorem -/

/-- Binary selector of length `2^(M + 1)` placing `true` exactly at powers `2^i` (`i < M`). -/
def golombSel (M : ℕ) : List Bool :=
  (List.range (2 ^ (M + 1))).map (fun k => (List.range M).any (fun i => k == 2 ^ i))

theorem golombSel_length (M : ℕ) : (golombSel M).length = 2 ^ (M + 1) := by
  simp [golombSel]

theorem golombSel_getElem_iff (M k : ℕ) (hk : k < 2 ^ (M + 1)) :
    (golombSel M)[k]! = true ↔ ∃ i < M, k = 2 ^ i := by
  unfold golombSel
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range, beq_iff_eq]

private lemma pow_two_add_eq_pow_two_add_ne {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmin : min a b = min c d := by
    rcases lt_trichotomy (min a b) (min c d) with hlt | heqm | hgt
    · exfalso
      have hdvd_rhs : 2 ^ (min a b + 1) ∣ 2 ^ c + 2 ^ d :=
        dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      rw [← heq] at hdvd_rhs
      rcases lt_or_gt_of_ne hab with h1 | h1
      · have hmin_eq : min a b = a := min_eq_left h1.le
        have hdvd_b : 2 ^ (a + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
        rw [hmin_eq] at hdvd_rhs
        have hdvd_a : 2 ^ (a + 1) ∣ 2 ^ a := (Nat.dvd_add_left hdvd_b).mp hdvd_rhs
        have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_a
        have hlt2 : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a)
        omega
      · have hmin_eq : min a b = b := min_eq_right h1.le
        have hdvd_a : 2 ^ (b + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
        rw [hmin_eq] at hdvd_rhs
        have hdvd_b : 2 ^ (b + 1) ∣ 2 ^ b := (Nat.dvd_add_right hdvd_a).mp hdvd_rhs
        have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_b
        have hlt2 : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
        omega
    · exact heqm
    · exfalso
      have hdvd_lhs : 2 ^ (min c d + 1) ∣ 2 ^ a + 2 ^ b :=
        dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      rw [heq] at hdvd_lhs
      rcases lt_or_gt_of_ne hcd with h1 | h1
      · have hmin_eq : min c d = c := min_eq_left h1.le
        have hdvd_d : 2 ^ (c + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
        rw [hmin_eq] at hdvd_lhs
        have hdvd_c : 2 ^ (c + 1) ∣ 2 ^ c := (Nat.dvd_add_left hdvd_d).mp hdvd_lhs
        have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_c
        have hlt2 : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self c)
        omega
      · have hmin_eq : min c d = d := min_eq_right h1.le
        have hdvd_c : 2 ^ (d + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
        rw [hmin_eq] at hdvd_lhs
        have hdvd_d : 2 ^ (d + 1) ∣ 2 ^ d := (Nat.dvd_add_right hdvd_c).mp hdvd_lhs
        have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_d
        have hlt2 : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
        omega
  have hinj : Function.Injective (fun n : ℕ => (2 : ℕ) ^ n) := Nat.pow_right_injective (by decide)
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · have hm : a = c := by rw [min_eq_left h1.le, min_eq_left h2.le] at hmin; exact hmin
    subst hm
    have hb : 2 ^ b = 2 ^ d := by omega
    exact Or.inl ⟨rfl, hinj hb⟩
  · have hm : a = d := by rw [min_eq_left h1.le, min_eq_right h2.le] at hmin; exact hmin
    subst hm
    have hb : 2 ^ b = 2 ^ c := by omega
    exact Or.inr ⟨rfl, hinj hb⟩
  · have hm : b = c := by rw [min_eq_right h1.le, min_eq_left h2.le] at hmin; exact hmin
    subst hm
    have ha : 2 ^ a = 2 ^ d := by omega
    exact Or.inr ⟨hinj ha, rfl⟩
  · have hm : b = d := by rw [min_eq_right h1.le, min_eq_right h2.le] at hmin; exact hmin
    subst hm
    have ha : 2 ^ a = 2 ^ c := by omega
    exact Or.inl ⟨hinj ha, rfl⟩

private lemma pow_two_add_eq_pow_two_succ {a c d : ℕ} (h : 2 ^ (a + 1) = 2 ^ c + 2 ^ d) :
    c = d := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hc_lt : c < a + 1 := by
      by_contra hge
      have : 2 ^ (a + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      omega
    have hdvd_lhs : 2 ^ (c + 1) ∣ 2 ^ (a + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hdvd_d : 2 ^ (c + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
    rw [h] at hdvd_lhs
    have hdvd_c : 2 ^ (c + 1) ∣ 2 ^ c := (Nat.dvd_add_left hdvd_d).mp hdvd_lhs
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_c
    have hlt2 : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self c)
    omega
  · have hd_lt : d < a + 1 := by
      by_contra hge
      have : 2 ^ (a + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 0 < 2 ^ c := Nat.pow_pos (by decide)
      omega
    have hdvd_lhs : 2 ^ (d + 1) ∣ 2 ^ (a + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hdvd_c : 2 ^ (d + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
    rw [h] at hdvd_lhs
    have hdvd_d : 2 ^ (d + 1) ∣ 2 ^ d := (Nat.dvd_add_right hdvd_c).mp hdvd_lhs
    have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_d
    have hlt2 : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
    omega

private lemma pow_two_add_eq_pow_two_add_strict {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ a + 2 ^ d = 2 ^ c + 2 ^ b) : a = c := by
  by_cases had : a = d
  · subst had
    have heq' : 2 ^ (a + 1) = 2 ^ c + 2 ^ b := by
      calc 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
        _ = 2 ^ c + 2 ^ b := heq
    have hcb := pow_two_add_eq_pow_two_succ heq'
    exfalso; omega
  · by_cases hcb : c = b
    · subst hcb
      have heq' : 2 ^ (c + 1) = 2 ^ a + 2 ^ d := by
        calc 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [pow_succ]; ring
          _ = 2 ^ a + 2 ^ d := heq.symm
      have had' := pow_two_add_eq_pow_two_succ heq'
      exfalso; contradiction
    · rcases pow_two_add_eq_pow_two_add_ne had hcb heq with ⟨hac, _⟩ | ⟨hab', hdc⟩
      · exact hac
      · exfalso; omega
private theorem golombSel_collision_at_most_one_clean (M q : ℕ) (hq1 : 1 ≤ q) (hqlt : q < 2 ^ (M + 1)) :
    ∀ i₁ i₂ j₁ j₂, i₁ < M → i₂ < M → j₁ < M → j₂ < M →
      (2 ^ i₁ + q) % 2 ^ (M + 1) = 2 ^ j₁ →
      (2 ^ i₂ + q) % 2 ^ (M + 1) = 2 ^ j₂ →
      i₁ = i₂ := by
  intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hc₁ hc₂
  have hp2 : ∀ a, a < M → 2 ^ a < 2 ^ M := fun a ha => Nat.pow_lt_pow_right (by decide) ha
  have hM2 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
  have hsplit : ∀ a b, a < M → b < M → (2 ^ a + q) % 2 ^ (M + 1) = 2 ^ b →
      (q < 2 ^ M ∧ a < b ∧ q + 2 ^ a = 2 ^ b) ∨
      (2 ^ M < q ∧ b < a ∧ q + 2 ^ a = 2 ^ (M + 1) + 2 ^ b) := by
    intro a b ha hb hc
    have ha_lt := hp2 a ha
    have hb_lt := hp2 b hb
    have h2m : 2 ^ a + q < 2 * 2 ^ (M + 1) := by omega
    by_cases hlt : 2 ^ a + q < 2 ^ (M + 1)
    · rw [Nat.mod_eq_of_lt hlt] at hc
      have heq : q + 2 ^ a = 2 ^ b := by omega
      have h2a_pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
      have h2lt : 2 ^ a < 2 ^ b := by omega
      have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt
      exact Or.inl ⟨by omega, hab, heq⟩
    · have hge : 2 ^ (M + 1) ≤ 2 ^ a + q := by omega
      have hsub_lt : 2 ^ a + q - 2 ^ (M + 1) < 2 ^ (M + 1) := by omega
      have hmod_sub : (2 ^ a + q) % 2 ^ (M + 1) = 2 ^ a + q - 2 ^ (M + 1) :=
        (Nat.mod_eq_sub_mod hge).trans (Nat.mod_eq_of_lt hsub_lt)
      rw [hmod_sub] at hc
      have heq : q + 2 ^ a = 2 ^ (M + 1) + 2 ^ b := by omega
      have hq_gt : 2 ^ M < q := by omega
      have hba_pow : 2 ^ b < 2 ^ a := by omega
      have hba : b < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hba_pow
      exact Or.inr ⟨hq_gt, hba, heq⟩
  rcases hsplit i₁ j₁ hi₁ hj₁ hc₁ with ⟨hq_lt, hij1, heq1⟩ | ⟨hq_gt, hij1, heq1⟩ <;>
    rcases hsplit i₂ j₂ hi₂ hj₂ hc₂ with ⟨_, hij2, heq2⟩ | ⟨hq_gt2, hij2, heq2⟩
  · exact @pow_two_add_eq_pow_two_add_strict i₁ j₁ i₂ j₂ hij1 hij2 (by omega)
  · exfalso; omega
  · exfalso; omega
  · have hj_eq : j₁ = j₂ := @pow_two_add_eq_pow_two_add_strict j₁ i₁ j₂ i₂ hij1 hij2 (by omega)
    subst hj_eq
    have hp_eq : 2 ^ i₁ = 2 ^ i₂ := by omega
    exact Nat.pow_right_injective (by decide) hp_eq

private theorem golombSel_self_shift_hamming (M q : ℕ) (hq1 : 1 ≤ q) (hqlt : q < 2 ^ (M + 1)) :
    M - 1 ≤ hammingDist (golombSel M) (rotateWordLeft q (golombSel M)) := by
  set s := golombSel M
  set s' := rotateWordLeft q s
  have hlen : s.length = 2 ^ (M + 1) := golombSel_length M
  have hlen' : s'.length = s.length := rotateWordLeft_length' q s
  have hge := hammingDist_ge_card_diff s s' hlen'.symm
  let bad : Finset ℕ := (Finset.range M).filter (fun i =>
    ∃ j < M, (2 ^ i + q) % 2 ^ (M + 1) = 2 ^ j)
  have hbad_le : bad.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    simp only [bad, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    rcases hi₁ with ⟨hi1, j₁, hj1, hc1⟩
    rcases hi₂ with ⟨hi2, j₂, hj2, hc2⟩
    exact golombSel_collision_at_most_one_clean M q hq1 hqlt i₁ i₂ j₁ j₂ hi1 hi2 hj1 hj2 hc1 hc2
  let good : Finset ℕ := (Finset.range M).filter (fun i =>
    ¬ ∃ j < M, (2 ^ i + q) % 2 ^ (M + 1) = 2 ^ j)
  have hpart : bad.card + good.card = M := by
    simpa [bad, good, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (fun i => ∃ j < M, (2 ^ i + q) % 2 ^ (M + 1) = 2 ^ j)
        (s := Finset.range M)
  have hgood_ge : M - 1 ≤ good.card := by omega
  let f : ℕ → Fin s.length := fun i =>
    ⟨2 ^ i % s.length, Nat.mod_lt _ (by rw [hlen]; exact Nat.pow_pos (by decide))⟩
  let diffSet := Finset.filter (fun k : Fin s.length => s[k.1]! ≠ s'[k.1]!) Finset.univ
  have himg_sub : good.image f ⊆ diffSet := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    simp only [good, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hiM, hno⟩
    have hp_lt : 2 ^ i < s.length := by
      rw [hlen]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hmod_eq : 2 ^ i % s.length = 2 ^ i := Nat.mod_eq_of_lt hp_lt
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, f, hmod_eq]
    have hs_true : s[2 ^ i]! = true :=
      (golombSel_getElem_iff M (2 ^ i) (hlen ▸ hp_lt)).mpr ⟨i, hiM, rfl⟩
    have hs'_false : s'[2 ^ i]! ≠ true := by
      dsimp [s']
      rw [rotateWordLeft_getElem_mod s q (2 ^ i) hp_lt, hlen]
      have hmod_lt2 : (2 ^ i + q) % 2 ^ (M + 1) < 2 ^ (M + 1) :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      rw [golombSel_getElem_iff M _ hmod_lt2]
      exact hno
    rw [hs_true]
    exact fun heq => hs'_false heq.symm
  have hinj : Set.InjOn f good := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi1M : i₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hi2M : i₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have h1_lt : 2 ^ i₁ < s.length := by rw [hlen]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have h2_lt : 2 ^ i₂ < s.length := by rw [hlen]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hv := congrArg Fin.val heq
    dsimp [f] at hv
    rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at hv
    exact Nat.pow_right_injective (by decide) hv
  have hcard_img : (good.image f).card = good.card := Finset.card_image_of_injOn hinj
  have hcle := Finset.card_le_card himg_sub
  rw [hcard_img] at hcle
  exact le_trans hgood_ge (le_trans hcle hge)

/-- **Universal All-Shift Self-Hamming Lower Bound Inside `SpreadLe 61 20`:**
for every `K_max : ℕ`, `w := blocksWord (golombSel (K_max + 2))` satisfies `3^A < 2^S`,
`2^27 < cycleDen w`, `CycleSteps w`, `SpreadLe 61 20 w`, AND for **every** non-trivial
cyclic shift `1 ≤ r < w.length`, `2 * K_max < hammingDist w (rotateWordLeft r w)`. -/
-- [Manuscript: Section 5, Theorem 5.1(1) & Table 2 B-66 (thm:async-barriers)]
theorem blocksWord_golomb_all_shifts_gt (K_max : ℕ) :
    let w := blocksWord (golombSel (K_max + 2))
    3 ^ shortcutOnes w < 2 ^ w.length ∧
    2 ^ 27 < cycleDen w ∧
    CycleSteps w ∧
    SpreadLe 61 20 w ∧
    ∀ r, 1 ≤ r → r < w.length → 2 * K_max < hammingDist w (rotateWordLeft r w) := by
  set M := K_max + 2
  set s := golombSel M
  set w := blocksWord s
  have hs_len : s.length = 2 ^ (M + 1) := golombSel_length M
  have hN_pos : 1 ≤ s.length := by rw [hs_len]; exact Nat.one_le_pow _ 2 (by decide)
  have hadm := blocksWord_admissible s hN_pos
  have hcyc := cycleSteps_of_admissible w hadm.1 hadm.2.1
  have hsp := blocksWord_spreadLe s hN_pos
  refine ⟨hadm.2.1, hadm.2.2.2, hcyc, hsp, ?_⟩
  intro r hr1 hr
  have hw_len : w.length = 81 * s.length := blocksWord_length s
  set q := r / 81
  set t := r % 81
  have ht_lt : t < 81 := Nat.mod_lt r (by decide)
  have hq_lt : q < s.length := by
    rw [hw_len] at hr
    exact Nat.div_lt_of_lt_mul hr
  have hrot_decomp : rotateWordLeft r w = rotateWordLeft t (blocksWord (rotateWordLeft q s)) := by
    dsimp [w]
    rw [show r = t + 81 * q by omega, rotateWordLeft_add, rotateWordLeft_81_mul_exact s q]
  set s' := rotateWordLeft q s
  have hs'_len : s'.length = s.length := rotateWordLeft_length' q s
  rw [hrot_decomp]
  by_cases ht0 : t = 0
  · have hq_pos : 1 ≤ q := by omega
    rw [ht0]
    simp only [rotateWordLeft]
    rw [hammingDist_blocksWord_pair s s' hs'_len.symm]
    have hself : M - 1 ≤ hammingDist s s' :=
      golombSel_self_shift_hamming M q hq_pos (hs_len ▸ hq_lt)
    have hM_lt : 2 * K_max < 2 * (M - 1) := by dsimp [M]; omega
    exact lt_of_lt_of_le hM_lt (Nat.mul_le_mul_left 2 hself)
  · have hsum := hammingDist_eq_sum_slice81 w (rotateWordLeft t (blocksWord s'))
      hw_len (by rw [rotateWordLeft_length', blocksWord_length, hs'_len])
    rw [hsum]
    by_cases ht27 : t % 27 = 0
    · have ht_cases : t = 27 ∨ t = 54 := by omega
      let powIdx : Finset ℕ := (Finset.range M).image (fun i => 2 ^ i)
      have hpow_sub : powIdx ⊆ Finset.range s.length := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_range, hs_len]
        exact Nat.pow_lt_pow_right (by decide) (by rw [Finset.mem_range] at hi; omega)
      have hpow_card : powIdx.card = M := by
        rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)), Finset.card_range]
      have hle_sum : ∑ q₀ ∈ powIdx, hammingDist (slice81 w q₀) (slice81 (rotateWordLeft t (blocksWord s')) q₀) ≤
          ∑ q₀ ∈ Finset.range s.length, hammingDist (slice81 w q₀) (slice81 (rotateWordLeft t (blocksWord s')) q₀) :=
        Finset.sum_le_sum_of_subset hpow_sub
      have hterm_ge2 : ∀ q₀ ∈ powIdx,
          2 ≤ hammingDist (slice81 w q₀) (slice81 (rotateWordLeft t (blocksWord s')) q₀) := by
        intro q₀ hq₀
        have hq₀_lt : q₀ < s.length := Finset.mem_range.mp (hpow_sub hq₀)
        rcases Finset.mem_image.mp hq₀ with ⟨i, hi, rfl⟩
        have hiM : i < M := Finset.mem_range.mp hi
        have hs_true : s[2 ^ i]! = true :=
          (golombSel_getElem_iff M (2 ^ i) (hs_len ▸ hq₀_lt)).mpr ⟨i, hiM, rfl⟩
        rw [slice81_blocksWord hq₀_lt, hs_true,
          slice81_rotate_blocksWord (by omega) ht_lt (by rw [hs'_len]; exact hq₀_lt)]
        exact check27_54Offsets_sound ht_cases
      have hlow : 2 * M ≤ ∑ q₀ ∈ powIdx,
          hammingDist (slice81 w q₀) (slice81 (rotateWordLeft t (blocksWord s')) q₀) := by
        calc 2 * M = ∑ _q₀ ∈ powIdx, 2 := by simp [hpow_card, mul_comm]
          _ ≤ ∑ q₀ ∈ powIdx, hammingDist (slice81 w q₀)
              (slice81 (rotateWordLeft t (blocksWord s')) q₀) := Finset.sum_le_sum hterm_ge2
      have hlt_K : 2 * K_max < 2 * M := by omega
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt_K hlow) hle_sum
    · have hterm_ge4 : ∀ q₀ ∈ Finset.range s.length,
          4 ≤ hammingDist (slice81 w q₀) (slice81 (rotateWordLeft t (blocksWord s')) q₀) := by
        intro q₀ hq₀
        have hq₀_lt : q₀ < s.length := Finset.mem_range.mp hq₀
        rw [slice81_blocksWord hq₀_lt,
          slice81_rotate_blocksWord (by omega) ht_lt (by rw [hs'_len]; exact hq₀_lt)]
        exact checkNon27Offsets_sound ht_lt ht27
      have hlow : 4 * s.length ≤ ∑ q₀ ∈ Finset.range s.length,
          hammingDist (slice81 w q₀) (slice81 (rotateWordLeft t (blocksWord s')) q₀) := by
        calc 4 * s.length = ∑ _q₀ ∈ Finset.range s.length, 4 := by simp [mul_comm]
          _ ≤ ∑ q₀ ∈ Finset.range s.length, hammingDist (slice81 w q₀)
              (slice81 (rotateWordLeft t (blocksWord s')) q₀) := Finset.sum_le_sum hterm_ge4
      have hM_le_pow : M < 2 ^ (M + 1) := by
        have h1 := Nat.lt_pow_self (a := 2) (n := M + 1) (by decide)
        omega
      have hK_lt : 2 * K_max < 4 * s.length := by rw [hs_len]; omega
      exact lt_of_lt_of_le hK_lt hlow

/-! ## 7. Fast Checkers, `wLegendre58` (Killed by Squeeze!), and Asynchronous `asyncWord85` Frontier (`B-66`) -/

private def checkMyhillDeltaLeFast (w : List Bool) (d : ℕ) : Bool :=
  (List.range w.length).all fun k =>
    let wts := (List.range w.length).map (spanWeight (bitAt w) k)
    let wMax := wts.foldl max 0
    let wMin := wts.foldl min w.length
    decide (wMax ≤ wMin + d)

private theorem foldl_max_ge_init (ls : List ℕ) (acc : ℕ) : acc ≤ ls.foldl max acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left acc y) (ih (max acc y))

private theorem foldl_min_le_init (ls : List ℕ) (acc : ℕ) : ls.foldl min acc ≤ acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (ih (min acc y)) (min_le_left acc y)

private theorem foldl_max_ge_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (le_max_right init x) (foldl_max_ge_init as (max init x))
    · exact ih htail

private theorem foldl_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (foldl_min_le_init as (min init x)) (min_le_right init x)
    · exact ih htail

private theorem checkMyhillDeltaLeFast_sound {w : List Bool} {d : ℕ}
    (hc : checkMyhillDeltaLeFast w d = true) :
    ∀ k r₁ r₂, k < w.length → r₁ < w.length → r₂ < w.length →
      spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + d := by
  intro k r₁ r₂ hk hr₁ hr₂
  unfold checkMyhillDeltaLeFast at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hchk := hc k hk
  let wts := (List.range w.length).map (spanWeight (bitAt w) k)
  have hmem1 : spanWeight (bitAt w) k r₁ ∈ wts :=
    List.mem_map.mpr ⟨r₁, List.mem_range.mpr hr₁, rfl⟩
  have hmem2 : spanWeight (bitAt w) k r₂ ∈ wts :=
    List.mem_map.mpr ⟨r₂, List.mem_range.mpr hr₂, rfl⟩
  have hmax := foldl_max_ge_of_mem (l := wts) (init := 0) hmem1
  have hmin := foldl_min_le_of_mem (l := wts) (init := w.length) hmem2
  change wts.foldl max 0 ≤ wts.foldl min w.length + d at hchk
  omega

private def checkStrictSpreadLtFourFast (w : List Bool) : Bool :=
  let cs := (List.range w.length).map (rotC w)
  let cMax := cs.foldl max 0
  let cMin := cs.foldl min (rotC w 0)
  decide (0 < cMin ∧ cMax < 4 * cMin)

private theorem checkStrictSpreadLtFourFast_sound {w : List Bool}
    (hc : checkStrictSpreadLtFourFast w = true) :
    ∀ r₁ r₂, r₁ < w.length → r₂ < w.length → rotC w r₁ < 4 * rotC w r₂ := by
  intro r₁ r₂ hr₁ hr₂
  unfold checkStrictSpreadLtFourFast at hc
  simp only [decide_eq_true_eq] at hc
  let cs := (List.range w.length).map (rotC w)
  change 0 < cs.foldl min (rotC w 0) ∧ cs.foldl max 0 < 4 * cs.foldl min (rotC w 0) at hc
  have hmem1 : rotC w r₁ ∈ cs := List.mem_map.mpr ⟨r₁, List.mem_range.mpr hr₁, rfl⟩
  have hmem2 : rotC w r₂ ∈ cs := List.mem_map.mpr ⟨r₂, List.mem_range.mpr hr₂, rfl⟩
  have hmax := foldl_max_ge_of_mem (l := cs) (init := 0) hmem1
  have hmin := foldl_min_le_of_mem (l := cs) (init := rotC w 0) hmem2
  omega

/-- Paley/Legendre `p = 11` selector `[false, true, false, true, true, true, false, false, false, true, false]`
over `{11010, 10110}^{11} ++ [true, true, false]` (`58` bits, `35` ones, `gcd(58, 35) = 1`):
satisfies `Δ = 2`, strict spread `< 4`, `minRotHamming ≥ 12`, AND is symbolically killed by
Stage 1+2's `five_three_coprime_subshift_all_selectors_no_integer_cycle`! -/
def wLegendre58Sel : List Bool :=
  [false, true, false, true, true, true, false, false, false, true, false]

def wLegendre58 : List Bool := coprime5Word wLegendre58Sel

private theorem wLegendre58_basic :
    wLegendre58.length = 58 ∧ shortcutOnes wLegendre58 = 35 ∧ Nat.Coprime 58 35 ∧
    2 ^ 27 < cycleDen wLegendre58 := by
  set_option exponentiation.threshold 256 in decide

private theorem wLegendre58_delta_le : checkMyhillDeltaLeFast wLegendre58 2 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wLegendre58_delta_eq : checkExistsMyhillDeltaEq wLegendre58 2 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wLegendre58_spread : checkStrictSpreadLtFourFast wLegendre58 = true := by
  set_option maxRecDepth 8192 in set_option exponentiation.threshold 256 in decide

private theorem wLegendre58_min_ham : checkMinRotHammingGe wLegendre58 12 = true := by
  set_option maxRecDepth 8192 in decide

/-- **Symbolic Coprime Squeeze Refutation of `wLegendre58`:** `D ∤ drift` proved directly via
`five_three_coprime_subshift_all_selectors_no_integer_cycle` (zero brute-force divisibility needed). -/
theorem wLegendre58_no_integer_cycle_via_squeeze :
    ¬ (cycleDen wLegendre58 ∣ shortcutWordDrift wLegendre58) :=
  five_three_coprime_subshift_all_selectors_no_integer_cycle wLegendre58Sel (by decide)

/-! ### Asynchronous Unequal-Length `GL₂(ℤ)` Subshift `asyncWord85` (`{(8, 5), (5, 3)}^*`) -/

/-- `(8, 5)` asynchronous block `[1, 1, 0, 1, 0, 1, 1, 0]` (`3^5 < 2^8`). -/
def asyncBlk8 : List Bool := [true, true, false, true, false, true, true, false]

/-- `(5, 3)` asynchronous block `[1, 1, 0, 1, 0]` (`3^3 < 2^5`). -/
def asyncBlk5 : List Bool := [true, true, false, true, false]

/-- Variable-length concatenation over `{asyncBlk5, asyncBlk8}^*` (`8 * 3 - 5 * 5 = -1`,
unimodular `GL₂(ℤ)` block basis). -/
def asyncWord85 : List Bool → List Bool
  | [] => []
  | b :: bs => (if b then asyncBlk8 else asyncBlk5) ++ asyncWord85 bs

private def asyncBlk (b : Bool) : List Bool := if b then asyncBlk8 else asyncBlk5

private theorem asyncBlk_specs :
    asyncBlk8.length = 8 ∧ shortcutOnes asyncBlk8 = 5 ∧ 3 ^ 5 < 2 ^ 8 ∧
    asyncBlk5.length = 5 ∧ shortcutOnes asyncBlk5 = 3 ∧ 3 ^ 3 < 2 ^ 5 := by
  decide

theorem asyncWord85_length (s : List Bool) :
    (asyncWord85 s).length = 8 * s.count true + 5 * s.count false := by
  induction s with
  | nil => simp [asyncWord85]
  | cons b bs ih =>
    cases b <;> simp only [asyncWord85, Bool.false_eq_true, ↓reduceIte, List.length_append,
      asyncBlk_specs.1, asyncBlk_specs.2.2.2.1, ih, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false)] <;> ring

theorem asyncWord85_shortcutOnes (s : List Bool) :
    shortcutOnes (asyncWord85 s) = 5 * s.count true + 3 * s.count false := by
  induction s with
  | nil => simp [asyncWord85, shortcutOnes]
  | cons b bs ih =>
    cases b <;> simp only [asyncWord85, Bool.false_eq_true, ↓reduceIte, shortcutOnes_append,
      asyncBlk_specs.2.1, asyncBlk_specs.2.2.2.2.1, ih, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false)] <;> ring

private theorem asyncWord85_len_ge_five {s : List Bool} (hs : s ≠ []) :
    5 ≤ (asyncWord85 s).length := by
  cases s with
  | nil => contradiction
  | cons b bs =>
    cases b <;> simp only [asyncWord85, Bool.false_eq_true, ↓reduceIte, List.length_append,
      asyncBlk_specs.1, asyncBlk_specs.2.2.2.1] <;> omega

private theorem list_getElem_append_nine (u v : List Bool) (hu : u.length = 10) :
    (u ++ v)[9]! = u[9]! := by
  have hlt : 9 < u.length := by omega
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_left hlt]

/-- Global prefix-code injectivity of `asyncWord85 : List Bool → List Bool` across ALL lengths:
separated at bit position `9` whenever first blocks differ! -/
-- [Manuscript: Section 5, Theorem 5.1(1) (thm:async-barriers)]
theorem asyncWord85_injective : Function.Injective asyncWord85 := by
  intro u v huv
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      have h5 := asyncWord85_len_ge_five (s := b :: bs) (by simp)
      have hlen := congrArg List.length huv
      change 0 = (asyncWord85 (b :: bs)).length at hlen
      omega
  | cons a as ih =>
    cases v with
    | nil =>
      have h5 := asyncWord85_len_ge_five (s := a :: as) (by simp)
      have hlen := congrArg List.length huv
      change (asyncWord85 (a :: as)).length = 0 at hlen
      omega
    | cons b bs =>
      cases a <;> cases b
      · change asyncBlk5 ++ asyncWord85 as = asyncBlk5 ++ asyncWord85 bs at huv
        exact congrArg (false :: ·) (ih (List.append_cancel_left huv))
      · exfalso
        change asyncBlk5 ++ asyncWord85 as = asyncBlk8 ++ asyncWord85 bs at huv
        cases as with
        | nil =>
          have hlen := congrArg List.length huv
          change (asyncBlk5 ++ []).length = (asyncBlk8 ++ asyncWord85 bs).length at hlen
          rw [List.append_nil, List.length_append, asyncBlk_specs.1, asyncBlk_specs.2.2.2.1] at hlen
          omega
        | cons c cs =>
          cases bs with
          | nil =>
            have h5c := asyncWord85_len_ge_five (s := c :: cs) (by simp)
            have hlen := congrArg List.length huv
            change (asyncBlk5 ++ asyncWord85 (c :: cs)).length = (asyncBlk8 ++ []).length at hlen
            rw [List.append_nil, List.length_append, asyncBlk_specs.1, asyncBlk_specs.2.2.2.1] at hlen
            omega
          | cons d ds =>
            have h9 := congrArg (fun l : List Bool => l[9]!) huv
            have hL : (asyncBlk5 ++ asyncWord85 (c :: cs))[9]! = false := by
              cases c
              · change ((asyncBlk5 ++ asyncBlk5) ++ asyncWord85 cs)[9]! = false
                rw [list_getElem_append_nine _ _ (by decide)]; decide
              · have h13 : (asyncBlk5 ++ asyncBlk8).length = 13 := by decide
                change ((asyncBlk5 ++ asyncBlk8) ++ asyncWord85 cs)[9]! = false
                simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : 9 < (asyncBlk5 ++ asyncBlk8).length)]
                decide
            have hR : (asyncBlk8 ++ asyncWord85 (d :: ds))[9]! = true := by
              cases d
              · have h13 : (asyncBlk8 ++ asyncBlk5).length = 13 := by decide
                change ((asyncBlk8 ++ asyncBlk5) ++ asyncWord85 ds)[9]! = true
                simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : 9 < (asyncBlk8 ++ asyncBlk5).length)]
                decide
              · have h16 : (asyncBlk8 ++ asyncBlk8).length = 16 := by decide
                change ((asyncBlk8 ++ asyncBlk8) ++ asyncWord85 ds)[9]! = true
                simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : 9 < (asyncBlk8 ++ asyncBlk8).length)]
                decide
            rw [hL, hR] at h9
            contradiction
      · exfalso
        change asyncBlk8 ++ asyncWord85 as = asyncBlk5 ++ asyncWord85 bs at huv
        cases as with
        | nil =>
          cases bs with
          | nil =>
            have hlen := congrArg List.length huv
            change (asyncBlk8 ++ []).length = (asyncBlk5 ++ []).length at hlen
            rw [List.append_nil, List.append_nil, asyncBlk_specs.1, asyncBlk_specs.2.2.2.1] at hlen
            omega
          | cons d ds =>
            have h5d := asyncWord85_len_ge_five (s := d :: ds) (by simp)
            have hlen := congrArg List.length huv
            change (asyncBlk8 ++ []).length = (asyncBlk5 ++ asyncWord85 (d :: ds)).length at hlen
            rw [List.append_nil, List.length_append, asyncBlk_specs.1, asyncBlk_specs.2.2.2.1] at hlen
            omega
        | cons c cs =>
          cases bs with
          | nil =>
            have h5c := asyncWord85_len_ge_five (s := c :: cs) (by simp)
            have hlen := congrArg List.length huv
            change (asyncBlk8 ++ asyncWord85 (c :: cs)).length = (asyncBlk5 ++ []).length at hlen
            rw [List.append_nil, List.length_append, asyncBlk_specs.1, asyncBlk_specs.2.2.2.1] at hlen
            omega
          | cons d ds =>
            have h9 := congrArg (fun l : List Bool => l[9]!) huv
            have hL : (asyncBlk8 ++ asyncWord85 (c :: cs))[9]! = true := by
              cases c
              · have h13 : (asyncBlk8 ++ asyncBlk5).length = 13 := by decide
                change ((asyncBlk8 ++ asyncBlk5) ++ asyncWord85 cs)[9]! = true
                simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : 9 < (asyncBlk8 ++ asyncBlk5).length)]
                decide
              · have h16 : (asyncBlk8 ++ asyncBlk8).length = 16 := by decide
                change ((asyncBlk8 ++ asyncBlk8) ++ asyncWord85 cs)[9]! = true
                simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : 9 < (asyncBlk8 ++ asyncBlk8).length)]
                decide
            have hR : (asyncBlk5 ++ asyncWord85 (d :: ds))[9]! = false := by
              cases d
              · change ((asyncBlk5 ++ asyncBlk5) ++ asyncWord85 ds)[9]! = false
                rw [list_getElem_append_nine _ _ (by decide)]; decide
              · have h13 : (asyncBlk5 ++ asyncBlk8).length = 13 := by decide
                change ((asyncBlk5 ++ asyncBlk8) ++ asyncWord85 ds)[9]! = false
                simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : 9 < (asyncBlk5 ++ asyncBlk8).length)]
                decide
            rw [hL, hR] at h9
            contradiction
      · change asyncBlk8 ++ asyncWord85 as = asyncBlk8 ++ asyncWord85 bs at huv
        exact congrArg (true :: ·) (ih (List.append_cancel_left huv))

theorem asyncWord85_specs (s : List Bool) (hs : s ≠ []) :
    (asyncWord85 s).length = 8 * s.count true + 5 * s.count false ∧
    shortcutOnes (asyncWord85 s) = 5 * s.count true + 3 * s.count false ∧
    3 ^ shortcutOnes (asyncWord85 s) < 2 ^ (asyncWord85 s).length ∧
    (Nat.Coprime (s.count true) (s.count false) →
      Nat.Coprime (asyncWord85 s).length (shortcutOnes (asyncWord85 s))) := by
  have hlen := asyncWord85_length s
  have hones := asyncWord85_shortcutOnes s
  have hpos_sum : 1 ≤ s.count true + s.count false := by
    cases s with
    | nil => contradiction
    | cons b bs => cases b <;> simp <;> omega
  have hpow8 : ∀ c₁, 3 ^ (5 * c₁) ≤ 2 ^ (8 * c₁) := fun c₁ => by
    have hp : (3 ^ 5) ^ c₁ ≤ (2 ^ 8) ^ c₁ := Nat.pow_le_pow_left asyncBlk_specs.2.2.1.le c₁
    simpa [Nat.pow_mul] using hp
  have hpow5 : ∀ c₀, 3 ^ (3 * c₀) ≤ 2 ^ (5 * c₀) := fun c₀ => by
    have hp : (3 ^ 3) ^ c₀ ≤ (2 ^ 5) ^ c₀ := Nat.pow_le_pow_left asyncBlk_specs.2.2.2.2.2.le c₀
    simpa [Nat.pow_mul] using hp
  have hlt : 3 ^ shortcutOnes (asyncWord85 s) < 2 ^ (asyncWord85 s).length := by
    rw [hlen, hones, pow_add, pow_add]
    rcases (by omega : 1 ≤ s.count true ∨ 1 ≤ s.count false) with hc1 | hc0
    · have h1 : 3 ^ (5 * s.count true) < 2 ^ (8 * s.count true) := by
        have hp : (3 ^ 5) ^ s.count true < (2 ^ 8) ^ s.count true :=
          Nat.pow_lt_pow_left asyncBlk_specs.2.2.1 (by omega)
        simpa [Nat.pow_mul] using hp
      calc 3 ^ (5 * s.count true) * 3 ^ (3 * s.count false)
          < 2 ^ (8 * s.count true) * 3 ^ (3 * s.count false) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
        _ ≤ 2 ^ (8 * s.count true) * 2 ^ (5 * s.count false) :=
            Nat.mul_le_mul_left _ (hpow5 _)
    · have h0 : 3 ^ (3 * s.count false) < 2 ^ (5 * s.count false) := by
        have hp : (3 ^ 3) ^ s.count false < (2 ^ 5) ^ s.count false :=
          Nat.pow_lt_pow_left asyncBlk_specs.2.2.2.2.2 (by omega)
        simpa [Nat.pow_mul] using hp
      calc 3 ^ (5 * s.count true) * 3 ^ (3 * s.count false)
          < 3 ^ (5 * s.count true) * 2 ^ (5 * s.count false) :=
            Nat.mul_lt_mul_of_pos_left h0 (Nat.pow_pos (by decide))
        _ ≤ 2 ^ (8 * s.count true) * 2 ^ (5 * s.count false) :=
            Nat.mul_le_mul_right _ (hpow8 _)
  refine ⟨hlen, hones, hlt, ?_⟩
  intro hcop
  rw [hlen, hones, Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  set g := Nat.gcd (8 * s.count true + 5 * s.count false) (5 * s.count true + 3 * s.count false)
  have hg1 : (g : ℤ) ∣ (s.count true : ℤ) := by
    have hz : (g : ℤ) ∣ (5 : ℤ) * ((5 * s.count true + 3 * s.count false : ℕ) : ℤ) -
        (3 : ℤ) * ((8 * s.count true + 5 * s.count false : ℕ) : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    have heq : (5 : ℤ) * ((5 * s.count true + 3 * s.count false : ℕ) : ℤ) -
        (3 : ℤ) * ((8 * s.count true + 5 * s.count false : ℕ) : ℤ) = (s.count true : ℤ) := by
      push_cast; ring
    rwa [heq] at hz
  have hg0 : (g : ℤ) ∣ (s.count false : ℤ) := by
    have hz : (g : ℤ) ∣ (5 : ℤ) * ((8 * s.count true + 5 * s.count false : ℕ) : ℤ) -
        (8 : ℤ) * ((5 * s.count true + 3 * s.count false : ℕ) : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
    have heq : (5 : ℤ) * ((8 * s.count true + 5 * s.count false : ℕ) : ℤ) -
        (8 : ℤ) * ((5 * s.count true + 3 * s.count false : ℕ) : ℤ) = (s.count false : ℤ) := by
      push_cast; ring
    rwa [heq] at hz
  have hg1n : g ∣ s.count true := Int.natCast_dvd.mp hg1
  have hg0n : g ∣ s.count false := Int.natCast_dvd.mp hg0
  exact Nat.dvd_trans (Nat.dvd_gcd hg1n hg0n) (by rw [hcop.gcd_eq_one])

/-- Concrete `70`-bit asynchronous interleaved `{asyncBlk8, asyncBlk5}^*` ghost witness
(`S = 70, A = 43, gcd(70, 43) = 1`, `Δ_k = 2`, strict spread `< 4`, `minRotHamming ≥ 10`). -/
def wAsync70 : List Bool :=
  asyncWord85 [true, true, true, false, false, false, false, false, true, false, true]

private theorem wAsync70_basic :
    wAsync70.length = 70 ∧ shortcutOnes wAsync70 = 43 ∧ Nat.Coprime 70 43 ∧
    2 ^ 27 < cycleDen wAsync70 ∧
    ¬ (cycleDen wAsync70 ∣ shortcutWordDrift wAsync70) := by
  set_option exponentiation.threshold 256 in decide

private theorem wAsync70_delta_le : checkMyhillDeltaLeFast wAsync70 2 = true := by
  set_option maxRecDepth 16384 in decide

private theorem wAsync70_delta_eq : checkExistsMyhillDeltaEq wAsync70 2 = true := by
  set_option maxRecDepth 16384 in decide

private theorem wAsync70_spread : checkStrictSpreadLtFourFast wAsync70 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 256 in decide

private theorem wAsync70_min_ham : checkMinRotHammingGe wAsync70 10 = true := by
  set_option maxRecDepth 16384 in decide

/-- **Barrier `B-66` (`positive_entropy_delta_two_self_shift_barrier`):**
scoped strictly against **raw self-shift Hamming distance / bounded-`k`-swap criteria** inside the
`Δ(w) ≤ 2` and narrow-spread (`≤ 4`) frontier:
1. For **every** `K_max : ℕ`, a `2^27 < cycleDen w` `SpreadLe 61 20` word `blocksWord (golombSel (K_max + 2))`
   whose Hamming distance from **EVERY** non-trivial cyclic shift `rotateWordLeft r w` exceeds `2 * K_max`
   (though synchronous subshifts ARE excluded by `blocksWord_all_selectors_no_integer_cycle`);
2. The `58`-bit Paley ghost `wLegendre58` (`Nat.Coprime 58 35`, `D > 2^27`, `Δ_k = 2`, spread `< 4`,
   `12 ≤ hammingDist` across all `57` non-trivial shifts — killed symbolically by
   `five_three_coprime_subshift_all_selectors_no_integer_cycle`);
3. The globally injective unequal-length asynchronous `GL₂(ℤ)` subshift `asyncWord85` (`{(8, 5), (5, 3)}^*`,
   evading fixed-stride `selPoly`) together with its explicit `70`-bit witness `wAsync70`
   (`Nat.Coprime 70 43`, `2^27 < cycleDen`, `Δ_k = 2`, spread `< 4`, `min_rot_hamming ≥ 10`, `D ∤ drift`). -/
theorem positive_entropy_delta_two_self_shift_barrier :
    (∀ K_max : ℕ, ∃ w : List Bool,
      3 ^ shortcutOnes w < 2 ^ w.length ∧
      2 ^ 27 < cycleDen w ∧
      CycleSteps w ∧
      SpreadLe 61 20 w ∧
      ∀ r, 1 ≤ r → r < w.length → 2 * K_max < hammingDist w (rotateWordLeft r w)) ∧
    (wLegendre58.length = 58 ∧
      shortcutOnes wLegendre58 = 35 ∧
      Nat.Coprime 58 35 ∧
      2 ^ 27 < cycleDen wLegendre58 ∧
      (∀ k r₁ r₂, k < 58 → r₁ < 58 → r₂ < 58 →
        spanWeight (bitAt wLegendre58) k r₁ ≤ spanWeight (bitAt wLegendre58) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 58 ∧ r₁ < 58 ∧ r₂ < 58 ∧
        spanWeight (bitAt wLegendre58) k r₁ = spanWeight (bitAt wLegendre58) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 58 → r₂ < 58 → rotC wLegendre58 r₁ < 4 * rotC wLegendre58 r₂) ∧
      (∀ r, 1 ≤ r → r < 58 → 12 ≤ hammingDist wLegendre58 (rotateWordLeft r wLegendre58)) ∧
      ¬ (cycleDen wLegendre58 ∣ shortcutWordDrift wLegendre58)) ∧
    (Function.Injective asyncWord85 ∧
      (∀ s : List Bool, s ≠ [] →
        3 ^ shortcutOnes (asyncWord85 s) < 2 ^ (asyncWord85 s).length ∧
        (Nat.Coprime (s.count true) (s.count false) →
          Nat.Coprime (asyncWord85 s).length (shortcutOnes (asyncWord85 s)))) ∧
      wAsync70.length = 70 ∧
      shortcutOnes wAsync70 = 43 ∧
      Nat.Coprime 70 43 ∧
      2 ^ 27 < cycleDen wAsync70 ∧
      (∀ k r₁ r₂, k < 70 → r₁ < 70 → r₂ < 70 →
        spanWeight (bitAt wAsync70) k r₁ ≤ spanWeight (bitAt wAsync70) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 70 ∧ r₁ < 70 ∧ r₂ < 70 ∧
        spanWeight (bitAt wAsync70) k r₁ = spanWeight (bitAt wAsync70) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 70 → r₂ < 70 → rotC wAsync70 r₁ < 4 * rotC wAsync70 r₂) ∧
      (∀ r, 1 ≤ r → r < 70 → 10 ≤ hammingDist wAsync70 (rotateWordLeft r wAsync70)) ∧
      ¬ (cycleDen wAsync70 ∣ shortcutWordDrift wAsync70)) := by
  obtain ⟨hwL, hwA, hwC, hwD⟩ := wLegendre58_basic
  obtain ⟨haL, haA, haC, haD, haND⟩ := wAsync70_basic
  refine ⟨fun K_max => ⟨blocksWord (golombSel (K_max + 2)), blocksWord_golomb_all_shifts_gt K_max⟩,
    ?_, ?_⟩
  · refine ⟨hwL, hwA, hwC, hwD, ?_, ?_, ?_, ?_, wLegendre58_no_integer_cycle_via_squeeze⟩
    · rw [← hwL]; exact checkMyhillDeltaLeFast_sound wLegendre58_delta_le
    · rw [← hwL]; exact checkExistsMyhillDeltaEq_sound wLegendre58_delta_eq
    · rw [← hwL]; exact checkStrictSpreadLtFourFast_sound wLegendre58_spread
    · intro r hr1 hr
      exact checkMinRotHammingGe_sound wLegendre58_min_ham r hr1 (by rw [hwL]; exact hr)
  · refine ⟨asyncWord85_injective, fun s hs =>
        ⟨(asyncWord85_specs s hs).2.2.1, (asyncWord85_specs s hs).2.2.2⟩,
      haL, haA, haC, haD, ?_, ?_, ?_, ?_, haND⟩
    · rw [← haL]; exact checkMyhillDeltaLeFast_sound wAsync70_delta_le
    · rw [← haL]; exact checkExistsMyhillDeltaEq_sound wAsync70_delta_eq
    · rw [← haL]; exact checkStrictSpreadLtFourFast_sound wAsync70_spread
    · intro r hr1 hr
      exact checkMinRotHammingGe_sound wAsync70_min_ham r hr1 (by rw [haL]; exact hr)

/-- Non-vacuity (`> 2^27`) and 5-foil verification:
1. `blocksWord (golombSel 2)` (`648` bits, `SpreadLe 61 20`, `2^27 < cycleDen`, Stage 1 non-cycle);
2. `wLegendre58` (`D = 2^58 - 3^35 > 2^27`, killed by coprime stammer–selector squeeze);
3. `wAsync70` (`D = 2^70 - 3^43 > 2^27`, asynchronous unequal-length frontier);
4. `3n - 1` at `5` (`2^3 < 3^2`);
5. `5n + 1` at `13` (`2^10 - 5^3 = 899`);
6. `3n + 13` at `211` (`13 ∣ 13 * 5`). -/
example :
    (2 ^ 27 < cycleDen (blocksWord (golombSel 2))) ∧
    ¬ (cycleDen (blocksWord (golombSel 2)) ∣ shortcutWordDrift (blocksWord (golombSel 2))) ∧
    (2 ^ 27 < cycleDen wLegendre58 ∧ ¬ (cycleDen wLegendre58 ∣ shortcutWordDrift wLegendre58)) ∧
    (2 ^ 27 < cycleDen wAsync70 ∧ ¬ (cycleDen wAsync70 ∣ shortcutWordDrift wAsync70)) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899) ∧
    (13 ∣ 13 * 5) := by
  have hadm := blocksWord_admissible (golombSel 2) (by decide)
  exact ⟨hadm.2.2.2, blocksWord_all_selectors_no_integer_cycle (golombSel 2) (by decide),
    ⟨wLegendre58_basic.2.2.2, wLegendre58_no_integer_cycle_via_squeeze⟩,
    ⟨wAsync70_basic.2.2.2.1, wAsync70_basic.2.2.2.2⟩,
    by decide, by decide, by decide⟩

end CollatzSynthesis.PositiveEntropyDeltaTwoBarrier

#print axioms CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.blocksWord_all_selectors_no_integer_cycle
#print axioms CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.blocksWord_golomb_all_shifts_gt
#print axioms CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.wLegendre58_no_integer_cycle_via_squeeze
#print axioms CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.asyncWord85_injective
#print axioms CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.asyncWord85_specs
#print axioms CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.positive_entropy_delta_two_self_shift_barrier
