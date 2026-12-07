/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.Track31WeightedDFTCore
import PostTaoBridge.SyracuseSameKCollisionCore

/-!
# Campaign 16 Phase 3 (Part 1A): Pre-Exhaustion Coset Preimage Bound & `negBinProb` Tail Core

Establishes the integer-to-modular preimage bound and Negative-Binomial point-mass bounds:

1. **`syracuseTupleC_le_len_mul_pow` & `preExhaustion_hit_bin_and_contraction`:**
   Universal list bound `syracuseTupleC ks ≤ ks.length * 3 ^ ks.length * 2 ^ ks.sum`, guaranteeing
   both `Nat.iterate syrOddStep s x ≤ x` and `inHarmonicBin K s a (Nat.iterate syrOddStep s x)`.
2. **`shell_preimage_card_le_jointLaw`:**
   20-line `InjOn (syrHalvingTuple s)` preimage bound
   `#{x ∈ oddDyadicShell (K + 1) | sum = a ∧ T_Syr^s(x) = y} ≤ 2^a * syrTupleJointLaw s M a (y : ZMod (3^s))`.
3. **`syrSliceQ_eq_negBinProb`, `negBinProb_peak_le_inv_sqrt`, & `negBinProb_cubic_tail`:**
   Stars-and-bars identity, unimodality, Wallis peak `≤ 1 / √s`, and `V = 2` cubic tail `≤ 54 * s / Δ^3`.
-/

namespace PostTaoBridge.PreExhaustionCosetDriftWeight

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

/-- Pre-exhaustion step window `W_K`: `{0}` for `K < 2000`, `Icc (K / 10) (3 * K / 10)` for `K ≥ 2000`. -/
def preExhaustionWindow (K : ℕ) : Finset ℕ :=
  if K < 2000 then {0} else Finset.Icc (K / 10) ((3 * K) / 10)

/-- Widened harmonic target bin predicate `3^s * 2^(K - a) ≤ y < 4 * 3^s * 2^(K - a)`. -/
def inHarmonicBin (K s a y : ℕ) : Prop :=
  3 ^ s * 2 ^ (K - a) ≤ y ∧ y < 4 * 3 ^ s * 2 ^ (K - a)

instance instDecidableInHarmonicBin (K s a y : ℕ) : Decidable (inHarmonicBin K s a y) := by
  unfold inHarmonicBin; infer_instance

/-- Joint `(s, a)` Radon-Nikodym convex drift weight `ω_{K, s, a}(y)`. -/
def driftWeight (K s a y : ℕ) : ℝ :=
  if inHarmonicBin K s a y then
    (4 * logNorm (2 ^ (K + 1) - 1) / ((preExhaustionWindow K).card : ℝ)) *
      syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
  else 0

/-! ## 1. Universal `syracuseTupleC` Ceiling, Target Bin Containment, & `InjOn` Preimage Bound -/

/-- Universal height ceiling `syracuseTupleC ks ≤ ks.length * 3 ^ ks.length * 2 ^ ks.sum`. -/
theorem syracuseTupleC_le_len_mul_pow (ks : List ℕ) :
    syracuseTupleC ks ≤ ks.length * 3 ^ ks.length * 2 ^ ks.sum := by
  induction ks with
  | nil => simp [syracuseTupleC]
  | cons c rest ih =>
    simp only [syracuseTupleC, List.length_cons, List.sum_cons]
    have h1 : 3 ^ rest.length ≤ 1 * 3 ^ rest.length * 2 ^ (c + rest.sum) := by
      rw [one_mul]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : 2 ^ c * syracuseTupleC rest ≤ rest.length * 3 ^ rest.length * 2 ^ (c + rest.sum) := by
      calc 2 ^ c * syracuseTupleC rest
          ≤ 2 ^ c * (rest.length * 3 ^ rest.length * 2 ^ rest.sum) := Nat.mul_le_mul_left _ ih
        _ = rest.length * 3 ^ rest.length * 2 ^ (c + rest.sum) := by rw [pow_add]; ring
    calc 3 ^ rest.length + 2 ^ c * syracuseTupleC rest
        ≤ (rest.length + 1) * 3 ^ rest.length * 2 ^ (c + rest.sum) := by linarith
      _ ≤ (rest.length + 1) * 3 ^ (rest.length + 1) * 2 ^ (c + rest.sum) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

/-- For `2000 ≤ K`, `x ∈ oddDyadicShell (K + 1)`, `s ∈ preExhaustionWindow K`, and
    `a = (syrHalvingTuple s x).sum ∈ canonicalDriftSlice s`, the `s`-step Syracuse iterate
    contracts (`T_Syr^s(x) ≤ x`) and lands in `inHarmonicBin K s a`. -/
theorem preExhaustion_hit_bin_and_contraction {K x s : ℕ} (hK : 2000 ≤ K)
    (hx : x ∈ oddDyadicShell (K + 1)) (hs : s ∈ preExhaustionWindow K)
    (ha : (syrHalvingTuple s x).sum ∈ canonicalDriftSlice s) :
    let a := (syrHalvingTuple s x).sum
    let y := Nat.iterate syrOddStep s x
    1 ≤ y ∧ y % 2 = 1 ∧ y ≤ x ∧ inHarmonicBin K s a y := by
  intro a y
  have hK_not : ¬ K < 2000 := by omega
  simp only [preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs
  have ha_flt := Finset.mem_filter.mp ha
  have ha_lt : a < 3 * s + 1 := Finset.mem_range.mp ha_flt.1
  have h7s : 7 * s ≤ 4 * a := ha_flt.2.1
  have h4a : 4 * a ≤ 9 * s := ha_flt.2.2
  have hx_flt := Finset.mem_filter.mp hx
  have hx_ico := Finset.mem_Ico.mp hx_flt.1
  simp only [Nat.add_sub_cancel] at hx_ico
  have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow K 2 (by decide)) hx_ico.1
  have hy_pos : 1 ≤ y := iterate_syrOddStep_pos hx_pos
  have hy_odd : y % 2 = 1 := by
    have hodd_iter : ∀ t z, 1 ≤ z → z % 2 = 1 → Nat.iterate syrOddStep t z % 2 = 1 := by
      intro t; induction t with
      | zero => intro z _ hz; exact hz
      | succ t ih => intro z hz1 hzo; rw [Function.iterate_succ_apply]; exact ih _ (syrOddStep_pos hz1) (syrOddStep_odd hz1)
    exact hodd_iter s x hx_pos hx_flt.2
  have haff : 2 ^ a * y = 3 ^ s * x + syracuseTupleC (syrHalvingTuple s x) :=
    syracuse_word_affine_identity s x hx_pos
  have ha_le_K : a ≤ K := by omega
  have hs_lt_pow : s < 2 ^ (K - a) :=
    lt_trans (by omega : s < K - a) Nat.lt_two_pow_self
  have hC_lt : syracuseTupleC (syrHalvingTuple s x) < 3 ^ s * 2 ^ K := by
    have hC_le := syracuseTupleC_le_len_mul_pow (syrHalvingTuple s x)
    rw [syrHalvingTuple_length] at hC_le
    calc syracuseTupleC (syrHalvingTuple s x)
        ≤ s * 3 ^ s * 2 ^ a := hC_le
      _ < 2 ^ (K - a) * 3 ^ s * 2 ^ a :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hs_lt_pow (by positivity)) (by positivity)
      _ = 3 ^ s * 2 ^ K := by
          rw [mul_comm (2 ^ (K - a)) (3 ^ s), mul_assoc, ← pow_add, Nat.sub_add_cancel ha_le_K]
  have h23_le : 2 * 3 ^ s ≤ 2 ^ a := by
    have h5 : (2 * 3 ^ s) ^ 5 ≤ (2 ^ a) ^ 5 := by
      calc (2 * 3 ^ s) ^ 5 = 2 ^ 5 * (3 ^ 5) ^ s := by
            rw [mul_pow, ← pow_mul, mul_comm s 5, pow_mul]
        _ ≤ 2 ^ 5 * (2 ^ 8) ^ s :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) s)
        _ = 2 ^ (8 * s + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ 2 ^ (5 * a) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ a) ^ 5 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h5
  have hy_le_x : y ≤ x := by
    have hmul : 2 ^ a * y < 2 ^ a * x := by
      calc 2 ^ a * y = 3 ^ s * x + syracuseTupleC (syrHalvingTuple s x) := haff
        _ < 3 ^ s * x + 3 ^ s * 2 ^ K := Nat.add_lt_add_left hC_lt _
        _ ≤ 3 ^ s * x + 3 ^ s * x := Nat.add_le_add_left (Nat.mul_le_mul_left _ hx_ico.1) _
        _ = (2 * 3 ^ s) * x := by ring
        _ ≤ 2 ^ a * x := Nat.mul_le_mul_right x h23_le
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ a)).mp hmul |>.le
  have hlo : 3 ^ s * 2 ^ (K - a) ≤ y := by
    have hmul : 2 ^ a * (3 ^ s * 2 ^ (K - a)) ≤ 2 ^ a * y := by
      calc 2 ^ a * (3 ^ s * 2 ^ (K - a))
          = 3 ^ s * (2 ^ a * 2 ^ (K - a)) := by ring
        _ = 3 ^ s * 2 ^ K := by rw [← pow_add, Nat.add_sub_cancel' ha_le_K]
        _ ≤ 3 ^ s * x := Nat.mul_le_mul_left _ hx_ico.1
        _ ≤ 2 ^ a * y := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < 2 ^ a)
  have hhi : y < 4 * 3 ^ s * 2 ^ (K - a) := by
    have hmul : 2 ^ a * y < 2 ^ a * (4 * 3 ^ s * 2 ^ (K - a)) := by
      calc 2 ^ a * y = 3 ^ s * x + syracuseTupleC (syrHalvingTuple s x) := haff
        _ < 3 ^ s * 2 ^ (K + 1) + 3 ^ s * 2 ^ K :=
            Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hx_ico.2.le) hC_lt
        _ = 3 * 3 ^ s * 2 ^ K := by rw [pow_succ]; ring
        _ < 4 * 3 ^ s * 2 ^ K := by
            have : 0 < 3 ^ s * 2 ^ K := by positivity
            linarith
        _ = 2 ^ a * (4 * 3 ^ s * 2 ^ (K - a)) := by
            have : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le_K]
            rw [this]; ring
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ a)).mp hmul
  exact ⟨hy_pos, hy_odd, hy_le_x, hlo, hhi⟩

/-- **20-Line `InjOn (syrHalvingTuple s)` Preimage Bound (`shell_preimage_card_le_jointLaw`):**
    For `1 ≤ s`, `a ≤ M`, and any `K, y : ℕ`, the number of seeds in `oddDyadicShell (K + 1)`
    with `(syrHalvingTuple s x).sum = a` and `T_Syr^s(x) = y` is at most
    `2 ^ a * syrTupleJointLaw s M a (y : ZMod (3 ^ s))`. -/
theorem shell_preimage_card_le_jointLaw (K s M a y : ℕ) (hs : 1 ≤ s) (ha : a ≤ M) :
    ((((oddDyadicShell (K + 1)).filter
        (fun x => (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)).card : ℝ)) ≤
      (2 : ℝ) ^ a * syrTupleJointLaw s M a (y : ZMod (3 ^ s)) := by
  let Pre := (oddDyadicShell (K + 1)).filter
    (fun x => (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)
  let Tgt := (posTuplesLe s M).filter
    (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = (y : ZMod (3 ^ s)))
  have hmaps : Set.MapsTo (syrHalvingTuple s) (Pre : Set ℕ) (Tgt : Set (List ℕ)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_sh, hsum, hy_eq⟩
    rcases Finset.mem_filter.mp hx_sh with ⟨hx_ico, hx_odd⟩
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ 2 (by decide)) (Finset.mem_Ico.mp hx_ico).1
    refine Finset.mem_filter.mpr ⟨(posTuplesLe_mem_iff s M _).mpr
      ⟨syrHalvingTuple_length s x, syrHalvingTuple_pos hx_pos hx_odd, hsum ▸ ha⟩, hsum, ?_⟩
    rw [← hy_eq, ← forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.2.1 s x hs hx_pos hx_odd]
  have hinj : Set.InjOn (syrHalvingTuple s) (Pre : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ htuple
    rcases Finset.mem_filter.mp hx₁ with ⟨hx₁_sh, hsum₁, hy₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx₂_sh, hsum₂, hy₂⟩
    have hx₁_pos : 1 ≤ x₁ := le_trans (Nat.one_le_pow _ 2 (by decide))
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁_sh).1).1
    have hx₂_pos : 1 ≤ x₂ := le_trans (Nat.one_le_pow _ 2 (by decide))
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂_sh).1).1
    have haff₁ := syracuse_word_affine_identity s x₁ hx₁_pos
    have haff₂ := syracuse_word_affine_identity s x₂ hx₂_pos
    rw [hsum₁, htuple, hy₁] at haff₁
    rw [hsum₂, hy₂] at haff₂
    have h3 : 3 ^ s * x₁ = 3 ^ s * x₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ s) h3
  have hcard : (Pre.card : ℝ) ≤ (Tgt.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card_of_injOn (syrHalvingTuple s) hmaps hinj
  have hlaw : syrTupleJointLaw s M a (y : ZMod (3 ^ s)) = (Tgt.card : ℝ) * (1 / 2 : ℝ) ^ a := by
    unfold syrTupleJointLaw
    change (∑ ks ∈ Tgt, (1 / 2 : ℝ) ^ ks.sum) = _
    rw [Finset.sum_congr rfl (fun ks hks => show (1 / 2 : ℝ) ^ ks.sum = (1 / 2 : ℝ) ^ a by
      rw [(Finset.mem_filter.mp hks).2.1]), Finset.sum_const, nsmul_eq_mul]
  rw [hlaw, show (2 : ℝ) ^ a * ((Tgt.card : ℝ) * (1 / 2 : ℝ) ^ a) =
    (Tgt.card : ℝ) * ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) by ring, ← mul_pow,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, mul_one]
  exact hcard

/-! ## 2. Stars-and-Bars `negBinProb`, Unimodality, Wallis Peak, & `V = 2` Cubic Tail -/

/-- Exact Negative-Binomial point mass `C(a - 1, s - 1) * 2^(-a)`. -/
def negBinProb (s a : ℕ) : ℝ :=
  (Nat.choose (a - 1) (s - 1) : ℝ) * (1 / 2 : ℝ) ^ a

private lemma preNB_succ_mul_choose (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => exact by simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc (k + 2) * Nat.choose (n + 2) (k + 2)
          = (k + 2) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) := by
            rw [Nat.choose_succ_succ]
        _ = (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) +
              (k + 2) * Nat.choose (n + 1) (k + 2) := by ring
        _ = (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) +
              (n + 1) * Nat.choose n (k + 1) := by rw [ih k, ih (k + 1)]
        _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 2) * Nat.choose (n + 1) (k + 1) := by rw [← Nat.choose_succ_succ]; ring

private lemma preNB_sub_mul_choose {n k : ℕ} (hk : k ≤ n) :
    (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := preNB_succ_mul_choose n k
    have hpas : (n + 1) * Nat.choose (n + 1) (k + 1) =
        (n + 1) * Nat.choose n (k + 1) + (k + 1) * Nat.choose (n + 1) (k + 1) := by
      calc (n + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) := by rw [Nat.choose_succ_succ]
        _ = (n + 1) * Nat.choose n (k + 1) + (n + 1) * Nat.choose n k := by ring
        _ = (n + 1) * Nat.choose n (k + 1) + (k + 1) * Nat.choose (n + 1) (k + 1) := by rw [← h1]
    have hsub : (n + 1 - (k + 1)) * Nat.choose (n + 1) (k + 1) +
        (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose (n + 1) (k + 1) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    exact Nat.add_right_cancel (hsub.trans hpas)

private lemma preNB_hockey_stick (m k : ℕ) :
    ∑ j ∈ Finset.range m, Nat.choose (j + k) k = Nat.choose (m + k) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_right_comm m 1 k, Nat.choose_succ_succ, add_comm]

private lemma preNB_boundedTuples_card_sum_eq {M s a : ℕ} (hs : 1 ≤ s)
    (hsa : s ≤ a) (haM : a ≤ M) :
    ((boundedTuples M s).filter (fun l => l.sum = a)).card = Nat.choose (a - 1) (s - 1) := by
  induction s generalizing a with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      have hset : (boundedTuples M 1).filter (fun l => l.sum = a) = {[a]} := by
        ext l
        simp only [Finset.mem_filter, mem_boundedTuples_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hlen, _⟩, hsum⟩
          cases l with
          | nil => simp at hlen
          | cons c rest =>
            cases rest with
            | nil => simp at hsum ⊢; exact hsum
            | cons _ _ => simp at hlen
        · rintro rfl; exact ⟨⟨rfl, fun x hx => by simp at hx; subst hx; omega⟩, by simp⟩
      rw [hset, Finset.card_singleton]; simp
    | succ s' =>
      set s₁ := s' + 1
      have hs₁_pos : 1 ≤ s₁ := by omega
      have hpart : (boundedTuples M (s₁ + 1)).filter (fun l => l.sum = a) =
          (Finset.Icc 1 (a - s₁)).biUnion fun c =>
            ((boundedTuples M s₁).filter (fun l' => l'.sum = a - c)).image (fun l' => c :: l') := by
        ext l
        simp only [Finset.mem_filter, mem_boundedTuples_iff, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hlen, hbd⟩, hsum⟩
          cases l with
          | nil => simp at hlen
          | cons c l' =>
            have hc := hbd c (by simp)
            have hl'_len : l'.length = s₁ := by simp at hlen; exact hlen
            have hl'_ge : s₁ ≤ l'.sum := by
              have h1 : ∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x) → u.length ≤ u.sum := by
                intro u hu; induction u with
                | nil => simp
                | cons b u ihu =>
                  simp only [List.length_cons, List.sum_cons]
                  have := hu b (by simp); have := ihu (fun x hx => hu x (by simp [hx])); omega
              rw [← hl'_len]; exact h1 l' fun x hx => (hbd x (by simp [hx])).1
            simp only [List.sum_cons] at hsum
            exact ⟨c, ⟨hc.1, by omega⟩, l', ⟨⟨hl'_len, fun x hx => hbd x (by simp [hx])⟩, by omega⟩, rfl⟩
        · rintro ⟨c, ⟨hc1, hca⟩, l', ⟨⟨hlen, hbd⟩, hsum'⟩, rfl⟩
          refine ⟨⟨by simp [hlen], fun x hx => ?_⟩, by simp [List.sum_cons]; omega⟩
          rcases List.mem_cons.mp hx with rfl | hm
          · exact ⟨hc1, by omega⟩
          · exact hbd x hm
      rw [hpart, Finset.card_biUnion]
      · have hterm : ∀ c ∈ Finset.Icc 1 (a - s₁),
            (((boundedTuples M s₁).filter (fun l' => l'.sum = a - c)).image (fun l' => c :: l')).card =
              Nat.choose (a - c - 1) (s₁ - 1) := by
          intro c hc
          rw [Finset.mem_Icc] at hc
          rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)]
          exact ih hs₁_pos (by omega) (by omega)
        rw [Finset.sum_congr rfl hterm]
        have hbij : ∑ c ∈ Finset.Icc 1 (a - s₁), Nat.choose (a - c - 1) (s₁ - 1) =
            ∑ j ∈ Finset.range (a - s₁), Nat.choose (j + (s₁ - 1)) (s₁ - 1) := by
          refine Finset.sum_nbij' (fun c => a - s₁ - c) (fun j => a - s₁ - j)
            (fun c hc => by rw [Finset.mem_Icc] at hc; exact Finset.mem_range.mpr (by omega))
            (fun j hj => by rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun c hc => by rw [Finset.mem_Icc] at hc; omega)
            (fun j hj => by rw [Finset.mem_range] at hj; omega)
            (fun c hc => by rw [Finset.mem_Icc] at hc; congr 1; omega)
        rw [hbij, preNB_hockey_stick (a - s₁) (s₁ - 1)]
        have h1 : a - s₁ + (s₁ - 1) = a - 1 := by omega
        have h2 : s₁ - 1 + 1 = s₁ := by omega
        rw [h1, h2]
        simp
      · intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr fun l h1 h2 => ?_
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hcons⟩
        injection hcons with hhd _; exact hne hhd.symm

theorem syrSliceQ_eq_negBinProb {s M a : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a) (haM : a ≤ M)
    (F : Finset ℕ) :
    syrSliceQ s F (syrTupleJointLaw s M) a = negBinProb s a := by
  rw [(syrSliceQ_eq_boundedTuples_and_geomReal s M a haM F).1,
    preNB_boundedTuples_card_sum_eq hs hsa haM]; rfl

private lemma preNB_negBinProb_step_ratio {s a : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a) :
    2 * ((a + 1 - s : ℕ) : ℝ) * negBinProb s (a + 1) = (a : ℝ) * negBinProb s a := by
  unfold negBinProb
  have habs := preNB_sub_mul_choose (n := a - 1) (k := s - 1) (by omega)
  rw [show a - 1 + 1 - (s - 1) = a + 1 - s by omega, show a - 1 + 1 = a by omega] at habs
  have habs_r : ((a + 1 - s : ℕ) : ℝ) * (Nat.choose a (s - 1) : ℝ) =
      (a : ℝ) * (Nat.choose (a - 1) (s - 1) : ℝ) := by exact_mod_cast habs
  calc 2 * ((a + 1 - s : ℕ) : ℝ) * ((Nat.choose a (s - 1) : ℝ) * (1 / 2 : ℝ) ^ (a + 1))
      = (((a + 1 - s : ℕ) : ℝ) * (Nat.choose a (s - 1) : ℝ)) * (2 * (1 / 2 : ℝ) ^ (a + 1)) := by ring
    _ = ((a : ℝ) * (Nat.choose (a - 1) (s - 1) : ℝ)) * (1 / 2 : ℝ) ^ a := by
        rw [habs_r, pow_succ']; ring
    _ = (a : ℝ) * ((Nat.choose (a - 1) (s - 1) : ℝ) * (1 / 2 : ℝ) ^ a) := by ring

private lemma preNB_negBinProb_mono_up {s a b : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2 * s - 1) :
    negBinProb s a ≤ negBinProb s b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have hrat := preNB_negBinProb_step_ratio hs (a := a + k) (by omega)
    have hcoeff : 2 * ((a + k + 1 - s : ℕ) : ℝ) ≤ ((a + k : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (a + k + 1 - s) ≤ a + k by omega)
    have hpos : (0 : ℝ) < 2 * ((a + k + 1 - s : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * (a + k + 1 - s) by omega)
    have hnn : 0 ≤ negBinProb s (a + k) := by unfold negBinProb; positivity
    have hmul : 2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k) ≤
        2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k + 1) := by
      calc 2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k)
          ≤ ((a + k : ℕ) : ℝ) * negBinProb s (a + k) := mul_le_mul_of_nonneg_right hcoeff hnn
        _ = 2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k + 1) := hrat.symm
    exact le_of_mul_le_mul_left hmul hpos

private lemma preNB_negBinProb_mono_down {s a b : ℕ} (hs : 1 ≤ s) (h2s : 2 * s - 1 ≤ a)
    (hab : a ≤ b) :
    negBinProb s b ≤ negBinProb s a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ (ih (by omega))
    have hrat := preNB_negBinProb_step_ratio hs (a := a + k) (by omega)
    have hcoeff : ((a + k : ℕ) : ℝ) ≤ 2 * ((a + k + 1 - s : ℕ) : ℝ) := by
      exact_mod_cast (show a + k ≤ 2 * (a + k + 1 - s) by omega)
    have hpos : (0 : ℝ) < 2 * ((a + k + 1 - s : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * (a + k + 1 - s) by omega)
    have hnn : 0 ≤ negBinProb s (a + k) := by unfold negBinProb; positivity
    have hmul : 2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k + 1) ≤
        2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k) := by
      calc 2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k + 1)
          = ((a + k : ℕ) : ℝ) * negBinProb s (a + k) := hrat
        _ ≤ 2 * ((a + k + 1 - s : ℕ) : ℝ) * negBinProb s (a + k) :=
            mul_le_mul_of_nonneg_right hcoeff hnn
    exact le_of_mul_le_mul_left hmul hpos

/-- Wallis peak bound `negBinProb s a ≤ 1 / √s` for all `1 ≤ s ≤ a`. -/
theorem negBinProb_peak_le_inv_sqrt {s a : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a) :
    negBinProb s a ≤ 1 / Real.sqrt (s : ℝ) := by
  have hwallis : ∀ m : ℕ, 1 ≤ m → (negBinProb m (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      unfold negBinProb; norm_num
    | succ m hm ih =>
      have hc1 := preNB_sub_mul_choose (n := 2 * m) (k := m) (by omega)
      rw [show 2 * m + 1 - m = m + 1 by omega] at hc1
      have hc2 := preNB_succ_mul_choose (2 * m - 1) (m - 1)
      rw [show m - 1 + 1 = m by omega, show 2 * m - 1 + 1 = 2 * m by omega] at hc2
      have hc2_div : Nat.choose (2 * m) m = 2 * Nat.choose (2 * m - 1) (m - 1) :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by linarith)
      rw [hc2_div] at hc1
      have hc1_r : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
          (2 * (2 * (m : ℝ) + 1)) * (Nat.choose (2 * m - 1) (m - 1) : ℝ) := by
        have hcast : (((m + 1) * Nat.choose (2 * m + 1) m : ℕ) : ℝ) =
            (((2 * m + 1) * (2 * Nat.choose (2 * m - 1) (m - 1)) : ℕ) : ℝ) :=
          by exact_mod_cast hc1
        push_cast at hcast; linarith
      have hstep_p : negBinProb (m + 1) (2 * (m + 1)) =
          negBinProb m (2 * m) * ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) := by
        unfold negBinProb
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega, pow_add (1 / 2 : ℝ) (2 * m) 2]
        have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hm1_ne]
        nlinarith [hc1_r]
      rw [hstep_p, mul_pow]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      calc (negBinProb m (2 * m)) ^ 2 * ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2
          ≤ (1 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 :=
            mul_le_mul_of_nonneg_right ih (sq_nonneg _)
        _ = (2 * (m : ℝ) + 1) / (4 * ((m : ℝ) + 1) ^ 2) := by
            field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity,
              show ((m : ℝ) + 1) ≠ 0 by positivity]; ring
        _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  by_cases hs1 : s = 1
  · subst hs1
    refine (preNB_negBinProb_mono_down (by decide) (by omega) hsa).trans ?_
    unfold negBinProb; norm_num
  · have hs2 : 2 ≤ s := by omega
    have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hmax : negBinProb s a ≤ negBinProb s (2 * s - 1) := by
      by_cases hle : a ≤ 2 * s - 1
      · exact preNB_negBinProb_mono_up hs hsa hle le_rfl
      · exact preNB_negBinProb_mono_down hs le_rfl (by omega)
    refine hmax.trans ?_
    have hrat := preNB_negBinProb_step_ratio hs (a := 2 * s - 1) (by omega)
    rw [show 2 * s - 1 + 1 - s = s by omega, show 2 * s - 1 + 1 = 2 * s by omega] at hrat
    set u : ℝ := ((2 * s - 1 : ℕ) : ℝ)
    have hu_eq : u = 2 * (s : ℝ) - 1 := by
      dsimp [u]; rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hu_pos : 0 < u := by linarith
    have hprod_sq : u ^ 2 * (negBinProb s (2 * s - 1)) ^ 2 ≤ u ^ 2 * (1 / Real.sqrt (s : ℝ)) ^ 2 := by
      calc u ^ 2 * (negBinProb s (2 * s - 1)) ^ 2
          = (u * negBinProb s (2 * s - 1)) ^ 2 := by ring
        _ = (2 * (s : ℝ) * negBinProb s (2 * s)) ^ 2 := by rw [← hrat]
        _ = 4 * (s : ℝ) ^ 2 * (negBinProb s (2 * s)) ^ 2 := by ring
        _ ≤ 4 * (s : ℝ) ^ 2 * (1 / (2 * (s : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hwallis s hs) (by positivity)
        _ ≤ u ^ 2 / (s : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hs_pos, hu_eq]
            have hcub : 0 ≤ ((s : ℝ) - 2) * (s : ℝ) ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg _)
            nlinarith
        _ = u ^ 2 * (1 / Real.sqrt (s : ℝ)) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt hs_pos.le, mul_one_div]
    have hsq := le_of_mul_le_mul_left hprod_sq (pow_pos hu_pos 2)
    exact (pow_le_pow_iff_left₀ (by unfold negBinProb; positivity) (by positivity)
      (by decide : 2 ≠ 0)).mp hsq

/-- Cubic tail bound `negBinProb s a ≤ 54 * s / Δ^3` from unimodality + `V = 2` central variance. -/
theorem negBinProb_cubic_tail {s a Δ : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a)
    (hΔ3 : 3 ≤ Δ) (hdev : Δ ≤ Int.natAbs ((a : ℤ) - 2 * (s : ℤ))) :
    negBinProb s a ≤ 54 * (s : ℝ) / ((Δ : ℝ) ^ 3) := by
  set h : ℕ := Δ / 3
  have hh1 : 1 ≤ h := by dsimp [h]; omega
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have h3h_ge : (Δ : ℝ) / 3 ≤ ((h + 1 : ℕ) : ℝ) := by
    have : Δ ≤ 3 * (h + 1) := by dsimp [h]; omega
    have hr : (Δ : ℝ) ≤ 3 * ((h + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h2s_cases : 2 * s + Δ ≤ a ∨ a + Δ ≤ 2 * s := by omega
  rcases h2s_cases with hhi | hlo
  · let J := Finset.Icc (a - h) a
    let M_top := a
    have hvar := syrSliceQ_central_variance_le_two_s s M_top J
    have hJ_card : ((h + 1 : ℕ) : ℝ) = (J.card : ℝ) := by
      have hc : J.card = h + 1 := by simp [J]; omega
      exact_mod_cast hc.symm
    have hpt : ∀ b ∈ J,
        negBinProb s a * ((Δ : ℝ) / 3) ^ 2 ≤
          syrSliceQ s J (syrTupleJointLaw s M_top) b * ((b : ℝ) - 2 * (s : ℝ)) ^ 2 := by
      intro b hb
      rw [Finset.mem_Icc] at hb
      have hsb : s ≤ b := by dsimp [h] at hb; omega
      have hbM : b ≤ M_top := hb.2
      rw [syrSliceQ_eq_negBinProb hs hsb hbM J]
      have hp_le : negBinProb s a ≤ negBinProb s b :=
        preNB_negBinProb_mono_down hs (by dsimp [h] at hb; omega) hb.2
      have hdist : (Δ : ℝ) / 3 ≤ (b : ℝ) - 2 * (s : ℝ) := by
        have hnat : Δ ≤ 3 * (b - 2 * s) := by dsimp [h] at hb; omega
        have hr : (Δ : ℝ) ≤ 3 * ((b : ℝ) - 2 * (s : ℝ)) := by
          have : ((b - 2 * s : ℕ) : ℝ) = (b : ℝ) - 2 * (s : ℝ) := by
            rw [Nat.cast_sub (by dsimp [h] at hb; omega), Nat.cast_mul, Nat.cast_ofNat]
          rw [← this]; exact_mod_cast hnat
        linarith
      exact mul_le_mul hp_le (pow_le_pow_left₀ (by positivity) hdist 2)
        (by positivity) (by unfold negBinProb; positivity)
    have hsum_ge : ((Δ : ℝ) / 3) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2) ≤ 2 * (s : ℝ) := by
      calc ((Δ : ℝ) / 3) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2)
          ≤ (J.card : ℝ) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2) :=
            mul_le_mul_of_nonneg_right (h3h_ge.trans_eq hJ_card)
              (mul_nonneg (by unfold negBinProb; positivity) (by positivity))
        _ = ∑ _b ∈ J, negBinProb s a * ((Δ : ℝ) / 3) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ J, syrSliceQ s J (syrTupleJointLaw s M_top) b * ((b : ℝ) - 2 * (s : ℝ)) ^ 2 :=
            Finset.sum_le_sum hpt
        _ ≤ 2 * (s : ℝ) := hvar
    rw [le_div_iff₀ (pow_pos hΔ_pos 3)]
    linarith [show ((Δ : ℝ) / 3) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2) =
      negBinProb s a * (Δ : ℝ) ^ 3 / 27 by ring]
  · let J := Finset.Icc a (a + h)
    let M_top := 2 * s
    have hvar := syrSliceQ_central_variance_le_two_s s M_top J
    have hJ_card : ((h + 1 : ℕ) : ℝ) = (J.card : ℝ) := by
      have hc : J.card = h + 1 := by simp [J]; omega
      exact_mod_cast hc.symm
    have hpt : ∀ b ∈ J,
        negBinProb s a * ((Δ : ℝ) / 3) ^ 2 ≤
          syrSliceQ s J (syrTupleJointLaw s M_top) b * ((b : ℝ) - 2 * (s : ℝ)) ^ 2 := by
      intro b hb
      rw [Finset.mem_Icc] at hb
      have hsb : s ≤ b := le_trans hsa hb.1
      have hbM : b ≤ M_top := by dsimp [M_top, h] at hb ⊢; omega
      have hb_mode : b ≤ 2 * s - 1 := by dsimp [h] at hb; omega
      rw [syrSliceQ_eq_negBinProb hs hsb hbM J]
      have hp_le : negBinProb s a ≤ negBinProb s b :=
        preNB_negBinProb_mono_up hs hsa hb.1 hb_mode
      have hdist : (Δ : ℝ) / 3 ≤ 2 * (s : ℝ) - (b : ℝ) := by
        have hnat : Δ ≤ 3 * (2 * s - b) := by dsimp [h] at hb; omega
        have hr : (Δ : ℝ) ≤ 3 * (2 * (s : ℝ) - (b : ℝ)) := by
          have : ((2 * s - b : ℕ) : ℝ) = 2 * (s : ℝ) - (b : ℝ) := by
            rw [Nat.cast_sub hbM, Nat.cast_mul, Nat.cast_ofNat]
          rw [← this]; exact_mod_cast hnat
        linarith
      have hsq_b : ((Δ : ℝ) / 3) ^ 2 ≤ ((b : ℝ) - 2 * (s : ℝ)) ^ 2 := by
        calc ((Δ : ℝ) / 3) ^ 2 ≤ (2 * (s : ℝ) - (b : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdist 2
          _ = ((b : ℝ) - 2 * (s : ℝ)) ^ 2 := by ring
      exact mul_le_mul hp_le hsq_b (by positivity) (by unfold negBinProb; positivity)
    have hsum_ge : ((Δ : ℝ) / 3) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2) ≤ 2 * (s : ℝ) := by
      calc ((Δ : ℝ) / 3) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2)
          ≤ (J.card : ℝ) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2) :=
            mul_le_mul_of_nonneg_right (h3h_ge.trans_eq hJ_card)
              (mul_nonneg (by unfold negBinProb; positivity) (by positivity))
        _ = ∑ _b ∈ J, negBinProb s a * ((Δ : ℝ) / 3) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ J, syrSliceQ s J (syrTupleJointLaw s M_top) b * ((b : ℝ) - 2 * (s : ℝ)) ^ 2 :=
            Finset.sum_le_sum hpt
        _ ≤ 2 * (s : ℝ) := hvar
    rw [le_div_iff₀ (pow_pos hΔ_pos 3)]
    linarith [show ((Δ : ℝ) / 3) * (negBinProb s a * ((Δ : ℝ) / 3) ^ 2) =
      negBinProb s a * (Δ : ℝ) ^ 3 / 27 by ring]

end
end PostTaoBridge.PreExhaustionCosetDriftWeight

/- APAF Bioinformatics | PreExhaustionNegBinCore.lean | Approved | 2026-12-07 -/
