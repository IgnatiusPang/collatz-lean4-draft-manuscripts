/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.TwoThreeAdicRenewalL1
import PostTaoBridge.TwistedPrefixGoodInjectivity
import PostTaoBridge.ThreeAdicEntropyPairCalculus

/-!
# Track A6 (Module 2A): Fixed-`S` Syracuse Slice Combinatorics & Injectivity Base

Builds the exact fixed-halving-sum tuple combinatorics, `ZMod (3^s)` affine block law
`syrFixedSliceLaw`, unconditional scaled-integer ceiling `syracIterScaledNat < 2^(S - n) * 3^n`,
`k`-fold sumset cardinality bound, and central-band injectivity (`2^S` common-denominator
factoring) supporting `syracuse_fixed_slice_additive_pair_depth`.
-/

namespace PostTaoBridge.SyracuseFixedSliceCombinatoricsBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ThreeAdicEntropyPairCalculus

noncomputable section

private lemma list_length_le_sum_of_pos {l : List ℕ} (hpos : ∀ c ∈ l, 1 ≤ c) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have ht : t.length ≤ t.sum := ih fun c hc => hpos c (by simp [hc])
    simp only [List.length_cons, List.sum_cons]
    omega

/-! ## 1. Exact Fixed-Sum Positive Tuples `posTuplesEq` & Stars-and-Bars Cardinality -/

/-- Positive `n`-tuples summing to `S`. -/
def posTuplesEq (n S : ℕ) : Finset (List ℕ) :=
  (posTuplesLe n S).filter (fun ks => ks.sum = S)

lemma posTuplesEq_mem_iff {n S : ℕ} {ks : List ℕ} :
    ks ∈ posTuplesEq n S ↔ (ks.length = n ∧ (∀ c ∈ ks, 1 ≤ c) ∧ ks.sum = S) := by
  simp only [posTuplesEq, Finset.mem_filter, posTuplesLe_mem_iff]
  constructor
  · rintro ⟨⟨hlen, hpos, _⟩, hsum⟩
    exact ⟨hlen, hpos, hsum⟩
  · rintro ⟨hlen, hpos, hsum⟩
    exact ⟨⟨hlen, hpos, hsum.le⟩, hsum⟩

private lemma posTuplesEq_one (S : ℕ) (hS : 1 ≤ S) :
    posTuplesEq 1 S = {[S]} := by
  ext ks
  simp only [posTuplesEq_mem_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _, hsum⟩
    cases ks with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.length_cons] at hlen
      have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst ht
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      simp [hsum]
  · rintro rfl
    exact ⟨rfl, fun c hc => by simp only [List.mem_singleton] at hc; omega, by simp⟩

private lemma posTuplesEq_succ_decompose {n S : ℕ} (hn : 1 ≤ n) (hS : n + 1 ≤ S) :
    posTuplesEq (n + 1) S =
      (Finset.Icc 1 (S - n)).biUnion fun a => (posTuplesEq n (S - a)).image (fun t => a :: t) := by
  ext ks
  simp only [posTuplesEq_mem_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨hlen, hpos, hsum⟩
    cases ks with
    | nil => simp at hlen
    | cons a t =>
      have ha1 : 1 ≤ a := hpos a (by simp)
      have ht_len : t.length = n := by simp at hlen; exact hlen
      have ht_pos : ∀ c ∈ t, 1 ≤ c := fun c hc => hpos c (by simp [hc])
      have ht_ge : n ≤ t.sum := ht_len ▸ list_length_le_sum_of_pos ht_pos
      have hsum' : a + t.sum = S := by simpa using hsum
      refine ⟨a, ⟨ha1, by omega⟩, t, ⟨ht_len, ht_pos, by omega⟩, rfl⟩
  · rintro ⟨a, ha, t, ⟨ht_len, ht_pos, ht_sum⟩, rfl⟩
    refine ⟨by simp [ht_len], fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hct
      · exact ha.1
      · exact ht_pos c hct
    · simp only [List.sum_cons]
      omega

private lemma choose_hockey_stick_Icc (n : ℕ) (hn : 1 ≤ n) :
    ∀ S : ℕ, n + 1 ≤ S →
      (∑ a ∈ Finset.Icc 1 (S - n), Nat.choose (S - a - 1) (n - 1)) = Nat.choose (S - 1) n := by
  intro S
  induction S with
  | zero => intro h; omega
  | succ S ih =>
    intro hS
    by_cases hbase : S = n
    · subst hbase
      have hIcc : Finset.Icc 1 (S + 1 - S) = {1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_singleton]
      have h1 : S + 1 - 1 - 1 = S - 1 := by omega
      have h2 : S + 1 - 1 = S := by omega
      rw [h1, h2, Nat.choose_self, Nat.choose_self]
    · have hSn : n + 1 ≤ S := by omega
      have hsub : Finset.Icc 1 (S + 1 - n) =
          insert 1 (Finset.Icc 2 (S + 1 - n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 (S + 1 - n) := by simp
      rw [hsub, Finset.sum_insert hnot]
      have hshift : (∑ a ∈ Finset.Icc 2 (S + 1 - n), Nat.choose (S + 1 - a - 1) (n - 1)) =
          ∑ b ∈ Finset.Icc 1 (S - n), Nat.choose (S - b - 1) (n - 1) := by
        refine Finset.sum_bij (fun a _ => a - 1)
          (fun a ha => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ha; omega))
          (fun a₁ ha₁ a₂ ha₂ h => by
            have h1 := Finset.mem_Icc.mp ha₁
            have h2 := Finset.mem_Icc.mp ha₂
            omega)
          (fun b hb => ⟨b + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hb; omega), by omega⟩)
          (fun a ha => by
            have := Finset.mem_Icc.mp ha
            congr 1
            omega)
      rw [hshift, ih hSn]
      have h1 : S + 1 - 1 - 1 = S - 1 := by omega
      have h2 : S + 1 - 1 = (S - 1) + 1 := by omega
      have hn1 : n = (n - 1) + 1 := by omega
      rw [h1, h2]
      have hn_eq : n = (n - 1) + 1 := by omega
      calc Nat.choose (S - 1) (n - 1) + Nat.choose (S - 1) n
          = Nat.choose (S - 1) (n - 1) + Nat.choose (S - 1) ((n - 1) + 1) := by
            congr 2
        _ = Nat.choose ((S - 1) + 1) ((n - 1) + 1) := (Nat.choose_succ_succ (S - 1) (n - 1)).symm
        _ = Nat.choose ((S - 1) + 1) n := by rw [← hn_eq]

theorem posTuplesEq_card_eq_choose :
    ∀ {n S : ℕ}, 1 ≤ n → n ≤ S → (posTuplesEq n S).card = Nat.choose (S - 1) (n - 1)
  | 0, _, hn, _ => by omega
  | 1, S, _, hS => by
    rw [posTuplesEq_one S hS, Finset.card_singleton, Nat.sub_self, Nat.choose_zero_right]
  | n + 2, S, _, hS => by
    have hn1 : 1 ≤ n + 1 := by omega
    rw [posTuplesEq_succ_decompose hn1 hS, Finset.card_biUnion]
    · have hterm : ∀ a ∈ Finset.Icc 1 (S - (n + 1)),
          ((posTuplesEq (n + 1) (S - a)).image (fun t => a :: t)).card =
            Nat.choose (S - a - 1) n := by
        intro a ha
        have ha_mem := Finset.mem_Icc.mp ha
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        exact posTuplesEq_card_eq_choose hn1 (by omega)
      rw [Finset.sum_congr rfl hterm]
      simpa using choose_hockey_stick_Icc (n + 1) hn1 S hS
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ks h1 h2
      rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨t₂, _, hcons⟩
      exact hne (List.cons.inj hcons).1.symm

lemma posTuplesEq_card_pos {n S : ℕ} (hn : 1 ≤ n) (hS : n ≤ S) :
    0 < (posTuplesEq n S).card := by
  rw [posTuplesEq_card_eq_choose hn hS]
  exact Nat.choose_pos (by omega)

/-! ## 2. Affine Syracuse Block Law `syrFixedSliceLaw` & Projective Marginal -/

/-- `ZMod (3^s)` affine block offset induced by tuple `ks` from seed `0`. -/
def syrAffineBlock (s : ℕ) (ks : List ℕ) : ZMod (3 ^ s) :=
  foldSyrZMod s ks 0

lemma projMod3Pow_syrAffineBlock (s k : ℕ) (hk : k ≤ s) (ks : List ℕ)
    (hpos : ∀ c ∈ ks, 1 ≤ c) :
    projMod3Pow s k hk (syrAffineBlock s ks) = syrAffineBlock k ks := by
  unfold syrAffineBlock
  rw [foldSyrZMod_zero_eq_syracIterOffset_reverse s ks hpos,
    foldSyrZMod_zero_eq_syracIterOffset_reverse k ks hpos,
    map_syracIterOffset, projMod3Pow_halfMod3Pow s k hk]

/-- Finite support of the fixed-`S` block law on `ZMod (3^s)`. -/
def syrFixedSliceSupport (s n S : ℕ) : Finset (ZMod (3 ^ s)) :=
  (posTuplesEq n S).image (syrAffineBlock s)

/-- Exact empirical distribution on `ZMod (3^s)` of uniform tuples `ks ∈ posTuplesEq n S`. -/
def syrFixedSliceLaw (s n S : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  (((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card : ℝ) /
    ((posTuplesEq n S).card : ℝ)

lemma syrFixedSliceLaw_nonneg (s n S : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ syrFixedSliceLaw s n S w := by
  unfold syrFixedSliceLaw; positivity

lemma syrFixedSliceLaw_sum_eq_one {s n S : ℕ} (hn : 1 ≤ n) (hS : n ≤ S) :
    ∑ w : ZMod (3 ^ s), syrFixedSliceLaw s n S w = 1 := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hpos : (0 : ℝ) < ((posTuplesEq n S).card : ℝ) := by
    exact_mod_cast posTuplesEq_card_pos hn hS
  unfold syrFixedSliceLaw
  rw [← Finset.sum_div]
  have hfib : (∑ w : ZMod (3 ^ s),
      ((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card) =
      (posTuplesEq n S).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise fun ks _ => Finset.mem_univ (syrAffineBlock s ks)
  have hfibR : (∑ w : ZMod (3 ^ s),
      (((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card : ℝ)) =
      ((posTuplesEq n S).card : ℝ) := by
    exact_mod_cast hfib
  rw [hfibR, div_self hpos.ne']

lemma syrFixedSliceLaw_support {s n S : ℕ} {w : ZMod (3 ^ s)}
    (hw : syrFixedSliceLaw s n S w ≠ 0) :
    w ∈ syrFixedSliceSupport s n S := by
  by_contra hnot
  have heq0 : ((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ks hks heq
    exact hnot (Finset.mem_image.mpr ⟨ks, hks, heq⟩)
  unfold syrFixedSliceLaw at hw
  rw [heq0] at hw
  simp at hw

theorem marginal3_syrFixedSliceLaw (s k n S : ℕ) (hk : k ≤ s) :
    marginal3 s k hk (syrFixedSliceLaw s n S) = syrFixedSliceLaw k n S := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  ext u
  unfold marginal3 syrFixedSliceLaw
  have hdiv_sum : (∑ w : ZMod (3 ^ s),
      if ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) w = u then
        (((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card : ℝ) /
          ((posTuplesEq n S).card : ℝ) else 0) =
      ∑ w : ZMod (3 ^ s),
        (if projMod3Pow s k hk w = u then
          (((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card : ℝ) else 0) /
            ((posTuplesEq n S).card : ℝ) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    change (if projMod3Pow s k hk w = u then _ / _ else 0) = _
    split_ifs with h
    · rfl
    · simp
  refine Eq.trans hdiv_sum ?_
  rw [← Finset.sum_div]
  congr 1
  have hfilt : ∀ w : ZMod (3 ^ s),
      (if projMod3Pow s k hk w = u then
        (((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card : ℝ) else 0) =
      ((if projMod3Pow s k hk w = u then
        ((posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w)).card else 0 : ℕ) : ℝ) := by
    intro w; split_ifs <;> simp
  simp_rw [hfilt]
  norm_cast
  rw [← Finset.sum_filter]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (posTuplesEq n S).filter (fun ks => syrAffineBlock k ks = u))
    (t := (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun w => projMod3Pow s k hk w = u))
    (f := syrAffineBlock s) (fun ks hks => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hks ⊢
      have hpos : ∀ c ∈ ks, 1 ≤ c := (posTuplesEq_mem_iff.mp hks.1).2.1
      exact ⟨Finset.mem_univ _, by rw [projMod3Pow_syrAffineBlock s k hk ks hpos, hks.2]⟩)
  refine Eq.trans ?_ hfib.symm
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mem_filter] at hw
  congr 1
  ext ks
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hks, hs⟩ => ⟨⟨hks, by
    have hpos : ∀ c ∈ ks, 1 ≤ c := (posTuplesEq_mem_iff.mp hks).2.1
    rw [← projMod3Pow_syrAffineBlock s k hk ks hpos, hs, hw.2]⟩, hs⟩,
    fun ⟨⟨hks, _⟩, hs⟩ => ⟨hks, hs⟩⟩

/-! ## 3. Unconditional Scaled-Integer Ceiling & `k`-Fold Sumset Bound -/

private lemma sum_three_mul_two_pow_sub_add_two_pow (n : ℕ) :
    (∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (n - 1 - r)) + 2 ^ n = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (n - r) =
        2 * ∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (n - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt := Finset.mem_range.mp hr
      rw [show n - r = (n - 1 - r) + 1 by omega, pow_succ']
      ring
    rw [hcongr, pow_succ' 2 n, pow_succ' 3 n]
    omega

theorem syracIterScaledNat_lt_two_pow_mul_three_pow {l : List ℕ}
    (hpos : ∀ c ∈ l, 1 ≤ c) :
    syracIterScaledNat l.sum l < 2 ^ (l.sum - l.length) * 3 ^ l.length := by
  rw [syracIterScaledNat_eq_sum]
  set n := l.length
  set S := l.sum
  have hnS : n ≤ S := list_length_le_sum_of_pos hpos
  have hterm : ∀ r ∈ Finset.range n,
      3 ^ r * 2 ^ (S - (l.take (r + 1)).sum) ≤
        2 ^ (S - n) * (3 ^ r * 2 ^ (n - 1 - r)) := by
    intro r hr
    have hr_lt : r < n := Finset.mem_range.mp hr
    have htake_pos : ∀ c ∈ l.take (r + 1), 1 ≤ c := fun c hc => hpos c (List.mem_of_mem_take hc)
    have htake_len : (l.take (r + 1)).length = r + 1 := List.length_take_of_le (by omega)
    have htake_sum : r + 1 ≤ (l.take (r + 1)).sum := by
      have hlen_le := list_length_le_sum_of_pos htake_pos
      simpa [htake_len] using hlen_le
    have hle_exp : S - (l.take (r + 1)).sum ≤ (S - n) + (n - 1 - r) := by omega
    calc 3 ^ r * 2 ^ (S - (l.take (r + 1)).sum)
        ≤ 3 ^ r * 2 ^ ((S - n) + (n - 1 - r)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle_exp)
      _ = 2 ^ (S - n) * (3 ^ r * 2 ^ (n - 1 - r)) := by rw [pow_add]; ring
  have hsum_le : ∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (S - (l.take (r + 1)).sum) ≤
      2 ^ (S - n) * ∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (n - 1 - r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have h2S : 0 < 2 ^ (S - n) * 2 ^ n := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hid := sum_three_mul_two_pow_sub_add_two_pow n
  calc ∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (S - (l.take (r + 1)).sum)
      ≤ 2 ^ (S - n) * ∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (n - 1 - r) := hsum_le
    _ < 2 ^ (S - n) * (∑ r ∈ Finset.range n, 3 ^ r * 2 ^ (n - 1 - r) + 2 ^ n) := by
        rw [mul_add]; omega
    _ = 2 ^ (S - n) * 3 ^ n := by rw [hid]

private lemma syrAffineBlock_eq_half_pow_mul_scaled (s n S : ℕ) {ks : List ℕ}
    (hks : ks ∈ posTuplesEq n S) :
    (2 : ZMod (3 ^ s)) ^ S * syrAffineBlock s ks =
      ((syracIterScaledNat S ks.reverse : ℕ) : ZMod (3 ^ s)) := by
  have hmem := posTuplesEq_mem_iff.mp hks
  have hsum : ks.reverse.sum = S := by
    rw [List.sum_reverse]; exact hmem.2.2
  unfold syrAffineBlock
  rw [foldSyrZMod_zero_eq_syracIterOffset_reverse s ks hmem.2.1, ← hsum,
    ← syracIterScaledNat_zmod_eq s ks.reverse, hsum]

private lemma syrAffineBlock_mem_scaled_range (s n S k : ℕ) (hk : 1 ≤ k) :
    ∀ w ∈ kFoldSumset k (syrFixedSliceSupport s n S),
      ∃ m < k * (2 ^ (S - n) * 3 ^ n), w = (halfMod3Pow s) ^ S * (m : ZMod (3 ^ s)) := by
  intro w hw
  unfold kFoldSumset at hw
  rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
  rw [Fintype.mem_piFinset] at hf
  have hmem_single : ∀ i : Fin k, ∃ m : ℕ, m < 2 ^ (S - n) * 3 ^ n ∧
      f i = (halfMod3Pow s) ^ S * (m : ZMod (3 ^ s)) := by
    intro i
    rcases Finset.mem_image.mp (hf i) with ⟨ks, hks, hfi⟩
    have hmem := posTuplesEq_mem_iff.mp hks
    have hrev_len : ks.reverse.length = n := by rw [List.length_reverse]; exact hmem.1
    have hrev_sum : ks.reverse.sum = S := by rw [List.sum_reverse]; exact hmem.2.2
    have hrev_pos : ∀ c ∈ ks.reverse, 1 ≤ c := fun c hc => hmem.2.1 c (List.mem_reverse.mp hc)
    have hlt : syracIterScaledNat S ks.reverse < 2 ^ (S - n) * 3 ^ n := by
      rw [← hrev_len, ← hrev_sum]
      exact syracIterScaledNat_lt_two_pow_mul_three_pow hrev_pos
    refine ⟨syracIterScaledNat S ks.reverse, hlt, ?_⟩
    have hmul := syrAffineBlock_eq_half_pow_mul_scaled s n S hks
    calc f i
        = syrAffineBlock s ks := hfi.symm
      _ = ((halfMod3Pow s) ^ S * (2 : ZMod (3 ^ s)) ^ S) * syrAffineBlock s ks := by
          rw [← mul_pow, mul_comm (halfMod3Pow s) 2, two_mul_halfMod3Pow, one_pow, one_mul]
      _ = (halfMod3Pow s) ^ S * ((2 : ZMod (3 ^ s)) ^ S * syrAffineBlock s ks) := mul_assoc _ _ _
      _ = (halfMod3Pow s) ^ S * (syracIterScaledNat S ks.reverse : ZMod (3 ^ s)) := by rw [hmul]
  choose m hm_lt hm_eq using hmem_single
  refine ⟨∑ i : Fin k, m i, ?_, ?_⟩
  · have hlt_sum : ∑ i : Fin k, m i < ∑ _i : Fin k, 2 ^ (S - n) * 3 ^ n := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact Finset.sum_lt_sum (fun i _ => (hm_lt i).le) ⟨⟨0, hk⟩, Finset.mem_univ _, hm_lt ⟨0, hk⟩⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hlt_sum
  · simp_rw [hm_eq, ← Finset.mul_sum, Nat.cast_sum]

theorem syracuse_fixed_slice_sumset_bound (s n S k : ℕ) (hk : 1 ≤ k) :
    (kFoldSumset k (syrFixedSliceSupport s n S)).card ≤ k * 2 ^ (S - n) * 3 ^ n := by
  let M : ℕ := k * (2 ^ (S - n) * 3 ^ n)
  have hsub : kFoldSumset k (syrFixedSliceSupport s n S) ⊆
      (Finset.range M).image (fun m : ℕ => (halfMod3Pow s) ^ S * (m : ZMod (3 ^ s))) := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := syrAffineBlock_mem_scaled_range s n S k hk w hw
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  simpa [M, mul_assoc] using hle

/-! ## 4. Central Band Ceiling & Injectivity of `syrAffineBlock` -/

theorem syracuse_central_slice_ceiling_lt_two_n {n S : ℕ} (hn : 1 ≤ n)
    (hS : S ≤ 2 * n + n / 20) :
    2 ^ (S - n) * 3 ^ n < 3 ^ (2 * n) := by
  have hexp : S - n ≤ n + n / 20 := by omega
  have hmul : 20 * (n + n / 20) ≤ 21 * n := by omega
  have hpow20 : (2 ^ (S - n)) ^ 20 < (3 ^ n) ^ 20 := by
    calc (2 ^ (S - n)) ^ 20
        = 2 ^ (20 * (S - n)) := by rw [← pow_mul, mul_comm 20 _]
      _ ≤ 2 ^ (21 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 21) ^ n := by rw [← pow_mul]
      _ < (3 ^ 20) ^ n := Nat.pow_lt_pow_left (by decide : 2 ^ 21 < 3 ^ 20) (by omega)
      _ = (3 ^ n) ^ 20 := by rw [← pow_mul, ← pow_mul, mul_comm 20 n]
  have h2lt3 : 2 ^ (S - n) < 3 ^ n :=
    lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge 20) hpow20
  calc 2 ^ (S - n) * 3 ^ n < 3 ^ n * 3 ^ n :=
        Nat.mul_lt_mul_of_pos_right h2lt3 (Nat.pow_pos (by decide))
    _ = 3 ^ (2 * n) := by rw [← pow_add, two_mul]

theorem syrAffineBlock_injOn_central_slice {s n S : ℕ} (hn : 1 ≤ n)
    (hS : S ≤ 2 * n + n / 20) (hs : 2 * n ≤ s) :
    Set.InjOn (syrAffineBlock s) (posTuplesEq n S : Set (List ℕ)) := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  intro ks₁ hks₁ ks₂ hks₂ heq
  have h1 := posTuplesEq_mem_iff.mp hks₁
  have h2 := posTuplesEq_mem_iff.mp hks₂
  have hmul : ((syracIterScaledNat S ks₁.reverse : ℕ) : ZMod (3 ^ s)) =
      ((syracIterScaledNat S ks₂.reverse : ℕ) : ZMod (3 ^ s)) := by
    rw [← syrAffineBlock_eq_half_pow_mul_scaled s n S hks₁,
      ← syrAffineBlock_eq_half_pow_mul_scaled s n S hks₂, heq]
  have hval := congrArg ZMod.val hmul
  have hceil : 2 ^ (S - n) * 3 ^ n ≤ 3 ^ s :=
    (syracuse_central_slice_ceiling_lt_two_n hn hS).le.trans
      (Nat.pow_le_pow_right (by decide) hs)
  have hlt1 : syracIterScaledNat S ks₁.reverse < 3 ^ s := by
    have hlt := syracIterScaledNat_lt_two_pow_mul_three_pow
      (l := ks₁.reverse) (fun c hc => h1.2.1 c (List.mem_reverse.mp hc))
    rw [List.sum_reverse, h1.2.2, List.length_reverse, h1.1] at hlt
    exact lt_of_lt_of_le hlt hceil
  have hlt2 : syracIterScaledNat S ks₂.reverse < 3 ^ s := by
    have hlt := syracIterScaledNat_lt_two_pow_mul_three_pow
      (l := ks₂.reverse) (fun c hc => h2.2.1 c (List.mem_reverse.mp hc))
    rw [List.sum_reverse, h2.2.2, List.length_reverse, h2.1] at hlt
    exact lt_of_lt_of_le hlt hceil
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  have hrev_eq : ks₁.reverse = ks₂.reverse := syracIterScaledNat_injective
    (by simp [h1.1, h2.1]) (by simp [h1.2.2, h2.2.2])
    (fun c hc => h1.2.1 c (List.mem_reverse.mp hc))
    (fun c hc => h2.2.1 c (List.mem_reverse.mp hc))
    (by simpa [h1.2.2, h2.2.2] using hval)
  exact List.reverse_injective hrev_eq

theorem cosetEntropy3_syrFixedSliceLaw_eq_log_card {s n S : ℕ} (hn : 1 ≤ n)
    (hnS : n ≤ S) (hS : S ≤ 2 * n + n / 20) (hs : 2 * n ≤ s) :
    cosetEntropy3 s s le_rfl (syrFixedSliceLaw s n S) =
      Real.log ((posTuplesEq n S).card : ℝ) := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hinj := syrAffineBlock_injOn_central_slice (s := s) hn hS hs
  let N : ℝ := ((posTuplesEq n S).card : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast posTuplesEq_card_pos hn hnS
  have hcard_supp : (syrFixedSliceSupport s n S).card = (posTuplesEq n S).card :=
    Finset.card_image_of_injOn hinj
  have hmrg : marginal3 s s le_rfl (syrFixedSliceLaw s n S) = syrFixedSliceLaw s n S := by
    ext w
    unfold marginal3
    simp
  have hval : ∀ w : ZMod (3 ^ s),
      syrFixedSliceLaw s n S w = if w ∈ syrFixedSliceSupport s n S then 1 / N else 0 := by
    intro w
    by_cases hw : w ∈ syrFixedSliceSupport s n S
    · rcases Finset.mem_image.mp hw with ⟨ks₀, hks₀, rfl⟩
      have hfilt : (posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = syrAffineBlock s ks₀) =
          {ks₀} := by
        ext ks
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hks, h⟩ => hinj hks hks₀ h, fun h => by subst h; exact ⟨hks₀, rfl⟩⟩
      simp only [syrFixedSliceLaw, hfilt, Finset.card_singleton, Nat.cast_one, hw, ↓reduceIte, N]
    · have hfilt : (posTuplesEq n S).filter (fun ks => syrAffineBlock s ks = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ks hks heq
        exact hw (Finset.mem_image.mpr ⟨ks, hks, heq⟩)
      simp only [syrFixedSliceLaw, hfilt, Finset.card_empty, Nat.cast_zero, zero_div, hw, ↓reduceIte]
  unfold cosetEntropy3
  rw [hmrg]
  unfold finEntropy
  have hterm : ∀ w : ZMod (3 ^ s),
      (if syrFixedSliceLaw s n S w = 0 then (0 : ℝ) else
        -(syrFixedSliceLaw s n S w * Real.log (syrFixedSliceLaw s n S w))) =
      if w ∈ syrFixedSliceSupport s n S then Real.log N / N else 0 := by
    intro w
    rw [hval w]
    by_cases hw : w ∈ syrFixedSliceSupport s n S
    · simp only [hw, ↓reduceIte, one_div, inv_eq_zero, hN_pos.ne', Real.log_inv]
      ring
    · simp [hw]
  have hsimp : -(∑ x : ZMod (3 ^ s),
      if syrFixedSliceLaw s n S x = 0 then (0 : ℝ) else
        syrFixedSliceLaw s n S x * Real.log (syrFixedSliceLaw s n S x)) =
      ∑ x : ZMod (3 ^ s),
        if syrFixedSliceLaw s n S x = 0 then (0 : ℝ) else
          -(syrFixedSliceLaw s n S x * Real.log (syrFixedSliceLaw s n S x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [hsimp]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    hcard_supp]
  change N * (Real.log N / N) = Real.log N
  exact mul_div_cancel₀ (Real.log N) hN_pos.ne'

private lemma finEntropy_le_log_card_three_pow (k : ℕ) (q : ZMod (3 ^ k) → ℝ)
    (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u : ZMod (3 ^ k), q u = 1) :
    finEntropy q ≤ (k : ℝ) * Real.log 3 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let M : ℝ := (3 : ℝ) ^ k
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hlogM : Real.log M = (k : ℝ) * Real.log 3 := by dsimp [M]; rw [Real.log_pow]
  rw [← hlogM]
  have hpt : ∀ u : ZMod (3 ^ k),
      (if q u = 0 then (0 : ℝ) else -(q u * Real.log (q u))) - q u * Real.log M ≤
        1 / M - q u := by
    intro u
    by_cases hu0 : q u = 0
    · simp only [hu0, ↓reduceIte, zero_mul, sub_zero, sub_self]
      positivity
    · simp only [hu0, ↓reduceIte]
      have hu_pos : 0 < q u := lt_of_le_of_ne (hq_nn u) (Ne.symm hu0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (one_pos) (mul_pos hM_pos hu_pos))
      have hlog_eq : Real.log (1 / (M * q u)) = -(Real.log (q u) + Real.log M) := by
        rw [one_div, Real.log_inv, Real.log_mul hM_pos.ne' hu_pos.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hq_nn u)
      have hrhs : q u * (1 / (M * q u) - 1) = 1 / M - q u := by
        field_simp [hu_pos.ne', hM_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod (3 ^ k)))) fun u _ => hpt u
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, Finset.sum_sub_distrib,
    hq_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hcardM : ((3 ^ k : ℕ) : ℝ) * (1 / M) = 1 := by
    dsimp [M]; push_cast; exact mul_one_div_cancel hM_pos.ne'
  have hent : ∑ u : ZMod (3 ^ k), (if q u = 0 then (0 : ℝ) else -(q u * Real.log (q u))) =
      finEntropy q := by
    unfold finEntropy
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hent, hcardM, sub_self] at hsum
  linarith

theorem syracuse_fixed_slice_condEntropy_ge {s ℓ₀ n S : ℕ} (hℓ₀ : ℓ₀ ≤ s) (hn : 1 ≤ n)
    (hnS : n ≤ S) (hS : S ≤ 2 * n + n / 20) (hs : 2 * n ≤ s) :
    Real.log ((posTuplesEq n S).card : ℝ) - (ℓ₀ : ℝ) * Real.log 3 ≤
      condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S) := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have : NeZero (3 ^ ℓ₀) := ⟨pow_ne_zero ℓ₀ (by decide)⟩
  unfold condEntropy3
  have htop : finEntropy (syrFixedSliceLaw s n S) = Real.log ((posTuplesEq n S).card : ℝ) := by
    have hmrg : marginal3 s s le_rfl (syrFixedSliceLaw s n S) = syrFixedSliceLaw s n S := by
      ext w
      unfold marginal3
      simp
    have hc := cosetEntropy3_syrFixedSliceLaw_eq_log_card hn hnS hS hs
    unfold cosetEntropy3 at hc
    rwa [hmrg] at hc
  rw [htop]
  have hmrg_nn : ∀ u : ZMod (3 ^ ℓ₀), 0 ≤ marginal3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S) u := fun u => by
    unfold marginal3
    exact Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact syrFixedSliceLaw_nonneg s n S w
      · exact le_rfl
  have hmrg_sum : ∑ u : ZMod (3 ^ ℓ₀), marginal3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S) u = 1 := by
    have hsum_eq : ∑ u : ZMod (3 ^ ℓ₀), marginal3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S) u =
        ∑ w : ZMod (3 ^ s), syrFixedSliceLaw s n S w := by
      unfold marginal3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      refine Eq.trans (Finset.sum_eq_single (projMod3Pow s ℓ₀ hℓ₀ w)
        (fun u _ hu => by split_ifs with heq <;> [exact absurd heq (Ne.symm hu); rfl])
        (fun h => absurd (Finset.mem_univ _) h)) ?_
      split_ifs with heq <;> [rfl; exact absurd rfl heq]
    rw [hsum_eq]
    exact syrFixedSliceLaw_sum_eq_one hn hnS
  have hle : finEntropy (marginal3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S)) ≤ (ℓ₀ : ℝ) * Real.log 3 :=
    finEntropy_le_log_card_three_pow ℓ₀ _ hmrg_nn hmrg_sum
  linarith

end
end PostTaoBridge.SyracuseFixedSliceCombinatoricsBase

/- APAF Bioinformatics | SyracuseFixedSliceCombinatoricsBase.lean | Approved | 2026-12-13 -/
