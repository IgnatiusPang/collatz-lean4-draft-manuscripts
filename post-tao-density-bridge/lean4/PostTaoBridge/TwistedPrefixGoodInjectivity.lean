/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.TwoThreeAdicRenewalL1

/-!
# Campaign 16 Phase 2A (Part 1): Tuple-Reversal Alignment & Prefix-Good Rescaled Injectivity

Provides the algebraic foundation in `PostTaoBridge` connecting `foldSyrZMod`
(`TwoThreeAdicRenewalL1`) to Tao Section 6 rescaled offset injectivity:

1. **`foldSyrZMod_zero_eq_syracIterOffset_reverse`:**
   Identifies the forward Syracuse residue `foldSyrZMod s ks 0` with the reversed polynomial offset
   `syracIterOffset (halfMod3Pow s) ks.reverse` for every positive halving tuple `ks`.
2. **`syracIterScaledNat_injective` & `rescaled_fiber_card_le`:**
   Proves fixed-`(length, sum)` `ℕ`-injectivity of `syracIterScaledNat`, the `PrefixGood D₀` height
   ceiling `≤ l.length * 2^D₀ * 2^l.sum`, and the mod-`3^k` rescaled fibre cardinality bound.
-/

namespace PostTaoBridge.TwistedPrefixGoodInjectivity

open scoped BigOperators Classical
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling

noncomputable section

/-! ## 1. Modular `2⁻¹`, Scale Projections, & Tuple-Reversal Alignment -/

private lemma twPref_neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

private lemma twPref_three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

private lemma twPref_two_dvd_pow_of_pos {a : ℕ} (ha : 1 ≤ a) : ∃ t, 2 ^ a = 2 * t := by
  refine ⟨2 ^ (a - 1), ?_⟩
  rw [show 2 ^ a = 2 ^ ((a - 1) + 1) from congrArg (2 ^ ·) (by omega), pow_succ', Nat.mul_comm]

/-- Modular inverse of `2` in `ZMod (3 ^ n)`. -/
def halfMod3Pow (n : ℕ) : ZMod (3 ^ n) :=
  ((3 ^ n + 1) / 2 : ℕ)

theorem two_mul_halfMod3Pow (n : ℕ) : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := by
  have hodd : 3 ^ n % 2 = 1 := twPref_three_pow_mod_two n
  have hnat : 2 * ((3 ^ n + 1) / 2) = 3 ^ n + 1 := by omega
  have hcast : ((2 * ((3 ^ n + 1) / 2) : ℕ) : ZMod (3 ^ n)) = ((3 ^ n + 1 : ℕ) : ZMod (3 ^ n)) :=
    congrArg (Nat.cast : ℕ → ZMod (3 ^ n)) hnat
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one] at hcast
  simpa [halfMod3Pow] using hcast

/-- Canonical projection `ZMod (3 ^ n) →+* ZMod (3 ^ k)` for `k ≤ n`. -/
def projMod3Pow (n k : ℕ) (h : k ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ k) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ k))

theorem projMod3Pow_halfMod3Pow (n k : ℕ) (h : k ≤ n) :
    projMod3Pow n k h (halfMod3Pow n) = halfMod3Pow k := by
  let φ := projMod3Pow n k h
  have hmul : φ (2 * halfMod3Pow n) = φ 1 := congrArg φ (two_mul_halfMod3Pow n)
  rw [map_mul, map_ofNat, map_one] at hmul
  calc φ (halfMod3Pow n) = (halfMod3Pow k * 2) * φ (halfMod3Pow n) := by
        rw [mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_mul]
    _ = halfMod3Pow k * (2 * φ (halfMod3Pow n)) := mul_assoc _ _ _
    _ = halfMod3Pow k := by rw [hmul, mul_one]

theorem not_three_dvd_mul_halfMod3Pow {n L₀ : ℕ} (hn1 : 1 ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ (ξ * (halfMod3Pow n) ^ L₀).val := by
  have : NeZero (3 ^ n) := twPref_neZero_three_pow n
  intro hdvd
  let φ : ZMod (3 ^ n) →+* ZMod 3 :=
    ZMod.castHom (dvd_pow_self 3 (by omega : n ≠ 0)) (ZMod 3)
  have hφ_prod : φ (ξ * (halfMod3Pow n) ^ L₀) = 0 := by
    have hcast : ξ * (halfMod3Pow n) ^ L₀ =
        (((ξ * (halfMod3Pow n) ^ L₀).val : ℕ) : ZMod (3 ^ n)) := (ZMod.natCast_zmod_val _).symm
    rw [hcast, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  have hinv2 : (2 : ZMod 3) ^ L₀ * φ ((halfMod3Pow n) ^ L₀) = 1 := by
    rw [map_pow, ← mul_pow]
    have hm := congrArg φ (two_mul_halfMod3Pow n)
    rw [map_mul, map_ofNat, map_one] at hm
    rw [hm, one_pow]
  have hφ_ξ : φ ξ = 0 := by
    calc φ ξ = φ ξ * ((2 : ZMod 3) ^ L₀ * φ ((halfMod3Pow n) ^ L₀)) := by rw [hinv2, mul_one]
      _ = (2 : ZMod 3) ^ L₀ * (φ ξ * φ ((halfMod3Pow n) ^ L₀)) := by ring
      _ = (2 : ZMod 3) ^ L₀ * φ (ξ * (halfMod3Pow n) ^ L₀) := by rw [map_mul, map_pow]
      _ = 0 := by rw [hφ_prod, mul_zero]
  have hφ_val : φ ξ = (ξ.val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    exact map_natCast φ ξ.val
  rw [hφ_val] at hφ_ξ
  exact hξ ((ZMod.natCast_eq_zero_iff ξ.val 3).mp hφ_ξ)

/-- Forward Syracuse offset map `F(a₁..a_n) = ∑_{i=1}^n 3^(i-1) * h^(a₁+..+a_i)` over a ring `R`. -/
def syracIterOffset {R : Type*} [CommRing R] (h : R) : List ℕ → R
  | [] => 0
  | a :: l => h ^ a * (1 + 3 * syracIterOffset h l)

@[simp] theorem syracIterOffset_nil {R : Type*} [CommRing R] (h : R) :
    syracIterOffset h [] = 0 := rfl

theorem syracIterOffset_cons {R : Type*} [CommRing R] (h : R) (a : ℕ) (l : List ℕ) :
    syracIterOffset h (a :: l) = h ^ a * (1 + 3 * syracIterOffset h l) := rfl

theorem map_syracIterOffset {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h : R)
    (l : List ℕ) :
    f (syracIterOffset h l) = syracIterOffset (f h) l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [syracIterOffset_cons, ih, map_ofNat]

theorem syracIterOffset_append {R : Type*} [CommRing R] (h : R) (l₁ l₂ : List ℕ) :
    syracIterOffset h (l₁ ++ l₂) =
      syracIterOffset h l₁ + 3 ^ l₁.length * h ^ l₁.sum * syracIterOffset h l₂ := by
  induction l₁ with
  | nil => simp [syracIterOffset]
  | cons a l₁ ih =>
    simp only [List.cons_append, syracIterOffset_cons, ih, List.length_cons, List.sum_cons,
      pow_add, pow_succ]
    ring

theorem syracIterOffset_snoc {R : Type*} [CommRing R] (h : R) (l : List ℕ) (a : ℕ) :
    syracIterOffset h (l ++ [a]) = syracIterOffset h l + 3 ^ l.length * h ^ (l.sum + a) := by
  rw [syracIterOffset_append, syracIterOffset_cons, syracIterOffset_nil,
    mul_zero, add_zero, mul_one, mul_assoc, ← pow_add]

private lemma twPref_stepMap_modPeriod_eq_halfMod3Pow (N c : ℕ) (hN : 1 ≤ N) (hc : 1 ≤ c)
    (z : ZMod (3 ^ N)) :
    stepMap N ((c - 1) % syracusePeriod N + 1) z =
      (3 * z + 1) * (halfMod3Pow N) ^ c := by
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have h2L : (2 : ZMod (3 ^ N)) ^ L = 1 := two_pow_syracusePeriod_eq_one hN
  have hsum_exp : c + (L - ((c - 1) % L + 1)) = ((c - 1) / L + 1) * L := by
    have hmod_lt : (c - 1) % L < L := Nat.mod_lt (c - 1) hL
    have hdm := Nat.div_add_mod (c - 1) L
    calc c + (L - ((c - 1) % L + 1))
        = (c - 1) + 1 + L - ((c - 1) % L + 1) := by omega
      _ = (L * ((c - 1) / L) + (c - 1) % L) + 1 + L - ((c - 1) % L + 1) := by rw [hdm]
      _ = L * ((c - 1) / L) + L := by omega
      _ = ((c - 1) / L + 1) * L := by ring
  have h2_mul : (2 : ZMod (3 ^ N)) ^ c * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)) = 1 := by
    rw [← pow_add, hsum_exp, mul_comm, pow_mul, h2L, one_pow]
  have hhalf_mul : (halfMod3Pow N) ^ c * (2 : ZMod (3 ^ N)) ^ c = 1 := by
    rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
  have hpow_eq : (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)) = (halfMod3Pow N) ^ c := by
    calc (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1))
        = ((halfMod3Pow N) ^ c * (2 : ZMod (3 ^ N)) ^ c) *
            (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)) := by rw [hhalf_mul, one_mul]
      _ = (halfMod3Pow N) ^ c *
            ((2 : ZMod (3 ^ N)) ^ c * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1))) := mul_assoc _ _ _
      _ = (halfMod3Pow N) ^ c := by rw [h2_mul, mul_one]
  unfold stepMap
  rw [hpow_eq]

/-- General affine tuple-reversal equivalence between `foldSyrZMod` and `syracIterOffset`. -/
theorem foldSyrZMod_eq_syracIterOffset_reverse (N : ℕ) (ks : List ℕ)
    (hpos : ∀ c ∈ ks, 1 ≤ c) (z : ZMod (3 ^ N)) :
    foldSyrZMod N ks z =
      (3 : ZMod (3 ^ N)) ^ ks.length * (halfMod3Pow N) ^ ks.sum * z +
        syracIterOffset (halfMod3Pow N) ks.reverse := by
  by_cases hN0 : N = 0
  · subst hN0
    have : Subsingleton (ZMod (3 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim _ _
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    induction ks generalizing z with
    | nil => simp [foldSyrZMod]
    | cons c rest ih =>
      have hc : 1 ≤ c := hpos c (by simp)
      have hrest : ∀ d ∈ rest, 1 ≤ d := fun d hd => hpos d (by simp [hd])
      unfold foldSyrZMod
      simp only [List.foldl_cons]
      change foldSyrZMod N rest (stepMap N ((c - 1) % syracusePeriod N + 1) z) = _
      rw [twPref_stepMap_modPeriod_eq_halfMod3Pow N c hN hc z, ih hrest]
      simp only [List.reverse_cons, syracIterOffset_snoc, List.length_reverse, List.sum_reverse,
        List.length_cons, List.sum_cons, pow_add, pow_succ]
      ring

/-- Zero-seed tuple-reversal identity `foldSyrZMod s ks 0 = syracIterOffset (halfMod3Pow s) ks.reverse`. -/
theorem foldSyrZMod_zero_eq_syracIterOffset_reverse (s : ℕ) (ks : List ℕ)
    (hpos : ∀ c ∈ ks, 1 ≤ c) :
    foldSyrZMod s ks 0 = syracIterOffset (halfMod3Pow s) ks.reverse := by
  rw [foldSyrZMod_eq_syracIterOffset_reverse s ks hpos 0, mul_zero, zero_add]

/-! ## 2. Rescaled Offset Injectivity (`syracIterScaledNat`) & `PrefixGood` Fibre Bound -/

/-- Exact integer rescaled offset `2^B * F(l)` (`∑_{i=1}^s 3^(i-1) * 2^(B - (a₁+..+a_i))`). -/
def syracIterScaledNat (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => 2 ^ (B - a) + 3 * syracIterScaledNat (B - a) l

@[simp] theorem syracIterScaledNat_nil (B : ℕ) : syracIterScaledNat B [] = 0 := rfl

theorem syracIterScaledNat_cons (B a : ℕ) (l : List ℕ) :
    syracIterScaledNat B (a :: l) = 2 ^ (B - a) + 3 * syracIterScaledNat (B - a) l := rfl

theorem syracIterScaledNat_snoc (l : List ℕ) (a : ℕ) :
    syracIterScaledNat (l.sum + a) (l ++ [a]) = 2 ^ a * syracIterScaledNat l.sum l + 3 ^ l.length := by
  induction l with
  | nil => simp [syracIterScaledNat]
  | cons b l ih =>
    simp only [List.cons_append, List.sum_cons, List.length_cons, syracIterScaledNat_cons]
    rw [show b + l.sum + a - b = l.sum + a by omega, show b + l.sum - b = l.sum by omega,
      ih, pow_succ']
    ring

theorem syracIterScaledNat_eq_sum (B : ℕ) (l : List ℕ) :
    syracIterScaledNat B l =
      ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (B - (l.take (r + 1)).sum) := by
  induction l generalizing B with
  | nil => simp [syracIterScaledNat]
  | cons a l ih =>
    simp only [syracIterScaledNat_cons, List.length_cons, Finset.sum_range_succ', pow_zero,
      one_mul, List.take_succ_cons, List.take_zero, List.sum_nil, List.sum_cons, add_zero]
    rw [ih (B - a), Finset.mul_sum]
    have htail :
        (∑ r ∈ Finset.range l.length, 3 ^ (r + 1) * 2 ^ (B - (a + (l.take (r + 1)).sum))) =
          ∑ r ∈ Finset.range l.length, 3 * (3 ^ r * 2 ^ ((B - a) - (l.take (r + 1)).sum)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.sub_add_eq, pow_succ']; ring
    rw [htail, add_comm]

theorem syracIterScaledNat_odd_of_ne_nil {l : List ℕ} (hl : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) :
    syracIterScaledNat l.sum l % 2 = 1 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l a _ =>
    rw [List.sum_append, List.sum_singleton, syracIterScaledNat_snoc]
    cases l with
    | nil => simp [syracIterScaledNat]
    | cons b l' =>
      obtain ⟨t, ht⟩ := twPref_two_dvd_pow_of_pos (hpos a (by simp))
      have h3_odd := twPref_three_pow_mod_two (b :: l').length
      rw [ht, mul_assoc]; omega

theorem syracIterScaledNat_zmod_eq (k : ℕ) (l : List ℕ) :
    ((syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ k)) =
      (2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, syracIterScaledNat_cons, syracIterOffset_cons]
    rw [show a + l.sum - a = l.sum by omega]
    push_cast
    rw [ih]
    have hinv : (2 : ZMod (3 ^ k)) ^ a * (halfMod3Pow k) ^ a = 1 := by
      rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
    calc (2 : ZMod (3 ^ k)) ^ l.sum + 3 * ((2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l)
        = (2 : ZMod (3 ^ k)) ^ l.sum * (1 + 3 * syracIterOffset (halfMod3Pow k) l) := by ring
      _ = ((2 : ZMod (3 ^ k)) ^ a * (halfMod3Pow k) ^ a) *
            ((2 : ZMod (3 ^ k)) ^ l.sum * (1 + 3 * syracIterOffset (halfMod3Pow k) l)) := by
          rw [hinv, one_mul]
      _ = (2 : ZMod (3 ^ k)) ^ (a + l.sum) *
            ((halfMod3Pow k) ^ a * (1 + 3 * syracIterOffset (halfMod3Pow k) l)) := by
          rw [pow_add]; ring

private lemma twPref_two_pow_mul_odd_eq_cancel :
    ∀ {a₁ a₂ m₁ m₂ : ℕ}, m₁ % 2 = 1 → m₂ % 2 = 1 →
      2 ^ a₁ * m₁ = 2 ^ a₂ * m₂ → a₁ = a₂ ∧ m₁ = m₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ m₁ m₂ _ _ heq
    cases a₂ with
    | zero => simp only [pow_zero, one_mul] at heq; exact ⟨rfl, heq⟩
    | succ a₂' =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have : 2 * (2 ^ a₂' * m₂) = m₁ := by linarith
      omega
  | succ a₁' ih =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have : 2 * (2 ^ a₁' * m₁) = m₂ := by linarith
      omega
    | succ a₂' =>
      rw [pow_succ', pow_succ'] at heq
      have heq' : 2 ^ a₁' * m₁ = 2 ^ a₂' * m₂ := by nlinarith
      obtain ⟨ha, hm⟩ := ih hm1 hm2 heq'
      exact ⟨congrArg Nat.succ ha, hm⟩

/-- **Tao Lemma 6.2 Fixed-`(length, sum)` `ℕ`-Injectivity:** distinct positive valuation tuples
    of equal length and sum produce distinct rescaled integers `syracIterScaledNat l.sum l`. -/
theorem syracIterScaledNat_injective :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length → l₁.sum = l₂.sum →
      (∀ a ∈ l₁, 1 ≤ a) → (∀ a ∈ l₂, 1 ≤ a) →
      syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ hlen _ _ _ _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton l₁' a₁ ih =>
    intro l₂ hlen hsum hpos₁ hpos₂ hval
    induction l₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l₂' a₂ _ =>
      have hlen' : l₁'.length = l₂'.length := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      cases l₁' with
      | nil =>
        cases l₂' with
        | nil => simp only [List.nil_append, List.sum_singleton] at hsum; simp [hsum]
        | cons _ _ => simp at hlen'
      | cons b₁ t₁ =>
        cases l₂' with
        | nil => simp at hlen'
        | cons b₂ t₂ =>
          set u₁ : List ℕ := b₁ :: t₁
          set u₂ : List ℕ := b₂ :: t₂
          have hu1_pos : ∀ x ∈ u₁, 1 ≤ x := fun x hx => hpos₁ x (List.mem_append.mpr (Or.inl hx))
          have hu2_pos : ∀ x ∈ u₂, 1 ≤ x := fun x hx => hpos₂ x (List.mem_append.mpr (Or.inl hx))
          have hu1_odd := syracIterScaledNat_odd_of_ne_nil (by simp [u₁]) hu1_pos
          have hu2_odd := syracIterScaledNat_odd_of_ne_nil (by simp [u₂]) hu2_pos
          rw [List.sum_append, List.sum_singleton, List.sum_append, List.sum_singleton,
            syracIterScaledNat_snoc, syracIterScaledNat_snoc, hlen'] at hval
          have hmul_eq : 2 ^ a₁ * syracIterScaledNat u₁.sum u₁ =
              2 ^ a₂ * syracIterScaledNat u₂.sum u₂ := by omega
          obtain ⟨ha, hrec⟩ := twPref_two_pow_mul_odd_eq_cancel hu1_odd hu2_odd hmul_eq
          have hsum' : u₁.sum = u₂.sum := by
            simp only [List.sum_append, List.sum_singleton] at hsum; omega
          rw [ih hlen' hsum' hu1_pos hu2_pos hrec, ha]

/-- Prefix-good condition ensuring every prefix of `l` stays above drift slope `7 / 4` up to slack `D₀`. -/
def PrefixGood (D₀ : ℕ) (l : List ℕ) : Prop :=
  ∀ r : ℕ, r < l.length → 7 * (r + 1) ≤ 4 * (l.take (r + 1)).sum + 4 * D₀

theorem syracIterScaledNat_le_of_prefixGood {D₀ : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) :
    syracIterScaledNat l.sum l ≤ l.length * 2 ^ D₀ * 2 ^ l.sum := by
  rw [syracIterScaledNat_eq_sum]
  calc ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
      ≤ ∑ _r ∈ Finset.range l.length, 2 ^ D₀ * 2 ^ l.sum := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hpg_r := hpg r (Finset.mem_range.mp hr)
        have h3_pow4 : (3 ^ r) ^ 4 ≤ (2 ^ ((l.take (r + 1)).sum + D₀)) ^ 4 := by
          calc (3 ^ r) ^ 4 = (3 ^ 4) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm r 4]
            _ ≤ (2 ^ 7) ^ r := Nat.pow_le_pow_left (by decide : 3 ^ 4 ≤ 2 ^ 7) r
            _ = 2 ^ (7 * r) := by rw [← pow_mul]
            _ ≤ 2 ^ (4 * ((l.take (r + 1)).sum + D₀)) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = (2 ^ ((l.take (r + 1)).sum + D₀)) ^ 4 := by rw [← pow_mul, mul_comm]
        have h3_le : 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + D₀) :=
          (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h3_pow4
        have hsum_le : (l.take (r + 1)).sum ≤ l.sum := by
          conv_rhs => rw [← List.take_append_drop (r + 1) l]
          rw [List.sum_append]; exact Nat.le_add_right _ _
        calc 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
            ≤ 2 ^ ((l.take (r + 1)).sum + D₀) * 2 ^ (l.sum - (l.take (r + 1)).sum) :=
              Nat.mul_le_mul_right _ h3_le
          _ = 2 ^ D₀ * (2 ^ (l.take (r + 1)).sum * 2 ^ (l.sum - (l.take (r + 1)).sum)) := by
              rw [pow_add]; ring
          _ = 2 ^ D₀ * 2 ^ l.sum := by rw [← pow_add, Nat.add_sub_cancel' hsum_le]
    _ = l.length * 2 ^ D₀ * 2 ^ l.sum := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Finite set of `m`-tuples with entries in `Finset.Icc 1 B`. -/
def boundedTuples (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (Finset.Icc 1 B).biUnion fun a => (boundedTuples B m).image (fun l => a :: l)

theorem mem_boundedTuples_iff {B m : ℕ} {l : List ℕ} :
    l ∈ boundedTuples B m ↔ l.length = m ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ B := by
  induction m generalizing l with
  | zero =>
    simp only [boundedTuples, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => by subst h; exact ⟨rfl, fun _ hm => by simp at hm⟩, fun h => h.1⟩
  | succ m ih =>
    simp only [boundedTuples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, l', hl', rfl⟩
      rw [ih] at hl'
      refine ⟨by simp [hl'.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm <;> [exact ha; exact hl'.2 x hm]
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        exact ⟨a, hmem a (by simp), l',
          ih.mpr ⟨by simp at hlen; exact hlen, fun x hx => hmem x (by simp [hx])⟩, rfl⟩

/-- Mod-`3^k` rescaled fibre cardinality bound under `PrefixGood D₀` and `l.sum = S_B`. -/
theorem rescaled_fiber_card_le {k j₀ S_B D₀ : ℕ} (_hj₀ : 1 ≤ j₀)
    [DecidablePred (PrefixGood D₀)] (u : ZMod (3 ^ k)) :
    (((boundedTuples S_B j₀).filter (fun l =>
      PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)).card : ℝ) ≤
      (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
  have : NeZero (3 ^ k) := twPref_neZero_three_pow k
  let S_fin := (boundedTuples S_B j₀).filter (fun l =>
    PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)
  let Q : ℕ := 3 ^ k
  let M : ℕ := j₀ * 2 ^ D₀ * 2 ^ S_B
  let target : ZMod Q := (2 : ZMod Q) ^ S_B * u
  let qmap : List ℕ → ℕ := fun l => (syracIterScaledNat S_B l) / Q
  have hmap : ∀ l ∈ S_fin, qmap l ∈ Finset.range (M / Q + 1) := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    have hle : syracIterScaledNat S_B l ≤ M := by
      have hlen : l.length = j₀ := (mem_boundedTuples_iff.mp hbd).1
      rw [← hsum]
      exact (syracIterScaledNat_le_of_prefixGood hpg).trans_eq (by rw [hlen, hsum])
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hinj : Set.InjOn qmap S_fin := by
    intro l₁ hl₁ l₂ hl₂ heq
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hlen1 := (mem_boundedTuples_iff.mp hbd1).1
    have hlen2 := (mem_boundedTuples_iff.mp hbd2).1
    have hpos1 : ∀ a ∈ l₁, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1
    have hpos2 : ∀ a ∈ l₂, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1
    have hz1 : ((syracIterScaledNat S_B l₁ : ℕ) : ZMod Q) = target := by
      rw [show syracIterScaledNat S_B l₁ = syracIterScaledNat l₁.sum l₁ by rw [hsum1],
        syracIterScaledNat_zmod_eq k l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S_B l₂ : ℕ) : ZMod Q) = target := by
      rw [show syracIterScaledNat S_B l₂ = syracIterScaledNat l₂.sum l₂ by rw [hsum2],
        syracIterScaledNat_zmod_eq k l₂, hsum2, hoff2]
    have hmod1 : syracIterScaledNat S_B l₁ % Q = target.val := by rw [← ZMod.val_natCast, hz1]
    have hmod2 : syracIterScaledNat S_B l₂ % Q = target.val := by rw [← ZMod.val_natCast, hz2]
    have hnat_eq : syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ := by
      rw [hsum1, hsum2]
      calc syracIterScaledNat S_B l₁
          = Q * qmap l₁ + syracIterScaledNat S_B l₁ % Q := (Nat.div_add_mod _ Q).symm
        _ = Q * qmap l₂ + syracIterScaledNat S_B l₂ % Q := by rw [heq, hmod1, hmod2]
        _ = syracIterScaledNat S_B l₂ := Nat.div_add_mod _ Q
    exact syracIterScaledNat_injective (hlen1.trans hlen2.symm) (hsum1.trans hsum2.symm)
      hpos1 hpos2 hnat_eq
  have hcard : S_fin.card ≤ M / Q + 1 :=
    (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hcard_r : (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  have hdiv_r : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) :=
    (le_div_iff₀ hQ_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M Q)
  calc (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := hcard_r
    _ ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
        dsimp [M, Q]; push_cast; ring

end
end PostTaoBridge.TwistedPrefixGoodInjectivity

/- APAF Bioinformatics | TwistedPrefixGoodInjectivity.lean | Approved | 2026-12-07 -/
