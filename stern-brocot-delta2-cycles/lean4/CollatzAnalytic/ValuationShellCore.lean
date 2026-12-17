/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BilinearCarryConvolutionEnergy

/-!
# Core Definitions & `2`-Adic Valuation-Shell Machinery (`ValuationShellCore`)

Supporting foundations for `CollatzAnalytic.ValuationShellMultiplicativeConvolution`:
- `Fin L → Bool` word extension, concatenation, prefix/suffix projections, strict-ballot
  validity predicates (with `Decidable` instances), and `2`-adic carry lifts `wordLift`.
- `wordLift_prefix_cast`, `wordLift_bit0_mod_two`, `wordLift_inj`, `ballotValid_iff_join`,
  `diff_mem_valShell_iff`, `wordLift_join_diff_eq`, `crossZMod_neg_arg`,
  `valShell_partition_univ`, `card_fiber_coarse`, `autoZMod_sq_sum_eq_addEnergy`, and
  `projAuto_sq_sum_eq_projAddEnergy`.
-/

namespace CollatzAnalytic.ValuationShellCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy

instance instNeZeroTwoPowVSC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Words, `2`-Adic Lifts, Valuation Shells, & Filtered Autocorrelations -/

/-- Extends a finite length-`L` boolean word by `false` beyond `L`. -/
def extendWord (L : ℕ) (w : Fin L → Bool) : ℕ → Bool :=
  fun k => if h : k < L then w ⟨k, h⟩ else false

/-- Joins a length-`r` prefix word and a length-`m` suffix word into `Fin (r + m) → Bool`. -/
def joinWord (r m : ℕ) (p : Fin r → Bool) (q : Fin m → Bool) : Fin (r + m) → Bool :=
  fun i => if h : i.val < r then p ⟨i.val, h⟩ else q ⟨i.val - r, by omega⟩

/-- Restricts `w : Fin L → Bool` to its length-`r` prefix (`r ≤ L`). -/
def prefWord {L r : ℕ} (hr : r ≤ L) (w : Fin L → Bool) : Fin r → Bool :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

/-- Restricts `w : Fin L → Bool` to its length-`(L - r)` suffix. -/
def suffWord (L r : ℕ) (w : Fin L → Bool) : Fin (L - r) → Bool :=
  fun j => if h : r + j.val < L then w ⟨r + j.val, h⟩ else false

/-- Strict-valley `2`-adic carry lift `-3 ^ (-onesTotal L w) * wordC L w` in `ZMod (2 ^ L)`. -/
noncomputable def wordLift (L : ℕ) (w : ℕ → Bool) : ZMod (2 ^ L) :=
  -((inv3ZMod L) ^ (onesTotal L w) * (wordC L w : ZMod (2 ^ L)))

/-- `2`-adic valuation shell `{d ∈ ZMod (2 ^ L) | v₂(d) = r}` (`d % 2^(r+1) = 2^r`). -/
def valShell (L r : ℕ) : Finset (ZMod (2 ^ L)) :=
  Finset.univ.filter (fun d : ZMod (2 ^ L) => d.val % 2 ^ (r + 1) = 2 ^ r)

/-- Uncentred autocorrelation `∑ x, f x * f (x + d)` on `ZMod (2 ^ L)`. -/
noncomputable def autoZMod (L : ℕ) (f : ZMod (2 ^ L) → ℝ) (d : ZMod (2 ^ L)) : ℝ :=
  ∑ x : ZMod (2 ^ L), f x * f (x + d)

/-- Symmetric branch cross-correlation on `ZMod (2 ^ L)`. -/
noncomputable def crossZMod (L : ℕ) (f₀ f₁ : ZMod (2 ^ L) → ℝ) (d : ZMod (2 ^ L)) : ℝ :=
  (∑ x : ZMod (2 ^ L), f₀ x * f₁ (x + d)) + (∑ x : ZMod (2 ^ L), f₁ x * f₀ (x + d))

/-- Kernel annihilating every `2 ^ (L - M)` coset (the low-`M`-bit Vaaler condition). -/
def IsCoarseFiltered (L M : ℕ) (K : ZMod (2 ^ L) → ℝ) : Prop :=
  ∀ r : ZMod (2 ^ (L - M)),
    ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val), K d = 0

/-- Strict-ballot validity `2 ^ (t + 1) < 3 ^ (A_{t+1}(w) + s₀)` for all `t < L`. -/
def ballotValid (s₀ L : ℕ) (w : Fin L → Bool) : Prop :=
  ∀ t : Fin L, 2 ^ (t.val + 1) < 3 ^ (onesTotal (t.val + 1) (extendWord L w) + s₀)

instance instDecidableBallotValid (s₀ L : ℕ) (w : Fin L → Bool) :
    Decidable (ballotValid s₀ L w) := by
  unfold ballotValid; infer_instance

/-- Shifted suffix ballot validity `2 ^ (r + k + 1) < 3 ^ (a + A_{k+1}(q) + s₀)`. -/
def suffixBallotValid (s₀ r a m : ℕ) (q : Fin m → Bool) : Prop :=
  ∀ k : Fin m, 2 ^ (r + k.val + 1) < 3 ^ (a + onesTotal (k.val + 1) (extendWord m q) + s₀)

instance instDecidableSuffixBallotValid (s₀ r a m : ℕ) (q : Fin m → Bool) :
    Decidable (suffixBallotValid s₀ r a m q) := by
  unfold suffixBallotValid; infer_instance

/-- Indicator of strict-ballot word lifts in `ZMod (2 ^ L)`. -/
noncomputable def ballotLiftInd (s₀ L : ℕ) (x : ZMod (2 ^ L)) : ℝ :=
  ∑ w ∈ Finset.univ.filter (ballotValid s₀ L),
    if wordLift L (extendWord L w) = x then (1 : ℝ) else 0

/-- Branch-`b` suffix ballot indicator in `ZMod (2 ^ m)` (`b = false` or `true`). -/
noncomputable def branchSuffixInd (s₀ r a m : ℕ) (b : Bool) (x : ZMod (2 ^ m)) : ℝ :=
  ∑ q ∈ Finset.univ.filter
      (fun q : Fin m → Bool =>
        suffixBallotValid s₀ r a m q ∧ (if h : 0 < m then q ⟨0, h⟩ = b else False)),
    if wordLift m (extendWord m q) = x then (1 : ℝ) else 0

/-- Number of length-`r` valid ballot prefixes with `onesTotal r p = a`. -/
def ballotPrefixCount (s₀ r a : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin r → Bool => ballotValid s₀ r p ∧ onesTotal r (extendWord r p) = a)).card

/-- Coset-projected autocorrelation onto `ZMod (2 ^ (L - M))`. -/
noncomputable def projAuto (L M : ℕ) (f : ZMod (2 ^ L) → ℝ) (r : ZMod (2 ^ (L - M))) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
    autoZMod L f d

/-- `2 ^ M`-filtered autocorrelation `autoZMod - avg_coset(autoZMod)`. -/
noncomputable def autoFilt (L M : ℕ) (f : ZMod (2 ^ L) → ℝ) (d : ZMod (2 ^ L)) : ℝ :=
  autoZMod L f d -
    projAuto L M f ((d.val % 2 ^ (L - M) : ℕ) : ZMod (2 ^ (L - M))) / (2 : ℝ) ^ M

/-- Mean of `A` on valuation shell `valShell L r`. -/
noncomputable def shellMean (L : ℕ) (A : ZMod (2 ^ L) → ℝ) (r : ℕ) : ℝ :=
  (∑ d ∈ valShell L r, A d) / ((valShell L r).card : ℝ)

/-! ## 2. Prefix-Suffix Cut Algebra & `2`-Adic Lift Isometry -/

lemma zmod_castHom_val_eq {a b : ℕ} [NeZero a] [NeZero b] (hab : a ∣ b) (z : ZMod b) :
    (ZMod.castHom hab (ZMod a) z).val = z.val % a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [map_natCast, ZMod.val_natCast]

lemma three_inv3_cancel (n : ℕ) : (3 : ZMod (2 ^ n)) * inv3ZMod n = 1 := by
  have hcop : Nat.Coprime 3 (2 ^ n) :=
    ((Nat.coprime_two_left.mpr (by decide : Odd 3)).pow n 1).symm
  let u := ZMod.unitOfCoprime 3 hcop
  change (u : ZMod (2 ^ n)) * ((u⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma inv3ZMod_val_odd {L : ℕ} (hL : 1 ≤ L) : (inv3ZMod L).val % 2 = 1 := by
  have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
  have hmod := congrArg (fun z : ZMod (2 ^ L) => z.val % 2) (three_inv3_cancel L)
  have h3d : (3 : ZMod (2 ^ L)).val % 2 = 1 := by
    show ((3 : ℕ) : ZMod (2 ^ L)).val % 2 = 1
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd 3 (dvd_pow_self 2 (by omega))]
  have h3v : ((3 : ZMod (2 ^ L)) * inv3ZMod L).val % 2 = (3 * (inv3ZMod L).val) % 2 := by
    rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.mul_mod, h3d]; omega
  rw [ZMod.val_one] at hmod
  omega

lemma inv3_pow_cancel (n A : ℕ) :
    (3 : ZMod (2 ^ n)) ^ A * (inv3ZMod n) ^ A = 1 := by
  rw [← mul_pow, three_inv3_cancel, one_pow]

lemma wordLift_linear_eq_zero (n : ℕ) (w : ℕ → Bool) :
    ((3 ^ onesTotal n w * (wordLift n w).val + wordC n w : ℕ) : ZMod (2 ^ n)) = 0 := by
  unfold wordLift
  set α : ZMod (2 ^ n) := -((inv3ZMod n) ^ onesTotal n w * (wordC n w : ZMod (2 ^ n)))
  push_cast
  rw [ZMod.natCast_zmod_val α]
  calc (3 : ZMod (2 ^ n)) ^ onesTotal n w * α + (wordC n w : ZMod (2 ^ n))
      = -((3 : ZMod (2 ^ n)) ^ onesTotal n w * (inv3ZMod n) ^ onesTotal n w) *
          (wordC n w : ZMod (2 ^ n)) + (wordC n w : ZMod (2 ^ n)) := by dsimp [α]; ring
    _ = -1 * (wordC n w : ZMod (2 ^ n)) + (wordC n w : ZMod (2 ^ n)) := by
          rw [inv3_pow_cancel]
    _ = 0 := by ring

lemma inv3_castHom_eq {K L : ℕ} (hKL : K ≤ L) :
    ZMod.castHom (Nat.pow_dvd_pow 2 hKL) (ZMod (2 ^ K)) (inv3ZMod L) = inv3ZMod K := by
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 hKL) (ZMod (2 ^ K))
  have h3 : (3 : ZMod (2 ^ K)) * proj (inv3ZMod L) = 1 := by
    have hmap := congrArg proj (three_inv3_cancel L)
    simpa [proj, map_mul, map_one, map_ofNat] using hmap
  calc proj (inv3ZMod L)
      = (inv3ZMod K * (3 : ZMod (2 ^ K))) * proj (inv3ZMod L) := by
          rw [mul_comm (inv3ZMod K), three_inv3_cancel, one_mul]
    _ = inv3ZMod K * ((3 : ZMod (2 ^ K)) * proj (inv3ZMod L)) := by ring
    _ = inv3ZMod K := by rw [h3, mul_one]

lemma wordLift_congr {n : ℕ} {w₁ w₂ : ℕ → Bool}
    (h : ∀ k < n, w₁ k = w₂ k) : wordLift n w₁ = wordLift n w₂ := by
  unfold wordLift
  rw [onesTotal_congr h, wordC_congr h]

lemma wordLift_prefix_cast {K L : ℕ} (hKL : K ≤ L) (w : ℕ → Bool) :
    ZMod.castHom (Nat.pow_dvd_pow 2 hKL) (ZMod (2 ^ K)) (wordLift L w) = wordLift K w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hKL
  have hsplit := bilinear_prefix_suffix_wordC_and_carry_convolution K m w
  have hy := wordLift_linear_eq_zero (K + m) w
  rw [hsplit.1] at hy
  have hmod := (hsplit.2.2 (wordLift (K + m) w).val hy).1
  apply ZMod.val_injective
  rw [zmod_castHom_val_eq, hmod]
  let hdvd : K ≤ K + m := Nat.le_add_right K m
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 hdvd) (ZMod (2 ^ K))
  have hmap : proj (-((inv3ZMod (K + m)) ^ onesTotal K w * (wordC K w : ZMod (2 ^ (K + m))))) =
      wordLift K w := by
    simp only [proj, map_neg, map_mul, map_pow, map_natCast, inv3_castHom_eq hdvd]
    rfl
  rw [← hmap, zmod_castHom_val_eq]

lemma wordLift_mod_val {K L : ℕ} (hKL : K ≤ L) (w : ℕ → Bool) :
    (wordLift L w).val % 2 ^ K = (wordLift K w).val := by
  have h1 := congrArg ZMod.val (wordLift_prefix_cast hKL w)
  rwa [zmod_castHom_val_eq] at h1

lemma wordLift_bit0_mod_two (n : ℕ) (w : ℕ → Bool) :
    (wordLift (n + 1) w).val % 2 = if w 0 then 1 else 0 := by
  have hm := wordLift_mod_val (Nat.succ_le_succ (Nat.zero_le n)) w
  rw [show (wordLift (n + 1) w).val % 2 = (wordLift (n + 1) w).val % 2 ^ 1 by simp, hm]
  have h1 : onesTotal 1 w = if w 0 then 1 else 0 := by
    unfold onesTotal
    rw [Finset.range_one]
    cases hw : w 0 <;> simp [Finset.filter_singleton, hw]
  have h2 : wordC 1 w = if w 0 then 1 else 0 := by
    have hs := wordC_succ 0 w
    have hc0 : wordC 0 w = 0 := by unfold wordC; simp
    rw [hc0] at hs; simpa using hs
  have hinv1 : inv3ZMod 1 = 1 := by
    have h3 := three_inv3_cancel 1
    have h3_eq : (3 : ZMod (2 ^ 1)) = 1 := by decide
    rw [h3_eq, one_mul] at h3
    exact h3
  cases hw : w 0
  · simp [wordLift, h1, h2, hw]
  · simp only [wordLift, h1, h2, hw, ↓reduceIte, pow_one, Nat.cast_one, mul_one, hinv1]
    decide

lemma wordLift_inj (L : ℕ) :
    Function.Injective (fun w : Fin L → Bool => wordLift L (extendWord L w)) := by
  induction L with
  | zero =>
      intro w₁ w₂ _
      exact Subsingleton.elim w₁ w₂
  | succ L ih =>
      intro w₁ w₂ heq
      dsimp only at heq
      have hbit0 : w₁ 0 = w₂ 0 := by
        have hmod := congrArg (fun z : ZMod (2 ^ (L + 1)) => z.val % 2) heq
        rw [wordLift_bit0_mod_two, wordLift_bit0_mod_two] at hmod
        dsimp [extendWord] at hmod
        cases h1 : w₁ 0 <;> cases h2 : w₂ 0 <;> simp_all
      have hcut1 := bilinear_prefix_suffix_wordC_and_carry_convolution 1 L (extendWord (L + 1) w₁)
      have hcut2 := bilinear_prefix_suffix_wordC_and_carry_convolution 1 L (extendWord (L + 1) w₂)
      have hy1 : ((3 ^ (onesTotal 1 (extendWord (L + 1) w₁) +
          onesTotal L (shiftWord 1 (extendWord (L + 1) w₁))) *
          (wordLift (L + 1) (extendWord (L + 1) w₁)).val +
          wordC (1 + L) (extendWord (L + 1) w₁) : ℕ) : ZMod (2 ^ (1 + L))) = 0 := by
        rw [← hcut1.1, Nat.add_comm 1 L]
        exact wordLift_linear_eq_zero (L + 1) (extendWord (L + 1) w₁)
      have hy2 : ((3 ^ (onesTotal 1 (extendWord (L + 1) w₂) +
          onesTotal L (shiftWord 1 (extendWord (L + 1) w₂))) *
          (wordLift (L + 1) (extendWord (L + 1) w₂)).val +
          wordC (1 + L) (extendWord (L + 1) w₂) : ℕ) : ZMod (2 ^ (1 + L))) = 0 := by
        rw [← hcut2.1, Nat.add_comm 1 L]
        exact wordLift_linear_eq_zero (L + 1) (extendWord (L + 1) w₂)
      have hc1 := (hcut1.2.2 _ hy1).2.1
      have hc2 := (hcut2.2.2 _ hy2).2.1
      have h0eq : extendWord (L + 1) w₁ 0 = extendWord (L + 1) w₂ 0 := by
        dsimp [extendWord]; simp [hbit0]
      have hA1 : onesTotal 1 (extendWord (L + 1) w₁) = onesTotal 1 (extendWord (L + 1) w₂) :=
        onesTotal_congr fun k hk => by rw [show k = 0 by omega]; exact h0eq
      have hC1 : wordC 1 (extendWord (L + 1) w₁) = wordC 1 (extendWord (L + 1) w₂) :=
        wordC_congr fun k hk => by rw [show k = 0 by omega]; exact h0eq
      rw [heq] at hc1
      have hdiff : (inv3ZMod L) ^ onesTotal 1 (extendWord (L + 1) w₂) *
          (wordLift L (shiftWord 1 (extendWord (L + 1) w₁)) -
            wordLift L (shiftWord 1 (extendWord (L + 1) w₂))) = 0 := by
        have heqc := hc1.symm.trans hc2
        rw [hA1, hC1] at heqc
        have heq_rhs : (inv3ZMod L) ^ onesTotal 1 (extendWord (L + 1) w₂) *
            (((-((inv3ZMod L) ^ onesTotal L (shiftWord 1 (extendWord (L + 1) w₁)) *
              (wordC L (shiftWord 1 (extendWord (L + 1) w₁)) : ZMod (2 ^ L)))).val : ℕ) : ZMod (2 ^ L)) =
            (inv3ZMod L) ^ onesTotal 1 (extendWord (L + 1) w₂) *
            (((-((inv3ZMod L) ^ onesTotal L (shiftWord 1 (extendWord (L + 1) w₂)) *
              (wordC L (shiftWord 1 (extendWord (L + 1) w₂)) : ZMod (2 ^ L)))).val : ℕ) : ZMod (2 ^ L)) := by
          linear_combination heqc
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at heq_rhs
        change (inv3ZMod L) ^ onesTotal 1 (extendWord (L + 1) w₂) *
            wordLift L (shiftWord 1 (extendWord (L + 1) w₁)) =
          (inv3ZMod L) ^ onesTotal 1 (extendWord (L + 1) w₂) *
            wordLift L (shiftWord 1 (extendWord (L + 1) w₂)) at heq_rhs
        linear_combination heq_rhs
      have hsuff_eq : wordLift L (shiftWord 1 (extendWord (L + 1) w₁)) =
          wordLift L (shiftWord 1 (extendWord (L + 1) w₂)) := by
        set A := onesTotal 1 (extendWord (L + 1) w₂)
        have hmul3 : (3 : ZMod (2 ^ L)) ^ A * ((inv3ZMod L) ^ A *
            (wordLift L (shiftWord 1 (extendWord (L + 1) w₁)) -
              wordLift L (shiftWord 1 (extendWord (L + 1) w₂)))) = 0 := by
          rw [hdiff, mul_zero]
        rw [← mul_assoc, inv3_pow_cancel, one_mul, sub_eq_zero] at hmul3
        exact hmul3
      let s₁ : Fin L → Bool := fun j => w₁ j.succ
      let s₂ : Fin L → Bool := fun j => w₂ j.succ
      have hs1_c : wordLift L (shiftWord 1 (extendWord (L + 1) w₁)) = wordLift L (extendWord L s₁) := by
        refine wordLift_congr fun k hk => ?_
        dsimp [shiftWord, extendWord, s₁]
        simp [hk, Nat.add_comm]
      have hs2_c : wordLift L (shiftWord 1 (extendWord (L + 1) w₂)) = wordLift L (extendWord L s₂) := by
        refine wordLift_congr fun k hk => ?_
        dsimp [shiftWord, extendWord, s₂]
        simp [hk, Nat.add_comm]
      rw [hs1_c, hs2_c] at hsuff_eq
      have hs_eq := ih hsuff_eq
      ext i
      cases i using Fin.cases with
      | zero => exact hbit0
      | succ j => exact congrArg (fun f => f j) hs_eq

lemma ballotValid_iff_join {s₀ r L : ℕ} (hr : r ≤ L) (w : Fin L → Bool) :
    ballotValid s₀ L w ↔
      ballotValid s₀ r (prefWord hr w) ∧
        suffixBallotValid s₀ r (onesTotal r (extendWord r (prefWord hr w))) (L - r) (suffWord L r w) := by
  have hext_pref : ∀ k < r, extendWord L w k = extendWord r (prefWord hr w) k := by
    intro k hk; dsimp [extendWord, prefWord]; simp [hk, lt_of_lt_of_le hk hr]
  have hext_suff : ∀ k < L - r, extendWord L w (k + r) = extendWord (L - r) (suffWord L r w) k := by
    intro k hk; dsimp [extendWord, suffWord]; rw [Nat.add_comm k r]; simp [hk, show r + k < L by omega]
  constructor
  · intro hv
    refine ⟨fun t => ?_, fun k => ?_⟩
    · have ht_lt := t.isLt
      have ht := hv ⟨t.val, lt_of_lt_of_le ht_lt hr⟩
      dsimp only at ht
      rwa [onesTotal_congr (fun i hi => hext_pref i (Nat.lt_of_lt_of_le hi ht_lt))] at ht
    · have hk_lt := k.isLt
      have hkL : r + k.val < L := by omega
      have hkv := hv ⟨r + k.val, hkL⟩
      have hoa : onesTotal (r + k.val + 1) (extendWord L w) =
          onesTotal r (extendWord r (prefWord hr w)) +
            onesTotal (k.val + 1) (extendWord (L - r) (suffWord L r w)) := by
        rw [Nat.add_assoc, onesTotal_append]
        rw [onesTotal_congr (fun i hi => hext_pref i hi)]
        rw [onesTotal_congr (fun i hi => hext_suff i (lt_of_lt_of_le hi (by omega)))]
      dsimp only at hkv
      rwa [hoa] at hkv
  · rintro ⟨hp, hq⟩ t
    have ht_lt := t.isLt
    by_cases ht : t.val < r
    · have hpt := hp ⟨t.val, ht⟩
      rwa [← onesTotal_congr (fun i hi => hext_pref i (by omega))] at hpt
    · have hkr : t.val - r < L - r := by omega
      have hqk := hq ⟨t.val - r, hkr⟩
      have heq_idx : r + (t.val - r) + 1 = t.val + 1 := by omega
      have hoa : onesTotal (t.val + 1) (extendWord L w) =
          onesTotal r (extendWord r (prefWord hr w)) +
            onesTotal ((t.val - r) + 1) (extendWord (L - r) (suffWord L r w)) := by
        rw [← heq_idx, Nat.add_assoc, onesTotal_append]
        rw [onesTotal_congr (fun i hi => hext_pref i hi)]
        rw [onesTotal_congr (fun i hi => hext_suff i (by omega))]
      dsimp only at hqk
      rw [heq_idx] at hqk
      rwa [hoa]

lemma diff_mem_valShell_iff {L r : ℕ} (hr : r < L) (w₁ w₂ : Fin L → Bool) :
    (wordLift L (extendWord L w₂) - wordLift L (extendWord L w₁)) ∈ valShell L r ↔
      (∀ i : Fin r, w₁ ⟨i.val, lt_trans i.isLt hr⟩ = w₂ ⟨i.val, lt_trans i.isLt hr⟩) ∧
        w₁ ⟨r, hr⟩ ≠ w₂ ⟨r, hr⟩ := by
  have hrle : r ≤ L := le_of_lt hr
  have hr1le : r + 1 ≤ L := hr
  set d : ZMod (2 ^ L) := wordLift L (extendWord L w₂) - wordLift L (extendWord L w₁)
  have hd_eq : ∀ K : ℕ, (hK : K ≤ L) →
      (d.val % 2 ^ K = 0 ↔ wordLift K (extendWord K (prefWord hK w₁)) =
        wordLift K (extendWord K (prefWord hK w₂))) := by
    intro K hK
    let proj := ZMod.castHom (Nat.pow_dvd_pow 2 hK) (ZMod (2 ^ K))
    have hcast_d : proj d = wordLift K (extendWord L w₂) - wordLift K (extendWord L w₁) := by
      change proj (wordLift L (extendWord L w₂) - wordLift L (extendWord L w₁)) = _
      rw [map_sub, wordLift_prefix_cast hK, wordLift_prefix_cast hK]
    have hpref : ∀ w : Fin L → Bool,
        wordLift K (extendWord L w) = wordLift K (extendWord K (prefWord hK w)) := by
      intro w; refine wordLift_congr fun k hk => ?_
      dsimp [extendWord, prefWord]; simp [hk, lt_of_lt_of_le hk hK]
    rw [hpref w₁, hpref w₂] at hcast_d
    constructor
    · intro h0
      have hp0 : proj d = 0 := by
        apply ZMod.val_injective
        rw [zmod_castHom_val_eq, h0, ZMod.val_zero]
      rw [hp0] at hcast_d
      exact (sub_eq_zero.mp hcast_d.symm).symm
    · intro heq
      have hp0 : proj d = 0 := by rw [hcast_d, heq, sub_self]
      rw [← zmod_castHom_val_eq (Nat.pow_dvd_pow 2 hK) d, hp0, ZMod.val_zero]
  have hshell_equiv : d ∈ valShell L r ↔ d.val % 2 ^ r = 0 ∧ d.val % 2 ^ (r + 1) ≠ 0 := by
    simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_pow : 0 < 2 ^ r := pow_pos (by decide) r
    have h2r1 : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
    have hdvd2r : 2 ^ r ∣ 2 ^ (r + 1) := ⟨2, h2r1⟩
    constructor
    · intro hm
      refine ⟨?_, by rw [hm]; exact hlt_pow.ne'⟩
      have hdiv := Nat.mod_mod_of_dvd d.val hdvd2r
      rw [← hdiv, hm, Nat.mod_self]
    · rintro ⟨hmr, hmr1⟩
      have hdvd : 2 ^ r ∣ d.val % 2 ^ (r + 1) := by
        apply Nat.dvd_of_mod_eq_zero
        have hdiv := Nat.mod_mod_of_dvd d.val hdvd2r
        rwa [hdiv]
      obtain ⟨q, hq⟩ := hdvd
      have hql : d.val % 2 ^ (r + 1) < 2 ^ r * 2 := by
        rw [← h2r1]; exact Nat.mod_lt _ (pow_pos (by decide) _)
      have hq_lt2 : q < 2 := by nlinarith
      have hq_ne0 : q ≠ 0 := fun hq0 => hmr1 (by rw [hq, hq0, mul_zero])
      have hq1 : q = 1 := by omega
      rw [hq, hq1, mul_one]
  rw [hshell_equiv, hd_eq r hrle, ne_eq, hd_eq (r + 1) hr1le]
  constructor
  · rintro ⟨h_inj_r, h_ne_r1⟩
    have hp_r := wordLift_inj r h_inj_r
    have hp_eq : ∀ i : Fin r, w₁ ⟨i.val, lt_trans i.isLt hr⟩ = w₂ ⟨i.val, lt_trans i.isLt hr⟩ :=
      fun i => congrArg (fun f => f i) hp_r
    refine ⟨hp_eq, fun hr_eq => h_ne_r1 ?_⟩
    apply congrArg (fun p => wordLift (r + 1) (extendWord (r + 1) p))
    ext j
    by_cases hj : j.val < r
    · exact hp_eq ⟨j.val, hj⟩
    · have hj_lt := j.isLt
      have hjr : j.val = r := by omega
      dsimp [prefWord]; simp [hjr, hr_eq]
  · rintro ⟨hp_eq, hr_ne⟩
    refine ⟨?_, fun h_inj_r1 => hr_ne ?_⟩
    · apply congrArg (fun p => wordLift r (extendWord r p))
      ext i; exact hp_eq i
    · have hp_r1 := wordLift_inj (r + 1) h_inj_r1
      exact congrArg (fun f => f ⟨r, Nat.lt_succ_self r⟩) hp_r1

lemma crossZMod_neg_arg (L : ℕ) (f₀ f₁ : ZMod (2 ^ L) → ℝ) (v : ZMod (2 ^ L)) :
    crossZMod L f₀ f₁ (-v) = crossZMod L f₀ f₁ v := by
  unfold crossZMod
  have h1 : (∑ x : ZMod (2 ^ L), f₀ x * f₁ (x + -v)) = ∑ y : ZMod (2 ^ L), f₁ y * f₀ (y + v) := by
    refine Fintype.sum_equiv (Equiv.subRight v) _ _ fun x => ?_
    change f₀ x * f₁ (x + -v) = f₁ (x - v) * f₀ ((x - v) + v)
    rw [← sub_eq_add_neg, sub_add_cancel, mul_comm]
  have h2 : (∑ x : ZMod (2 ^ L), f₁ x * f₀ (x + -v)) = ∑ y : ZMod (2 ^ L), f₀ y * f₁ (y + v) := by
    refine Fintype.sum_equiv (Equiv.subRight v) _ _ fun x => ?_
    change f₁ x * f₀ (x + -v) = f₀ (x - v) * f₁ ((x - v) + v)
    rw [← sub_eq_add_neg, sub_add_cancel, mul_comm]
  rw [h1, h2, add_comm]

lemma wordLift_join_diff_eq {r m : ℕ}
    (p : Fin r → Bool) (q₁ q₂ : Fin m → Bool) (u : ZMod (2 ^ m)) :
    (wordLift (r + m) (extendWord (r + m) (joinWord r m p q₂)) -
        wordLift (r + m) (extendWord (r + m) (joinWord r m p q₁)) =
      ((2 ^ r * u.val : ℕ) : ZMod (2 ^ (r + m)))) ↔
    wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) =
      (3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p) * u := by
  set L := r + m
  set w₁ := extendWord L (joinWord r m p q₁)
  set w₂ := extendWord L (joinWord r m p q₂)
  set y₁ := (wordLift L w₁).val
  set y₂ := (wordLift L w₂).val
  have hpre_eq : ∀ k < r, w₁ k = w₂ k := by
    intro k hk; dsimp [w₁, w₂, extendWord, joinWord]; simp [hk, show k < L by omega]
  have hsuff1 : ∀ k < m, shiftWord r w₁ k = extendWord m q₁ k := by
    intro k hk; dsimp [shiftWord, w₁, extendWord, joinWord]
    simp [hk, show ¬ r + k < r by omega, show r + k < L by omega]
  have hsuff2 : ∀ k < m, shiftWord r w₂ k = extendWord m q₂ k := by
    intro k hk; dsimp [shiftWord, w₂, extendWord, joinWord]
    simp [hk, show ¬ r + k < r by omega, show r + k < L by omega]
  have hcut1 := bilinear_prefix_suffix_wordC_and_carry_convolution r m w₁
  have hcut2 := bilinear_prefix_suffix_wordC_and_carry_convolution r m w₂
  have hy1 : ((3 ^ (onesTotal r w₁ + onesTotal m (shiftWord r w₁)) * y₁ +
      wordC (r + m) w₁ : ℕ) : ZMod (2 ^ (r + m))) = 0 := by
    rw [← hcut1.1]; exact wordLift_linear_eq_zero L w₁
  have hy2 : ((3 ^ (onesTotal r w₂ + onesTotal m (shiftWord r w₂)) * y₂ +
      wordC (r + m) w₂ : ℕ) : ZMod (2 ^ (r + m))) = 0 := by
    rw [← hcut2.1]; exact wordLift_linear_eq_zero L w₂
  have hc1 := hcut1.2.2 y₁ hy1
  have hc2 := hcut2.2.2 y₂ hy2
  have hmodr : y₁ % 2 ^ r = y₂ % 2 ^ r := by
    have hA1 : onesTotal r w₁ = onesTotal r w₂ := onesTotal_congr hpre_eq
    have hC1 : wordC r w₁ = wordC r w₂ := wordC_congr hpre_eq
    rw [hc1.1, hc2.1]; simp [hA1, hC1]
  have hA1_pref : onesTotal r w₁ = onesTotal r (extendWord r p) := by
    refine onesTotal_congr fun k hk => ?_
    dsimp [w₁, extendWord, joinWord]; simp [hk, show k < L by omega]
  have hconv_sub : ((y₂ / 2 ^ r : ℕ) : ZMod (2 ^ m)) - ((y₁ / 2 ^ r : ℕ) : ZMod (2 ^ m)) =
      (inv3ZMod m) ^ onesTotal r (extendWord r p) *
        (wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁)) := by
    have hA1 : onesTotal r w₁ = onesTotal r w₂ := onesTotal_congr hpre_eq
    have hC1 : wordC r w₁ = wordC r w₂ := wordC_congr hpre_eq
    have hb1 : (-((inv3ZMod m) ^ onesTotal m (shiftWord r w₁) *
        (wordC m (shiftWord r w₁) : ZMod (2 ^ m)))) = wordLift m (extendWord m q₁) :=
      wordLift_congr hsuff1
    have hb2 : (-((inv3ZMod m) ^ onesTotal m (shiftWord r w₂) *
        (wordC m (shiftWord r w₂) : ZMod (2 ^ m)))) = wordLift m (extendWord m q₂) :=
      wordLift_congr hsuff2
    have h1 := hc1.2.1
    have h2 := hc2.2.1
    rw [← hA1, ← hC1] at h2
    have hdiff : ((y₂ / 2 ^ r : ℕ) : ZMod (2 ^ m)) - ((y₁ / 2 ^ r : ℕ) : ZMod (2 ^ m)) =
        (inv3ZMod m) ^ onesTotal r w₁ *
          (((-((inv3ZMod m) ^ onesTotal m (shiftWord r w₂) *
              (wordC m (shiftWord r w₂) : ZMod (2 ^ m)))).val : ℕ) : ZMod (2 ^ m)) -
        (inv3ZMod m) ^ onesTotal r w₁ *
          (((-((inv3ZMod m) ^ onesTotal m (shiftWord r w₁) *
              (wordC m (shiftWord r w₁) : ZMod (2 ^ m)))).val : ℕ) : ZMod (2 ^ m)) := by
      linear_combination h2 - h1
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hb1, hb2, hA1_pref] at hdiff
    linear_combination hdiff
  have hz_equiv : (wordLift L w₂ - wordLift L w₁ = ((2 ^ r * u.val : ℕ) : ZMod (2 ^ L))) ↔
      ((y₂ / 2 ^ r : ℕ) : ZMod (2 ^ m)) - ((y₁ / 2 ^ r : ℕ) : ZMod (2 ^ m)) = u := by
    have hdecomp1 : (y₁ : ℤ) = (2 ^ r : ℤ) * ((y₁ / 2 ^ r : ℕ) : ℤ) + ((y₁ % 2 ^ r : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod y₁ (2 ^ r)).symm
    have hdecomp2 : (y₂ : ℤ) = (2 ^ r : ℤ) * ((y₂ / 2 ^ r : ℕ) : ℤ) + ((y₂ % 2 ^ r : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod y₂ (2 ^ r)).symm
    have hm_int : ((y₁ % 2 ^ r : ℕ) : ℤ) = ((y₂ % 2 ^ r : ℕ) : ℤ) := by exact_mod_cast hmodr
    have hdiff_int : (y₂ : ℤ) - (y₁ : ℤ) - (2 ^ r * u.val : ℤ) =
        (2 ^ r : ℤ) * (((y₂ / 2 ^ r : ℕ) : ℤ) - ((y₁ / 2 ^ r : ℕ) : ℤ) - (u.val : ℤ)) := by
      linarith
    have hL_pow : (2 ^ L : ℤ) = (2 ^ r : ℤ) * (2 ^ m : ℤ) := by
      dsimp [L]; rw [pow_add]
    have hLHS : (wordLift L w₂ - wordLift L w₁ = ((2 ^ r * u.val : ℕ) : ZMod (2 ^ L))) ↔
        (2 ^ L : ℤ) ∣ (y₂ : ℤ) - (y₁ : ℤ) - (2 ^ r * u.val : ℤ) := by
      have hcast_l : ((((y₂ : ℤ) - (y₁ : ℤ) - (2 ^ r * u.val : ℤ) : ℤ) : ZMod (2 ^ L))) =
          wordLift L w₂ - wordLift L w₁ - ((2 ^ r * u.val : ℕ) : ZMod (2 ^ L)) := by
        rw [Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
        simp
      rw [← sub_eq_zero, ← hcast_l]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ L)
    have hRHS : ((y₂ / 2 ^ r : ℕ) : ZMod (2 ^ m)) - ((y₁ / 2 ^ r : ℕ) : ZMod (2 ^ m)) = u ↔
        (2 ^ m : ℤ) ∣ (((y₂ / 2 ^ r : ℕ) : ℤ) - ((y₁ / 2 ^ r : ℕ) : ℤ) - (u.val : ℤ)) := by
      have hcast_r : (((((y₂ / 2 ^ r : ℕ) : ℤ) - ((y₁ / 2 ^ r : ℕ) : ℤ) - (u.val : ℤ) : ℤ) : ZMod (2 ^ m))) =
          ((y₂ / 2 ^ r : ℕ) : ZMod (2 ^ m)) - ((y₁ / 2 ^ r : ℕ) : ZMod (2 ^ m)) - u := by
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val]
      rw [← sub_eq_zero, ← hcast_r]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ m)
    rw [hLHS, hRHS, hdiff_int, hL_pow]
    exact mul_dvd_mul_iff_left (by positivity : (2 ^ r : ℤ) ≠ 0)
  rw [hz_equiv, hconv_sub]
  set A := onesTotal r (extendWord r p)
  constructor
  · intro heq
    have hmul := congrArg ((3 : ZMod (2 ^ m)) ^ A * ·) heq
    rw [← mul_assoc, inv3_pow_cancel, one_mul] at hmul; exact hmul
  · intro heq
    rw [heq]
    have hmul : (inv3ZMod m) ^ A * (3 : ZMod (2 ^ m)) ^ A = 1 := by rw [mul_comm, inv3_pow_cancel]
    calc (inv3ZMod m) ^ A * ((3 : ZMod (2 ^ m)) ^ A * u)
        = ((inv3ZMod m) ^ A * (3 : ZMod (2 ^ m)) ^ A) * u := by ring
      _ = u := by rw [hmul, one_mul]

/-! ## 3. Valuation-Shell Partition & Autocorrelation Energy Identities -/

lemma valShell_partition_univ (L : ℕ) (φ : ZMod (2 ^ L) → ℝ) :
    (∑ d : ZMod (2 ^ L), φ d) =
      φ 0 + ∑ r ∈ Finset.range L, ∑ d ∈ valShell L r, φ d := by
  have hdisj0 : ∀ r ∈ Finset.range L, (0 : ZMod (2 ^ L)) ∉ valShell L r := by
    intro r _ hm
    simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_zero, Nat.zero_mod] at hm
    exact (pow_pos (by decide : 0 < 2) r).ne hm
  have hdisj_lt : ∀ a b : ℕ, a < b → Disjoint (valShell L a) (valShell L b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro d h₁ h₂
    simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hdvd : 2 ^ (a + 1) ∣ 2 ^ (b + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hm1 := Nat.mod_mod_of_dvd d.val hdvd
    rw [h₂] at hm1
    have hdvd2 : 2 ^ (a + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_eq_zero_of_dvd hdvd2, h₁] at hm1
    exact (pow_pos (by decide : 0 < 2) a).ne hm1
  have hdisj : (Finset.range L : Set ℕ).PairwiseDisjoint (valShell L) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact hdisj_lt r₁ r₂ hlt
    · exact absurd heq hne
    · exact (hdisj_lt r₂ r₁ hgt).symm
  have huniv : Finset.univ = insert (0 : ZMod (2 ^ L)) ((Finset.range L).biUnion (valShell L)) := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, true_iff]
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      have hdval : 0 < d.val := by
        apply Nat.pos_of_ne_zero
        intro h
        apply hd0
        apply ZMod.val_injective
        rw [h, ZMod.val_zero]
      have hdlt : d.val < 2 ^ L := ZMod.val_lt d
      have hL_pos : 0 < L := by
        by_contra hL0
        have hLe : L = 0 := by omega
        subst hLe
        have hd1 : d.val < 1 := by simpa using hdlt
        omega
      let s := (Finset.filter (fun r => d.val % 2 ^ (r + 1) ≠ 0) (Finset.range L))
      have hne_s : s.Nonempty := by
        refine ⟨L - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [show L - 1 + 1 = L by omega, Nat.mod_eq_of_lt hdlt]
        exact hdval.ne'
      let r₀ := s.min' hne_s
      have hr0_mem := Finset.min'_mem s hne_s
      have hr0_r : r₀ < L := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
      refine ⟨r₀, hr0_r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hmod_r : d.val % 2 ^ r₀ = 0 := by
        cases hr0 : r₀ with
        | zero => rw [pow_zero, Nat.mod_one]
        | succ r' =>
            by_contra hnz
            have hm_mem : r' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩
            have hle := Finset.min'_le s r' hm_mem
            omega
      have hne1 := (Finset.mem_filter.mp hr0_mem).2
      have h2r1 : 2 ^ (r₀ + 1) = 2 ^ r₀ * 2 := by rw [pow_succ]
      have hdvd2r0 : 2 ^ r₀ ∣ 2 ^ (r₀ + 1) := ⟨2, h2r1⟩
      have hdvd : 2 ^ r₀ ∣ d.val % 2 ^ (r₀ + 1) := by
        apply Nat.dvd_of_mod_eq_zero
        have hdiv := Nat.mod_mod_of_dvd d.val hdvd2r0
        rwa [hdiv]
      obtain ⟨q, hq⟩ := hdvd
      have hq_lt2 : q < 2 := by
        have hm := Nat.mod_lt d.val (pow_pos (by decide : 0 < 2) (r₀ + 1))
        rw [hq, h2r1] at hm
        nlinarith [pow_pos (by decide : 0 < 2) r₀]
      have hq1 : q = 1 := by
        have hq0 : q ≠ 0 := fun h0 => hne1 (by rw [hq, h0, mul_zero])
        omega
      rw [hq, hq1, mul_one]
  calc ∑ d : ZMod (2 ^ L), φ d
      = ∑ d ∈ insert (0 : ZMod (2 ^ L)) ((Finset.range L).biUnion (valShell L)), φ d := by rw [← huniv]
    _ = φ 0 + ∑ d ∈ (Finset.range L).biUnion (valShell L), φ d := by
          refine Finset.sum_insert ?_
          simp only [Finset.mem_biUnion, not_exists, not_and]; exact hdisj0
    _ = φ 0 + ∑ r ∈ Finset.range L, ∑ d ∈ valShell L r, φ d := by rw [Finset.sum_biUnion hdisj]

lemma card_fiber_coarse {L M : ℕ} (hML : M ≤ L) (r : ZMod (2 ^ (L - M))) :
    (Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val)).card = 2 ^ M := by
  have hpowL : 2 ^ L = 2 ^ (L - M) * 2 ^ M := by rw [← pow_add]; congr 1; omega
  have hr_lt : r.val < 2 ^ (L - M) := ZMod.val_lt r
  let φ : Fin (2 ^ M) → ZMod (2 ^ L) := fun q => ((r.val + q.val * 2 ^ (L - M) : ℕ) : ZMod (2 ^ L))
  rw [← Finset.card_fin (2 ^ M)]
  refine (Finset.card_bij (fun q _ => φ q) ?_ ?_ ?_).symm
  · intro q _
    have hlt : r.val + q.val * 2 ^ (L - M) < 2 ^ L := by nlinarith [q.isLt]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  · intro q₁ _ q₂ _ hq
    have hlt1 : r.val + q₁.val * 2 ^ (L - M) < 2 ^ L := by nlinarith [q₁.isLt]
    have hlt2 : r.val + q₂.val * 2 ^ (L - M) < 2 ^ L := by nlinarith [q₂.isLt]
    have hv := congrArg ZMod.val hq
    simp only [φ] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) (L - M)) (by omega))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hs_lt : s.val < 2 ^ L := ZMod.val_lt s
    have hq_lt : s.val / 2 ^ (L - M) < 2 ^ M := by
      have hmul : (s.val / 2 ^ (L - M)) * 2 ^ (L - M) ≤ s.val := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le s.val (2 ^ (L - M))
      nlinarith
    refine ⟨⟨s.val / 2 ^ (L - M), hq_lt⟩, Finset.mem_univ _, ?_⟩
    apply ZMod.val_injective
    have heq_nat : r.val + (s.val / 2 ^ (L - M)) * 2 ^ (L - M) = s.val := by
      rw [← hs, Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hlt : r.val + (s.val / 2 ^ (L - M)) * 2 ^ (L - M) < 2 ^ L := heq_nat.symm ▸ hs_lt
    dsimp [φ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, heq_nat]

lemma autoZMod_sq_sum_eq_addEnergy (L : ℕ) (f : ZMod (2 ^ L) → ℝ) :
    ∑ d : ZMod (2 ^ L), (autoZMod L f d) ^ 2 = addEnergy L f := by
  have hL : ∑ s : ZMod (2 ^ L), (sumRep L f s) ^ 2 =
      ∑ d : ZMod (2 ^ L),
        (∑ a : ZMod (2 ^ L), f a * f (a + d)) * (∑ b : ZMod (2 ^ L), f b * f (b - d)) := by
    have hsq : ∀ s : ZMod (2 ^ L), (sumRep L f s) ^ 2 =
        ∑ a : ZMod (2 ^ L), ∑ c : ZMod (2 ^ L), f a * f (s - a) * (f c * f (s - c)) := by
      intro s; rw [sumRep, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hsq]
    have hshift : ∀ s a : ZMod (2 ^ L),
        (∑ c : ZMod (2 ^ L), f a * f (s - a) * (f c * f (s - c))) =
          ∑ d : ZMod (2 ^ L), f a * f (s - a) * (f (a + d) * f (s - (a + d))) := by
      intro s a; exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl).symm
    simp_rw [hshift]
    rw [Finset.sum_comm]
    have hswap : (∑ a : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L), ∑ d : ZMod (2 ^ L),
        f a * f (s - a) * (f (a + d) * f (s - (a + d)))) =
        ∑ d : ZMod (2 ^ L), ∑ a : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L),
          f a * f (s - a) * (f (a + d) * f (s - (a + d))) := by
      calc (∑ a, ∑ s, ∑ d, f a * f (s - a) * (f (a + d) * f (s - (a + d))))
          = ∑ a, ∑ d, ∑ s, f a * f (s - a) * (f (a + d) * f (s - (a + d))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hinner : ∀ a : ZMod (2 ^ L),
        (∑ s : ZMod (2 ^ L), f a * f (s - a) * (f (a + d) * f (s - (a + d)))) =
          (f a * f (a + d)) * ∑ b : ZMod (2 ^ L), f b * f (b - d) := by
      intro a
      calc (∑ s, f a * f (s - a) * (f (a + d) * f (s - (a + d))))
          = ∑ s, (f a * f (a + d)) * (f (s - a) * f ((s - a) - d)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [show s - (a + d) = (s - a) - d by ring]; ring
        _ = (f a * f (a + d)) * ∑ s, f (s - a) * f ((s - a) - d) := (Finset.mul_sum _ _ _).symm
        _ = (f a * f (a + d)) * ∑ b, f b * f (b - d) := by
              congr 1; exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl
    simp_rw [hinner, ← Finset.sum_mul]
  have hsym : ∀ d : ZMod (2 ^ L),
      (∑ b : ZMod (2 ^ L), f b * f (b - d)) = ∑ a : ZMod (2 ^ L), f a * f (a + d) := by
    intro d
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun b => ?_
    change f b * f (b - d) = f (b - d) * f ((b - d) + d)
    rw [sub_add_cancel, mul_comm]
  unfold addEnergy
  rw [hL]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hsym d, ← sq]
  rfl

lemma projAuto_sq_sum_eq_projAddEnergy (L M : ℕ)
    (f : ZMod (2 ^ L) → ℝ) :
    ∑ r : ZMod (2 ^ (L - M)), (projAuto L M f r) ^ 2 = projAddEnergy L M f := by
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.sub_le L M)) (ZMod (2 ^ (L - M)))
  have hpi_iff : ∀ (s : ZMod (2 ^ L)) (r : ZMod (2 ^ (L - M))),
      proj s = r ↔ s.val % 2 ^ (L - M) = r.val := by
    intro s r
    constructor
    · intro h; rw [← zmod_castHom_val_eq (Nat.pow_dvd_pow 2 (Nat.sub_le L M)) s, h]
    · intro h; apply ZMod.val_injective; rw [zmod_castHom_val_eq]; exact h
  let pushF : ZMod (2 ^ (L - M)) → ℝ :=
    fun q => ∑ x ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = q), f x
  have hrep_eq : ∀ r : ZMod (2 ^ (L - M)), projSumRep L M f r = sumRep (L - M) pushF r := by
    intro r
    unfold projSumRep sumRep
    have hfilt : Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val) =
        Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r) := by ext s; simp [hpi_iff]
    rw [hfilt]
    calc (∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r),
            ∑ x : ZMod (2 ^ L), f x * f (s - x))
        = ∑ x : ZMod (2 ^ L), ∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r),
            f x * f (s - x) := Finset.sum_comm
      _ = ∑ x : ZMod (2 ^ L), f x * ∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ L) => proj y = r - proj x),
            f y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun s _ => s - x) ?_ ?_ ?_ ?_
            · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; rw [map_sub, hs]
            · intro s₁ _ s₂ _ h; exact sub_left_inj.mp h
            · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨y + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y x⟩
              rw [map_add, hy, sub_add_cancel]
            · intro _ _; rfl
      _ = ∑ q : ZMod (2 ^ (L - M)), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => proj x = q),
            f x * pushF (r - q) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := proj)]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ q : ZMod (2 ^ (L - M)), pushF q * pushF (r - q) := by
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  have hauto_eq : ∀ r : ZMod (2 ^ (L - M)), projAuto L M f r = autoZMod (L - M) pushF r := by
    intro r
    unfold projAuto autoZMod
    have hfilt : Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val) =
        Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r) := by ext s; simp [hpi_iff]
    rw [hfilt]
    calc (∑ d ∈ Finset.univ.filter (fun d : ZMod (2 ^ L) => proj d = r),
            ∑ x : ZMod (2 ^ L), f x * f (x + d))
        = ∑ x : ZMod (2 ^ L), ∑ d ∈ Finset.univ.filter (fun d : ZMod (2 ^ L) => proj d = r),
            f x * f (x + d) := Finset.sum_comm
      _ = ∑ x : ZMod (2 ^ L), f x * ∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ L) => proj y = proj x + r),
            f y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun d _ => x + d) ?_ ?_ ?_ ?_
            · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; rw [map_add, hd]
            · intro d₁ _ d₂ _ h; exact add_left_cancel h
            · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel x y⟩
              rw [map_sub, hy, add_sub_cancel_left]
            · intro _ _; rfl
      _ = ∑ q : ZMod (2 ^ (L - M)), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => proj x = q),
            f x * pushF (q + r) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := proj)]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ q : ZMod (2 ^ (L - M)), pushF q * pushF (q + r) := by
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  simp_rw [hauto_eq]
  unfold projAddEnergy
  simp_rw [hrep_eq]
  exact autoZMod_sq_sum_eq_addEnergy (L - M) pushF

end CollatzAnalytic.ValuationShellCore

/- APAF Bioinformatics | ValuationShellCore.lean | Approved | 2026-12-10 -/
