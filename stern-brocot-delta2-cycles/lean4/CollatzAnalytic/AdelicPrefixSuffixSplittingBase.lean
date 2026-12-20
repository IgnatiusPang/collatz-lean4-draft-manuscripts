/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase

/-!
# Bridge-Free Adelic `2`-Adic / `3`-Adic Prefix-Suffix Splitting (`#608` Base 2, `0` Axioms)

Splits any strict-ballot word `w ∈ ballotFinset 0 0 (t₀ + s)` into prefix `w₁ ∈ ballotFinset 0 0 t₀`
and suffix `w₂ ∈ ballotFinset t₀ (finOnes t₀ w₁) s`:
1. `appendWord`, `takePrefix`, `dropPrefix`, and exact bijection `ballotSum_append`.
2. Exact `2`-adic prefix congruence `zPreimage_appendWord_mod`:
   `((zPreimage (t₀ + s) (appendWord w₁ w₂)).val : ZMod (2 ^ t₀)) = zPreimage t₀ w₁`
   and exact `1`-bit twin flip `zPreimage_snoc_true_eq_false_add_half`.
3. Exact `3`-adic `suffixPhase3_appendWord` additivity.
4. **Theorem 3A (`norm_ballotNu_perturbed_ray_le_prefix_suffix_split`):**
   For every `r_base = ± 2^u * a * 3^v` and **every arbitrary `b : ℤ`**, eliminates `2^s * b`
   completely outside `ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s`.
-/

namespace CollatzAnalytic.AdelicPrefixSuffixSplittingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase

/-! ## 1. Word Concatenation, Prefix/Suffix Extraction, & Ballot Sum Splitting -/

/-- Concatenate `w₁ : Fin t₀ → Bool` and `w₂ : Fin s → Bool` into `Fin (t₀ + s) → Bool`. -/
def appendWord {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) : Fin (t₀ + s) → Bool :=
  fun i => if h : i.val < t₀ then w₁ ⟨i.val, h⟩ else w₂ ⟨i.val - t₀, by omega⟩

/-- Extract the length-`t₀` prefix of `w : Fin (t₀ + s) → Bool`. -/
def takePrefix {t₀ s : ℕ} (w : Fin (t₀ + s) → Bool) : Fin t₀ → Bool :=
  fun i => w ⟨i.val, by omega⟩

/-- Extract the length-`s` suffix of `w : Fin (t₀ + s) → Bool`. -/
def dropPrefix {t₀ s : ℕ} (w : Fin (t₀ + s) → Bool) : Fin s → Bool :=
  fun i => w ⟨t₀ + i.val, by omega⟩

lemma takePrefix_appendWord {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    takePrefix (appendWord w₁ w₂) = w₁ := by
  funext i; simp [takePrefix, appendWord, i.isLt]

lemma dropPrefix_appendWord {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    dropPrefix (appendWord w₁ w₂) = w₂ := by
  funext i
  have hn : ¬ (t₀ + i.val < t₀) := by omega
  simp [dropPrefix, appendWord, hn]

lemma appendWord_takePrefix_dropPrefix {t₀ s : ℕ} (w : Fin (t₀ + s) → Bool) :
    appendWord (takePrefix w) (dropPrefix w) = w := by
  funext i
  unfold appendWord takePrefix dropPrefix
  split_ifs with h
  · rfl
  · congr 1; apply Fin.ext; dsimp only; omega

lemma appendWord_inj {t₀ s : ℕ} {u₁ v₁ : Fin t₀ → Bool} {u₂ v₂ : Fin s → Bool}
    (h : appendWord u₁ u₂ = appendWord v₁ v₂) : u₁ = v₁ ∧ u₂ = v₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg takePrefix h; rwa [takePrefix_appendWord, takePrefix_appendWord] at this
  · have := congrArg dropPrefix h; rwa [dropPrefix_appendWord, dropPrefix_appendWord] at this

lemma onesTotal_appendWord_left {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool)
    {k : ℕ} (hk : k ≤ t₀) :
    onesTotal k (extWord (t₀ + s) (appendWord w₁ w₂)) = onesTotal k (extWord t₀ w₁) := by
  induction k with
  | zero => simp [onesTotal]
  | succ k ih =>
      rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
      have h1 : k < t₀ := by omega
      have h2 : k < t₀ + s := by omega
      simp [extWord, h1, h2, appendWord]

lemma onesTotal_appendWord_right {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool)
    {k : ℕ} (hk : k ≤ s) :
    onesTotal (t₀ + k) (extWord (t₀ + s) (appendWord w₁ w₂)) =
      finOnes t₀ w₁ + onesTotal k (extWord s w₂) := by
  induction k with
  | zero =>
      simpa [onesTotal, finOnes] using onesTotal_appendWord_left w₁ w₂ le_rfl
  | succ k ih =>
      rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, onesTotal_succ, onesTotal_succ, ih (by omega)]
      have h1 : t₀ + k < t₀ + s := by omega
      have h2 : ¬ (t₀ + k < t₀) := by omega
      have h3 : k < s := by omega
      simp only [extWord, h1, h3, ↓reduceDIte, appendWord, h2, Nat.add_sub_cancel_left]
      omega

lemma finOnes_appendWord {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    finOnes (t₀ + s) (appendWord w₁ w₂) = finOnes t₀ w₁ + finOnes s w₂ := by
  simpa [finOnes] using onesTotal_appendWord_right w₁ w₂ le_rfl

lemma isShiftedStrictBallot_append_iff {t m t₀ s : ℕ}
    (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    IsShiftedStrictBallot t m (t₀ + s) (appendWord w₁ w₂) ↔
      IsShiftedStrictBallot t m t₀ w₁ ∧
      IsShiftedStrictBallot (t + t₀) (m + finOnes t₀ w₁) s w₂ := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := h ⟨i.val, by omega⟩
      have hle_i : i.val + 1 ≤ t₀ := i.isLt
      rwa [onesTotal_appendWord_left w₁ w₂ hle_i] at hi
    · intro j
      have hj := h ⟨t₀ + j.val, by omega⟩
      have hidx : t₀ + j.val + 1 = t₀ + (j.val + 1) := by omega
      rw [show t + (t₀ + j.val + 1) = (t + t₀) + (j.val + 1) by omega] at hj
      rw [hidx, onesTotal_appendWord_right w₁ w₂ (by omega)] at hj
      have hadd : m + (finOnes t₀ w₁ + onesTotal (j.val + 1) (extWord s w₂)) =
          (m + finOnes t₀ w₁) + onesTotal (j.val + 1) (extWord s w₂) := by omega
      rwa [hadd] at hj
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < t₀
    · have h1i := h1 ⟨i.val, hi⟩
      rwa [onesTotal_appendWord_left w₁ w₂ (by omega)]
    · set j := i.val - t₀
      have hj : j < s := by omega
      have h2j := h2 ⟨j, hj⟩
      have hidx : i.val + 1 = t₀ + (j + 1) := by omega
      rw [hidx, show t + (t₀ + (j + 1)) = (t + t₀) + (j + 1) by omega,
        onesTotal_appendWord_right w₁ w₂ (by omega)]
      have hadd : (m + finOnes t₀ w₁) + onesTotal (j + 1) (extWord s w₂) =
          m + (finOnes t₀ w₁ + onesTotal (j + 1) (extWord s w₂)) := by omega
      dsimp only at h2j
      rwa [hadd] at h2j

/-- Exact prefix-suffix summation splitting on `ballotFinset t m (t₀ + s)`. -/
theorem ballotSum_append {α : Type*} [AddCommMonoid α] (t m t₀ s : ℕ)
    (f : (Fin (t₀ + s) → Bool) → α) :
    ∑ w ∈ ballotFinset t m (t₀ + s), f w =
      ∑ w₁ ∈ ballotFinset t m t₀,
        ∑ w₂ ∈ ballotFinset (t + t₀) (m + finOnes t₀ w₁) s, f (appendWord w₁ w₂) := by
  have hsig := (Finset.sum_sigma (ballotFinset t m t₀)
    (fun w₁ => ballotFinset (t + t₀) (m + finOnes t₀ w₁) s)
    (fun p => f (appendWord p.1 p.2))).symm
  rw [hsig]
  refine Finset.sum_bij (fun w _ => ⟨takePrefix w, dropPrefix w⟩) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_sigma, ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← appendWord_takePrefix_dropPrefix w] at hw
    exact (isShiftedStrictBallot_append_iff _ _).mp hw
  · intro u _ v _ heq
    have h1 : takePrefix u = takePrefix v := congrArg Sigma.fst heq
    have h2 : dropPrefix u = dropPrefix v := by
      have := congrArg Sigma.snd heq
      simpa using this
    rw [← appendWord_takePrefix_dropPrefix u, ← appendWord_takePrefix_dropPrefix v, h1, h2]
  · intro p hp
    simp only [Finset.mem_sigma, ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨appendWord p.1 p.2, ?_, ?_⟩
    · simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isShiftedStrictBallot_append_iff p.1 p.2).mpr hp
    · cases p with
      | mk w₁ w₂ =>
          refine Sigma.ext (takePrefix_appendWord w₁ w₂) ?_
          simpa using dropPrefix_appendWord w₁ w₂
  · intro w _
    simp [appendWord_takePrefix_dropPrefix]

/-! ## 2. Exact `2`-Adic Prefix Congruence & `1`-Bit Twin Negation -/

lemma wordC_appendWord_left {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool)
    {k : ℕ} (hk : k ≤ t₀) :
    wordC k (extWord (t₀ + s) (appendWord w₁ w₂)) = wordC k (extWord t₀ w₁) := by
  induction k with
  | zero => simp [wordC]
  | succ k ih =>
      rw [wordC_succ, wordC_succ, ih (by omega)]
      have h1 : k < t₀ := by omega
      have h2 : k < t₀ + s := by omega
      simp [extWord, h1, h2, appendWord]

lemma wordC_appendWord_right {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool)
    {k : ℕ} (hk : k ≤ s) :
    wordC (t₀ + k) (extWord (t₀ + s) (appendWord w₁ w₂)) =
      3 ^ onesTotal k (extWord s w₂) * wordC t₀ (extWord t₀ w₁) +
        2 ^ t₀ * wordC k (extWord s w₂) := by
  induction k with
  | zero =>
      simpa [onesTotal, wordC] using wordC_appendWord_left w₁ w₂ le_rfl
  | succ k ih =>
      rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, wordC_succ, onesTotal_succ, wordC_succ,
        ih (by omega)]
      have h1 : t₀ + k < t₀ + s := by omega
      have h2 : ¬ (t₀ + k < t₀) := by omega
      have h3 : k < s := by omega
      simp only [extWord, h1, h3, ↓reduceDIte, appendWord, h2, Nat.add_sub_cancel_left]
      cases hw : w₂ ⟨k, h3⟩
      · simp
      · simp only [↓reduceIte, pow_succ]
        ring

lemma finWordC_appendWord {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    finWordC (t₀ + s) (appendWord w₁ w₂) =
      3 ^ finOnes s w₂ * finWordC t₀ w₁ + 2 ^ t₀ * finWordC s w₂ := by
  simpa [finWordC, finOnes] using wordC_appendWord_right w₁ w₂ le_rfl

/-- Exact `2`-adic congruence: `zPreimage (t₀ + s) (appendWord w₁ w₂) ≡ zPreimage t₀ w₁ (mod 2^{t₀})`. -/
theorem zPreimage_appendWord_mod {t₀ s : ℕ} (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right t₀ s)) (ZMod (2 ^ t₀))
      (zPreimage (t₀ + s) (appendWord w₁ w₂)) = zPreimage t₀ w₁ := by
  have hdvd : (2 ^ t₀ : ℕ) ∣ 2 ^ (t₀ + s) := pow_dvd_pow 2 (Nat.le_add_right t₀ s)
  have hunit_big : IsUnit (3 : ZMod (2 ^ (t₀ + s))) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ (t₀ + s))).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
  have hunit_sm : IsUnit (3 : ZMod (2 ^ t₀)) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ t₀)).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
  have hinv_pow : ∀ n : ℕ, ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹ = (3 : ZMod (2 ^ t₀))⁻¹ ^ n := fun n => by
    have hmul : (3 : ZMod (2 ^ t₀)) ^ n * (3 : ZMod (2 ^ t₀))⁻¹ ^ n = 1 := by
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hunit_sm, one_pow]
    calc ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹
        = ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹ * ((3 : ZMod (2 ^ t₀)) ^ n * (3 : ZMod (2 ^ t₀))⁻¹ ^ n) := by
            rw [hmul, mul_one]
      _ = (((3 : ZMod (2 ^ t₀)) ^ n)⁻¹ * (3 : ZMod (2 ^ t₀)) ^ n) * (3 : ZMod (2 ^ t₀))⁻¹ ^ n := by ring
      _ = (3 : ZMod (2 ^ t₀))⁻¹ ^ n := by rw [ZMod.inv_mul_of_unit _ (hunit_sm.pow n), one_mul]
  have hinv_pow_map : ∀ n : ℕ,
      ZMod.castHom hdvd (ZMod (2 ^ t₀)) (((3 : ZMod (2 ^ (t₀ + s))) ^ n)⁻¹) =
        ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹ := fun n => by
    have hmul : ZMod.castHom hdvd (ZMod (2 ^ t₀)) (((3 : ZMod (2 ^ (t₀ + s))) ^ n)⁻¹) *
        (3 : ZMod (2 ^ t₀)) ^ n = 1 := by
      have h3 : ZMod.castHom hdvd (ZMod (2 ^ t₀)) ((3 : ZMod (2 ^ (t₀ + s))) ^ n) =
          (3 : ZMod (2 ^ t₀)) ^ n := by
        rw [map_pow]
        have : (ZMod.castHom hdvd (ZMod (2 ^ t₀))) (3 : ZMod (2 ^ (t₀ + s))) = 3 :=
          map_ofNat _ 3
        rw [this]
      rw [← h3, ← map_mul, ZMod.inv_mul_of_unit _ (hunit_big.pow n), map_one]
    calc ZMod.castHom hdvd (ZMod (2 ^ t₀)) (((3 : ZMod (2 ^ (t₀ + s))) ^ n)⁻¹)
        = ZMod.castHom hdvd (ZMod (2 ^ t₀)) (((3 : ZMod (2 ^ (t₀ + s))) ^ n)⁻¹) *
            ((3 : ZMod (2 ^ t₀)) ^ n * ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹) := by
            rw [ZMod.mul_inv_of_unit _ (hunit_sm.pow n), mul_one]
      _ = (ZMod.castHom hdvd (ZMod (2 ^ t₀)) (((3 : ZMod (2 ^ (t₀ + s))) ^ n)⁻¹) *
            (3 : ZMod (2 ^ t₀)) ^ n) * ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹ := by ring
      _ = ((3 : ZMod (2 ^ t₀)) ^ n)⁻¹ := by rw [hmul, one_mul]
  unfold zPreimage
  rw [map_mul, map_neg, map_natCast, finWordC_appendWord, finOnes_appendWord, hinv_pow_map]
  have hcast_c' : ((3 ^ finOnes s w₂ * finWordC t₀ w₁ + 2 ^ t₀ * finWordC s w₂ : ℕ) : ZMod (2 ^ t₀)) =
      (3 : ZMod (2 ^ t₀)) ^ finOnes s w₂ * ((finWordC t₀ w₁ : ℕ) : ZMod (2 ^ t₀)) := by
    push_cast
    have h0 : (2 : ZMod (2 ^ t₀)) ^ t₀ = 0 := by
      rw [show (2 : ZMod (2 ^ t₀)) ^ t₀ = ((2 ^ t₀ : ℕ) : ZMod (2 ^ t₀)) by push_cast; rfl]
      exact ZMod.natCast_self (2 ^ t₀)
    rw [h0, zero_mul, add_zero]
  rw [hcast_c', hinv_pow (finOnes t₀ w₁ + finOnes s w₂), hinv_pow (finOnes t₀ w₁), pow_add]
  have hcancel : (3 : ZMod (2 ^ t₀))⁻¹ ^ finOnes s w₂ * (3 : ZMod (2 ^ t₀)) ^ finOnes s w₂ = 1 := by
    rw [← mul_pow, ZMod.inv_mul_of_unit _ hunit_sm, one_pow]
  calc -((3 : ZMod (2 ^ t₀)) ^ finOnes s w₂ * (finWordC t₀ w₁ : ZMod (2 ^ t₀))) *
          ((3 : ZMod (2 ^ t₀))⁻¹ ^ finOnes t₀ w₁ * (3 : ZMod (2 ^ t₀))⁻¹ ^ finOnes s w₂)
      = -(finWordC t₀ w₁ : ZMod (2 ^ t₀)) * (3 : ZMod (2 ^ t₀))⁻¹ ^ finOnes t₀ w₁ *
          ((3 : ZMod (2 ^ t₀))⁻¹ ^ finOnes s w₂ * (3 : ZMod (2 ^ t₀)) ^ finOnes s w₂) := by ring
    _ = -(finWordC t₀ w₁ : ZMod (2 ^ t₀)) * (3 : ZMod (2 ^ t₀))⁻¹ ^ finOnes t₀ w₁ := by
          rw [hcancel, mul_one]

/-- Exact `2`-adic reduction of `addCharB (t₀ + s)` along a prefix-only multiple `2^s * b`. -/
lemma addCharB_two_pow_mul_zPreimage_append {t₀ s : ℕ} (b : ℤ)
    (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    addCharB (t₀ + s) (((2 ^ s : ℕ) : ZMod (2 ^ (t₀ + s))) * (b : ZMod (2 ^ (t₀ + s))) *
      zPreimage (t₀ + s) (appendWord w₁ w₂)) =
    addCharB t₀ ((b : ZMod (2 ^ t₀)) * zPreimage t₀ w₁) := by
  have hlhs : ((2 ^ s : ℕ) : ZMod (2 ^ (t₀ + s))) * (b : ZMod (2 ^ (t₀ + s))) =
      (((2 ^ s : ℤ) * b : ℤ) : ZMod (2 ^ (t₀ + s))) := by push_cast; rfl
  rw [hlhs, addCharB_int_mul_zPreimage_eq_eReal, addCharB_int_mul_zPreimage_eq_eReal]
  set z_full := zPreimage (t₀ + s) (appendWord w₁ w₂)
  set z_top := zPreimage t₀ w₁
  have hmod : ((z_full.val : ℕ) : ZMod (2 ^ t₀)) = ((z_top.val : ℕ) : ZMod (2 ^ t₀)) := by
    have hz := zPreimage_appendWord_mod w₁ w₂
    have hcast : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right t₀ s)) (ZMod (2 ^ t₀)) z_full =
        ((z_full.val : ℕ) : ZMod (2 ^ t₀)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z_full]
      exact map_natCast _ z_full.val
    rw [← hcast, hz, ZMod.natCast_zmod_val]
  have hzero : (((z_full.val : ℤ) - (z_top.val : ℤ) : ℤ) : ZMod (2 ^ t₀)) = 0 := by
    push_cast; exact sub_eq_zero.mpr hmod
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ t₀)).mp hzero
  have hz_r : (z_full.val : ℝ) = (z_top.val : ℝ) + (2 : ℝ) ^ t₀ * (q : ℝ) := by
    have hzi : (z_full.val : ℤ) = (z_top.val : ℤ) + ((2 ^ t₀ : ℕ) : ℤ) * q := by linarith
    exact_mod_cast hzi
  have harg : (((2 ^ s : ℤ) * b : ℤ) : ℝ) * (z_full.val : ℝ) / (2 : ℝ) ^ (t₀ + s) =
      (b : ℝ) * (z_top.val : ℝ) / (2 : ℝ) ^ t₀ + ((b * q : ℤ) : ℝ) := by
    rw [hz_r, pow_add]; push_cast
    field_simp [(by positivity : (2 : ℝ) ^ t₀ ≠ 0), (by positivity : (2 : ℝ) ^ s ≠ 0)]
  rw [harg, eReal_add_int]

/-- Exact `2`-adic twin flip on the last bit:
`zPreimage (k + 1) (w' ++ [true]) = zPreimage (k + 1) (w' ++ [false]) + 2^k` in `ZMod (2^(k+1))`. -/
theorem zPreimage_snoc_true_eq_false_add_half {k : ℕ} (w' : Fin k → Bool) :
    zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => true)) =
      zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false)) +
        ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
  have hf_ones : finOnes 1 (fun _ : Fin 1 => false) = 0 := by
    rw [finOnes, onesTotal_succ, onesTotal]; simp [extWord]
  have ht_ones : finOnes 1 (fun _ : Fin 1 => true) = 1 := by
    rw [finOnes, onesTotal_succ, onesTotal]; simp [extWord]
  have hf_c : finWordC 1 (fun _ : Fin 1 => false) = 0 := by
    rw [finWordC, wordC_succ, wordC]; simp [extWord]
  have ht_c : finWordC 1 (fun _ : Fin 1 => true) = 1 := by
    rw [finWordC, wordC_succ, wordC]; simp [extWord]
  have hunit3 : IsUnit (3 : ZMod (2 ^ (k + 1))) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ (k + 1))).mpr ((by decide : Nat.Coprime 3 2).pow_right _)
  have hinv_pow : ∀ n : ℕ, ((3 : ZMod (2 ^ (k + 1))) ^ n)⁻¹ = (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n := fun n => by
    have hmul : (3 : ZMod (2 ^ (k + 1))) ^ n * (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n = 1 := by
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hunit3, one_pow]
    have hleft : IsUnit ((3 : ZMod (2 ^ (k + 1))) ^ n) := hunit3.pow n
    calc ((3 : ZMod (2 ^ (k + 1))) ^ n)⁻¹
        = ((3 : ZMod (2 ^ (k + 1))) ^ n)⁻¹ *
            ((3 : ZMod (2 ^ (k + 1))) ^ n * (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n) := by
            rw [hmul, mul_one]
      _ = (((3 : ZMod (2 ^ (k + 1))) ^ n)⁻¹ * (3 : ZMod (2 ^ (k + 1))) ^ n) *
            (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n := by ring
      _ = (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n := by rw [ZMod.inv_mul_of_unit _ hleft, one_mul]
  have hinv_half : ∀ n : ℕ,
      (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
        ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
    intro n
    have hmul3 : (3 : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
        ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
      have h0 : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
      have heq : (3 : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
          ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) + ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) := by
        push_cast; rw [pow_succ]; ring
      rw [heq, h0, add_zero]
    have hinv1 : (3 : ZMod (2 ^ (k + 1)))⁻¹ * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
        ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
      calc (3 : ZMod (2 ^ (k + 1)))⁻¹ * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))
          = (3 : ZMod (2 ^ (k + 1)))⁻¹ * ((3 : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) := by
              rw [hmul3]
        _ = ((3 : ZMod (2 ^ (k + 1)))⁻¹ * (3 : ZMod (2 ^ (k + 1)))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
              ring
        _ = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by rw [ZMod.inv_mul_of_unit _ hunit3, one_mul]
    induction n with
    | zero => simp
    | succ n ih =>
        calc (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ (n + 1) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))
            = (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n *
                ((3 : ZMod (2 ^ (k + 1)))⁻¹ * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) := by
                rw [pow_succ]; ring
          _ = (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ n * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
                rw [hinv1]
          _ = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := ih
  have hneg_half : -((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
    have h0 : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
    have h2 : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
      calc ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))
          = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) := by push_cast; rw [pow_succ]; ring
        _ = 0 := h0
    exact neg_eq_iff_add_eq_zero.mpr h2
  unfold zPreimage
  rw [finOnes_appendWord, finOnes_appendWord, finWordC_appendWord, finWordC_appendWord,
    hf_ones, ht_ones, hf_c, ht_c]
  simp only [add_zero, pow_zero, one_mul, pow_one, mul_zero, mul_one, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [hinv_pow (finOnes k w' + 1), hinv_pow (finOnes k w')]
  have hc3 : (3 : ZMod (2 ^ (k + 1)))⁻¹ * (3 : ZMod (2 ^ (k + 1))) = 1 :=
    ZMod.inv_mul_of_unit _ hunit3
  calc -((3 : ZMod (2 ^ (k + 1))) * (finWordC k w' : ZMod (2 ^ (k + 1))) +
          ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) *
          (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ (finOnes k w' + 1)
      = -(finWordC k w' : ZMod (2 ^ (k + 1))) * (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ finOnes k w' *
          ((3 : ZMod (2 ^ (k + 1)))⁻¹ * 3) +
        -((3 : ZMod (2 ^ (k + 1)))⁻¹ ^ (finOnes k w' + 1) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) := by
          rw [pow_succ]; ring
    _ = -(finWordC k w' : ZMod (2 ^ (k + 1))) * (3 : ZMod (2 ^ (k + 1)))⁻¹ ^ finOnes k w' +
        ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
          rw [hc3, mul_one, hinv_half (finOnes k w' + 1), hneg_half]

/-! ## 3. Exact `3`-Adic `suffixPhase3` Additivity & Theorem 3A -/

lemma suffixPhase3_appendWord (t_stop v a t m t₀ s : ℕ)
    (w₁ : Fin t₀ → Bool) (w₂ : Fin s → Bool) :
    suffixPhase3 t_stop v a t m (t₀ + s) (appendWord w₁ w₂) =
      suffixPhase3 t_stop v a t m t₀ w₁ +
        suffixPhase3 t_stop v a (t + t₀) (m + finOnes t₀ w₁) s w₂ := by
  induction t₀ generalizing t m with
  | zero =>
      have hf : finOnes 0 w₁ = 0 := by simp [finOnes, onesTotal]
      have hcast : ∀ (n : ℕ) (u : Fin n → Bool) (hn : n = s)
          (hu : ∀ i : Fin n, u i = w₂ ⟨i.val, by omega⟩),
          suffixPhase3 t_stop v a t m n u = suffixPhase3 t_stop v a t m s w₂ := by
        intro n u hn hu; subst hn; congr 1; funext i; exact hu i
      rw [hcast (0 + s) (appendWord w₁ w₂) (Nat.zero_add s) (fun i => by simp [appendWord])]
      simp [suffixPhase3, hf]
  | succ t₀ ih =>
      have hstep_eq : ∀ (n : ℕ) (u : Fin (n + 1) → Bool) (hn : n = t₀ + s)
          (h0 : u 0 = w₁ 0)
          (ht : ∀ i : Fin n, u i.succ = appendWord (fun j : Fin t₀ => w₁ j.succ) w₂ ⟨i.val, by omega⟩),
          suffixPhase3 t_stop v a t m (n + 1) u =
            (if w₁ 0 then stepPhase3 t_stop v a t m else 0) +
            suffixPhase3 t_stop v a (t + 1) (m + if w₁ 0 then 1 else 0) (t₀ + s)
              (appendWord (fun j : Fin t₀ => w₁ j.succ) w₂) := by
        intro n u hn h0 ht; subst hn
        rw [suffixPhase3, h0]
        congr 2; funext i; exact ht i
      have hones_s : finOnes (t₀ + 1) w₁ =
          (if w₁ 0 then 1 else 0) + finOnes t₀ (fun i => w₁ i.succ) := by
        have hw1 : w₁ = consWord (w₁ 0) (fun i => w₁ i.succ) := by
          funext i; cases i using Fin.cases <;> rfl
        unfold finOnes
        conv_lhs => rw [hw1]
        exact onesTotal_extWord_cons_succ (w₁ 0) (fun i => w₁ i.succ) t₀
      have heq_l := hstep_eq (t₀ + s)
        (fun i => appendWord w₁ w₂ ⟨i.val, by omega⟩) rfl
        (by simp [appendWord])
        (fun i => by
          dsimp only [appendWord]
          by_cases h : i.val < t₀
          · have h1 : i.val + 1 < t₀ + 1 := by omega
            simp [h, h1]
          · have h1 : ¬ (i.val + 1 < t₀ + 1) := by omega
            have hsub : i.val + 1 - (t₀ + 1) = i.val - t₀ := by omega
            simp [h, h1, hsub])
      have hcast_lhs : suffixPhase3 t_stop v a t m ((t₀ + 1) + s) (appendWord w₁ w₂) =
          suffixPhase3 t_stop v a t m ((t₀ + s) + 1) (fun i => appendWord w₁ w₂ ⟨i.val, by omega⟩) := by
        have hlen : (t₀ + 1) + s = (t₀ + s) + 1 := by omega
        have : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : Fin n₁ → Bool),
            suffixPhase3 t_stop v a t m n₁ u = suffixPhase3 t_stop v a t m n₂ (fun i => u ⟨i.val, by omega⟩) := by
          intro _ _ h _; subst h; rfl
        exact this ((t₀ + 1) + s) ((t₀ + s) + 1) hlen (appendWord w₁ w₂)
      rw [hcast_lhs, heq_l, ih, suffixPhase3]
      have ht_eq : t + 1 + t₀ = t + (t₀ + 1) := by omega
      have hm_eq : m + (if w₁ 0 then 1 else 0) + finOnes t₀ (fun i => w₁ i.succ) =
          m + finOnes (t₀ + 1) w₁ := by rw [hones_s]; omega
      rw [ht_eq, hm_eq]
      ring

/-- Exact `2`-adic/`3`-adic hybrid bound for any non-negative `r_base = 2^u * a * 3^v` and
any arbitrary integer perturbation `b : ℤ` at scale `2^(L - t₀)`. -/
private lemma norm_ballotNu_perturbed_pos
    {L t₀ u v a : ℕ} (hL : 1 ≤ L) (ht₀ : t₀ ≤ L) (hu : u ≤ L) (hv : 3 ^ v ≤ 2 ^ L)
    (b : ℤ) :
    let r_base : ℕ := 2 ^ u * a * 3 ^ v
    ‖ballotNu 0 0 L (((r_base : ℤ) + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L))‖ ≤
      2 * Real.pi * (r_base : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) +
      (∑ w_top ∈ ballotFinset 0 0 t₀,
        ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) (L - t₀)‖) /
      (ballotCount 0 0 L : ℝ) := by
  intro r_base
  set s : ℕ := L - t₀
  have hLs : t₀ + s = L := by omega
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hhyb_def : ∃ H : ℂ,
      H = (∑ w ∈ ballotFinset 0 0 L,
        addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
        eReal ((r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) /
        ((ballotCount 0 0 L : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ := hhyb_def
  have htr : ‖ballotNu 0 0 L (((r_base : ℤ) + (2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) - H‖ ≤
      2 * Real.pi * (r_base : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) := by
    rw [hH]
    unfold ballotNu ballotFourierSum
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le,
      div_le_iff₀ hcnt_pos, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w ∈ ballotFinset 0 0 L,
          ‖addCharB L ((((r_base : ℤ) + (2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) -
            addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
              eReal ((r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)‖
        ≤ ∑ _w ∈ ballotFinset 0 0 L, 2 * Real.pi * (r_base : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hfac :
              addCharB L (((((r_base : ℤ) + (2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L))) * zPreimage L w) -
              addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
                eReal ((r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w) =
              addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
                (addCharB L (((r_base : ℤ) : ZMod (2 ^ L)) * zPreimage L w) -
                  eReal ((r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) := by
            push_cast; rw [add_mul, addCharB_add]; ring
          rw [hfac, norm_mul, norm_addCharB, one_mul, addCharB_int_mul_zPreimage_eq_eReal]
          have hdiff := (z3Output_exact_and_no_wrap hL hw).2.2.2
          have habs : |((r_base : ℤ) : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
              (r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w| ≤
              (r_base : ℝ) * ((L : ℝ) / (3 * (2 : ℝ) ^ L)) := by
            have heq : ((r_base : ℤ) : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
                (r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w =
                -((r_base : ℝ) * ((z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w -
                  ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L)) := by push_cast; ring
            rw [heq, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hdiff.1]
            exact mul_le_mul_of_nonneg_left hdiff.2 (Nat.cast_nonneg _)
          calc ‖eReal (((r_base : ℤ) : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L) -
                eReal ((r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)‖
              ≤ 2 * Real.pi * |((r_base : ℤ) : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L -
                  (r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w| :=
                  norm_eReal_sub_le _ _
            _ ≤ 2 * Real.pi * ((r_base : ℝ) * ((L : ℝ) / (3 * (2 : ℝ) ^ L))) :=
                  mul_le_mul_of_nonneg_left habs (by positivity)
            _ = 2 * Real.pi * (r_base : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) := by ring
      _ = 2 * Real.pi * (r_base : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) * (ballotCount 0 0 L : ℝ) := by
          simp [ballotCount, mul_comm]
  have hH_bd : ‖H‖ ≤
      (∑ w_top ∈ ballotFinset 0 0 t₀,
        ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖) /
      (ballotCount 0 0 L : ℝ) := by
    rw [hH, norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le]
    refine div_le_div_of_nonneg_right ?_ hcnt_pos.le
    have hrew : ∑ w ∈ ballotFinset 0 0 L,
          addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
          eReal ((r_base : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w) =
        ∑ w ∈ ballotFinset 0 0 L,
          addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
          eReal (suffixPhase3 (L - u) v a 0 0 L w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hv_lt : v < finOnes L w := by
        have hballot : 2 ^ L < 3 ^ finOnes L w := by
          simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            IsShiftedStrictBallot, zero_add] at hw
          have hlast := hw ⟨L - 1, by omega⟩
          simpa [finOnes, show L - 1 + 1 = L by omega] using hlast
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (lt_of_le_of_lt hv hballot)
      rw [eReal_suffixPhase3_eq_wordC L u v a hL hu hw hv_lt]
      congr 2; dsimp only [r_base]; push_cast; ring
    have hsplit_sum :
        ‖∑ w ∈ ballotFinset 0 0 L,
          addCharB L ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) * zPreimage L w) *
          eReal (suffixPhase3 (L - u) v a 0 0 L w)‖ ≤
        ∑ w_top ∈ ballotFinset 0 0 t₀,
          ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖ := by
      have hgen : ∀ (L' : ℕ) (hL' : t₀ + s = L'),
          ‖∑ w ∈ ballotFinset 0 0 L',
            addCharB L' ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L')) * zPreimage L' w) *
            eReal (suffixPhase3 (L' - u) v a 0 0 L' w)‖ ≤
          ∑ w_top ∈ ballotFinset 0 0 t₀,
            ‖ballotFourierSum3 (L' - u) v a t₀ (finOnes t₀ w_top) s‖ := by
        intro L' hL'
        subst hL'
        rw [ballotSum_append 0 0 t₀ s]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w₁ _ => ?_)
        have hinner : ∑ w₂ ∈ ballotFinset (0 + t₀) (0 + finOnes t₀ w₁) s,
              addCharB (t₀ + s) ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ (t₀ + s))) *
                zPreimage (t₀ + s) (appendWord w₁ w₂)) *
              eReal (suffixPhase3 (t₀ + s - u) v a 0 0 (t₀ + s) (appendWord w₁ w₂)) =
            (addCharB t₀ ((b : ZMod (2 ^ t₀)) * zPreimage t₀ w₁) *
              eReal (suffixPhase3 (t₀ + s - u) v a 0 0 t₀ w₁)) *
            ballotFourierSum3 (t₀ + s - u) v a t₀ (finOnes t₀ w₁) s := by
          simp only [zero_add, ballotFourierSum3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          have h2_eq := addCharB_two_pow_mul_zPreimage_append b w₁ w₂
          have h2_cast : ((((2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ (t₀ + s))) *
              zPreimage (t₀ + s) (appendWord w₁ w₂)) =
              ((2 ^ s : ℕ) : ZMod (2 ^ (t₀ + s))) * (b : ZMod (2 ^ (t₀ + s))) *
              zPreimage (t₀ + s) (appendWord w₁ w₂) := by push_cast; ring
          rw [h2_cast, h2_eq, suffixPhase3_appendWord, zero_add, zero_add, eReal_add]
          ring
        rw [hinner, norm_mul, norm_mul, norm_addCharB, norm_eReal, one_mul, one_mul]
      exact hgen L hLs
    rw [hrew]
    exact hsplit_sum
  have htri : ‖ballotNu 0 0 L (((r_base : ℤ) + (2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L))‖ ≤
      ‖ballotNu 0 0 L (((r_base : ℤ) + (2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) - H‖ + ‖H‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (ballotNu 0 0 L (((r_base : ℤ) + (2 : ℤ) ^ s * b : ℤ) : ZMod (2 ^ L)) - H) H
  exact htri.trans (add_le_add htr hH_bd)

/-- **Theorem 3A (`0` Axioms, Bridge-Free Adelic Prefix-Suffix Splitting):**
For every `r_base : ℤ` with `r_base.natAbs = 2^u * a * 3^v` (`u ≤ L`, `3^v ≤ 2^L`) and
**every arbitrary integer perturbation `b : ℤ`**, eliminates `2^(L - t₀) * b` completely
outside `ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) (L - t₀)`. -/
theorem norm_ballotNu_perturbed_ray_le_prefix_suffix_split
    {L t₀ u v a : ℕ} {r_base : ℤ} (hL : 1 ≤ L) (ht₀ : t₀ ≤ L) (hu : u ≤ L)
    (hv : 3 ^ v ≤ 2 ^ L) (hr_eq : r_base.natAbs = 2 ^ u * a * 3 ^ v) (b : ℤ) :
    ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ ≤
      2 * Real.pi * (r_base.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) +
      (∑ w_top ∈ ballotFinset 0 0 t₀,
        ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) (L - t₀)‖) /
      (ballotCount 0 0 L : ℝ) := by
  have hsign : r_base = ((r_base.natAbs : ℕ) : ℤ) ∨ r_base = -((r_base.natAbs : ℕ) : ℤ) := by
    rcases Int.natAbs_eq r_base with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hsign with hpos | hneg
  · have hrb : r_base = ((2 ^ u * a * 3 ^ v : ℕ) : ℤ) := by rw [hpos, hr_eq]
    rw [hr_eq, hrb]
    simpa [Int.natAbs_natCast] using norm_ballotNu_perturbed_pos hL ht₀ hu hv b
  · have hrb : r_base = -((2 ^ u * a * 3 ^ v : ℕ) : ℤ) := by rw [hneg, hr_eq]
    have hcast : (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L))) =
        -((((2 ^ u * a * 3 ^ v : ℕ) : ℤ) + (2 : ℤ) ^ (L - t₀) * (-b) : ℤ) : ZMod (2 ^ L)) := by
      rw [hrb]; push_cast; ring
    rw [hcast, norm_ballotNu_neg_eq, hr_eq]
    exact norm_ballotNu_perturbed_pos hL ht₀ hu hv (-b)

end

end CollatzAnalytic.AdelicPrefixSuffixSplittingBase

/- APAF Bioinformatics | AdelicPrefixSuffixSplittingBase.lean | Approved | 2026-12-20 -/
