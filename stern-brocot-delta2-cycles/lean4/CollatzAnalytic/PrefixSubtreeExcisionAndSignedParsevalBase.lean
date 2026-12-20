/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ReflectionFourierBarrierBase
import CollatzAnalytic.PrunedBoundaryParityWaveBase
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.ActualBallotShortIntervalVarianceBase

/-!
# Prefix-Subtree Excision & Arbitrary-Signed-Real `50/50` Parseval (`#615` Base 1)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`prefix_subtree_partition_and_affine_law` (`Side A`):**
   Every `w ∈ ballotFinset 0 0 L` (`L ≥ 2`) is either `1^L` (with `zPreimage L w = -1`) or has
   a unique first zero index `j` (`2 ≤ j < L`) with `(∀ i < j, w i = true) ∧ w j = false`,
   forcing `(zPreimage L w).val % 2 ^ (j + 1) = 2 ^ j - 1` and the exact `2`-adic affine
   congruence relating `zPreimage L w` to the suffix `zPreimage (L - j - 1) u` without ever
   inverting `2` modulo `2 ^ m`:
   `3 ^ j * (2 * ((zPreimage L w).val / 2 ^ (j + 1)) + 1) ≡ 2 * (zPreimage (L - j - 1) u).val + 1 (mod 2 ^ (L - j))`.
2. **`prefix_excision_preserves_pos_window_and_kills_allOnes` (`Side A`):**
   For `2 ≤ K ≤ L` and `W ≤ 2 ^ K - 1`, excising `1^K *` kills `1^L` while preserving `100%`
   of strict-ballot leaves with `(zPreimage L w).val < W`.
3. **`arbitrary_signed_real_parseval_equipartition` (`Side B` sharpening of `#614`):**
   For every `L ≥ 2` and **every** real-valued weight `f : (Fin L → Bool) → ℝ` (arbitrary sign,
   including `1^K`-excised, `3`-pole-excised, `C_L^{aper}`-restricted, and alternating weights),
   `∑ r, (Re signedHat L f r)^2 = ∑ r, (Im signedHat L f r)^2 = (2^L / 2) * ∑ w ∈ C_L, (f w)^2`.

Honest scope: sharpens the structural obstruction on Wall II without crossing `#595`'s `96.693%`
unsigned `L^2` ceiling or closing `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`.
-/

namespace CollatzAnalytic.PrefixSubtreeExcisionAndSignedParsevalBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.ReflectionFourierBarrierBase

/-! ## 1. Definitions -/

/-- `C_L` with the `1^K *` prefix cone excised (`K ≤ L`). -/
def excised1KFinset (L K : ℕ) : Finset (Fin L → Bool) :=
  (ballotFinset 0 0 L).filter (fun w => ∃ i : Fin L, i.val < K ∧ w i = false)

/-- Weighted Fourier transform of an arbitrary real-valued function `f` on `C_L`. -/
def signedHat (L : ℕ) (f : (Fin L → Bool) → ℝ) (r : ZMod (2 ^ L)) : ℂ :=
  ∑ w ∈ ballotFinset 0 0 L, (f w : ℂ) * addCharB L (r * zPreimage L w)

/-! ## 2. Exact `1^j 0 *` Prefix-Subtree Decomposition & Affine Law -/

private lemma wordC_prefix_ones {k : ℕ} {f : ℕ → Bool} (h : ∀ i < k, f i = true) :
    wordC k f = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [wordC]
  | succ k ih =>
      have hk := ih (fun i hi => h i (by omega))
      have hfk : f k = true := h k (by omega)
      rw [wordC_succ, hfk]; simp only [↓reduceIte, hk]
      have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      rw [pow_succ, pow_succ]; omega

private lemma onesTotal_prefix_ones {k : ℕ} {f : ℕ → Bool} (h : ∀ i < k, f i = true) :
    onesTotal k f = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [onesTotal_succ, ih (fun i hi => h i (by omega)), h k (by omega)]; simp

private lemma wordC_split_at_zero {L j : ℕ} (hj : j < L) {w : Fin L → Bool}
    (hones : ∀ i : Fin L, i.val < j → w i = true)
    (hzero : w ⟨j, hj⟩ = false) :
    let u : Fin (L - j - 1) → Bool := fun i => w ⟨j + 1 + i.val, by omega⟩
    finOnes L w = j + finOnes (L - j - 1) u ∧
    finWordC L w = 3 ^ finOnes (L - j - 1) u * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * finWordC (L - j - 1) u := by
  intro u
  have h1_ext : ∀ i < j, extWord L w i = true := fun i hi => by
    simp [extWord, show i < L by omega, hones ⟨i, by omega⟩ hi]
  have hz_ext : extWord L w j = false := by
    simp [extWord, hj, hzero]
  have hstep : ∀ k : ℕ, k ≤ L - j - 1 →
      onesTotal (j + 1 + k) (extWord L w) = j + onesTotal k (extWord (L - j - 1) u) ∧
      wordC (j + 1 + k) (extWord L w) =
        3 ^ onesTotal k (extWord (L - j - 1) u) * (3 ^ j - 2 ^ j) +
          2 ^ (j + 1) * wordC k (extWord (L - j - 1) u) := by
    intro k hk
    induction k with
    | zero =>
        rw [show j + 1 + 0 = j + 1 by omega, onesTotal_succ, wordC_succ, hz_ext]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine ⟨by simpa [onesTotal] using onesTotal_prefix_ones h1_ext, ?_⟩
        have h0 : wordC 0 (extWord (L - j - 1) u) = 0 := rfl
        have ho : onesTotal 0 (extWord (L - j - 1) u) = 0 := rfl
        rw [ho, h0, pow_zero, one_mul, mul_zero, add_zero]
        exact wordC_prefix_ones h1_ext
    | succ k ih =>
        obtain ⟨ihm, ihc⟩ := ih (by omega)
        have hbit : extWord L w (j + 1 + k) = extWord (L - j - 1) u k := by
          simp [extWord, u, show j + 1 + k < L by omega, show k < L - j - 1 by omega]
        rw [show j + 1 + (k + 1) = (j + 1 + k) + 1 by omega,
          onesTotal_succ, wordC_succ, onesTotal_succ, wordC_succ, hbit, ihm, ihc]
        cases extWord (L - j - 1) u k
        · simp
        · refine ⟨by simp; omega, ?_⟩
          simp only [↓reduceIte, pow_succ, pow_add]; ring
  have hL_eq : j + 1 + (L - j - 1) = L := by omega
  have hfin := hstep (L - j - 1) le_rfl
  rw [hL_eq] at hfin
  exact hfin

private lemma zPreimage_allOnes_eq_neg_one {L : ℕ} :
    zPreimage L (fun _ => true) = -1 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hones : finOnes L (fun _ => true) = L := by
    unfold finOnes
    have : ∀ k ≤ L, onesTotal k (extWord L (fun _ => true)) = k := fun k hk => by
      induction k with
      | zero => rfl
      | succ j ih =>
          rw [onesTotal_succ, ih (by omega),
            show extWord L (fun _ => true) j = true by simp [extWord, show j < L by omega]]; simp
    exact this L le_rfl
  have hwc : finWordC L (fun _ => true) = 3 ^ L - 2 ^ L := by
    unfold finWordC
    have : ∀ k ≤ L, wordC k (extWord L (fun _ => true)) = 3 ^ k - 2 ^ k := fun k hk => by
      induction k with
      | zero => simp [wordC]
      | succ j ih =>
          rw [wordC_succ, ih (by omega),
            show extWord L (fun _ => true) j = true by simp [extWord, show j < L by omega]]
          simp only [↓reduceIte]
          have hle : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
          rw [pow_succ, pow_succ]; omega
    exact this L le_rfl
  have heq : (3 : ZMod (2 ^ L)) ^ finOnes L (fun _ => true) * (-1 : ZMod (2 ^ L)) +
      (finWordC L (fun _ => true) : ZMod (2 ^ L)) = 0 := by
    have hle : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
    rw [hones, hwc, Nat.cast_sub hle]
    push_cast
    rw [show ((2 : ZMod (2 ^ L)) ^ L) = ((2 ^ L : ℕ) : ZMod (2 ^ L)) by push_cast; rfl,
      ZMod.natCast_self]
    ring
  have hz := three_pow_mul_zPreimage L (fun _ => true)
  have hdiff : (3 : ZMod (2 ^ L)) ^ finOnes L (fun _ => true) *
      (zPreimage L (fun _ => true) - (-1 : ZMod (2 ^ L))) = 0 := by
    linear_combination hz - heq
  have h3i : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
    rw [mul_comm]; exact three_mul_inv_zmod L
  have hmul := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L (fun _ => true) * ·) hdiff
  simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
  exact sub_eq_zero.mp hmul

/-- **Theorem 1A (`0` Axioms, `Side A`):** Exact first-zero prefix-subtree partition and
`2`-adic affine congruence without inverting `2` modulo `2 ^ m`. -/
theorem prefix_subtree_partition_and_affine_law {L : ℕ} (_hL : 2 ≤ L)
    {w : Fin L → Bool} (hw : w ∈ ballotFinset 0 0 L) :
    (w = (fun _ => true) ∧ zPreimage L w = -1) ∨
    (∃ j : ℕ, ∃ hj : j < L, 2 ≤ j ∧
      (∀ i : Fin L, i.val < j → w i = true) ∧
      w ⟨j, hj⟩ = false ∧
      (zPreimage L w).val % 2 ^ (j + 1) = 2 ^ j - 1 ∧
      let u : Fin (L - j - 1) → Bool := fun i => w ⟨j + 1 + i.val, by omega⟩
      let k : ℕ := (zPreimage L w).val / 2 ^ (j + 1)
      2 ^ (L - j) ∣
        (3 ^ j * (2 * k + 1) - (2 * (zPreimage (L - j - 1) u).val + 1) : ℤ).natAbs) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  by_cases hall : ∀ i : Fin L, w i = true
  · left
    have hweq : w = (fun _ => true) := funext hall
    exact ⟨hweq, by rw [hweq]; exact zPreimage_allOnes_eq_neg_one⟩
  · right
    push Not at hall
    have hex : ∃ n : ℕ, ∃ hn : n < L, w ⟨n, hn⟩ = false := by
      rcases hall with ⟨i, hi⟩
      exact ⟨i.val, i.isLt, by cases hb : w i <;> simp_all⟩
    let j := Nat.find hex
    have hj_spec := Nat.find_spec hex
    rcases hj_spec with ⟨hj_lt, hj_zero⟩
    have hones : ∀ i : Fin L, i.val < j → w i = true := by
      intro i hi
      by_contra hne
      have hfalse : w i = false := by cases hb : w i <;> simp_all
      exact Nat.find_min hex hi ⟨i.isLt, hfalse⟩
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt2; push Not at hlt2
      have hmem := (Finset.mem_filter.mp hw).2 ⟨j, hj_lt⟩
      simp only [zero_add] at hmem
      have hm_le : onesTotal (j + 1) (extWord L w) ≤ j := by
        rw [onesTotal_succ, onesTotal_prefix_ones (fun i hi => by
          simp [extWord, show i < L by omega, hones ⟨i, by omega⟩ hi])]
        rw [show extWord L w j = false by dsimp only [extWord]; rw [dite_eq_left hj_lt]; exact hj_zero]; simp
      have h3_le : 3 ^ onesTotal (j + 1) (extWord L w) ≤ 3 ^ j :=
        Nat.pow_le_pow_right (by decide) hm_le
      have hlt_pow : 2 ^ (j + 1) < 3 ^ j := lt_of_lt_of_le hmem h3_le
      interval_cases j <;> norm_num at hlt_pow
    refine ⟨j, hj_lt, hj_ge2, hones, hj_zero, ?_, ?_⟩
    · -- First, exact mod 2^{j+1} residue: z ≡ 2^j - 1 (mod 2^{j+1}).
      have ⟨hm_eq, hC_eq⟩ := wordC_split_at_zero hj_lt hones hj_zero
      set u : Fin (L - j - 1) → Bool := fun i => w ⟨j + 1 + i.val, by omega⟩
      set mu := finOnes (L - j - 1) u
      set cu := finWordC (L - j - 1) u
      have hz_dvd : 2 ^ L ∣ (3 ^ (j + mu) * (zPreimage L w).val +
          (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu)) := by
        have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage L w)
        have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
        rwa [hm_eq, hC_eq] at hd
      have hjp1_dvd : 2 ^ (j + 1) ∣ (3 ^ (j + mu) * (zPreimage L w).val +
          (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu)) :=
        (pow_dvd_pow 2 (by omega : j + 1 ≤ L)).trans hz_dvd
      have h3_cop : Nat.Coprime (2 ^ (j + 1)) (3 ^ mu) :=
        Nat.Coprime.pow (j + 1) mu (by decide)
      have hz_plus : 2 ^ (j + 1) ∣ (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) := by
        have hle : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
        have heq_n : 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) + 2 ^ (j + 1) * cu =
            3 ^ (j + mu) * (zPreimage L w).val + (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu) := by
          have : 3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j =
              3 ^ j * (zPreimage L w).val + (3 ^ j - 2 ^ j) := by rw [mul_add, mul_one]; omega
          rw [this, mul_add, pow_add]; ring
        have hd' : 2 ^ (j + 1) ∣ 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) :=
          (Nat.dvd_add_left (dvd_mul_right _ _)).mp (by rwa [heq_n])
        exact h3_cop.dvd_of_dvd_mul_left hd'
      have h2j_dvd : 2 ^ j ∣ ((zPreimage L w).val + 1) := by
        have h1 : 2 ^ j ∣ (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) :=
          (pow_dvd_pow 2 (by omega : j ≤ j + 1)).trans hz_plus
        have hle : 2 ^ j ≤ 3 ^ j * ((zPreimage L w).val + 1) :=
          (Nat.pow_le_pow_left (by decide) j).trans (Nat.le_mul_of_pos_right _ (by omega))
        have h2 : 2 ^ j ∣ 3 ^ j * ((zPreimage L w).val + 1) := by
          have := Nat.dvd_add h1 (dvd_refl (2 ^ j))
          rwa [Nat.sub_add_cancel hle] at this
        exact (Nat.Coprime.pow j j (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h2
      rcases h2j_dvd with ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        by_contra hnot
        have h2q : 2 ∣ q := by omega
        rcases h2q with ⟨q', rfl⟩
        rcases hz_plus with ⟨m, hm⟩
        have h2j_eq : 3 ^ j * (2 ^ j * (2 * q')) - 2 ^ j = 2 ^ j * (2 * m) := by
          rw [← hq, hm, pow_succ]; ring
        have hpos2j : 0 < 2 ^ j := by positivity
        have : 3 ^ j * (2 * q') - 1 = 2 * m := by
          have hge : 1 ≤ 2 * q' := by
            by_contra h0; push Not at h0
            have : q' = 0 := by omega
            rw [this] at hq; simp at hq
          have h1 : 1 ≤ 3 ^ j * (2 * q') := by nlinarith [Nat.one_le_pow j 3 (by decide)]
          have hmul : 2 ^ j * (3 ^ j * (2 * q') - 1) = 2 ^ j * (2 * m) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
            have heq_l : 2 ^ j * (3 ^ j * (2 * q')) = 3 ^ j * (2 ^ j * (2 * q')) := by ring
            rw [heq_l, h2j_eq]
          exact Nat.eq_of_mul_eq_mul_left hpos2j hmul
        have h3_even : 3 ^ j * (2 * q') % 2 = 0 := by rw [Nat.mul_mod]; norm_num
        have hge : 1 ≤ 2 * q' := by
          by_contra h0; push Not at h0
          have : q' = 0 := by omega
          rw [this] at hq; simp at hq
        have hpos_ge : 1 ≤ 3 ^ j * (2 * q') := by nlinarith [Nat.one_le_pow j 3 (by decide)]
        omega
      have hz_mod : ((zPreimage L w).val + 1) % 2 ^ (j + 1) = 2 ^ j := by
        rw [hq, show q = 2 * (q / 2) + 1 by omega, mul_add, mul_one,
          show 2 ^ j * (2 * (q / 2)) = 2 ^ (j + 1) * (q / 2) by rw [pow_succ]; ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hlt_jp1 : 2 ^ j - 1 < 2 ^ (j + 1) := by
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < j + 1); omega
      have hz_val_eq : (zPreimage L w).val =
          2 ^ (j + 1) * ((zPreimage L w).val / 2 ^ (j + 1)) + (zPreimage L w).val % 2 ^ (j + 1) :=
        (Nat.div_add_mod _ _).symm
      have hadd_mod : (zPreimage L w).val % 2 ^ (j + 1) + 1 = 2 ^ j := by
        have hlt_m : (zPreimage L w).val % 2 ^ (j + 1) < 2 ^ (j + 1) :=
          Nat.mod_lt _ (by positivity)
        have h1 : ((zPreimage L w).val % 2 ^ (j + 1) + 1) % 2 ^ (j + 1) = 2 ^ j := by
          rw [Nat.mod_add_mod, hz_mod]
        by_cases he : (zPreimage L w).val % 2 ^ (j + 1) + 1 < 2 ^ (j + 1)
        · rwa [Nat.mod_eq_of_lt he] at h1
        · have heq : (zPreimage L w).val % 2 ^ (j + 1) + 1 = 2 ^ (j + 1) := by omega
          rw [heq, Nat.mod_self] at h1; omega
      omega
    · -- Second, exact affine congruence in `2 ^ (L - j)` without inverting 2.
      dsimp only
      have ⟨hm_eq, hC_eq⟩ := wordC_split_at_zero hj_lt hones hj_zero
      set u : Fin (L - j - 1) → Bool := fun i => w ⟨j + 1 + i.val, by omega⟩
      set mu := finOnes (L - j - 1) u
      set cu := finWordC (L - j - 1) u
      set k := (zPreimage L w).val / 2 ^ (j + 1)
      have hz_dvd : 2 ^ L ∣ (3 ^ (j + mu) * (zPreimage L w).val +
          (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu)) := by
        have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage L w)
        have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
        rwa [hm_eq, hC_eq] at hd
      have h2j_dvd_plus : 2 ^ j ∣ ((zPreimage L w).val + 1) := by
        have hjp1_dvd : 2 ^ j ∣ (3 ^ (j + mu) * (zPreimage L w).val +
            (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu)) :=
          (pow_dvd_pow 2 (by omega : j ≤ L)).trans hz_dvd
        have hle : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
        have heq_n : 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) + 2 ^ (j + 1) * cu =
            3 ^ (j + mu) * (zPreimage L w).val + (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu) := by
          have : 3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j =
              3 ^ j * (zPreimage L w).val + (3 ^ j - 2 ^ j) := by rw [mul_add, mul_one]; omega
          rw [this, mul_add, pow_add]; ring
        have h1 : 2 ^ j ∣ 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) :=
          (Nat.dvd_add_left ((pow_dvd_pow 2 (by omega : j ≤ j + 1)).trans (dvd_mul_right _ _))).mp
            (by rwa [heq_n])
        have h2 : 2 ^ j ∣ 3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j :=
          (Nat.Coprime.pow j mu (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h1
        have hle' : 2 ^ j ≤ 3 ^ j * ((zPreimage L w).val + 1) :=
          hle.trans (Nat.le_mul_of_pos_right _ (by omega))
        have h3 : 2 ^ j ∣ 3 ^ j * ((zPreimage L w).val + 1) := by
          have := Nat.dvd_add h2 (dvd_refl (2 ^ j)); rwa [Nat.sub_add_cancel hle'] at this
        exact (Nat.Coprime.pow j j (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3
      have hq_odd_eq : (zPreimage L w).val + 1 = 2 ^ j * (2 * k + 1) := by
        have hdiv_mod := (Nat.div_add_mod (zPreimage L w).val (2 ^ (j + 1))).symm
        have hz_plus_mod : ((zPreimage L w).val + 1) % 2 ^ (j + 1) = 2 ^ j := by
          rcases h2j_dvd_plus with ⟨q, hq⟩
          have hq_odd : q % 2 = 1 := by
            by_contra hnot
            have h2q : 2 ∣ q := by omega
            rcases h2q with ⟨q', rfl⟩
            have hle : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
            have heq_n : 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) + 2 ^ (j + 1) * cu =
                3 ^ (j + mu) * (zPreimage L w).val + (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu) := by
              have : 3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j =
                  3 ^ j * (zPreimage L w).val + (3 ^ j - 2 ^ j) := by rw [mul_add, mul_one]; omega
              rw [this, mul_add, pow_add]; ring
            have hjp1_dvd : 2 ^ (j + 1) ∣ 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) := by
              have hjp1_tot : 2 ^ (j + 1) ∣ (3 ^ (j + mu) * (zPreimage L w).val +
                  (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu)) :=
                (pow_dvd_pow 2 (by omega : j + 1 ≤ L)).trans hz_dvd
              exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp (by rwa [heq_n])
            have hjp1_in : 2 ^ (j + 1) ∣ (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) :=
              (Nat.Coprime.pow (j + 1) mu (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hjp1_dvd
            rcases hjp1_in with ⟨m, hm⟩
            rw [hq, show 2 ^ j * (2 * q') = 2 ^ (j + 1) * q' by rw [pow_succ]; ring] at hm
            have h2j_1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            have h3_odd : 3 ^ j * (2 ^ (j + 1) * q') = 2 ^ j * (2 * (3 ^ j * q')) := by
              rw [pow_succ]; ring
            rw [h3_odd] at hm
            have : 2 ^ j * (2 * (3 ^ j * q') - 1) = 2 ^ j * (2 * m) := by
              rw [Nat.mul_sub_left_distrib, mul_one, hm, pow_succ]; ring
            have hsub := Nat.eq_of_mul_eq_mul_left h2j_1 this
            have hpos_p : 1 ≤ 3 ^ j * q' := by
              by_contra h0; push Not at h0
              have : q' = 0 := by
                have := Nat.one_le_pow j 3 (by decide); nlinarith
              rw [this] at hq; simp at hq
            omega
          rw [hq, show q = 2 * (q / 2) + 1 by omega, mul_add, mul_one,
            show 2 ^ j * (2 * (q / 2)) = 2 ^ (j + 1) * (q / 2) by rw [pow_succ]; ring,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
        have h2j_1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hlt_jp1 : 2 ^ j - 1 < 2 ^ (j + 1) := by
          have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < j + 1); omega
        have hz_mod : (zPreimage L w).val % 2 ^ (j + 1) = 2 ^ j - 1 := by
          have hlt_m : (zPreimage L w).val % 2 ^ (j + 1) < 2 ^ (j + 1) :=
            Nat.mod_lt _ (by positivity)
          have h1 : ((zPreimage L w).val % 2 ^ (j + 1) + 1) % 2 ^ (j + 1) = 2 ^ j := by
            rw [Nat.mod_add_mod, hz_plus_mod]
          by_cases he : (zPreimage L w).val % 2 ^ (j + 1) + 1 < 2 ^ (j + 1)
          · rw [Nat.mod_eq_of_lt he] at h1; omega
          · have heq : (zPreimage L w).val % 2 ^ (j + 1) + 1 = 2 ^ (j + 1) := by omega
            rw [heq, Nat.mod_self] at h1; omega
        have hdm_eq : (zPreimage L w).val = 2 ^ (j + 1) * k + (zPreimage L w).val % 2 ^ (j + 1) :=
          hdiv_mod
        calc (zPreimage L w).val + 1
            = 2 ^ (j + 1) * k + (2 ^ j - 1) + 1 := by rw [← hz_mod, ← hdm_eq]
          _ = 2 ^ (j + 1) * k + 2 ^ j := by omega
          _ = 2 ^ j * (2 * k + 1) := by rw [pow_succ]; ring
      -- Substitute `z + 1 = 2^j (2k + 1)` into the exact `2^L` divisibility.
      have hdiv_scaled : 2 ^ (L - j) ∣ (3 ^ mu * (3 ^ j * (2 * k + 1) - 1) + 2 * cu) := by
        have hle : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
        have hnat_eq : 3 ^ (j + mu) * (zPreimage L w).val +
            (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu) =
            2 ^ j * (3 ^ mu * (3 ^ j * (2 * k + 1) - 1) + 2 * cu) := by
          have h1 : 3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j =
              2 ^ j * (3 ^ j * (2 * k + 1) - 1) := by
            rw [hq_odd_eq, Nat.mul_sub_left_distrib, mul_one,
              show 3 ^ j * (2 ^ j * (2 * k + 1)) = 2 ^ j * (3 ^ j * (2 * k + 1)) by ring]
          have h2 : 3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j =
              3 ^ j * (zPreimage L w).val + (3 ^ j - 2 ^ j) := by rw [mul_add, mul_one]; omega
          have h3 : 3 ^ mu * (3 ^ j * ((zPreimage L w).val + 1) - 2 ^ j) + 2 ^ (j + 1) * cu =
              3 ^ (j + mu) * (zPreimage L w).val + (3 ^ mu * (3 ^ j - 2 ^ j) + 2 ^ (j + 1) * cu) := by
            rw [h2, mul_add, pow_add]; ring
          rw [← h3, h1, pow_succ]; ring
        have hpow : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hnat_eq, hpow] at hz_dvd
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j)).mp hz_dvd
      have hzu_dvd : 2 ^ (L - j - 1) ∣ (3 ^ mu * (zPreimage (L - j - 1) u).val + cu) := by
        have h0 : ((3 ^ mu * (zPreimage (L - j - 1) u).val + cu : ℕ) : ZMod (2 ^ (L - j - 1))) = 0 := by
          have : NeZero (2 ^ (L - j - 1)) := ⟨by positivity⟩
          push_cast; rw [ZMod.natCast_zmod_val]
          exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage (L - j - 1) u)
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0
      have h2zu_dvd : 2 ^ (L - j) ∣ (3 ^ mu * (2 * (zPreimage (L - j - 1) u).val) + 2 * cu) := by
        have hpow : 2 ^ (L - j) = 2 * 2 ^ (L - j - 1) := by
          conv_lhs => rw [show L - j = (L - j - 1) + 1 by omega]
          exact pow_succ' 2 (L - j - 1)
        rw [hpow]
        have heq : 3 ^ mu * (2 * (zPreimage (L - j - 1) u).val) + 2 * cu =
            2 * (3 ^ mu * (zPreimage (L - j - 1) u).val + cu) := by ring
        rw [heq]; exact mul_dvd_mul_left 2 hzu_dvd
      have hcop : Nat.Coprime (2 ^ (L - j)) (3 ^ mu) := Nat.Coprime.pow _ _ (by decide)
      have hdiff_dvd : ((2 ^ (L - j) : ℕ) : ℤ) ∣
          ((3 ^ mu : ℕ) : ℤ) * ((3 ^ j * (2 * k + 1) - (2 * (zPreimage (L - j - 1) u).val + 1) : ℤ)) := by
        have hd1 : ((2 ^ (L - j) : ℕ) : ℤ) ∣ ((3 ^ mu * (3 ^ j * (2 * k + 1) - 1) + 2 * cu : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hdiv_scaled
        have hd2 : ((2 ^ (L - j) : ℕ) : ℤ) ∣ ((3 ^ mu * (2 * (zPreimage (L - j - 1) u).val) + 2 * cu : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr h2zu_dvd
        have hsub := dvd_sub hd1 hd2
        have hge1 : 1 ≤ 3 ^ j * (2 * k + 1) := by nlinarith [Nat.one_le_pow j 3 (by decide)]
        have heq_z : ((3 ^ mu * (3 ^ j * (2 * k + 1) - 1) + 2 * cu : ℕ) : ℤ) -
            ((3 ^ mu * (2 * (zPreimage (L - j - 1) u).val) + 2 * cu : ℕ) : ℤ) =
            ((3 ^ mu : ℕ) : ℤ) * (3 ^ j * (2 * k + 1) - (2 * (zPreimage (L - j - 1) u).val + 1) : ℤ) := by
          push_cast [Nat.cast_sub hge1]; ring
        rwa [heq_z] at hsub
      have hnat_d : 2 ^ (L - j) ∣ 3 ^ mu *
          (3 ^ j * (2 * k + 1) - (2 * (zPreimage (L - j - 1) u).val + 1) : ℤ).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdiff_dvd
        simpa [Int.natAbs_mul] using this
      exact hcop.dvd_of_dvd_mul_left hnat_d

/-! ## 3. Prefix Excision Preserves `[1, W)` and Removes `1^L` -/

/-- **Theorem 1B (`0` Axioms, `Side A`):** Excising `1^K *` (`2 ≤ K ≤ L`) removes `1^L`
while preserving `100%` of strict-ballot leaves with `(zPreimage L w).val < W ≤ 2 ^ K - 1`. -/
theorem prefix_excision_preserves_pos_window_and_kills_allOnes
    {L K W : ℕ} (hKL : K ≤ L) (hWK : W ≤ 2 ^ K - 1) :
    (fun _ : Fin L => true) ∉ excised1KFinset L K ∧
    ∀ w ∈ ballotFinset 0 0 L, (zPreimage L w).val < W → w ∈ excised1KFinset L K := by
  constructor
  · simp [excised1KFinset]
  · intro w hw hz
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    by_contra hno
    push Not at hno
    have honesK : ∀ i : Fin L, i.val < K → w i = true := fun i hi => by
      cases hb : w i
      · exact absurd hb (hno i hi)
      · rfl
    have hL2 : 2 ≤ L := by
      by_contra hlt2; push Not at hlt2
      interval_cases L
      · interval_cases K; norm_num at hWK; omega
      · interval_cases K
        · norm_num at hWK; omega
        · norm_num at hWK
          have hw1 : w = (fun _ => true) := by
            funext i; exact honesK i (by omega)
          have hz1 : (zPreimage 1 w).val = 1 := by
            rw [hw1, zPreimage_allOnes_eq_neg_one]; decide
          omega
    rcases prefix_subtree_partition_and_affine_law hL2 hw with ⟨hweq, _⟩ | ⟨j, hj, hj2, _, hzero, hmod, _⟩
    · have : NeZero (2 ^ L) := ⟨by positivity⟩
      rw [hweq, zPreimage_allOnes_eq_neg_one] at hz
      have hneg : (-1 : ZMod (2 ^ L)).val = 2 ^ L - 1 := by
        have h2L : 2 ≤ 2 ^ L := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ L); simpa using this
        have : Fact (1 < 2 ^ L) := ⟨by omega⟩
        rw [ZMod.neg_val', ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      have hKLp : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hKL
      omega
    · have hj_geK : K ≤ j := by
        by_contra hltK; push Not at hltK
        rw [honesK ⟨j, hj⟩ hltK] at hzero; cases hzero
      have hz_ge : 2 ^ j - 1 ≤ (zPreimage L w).val := by
        rw [← hmod]; exact Nat.mod_le _ _
      have hKj : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj_geK
      omega

/-! ## 4. Universal Arbitrary-Signed-Real `50/50` Parseval Equipartition (`Side B`) -/

/-- **Theorem 1C (`0` Axioms, `Side B` sharpening of `#614`):**
Because `Z_L^{(+1)} ∩ (-Z_L^{(+1)}) = ∅`, exact `50/50` real/imaginary Parseval equipartition
holds for **every** real-valued function `f : (Fin L → Bool) → ℝ` (arbitrary sign, including
`1^K`-excised, `3`-pole-excised, `C_L^{aper}`-restricted, and alternating weights). -/
theorem arbitrary_signed_real_parseval_equipartition
    {L : ℕ} (hL : 2 ≤ L) (f : (Fin L → Bool) → ℝ) :
    (∑ r : ZMod (2 ^ L), (signedHat L f r).re ^ 2 =
      ((2 : ℝ) ^ L / 2) * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2) ∧
    (∑ r : ZMod (2 ^ L), (signedHat L f r).im ^ 2 =
      ((2 : ℝ) ^ L / 2) * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hdisj := (ballotZSet_disjoint_neg_and_parseval_equipartition hL).1
  have hpar_tot : ∑ r : ZMod (2 ^ L), ‖signedHat L f r‖ ^ 2 =
      (2 : ℝ) ^ L * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2 := by
    have hc : ((∑ r : ZMod (2 ^ L), ‖signedHat L f r‖ ^ 2 : ℝ) : ℂ) =
        (((2 : ℝ) ^ L * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ r : ZMod (2 ^ L),
          ((‖signedHat L f r‖ ^ 2 : ℝ) : ℂ) =
          ∑ w₁ ∈ ballotFinset 0 0 L, ∑ w₂ ∈ ballotFinset 0 0 L,
            ((f w₁ * f w₂ : ℝ) : ℂ) * addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) := fun r => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold signedHat
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← addCharB_neg_eq_conj, Complex.ofReal_mul]
        calc (f w₁ : ℂ) * addCharB L (r * zPreimage L w₁) * ((f w₂ : ℂ) * addCharB L (-(r * zPreimage L w₂)))
            = ((f w₁ : ℂ) * (f w₂ : ℂ)) * (addCharB L (r * zPreimage L w₁) * addCharB L (-(r * zPreimage L w₂))) := by ring
          _ = ((f w₁ : ℂ) * (f w₂ : ℂ)) * addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) := by
              rw [← addCharB_add]; congr 2; ring
      rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_comm]
      have hswap : ∀ w₁ ∈ ballotFinset 0 0 L,
          ∑ r : ZMod (2 ^ L), ∑ w₂ ∈ ballotFinset 0 0 L,
            ((f w₁ * f w₂ : ℝ) : ℂ) * addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) =
          ((2 : ℝ) ^ L : ℂ) * ((f w₁ ^ 2 : ℝ) : ℂ) := fun w₁ hw₁ => by
        rw [Finset.sum_comm]
        have hin : ∀ w₂ ∈ ballotFinset 0 0 L,
            ∑ r : ZMod (2 ^ L), ((f w₁ * f w₂ : ℝ) : ℂ) * addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) =
            if w₂ = w₁ then ((2 : ℝ) ^ L : ℂ) * ((f w₁ ^ 2 : ℝ) : ℂ) else 0 := fun w₂ _ => by
          rw [← Finset.mul_sum, sum_addCharB_zmod_eq L]
          by_cases he : w₂ = w₁
          · subst he; simp [sq]; ring
          · have hne : zPreimage L w₁ - zPreimage L w₂ ≠ 0 := by
              intro h0; exact he (zPreimage_injective L (sub_eq_zero.mp h0).symm)
            simp [hne, he]
        rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (ballotFinset 0 0 L) w₁]
        simp [hw₁]
      rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      push_cast; rfl
    exact_mod_cast hc
  have hpar_sq : ∑ r : ZMod (2 ^ L), (signedHat L f r) ^ 2 = 0 := by
    have hterm : ∀ r : ZMod (2 ^ L),
        (signedHat L f r) ^ 2 =
        ∑ w₁ ∈ ballotFinset 0 0 L, ∑ w₂ ∈ ballotFinset 0 0 L,
          ((f w₁ * f w₂ : ℝ) : ℂ) * addCharB L (r * (zPreimage L w₁ + zPreimage L w₂)) := fun r => by
      unfold signedHat
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [Complex.ofReal_mul]
      calc (f w₁ : ℂ) * addCharB L (r * zPreimage L w₁) * ((f w₂ : ℂ) * addCharB L (r * zPreimage L w₂))
          = ((f w₁ : ℂ) * (f w₂ : ℂ)) * (addCharB L (r * zPreimage L w₁) * addCharB L (r * zPreimage L w₂)) := by ring
        _ = ((f w₁ : ℂ) * (f w₂ : ℂ)) * addCharB L (r * (zPreimage L w₁ + zPreimage L w₂)) := by
            rw [← addCharB_add]; congr 2; ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w₁ hw₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
    rw [← Finset.mul_sum, sum_addCharB_zmod_eq L]
    have hne : zPreimage L w₁ + zPreimage L w₂ ≠ 0 := by
      intro h0; exact hdisj w₁ hw₁ w₂ hw₂ (eq_neg_of_add_eq_zero_left h0)
    simp [hne]
  have hdiff : ∑ r : ZMod (2 ^ L), ((signedHat L f r).re ^ 2 - (signedHat L f r).im ^ 2) = 0 := by
    have h := congrArg Complex.re hpar_sq
    simp only [Complex.zero_re, Complex.re_sum] at h
    have heq : ∑ r : ZMod (2 ^ L), ((signedHat L f r).re ^ 2 - (signedHat L f r).im ^ 2) =
        ∑ r : ZMod (2 ^ L), ((signedHat L f r) ^ 2).re :=
      Finset.sum_congr rfl fun r _ => by rw [sq, sq, sq, Complex.mul_re]
    rw [heq, h]
  have hadd : ∑ r : ZMod (2 ^ L), ((signedHat L f r).re ^ 2 + (signedHat L f r).im ^ 2) =
      (2 : ℝ) ^ L * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2 := by
    have heq : ∑ r : ZMod (2 ^ L), ((signedHat L f r).re ^ 2 + (signedHat L f r).im ^ 2) =
        ∑ r : ZMod (2 ^ L), ‖signedHat L f r‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq, hpar_tot]
  have hre := Finset.sum_add_distrib (s := Finset.univ)
    (f := fun r : ZMod (2 ^ L) => (signedHat L f r).re ^ 2)
    (g := fun r : ZMod (2 ^ L) => (signedHat L f r).im ^ 2)
  have hsub := Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun r : ZMod (2 ^ L) => (signedHat L f r).re ^ 2)
    (g := fun r : ZMod (2 ^ L) => (signedHat L f r).im ^ 2)
  constructor <;> linarith

end

end CollatzAnalytic.PrefixSubtreeExcisionAndSignedParsevalBase

/- APAF Bioinformatics | PrefixSubtreeExcisionAndSignedParsevalBase.lean | Approved | 2026-12-20 -/
