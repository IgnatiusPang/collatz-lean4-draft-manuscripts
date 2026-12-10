/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.WassersteinIntervalCore
import CollatzAnalytic.PrependingCellTransportCore

/-!
# Supporting Core: `m`-Step Ballot Prefix Mixture & Algebraic Cell Congruence (`Track 27A-1`)

Isolates the exact `m`-step prefix-suffix ballot mixture and algebraic cell congruence mod `3^a`
for `CollatzAnalytic.SwapHypercubeCellTransportContraction`:
1. `concatFinWord`, `onesFin`, `prefixCarry`, `prefixLift`, `wordLift_concatFinWord`,
   `prefixLift_inj_pair`, `ballotValidH_concat_iff`.
2. `ballotProbH_m_step_mixture`: exact convex mixture decomposition of `ballotProbH 1 1 (m + n)`
   over valid `m`-bit prefixes `v`.
3. `prefixLift_realCell_mod_three_pow`: exact integer cell congruence mod `3 ^ onesFin m v`.
-/

namespace CollatzAnalytic.PrependingPrefixMixtureCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.LowPassBallotTeleportationAndMartingale
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore

private instance instNeZeroTwoPowPPM (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-- Concatenates an `m`-bit prefix `v` and an `n`-bit suffix `u`. -/
def concatFinWord (m n : ℕ) (v : Fin m → Bool) (u : Fin n → Bool) : Fin (m + n) → Bool :=
  fun i => if h : i.val < m then v ⟨i.val, h⟩ else u ⟨i.val - m, by omega⟩

/-- Number of `1`-bits in prefix `v : Fin m → Bool`. -/
def onesFin (m : ℕ) (v : Fin m → Bool) : ℕ :=
  onesTotal m (extendWord m v)

/-- Carry `wordC` of prefix `v : Fin m → Bool`. -/
def prefixCarry (m : ℕ) (v : Fin m → Bool) : ℕ :=
  wordC m (extendWord m v)

/-- Exact `ZMod (2^(m+n))` prepending lift induced by `m`-bit prefix `v` acting on `x : ZMod (2^n)`. -/
noncomputable def prefixLift (m n : ℕ) (v : Fin m → Bool) (x : ZMod (2 ^ n)) : ZMod (2 ^ (m + n)) :=
  (inv3ZMod (m + n)) ^ (onesFin m v) *
    (((2 ^ m * x.val : ℕ) : ZMod (2 ^ (m + n))) - (prefixCarry m v : ZMod (2 ^ (m + n))))

lemma wordLift_concatFinWord (m n : ℕ) (v : Fin m → Bool) (u : Fin n → Bool) :
    wordLift (m + n) (extendWord (m + n) (concatFinWord m n v u)) =
      prefixLift m n v (wordLift n (extendWord n u)) := by
  let wext := extendWord (m + n) (concatFinWord m n v u)
  have hp : ∀ k < m, wext k = extendWord m v k := fun k hk => by
    have hkmn : k < m + n := by omega
    dsimp [wext, extendWord, concatFinWord]
    simp [hk, hkmn]
  have hs : ∀ k < n, wext (k + m) = extendWord n u k := fun k hk => by
    have hkmn : k + m < m + n := by omega
    have hnot : ¬ (k + m < m) := by omega
    dsimp [wext, extendWord, concatFinWord]
    simp [hk, hkmn, hnot]
  have hA_tot : onesTotal (m + n) wext = onesFin m v + onesTotal n (extendWord n u) := by
    rw [onesTotal_append, onesTotal_congr hp, onesTotal_congr hs]; rfl
  have hC_tot : wordC (m + n) wext =
      3 ^ onesTotal n (extendWord n u) * prefixCarry m v + 2 ^ m * wordC n (extendWord n u) := by
    rw [wordC_append, wordC_congr hp, onesTotal_congr hs, wordC_congr hs]; rfl
  have hz_full := wordLift_linear_eq_zero (m + n) wext
  push_cast at hz_full
  rw [ZMod.natCast_zmod_val, hA_tot, hC_tot, pow_add 3 (onesFin m v) (onesTotal n (extendWord n u))] at hz_full
  push_cast at hz_full
  have hu_dvd : 2 ^ n ∣ 3 ^ onesTotal n (extendWord n u) * (wordLift n (extendWord n u)).val +
      wordC n (extendWord n u) := (ZMod.natCast_eq_zero_iff _ (2 ^ n)).mp (wordLift_linear_eq_zero n _)
  have hu_dvd2 : 2 ^ (m + n) ∣ 2 ^ m * (3 ^ onesTotal n (extendWord n u) *
      (wordLift n (extendWord n u)).val + wordC n (extendWord n u)) := by
    rw [pow_add]; exact Nat.mul_dvd_mul_left (2 ^ m) hu_dvd
  have hu_z : ((2 ^ m * (3 ^ onesTotal n (extendWord n u) *
      (wordLift n (extendWord n u)).val + wordC n (extendWord n u)) : ℕ) : ZMod (2 ^ (m + n))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ (2 ^ (m + n))).mpr hu_dvd2
  push_cast at hu_z
  have hcancel : (3 : ZMod (2 ^ (m + n))) ^ onesTotal n (extendWord n u) *
      ((3 : ZMod (2 ^ (m + n))) ^ onesFin m v * wordLift (m + n) wext -
        (((2 ^ m * (wordLift n (extendWord n u)).val : ℕ) : ZMod (2 ^ (m + n))) -
          (prefixCarry m v : ZMod (2 ^ (m + n))))) = 0 := by
    push_cast; linear_combination hz_full - hu_z
  have hstep1 := congrArg ((inv3ZMod (m + n)) ^ onesTotal n (extendWord n u) * ·) hcancel
  rw [mul_zero, ← mul_assoc, mul_comm ((inv3ZMod (m + n)) ^ _), inv3_pow_cancel, one_mul,
    sub_eq_zero] at hstep1
  have hstep2 := congrArg ((inv3ZMod (m + n)) ^ onesFin m v * ·) hstep1
  rw [← mul_assoc, mul_comm ((inv3ZMod (m + n)) ^ _), inv3_pow_cancel, one_mul] at hstep2
  exact hstep2

lemma prefixLift_inj_pair (m n : ℕ) :
    Function.Injective (fun p : (Fin m → Bool) × ZMod (2 ^ n) => prefixLift m n p.1 p.2) := by
  have hind : ∀ (k : ℕ) (v₁ v₂ : Fin k → Bool),
      wordLift k (extendWord k v₁) = wordLift k (extendWord k v₂) → v₁ = v₂ := by
    intro k
    induction k with
    | zero => intro v₁ v₂ _; ext i; exact Fin.elim0 i
    | succ k ih =>
        intro v₁ v₂ heq
        have hbit : v₁ 0 = v₂ 0 := by
          have hm := congrArg (fun z : ZMod (2 ^ (k + 1)) => z.val % 2) heq
          rw [wordLift_bit0_mod_two k (extendWord (k + 1) v₁),
            wordLift_bit0_mod_two k (extendWord (k + 1) v₂)] at hm
          have h1 : extendWord (k + 1) v₁ 0 = v₁ 0 := rfl
          have h2 : extendWord (k + 1) v₂ 0 = v₂ 0 := rfl
          rw [h1, h2] at hm
          cases c1 : v₁ 0 <;> cases c2 : v₂ 0 <;> simp_all
        let t₁ : Fin k → Bool := fun j => v₁ j.succ
        let t₂ : Fin k → Bool := fun j => v₂ j.succ
        have hv1 : v₁ = prependWord k (v₁ 0) t₁ := by
          ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        have hv2 : v₂ = prependWord k (v₁ 0) t₂ := by
          ext i; cases i using Fin.cases with | zero => exact hbit.symm | succ j => rfl
        have ht_eq : t₁ = t₂ := by
          apply ih
          rw [hv1, hv2] at heq
          cases hb : v₁ 0
          · rw [hb, wordLift_prepend_false, wordLift_prepend_false] at heq
            exact mulTwoLift_inj k heq
          · rw [hb, wordLift_prepend_true, wordLift_prepend_true] at heq
            exact oddPrependLift_inj k heq
        rw [hv1, hv2, ht_eq]
  rintro ⟨v₁, x₁⟩ ⟨v₂, x₂⟩ heq
  have hmod : ∀ (v : Fin m → Bool) (x : ZMod (2 ^ n)),
      ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right m n)) (ZMod (2 ^ m)) (prefixLift m n v x) =
        wordLift m (extendWord m v) := by
    intro v x
    let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right m n)) (ZMod (2 ^ m))
    have hmul : (3 : ZMod (2 ^ (m + n))) ^ onesFin m v * prefixLift m n v x =
        ((2 ^ m * x.val : ℕ) : ZMod (2 ^ (m + n))) - (prefixCarry m v : ZMod (2 ^ (m + n))) := by
      unfold prefixLift; rw [← mul_assoc, inv3_pow_cancel, one_mul]
    have hproj := congrArg proj hmul
    rw [map_mul, map_pow, map_sub] at hproj
    have hp3 : proj 3 = 3 := by simp only [map_ofNat]
    have hpm : proj ((2 ^ m * x.val : ℕ) : ZMod (2 ^ (m + n))) = 0 := by
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hpc : proj (prefixCarry m v : ZMod (2 ^ (m + n))) = (prefixCarry m v : ZMod (2 ^ m)) := by
      rw [map_natCast]
    rw [hp3, hpm, zero_sub, hpc] at hproj
    have hz := wordLift_linear_eq_zero m (extendWord m v)
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    have hsub : (3 : ZMod (2 ^ m)) ^ onesFin m v * (proj (prefixLift m n v x) - wordLift m (extendWord m v)) = 0 := by
      change (3 : ZMod (2 ^ m)) ^ onesTotal m (extendWord m v) *
          (proj (prefixLift m n v x) - wordLift m (extendWord m v)) = 0
      change (3 : ZMod (2 ^ m)) ^ onesTotal m (extendWord m v) * proj (prefixLift m n v x) =
          -(wordC m (extendWord m v) : ZMod (2 ^ m)) at hproj
      linear_combination hproj - hz
    have hmul' := congrArg ((inv3ZMod m) ^ onesFin m v * ·) hsub
    rw [mul_zero, ← mul_assoc, mul_comm ((inv3ZMod m) ^ _), inv3_pow_cancel, one_mul, sub_eq_zero] at hmul'
    exact hmul'
  dsimp only at heq
  have hv_wl : wordLift m (extendWord m v₁) = wordLift m (extendWord m v₂) := by
    rw [← hmod v₁ x₁, ← hmod v₂ x₂, heq]
  have hv_eq : v₁ = v₂ := hind m v₁ v₂ hv_wl
  subst hv_eq
  have hx_mul : ((2 ^ m * x₁.val : ℕ) : ZMod (2 ^ (m + n))) = ((2 ^ m * x₂.val : ℕ) : ZMod (2 ^ (m + n))) := by
    have h1 : (3 : ZMod (2 ^ (m + n))) ^ onesFin m v₁ * prefixLift m n v₁ x₁ =
        ((2 ^ m * x₁.val : ℕ) : ZMod (2 ^ (m + n))) - (prefixCarry m v₁ : ZMod (2 ^ (m + n))) := by
      unfold prefixLift; rw [← mul_assoc, inv3_pow_cancel, one_mul]
    have h2 : (3 : ZMod (2 ^ (m + n))) ^ onesFin m v₁ * prefixLift m n v₁ x₂ =
        ((2 ^ m * x₂.val : ℕ) : ZMod (2 ^ (m + n))) - (prefixCarry m v₁ : ZMod (2 ^ (m + n))) := by
      unfold prefixLift; rw [← mul_assoc, inv3_pow_cancel, one_mul]
    rw [heq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
  have hx_val : x₁.val = x₂.val := by
    have hvd := congrArg ZMod.val hx_mul
    have hlt1 : 2 ^ m * x₁.val < 2 ^ (m + n) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left x₁.val_lt (pow_pos (by decide : 0 < 2) m)
    have hlt2 : 2 ^ m * x₂.val < 2 ^ (m + n) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left x₂.val_lt (pow_pos (by decide : 0 < 2) m)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hvd
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) m) hvd
  exact Prod.ext rfl (by apply ZMod.val_injective; exact hx_val)

lemma ballotValidH_concat_iff (m n : ℕ) (v : Fin m → Bool) (u : Fin n → Bool) :
    ballotValidH 1 1 (m + n) (concatFinWord m n v u) ↔
      ballotValidH 1 1 m v ∧ ballotValidH (3 ^ onesFin m v) (2 ^ m) n u := by
  let wext := extendWord (m + n) (concatFinWord m n v u)
  have hp : ∀ k ≤ m, onesTotal k wext = onesTotal k (extendWord m v) := fun k hk =>
    onesTotal_congr fun i hi => by
      have him : i < m := lt_of_lt_of_le hi hk
      have himn : i < m + n := by omega
      dsimp [wext, extendWord, concatFinWord]; simp [him, himn]
  have hs : ∀ k ≤ n, onesTotal (m + k) wext = onesFin m v + onesTotal k (extendWord n u) := fun k hk => by
    rw [onesTotal_append, hp m le_rfl]
    congr 1
    exact onesTotal_congr fun i hi => by
      have hik : i < n := lt_of_lt_of_le hi hk
      have himn : i + m < m + n := by omega
      have hnot : ¬ (i + m < m) := by omega
      dsimp [wext, extendWord, concatFinWord]
      simp only [himn, ↓reduceDIte, hnot, show i + m - m = i from by omega, hik]
  constructor
  · intro hv
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have h0 := hv ⟨t.val, by omega⟩
      change 2 ^ (t.val + 1) * 1 < 3 ^ onesTotal (t.val + 1) wext * 1 at h0
      rwa [hp (t.val + 1) t.isLt] at h0
    · have h0 := hv ⟨m + t.val, by omega⟩
      have hidx : (⟨m + t.val, by omega⟩ : Fin (m + n)).val + 1 = m + (t.val + 1) := by ring
      change 2 ^ ((⟨m + t.val, by omega⟩ : Fin (m + n)).val + 1) * 1 < 3 ^ onesTotal _ wext * 1 at h0
      rw [hidx, hs (t.val + 1) t.isLt, pow_add 2 m, pow_add 3 (onesFin m v)] at h0
      nlinarith
  · rintro ⟨hv, hu⟩ t
    by_cases htm : t.val < m
    · have h0 := hv ⟨t.val, htm⟩
      change 2 ^ (t.val + 1) * 1 < 3 ^ onesTotal (t.val + 1) wext * 1
      rwa [hp (t.val + 1) htm]
    · have h0 := hu ⟨t.val - m, by omega⟩
      have hts : t.val + 1 = m + (t.val - m + 1) := by omega
      change 2 ^ (t.val + 1) * 1 < 3 ^ onesTotal (t.val + 1) wext * 1
      rw [hts, hs (t.val - m + 1) (by omega), pow_add 2 m, pow_add 3 (onesFin m v)]
      nlinarith

lemma ballotProbH_m_step_mixture (m n : ℕ)
    (hpos : 0 < ∑ y : ZMod (2 ^ (m + n)), ballotLiftIndH 1 1 (m + n) y) :
    let V : Finset (Fin m → Bool) := Finset.univ.filter (ballotValidH 1 1 m)
    let M_tot : ℝ := ∑ y : ZMod (2 ^ (m + n)), ballotLiftIndH 1 1 (m + n) y
    let M_v : (Fin m → Bool) → ℝ := fun v =>
      ∑ x : ZMod (2 ^ n), ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x
    let p_v : (Fin m → Bool) → ℝ := fun v => M_v v / M_tot
    let μ_v : (Fin m → Bool) → ZMod (2 ^ (m + n)) → ℝ := fun v y =>
      if M_v v = 0 then (1 / (2 ^ (m + n) : ℝ))
      else ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
        ballotProbH (3 ^ onesFin m v) (2 ^ m) n x
    (∑ v ∈ V, p_v v = 1) ∧ (∀ v ∈ V, 0 ≤ p_v v) ∧ (∀ v ∈ V, IsProbWeight (m + n) (μ_v v)) ∧
    (∀ y : ZMod (2 ^ (m + n)), ballotProbH 1 1 (m + n) y = ∑ v ∈ V, p_v v * μ_v v y) := by
  intro V M_tot M_v p_v μ_v
  have h_word_count : ∀ (numH denH L : ℕ) (z : ZMod (2 ^ L)),
      ballotLiftIndH numH denH L z =
        ((Finset.univ.filter (fun w : Fin L → Bool => ballotValidH numH denH L w ∧ wordLift L (extendWord L w) = z)).card : ℝ) := by
    intro numH denH L z; unfold ballotLiftIndH
    simp only [Finset.sum_boole, Finset.filter_filter]
  have hM_sum : ∀ (numH denH L : ℕ),
      (∑ z : ZMod (2 ^ L), ballotLiftIndH numH denH L z) =
        ((Finset.univ.filter (ballotValidH numH denH L)).card : ℝ) := by
    intro numH denH L; unfold ballotLiftIndH; rw [Finset.sum_comm]
    simp [Finset.sum_const]
  have hsum_V : ∑ v ∈ V, M_v v = M_tot := by
    dsimp [M_tot]
    rw [hM_sum 1 1 (m + n)]
    have hV_sum : ∑ v ∈ V, M_v v =
        ∑ v ∈ V, ((Finset.univ.filter (ballotValidH (3 ^ onesFin m v) (2 ^ m) n)).card : ℝ) :=
      Finset.sum_congr rfl fun v _ => hM_sum _ _ _
    rw [hV_sum, ← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => concatFinWord m n p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ballotValidH_concat_iff m n p.1 p.2).mpr ⟨hp.1.2, hp.2.2⟩⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := by
        ext i; have := congrArg (fun f => f ⟨i.val, by omega⟩) heq
        dsimp [concatFinWord] at this; simpa [i.isLt] using this
      have h2 : p₁.2 = p₂.2 := by
        ext j; have := congrArg (fun f => f ⟨m + j.val, by omega⟩) heq
        have hnot : ¬ (m + j.val < m) := by omega
        dsimp [concatFinWord] at this; simpa [hnot] using this
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro w hw
      rw [Finset.mem_filter] at hw
      let v : Fin m → Bool := fun i => w ⟨i.val, by omega⟩
      let u : Fin n → Bool := fun j => w ⟨m + j.val, by omega⟩
      have hwu : concatFinWord m n v u = w := by
        ext i; dsimp [concatFinWord, v, u]; split_ifs with h
        · rfl
        · congr 1; ext; simp; omega
      rw [← hwu] at hw
      have hvu := (ballotValidH_concat_iff m n v u).mp hw.2
      exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.2⟩⟩, hwu⟩
  have hM_v_nn : ∀ v, 0 ≤ M_v v := fun v => Finset.sum_nonneg fun x _ => ballotLiftIndH_nonneg _ _ _ x
  have hp_sum : ∑ v ∈ V, p_v v = 1 := by
    dsimp [p_v]; rw [← Finset.sum_div, hsum_V, div_self hpos.ne']
  have hp_nn : ∀ v ∈ V, 0 ≤ p_v v := fun v _ => div_nonneg (hM_v_nn v) hpos.le
  have hμ_prob : ∀ v ∈ V, IsProbWeight (m + n) (μ_v v) := by
    intro v _
    by_cases hmv : M_v v = 0
    · refine ⟨fun y => by dsimp only [μ_v]; simp only [hmv, ↓reduceIte]; positivity, ?_⟩
      have hfun : (fun y : ZMod (2 ^ (m + n)) => μ_v v y) = fun _ => 1 / (2 ^ (m + n) : ℝ) :=
        funext fun y => by dsimp only [μ_v]; simp only [hmv, ↓reduceIte]
      simp_rw [hfun, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have h2mn : (0 : ℝ) < (2 ^ (m + n) : ℝ) := by positivity
      push_cast; field_simp [h2mn.ne']
    · have hmv_pos : 0 < M_v v := lt_of_le_of_ne (hM_v_nn v) (Ne.symm hmv)
      have hprob_sub := ballotProbH_isProbWeight hmv_pos
      refine ⟨fun y => ?_, ?_⟩
      · dsimp only [μ_v]; simp only [hmv, ↓reduceIte]
        exact Finset.sum_nonneg fun x _ => hprob_sub.1 x
      · have hterm : ∀ y : ZMod (2 ^ (m + n)), μ_v v y =
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
              ballotProbH (3 ^ onesFin m v) (2 ^ m) n x := fun y => by
          dsimp only [μ_v]; simp only [hmv, ↓reduceIte]
        simp_rw [hterm]
        rw [← Finset.sum_biUnion]
        · have huniv : Finset.univ.biUnion (fun y : ZMod (2 ^ (m + n)) =>
              Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y)) = Finset.univ := by
            ext x; simp
          rw [huniv, hprob_sub.2]
        · intro y₁ _ y₂ _ hne; exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
  refine ⟨hp_sum, hp_nn, hμ_prob, fun y => ?_⟩
  have hpoint : ballotLiftIndH 1 1 (m + n) y =
      ∑ v ∈ V, ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
        ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x := by
    rw [h_word_count]
    have hrhs_nat : (∑ v ∈ V, ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
        ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x) =
        ((Finset.univ.filter (fun w : Fin (m + n) → Bool =>
          ballotValidH 1 1 (m + n) w ∧ wordLift (m + n) (extendWord (m + n) w) = y)).card : ℝ) := by
      have hinner : ∀ v ∈ V,
          (∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
            ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x) =
          ((Finset.univ.filter (fun u : Fin n → Bool =>
            ballotValidH (3 ^ onesFin m v) (2 ^ m) n u ∧
              prefixLift m n v (wordLift n (extendWord n u)) = y)).card : ℝ) := by
        intro v _
        simp_rw [h_word_count]
        rw [← Nat.cast_sum]
        congr 1
        rw [← Finset.card_biUnion]
        · congr 2; ext u; simp [Finset.mem_biUnion, Finset.mem_filter]; tauto
        · intro x₁ _ x₂ _ hne; exact Finset.disjoint_filter.mpr fun u _ h1 h2 => hne (h1.2.symm.trans h2.2)
      rw [Finset.sum_congr rfl hinner, ← Nat.cast_sum, ← Finset.card_sigma]
      congr 1
      refine Finset.card_bij (fun p _ => concatFinWord m n p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ballotValidH_concat_iff m n p.1 p.2).mpr ⟨hp.1.2, hp.2.2.1⟩, ?_⟩
        rw [wordLift_concatFinWord]; exact hp.2.2.2
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := by
          ext i; have := congrArg (fun f => f ⟨i.val, by omega⟩) heq
          dsimp [concatFinWord] at this; simpa [i.isLt] using this
        have h2 : p₁.2 = p₂.2 := by
          ext j; have := congrArg (fun f => f ⟨m + j.val, by omega⟩) heq
          have hnot : ¬ (m + j.val < m) := by omega
          dsimp [concatFinWord] at this; simpa [hnot] using this
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro w hw
        rw [Finset.mem_filter] at hw
        let v : Fin m → Bool := fun i => w ⟨i.val, by omega⟩
        let u : Fin n → Bool := fun j => w ⟨m + j.val, by omega⟩
        have hwu : concatFinWord m n v u = w := by
          ext i; dsimp [concatFinWord, v, u]; split_ifs with h
          · rfl
          · congr 1; ext; simp; omega
        rw [← hwu] at hw
        have hvu := (ballotValidH_concat_iff m n v u).mp hw.2.1
        refine ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.2, ?_⟩⟩, hwu⟩
        rw [← wordLift_concatFinWord]; exact hw.2.2
    exact hrhs_nat.symm
  unfold ballotProbH
  change ballotLiftIndH 1 1 (m + n) y / M_tot = ∑ v ∈ V, p_v v * μ_v v y
  rw [hpoint, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hmv : M_v v = 0
  · have hall0 : ∀ x : ZMod (2 ^ n), ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x = 0 := fun x =>
      Finset.sum_eq_zero_iff_of_nonneg (fun z _ => ballotLiftIndH_nonneg _ _ _ z) |>.mp hmv x (Finset.mem_univ x)
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
        ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x) = 0 :=
      Finset.sum_eq_zero fun x _ => hall0 x
    dsimp only [p_v, μ_v]; simp only [hmv, zero_div, ↓reduceIte, zero_mul, hzero]
  · dsimp only [p_v, μ_v]; simp only [hmv, ↓reduceIte, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold ballotProbH
    by_cases hmtot : M_tot = 0
    · simp [hmtot]
    · dsimp only [M_v] at hmv
      field_simp [hmv, hmtot]; rfl

lemma prefixLift_realCell_mod_three_pow (m n : ℕ) (v : Fin m → Bool) (x : ZMod (2 ^ n))
    (hnowrap : prefixCarry m v ≤ 2 ^ m * x.val) :
    (2 ^ (m + n) * realCell (onesFin m v) (m + n) (prefixLift m n v x) + 2 ^ m * x.val) % 3 ^ onesFin m v =
      prefixCarry m v % 3 ^ onesFin m v := by
  let a := onesFin m v
  let L := m + n
  let y := prefixLift m n v x
  have heq : (3 : ZMod (2 ^ L)) ^ a * y =
      ((2 ^ m * x.val : ℕ) : ZMod (2 ^ L)) - (prefixCarry m v : ZMod (2 ^ L)) := by
    dsimp only [y]; unfold prefixLift
    rw [← mul_assoc, inv3_pow_cancel, one_mul]
  have hcongr : (3 : ZMod (2 ^ L)) ^ a * y = ((2 ^ m * x.val - prefixCarry m v : ℕ) : ZMod (2 ^ L)) := by
    rw [heq, Nat.cast_sub hnowrap]
  have hdiff_lt : 2 ^ m * x.val - prefixCarry m v < 2 ^ L := by
    have h1 : 2 ^ m * x.val < 2 ^ L := by
      dsimp [L]; rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left x.val_lt (pow_pos (by decide : 0 < 2) m)
    omega
  have hmod_eq : (3 ^ a * y.val) % 2 ^ L = 2 ^ m * x.val - prefixCarry m v := by
    have hcast : ((3 ^ a * y.val : ℕ) : ZMod (2 ^ L)) =
        ((2 ^ m * x.val - prefixCarry m v : ℕ) : ZMod (2 ^ L)) := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hcongr
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiff_lt] at hv
    exact hv
  have hdiv := Nat.div_add_mod (3 ^ a * y.val) (2 ^ L)
  change 2 ^ L * realCell a L y + (3 ^ a * y.val) % 2 ^ L = 3 ^ a * y.val at hdiv
  rw [hmod_eq] at hdiv
  have hnat : 2 ^ L * realCell a L y + 2 ^ m * x.val = 3 ^ a * y.val + prefixCarry m v := by omega
  have hmod3 := congrArg (· % 3 ^ a) hnat
  simpa [Nat.mul_add_mod] using hmod3

end CollatzAnalytic.PrependingPrefixMixtureCore

/- APAF Bioinformatics | PrependingPrefixMixtureCore.lean | Approved | 2026-12-10 -/