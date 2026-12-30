/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CoupledDispersionAndBalancedG2Base
import CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base

/-!
# Coprime-Slice `gcd(S, m) = 1` Rotation-Minimum & Eliahou Bounds (`SB #748` File 2)

Standalone pure-Mathlib, zero-axiom formalisation of `W95-B1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W95-B1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W95-CAVEAT-4`:

1. **Automatic primitivity & distinct rotation carries (`W95-B1a`(i)):**
   On any coprime slice `Nat.Coprime w.length (blockOnes w)` (`w.length ≥ 1`), `w` is
   automatically primitive (`IsPrimitiveWord w`) and all `S` cyclic rotations yield pairwise
   distinct carries `blockCarry (wordRot w i)` (reusing `SB #745` / `SB #742` injectivity).
2. **Exact rotation-shift identity & boundary bit forcing (`W95-B1a`(ii)):**
   `2^j C(rot^j w) - 3^t C(w) = D C(A_j)` for `A_j = w.take j`. Any rotation-minimal word
   with `D > 0` and `m ≥ 1` satisfies `w_0 = 1`, and if `D < C(w)` then `w_{S-1} = 0`.
3. **Dual-end `(2, 3)`-adic peeling (`W95-B1a`(iii)):**
   `2^{u_0} ∣ x_0 + c`, `3^{u_last} ∣ 2^{r_last} x_0 + c`, `3 ∤ x_0`, and `c = 1` mod-6 law.
4. **Universal cyclic sum identity & mod-`D` invariance (`W95-B1a`(iv)):**
   With zero cycle hypothesis, `∑_{w_j=0} C(rot^j w) - ∑_{w_j=1} C(rot^j w) = m * D`,
   and `D ∣ C(w) ↔ D ∣ C(rot^j w)`.
5. **Reconciled `k ≥ 2` `C_min_rot = 3^m - 2^{m-1}` & Eliahou (`W95-B1a`(v), `W95-CAVEAT-4`):**
   Every word with `HasZeroOneStep w` (`k ≥ 2`) obeys `3^m - 2^{m-1} ≤ blockCarry w`,
   contrasted against `k = 1` `3x + 5@19` (`C = 19 < 23`) and `k = 2` `3x + 5@23` (`C = 23`),
   plus pure-integer Eliahou inequalities for `c > 0` and `c < 0`, and `(10, 6)` `gcd = 2`.
-/

namespace CollatzAnalytic.CoprimeRotMinAndEliahouBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.CoupledDispersionAndBalancedG2Base
open CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base

/-! ## 1. Rotation, Primitivity & Prefix Helpers -/

/-- Predicate that `w` is a rotation-minimum carry representative. -/
def IsRotMinWord (w : List Bool) : Prop :=
  ∀ j < w.length, blockCarry w ≤ blockCarry (wordRot w j)

/-- Predicate that `w` contains an adjacent `01` transition (`k ≥ 2` blocks when `w_0 = 1`). -/
def HasZeroOneStep : List Bool → Prop
  | false :: true :: _ => True
  | _ :: bs => HasZeroOneStep bs
  | [] => False

/-- Exact `k ≥ 2` rotation-minimum carry floor `C_min_rot(m) = 3^m - 2^{m - 1}`. -/
def cMinRotCarry (m : ℕ) : ℤ := (3 : ℤ) ^ m - (2 : ℤ) ^ (m - 1)

private lemma cr_len_rot (w : List Bool) (hw : 1 ≤ w.length) (j : ℕ) :
    (wordRot w j).length = w.length := by
  have := Nat.mod_lt j hw; unfold wordRot
  simp only [List.length_append, List.length_drop, List.length_take]; omega

private lemma cr_ones_rot (w : List Bool) (j : ℕ) :
    blockOnes (wordRot w j) = blockOnes w := by
  unfold wordRot; rw [blockOnes_append]
  have h := blockOnes_append (w.take (j % w.length)) (w.drop (j % w.length))
  rw [List.take_append_drop] at h; omega

private lemma cr_denom_rot (w : List Bool) (hw : 1 ≤ w.length) (j : ℕ) :
    blockDenom (wordRot w j) = blockDenom w := by
  unfold blockDenom; rw [cr_len_rot w hw j, cr_ones_rot]

private lemma cr_getD_rot (w : List Bool) (hw : 1 ≤ w.length) (r i : ℕ) :
    (wordRot w r).getD i false = if i < w.length then w.getD ((i + r) % w.length) false else false := by
  by_cases hi : i < w.length
  · simp only [hi, ↓reduceIte]; unfold wordRot
    set s := r % w.length; have hs := Nat.mod_lt r hw
    by_cases hc : i < w.length - s
    · have hm : (i + r) % w.length = s + i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi, add_comm, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getD, List.getElem?_append_left (by rw [List.length_drop]; omega :
        i < (w.drop s).length), List.getElem?_drop, hm]
    · have hm : (i + r) % w.length = i - (w.length - s) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi,
          show i + s = (i - (w.length - s)) + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsub : i - (w.length - s) < s := by omega
      simp only [List.getD, List.getElem?_append_right (by rw [List.length_drop]; omega :
        (w.drop s).length ≤ i), List.length_drop, List.getElem?_take_of_lt hsub, hm]
  · simp only [hi, ↓reduceIte, List.getD, Option.getD_none]
    have hnone : (wordRot w r)[i]? = none :=
      List.getElem?_eq_none (by rw [cr_len_rot w hw r]; omega)
    rw [hnone]; rfl

private lemma cr_ones_mul_of_period {w : List Bool} {d : ℕ}
    (hd1 : 1 ≤ d) (hdd : d ∣ w.length)
    (hper : ∀ i : ℕ, bitAt w i = bitAt w (i + d)) :
    blockOnes w = (w.length / d) * blockOnes (w.take d) := by
  obtain ⟨k, hk⟩ := hdd
  have hstep : ∀ q : ℕ, q ≤ k → blockOnes (w.take (q * d)) = q * blockOnes (w.take d) := by
    intro q; induction q with
    | zero => intro _; simp [blockOnes]
    | succ q ih =>
        intro hq
        have hlen_le : q * d + d ≤ w.length := by rw [hk]; nlinarith
        have hseg : (w.drop (q * d)).take d = w.take d := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop]; omega
          · intro i hi1 hi2
            have hi_lt : i < d := by
              simp only [List.length_take] at hi2; exact lt_of_lt_of_le hi2 (min_le_left _ _)
            have hp : ∀ m : ℕ, bitAt w i = bitAt w (i + m * d) := fun m => by
              induction m with
              | zero => simp
              | succ m ihm =>
                  rw [ihm, show i + (m + 1) * d = (i + m * d) + d by ring, ← hper]
            have hbi : bitAt w (q * d + i) = bitAt w i := by
              have := (hp q).symm; rwa [add_comm i (q * d)] at this
            simp only [bitAt, Nat.mod_eq_of_lt (by omega : q * d + i < w.length),
              Nat.mod_eq_of_lt (by omega : i < w.length), List.getD,
              List.getElem?_eq_getElem (by omega : q * d + i < w.length),
              List.getElem?_eq_getElem (by omega : i < w.length), Option.getD_some] at hbi
            simpa only [List.getElem_take, List.getElem_drop] using hbi
        have hsplit : w.take ((q + 1) * d) = w.take (q * d) ++ (w.drop (q * d)).take d := by
          rw [show (q + 1) * d = q * d + d by ring, List.take_add]
        rw [hsplit, blockOnes_append, hseg, ih (by omega)]; ring
  have hk_eq : w.length / d = k := by
    rw [hk, Nat.mul_comm, Nat.mul_div_cancel _ (by omega : 0 < d)]
  have hwt : w.take (k * d) = w := by rw [Nat.mul_comm k d, ← hk, List.take_length]
  rw [hk_eq, ← hstep k le_rfl, hwt]

private lemma cr_three_pow_odd (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega

/-! ## 2. Automatic Primitivity & Distinct Rotation Carries (`W95-B1a`(i)) -/

/-- **`W95-B1a`(i): Automatic primitivity and pairwise-distinct rotation carries on any
coprime slice `gcd(S, m) = 1`.** -/
theorem coprime_word_primitive_and_rot_carries_distinct
    {w : List Bool} (hw : 1 ≤ w.length) (hcop : Nat.Coprime w.length (blockOnes w)) :
    IsPrimitiveWord w ∧
    (∀ i j : ℕ, i < j → j < w.length →
      blockCarry (wordRot w i) ≠ blockCarry (wordRot w j)) ∧
    (∀ j : ℕ, 0 < j → j < w.length → blockCarry (wordRot w j) ≠ blockCarry w) := by
  have hprim : IsPrimitiveWord w := by
    refine ⟨hw, fun d hd1 hdlt hdd => ?_⟩
    by_contra hper; push Not at hper
    have hmul := cr_ones_mul_of_period hd1 hdd hper
    have hq_eq1 : w.length / d = 1 :=
      Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ⟨d, (Nat.div_mul_cancel hdd).symm⟩ ⟨_, hmul⟩)
    have := Nat.div_mul_cancel hdd; rw [hq_eq1, one_mul] at this; omega
  have hdist := composite_primitive_rotation_fixed_points_distinct (c := 1) (by decide) hprim
  have hneq : ∀ {a b : List Bool}, a.length = w.length → blockOnes a = blockOnes w →
      b.length = w.length → blockOnes b = blockOnes w →
      blockFixedPtQ 1 a ≠ blockFixedPtQ 1 b → blockCarry a ≠ blockCarry b :=
    fun hla hoa hlb hob hfp hc => hfp (by unfold blockFixedPtQ blockDenom; rw [hla, hoa, hlb, hob, hc])
  refine ⟨hprim,
    fun i j hij hjlt => hneq (cr_len_rot w hw i) (cr_ones_rot w i)
      (cr_len_rot w hw j) (cr_ones_rot w j) (hdist.2 i j hij hjlt),
    fun j hj0 hjlt => hneq (cr_len_rot w hw j) (cr_ones_rot w j) rfl rfl (hdist.1 j hj0 hjlt)⟩

/-! ## 3. Rotation-Shift Identity & Boundary Bit Forcing (`W95-B1a`(ii)) -/

/-- **`W95-B1a`(ii): Exact rotation-shift identity `2^j C(rot^j w) - 3^t C(w) = D C(A_j)`,
forcing `w_0 = 1` and `w_{S-1} = 0` for any rotation-minimum word (`D > 0, D < C(w)`).** -/
theorem wordRot_shift_identity_and_rotMin_ends
    {w : List Bool} (hw : 1 ≤ w.length) :
    (∀ j : ℕ, j < w.length →
      let Aj := w.take j
      let t := blockOnes Aj
      (2 : ℤ) ^ j * blockCarry (wordRot w j) - (3 : ℤ) ^ t * blockCarry w =
        blockDenom w * blockCarry Aj ∧
      (blockCarry w ≤ blockCarry (wordRot w j) ↔
        ((2 : ℤ) ^ j - (3 : ℤ) ^ t) * blockCarry w ≤ blockDenom w * blockCarry Aj)) ∧
    (0 < blockDenom w → 1 ≤ blockOnes w → IsRotMinWord w →
      w.head? = some true ∧ (blockDenom w < blockCarry w → w.getLast? = some false)) := by
  have hshift : ∀ j : ℕ, j < w.length →
      (2 : ℤ) ^ j * blockCarry (wordRot w j) -
        (3 : ℤ) ^ blockOnes (w.take j) * blockCarry w =
        blockDenom w * blockCarry (w.take j) ∧
      (blockCarry w ≤ blockCarry (wordRot w j) ↔
        ((2 : ℤ) ^ j - (3 : ℤ) ^ blockOnes (w.take j)) * blockCarry w ≤
          blockDenom w * blockCarry (w.take j)) := fun j hj => by
    have hrot : wordRot w j = w.drop j ++ w.take j := by unfold wordRot; rw [Nat.mod_eq_of_lt hj]
    have hdisp := cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem.1
      (w.take j) (w.drop j)
    rw [List.take_append_drop, ← hrot, show (w.take j).length = j by simp [Nat.min_eq_left hj.le]] at hdisp
    have h2p : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
    exact ⟨hdisp, ⟨fun h => by linarith [mul_le_mul_of_nonneg_left h h2p.le],
      fun h => le_of_mul_le_mul_left (by linarith) h2p⟩⟩
  refine ⟨hshift, fun hD hm hmin => ?_⟩
  have hcw_pos : 1 ≤ blockCarry w := blockCarry_pos_of_ones_pos hm
  refine ⟨?_, fun hgt => ?_⟩
  · cases h : w with
    | nil => simp [h] at hw
    | cons b bs =>
        cases b with
        | true => simp
        | false =>
            have h1_lt : 1 < w.length := by
              rw [h]; cases bs with
              | nil => simp [h, blockOnes] at hm
              | cons _ _ => simp
            have h1 := (hshift 1 h1_lt).2.mp (hmin 1 h1_lt)
            have hA1 : w.take 1 = [false] := by simp [h]
            rw [hA1] at h1
            simp only [blockOnes, blockCarry, Bool.false_eq_true, ↓reduceIte, pow_one,
              pow_zero, add_zero, mul_zero] at h1
            linarith
  · have hne := List.ne_nil_of_length_pos hw
    rw [List.getLast?_eq_some_getLast hne]
    cases hb : w.getLast hne with
    | false => rfl
    | true =>
        exfalso
        set B := w.take (w.length - 1)
        have hBlen : B.length = w.length - 1 := by simp [B]
        have hsplit : w = B ++ [true] := by
          have := List.dropLast_append_getLast hne
          rw [List.dropLast_eq_take, hb] at this; exact this.symm
        have hS1_lt : w.length - 1 < w.length := by omega
        have hrot_last : wordRot w (w.length - 1) = true :: B := by
          unfold wordRot; rw [Nat.mod_eq_of_lt hS1_lt]
          have hdrop : w.drop (w.length - 1) = [true] := by
            rw [hsplit, show (B ++ [true]).length - 1 = B.length by simp, List.drop_left' rfl]
          rw [hdrop]; rfl
        have hle := hmin _ hS1_lt; rw [hrot_last] at hle
        have hBones : blockOnes B = blockOnes w - 1 := by
          have := congrArg blockOnes hsplit; rw [blockOnes_append] at this
          simp only [blockOnes, ↓reduceIte, add_zero] at this; omega
        have hcw_eq : blockCarry w = 3 * blockCarry B + (2 : ℤ) ^ (w.length - 1) := by
          have hca : ∀ (P Q : List Bool), blockCarry (P ++ Q) =
              (2 : ℤ) ^ P.length * blockCarry Q + (3 : ℤ) ^ blockOnes Q * blockCarry P :=
            fun P Q => by
              induction P with
              | nil => simp [blockCarry, blockOnes]
              | cons b bs ih =>
                  simp only [List.cons_append, List.length_cons, pow_succ', blockCarry, blockOnes, ih]
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]; ring
                  · have ho : blockOnes (bs ++ Q) = blockOnes bs + blockOnes Q := blockOnes_append bs Q
                    simp only [↓reduceIte, ho,
                      show 1 + (blockOnes bs + blockOnes Q) = (blockOnes bs + blockOnes Q) + 1 by omega,
                      pow_succ']; ring
          conv_lhs => rw [hsplit]
          rw [hca B [true], hBlen]
          simp only [blockOnes, blockCarry, ↓reduceIte, add_zero, mul_zero, pow_one, pow_zero]
          ring
        have hrot_eq : blockCarry (true :: B) = 2 * blockCarry B + (3 : ℤ) ^ (blockOnes w - 1) := by
          change 2 * blockCarry B + (3 : ℤ) ^ blockOnes B = _; rw [hBones]
        have hD_eq : blockDenom w = 2 * (2 : ℤ) ^ (w.length - 1) - 3 * (3 : ℤ) ^ (blockOnes w - 1) := by
          unfold blockDenom
          conv_lhs => rw [show w.length = (w.length - 1) + 1 by omega,
            show blockOnes w = (blockOnes w - 1) + 1 by omega, pow_succ', pow_succ']
        linarith [hgt, hle, hcw_eq, hrot_eq, hD_eq,
          show (0 : ℤ) < (2 : ℤ) ^ (w.length - 1) by positivity,
          show (0 : ℤ) < (3 : ℤ) ^ (blockOnes w - 1) by positivity]

/-! ## 4. Dual-End `(2, 3)`-Adic Peeling (`W95-B1a`(iii)) -/

/-- **`W95-B1a`(iii): Dual-end `(2, 3)`-adic peeling and `c = 1` mod-6 valley residue law.** -/
theorem coprime_dual_end_peeling
    {u0 uLast rLast x0 xMid q0 qLast c : ℕ}
    (hc3 : ¬ 3 ∣ c) (_hu0 : 1 ≤ u0) (huLast : 1 ≤ uLast) (_hrLast : 1 ≤ rLast)
    (hx0_odd : x0 % 2 = 1)
    (hhead : x0 + c = 2 ^ u0 * q0)
    (_htail_1 : xMid + c = 2 ^ uLast * qLast)
    (htail_0 : 2 ^ rLast * x0 + c = 3 ^ uLast * qLast) :
    2 ^ u0 ∣ x0 + c ∧ 3 ^ uLast ∣ 2 ^ rLast * x0 + c ∧ ¬ 3 ∣ x0 ∧
    (c = 1 → (Even rLast → x0 % 6 = 5) ∧ (Odd rLast → x0 % 6 = 1)) := by
  refine ⟨⟨q0, hhead⟩, ⟨qLast, htail_0⟩,
    fun h3 => hc3 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h3 _)).mp
      (by rw [htail_0]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)),
    fun hc1 => by
      subst hc1
      have h3m : (2 ^ rLast * x0 + 1) % 3 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (by rw [htail_0]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
      have hm2 : ∀ r : ℕ, 2 ^ r % 3 = if Even r then 1 else 2 := fun r => by
        induction r with
        | zero => simp
        | succ r ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            by_cases h : Even r
            · have hne : ¬ Even (r + 1) := by rcases h with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
              simp [h, hne]
            · have hev : Even (r + 1) := by
                rcases Nat.even_or_odd r with he | ⟨t, rfl⟩
                · exact absurd he h
                · exact ⟨t + 1, by ring⟩
              simp [h, hev]
      rw [Nat.add_mod, Nat.mul_mod, hm2 rLast] at h3m
      refine ⟨fun hev => by simp only [hev, ↓reduceIte] at h3m; omega,
        fun hod => by
          have hne : ¬ Even rLast := by rcases hod with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
          simp only [hne, ↓reduceIte] at h3m; omega⟩⟩

/-! ## 5. Universal Cyclic Sum Identity & Mod-`D` Invariance (`W95-B1a`(iv)) -/

/-- **`W95-B1a`(iv): Universal cyclic sum identity (zero cycle hypothesis) and mod-`D`
invariance across all cyclic rotations.** -/
theorem wordRot_cyclic_sum_and_mod_denom_invariance
    {w : List Bool} (hw : 1 ≤ w.length) :
    (∑ j ∈ Finset.range w.length,
        if w.getD j false = false then blockCarry (wordRot w j) else 0) -
      (∑ j ∈ Finset.range w.length,
        if w.getD j false = true then blockCarry (wordRot w j) else 0) =
      (blockOnes w : ℤ) * blockDenom w ∧
    (∀ j : ℕ, j < w.length →
      1 ≤ blockOnes w →
      (blockDenom w ∣ blockCarry w ↔ blockDenom w ∣ blockCarry (wordRot w j))) := by
  have hstep : ∀ j < w.length,
      2 * blockCarry (wordRot w ((j + 1) % w.length)) - blockCarry (wordRot w j) =
        if w.getD j false = true then 2 * blockCarry (wordRot w j) + blockDenom w else 0 :=
    fun j hj => by
      have hlen_j := cr_len_rot w hw j
      have hcomp : wordRot (wordRot w j) 1 = wordRot w ((j + 1) % w.length) := by
        apply List.ext_getElem
        · rw [cr_len_rot _ (hlen_j ▸ hw), hlen_j, cr_len_rot w hw]
        · intro k hk1 hk2
          have hl1 : k < w.length := by rw [cr_len_rot _ (hlen_j ▸ hw), hlen_j] at hk1; exact hk1
          have hg1 := cr_getD_rot (wordRot w j) (hlen_j ▸ hw) 1 k
          have hg2 := cr_getD_rot w hw j ((k + 1) % w.length)
          have hg3 := cr_getD_rot w hw ((j + 1) % w.length) k
          simp only [hlen_j, hl1, ↓reduceIte, Nat.mod_lt _ hw] at hg1 hg2 hg3
          have hmeq : ((k + 1) % w.length + j) % w.length = (k + (j + 1) % w.length) % w.length := by
            rw [Nat.add_mod ((k + 1) % w.length), Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod k ((j + 1) % w.length), Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          simp only [List.getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
            Option.getD_some] at hg1 hg3
          rw [hg1]
          have hg2' : (wordRot w j)[(k + 1) % w.length]?.getD false =
              w.getD (((k + 1) % w.length + j) % w.length) false := hg2
          have hg3' : w.getD ((k + (j + 1) % w.length) % w.length) false =
              (wordRot w ((j + 1) % w.length))[k] := hg3.symm
          rw [hg2', hmeq, hg3']
      have htake1 : (wordRot w j).take 1 = [w.getD j false] := by
        have hlen1 : 1 ≤ (wordRot w j).length := hlen_j ▸ hw
        have ht : (wordRot w j).take 1 = [(wordRot w j).getD 0 false] := by
          cases hr : wordRot w j with
          | nil => simp [hr] at hlen1
          | cons b bs => simp
        rw [ht, cr_getD_rot w hw j 0]
        simp only [show 0 < w.length by omega, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hj]
      have hrot1 : (wordRot w j).drop 1 ++ (wordRot w j).take 1 = wordRot (wordRot w j) 1 := by
        by_cases h1 : 1 < (wordRot w j).length
        · change (wordRot w j).drop 1 ++ (wordRot w j).take 1 =
            (wordRot w j).drop (1 % (wordRot w j).length) ++
              (wordRot w j).take (1 % (wordRot w j).length)
          rw [Nat.mod_eq_of_lt h1]
        · have he1 : (wordRot w j).length = 1 := by omega
          change (wordRot w j).drop 1 ++ (wordRot w j).take 1 =
            (wordRot w j).drop (1 % (wordRot w j).length) ++
              (wordRot w j).take (1 % (wordRot w j).length)
          rw [he1, Nat.mod_one, List.drop_zero, List.take_zero, List.append_nil,
            List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
      have hdisp := cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem.1
        ((wordRot w j).take 1) ((wordRot w j).drop 1)
      rw [List.take_append_drop, hrot1, hcomp, cr_denom_rot w hw j, htake1] at hdisp
      cases hb : w.getD j false
      · rw [hb] at hdisp
        simp only [List.length_singleton, pow_one, blockOnes, blockCarry,
          Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, pow_zero, one_mul, mul_zero] at hdisp ⊢
        linarith
      · rw [hb] at hdisp
        simp only [List.length_singleton, pow_one, blockOnes, blockCarry,
          ↓reduceIte, add_zero, mul_zero, zero_add, pow_zero, mul_one] at hdisp ⊢
        linarith
  have hsum_rot :
      ∑ j ∈ Finset.range w.length, blockCarry (wordRot w ((j + 1) % w.length)) =
      ∑ j ∈ Finset.range w.length, blockCarry (wordRot w j) :=
    Finset.sum_bij (fun j _ => (j + 1) % w.length)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hw))
      (fun j1 h1 j2 h2 heq => by
        have h1' := Finset.mem_range.mp h1; have h2' := Finset.mem_range.mp h2
        by_cases e1 : j1 + 1 = w.length <;> by_cases e2 : j2 + 1 = w.length
        · omega
        · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega)
      (fun b hb => by
        have hb' := Finset.mem_range.mp hb
        by_cases h0 : b = 0
        · exact ⟨w.length - 1, Finset.mem_range.mpr (by omega),
            by rw [Nat.sub_add_cancel hw, Nat.mod_self, h0]⟩
        · exact ⟨b - 1, Finset.mem_range.mpr (by omega),
            by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hb']⟩)
      (fun _ _ => rfl)
  have hcount : ∀ l : List Bool,
      (∑ j ∈ Finset.range l.length, if l.getD j false = true then (1 : ℤ) else 0) = (blockOnes l : ℤ) :=
    fun l => by induction l with
    | nil => simp [blockOnes]
    | cons b bs ih =>
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, blockOnes]; rw [ih]
        cases b <;> simp [add_comm]
  have hsum_eq :
      ∑ j ∈ Finset.range w.length, blockCarry (wordRot w j) =
      2 * (∑ j ∈ Finset.range w.length, if w.getD j false = true then blockCarry (wordRot w j) else 0) +
      (blockOnes w : ℤ) * blockDenom w := by
    have hL : ∑ j ∈ Finset.range w.length,
        (2 * blockCarry (wordRot w ((j + 1) % w.length)) - blockCarry (wordRot w j)) =
        ∑ j ∈ Finset.range w.length, blockCarry (wordRot w j) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_rot]; ring
    have hR : ∑ j ∈ Finset.range w.length,
        (if w.getD j false = true then 2 * blockCarry (wordRot w j) + blockDenom w else 0) =
        2 * (∑ j ∈ Finset.range w.length, if w.getD j false = true then blockCarry (wordRot w j) else 0) +
        (blockOnes w : ℤ) * blockDenom w := by
      have hsp : ∀ j : ℕ,
          (if w.getD j false = true then 2 * blockCarry (wordRot w j) + blockDenom w else 0) =
          2 * (if w.getD j false = true then blockCarry (wordRot w j) else 0) +
          (if w.getD j false = true then (1 : ℤ) else 0) * blockDenom w := fun j => by
        cases w.getD j false <;> simp
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcount w]
    rw [← hL, ← hR]; exact Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mp hj)
  have hsplit : ∑ j ∈ Finset.range w.length, blockCarry (wordRot w j) =
      (∑ j ∈ Finset.range w.length, if w.getD j false = false then blockCarry (wordRot w j) else 0) +
      (∑ j ∈ Finset.range w.length, if w.getD j false = true then blockCarry (wordRot w j) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by cases w.getD j false <;> simp
  refine ⟨by linarith [hsum_eq, hsplit], fun j hj hm1 => ?_⟩
  have hsh := (wordRot_shift_identity_and_rotMin_ends hw).1 j hj
  set D := blockDenom w; set t := blockOnes (w.take j)
  have hD_odd : D % 2 = 1 := by
    have h2 : (2 : ℤ) ^ w.length % 2 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length ≠ 0)
      rw [hk, pow_succ']; omega
    have := cr_three_pow_odd (blockOnes w); dsimp [D, blockDenom]; omega
  have hD_nd3 : ¬ (3 : ℤ) ∣ D := fun h3 => by
    have h3_dvd2 : (3 : ℤ) ∣ (2 : ℤ) ^ w.length := by
      simpa [D, blockDenom] using dvd_add h3 (dvd_pow_self 3 (by omega : blockOnes w ≠ 0))
    have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow
      (by simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h3_dvd2))
    omega
  have hcop2 : IsCoprime ((2 : ℤ) ^ j) D :=
    ((Int.isCoprime_iff_nat_coprime (a := (2 : ℤ)) (b := D)).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        have h2 : (2 : ℤ) ∣ D := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
        omega)).pow_left
  have hcop3 : IsCoprime ((3 : ℤ) ^ t) D :=
    ((Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := D)).mpr
      ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr fun h =>
        hD_nd3 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))).pow_left
  exact ⟨fun hd => hcop2.symm.dvd_of_dvd_mul_left
      (by rw [show (2 : ℤ) ^ j * blockCarry (wordRot w j) =
            (3 : ℤ) ^ t * blockCarry w + D * blockCarry (w.take j) by linarith [hsh.1]]
          exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right D _)),
    fun hd => hcop3.symm.dvd_of_dvd_mul_left
      (by rw [show (3 : ℤ) ^ t * blockCarry w =
            (2 : ℤ) ^ j * blockCarry (wordRot w j) - D * blockCarry (w.take j) by linarith [hsh.1]]
          exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right D _))⟩

/-! ## 6. Reconciled `k ≥ 2` `C_min_rot`, Eliahou & Small Coprime Rays (`W95-B1a`(v)) -/

/-- **`W95-B1a`(v): `k ≥ 2` rotation-minimum carry floor `C(w) ≥ 3^m - 2^{m - 1}`
(reconciling `W95-CAVEAT-4`) and pure-integer Eliahou bounds for `c < 0` and `c > 0`.** -/
theorem cMinRot_ge_and_eliahou_pure_int :
    (∀ w : List Bool, 1 ≤ blockOnes w → HasZeroOneStep w →
      cMinRotCarry (blockOnes w) ≤ blockCarry w) ∧
    (∀ {S m : ℕ} {x0 c : ℤ}, 1 ≤ x0 → 1 ≤ m → c < 0 → 0 < 3 * x0 + c →
      ∀ (xs : ℕ → ℤ), (∀ i < m, x0 ≤ xs i) →
        (2 : ℤ) ^ S * (∏ i ∈ Finset.range m, xs i) = (∏ i ∈ Finset.range m, (3 * xs i + c)) →
        (3 * x0 + c) ^ m ≤ (2 : ℤ) ^ S * x0 ^ m) ∧
    (∀ {S m : ℕ} {x0 c : ℤ}, 1 ≤ x0 → 1 ≤ m → 0 < c →
      ∀ (xs : ℕ → ℤ), (∀ i < m, x0 ≤ xs i) →
        (2 : ℤ) ^ S * (∏ i ∈ Finset.range m, xs i) = (∏ i ∈ Finset.range m, (3 * xs i + c)) →
        (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + c) ^ m) := by
  have hcmin : ∀ w : List Bool, 1 ≤ blockOnes w → HasZeroOneStep w →
      cMinRotCarry (blockOnes w) ≤ blockCarry w := by
    intro w; induction w with
    | nil => intro _ h; exact absurd h id
    | cons b bs ih =>
        intro hm h01; cases b with
        | false =>
            have hm' : 1 ≤ blockOnes bs := by simpa [blockOnes] using hm
            have hlb := (blockCarry_extremal_envelope_and_sharp_witnesses.1 bs).1
            have h2m : (2 : ℤ) ^ blockOnes bs = 2 * (2 : ℤ) ^ (blockOnes bs - 1) := by
              conv_lhs => rw [show blockOnes bs = (blockOnes bs - 1) + 1 by omega, pow_succ']
            have h3m : (3 : ℤ) ^ blockOnes bs = 3 * (3 : ℤ) ^ (blockOnes bs - 1) := by
              conv_lhs => rw [show blockOnes bs = (blockOnes bs - 1) + 1 by omega, pow_succ']
            have h3ge2 : (2 : ℤ) ^ (blockOnes bs - 1) ≤ (3 : ℤ) ^ (blockOnes bs - 1) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
            have hstep_c : blockCarry (false :: bs) = 2 * blockCarry bs := by
              simp [blockCarry]
            have hstep_o : blockOnes (false :: bs) = blockOnes bs := by
              simp [blockOnes]
            rw [hstep_c, hstep_o]
            unfold cMinRotCarry at *; change (3 : ℤ) ^ blockOnes bs - (2 : ℤ) ^ blockOnes bs ≤ _ at hlb
            linarith
        | true =>
            have h01' : HasZeroOneStep bs := by
              cases bs with | nil => exact absurd h01 id | cons _ _ => exact h01
            have hm' : 1 ≤ blockOnes bs := by
              have haux : ∀ l : List Bool, HasZeroOneStep l → 1 ≤ blockOnes l := fun l => by
                induction l with
                | nil => intro h; exact absurd h id
                | cons d ds ihd =>
                    intro h; cases d with
                    | false => cases ds with
                        | nil => exact absurd h id
                        | cons e es => cases e with
                            | true => simp [blockOnes]
                            | false =>
                                have : 1 ≤ blockOnes (false :: es) := ihd h
                                simpa [blockOnes] using this
                    | true => simp [blockOnes]
              exact haux bs h01'
            have hih := ih hm' h01'
            change cMinRotCarry (1 + blockOnes bs) ≤ 2 * blockCarry bs + (3 : ℤ) ^ blockOnes bs
            unfold cMinRotCarry at hih ⊢
            rw [show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ',
              Nat.add_sub_cancel,
              show (2 : ℤ) ^ blockOnes bs = 2 * (2 : ℤ) ^ (blockOnes bs - 1) by
                conv_lhs => rw [show blockOnes bs = (blockOnes bs - 1) + 1 by omega, pow_succ']]
            linarith
  have hel_neg : ∀ {S m : ℕ} {x0 c : ℤ}, 1 ≤ x0 → 1 ≤ m → c < 0 → 0 < 3 * x0 + c →
      ∀ (xs : ℕ → ℤ), (∀ i < m, x0 ≤ xs i) →
        (2 : ℤ) ^ S * (∏ i ∈ Finset.range m, xs i) = (∏ i ∈ Finset.range m, (3 * xs i + c)) →
        (3 * x0 + c) ^ m ≤ (2 : ℤ) ^ S * x0 ^ m :=
    fun {S m x0 c} hx0 _ hc hpos xs hmin heq => by
      have hx0_pos : (0 : ℤ) < x0 := by omega
      have hprod : ∏ i ∈ Finset.range m, ((3 * x0 + c) * xs i) ≤
          ∏ i ∈ Finset.range m, (x0 * (3 * xs i + c)) := by
        have hle_p : ∀ (n : ℕ), n ≤ m →
            ∏ i ∈ Finset.range n, ((3 * x0 + c) * xs i) ≤
            ∏ i ∈ Finset.range n, (x0 * (3 * xs i + c)) := fun n => by
          induction n with
          | zero => intro _; simp
          | succ n ih =>
              intro hn; rw [Finset.prod_range_succ, Finset.prod_range_succ]
              have hnn : 0 ≤ ∏ i ∈ Finset.range n, ((3 * x0 + c) * xs i) :=
                Finset.prod_nonneg fun i hi => mul_nonneg hpos.le (by linarith [hmin i (by have := Finset.mem_range.mp hi; omega)])
              have hst : (3 * x0 + c) * xs n ≤ x0 * (3 * xs n + c) := by nlinarith [hmin n (by omega), hc]
              exact mul_le_mul (ih (by omega)) hst
                (mul_nonneg hpos.le (by linarith [hmin n (by omega)]))
                (hnn.trans (ih (by omega)))
        exact hle_p m le_rfl
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_range, ← heq] at hprod
      have hP_pos : 0 < ∏ i ∈ Finset.range m, xs i :=
        Finset.prod_pos fun i hi => by linarith [hmin i (Finset.mem_range.mp hi)]
      exact le_of_mul_le_mul_right (by linarith [hprod] :
        (3 * x0 + c) ^ m * ∏ i ∈ Finset.range m, xs i ≤
        (2 : ℤ) ^ S * x0 ^ m * ∏ i ∈ Finset.range m, xs i) hP_pos
  have hel_pos : ∀ {S m : ℕ} {x0 c : ℤ}, 1 ≤ x0 → 1 ≤ m → 0 < c →
      ∀ (xs : ℕ → ℤ), (∀ i < m, x0 ≤ xs i) →
        (2 : ℤ) ^ S * (∏ i ∈ Finset.range m, xs i) = (∏ i ∈ Finset.range m, (3 * xs i + c)) →
        (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + c) ^ m :=
    fun {S m x0 c} hx0 _ hc xs hmin heq => by
      have hx0_pos : (0 : ℤ) < x0 := by omega
      have hprod : ∏ i ∈ Finset.range m, (x0 * (3 * xs i + c)) ≤
          ∏ i ∈ Finset.range m, ((3 * x0 + c) * xs i) := by
        have hle_p : ∀ (n : ℕ), n ≤ m →
            ∏ i ∈ Finset.range n, (x0 * (3 * xs i + c)) ≤
            ∏ i ∈ Finset.range n, ((3 * x0 + c) * xs i) := fun n => by
          induction n with
          | zero => intro _; simp
          | succ n ih =>
              intro hn; rw [Finset.prod_range_succ, Finset.prod_range_succ]
              have hnn : 0 ≤ ∏ i ∈ Finset.range n, (x0 * (3 * xs i + c)) :=
                Finset.prod_nonneg fun i hi => mul_nonneg hx0_pos.le (by linarith [hmin i (by have := Finset.mem_range.mp hi; omega)])
              have hst : x0 * (3 * xs n + c) ≤ (3 * x0 + c) * xs n := by nlinarith [hmin n (by omega), hc]
              exact mul_le_mul (ih (by omega)) hst
                (mul_nonneg hx0_pos.le (by linarith [hmin n (by omega)]))
                (hnn.trans (ih (by omega)))
        exact hle_p m le_rfl
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_range, ← heq] at hprod
      have hP_pos : 0 < ∏ i ∈ Finset.range m, xs i :=
        Finset.prod_pos fun i hi => by linarith [hmin i (Finset.mem_range.mp hi)]
      exact le_of_mul_le_mul_right (by linarith [hprod] :
        (2 : ℤ) ^ S * x0 ^ m * ∏ i ∈ Finset.range m, xs i ≤
        (3 * x0 + c) ^ m * ∏ i ∈ Finset.range m, xs i) hP_pos
  exact ⟨hcmin, hel_neg, hel_pos⟩

/-- **Non-vacuity, `W95-CAVEAT-4` sharpness, & small coprime ray separation (`W95-B1a`).** -/
theorem w95_b1a_nonvacuity_and_foil_witnesses :
    (cMinRotCarry 3 = 23 ∧ blockCarry [true, true, true, false, false] = 19 ∧
      blockCarry [true, true, false, true, false] = 23 ∧
      (2 : ℤ) ^ 5 - (3 : ℤ) ^ 3 = 5 ∧
      ([23, 19] : List ℤ).all (fun C => C % 5 ≠ 0) = true) ∧
    ((2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 ∧
      ([319, 287, 283, 251, 259, 227, 211] : List ℤ).all (fun C => C % 13 ≠ 0) = true) ∧
    (Nat.gcd 10 6 = 2 ∧ Nat.gcd 5 3 = 1 ∧ Nat.gcd 8 5 = 1) ∧
    (HasZeroOneStep [true, true, false, true, false] ∧ ¬ HasZeroOneStep [true, true, true, false, false]) ∧
    ((3 * 5 - 1) ^ 2 ≤ 2 ^ 3 * 5 ^ 2 ∧ 3 ^ 1 < 2 ^ 2 ∧
      (2 : ℤ) ^ 2 * 1 ^ 1 = (3 * 1 + 1) ^ 1) :=
  ⟨by decide, by decide, by decide, by simp [HasZeroOneStep], by decide⟩

end

end CollatzAnalytic.CoprimeRotMinAndEliahouBase

/- APAF Bioinformatics | CoprimeRotMinAndEliahouBase.lean | Approved | 2026-12-30 -/