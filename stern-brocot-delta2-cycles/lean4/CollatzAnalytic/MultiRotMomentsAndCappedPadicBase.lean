/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CoprimeRotMinAndEliahouBase

/-!
# Multi-Rotation Carry Moments, Capped `p`-Adic Invariance & Dual-End Peeling (`SB #749` File 1)

Standalone pure-Mathlib, zero-axiom formalisation of `W96-A1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W96-A1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W96-CAVEAT-1`:

1. **Sub-word and dual prefix-suffix elimination (`W96-A1a`(i)):**
   Writing `w = A ++ M ++ B` (`|A| = j₁`, `|M| = j₂ - j₁`, `|M|_1 = t_M`):
   `2^{j₂ - j₁} C(rot^{j₂} w) - 3^{t_M} C(rot^{j₁} w) = D C(M)`, specialising to
   `2^j C(rot^j w) - 3^t C(w) = D C(A_j)` and `2^{S - j} C(w) - 3^{m - t} C(rot^j w) = D C(B_j)`.
2. **Exact `r`-th order multi-rotation moment laws (`W96-A1a`(ii)):**
   For every `r ≥ 1` (zero cycle hypothesis):
   `(2^r - 1) ∑_{w_j=0} C(rot^j w)^r - (3^r - 2^r) ∑_{w_j=1} C(rot^j w)^r =
     ∑_{s=0}^{r-1} C(r, s) 3^s D^{r-s} ∑_{w_j=1} C(rot^j w)^s`,
   cancelling `D` on any integer `3x + c` cycle to expose explicit `c^{r - s}` powers.
3. **Exact `gcd` and capped `v_p` invariance (`W96-A1a`(iii), `W96-CAVEAT-1`):**
   `gcd(C(rot^j w), D) = gcd(C(w), D)` and hence the reconciled capped law
   `min(v_p(C(rot^j w)), v_p(D)) = min(v_p(C(w)), v_p(D))` for every odd prime `p ∣ D`
   (explicitly refuting uncapped `v_p` on both non-coprime `S = 8, D = 175` and coprime
   `S = 11, D = 1967`). Any prime `p ∤ D` dividing both `C(w)` and `C(rot^j w)` divides
   `gcd(C(A_j), C(B_j))`.
4. **Dual-end mod-`(2^j, 3^{m - t})` peeling congruences (`W96-A1a`(iv)):**
   `2^j ∣ D C(A_j) + 3^t C(w)` and `3^{m - t} ∣ D C(B_j) - 2^{S - j} C(w)`, with
   `D`-cancelled `3x + c` cycle corollaries.
-/

namespace CollatzAnalytic.MultiRotMomentsAndCappedPadicBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-! ## 1. Promoted Shared Rotation & Arithmetic Helpers -/

/-- Length invariance under cyclic word rotation. -/
lemma wordRot_len {w : List Bool} (hw : 1 ≤ w.length) (j : ℕ) :
    (wordRot w j).length = w.length := by
  have := Nat.mod_lt j hw; unfold wordRot
  simp only [List.length_append, List.length_drop, List.length_take]; omega

/-- Odd-step count invariance under cyclic word rotation. -/
lemma wordRot_ones (w : List Bool) (j : ℕ) :
    blockOnes (wordRot w j) = blockOnes w := by
  unfold wordRot; rw [blockOnes_append]
  have h := blockOnes_append (w.take (j % w.length)) (w.drop (j % w.length))
  rw [List.take_append_drop] at h; omega

/-- Denominator invariance under cyclic word rotation. -/
lemma wordRot_denom {w : List Bool} (hw : 1 ≤ w.length) (j : ℕ) :
    blockDenom (wordRot w j) = blockDenom w := by
  unfold blockDenom; rw [wordRot_len hw j, wordRot_ones]

/-- Rotation by `0` or `w.length` fixes `w`. -/
lemma wordRot_of_dvd {w : List Bool} {j : ℕ} (h : w.length ∣ j) :
    wordRot w j = w := by
  unfold wordRot; rw [Nat.mod_eq_zero_of_dvd h, List.drop_zero, List.take_zero, List.append_nil]

/-- Character-by-character access on `wordRot w r`. -/
lemma wordRot_getD {w : List Bool} (hw : 1 ≤ w.length) (r i : ℕ) :
    (wordRot w r).getD i false =
      if i < w.length then w.getD ((i + r) % w.length) false else false := by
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
      List.getElem?_eq_none (by rw [wordRot_len hw r]; omega)
    rw [hnone]; rfl

/-- Composition of one-step rotation on `wordRot w j`. -/
lemma wordRot_step_comp {w : List Bool} (hw : 1 ≤ w.length) (j : ℕ) :
    wordRot (wordRot w j) 1 = wordRot w ((j + 1) % w.length) := by
  have hlen_j := wordRot_len hw j
  apply List.ext_getElem
  · rw [wordRot_len (hlen_j ▸ hw), hlen_j, wordRot_len hw]
  · intro k hk1 hk2
    have hl1 : k < w.length := by rw [wordRot_len (hlen_j ▸ hw), hlen_j] at hk1; exact hk1
    have hg1 := wordRot_getD (hlen_j ▸ hw) 1 k
    have hg2 := wordRot_getD hw j ((k + 1) % w.length)
    have hg3 := wordRot_getD hw ((j + 1) % w.length) k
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

/-- One-step cyclic carry transition recurrence. -/
lemma wordRot_carry_step_eq {w : List Bool} (hw : 1 ≤ w.length) {j : ℕ} (hj : j < w.length) :
    2 * blockCarry (wordRot w ((j + 1) % w.length)) =
      if w.getD j false = true then 3 * blockCarry (wordRot w j) + blockDenom w
      else blockCarry (wordRot w j) := by
  have hlen_j := wordRot_len hw j
  have htake1 : (wordRot w j).take 1 = [w.getD j false] := by
    have hlen1 : 1 ≤ (wordRot w j).length := hlen_j ▸ hw
    have ht : (wordRot w j).take 1 = [(wordRot w j).getD 0 false] := by
      cases hr : wordRot w j with
      | nil => simp [hr] at hlen1
      | cons _ _ => simp
    rw [ht, wordRot_getD hw j 0]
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
  have hdisp :=
    CollatzAnalytic.CoupledDispersionAndBalancedG2Base.cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem.1
      ((wordRot w j).take 1) ((wordRot w j).drop 1)
  rw [List.take_append_drop, hrot1, wordRot_step_comp hw j, wordRot_denom hw j, htake1] at hdisp
  cases hb : w.getD j false
  · rw [hb] at hdisp
    simp only [List.length_singleton, pow_one, blockOnes, blockCarry,
      Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, pow_zero, one_mul, mul_zero] at hdisp ⊢
    linarith
  · rw [hb] at hdisp
    simp only [List.length_singleton, pow_one, blockOnes, blockCarry,
      ↓reduceIte, add_zero, mul_zero, zero_add, pow_zero, mul_one] at hdisp ⊢
    linarith

/-- Parity of powers of `3` over `ℤ`. -/
lemma three_pow_odd_int (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega

/-- Every non-empty positive-weight denominator `2^S - 3^m` is odd and coprime to `3`. -/
lemma blockDenom_coprime_two_three {w : List Bool} (hw : 1 ≤ w.length) (hm : 1 ≤ blockOnes w) :
    blockDenom w % 2 = 1 ∧ ¬ (3 : ℤ) ∣ blockDenom w ∧
    (∀ k : ℕ, IsCoprime ((2 : ℤ) ^ k) (blockDenom w)) ∧
    (∀ k : ℕ, IsCoprime ((3 : ℤ) ^ k) (blockDenom w)) := by
  have h2_even : (2 : ℤ) ^ w.length % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length ≠ 0)
    rw [hk, pow_succ']; omega
  have h3_odd := three_pow_odd_int (blockOnes w)
  have hodd : blockDenom w % 2 = 1 := by unfold blockDenom; omega
  have hnd3 : ¬ (3 : ℤ) ∣ blockDenom w := fun h3 => by
    have h3_dvd2 : (3 : ℤ) ∣ (2 : ℤ) ^ w.length := by
      simpa [blockDenom] using dvd_add h3 (dvd_pow_self 3 (by omega : blockOnes w ≠ 0))
    have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow
      (by simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h3_dvd2))
    omega
  have hcop2 : IsCoprime (2 : ℤ) (blockDenom w) :=
    (Int.isCoprime_iff_nat_coprime (a := (2 : ℤ)) (b := blockDenom w)).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        have h2 : (2 : ℤ) ∣ blockDenom w := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
        omega)
  have hcop3 : IsCoprime (3 : ℤ) (blockDenom w) :=
    (Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := blockDenom w)).mpr
      ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr fun h =>
        hnd3 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
  exact ⟨hodd, hnd3, fun _ => hcop2.pow_left, fun _ => hcop3.pow_left⟩

/-- Elementary `gcd`-to-capped-`p`-adic-valuation transfer lemma. -/
lemma padicValNat_min_eq_of_gcd_eq {a b d p : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hg : Nat.gcd a d = Nat.gcd b d) :
    min (padicValNat p a) (padicValNat p d) = min (padicValNat p b) (padicValNat p d) := by
  have hval : ∀ n : ℕ, padicValNat p n = n.factorization p := fun n => by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.padicValNat_def, Nat.factorization_def n hp]
  have hf : ∀ x : ℕ, x ≠ 0 → (Nat.gcd x d).factorization p =
      min (x.factorization p) (d.factorization p) := fun x hx => by
    rw [Nat.factorization_gcd hx hd]; rfl
  rw [hval a, hval b, hval d, ← hf a ha, ← hf b hb, hg]

/-- `mod`-`D` equality of `blockCarry` values under cyclic rotation yields exact `gcd` equality
for every prime-free multiplier coprime to `D`. -/
lemma nat_gcd_eq_of_coprime_mul_eq_add_mul {a b d k : ℕ} (hc : Nat.Coprime k d)
    (heq : (k : ℤ) * b ≡ (k : ℤ) * a [ZMOD (d : ℤ)]) :
    Nat.gcd b d ∣ Nat.gcd a d := by
  have hdvd_diff : (d : ℤ) ∣ (k : ℤ) * (b - a) := by
    have := Int.modEq_iff_dvd.mp heq.symm
    exact dvd_trans this (dvd_of_eq (by ring))
  have hgb : (Nat.gcd b d : ℤ) ∣ (k : ℤ) * a := by
    have h1 : (Nat.gcd b d : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b d)
    have h2 : (Nat.gcd b d : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b d)
    have h3 : (Nat.gcd b d : ℤ) ∣ (k : ℤ) * b - (k : ℤ) * a := by
      have hsub := dvd_trans h1 hdvd_diff
      rwa [show (k : ℤ) * (b - a) = (k : ℤ) * b - (k : ℤ) * a by ring] at hsub
    exact (dvd_sub_right (dvd_mul_of_dvd_right h2 (k : ℤ))).mp h3
  have hcop_g : Nat.Coprime (Nat.gcd b d) k :=
    hc.symm.coprime_dvd_left (Nat.gcd_dvd_right b d)
  have hga : Nat.gcd b d ∣ a := hcop_g.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hgb)
  exact Nat.dvd_gcd hga (Nat.gcd_dvd_right b d)

/-! ## 2. Sub-Word & Dual Prefix-Suffix Carry Elimination (`W96-A1a`(i)) -/

/-- **`W96-A1a`(i): Universal sub-word and dual prefix-suffix carry elimination identities.**
For any non-empty parity word `w` and cuts `0 ≤ j₁ ≤ j₂ ≤ w.length`, setting
`M := (w.drop j₁).take (j₂ - j₁)`, `A := w.take j₁`, `B := w.drop j₁`:
`2^{j₂ - j₁} C(rot^{j₂} w) - 3^{|M|_1} C(rot^{j₁} w) = D C(M)`,
`2^j C(rot^j w) - 3^{|A|_1} C(w) = D C(A)`, and
`2^{S - j} C(w) - 3^{m - |A|_1} C(rot^j w) = D C(B)`. -/
theorem subword_and_dual_prefix_suffix_elimination {w : List Bool} (hw : 1 ≤ w.length) :
    (∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ w.length →
      let M := (w.drop j₁).take (j₂ - j₁)
      (2 : ℤ) ^ (j₂ - j₁) * blockCarry (wordRot w j₂) -
        (3 : ℤ) ^ blockOnes M * blockCarry (wordRot w j₁) =
        blockDenom w * blockCarry M) ∧
    (∀ j : ℕ, j ≤ w.length →
      let A := w.take j
      let B := w.drop j
      (2 : ℤ) ^ j * blockCarry (wordRot w j) -
        (3 : ℤ) ^ blockOnes A * blockCarry w =
        blockDenom w * blockCarry A ∧
      (2 : ℤ) ^ (w.length - j) * blockCarry w -
        (3 : ℤ) ^ (blockOnes w - blockOnes A) * blockCarry (wordRot w j) =
        blockDenom w * blockCarry B) := by
  have hsub : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ w.length →
      (2 : ℤ) ^ (j₂ - j₁) * blockCarry (wordRot w j₂) -
        (3 : ℤ) ^ blockOnes ((w.drop j₁).take (j₂ - j₁)) * blockCarry (wordRot w j₁) =
        blockDenom w * blockCarry ((w.drop j₁).take (j₂ - j₁)) := by
    intro j₁ j₂ h12 h2
    set A := w.take j₁
    set M := (w.drop j₁).take (j₂ - j₁)
    set B := w.drop j₂
    have hM_len : M.length = j₂ - j₁ := by
      simp only [M, List.length_take, List.length_drop]; omega
    have hrot1 : wordRot w j₁ = M ++ (B ++ A) := by
      have hsp : w.drop j₁ = M ++ B := by
        have hdrop : (w.drop j₁).drop (j₂ - j₁) = B := by
          simp only [B, List.drop_drop]; congr 1; omega
        rw [← hdrop]; exact (List.take_append_drop (j₂ - j₁) (w.drop j₁)).symm
      unfold wordRot
      by_cases hj1 : j₁ < w.length
      · rw [Nat.mod_eq_of_lt hj1, hsp, List.append_assoc]
      · have he1 : j₁ = w.length := by omega
        have he2 : j₂ = w.length := by omega
        subst he1; subst he2
        simp [A, M, B, List.drop_length, List.take_length]
    have hrot2 : wordRot w j₂ = (B ++ A) ++ M := by
      have htake2 : w.take j₂ = A ++ M := by
        have h := @List.take_add _ w j₁ (j₂ - j₁)
        rw [show j₁ + (j₂ - j₁) = j₂ by omega] at h; exact h
      unfold wordRot
      by_cases hj2 : j₂ < w.length
      · rw [Nat.mod_eq_of_lt hj2, htake2, List.append_assoc]
      · have he2 : j₂ = w.length := by omega
        subst he2
        rw [Nat.mod_self, List.drop_zero, List.take_zero, List.append_nil]
        have hB : B = [] := List.drop_length
        rw [hB, List.nil_append]
        have : A ++ M = w := by rw [← htake2, List.take_length]
        exact this.symm
    have hden : blockDenom (M ++ (B ++ A)) = blockDenom w := by
      rw [← hrot1]; exact wordRot_denom hw j₁
    have hdisp :=
      CollatzAnalytic.CoupledDispersionAndBalancedG2Base.cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem.1
        M (B ++ A)
    rw [hden, ← hrot1, ← hrot2, hM_len] at hdisp; exact hdisp
  refine ⟨hsub, fun j hj => ?_⟩
  have h1 : (2 : ℤ) ^ j * blockCarry (wordRot w j) -
      (3 : ℤ) ^ blockOnes (w.take j) * blockCarry w =
      blockDenom w * blockCarry (w.take j) := by
    have hs := hsub 0 j (Nat.zero_le j) hj
    rw [Nat.sub_zero, List.drop_zero, wordRot_of_dvd (dvd_zero _)] at hs; exact hs
  have h2 : (2 : ℤ) ^ (w.length - j) * blockCarry w -
      (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) * blockCarry (wordRot w j) =
      blockDenom w * blockCarry (w.drop j) := by
    have hs := hsub j w.length hj le_rfl
    have hM : (w.drop j).take (w.length - j) = w.drop j := by
      apply List.take_of_length_le; rw [List.length_drop]
    have hones_B : blockOnes (w.drop j) = blockOnes w - blockOnes (w.take j) := by
      have h := blockOnes_append (w.take j) (w.drop j)
      rw [List.take_append_drop] at h; omega
    rw [hM, wordRot_of_dvd dvd_rfl, hones_B] at hs; exact hs
  exact ⟨h1, h2⟩

/-! ## 3. Exact `r`-th Order Multi-Rotation Moment Laws (`W96-A1a`(ii)) -/

private lemma mr_sum_rot_pow_eq {w : List Bool} (hw : 1 ≤ w.length) (r : ℕ) :
    ∑ j ∈ Finset.range w.length, blockCarry (wordRot w ((j + 1) % w.length)) ^ r =
      ∑ j ∈ Finset.range w.length, blockCarry (wordRot w j) ^ r :=
  Finset.sum_bij (fun j _ => (j + 1) % w.length)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hw))
    (fun j1 h1 j2 h2 heq => by
      have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2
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

/-- **`W96-A1a`(ii): Exact `r`-th order multi-rotation moment law (all `r ≥ 1`, zero cycle
hypothesis) and `D`-cancelled `3x + c` cycle corollary with explicit `c^{r - s}` powers.** -/
theorem multirot_moment_law_all_r {w : List Bool} (hw : 1 ≤ w.length) {r : ℕ} (hr : 1 ≤ r) :
    let D := blockDenom w
    let Er := ∑ j ∈ Finset.range w.length,
      if w.getD j false = false then blockCarry (wordRot w j) ^ r else 0
    let Or := fun s => ∑ j ∈ Finset.range w.length,
      if w.getD j false = true then blockCarry (wordRot w j) ^ s else 0
    (((2 : ℤ) ^ r - 1) * Er - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * Or r =
      ∑ s ∈ Finset.range r, (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * Or s) ∧
    (∀ (c : ℤ) (xs : ℕ → ℤ), D ≠ 0 →
      (∀ j < w.length, D * xs j = c * blockCarry (wordRot w j)) →
      let Ex := ∑ j ∈ Finset.range w.length, if w.getD j false = false then (xs j) ^ r else 0
      let Ox := fun s => ∑ j ∈ Finset.range w.length,
        if w.getD j false = true then (xs j) ^ s else 0
      ((2 : ℤ) ^ r - 1) * Ex - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * Ox r =
        ∑ s ∈ Finset.range r, (r.choose s : ℤ) * (3 : ℤ) ^ s * c ^ (r - s) * Ox s) := by
  intro D Er Or
  have _hr := hr
  have hterm : ∀ j ∈ Finset.range w.length,
      (2 : ℤ) ^ r * blockCarry (wordRot w ((j + 1) % w.length)) ^ r =
      (if w.getD j false = false then blockCarry (wordRot w j) ^ r else 0) +
      (if w.getD j false = true then
        (3 : ℤ) ^ r * blockCarry (wordRot w j) ^ r +
        ∑ s ∈ Finset.range r,
          (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * blockCarry (wordRot w j) ^ s
      else 0) := fun j hj => by
    have hst := wordRot_carry_step_eq hw (Finset.mem_range.mp hj)
    have hl : (2 : ℤ) ^ r * blockCarry (wordRot w ((j + 1) % w.length)) ^ r =
        (2 * blockCarry (wordRot w ((j + 1) % w.length))) ^ r := (mul_pow _ _ r).symm
    rw [hl, hst]
    cases hb : w.getD j false
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_one, mul_one, mul_pow]
      have hcomm : (∑ s ∈ Finset.range r,
          (3 * blockCarry (wordRot w j)) ^ s * D ^ (r - s) * (r.choose s : ℤ)) =
          ∑ s ∈ Finset.range r,
            (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * blockCarry (wordRot w j) ^ s :=
        Finset.sum_congr rfl fun s _ => by rw [mul_pow]; ring
      rw [hcomm]; ring
  have hsum := Finset.sum_congr rfl hterm
  rw [← Finset.mul_sum, mr_sum_rot_pow_eq hw r, Finset.sum_add_distrib] at hsum
  have hsplit : ∑ j ∈ Finset.range w.length, blockCarry (wordRot w j) ^ r = Er + Or r := by
    dsimp [Er, Or]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by cases w.getD j false <;> simp
  have hO_part :
      ∑ j ∈ Finset.range w.length,
        (if w.getD j false = true then
          (3 : ℤ) ^ r * blockCarry (wordRot w j) ^ r +
          ∑ s ∈ Finset.range r,
            (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * blockCarry (wordRot w j) ^ s
        else 0) =
      (3 : ℤ) ^ r * Or r +
      ∑ s ∈ Finset.range r, (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * Or s := by
    have h1 : ∀ j : ℕ,
        (if w.getD j false = true then
          (3 : ℤ) ^ r * blockCarry (wordRot w j) ^ r +
          ∑ s ∈ Finset.range r,
            (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * blockCarry (wordRot w j) ^ s
        else 0) =
        (3 : ℤ) ^ r * (if w.getD j false = true then blockCarry (wordRot w j) ^ r else 0) +
        ∑ s ∈ Finset.range r,
          (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) *
            (if w.getD j false = true then blockCarry (wordRot w j) ^ s else 0) := fun j => by
      cases w.getD j false <;> simp
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
  have hmom : ((2 : ℤ) ^ r - 1) * Er - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * Or r =
      ∑ s ∈ Finset.range r, (r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * Or s := by
    rw [hsplit, hO_part] at hsum; linarith
  refine ⟨hmom, fun c xs hD hrel => ?_⟩
  intro Ex Ox
  have hscale_E : D ^ r * Ex = c ^ r * Er := by
    dsimp [Ex, Er]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases w.getD j false
    · simp only [↓reduceIte, ← mul_pow, hrel j (Finset.mem_range.mp hj)]
    · simp
  have hscale_O : ∀ s : ℕ, D ^ s * Ox s = c ^ s * Or s := fun s => by
    dsimp [Ox, Or]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases w.getD j false
    · simp
    · simp only [↓reduceIte, ← mul_pow, hrel j (Finset.mem_range.mp hj)]
  have hmul : D ^ r * (((2 : ℤ) ^ r - 1) * Ex - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * Ox r) =
      D ^ r * ∑ s ∈ Finset.range r, (r.choose s : ℤ) * (3 : ℤ) ^ s * c ^ (r - s) * Ox s := by
    have hL : D ^ r * (((2 : ℤ) ^ r - 1) * Ex - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * Ox r) =
        c ^ r * (((2 : ℤ) ^ r - 1) * Er - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * Or r) := by
      calc _ = ((2 : ℤ) ^ r - 1) * (D ^ r * Ex) - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * (D ^ r * Ox r) := by ring
        _ = ((2 : ℤ) ^ r - 1) * (c ^ r * Er) - ((3 : ℤ) ^ r - (2 : ℤ) ^ r) * (c ^ r * Or r) := by
            rw [hscale_E, hscale_O r]
        _ = _ := by ring
    rw [hL, hmom, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := (Finset.mem_range.mp hs).le
    have hDs : D ^ r = D ^ (r - s) * D ^ s := by rw [← pow_add, Nat.sub_add_cancel hsr]
    have hcs : c ^ r = c ^ (r - s) * c ^ s := by rw [← pow_add, Nat.sub_add_cancel hsr]
    rw [hDs, hcs]
    calc (c ^ (r - s) * c ^ s) * ((r.choose s : ℤ) * (3 : ℤ) ^ s * D ^ (r - s) * Or s)
        = (r.choose s : ℤ) * (3 : ℤ) ^ s * c ^ (r - s) * D ^ (r - s) * (c ^ s * Or s) := by ring
      _ = (r.choose s : ℤ) * (3 : ℤ) ^ s * c ^ (r - s) * D ^ (r - s) * (D ^ s * Ox s) := by
            rw [← hscale_O s]
      _ = _ := by ring
  exact mul_left_cancel₀ (pow_ne_zero r hD) hmul

/-! ## 4. Exact `gcd`, Capped `v_p` Invariance (`W96-CAVEAT-1`) & `p ∤ D` Law (`W96-A1a`(iii)) -/

/-- **`W96-A1a`(iii): Exact `gcd(C(rot^j w), D) = gcd(C(w), D)`, reconciled capped
`min(v_p(C(rot^j w)), v_p(D)) = min(v_p(C(w)), v_p(D))` (`W96-CAVEAT-1`), and `p ∤ D` common
divisor law `p ∣ gcd(C(A_j), C(B_j))`.** -/
theorem multirot_gcd_capped_vp_and_non_denom_divisor
    {w : List Bool} (hw : 1 ≤ w.length) (hm : 1 ≤ blockOnes w) (hD : blockDenom w ≠ 0) :
    ∀ j : ℕ, j ≤ w.length →
      let D := blockDenom w
      Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs =
        Nat.gcd (blockCarry w).natAbs D.natAbs ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ D →
        min (padicValNat p (blockCarry (wordRot w j)).natAbs) (padicValNat p D.natAbs) =
          min (padicValNat p (blockCarry w).natAbs) (padicValNat p D.natAbs)) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
        (p : ℤ) ∣ blockCarry w → (p : ℤ) ∣ blockCarry (wordRot w j) →
        (p : ℤ) ∣ blockCarry (w.take j) ∧ (p : ℤ) ∣ blockCarry (w.drop j) ∧
        p ∣ Nat.gcd (blockCarry (w.take j)).natAbs (blockCarry (w.drop j)).natAbs) := by
  intro j hj D
  have hps := (subword_and_dual_prefix_suffix_elimination hw).2 j hj
  have hcop := blockDenom_coprime_two_three hw hm
  have hcw_pos : 1 ≤ blockCarry w := blockCarry_pos_of_ones_pos hm
  have hcr_pos : 1 ≤ blockCarry (wordRot w j) :=
    blockCarry_pos_of_ones_pos (by rw [wordRot_ones]; exact hm)
  have hD_abs_ne : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hmod1 : (2 : ℤ) ^ j * (blockCarry (wordRot w j)).natAbs ≡
      (3 : ℤ) ^ blockOnes (w.take j) * (blockCarry w).natAbs [ZMOD (D.natAbs : ℤ)] := by
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ blockCarry (wordRot w j)),
      Int.natAbs_of_nonneg (by omega : 0 ≤ blockCarry w), Int.modEq_iff_dvd]
    have hd : D ∣ (3 : ℤ) ^ blockOnes (w.take j) * blockCarry w -
        (2 : ℤ) ^ j * blockCarry (wordRot w j) := ⟨-blockCarry (w.take j), by linarith [hps.1]⟩
    exact Int.natAbs_dvd.mpr hd
  have hgcd_eq : Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs =
      Nat.gcd (blockCarry w).natAbs D.natAbs := by
    have hg1 : Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs ∣
        Nat.gcd (blockCarry w).natAbs D.natAbs := by
      have hdiv : (Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs : ℤ) ∣
          (3 : ℤ) ^ blockOnes (w.take j) * (blockCarry w).natAbs := by
        have hgd : (Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs : ℤ) ∣ D :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hgb : (Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs : ℤ) ∣
            blockCarry (wordRot w j) :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ blockCarry w)]
        have : (3 : ℤ) ^ blockOnes (w.take j) * blockCarry w =
            (2 : ℤ) ^ j * blockCarry (wordRot w j) - D * blockCarry (w.take j) := by linarith [hps.1]
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hgb _) (dvd_mul_of_dvd_left hgd _)
      have hcop3 : IsCoprime (Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs : ℤ)
          ((3 : ℤ) ^ blockOnes (w.take j)) :=
        ((hcop.2.2.2 (blockOnes (w.take j))).symm).of_isCoprime_of_dvd_left
          (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))
      exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (hcop3.dvd_of_dvd_mul_left hdiv))
        (Nat.gcd_dvd_right _ _)
    have hg2 : Nat.gcd (blockCarry w).natAbs D.natAbs ∣
        Nat.gcd (blockCarry (wordRot w j)).natAbs D.natAbs := by
      have hdiv : (Nat.gcd (blockCarry w).natAbs D.natAbs : ℤ) ∣
          (2 : ℤ) ^ j * (blockCarry (wordRot w j)).natAbs := by
        have hgd : (Nat.gcd (blockCarry w).natAbs D.natAbs : ℤ) ∣ D :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hga : (Nat.gcd (blockCarry w).natAbs D.natAbs : ℤ) ∣ blockCarry w :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        rw [Int.natAbs_of_nonneg (by omega : 0 ≤ blockCarry (wordRot w j))]
        have : (2 : ℤ) ^ j * blockCarry (wordRot w j) =
            (3 : ℤ) ^ blockOnes (w.take j) * blockCarry w + D * blockCarry (w.take j) := by linarith [hps.1]
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right hga _) (dvd_mul_of_dvd_left hgd _)
      have hcop2 : IsCoprime (Nat.gcd (blockCarry w).natAbs D.natAbs : ℤ) ((2 : ℤ) ^ j) :=
        ((hcop.2.2.1 j).symm).of_isCoprime_of_dvd_left
          (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))
      exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (hcop2.dvd_of_dvd_mul_left hdiv))
        (Nat.gcd_dvd_right _ _)
    have _ := hmod1
    exact Nat.dvd_antisymm hg1 hg2
  refine ⟨hgcd_eq, fun p hp _ =>
      padicValNat_min_eq_of_gcd_eq hp (by omega) (by omega) hD_abs_ne hgcd_eq,
    fun p hp hnd hpa hpb => ?_⟩
  have hpc : IsCoprime (p : ℤ) D :=
    (Int.isCoprime_iff_nat_coprime (a := (p : ℤ)) (b := D)).mpr
      (hp.coprime_iff_not_dvd.mpr fun h =>
        hnd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
  have hpA : (p : ℤ) ∣ blockCarry (w.take j) :=
    hpc.dvd_of_dvd_mul_left (by
      rw [← hps.1]; exact dvd_sub (dvd_mul_of_dvd_right hpb _) (dvd_mul_of_dvd_right hpa _))
  have hpB : (p : ℤ) ∣ blockCarry (w.drop j) :=
    hpc.dvd_of_dvd_mul_left (by
      rw [← hps.2]; exact dvd_sub (dvd_mul_of_dvd_right hpa _) (dvd_mul_of_dvd_right hpb _))
  exact ⟨hpA, hpB, Nat.dvd_gcd
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpA))
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpB))⟩

/-! ## 5. Dual-End mod-`(2^j, 3^{m - t})` Peeling Congruences (`W96-A1a`(iv)) -/

/-- **`W96-A1a`(iv): Dual-end mod-`(2^j, 3^{m - t})` peeling congruences and `3x + c` cycle
`D`-cancelled corollaries.** -/
theorem dual_end_mod_peeling_congruences {w : List Bool} (hw : 1 ≤ w.length) (hm : 1 ≤ blockOnes w) :
    ∀ j : ℕ, j ≤ w.length →
      let A := w.take j
      let B := w.drop j
      let t := blockOnes A
      let D := blockDenom w
      (2 : ℤ) ^ j ∣ D * blockCarry A + (3 : ℤ) ^ t * blockCarry w ∧
      (3 : ℤ) ^ (blockOnes w - t) ∣ D * blockCarry B - (2 : ℤ) ^ (w.length - j) * blockCarry w ∧
      (∀ c x₀ : ℤ, D * x₀ = c * blockCarry w →
        (2 : ℤ) ^ j ∣ c * blockCarry A + (3 : ℤ) ^ t * x₀ ∧
        (3 : ℤ) ^ (blockOnes w - t) ∣ c * blockCarry B - (2 : ℤ) ^ (w.length - j) * x₀) := by
  intro j hj A B t D
  have hps := (subword_and_dual_prefix_suffix_elimination hw).2 j hj
  have hcop := blockDenom_coprime_two_three hw hm
  have hd2 : (2 : ℤ) ^ j ∣ D * blockCarry A + (3 : ℤ) ^ t * blockCarry w :=
    ⟨blockCarry (wordRot w j), by linarith [hps.1]⟩
  have hd3 : (3 : ℤ) ^ (blockOnes w - t) ∣ D * blockCarry B - (2 : ℤ) ^ (w.length - j) * blockCarry w :=
    ⟨-blockCarry (wordRot w j), by linarith [hps.2]⟩
  refine ⟨hd2, hd3, fun c x₀ hcyc => ?_⟩
  have h2m : (2 : ℤ) ^ j ∣ D * (c * blockCarry A + (3 : ℤ) ^ t * x₀) := by
    have heq : D * (c * blockCarry A + (3 : ℤ) ^ t * x₀) =
        c * (D * blockCarry A + (3 : ℤ) ^ t * blockCarry w) := by
      linear_combination (3 : ℤ) ^ t * hcyc
    rw [heq]; exact dvd_mul_of_dvd_right hd2 c
  have h3m : (3 : ℤ) ^ (blockOnes w - t) ∣ D * (c * blockCarry B - (2 : ℤ) ^ (w.length - j) * x₀) := by
    have heq : D * (c * blockCarry B - (2 : ℤ) ^ (w.length - j) * x₀) =
        c * (D * blockCarry B - (2 : ℤ) ^ (w.length - j) * blockCarry w) := by
      linear_combination -((2 : ℤ) ^ (w.length - j) * hcyc)
    rw [heq]; exact dvd_mul_of_dvd_right hd3 c
  exact ⟨(hcop.2.2.1 j).dvd_of_dvd_mul_left h2m,
    (hcop.2.2.2 (blockOnes w - t)).dvd_of_dvd_mul_left h3m⟩

/-! ## 6. Non-Vacuity, `W96-CAVEAT-1` Refutation & Multi-Foil Witnesses (`W96-A1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W96-A1a`:
- `W96-CAVEAT-1` uncapped `v_p` refutation on non-coprime `S = 8, D = 175` (`v_5 = 3 ≠ 2`,
  capped `min 3 2 = min 2 2 = 2`) and coprime `S = 11, D = 1967` (`v_7 = 1 ≠ 3`,
  capped `min 1 1 = min 3 1 = 1`),
- `r = 2` moment separation (`3x + 1@1` passes `c = 1`, `3x + 5@5` fails `c = 1`,
  `5x + 1@1` fails `a = 3, c = 1`). -/
theorem w96_a1a_nonvacuity_and_foil_witnesses :
    (let w1 : List Bool := [false, false, true, true, false, false, true, true];
      blockDenom w1 = 175 ∧ blockCarry w1 = 500 ∧ blockCarry (wordRot w1 3) = 275 ∧
      padicValNat 5 500 = 3 ∧ padicValNat 5 275 = 2 ∧ padicValNat 5 175 = 2 ∧
      min (padicValNat 5 500) (padicValNat 5 175) =
        min (padicValNat 5 275) (padicValNat 5 175)) ∧
    (let w2 : List Bool := [false, false, false, false, true, false, false, true, false, true, true];
      Nat.Coprime w2.length (blockOnes w2) ∧
      blockDenom w2 = 1967 ∧ blockCarry w2 = 4144 ∧ blockCarry (wordRot w2 5) = 1372 ∧
      padicValNat 7 4144 = 1 ∧ padicValNat 7 1372 = 3 ∧ padicValNat 7 1967 = 1 ∧
      min (padicValNat 7 4144) (padicValNat 7 1967) =
        min (padicValNat 7 1372) (padicValNat 7 1967)) ∧
    ((((2 : ℤ) ^ 2 - 1) * (2 : ℤ) ^ 2 - ((3 : ℤ) ^ 2 - (2 : ℤ) ^ 2) * (1 : ℤ) ^ 2 =
        1 * 1 * 1 + 2 * 3 * 1 * 1) ∧
      (((2 : ℤ) ^ 1 - 1) * (10 : ℤ) - ((3 : ℤ) ^ 1 - (2 : ℤ) ^ 1) * (5 : ℤ) ≠ 1 * 1) ∧
      (((2 : ℤ) ^ 1 - 1) * (8 + 4 + 2 : ℤ) - ((3 : ℤ) ^ 1 - (2 : ℤ) ^ 1) * (1 + 3 : ℤ) ≠
        1 * 2)) := by
  have hv_eq : ∀ {p k m : ℕ}, p.Prime → m ≠ 0 → ¬ p ∣ m →
      padicValNat p (p ^ k * m) = k := fun {p k m} hp hm hnd => by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [show padicValNat p (p ^ k * m) = (p ^ k * m).factorization p from by
      rw [Nat.padicValNat_def, Nat.factorization_def _ hp],
      Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm, Finsupp.add_apply,
      hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
    simp
  have hv500 : padicValNat 5 500 = 3 := by
    simpa using hv_eq (p := 5) (k := 3) (m := 4) (by decide) (by decide) (by decide)
  have hv275 : padicValNat 5 275 = 2 := by
    simpa using hv_eq (p := 5) (k := 2) (m := 11) (by decide) (by decide) (by decide)
  have hv175 : padicValNat 5 175 = 2 := by
    simpa using hv_eq (p := 5) (k := 2) (m := 7) (by decide) (by decide) (by decide)
  have hv4144 : padicValNat 7 4144 = 1 := by
    simpa using hv_eq (p := 7) (k := 1) (m := 592) (by decide) (by decide) (by decide)
  have hv1372 : padicValNat 7 1372 = 3 := by
    simpa using hv_eq (p := 7) (k := 3) (m := 4) (by decide) (by decide) (by decide)
  have hv1967 : padicValNat 7 1967 = 1 := by
    simpa using hv_eq (p := 7) (k := 1) (m := 281) (by decide) (by decide) (by decide)
  refine ⟨⟨by decide, by decide, by decide, hv500, hv275, hv175, by rw [hv500, hv275, hv175]; decide⟩,
    ⟨by decide, by decide, by decide, by decide, hv4144, hv1372, hv1967, by rw [hv4144, hv1372, hv1967]; decide⟩,
    by decide⟩

end

end CollatzAnalytic.MultiRotMomentsAndCappedPadicBase

/- APAF Bioinformatics | MultiRotMomentsAndCappedPadicBase.lean | Approved | 2026-12-30 -/
