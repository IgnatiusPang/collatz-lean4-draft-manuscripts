/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Syracuse Local-Swap Congruence & Hamming-2 Swap Criterion (`SB #691` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib, zero legacy `#613`/`#614`/`#689`
hub imports) base module for `SB #691`:
1. Backward Syracuse word algebra (`wordSum`, `tailSum`, `backSyrConst`, `hamDist`, `syrResidueMod`,
   `backSyrRun`, `backSyrRun_mul_pow_eq`), universal local-swap linear congruence
   (`syracuse_local_word_swap_congruence`), and exact `p = 3` `(2, 2) ↔ (4, 1)` specialisation
   (`p3_swap_22_41_iff`).
2. Exact Hamming-2 `S`-preserving swap `iff` theorem (`backSyrConst_hamming2_modEq_iff`,
   `syrResidueMod_hamming2_eq_iff`), `h2_s0 = 0` emptiness corollaries
   (`hamming2_s_preserving_swap_empty_of_lt_ord`, `hamming2_s_preserving_swap_empty_of_sum_lt_ord`),
   and certified sharpness witnesses (`hamming2_s_preserving_swap_sharpness_p3_p5`).
-/

namespace CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase

noncomputable section

open scoped BigOperators Classical

/-! ## 1. Backward Syracuse Word Algebra & Universal Local-Swap Congruence -/

/-- Total 2-adic exponent sum `S = ∑ k, v k`. -/
def wordSum {L : ℕ} (v : Fin L → ℕ) : ℕ := ∑ k : Fin L, v k

/-- Strict tail sum `∑_{t > k} v t`. -/
def tailSum {L : ℕ} (v : Fin L → ℕ) (k : Fin L) : ℕ :=
  ∑ t : Fin L, if k.val < t.val then v t else 0

/-- Backward Syracuse affine constant `C_p(v) = ∑_{k=0}^{L-1} p^k 2^{tailSum v k}`. -/
def backSyrConst (p : ℕ) {L : ℕ} (v : Fin L → ℕ) : ℕ :=
  ∑ k : Fin L, p ^ k.val * 2 ^ (tailSum v k)

/-- Hamming distance between two length-`L` valuation words. -/
def hamDist {L : ℕ} (v v' : Fin L → ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin L => v k ≠ v' k).card

/-- Exact `p`-adic residue `X_M(v) = C_p(v) * (2^{S(v)})⁻¹` in `ZMod (p ^ M)`. -/
def syrResidueMod (p M : ℕ) (v : Fin M → ℕ) : ZMod (p ^ M) :=
  (backSyrConst p v : ZMod (p ^ M)) * ((2 : ZMod (p ^ M)) ^ (wordSum v))⁻¹

/-- Step-by-step backward Syracuse evaluation along a list of halving exponents. -/
def backSyrRun (p : ℕ) : List ℕ → ℤ → ℤ
  | [], n => n
  | a :: rest, n => backSyrRun p rest (((2 : ℤ) ^ a * n - 1) / (p : ℤ))

private lemma two_pow_isUnit_zmod_pow {p M s : ℕ} (hp_odd : p % 2 = 1) :
    IsUnit ((2 : ZMod (p ^ M)) ^ s) := by
  have hcop : Nat.Coprime 2 (p ^ M) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega).pow_right M
  have h2u : IsUnit (2 : ZMod (p ^ M)) := (ZMod.isUnit_iff_coprime 2 (p ^ M)).mpr hcop
  exact h2u.pow s

lemma backSyrConst_snoc (p : ℕ) {L : ℕ} (u : Fin L → ℕ) (a : ℕ) :
    backSyrConst p (Fin.snoc u a) = 2 ^ a * backSyrConst p u + p ^ L := by
  unfold backSyrConst
  rw [Fin.sum_univ_castSucc]
  have hlast : tailSum (Fin.snoc u a) (Fin.last L) = 0 := by
    unfold tailSum
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [Fin.val_last, show ¬ (L < t.val) by have := t.isLt; omega, ↓reduceIte]
  have hcast : ∀ k : Fin L, tailSum (Fin.snoc u a) k.castSucc = tailSum u k + a := fun k => by
    unfold tailSum
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_last, ite_eq_left k.isLt]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by simp only [Fin.snoc_castSucc]
  rw [hlast, pow_zero, mul_one, Fin.val_last]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcast k, pow_add, Fin.val_castSucc]
  ring

/-- **Exact affine identity for backward Syracuse chains:** if every step divides by `p`, then
`p ^ v.length * backSyrRun p v n = 2 ^ v.sum * n - backSyrConst p (fun i => v.get i)`. -/
theorem backSyrRun_mul_pow_eq (p : ℕ) (_hp : 0 < p) :
    ∀ (v : List ℕ) (n : ℤ),
      (∀ (k : ℕ) (hk : k < v.length),
        (p : ℤ) ∣ ((2 : ℤ) ^ v[k] * backSyrRun p (v.take k) n - 1)) →
      (p : ℤ) ^ v.length * backSyrRun p v n =
        (2 : ℤ) ^ v.sum * n - (backSyrConst p (fun i : Fin v.length => v.get i) : ℤ) := by
  intro v
  induction v using List.reverseRecOn with
  | nil =>
      intro n _
      simp [backSyrRun, backSyrConst]
  | append_singleton u a ih =>
      intro n hdiv
      have hlen : (u ++ [a]).length = u.length + 1 := by simp
      have hrun_take : ∀ (w : List ℕ) (m : ℤ), backSyrRun p (w ++ [a]) m =
          (((2 : ℤ) ^ a * backSyrRun p w m - 1) / (p : ℤ)) := by
        intro w
        induction w with
        | nil => intro m; simp [backSyrRun]
        | cons b ws ihw => intro m; simp [backSyrRun, ihw]
      have hdiv_u : ∀ (k : ℕ) (hk : k < u.length),
          (p : ℤ) ∣ ((2 : ℤ) ^ u[k] * backSyrRun p (u.take k) n - 1) := fun k hk => by
        have h := hdiv k (by rw [hlen]; omega)
        have hget : (u ++ [a])[k]'(by rw [hlen]; omega) = u[k] :=
          List.getElem_append_left hk
        have htk : (u ++ [a]).take k = u.take k := List.take_append_of_le_length hk.le
        rwa [hget, htk] at h
      have hstep_div : (p : ℤ) ∣ ((2 : ℤ) ^ a * backSyrRun p u n - 1) := by
        have h := hdiv u.length (by rw [hlen]; omega)
        have hget : (u ++ [a])[u.length]'(by rw [hlen]; omega) = a := by
          rw [List.getElem_append_right le_rfl]; simp
        have htk : (u ++ [a]).take u.length = u := List.take_left
        rwa [hget, htk] at h
      have hih := ih n hdiv_u
      have hrun_eq : backSyrRun p (u ++ [a]) n =
          ((2 : ℤ) ^ a * backSyrRun p u n - 1) / (p : ℤ) := hrun_take u n
      have hmul_step : (p : ℤ) * backSyrRun p (u ++ [a]) n =
          (2 : ℤ) ^ a * backSyrRun p u n - 1 := by
        rw [hrun_eq]; exact Int.mul_ediv_cancel' hstep_div
      have hcast_fn : (fun i : Fin (u ++ [a]).length => (u ++ [a]).get i) =
          (Fin.snoc (fun j : Fin u.length => u.get j) a) ∘ (Fin.cast hlen) := by
        funext i
        cases hi : Fin.cast hlen i using Fin.lastCases with
        | last =>
            have hval : i.val = u.length := by
              have := congrArg Fin.val hi; simpa using this
            simp only [Function.comp_apply, hi, Fin.snoc_last, List.get_eq_getElem, hval]
            rw [List.getElem_append_right le_rfl]; simp
        | cast j =>
            have hval : i.val = j.val := by
              have := congrArg Fin.val hi; simpa using this
            simp only [Function.comp_apply, hi, Fin.snoc_castSucc, List.get_eq_getElem, hval]
            exact List.getElem_append_left j.isLt
      have hconst_eq : backSyrConst p (fun i : Fin (u ++ [a]).length => (u ++ [a]).get i) =
          2 ^ a * backSyrConst p (fun j : Fin u.length => u.get j) + p ^ u.length := by
        rw [← backSyrConst_snoc p (fun j : Fin u.length => u.get j) a]
        unfold backSyrConst
        refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
        have hval_i : (Fin.castOrderIso hlen i).val = i.val := rfl
        have hget_i : (u ++ [a]).get i =
            Fin.snoc (α := fun _ => ℕ) (fun j : Fin u.length => u.get j) a (Fin.cast hlen i) := by
          simpa [Function.comp_apply] using congrFun hcast_fn i
        have hts : tailSum (fun j : Fin (u ++ [a]).length => (u ++ [a]).get j) i =
            tailSum (Fin.snoc (α := fun _ => ℕ) (fun j : Fin u.length => u.get j) a) (Fin.castOrderIso hlen i) := by
          unfold tailSum
          refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun t => ?_
          have hget_t : (u ++ [a]).get t =
              Fin.snoc (α := fun _ => ℕ) (fun j : Fin u.length => u.get j) a (Fin.cast hlen t) := by
            simpa [Function.comp_apply] using congrFun hcast_fn t
          change (if i.val < t.val then (u ++ [a]).get t else 0) =
            if i.val < t.val then Fin.snoc (α := fun _ => ℕ) (fun j : Fin u.length => u.get j) a (Fin.cast hlen t) else 0
          rw [hget_t]
        change p ^ i.val * 2 ^ tailSum (fun j : Fin (u ++ [a]).length => (u ++ [a]).get j) i =
          p ^ (Fin.castOrderIso hlen i).val *
            2 ^ tailSum (Fin.snoc (fun j : Fin u.length => u.get j) a) (Fin.castOrderIso hlen i)
        rw [hval_i, hts]
      have hpow_lhs : (p : ℤ) ^ (u ++ [a]).length = (p : ℤ) ^ u.length * (p : ℤ) := by
        rw [hlen, pow_succ]
      rw [hpow_lhs, hconst_eq, List.sum_append, List.sum_singleton, pow_add]
      push_cast
      calc (p : ℤ) ^ u.length * (p : ℤ) * backSyrRun p (u ++ [a]) n
          = (p : ℤ) ^ u.length * ((p : ℤ) * backSyrRun p (u ++ [a]) n) := by ring
        _ = (p : ℤ) ^ u.length * ((2 : ℤ) ^ a * backSyrRun p u n - 1) := by rw [hmul_step]
        _ = (2 : ℤ) ^ a * ((p : ℤ) ^ u.length * backSyrRun p u n) - (p : ℤ) ^ u.length := by ring
        _ = (2 : ℤ) ^ a * ((2 : ℤ) ^ u.sum * n - (backSyrConst p (fun j : Fin u.length => u.get j) : ℤ)) - (p : ℤ) ^ u.length := by rw [hih]
        _ = (2 : ℤ) ^ u.sum * (2 : ℤ) ^ a * n - ((2 : ℤ) ^ a * (backSyrConst p (fun j : Fin u.length => u.get j) : ℤ) + (p : ℤ) ^ u.length) := by ring

/-- **Universal Local-Swap Linear Congruence:** for any odd prime `p ≥ 3`, length `L ≥ 2`,
remaining depth `r : ℕ`, common input `n : ℤ`, and two valid length-`L` backward Syracuse words
`v, v'` with outputs `nL, nL'`, we have `nL' ≡ nL (mod p^r)` if and only if
`(2^{S'} - 2^S) n ≡ C' - C (mod p^{L + r})`. -/
theorem syracuse_local_word_swap_congruence {p L r : ℕ} (_hp : p.Prime) (_hp_odd : p % 2 = 1)
    (_hL : 2 ≤ L) {n nL nL' : ℤ} {v v' : Fin L → ℕ}
    (hv : (p : ℤ) ^ L * nL = (2 : ℤ) ^ (wordSum v) * n - (backSyrConst p v : ℤ))
    (hv' : (p : ℤ) ^ L * nL' = (2 : ℤ) ^ (wordSum v') * n - (backSyrConst p v' : ℤ)) :
    nL' ≡ nL [ZMOD (p : ℤ) ^ r] ↔
      ((2 : ℤ) ^ (wordSum v') - (2 : ℤ) ^ (wordSum v)) * n ≡
        (backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ) [ZMOD (p : ℤ) ^ (L + r)] := by
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ L := pow_pos (by exact_mod_cast _hp.pos) L
  have hsub : ((2 : ℤ) ^ (wordSum v') - (2 : ℤ) ^ (wordSum v)) * n -
      ((backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ)) = (p : ℤ) ^ L * (nL' - nL) := by
    linarith
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hrw1 : nL - nL' = -(nL' - nL) := by ring
  have hrw2 : (backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ) -
      ((2 : ℤ) ^ (wordSum v') - (2 : ℤ) ^ (wordSum v)) * n = -((p : ℤ) ^ L * (nL' - nL)) := by
    linarith
  rw [hrw1, hrw2, dvd_neg, dvd_neg, pow_add]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [hk]; ring⟩,
    fun ⟨k, hk⟩ => ⟨k, mul_left_cancel₀ hp_pos.ne' (by linarith)⟩⟩

/-- Exact `p = 3` specialisation `(2, 2) ↔ (4, 1)`: agrees mod `3^r` iff `8 n + 1 ≡ 0 (mod 3^{r+2})`. -/
theorem p3_swap_22_41_iff {r : ℕ} {n nL nL' : ℤ}
    (h22 : 9 * nL = 16 * n - 7) (h41 : 9 * nL' = 32 * n - 5) :
    nL' ≡ nL [ZMOD (3 : ℤ) ^ r] ↔ 8 * n + 1 ≡ 0 [ZMOD (3 : ℤ) ^ (r + 2)] := by
  have hv : (3 : ℤ) ^ 2 * nL = (2 : ℤ) ^ (wordSum ![2, 2]) * n - (backSyrConst 3 ![2, 2] : ℤ) := by
    have hs : wordSum ![2, 2] = 4 := by decide
    have hc : backSyrConst 3 ![2, 2] = 7 := by decide
    rw [hs, hc]; norm_num; exact h22
  have hv' : (3 : ℤ) ^ 2 * nL' = (2 : ℤ) ^ (wordSum ![4, 1]) * n - (backSyrConst 3 ![4, 1] : ℤ) := by
    have hs : wordSum ![4, 1] = 5 := by decide
    have hc : backSyrConst 3 ![4, 1] = 5 := by decide
    rw [hs, hc]; norm_num; exact h41
  have hsw := syracuse_local_word_swap_congruence (p := 3) (L := 2) (r := r) (by decide) (by decide)
    (by decide) hv hv'
  norm_num at hsw
  rw [hsw]
  have hs1 : wordSum ![2, 2] = 4 := by decide
  have hs2 : wordSum ![4, 1] = 5 := by decide
  have hc1 : backSyrConst 3 ![2, 2] = 7 := by decide
  have hc2 : backSyrConst 3 ![4, 1] = 5 := by decide
  rw [hs1, hs2, hc1, hc2, add_comm 2 r, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hfac : ((5 : ℕ) : ℤ) - ((7 : ℕ) : ℤ) - ((2 : ℤ) ^ 5 - (2 : ℤ) ^ 4) * n = -2 * (8 * n + 1) := by
    push_cast; ring
  rw [hfac, show (0 : ℤ) - (8 * n + 1) = -(8 * n + 1) by ring, dvd_neg]
  have hcop : IsCoprime ((3 : ℤ) ^ (r + 2)) (-2 : ℤ) := by
    have h32 : Nat.Coprime (3 ^ (r + 2)) 2 :=
      ((by decide : Nat.Coprime 3 2)).pow_left (r + 2)
    have hi : IsCoprime ((3 : ℤ) ^ (r + 2)) (2 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using h32)
    exact hi.neg_right
  exact ⟨fun hd => hcop.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd (-2)⟩

/-! ## 2. Exact Hamming-2 `S`-Preserving Swap Criterion & `h2_s0 = 0` Emptiness -/

private lemma tailSum_diff_hamming2 {L : ℕ} {v v' : Fin L → ℕ} {i j : Fin L} {d : ℕ}
    (hij : i < j) (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin L, k ≠ i → k ≠ j → v k = v' k) (k : Fin L) :
    (tailSum v' k : ℤ) = (tailSum v k : ℤ) + if i.val ≤ k.val ∧ k.val < j.val then (d : ℤ) else 0 := by
  have hi_eq : (v' i : ℤ) = (v i : ℤ) - (d : ℤ) := by omega
  have hj_eq : (v' j : ℤ) = (v j : ℤ) + (d : ℤ) := by omega
  have hdiff : ∀ t : Fin L, (v' t : ℤ) - (v t : ℤ) =
      (if t = j then (d : ℤ) else 0) - (if t = i then (d : ℤ) else 0) := fun t => by
    by_cases hti : t = i
    · subst hti; simp [ne_of_lt hij, hi_eq]
    · by_cases htj : t = j
      · subst htj; simp [ne_of_gt hij, hj_eq]
      · simp [hti, htj, hother t hti htj]
  have hsum : (tailSum v' k : ℤ) - (tailSum v k : ℤ) =
      (if k.val < j.val then (d : ℤ) else 0) - (if k.val < i.val then (d : ℤ) else 0) := by
    unfold tailSum; push_cast; rw [← Finset.sum_sub_distrib]
    calc ∑ t : Fin L, ((if k.val < t.val then (v' t : ℤ) else 0) -
            (if k.val < t.val then (v t : ℤ) else 0))
        = ∑ t : Fin L, ((if k.val < t.val ∧ t = j then (d : ℤ) else 0) -
            (if k.val < t.val ∧ t = i then (d : ℤ) else 0)) :=
          Finset.sum_congr rfl fun t _ => by
            by_cases hkt : k.val < t.val
            · simp [hkt, hdiff t]
            · simp [hkt]
      _ = (∑ t : Fin L, if k.val < t.val ∧ t = j then (d : ℤ) else 0) -
          (∑ t : Fin L, if k.val < t.val ∧ t = i then (d : ℤ) else 0) :=
          Finset.sum_sub_distrib (fun t => if k.val < t.val ∧ t = j then (d : ℤ) else 0)
            (fun t => if k.val < t.val ∧ t = i then (d : ℤ) else 0)
      _ = (if k.val < j.val then (d : ℤ) else 0) - (if k.val < i.val then (d : ℤ) else 0) := by
          have hsingle : ∀ idx : Fin L,
              (∑ t : Fin L, if k.val < t.val ∧ t = idx then (d : ℤ) else 0) =
                if k.val < idx.val then (d : ℤ) else 0 := fun idx => by
            by_cases h : k.val < idx.val
            · rw [Finset.sum_eq_single idx (fun t _ ht => by simp [ht]) (by simp)]; simp [h]
            · rw [ite_eq_right h]
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases hc : k.val < t.val ∧ t = idx
              · exact absurd (hc.2 ▸ hc.1) h
              · exact ite_eq_right hc
          rw [hsingle j, hsingle i]
  have hlt_ij : i.val < j.val := hij
  by_cases h1 : k.val < i.val
  · have h2 : k.val < j.val := lt_trans h1 hlt_ij
    have hns : ¬ (i.val ≤ k.val ∧ k.val < j.val) := by omega
    rw [ite_eq_left h1, ite_eq_left h2, sub_self] at hsum
    rw [ite_eq_right hns]; omega
  · by_cases h2 : k.val < j.val
    · have hs : i.val ≤ k.val ∧ k.val < j.val := ⟨by omega, h2⟩
      rw [ite_eq_right h1, ite_eq_left h2, sub_zero] at hsum
      rw [ite_eq_left hs]; omega
    · have hns : ¬ (i.val ≤ k.val ∧ k.val < j.val) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, sub_self] at hsum
      rw [ite_eq_right hns]; omega

lemma wordSum_eq_of_hamming2 {L : ℕ} {v v' : Fin L → ℕ} {i j : Fin L} {d : ℕ}
    (hij : i < j) (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin L, k ≠ i → k ≠ j → v k = v' k) :
    wordSum v' = wordSum v := by
  have h : (wordSum v' : ℤ) - (wordSum v : ℤ) = 0 := by
    unfold wordSum; push_cast; rw [← Finset.sum_sub_distrib]
    calc ∑ t : Fin L, ((v' t : ℤ) - (v t : ℤ))
        = ∑ t : Fin L, ((if t = j then (d : ℤ) else 0) - (if t = i then (d : ℤ) else 0)) :=
          Finset.sum_congr rfl fun t _ => by
            by_cases hti : t = i
            · subst hti; simp [ne_of_lt hij]; omega
            · by_cases htj : t = j
              · subst htj; simp [ne_of_gt hij]; omega
              · simp [hti, htj, hother t hti htj]
      _ = (d : ℤ) - (d : ℤ) := by rw [Finset.sum_sub_distrib]; simp
      _ = 0 := sub_self _
  omega

lemma hamDist_eq_two_of_diff {L : ℕ} {v v' : Fin L → ℕ} {i j : Fin L} {d : ℕ}
    (hij : i < j) (hd : 1 ≤ d) (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin L, k ≠ i → k ≠ j → v k = v' k) :
    hamDist v v' = 2 := by
  have heq : (Finset.univ.filter fun k : Fin L => v k ≠ v' k) = {i, j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hne => by by_contra hc; push Not at hc; exact hne (hother k hc.1 hc.2), ?_⟩
    rintro (rfl | rfl) <;> omega
  unfold hamDist; rw [heq, Finset.card_pair (ne_of_lt hij)]

/-- Exact factored difference of `backSyrConst` under a Hamming-2 `S`-preserving swap. -/
theorem backSyrConst_hamming2_diff_eq (p : ℕ) {L : ℕ} {v v' : Fin L → ℕ} {i j : Fin L} {d : ℕ}
    (hij : i < j) (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin L, k ≠ i → k ≠ j → v k = v' k) :
    (backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ) =
      ((2 : ℤ) ^ d - 1) * (p : ℤ) ^ i.val *
        ∑ k : Fin L, if i.val ≤ k.val ∧ k.val < j.val
          then (p : ℤ) ^ (k.val - i.val) * (2 : ℤ) ^ (tailSum v k) else 0 := by
  unfold backSyrConst; push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htk := tailSum_diff_hamming2 hij hi hj hother k
  by_cases hmem : i.val ≤ k.val ∧ k.val < j.val
  · rw [ite_eq_left hmem] at htk ⊢
    have hpow2 : (2 : ℤ) ^ (tailSum v' k) = (2 : ℤ) ^ (tailSum v k) * (2 : ℤ) ^ d := by
      have : tailSum v' k = tailSum v k + d := by omega
      rw [this, pow_add]
    have hpowp : (p : ℤ) ^ i.val * (p : ℤ) ^ (k.val - i.val) = (p : ℤ) ^ k.val := by
      rw [← pow_add, Nat.add_sub_of_le hmem.1]
    rw [hpow2]
    calc (p : ℤ) ^ k.val * ((2 : ℤ) ^ (tailSum v k) * (2 : ℤ) ^ d) -
            (p : ℤ) ^ k.val * (2 : ℤ) ^ (tailSum v k)
        = ((2 : ℤ) ^ d - 1) * (p : ℤ) ^ k.val * (2 : ℤ) ^ (tailSum v k) := by ring
      _ = ((2 : ℤ) ^ d - 1) * ((p : ℤ) ^ i.val * (p : ℤ) ^ (k.val - i.val)) *
            (2 : ℤ) ^ (tailSum v k) := by rw [hpowp]
      _ = _ := by ring
  · rw [ite_eq_right hmem] at htk ⊢
    have : tailSum v' k = tailSum v k := by omega
    rw [this]; ring

/-- **Exact Hamming-2 `S`-preserving swap `iff` theorem:** for every odd prime `p ≥ 3`, `L ≥ 2`,
`r : ℕ`, and pair `v, v'` differing only at `i < j` (`v i = v' i + d`, `v' j = v j + d`),
`backSyrConst p v' ≡ backSyrConst p v (mod p^{L + r}) ↔ orderOf (2 : ZMod (p^{L + r - i})) ∣ d`. -/
theorem backSyrConst_hamming2_modEq_iff {p L r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {v v' : Fin L → ℕ} {i j : Fin L} {d : ℕ}
    (hij : i < j) (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin L, k ≠ i → k ≠ j → v k = v' k) :
    (backSyrConst p v' : ℤ) ≡ (backSyrConst p v : ℤ) [ZMOD (p : ℤ) ^ (L + r)] ↔
      orderOf (2 : ZMod (p ^ (L + r - i.val))) ∣ d := by
  let Q : ℤ := ∑ k : Fin L, if i.val ≤ k.val ∧ k.val < j.val
      then (p : ℤ) ^ (k.val - i.val) * (2 : ℤ) ^ (tailSum v k) else 0
  have hQ_mod : Q ≡ (2 : ℤ) ^ (tailSum v i) [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hsplit : Q - (2 : ℤ) ^ (tailSum v i) =
        ∑ k : Fin L, if i.val < k.val ∧ k.val < j.val
          then (p : ℤ) ^ (k.val - i.val) * (2 : ℤ) ^ (tailSum v k) else 0 := by
      have hi_mem : i.val ≤ i.val ∧ i.val < j.val := ⟨le_rfl, hij⟩
      have hQ_eq : Q = (2 : ℤ) ^ (tailSum v i) +
          ∑ k : Fin L, if i.val < k.val ∧ k.val < j.val
            then (p : ℤ) ^ (k.val - i.val) * (2 : ℤ) ^ (tailSum v k) else 0 := by
        dsimp [Q]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [ite_eq_left hi_mem, Nat.sub_self, pow_zero, one_mul]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ i.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        by_cases hc : i.val < k.val ∧ k.val < j.val
        · rw [ite_eq_left ⟨le_of_lt hc.1, hc.2⟩, ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc ⟨lt_of_le_of_ne h.1 hne.symm, h.2⟩), ite_eq_right hc]
      linarith
    rw [show (2 : ℤ) ^ (tailSum v i) - Q = -(Q - (2 : ℤ) ^ (tailSum v i)) by ring, dvd_neg, hsplit]
    refine Finset.dvd_sum fun k _ => ?_
    split_ifs with hc
    · exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega : k.val - i.val ≠ 0)) _
    · exact dvd_zero _
  have hQ_cop : IsCoprime ((p : ℤ) ^ (L + r - i.val)) Q := by
    have hnd : ¬ ((p : ℤ) ∣ Q) := fun hd => by
      have hd2 : (p : ℤ) ∣ (2 : ℤ) ^ (tailSum v i) := by
        rcases Int.modEq_iff_dvd.mp hQ_mod with ⟨t, ht⟩
        rcases hd with ⟨s, hs⟩
        exact ⟨t + s, by linarith⟩
      have hnp : ¬ (p ∣ 2 ^ (tailSum v i)) := fun hd_nat => by
        have hp2 := hp.dvd_of_dvd_pow hd_nat
        have := Nat.le_of_dvd (by decide) hp2
        have := hp.two_le; omega
      exact hnp (by exact_mod_cast hd2)
    have hcop_p : Nat.Coprime p Q.natAbs :=
      hp.coprime_iff_not_dvd.mpr fun hd => hnd (Int.natCast_dvd.mpr hd)
    have hcop_z : IsCoprime (p : ℤ) Q := Int.isCoprime_iff_nat_coprime.mpr hcop_p
    exact hcop_z.pow_left
  have hdiff := backSyrConst_hamming2_diff_eq p hij hi hj hother
  have hmod_iff : (backSyrConst p v' : ℤ) ≡ (backSyrConst p v : ℤ) [ZMOD (p : ℤ) ^ (L + r)] ↔
      (p : ℤ) ^ (L + r - i.val) ∣ ((2 : ℤ) ^ d - 1) := by
    rw [Int.modEq_iff_dvd]
    rw [show (backSyrConst p v : ℤ) - (backSyrConst p v' : ℤ) =
        -((backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ)) by ring, dvd_neg, hdiff]
    have hsplit_p : (p : ℤ) ^ (L + r) = (p : ℤ) ^ i.val * (p : ℤ) ^ (L + r - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le (by have := i.isLt; omega)]
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ i.val := pow_pos (by exact_mod_cast hp.pos) i.val
    rw [hsplit_p, show ((2 : ℤ) ^ d - 1) * (p : ℤ) ^ i.val * Q =
        (p : ℤ) ^ i.val * (((2 : ℤ) ^ d - 1) * Q) by ring]
    constructor
    · rintro ⟨t, ht⟩
      have hd1 : (p : ℤ) ^ (L + r - i.val) ∣ ((2 : ℤ) ^ d - 1) * Q :=
        ⟨t, mul_left_cancel₀ hp_pos.ne' (by linarith)⟩
      exact hQ_cop.dvd_of_dvd_mul_right hd1
    · rintro ⟨t, ht⟩
      exact ⟨t * Q, by rw [ht]; ring⟩
  rw [hmod_iff]
  have hzmod : ((p : ℤ) ^ (L + r - i.val) ∣ ((2 : ℤ) ^ d - 1)) ↔
      (2 : ZMod (p ^ (L + r - i.val))) ^ d = 1 := by
    rw [show (p : ℤ) ^ (L + r - i.val) = ((p ^ (L + r - i.val) : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  rw [hzmod, orderOf_dvd_iff_pow_eq_one]

/-- **Exact `X_M` Hamming-2 `S`-preserving swap `iff` theorem** in `ZMod (p ^ M)`. -/
theorem syrResidueMod_hamming2_eq_iff {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {v v' : Fin M → ℕ} {i j : Fin M} {d : ℕ}
    (hij : i < j) (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin M, k ≠ i → k ≠ j → v k = v' k) :
    syrResidueMod p M v = syrResidueMod p M v' ↔
      orderOf (2 : ZMod (p ^ (M - i.val))) ∣ d := by
  have hsum : wordSum v' = wordSum v := wordSum_eq_of_hamming2 hij hi hj hother
  have hunit : IsUnit ((2 : ZMod (p ^ M)) ^ (wordSum v)) := two_pow_isUnit_zmod_pow hp_odd
  have heq_iff : syrResidueMod p M v = syrResidueMod p M v' ↔
      (backSyrConst p v' : ZMod (p ^ M)) = (backSyrConst p v : ZMod (p ^ M)) := by
    unfold syrResidueMod; rw [hsum]
    constructor
    · intro h
      have hmul := congrArg (· * (2 : ZMod (p ^ M)) ^ (wordSum v)) h
      have hinv : ((2 : ZMod (p ^ M)) ^ (wordSum v))⁻¹ * (2 : ZMod (p ^ M)) ^ (wordSum v) = 1 :=
        ZMod.inv_mul_of_unit _ hunit
      simpa [mul_assoc, hinv] using hmul.symm
    · intro h; rw [h]
  rw [heq_iff, show (backSyrConst p v' : ZMod (p ^ M)) = (backSyrConst p v : ZMod (p ^ M)) ↔
      (backSyrConst p v' : ℤ) ≡ (backSyrConst p v : ℤ) [ZMOD (p : ℤ) ^ M] by
    rw [← sub_eq_zero, Int.modEq_iff_dvd, show (backSyrConst p v : ℤ) - (backSyrConst p v' : ℤ) =
        -((backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ)) by ring, dvd_neg,
      show (p : ℤ) ^ M = ((p ^ M : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rfl]
  simpa using backSyrConst_hamming2_modEq_iff (p := p) (L := M) (r := 0) hp hp_odd hij hi hj hother

/-- **Exact `h2_s0 = 0` emptiness corollary:** no two distinct `S`-sum words of Hamming distance `2`
differing at `i < j` with `0 < d < orderOf (2 : ZMod (p ^ (M - i)))` share the same residue mod `p^M`. -/
theorem hamming2_s_preserving_swap_empty_of_lt_ord {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {v v' : Fin M → ℕ} {i j : Fin M} {d : ℕ}
    (hij : i < j) (hd_pos : 0 < d) (hd_lt : d < orderOf (2 : ZMod (p ^ (M - i.val))))
    (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin M, k ≠ i → k ≠ j → v k = v' k) :
    syrResidueMod p M v ≠ syrResidueMod p M v' := by
  intro heq
  have hdvd := (syrResidueMod_hamming2_eq_iff hp hp_odd hij hi hj hother).mp heq
  exact not_le_of_gt hd_lt (Nat.le_of_dvd hd_pos hdvd)

/-- **Windowed `h2_s0 = 0` emptiness for positive words:** if `v, v'` have `S < ord_{p^{M - i}}(2)`,
no Hamming-2 `S`-preserving swap can collide modulo `p^M`. -/
theorem hamming2_s_preserving_swap_empty_of_sum_lt_ord {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {v v' : Fin M → ℕ} {i j : Fin M} {d : ℕ}
    (hij : i < j) (hd_pos : 0 < d) (hsum_lt : wordSum v < orderOf (2 : ZMod (p ^ (M - i.val))))
    (hi : v i = v' i + d) (hj : v' j = v j + d)
    (hother : ∀ k : Fin M, k ≠ i → k ≠ j → v k = v' k) :
    syrResidueMod p M v ≠ syrResidueMod p M v' := by
  have hd_le : d ≤ wordSum v := by
    have hvi : v i ≤ wordSum v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact hamming2_s_preserving_swap_empty_of_lt_ord hp hp_odd hij hd_pos
    (lt_of_le_of_lt hd_le hsum_lt) hi hj hother

/-- **Sharpness witnesses for `syrResidueMod_hamming2_eq_iff`:** exact collisions occur precisely at
`d = orderOf (2 : ZMod (p ^ M))` (`p = 3, M = 2`: `![1, 7]` vs `![7, 1]`; `p = 5, M = 2`: `![1, 21]` vs `![21, 1]`). -/
theorem hamming2_s_preserving_swap_sharpness_p3_p5 :
    (hamDist ![1, 7] ![7, 1] = 2 ∧ wordSum ![1, 7] = wordSum ![7, 1] ∧
      syrResidueMod 3 2 ![1, 7] = syrResidueMod 3 2 ![7, 1]) ∧
    (hamDist ![1, 21] ![21, 1] = 2 ∧ wordSum ![1, 21] = wordSum ![21, 1] ∧
      syrResidueMod 5 2 ![1, 21] = syrResidueMod 5 2 ![21, 1]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hamDist_eq_two_of_diff (v := ![7, 1]) (v' := ![1, 7]) (i := 0) (j := 1) (d := 6) (by decide) (by decide)
      (by decide) (by decide) (fun k hk0 hk1 => by fin_cases k <;> simp_all)
    |> fun h => by
      unfold hamDist at h ⊢
      have heq : (Finset.univ.filter fun k : Fin 2 => ![1, 7] k ≠ ![7, 1] k) =
          (Finset.univ.filter fun k : Fin 2 => ![7, 1] k ≠ ![1, 7] k) := by
        ext k; simp [ne_comm]
      rw [heq]; exact h
  · decide
  · have hiff := (syrResidueMod_hamming2_eq_iff (p := 3) (M := 2) (v := ![7, 1]) (v' := ![1, 7])
      (i := 0) (j := 1) (d := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk0 hk1 => by fin_cases k <;> simp_all)).mpr
    refine (hiff ?_).symm
    rw [Fin.val_zero, Nat.sub_zero, orderOf_dvd_iff_pow_eq_one]
    decide
  · exact hamDist_eq_two_of_diff (v := ![21, 1]) (v' := ![1, 21]) (i := 0) (j := 1) (d := 20) (by decide) (by decide)
      (by decide) (by decide) (fun k hk0 hk1 => by fin_cases k <;> simp_all)
    |> fun h => by
      unfold hamDist at h ⊢
      have heq : (Finset.univ.filter fun k : Fin 2 => ![1, 21] k ≠ ![21, 1] k) =
          (Finset.univ.filter fun k : Fin 2 => ![21, 1] k ≠ ![1, 21] k) := by
        ext k; simp [ne_comm]
      rw [heq]; exact h
  · decide
  · have hiff := (syrResidueMod_hamming2_eq_iff (p := 5) (M := 2) (v := ![21, 1]) (v' := ![1, 21])
      (i := 0) (j := 1) (d := 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk0 hk1 => by fin_cases k <;> simp_all)).mpr
    refine (hiff ?_).symm
    rw [Fin.val_zero, Nat.sub_zero, orderOf_dvd_iff_pow_eq_one]
    decide

end

end CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase

-- APAF Bioinformatics | SyracuseLocalSwapCongruenceAndMultShellIdentityBase.lean | Approved | 2026-12-27
