/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzSynthesis.LogAveragingPassOpt

/-!
# `CollatzSynthesis.FirstPassageBijection`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

private theorem val2_oddPart_eq_of_eq {a u n : ℕ} (hu : u % 2 = 1) (h : 2 ^ a * u = n) :
    val2 n = a ∧ oddPart n = u := by
  have hn_pos : 0 < n := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have : 0 < u := by omega
    nlinarith
  exact two_pow_mul_odd_eq_cancel (oddPart_odd n hn_pos) hu
    ((two_pow_val2_mul_oddPart n hn_pos).trans h.symm)

theorem forward_syracuse_scaled_eq (m n : ℕ) :
    2 ^ sumSyracuseVal m n * iterSyracuse m n =
      3 ^ m * n + syracIterScaledNat (sumSyracuseVal m n) (syracuseValTuple m n).reverse := by
  induction m generalizing n with
  | zero => simp [sumSyracuseVal, sumBelow, syracuseValTuple, iterSyracuse, syracIterScaledNat]
  | succ m ih =>
    have hsum_comm : sumSyracuseVal (m + 1) n =
        sumSyracuseVal m (syracuseStep n) + syracuseVal n := by
      have h := syracuseValTuple_sum (m + 1) n
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      omega
    have hrev : (syracuseValTuple (m + 1) n).reverse =
        (syracuseValTuple m (syracuseStep n)).reverse ++ [syracuseVal n] := by
      rw [syracuseValTuple_succ, List.reverse_cons]
    have hstep_fac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
      two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
    have hiter_comm : iterSyracuse (m + 1) n = iterSyracuse m (syracuseStep n) := rfl
    rw [hrev, hsum_comm]
    have hsum_rev : (syracuseValTuple m (syracuseStep n)).reverse.sum =
        sumSyracuseVal m (syracuseStep n) := by
      rw [List.sum_reverse, syracuseValTuple_sum]
    have hsnoc : syracIterScaledNat (sumSyracuseVal m (syracuseStep n) + syracuseVal n)
        ((syracuseValTuple m (syracuseStep n)).reverse ++ [syracuseVal n]) =
        2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
          (syracuseValTuple m (syracuseStep n)).reverse +
        3 ^ m := by
      have hl := syracIterScaledNat_snoc (syracuseValTuple m (syracuseStep n)).reverse (syracuseVal n)
      rwa [hsum_rev, List.length_reverse, syracuseValTuple_length] at hl
    rw [hsnoc, pow_add, pow_succ', hiter_comm]
    calc (2 ^ sumSyracuseVal m (syracuseStep n) * 2 ^ syracuseVal n) * iterSyracuse m (syracuseStep n)
        = 2 ^ syracuseVal n * (2 ^ sumSyracuseVal m (syracuseStep n) * iterSyracuse m (syracuseStep n)) := by
          ring
      _ = 2 ^ syracuseVal n * (3 ^ m * syracuseStep n +
            syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse) := by rw [ih (syracuseStep n)]
      _ = 3 ^ m * (2 ^ syracuseVal n * syracuseStep n) +
            2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse := by ring
      _ = 3 ^ m * (3 * n + 1) +
            2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse := by rw [hstep_fac]
      _ = 3 * 3 ^ m * n +
            (2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse + 3 ^ m) := by ring

private theorem backward_syracuse_converse :
    ∀ (l : List ℕ) (n z : ℕ), 1 ≤ n → n % 2 = 1 → 1 ≤ z → z % 2 = 1 →
      (∀ a ∈ l, 1 ≤ a) →
      3 ^ l.length * n + syracIterScaledNat l.sum l = 2 ^ l.sum * z →
      (syracuseValTuple l.length n).reverse = l ∧ iterSyracuse l.length n = z := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro n z _ _ _ _ _ h
    simp only [List.length_nil, pow_zero, one_mul, List.sum_nil, syracIterScaledNat, add_zero] at h
    exact ⟨rfl, h⟩
  | append_singleton l a ih =>
    intro n z hn_pos hn_odd hz_pos hz_odd hpos h
    have ha : 1 ≤ a := hpos a (by simp)
    have hpos' : ∀ b ∈ l, 1 ≤ b := fun b hb => hpos b (by simp [hb])
    have hsnoc := syracIterScaledNat_snoc l a
    simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton] at h ⊢
    rw [hsnoc] at h
    have h2S_gt : syracIterScaledNat l.sum l < 2 ^ l.sum * z := by
      have hpow_split : 2 ^ (l.sum + a) * z = 2 ^ a * (2 ^ l.sum * z) := by rw [pow_add]; ring
      rw [hpow_split] at h
      have h3_pos : 0 < 3 ^ (l.length + 1) := Nat.pow_pos (by decide)
      have hterm_pos : 0 < 3 ^ (l.length + 1) * n := Nat.mul_pos h3_pos hn_pos
      by_contra hle
      have hle' : 2 ^ l.sum * z ≤ syracIterScaledNat l.sum l := by omega
      have hmul_le : 2 ^ a * (2 ^ l.sum * z) ≤ 2 ^ a * syracIterScaledNat l.sum l :=
        Nat.mul_le_mul_left (2 ^ a) hle'
      omega
    have hsub_odd : (2 ^ l.sum * z - syracIterScaledNat l.sum l) % 2 = 1 := by
      cases l with
      | nil => simp [syracIterScaledNat, hz_odd]
      | cons b l' =>
        have hsum_pos : 1 ≤ (b :: l').sum := by
          have hb := hpos' b (by simp)
          simp only [List.sum_cons]; omega
        have h2_even : (2 ^ (b :: l').sum * z) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hsum_pos) z)
        have hs_odd := syracIterScaledNat_odd_of_ne_nil (by simp) hpos'
        omega
    have h3_odd : (3 ^ l.length) % 2 = 1 := by
      have : ∀ e : ℕ, 3 ^ e % 2 = 1 := fun e => by
        induction e with | zero => decide | succ e ihe => rw [pow_succ]; omega
      exact this _
    have hmul_eq : 3 ^ l.length * (3 * n + 1) =
        2 ^ a * (2 ^ l.sum * z - syracIterScaledNat l.sum l) := by
      rw [pow_succ'] at h
      have : 3 ^ l.length * (3 * n + 1) + 2 ^ a * syracIterScaledNat l.sum l =
          2 ^ a * (2 ^ l.sum * z) := by
        calc 3 ^ l.length * (3 * n + 1) + 2 ^ a * syracIterScaledNat l.sum l
            = 3 * 3 ^ l.length * n + (2 ^ a * syracIterScaledNat l.sum l + 3 ^ l.length) := by ring
          _ = 2 ^ (l.sum + a) * z := h
          _ = 2 ^ a * (2 ^ l.sum * z) := by rw [pow_add]; ring
      rw [Nat.mul_sub_left_distrib]
      omega
    have h3_cop : Nat.Coprime (3 ^ l.length) (2 ^ a) :=
      (by decide : Nat.Coprime 3 2).pow l.length a
    obtain ⟨n', hn'_eq⟩ := h3_cop.dvd_of_dvd_mul_left ⟨3 * n + 1, hmul_eq.symm⟩
    have hn'_odd : n' % 2 = 1 := by
      by_contra hev
      have hm0 : n' % 2 = 0 := by omega
      have hmul_even : (3 ^ l.length * n') % 2 = 0 := by
        rw [Nat.mul_mod, hm0, mul_zero, Nat.zero_mod]
      rw [← hn'_eq] at hmul_even
      omega
    have hstep_eq : 2 ^ a * n' = 3 * n + 1 := by
      have hpos3 : 0 < 3 ^ l.length := Nat.pow_pos (by decide)
      have hmul3 : 3 ^ l.length * (2 ^ a * n') = 3 ^ l.length * (3 * n + 1) := by
        calc 3 ^ l.length * (2 ^ a * n') = 2 ^ a * (3 ^ l.length * n') := by ring
          _ = 2 ^ a * (2 ^ l.sum * z - syracIterScaledNat l.sum l) := by rw [← hn'_eq]
          _ = 3 ^ l.length * (3 * n + 1) := hmul_eq.symm
      exact Nat.mul_left_cancel hpos3 hmul3
    obtain ⟨hval_eq, hstep_is_n'⟩ := val2_oddPart_eq_of_eq hn'_odd hstep_eq
    have ha_syr : syracuseVal n = a := hval_eq
    have hs_syr : syracuseStep n = n' := hstep_is_n'
    have hnext : 3 ^ l.length * syracuseStep n + syracIterScaledNat l.sum l = 2 ^ l.sum * z := by
      rw [hs_syr, ← hn'_eq]
      omega
    have hn'_pos : 1 ≤ syracuseStep n := by rw [hs_syr]; omega
    obtain ⟨htup_ih, hiter_ih⟩ := ih (syracuseStep n) z hn'_pos (syracuseStep_odd n) hz_pos hz_odd hpos' hnext
    constructor
    · rw [syracuseValTuple_succ, List.reverse_cons, ha_syr, htup_ih]
    · exact hiter_ih

theorem backward_syracuse_bijection {m z : ℕ} (hm : 1 ≤ m) (hz_pos : 1 ≤ z) (hz_odd : z % 2 = 1)
    (l : List ℕ) (hl : l.length = m) (hpos : ∀ a ∈ l, 1 ≤ a) :
    letI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    ((∃ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ (syracuseValTuple m n).reverse = l ∧ iterSyracuse m n = z) ↔
      ((z : ZMod (3 ^ m)) = syracIterOffset (halfMod3Pow m) l ∧
        syracIterScaledNat l.sum l < 2 ^ l.sum * z)) ∧
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → (syracuseValTuple m n).reverse = l → iterSyracuse m n = z →
      n = (2 ^ l.sum * z - syracIterScaledNat l.sum l) / 3 ^ m) := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  subst hl
  constructor
  · constructor
    · rintro ⟨n, hn_pos, _, htup, hiter⟩
      have hzmod : (z : ZMod (3 ^ l.length)) = syracIterOffset (halfMod3Pow l.length) l := by
        rw [← hiter, iterSyracuse_zmod_three_pow, htup]
      have hsc := forward_syracuse_scaled_eq l.length n
      have hsum_eq : sumSyracuseVal l.length n = l.sum := by
        rw [← syracuseValTuple_sum, ← List.sum_reverse, htup]
      rw [hiter, hsum_eq, htup] at hsc
      have h3m_pos : 0 < 3 ^ l.length * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn_pos
      exact ⟨hzmod, by omega⟩
    · rintro ⟨hzmod, hlt⟩
      have hne_nil : l ≠ [] := by intro h; simp [h] at hm
      have hz_sc : ((2 ^ l.sum * z : ℕ) : ZMod (3 ^ l.length)) =
          ((syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ l.length)) := by
        rw [syracIterScaledNat_zmod_eq, ← hzmod]
        push_cast; ring
      have hdvd : 3 ^ l.length ∣ (2 ^ l.sum * z - syracIterScaledNat l.sum l) := by
        have hdiff_z : ((2 ^ l.sum * z - syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ l.length)) = 0 := by
          rw [Nat.cast_sub hlt.le, hz_sc, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hdiff_z
      obtain ⟨n, hn_eq⟩ := hdvd
      have hpos3 : 0 < 3 ^ l.length := Nat.pow_pos (by decide)
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, mul_zero] at hn_eq
        omega
      have hS_pos : 1 ≤ l.sum := by
        cases l with
        | nil => exact absurd rfl hne_nil
        | cons a l' => have ha := hpos a (by simp); simp only [List.sum_cons]; omega
      have h2_even : (2 ^ l.sum * z) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hS_pos) z)
      have hs_odd := syracIterScaledNat_odd_of_ne_nil hne_nil hpos
      have hn_odd : n % 2 = 1 := by
        by_contra hev
        have hm0 : n % 2 = 0 := by omega
        have hmul_even : (3 ^ l.length * n) % 2 = 0 := by
          rw [Nat.mul_mod, hm0, mul_zero, Nat.zero_mod]
        rw [← hn_eq] at hmul_even
        omega
      have hrec : 3 ^ l.length * n + syracIterScaledNat l.sum l = 2 ^ l.sum * z := by
        rw [← hn_eq]; omega
      obtain ⟨htup, hiter⟩ := backward_syracuse_converse l n z hn_pos hn_odd hz_pos hz_odd hpos hrec
      exact ⟨n, hn_pos, hn_odd, htup, hiter⟩
  · intro n _ _ htup hiter
    have hsc := forward_syracuse_scaled_eq l.length n
    have hsum_eq : sumSyracuseVal l.length n = l.sum := by
      rw [← syracuseValTuple_sum, ← List.sum_reverse, htup]
    rw [hiter, hsum_eq, htup] at hsc
    have h3pos : 0 < 3 ^ l.length := Nat.pow_pos (by decide)
    have hsub : 2 ^ l.sum * z - syracIterScaledNat l.sum l = n * 3 ^ l.length := by
      rw [hsc, mul_comm (3 ^ l.length) n]
      exact Nat.add_sub_cancel _ _
    rw [hsub, Nat.mul_div_cancel _ h3pos]

private theorem one_div_succ_le_log_succ_div (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos h1_pos
  have hlog := Real.log_le_sub_one_of_pos hu
  have hlog_inv : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  have hdiff : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast; field_simp [h1_pos.ne']; ring
  linarith

private theorem log_succ_div_le_one_div (n : ℕ) (hn : 1 ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos h1_pos hn_pos
  have hlog := Real.log_le_sub_one_of_pos hu
  have hdiff : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
    push_cast; field_simp [hn_pos.ne']; ring
  linarith

private theorem sum_Ico_succ_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [div_self ha_pos.ne', Real.log_one]
  | succ b hab ih =>
    have ha1 : a + 1 ≤ b + 1 := by omega
    rw [Finset.sum_Ico_succ_top ha1]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_ge1 : 1 ≤ b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_ge1
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hstep := one_div_succ_le_log_succ_div b hb_ge1
    have hm := Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne'
    have hd : ((b : ℝ) / (a : ℝ)) * (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
        ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hd] at hm
    linarith

theorem sum_Ico_inv_le_log_add {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
  have hsub : ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ ≤
      (a : ℝ)⁻¹ + ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ := by
    have hsplit : Finset.Ico a (b + 1) = insert a (Finset.Ico (a + 1) (b + 1)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a ∉ Finset.Ico (a + 1) (b + 1) := by simp
    calc
      ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹
          ≤ ∑ n ∈ Finset.Ico a (b + 1), (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              (fun _ _ _ => Nat.cast_nonneg _ |> inv_nonneg.mpr)
      _ = (a : ℝ)⁻¹ + ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ := by
            rw [hsplit, Finset.sum_insert hnot]
  linarith [sum_Ico_succ_inv_le_log ha hab]

theorem sum_Ico_inv_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [div_self ha_pos.ne', Real.log_one]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_ge1 : 1 ≤ b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_ge1
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hstep := log_succ_div_le_one_div b hb_ge1
    have hm := Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne'
    have hd : ((b : ℝ) / (a : ℝ)) * (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
        ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hd] at hm
    linarith

private theorem oddShell_nat_sandwich (a b : ℕ) (ha : 2 ≤ a) (hgap : a + 4 ≤ b) :
    let S : Finset ℕ := (Finset.Ico a b).filter (fun n => n % 2 = 1)
    let W : ℝ := ∑ n ∈ S, (n : ℝ)⁻¹
    ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * W ∧
      2 * W ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := by
  intro S W
  have hlow_sum : ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * W := by
    let oddPartSet := (Finset.Ico (a + 1) (b - 1)).filter (fun n => n % 2 = 1)
    let evenPartSet := (Finset.Ico (a + 1) (b - 1)).filter (fun n => n % 2 = 0)
    have hdisj : Disjoint oddPartSet evenPartSet := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have ho := (Finset.mem_filter.mp h1).2
      have he := (Finset.mem_filter.mp h2).2
      omega
    have hunion : oddPartSet ∪ evenPartSet = Finset.Ico (a + 1) (b - 1) := by
      ext n
      simp only [oddPartSet, evenPartSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hm : n % 2 = 1
        · left; exact ⟨h, hm⟩
        · right; exact ⟨h, by omega⟩
    have hodd_le : ∑ n ∈ oddPartSet, (n : ℝ)⁻¹ ≤ W := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hico := Finset.mem_Ico.mp hn'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hn'.2⟩
    have heven_le : ∑ n ∈ evenPartSet, (n : ℝ)⁻¹ ≤ W := by
      have himg : evenPartSet ⊆ S.image Nat.succ := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hico := Finset.mem_Ico.mp hn'.1
        rw [Finset.mem_image]
        refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩,
          by omega⟩
      have hsum_img : ∑ n ∈ S.image Nat.succ, (n : ℝ)⁻¹ =
          ∑ k ∈ S, ((Nat.succ k : ℕ) : ℝ)⁻¹ :=
        Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (s := S) (g := Nat.succ)
          fun _ _ _ _ hxy => Nat.succ_inj.mp hxy
      calc ∑ n ∈ evenPartSet, (n : ℝ)⁻¹
          ≤ ∑ n ∈ S.image Nat.succ, (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ∑ k ∈ S, ((Nat.succ k : ℕ) : ℝ)⁻¹ := hsum_img
        _ ≤ ∑ k ∈ S, (k : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            exact inv_anti₀ hk_pos (by exact_mod_cast Nat.le_succ k)
    calc ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹
        = ∑ n ∈ oddPartSet, (n : ℝ)⁻¹ + ∑ n ∈ evenPartSet, (n : ℝ)⁻¹ := by
          rw [← Finset.sum_union hdisj, hunion]
      _ ≤ W + W := add_le_add hodd_le heven_le
      _ = 2 * W := by ring
  have hhigh_sum : 2 * W ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := by
    let oddTail : Finset ℕ := S.filter (fun k => a + 1 ≤ k)
    let sub1 : ℕ → ℕ := fun k => k - 1
    let imgTail : Finset ℕ := oddTail.image sub1
    have hdisj2 : Disjoint oddTail imgTail := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have ho := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
      have hk_f := Finset.mem_filter.mp hk
      have hk_ge : a + 1 ≤ k := hk_f.2
      have hko := (Finset.mem_filter.mp hk_f.1).2
      dsimp [sub1] at *; omega
    have hunion2 : oddTail ∪ imgTail ⊆ Finset.Ico a b := by
      intro n hn
      rcases Finset.mem_union.mp hn with hn1 | hn2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1
      · rcases Finset.mem_image.mp hn2 with ⟨k, hk, rfl⟩
        have hk_f := Finset.mem_filter.mp hk
        have hk_ge : a + 1 ≤ k := hk_f.2
        have hico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk_f.1).1
        dsimp [sub1]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum_img2 : ∑ n ∈ imgTail, (n : ℝ)⁻¹ =
        ∑ k ∈ oddTail, ((sub1 k : ℕ) : ℝ)⁻¹ :=
      Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (s := oddTail) (g := sub1)
        fun x hx y hy hxy => by
          have hx1 : a + 1 ≤ x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hy1 : a + 1 ≤ y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          dsimp [sub1] at hxy; omega
    have himg_le : ∑ k ∈ oddTail, (k : ℝ)⁻¹ ≤ ∑ n ∈ imgTail, (n : ℝ)⁻¹ := by
      rw [hsum_img2]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ge : a + 1 ≤ k := (Finset.mem_filter.mp hk).2
      dsimp [sub1]
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      exact inv_anti₀ hkm1_pos (by exact_mod_cast (by omega : k - 1 ≤ k))
    have htail_le : 2 * ∑ k ∈ oddTail, (k : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
      have hgen : ∀ A B C : Finset ℕ, Disjoint A B → A ∪ B ⊆ C →
          (∑ k ∈ A, (k : ℝ)⁻¹ ≤ ∑ n ∈ B, (n : ℝ)⁻¹) →
          2 * ∑ k ∈ A, (k : ℝ)⁻¹ ≤ ∑ n ∈ C, (n : ℝ)⁻¹ := by
        intro A B C hAB hABC hAB_le
        calc 2 * ∑ k ∈ A, (k : ℝ)⁻¹
            = ∑ k ∈ A, (k : ℝ)⁻¹ + ∑ k ∈ A, (k : ℝ)⁻¹ := by ring
          _ ≤ ∑ k ∈ A, (k : ℝ)⁻¹ + ∑ n ∈ B, (n : ℝ)⁻¹ := add_le_add le_rfl hAB_le
          _ = ∑ n ∈ A ∪ B, (n : ℝ)⁻¹ := (Finset.sum_union hAB).symm
          _ ≤ ∑ n ∈ C, (n : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hABC (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      exact hgen oddTail imgTail (Finset.Ico a b) hdisj2 hunion2 himg_le
    have hsplit_odd : W ≤ (∑ k ∈ oddTail, (k : ℝ)⁻¹) + (a : ℝ)⁻¹ := by
      have hsub : S ⊆ insert a oddTail := by
        intro k hk
        rw [Finset.mem_insert]
        by_cases hka : k = a
        · left; exact hka
        · have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
          right; exact Finset.mem_filter.mpr ⟨hk, by omega⟩
      have ha_not : a ∉ oddTail := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        omega
      calc W ≤ ∑ k ∈ insert a oddTail, (k : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (a : ℝ)⁻¹ + ∑ k ∈ oddTail, (k : ℝ)⁻¹ := Finset.sum_insert ha_not
        _ = (∑ k ∈ oddTail, (k : ℝ)⁻¹) + (a : ℝ)⁻¹ := add_comm _ _
    linarith
  exact ⟨hlow_sum, hhigh_sum⟩

theorem oddShellWeight_bounds {Y α : ℝ} (hY : 2 ≤ Y) (hα : 1 < α)
    (hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α⌉₊) :
    ((α - 1) * Real.log Y) / 2 - 4 / Y ≤ oddShellWeight Y α ∧
      oddShellWeight Y α ≤ ((α - 1) * Real.log Y) / 2 + 4 / Y := by
  let a : ℕ := ⌈Y⌉₊
  let b : ℕ := ⌈Y ^ α⌉₊
  have ha_ge2 : 2 ≤ a := by exact_mod_cast le_trans hY (Nat.le_ceil Y)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_ge6 : 6 ≤ b := by omega
  have hY_pos : (0 : ℝ) < Y := by linarith
  have hY_rpow_pos : (0 : ℝ) < Y ^ α := Real.rpow_pos_of_pos hY_pos α
  have hlog_eq : Real.log (Y ^ α / Y) = (α - 1) * Real.log Y := by
    rw [Real.log_div hY_rpow_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]
    ring
  have hsand := oddShell_nat_sandwich a b ha_ge2 hgap
  have hlow_sum : ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * oddShellWeight Y α := hsand.1
  have hhigh_sum : 2 * oddShellWeight Y α ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := hsand.2
  have hceil_Y : (a : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_pos.le
  have hceil_Ya : (b : ℝ) < Y ^ α + 1 := Nat.ceil_lt_add_one hY_rpow_pos.le
  have hle_Y : Y ≤ (a : ℝ) := Nat.le_ceil Y
  have hle_Ya : Y ^ α ≤ (b : ℝ) := Nat.le_ceil (Y ^ α)
  have hbm1_ge : Y ^ α - 1 ≤ ((b - 1 : ℕ) : ℝ) := by
    have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    linarith
  have hlog_lo_diff : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α - 1) * Real.log Y + 2 * (1 / Y) := by
    have ha1 : (b : ℝ) / (a : ℝ) ≤ (Y ^ α + 1) / Y := by
      calc (b : ℝ) / (a : ℝ) ≤ (Y ^ α + 1) / (a : ℝ) :=
            div_le_div_of_nonneg_right hceil_Ya.le ha_pos.le
        _ ≤ (Y ^ α + 1) / Y :=
            div_le_div_of_nonneg_left (by positivity) hY_pos hle_Y
    have hlog1 : Real.log ((b : ℝ) / (a : ℝ)) ≤ Real.log ((Y ^ α + 1) / Y) :=
      Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < b)) ha_pos) ha1
    have hlog2 : Real.log ((Y ^ α + 1) / Y) =
        Real.log (Y ^ α / Y) + Real.log (1 + 1 / Y ^ α) := by
      have h1 : (Y ^ α + 1) / Y = (Y ^ α / Y) * (1 + 1 / Y ^ α) := by
        field_simp [hY_pos.ne', hY_rpow_pos.ne']
      rw [h1, Real.log_mul (div_pos hY_rpow_pos hY_pos).ne' (by positivity)]
    have hlog3 : Real.log (1 + 1 / Y ^ α) ≤ 1 / Y ^ α := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α)
      linarith
    have hYa_ge : Y ≤ Y ^ α := by
      calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le
    have hinv_le : 1 / Y ^ α ≤ 1 / Y := one_div_le_one_div_of_le hY_pos hYa_ge
    have hinv_pos : 0 ≤ 1 / Y := by positivity
    linarith [hlog_eq]
  have hlog_hi_diff : (α - 1) * Real.log Y - 4 * (1 / Y) ≤
      Real.log (((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
    have hYa_ge : Y ≤ Y ^ α := by
      calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le
    have hY_ge4 : (Y : ℝ) ≤ (Y ^ α : ℝ) := hYa_ge
    have hnum_ge : (Y ^ α - 1) / (Y + 2) ≤ ((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
      have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ Y + 2 := by push_cast; linarith
      calc (Y ^ α - 1) / (Y + 2)
          ≤ ((b - 1 : ℕ) : ℝ) / (Y + 2) :=
            div_le_div_of_nonneg_right hbm1_ge (by positivity)
        _ ≤ ((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) ha1_pos ha1_le
    have hlog1 : Real.log ((Y ^ α - 1) / (Y + 2)) ≤
        Real.log (((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (div_pos (by linarith) (by positivity)) hnum_ge
    have hfactor : (Y ^ α - 1) / (Y + 2) =
        (Y ^ α / Y) * ((1 - 1 / Y ^ α) * (Y / (Y + 2))) := by
      field_simp [hY_pos.ne', hY_rpow_pos.ne', (by positivity : Y + 2 ≠ 0)]
    have h1a : - (2 / Y ^ α) ≤ Real.log (1 - 1 / Y ^ α) := by
      have hpos : 0 < 1 - 1 / Y ^ α := by
        have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
        linarith
      have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hrec
      have hinv : (1 - 1 / Y ^ α)⁻¹ - 1 ≤ 2 / Y ^ α := by
        have hhalf : 1 / 2 ≤ 1 - 1 / Y ^ α := by
          have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
          linarith
        have h1 : (1 - 1 / Y ^ α)⁻¹ - 1 = (1 / Y ^ α) / (1 - 1 / Y ^ α) := by
          rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]; ring
        rw [h1, div_le_div_iff₀ hpos hY_rpow_pos]
        have hmul : (1 / Y ^ α) * Y ^ α = 1 := one_div_mul_cancel hY_rpow_pos.ne'
        nlinarith
      linarith
    have h1b : - (2 * (1 / Y)) ≤ Real.log (Y / (Y + 2)) := by
      have hrec := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < Y + 2) hY_pos)
      have hlog_inv : Real.log ((Y + 2) / Y) = -Real.log (Y / (Y + 2)) := by
        rw [← Real.log_inv, inv_div]
      have hd : (Y + 2) / Y - 1 = 2 * (1 / Y) := by field_simp [hY_pos.ne']; ring
      linarith
    have hinv_Ya : 2 / Y ^ α ≤ 2 * (1 / Y) := by
      have := one_div_le_one_div_of_le hY_pos hYa_ge
      rw [show 2 / Y ^ α = 2 * (1 / Y ^ α) from div_eq_mul_one_div _ _]
      linarith
    rw [hfactor, Real.log_mul (div_pos hY_rpow_pos hY_pos).ne' (mul_pos (by
      have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
      linarith) (div_pos hY_pos (by positivity))).ne',
      Real.log_mul (by
        have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
        linarith) (div_pos hY_pos (by positivity)).ne', hlog_eq] at hlog1
    linarith
  have hsum_lo := sum_Ico_inv_ge_log (a := a + 1) (b := b - 1) (by omega) (by omega)
  have hsum_hi := sum_Ico_inv_le_log_add (a := a) (b := b) (by omega) (by omega)
  have ha_inv_le : (a : ℝ)⁻¹ ≤ 1 / Y := by
    rw [one_div]; exact inv_anti₀ hY_pos hle_Y
  have h4_eq : (4 / Y : ℝ) = 4 * (1 / Y) := by ring
  rw [h4_eq]
  constructor <;> linarith

theorem sum_mod_step_inv_le {a b Q : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hQ : 1 ≤ Q) (r : ℕ) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r % Q), (n : ℝ)⁻¹ ≤
      (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) := by
  let S := (Finset.Ico a b).filter (fun n => n % Q = r % Q)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  by_cases hS : S.Nonempty
  · let n₀ : ℕ := S.min' hS
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS
    have hn₀_ico : a ≤ n₀ ∧ n₀ < b := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_mod : n₀ % Q = r % Q := (Finset.mem_filter.mp hn₀_mem).2
    let M_cnt : ℕ := (b - n₀ - 1) / Q + 1
    have hsub : S ⊆ (Finset.range M_cnt).image (fun q => n₀ + Q * q) := by
      intro n hn
      have hn_le : n₀ ≤ n := Finset.min'_le S n hn
      have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hn_mod : n % Q = r % Q := (Finset.mem_filter.mp hn).2
      have hdvd : Q ∣ n - n₀ := by
        have : n % Q = n₀ % Q := hn_mod.trans hn₀_mod.symm
        exact (Nat.modEq_iff_dvd' hn_le).mp this.symm
      obtain ⟨q, hq_eq⟩ := hdvd
      have hq_lt : q < M_cnt := by
        have hlt_b : Q * q ≤ b - n₀ - 1 := by omega
        have h1 : q ≤ (b - n₀ - 1) / Q := (Nat.le_div_iff_mul_le hQ).mpr (by rw [mul_comm]; exact hlt_b)
        omega
      rw [Finset.mem_image]
      refine ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
      omega
    have hinj : Function.Injective (fun q => n₀ + Q * q) := by
      intro q₁ q₂ h
      have h1 : Q * q₁ = Q * q₂ := add_left_cancel h
      exact Nat.mul_left_cancel hQ h1
    have hsum_le : ∑ n ∈ S, (n : ℝ)⁻¹ ≤
        (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := by
      calc ∑ n ∈ S, (n : ℝ)⁻¹
          ≤ ∑ n ∈ (Finset.range M_cnt).image (fun q => n₀ + Q * q), (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ∑ q ∈ Finset.range M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := Finset.sum_image (fun x _ y _ h => hinj h)
        _ = (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := by
            have hM1 : 1 ≤ M_cnt := Nat.succ_le_succ (Nat.zero_le _)
            have hIco : Finset.range M_cnt = insert 0 (Finset.Ico 1 M_cnt) := by
              ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hIco, Finset.sum_insert (by simp), mul_zero, add_zero]
    let fLog : ℕ → ℝ := fun q => Real.log ((a + Q * q : ℕ) : ℝ)
    have htail_le : ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤
        (1 / (Q : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) := by
      have hterm : ∀ q ∈ Finset.Ico 1 M_cnt,
          ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (fLog q - fLog (q - 1)) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        let u : ℝ := ((a + Q * (q - 1) : ℕ) : ℝ)
        let v : ℝ := ((a + Q * q : ℕ) : ℝ)
        have hu_pos : 0 < u := by positivity
        have hv_pos : 0 < v := by positivity
        have huv_eq : v = u + (Q : ℝ) := by
          dsimp [u, v]
          have hq_nat : a + Q * q = a + Q * (q - 1) + Q := by
            calc
              a + Q * q = a + Q * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1]
              _ = a + Q * (q - 1) + Q := by rw [Nat.mul_add, mul_one]; ring
          exact_mod_cast hq_nat
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
        have hsub : u / v - 1 = -((Q : ℝ) / v) := by
          rw [huv_eq]; field_simp [hv_pos.ne']; ring
        have hlog_sub : Real.log (u / v) = fLog (q - 1) - fLog q :=
          Real.log_div hu_pos.ne' hv_pos.ne'
        have hQ_div : (Q : ℝ) / v ≤ fLog q - fLog (q - 1) := by linarith
        have hv_inv : v⁻¹ ≤ (1 / (Q : ℝ)) * (fLog q - fLog (q - 1)) := by
          have hv_eq : v⁻¹ = (1 / (Q : ℝ)) * ((Q : ℝ) / v) := by field_simp [hQ_pos.ne']
          rw [hv_eq]
          exact mul_le_mul_of_nonneg_left hQ_div (by positivity)
        have hle_n : v ≤ ((n₀ + Q * q : ℕ) : ℝ) := by
          dsimp only [v]
          exact_mod_cast Nat.add_le_add_right hn₀_ico.1 (Q * q)
        exact le_trans (inv_anti₀ hv_pos hle_n) hv_inv
      have hsum_term : ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤
          (1 / (Q : ℝ)) * ∑ q ∈ Finset.Ico 1 M_cnt, (fLog q - fLog (q - 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have htele : ∑ q ∈ Finset.Ico 1 M_cnt, (fLog q - fLog (q - 1)) = fLog (M_cnt - 1) - fLog 0 := by
        have hM1 : 1 ≤ M_cnt := Nat.succ_le_succ (Nat.zero_le _)
        have hbij : ∑ q ∈ Finset.Ico 1 M_cnt, (fLog q - fLog (q - 1)) =
            ∑ k ∈ Finset.range (M_cnt - 1), (fLog (k + 1) - fLog k) := by
          refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
          · intro q hq
            have := Finset.mem_Ico.mp hq
            exact Finset.mem_range.mpr (by omega)
          · intro q₁ hq₁ q₂ hq₂ h
            have h1 := Finset.mem_Ico.mp hq₁
            have h2 := Finset.mem_Ico.mp hq₂
            omega
          · intro k hk
            have := Finset.mem_range.mp hk
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
          · intro q hq
            have h1 := (Finset.mem_Ico.mp hq).1
            simp [Nat.sub_add_cancel h1]
        rw [hbij, Finset.sum_range_sub fLog (M_cnt - 1)]
      have hlast_le : a + Q * (M_cnt - 1) ≤ b := by
        have hq_mul : Q * (M_cnt - 1) ≤ b - n₀ - 1 := by
          have : M_cnt - 1 = (b - n₀ - 1) / Q := Nat.add_sub_cancel ((b - n₀ - 1) / Q) 1
          rw [this, mul_comm]
          exact Nat.div_mul_le_self _ _
        omega
      have hlog_bd : fLog (M_cnt - 1) - fLog 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
        dsimp only [fLog]
        simp only [mul_zero, add_zero]
        rw [← Real.log_div (Nat.cast_pos.mpr (by omega : 0 < a + Q * (M_cnt - 1))).ne' ha_pos.ne']
        refine Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega : 0 < a + Q * (M_cnt - 1))) ha_pos) ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hlast_le) ha_pos.le
      exact le_trans hsum_term (by rw [htele]; exact mul_le_mul_of_nonneg_left hlog_bd (by positivity))
    have hn₀_inv : (n₀ : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) := by
      have h1 : (n₀ : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ ha_pos (by exact_mod_cast hn₀_ico.1)
      have h2 : (a : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) := by
        have heq : (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) = 2 * (a : ℝ)⁻¹ := by
          field_simp [hQ_pos.ne', ha_pos.ne']
        rw [heq]
        have : 0 ≤ (a : ℝ)⁻¹ := by positivity
        linarith
      exact le_trans h1 h2
    calc
      ∑ n ∈ S, (n : ℝ)⁻¹ ≤ (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := hsum_le
      _ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) + (1 / (Q : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) :=
          add_le_add hn₀_inv htail_le
      _ = (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change ∑ n ∈ S, (n : ℝ)⁻¹ ≤ _
    rw [hS, Finset.sum_empty]
    have hb_ge : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
      Real.log_nonneg ((one_le_div ha_pos).mpr hb_ge)
    positivity

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageBijection.lean | Approved | 2026-12-07 -/
