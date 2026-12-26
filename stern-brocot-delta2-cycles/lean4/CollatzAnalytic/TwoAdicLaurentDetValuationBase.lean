/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TwoAdicLaurentZeroGridBase

/-!
# Pure-Integer `2`-Adic Laurent Determinant Valuation & Archimedean Bounds (`#605` Base B)

Establishes both determinant bounds for `twoAdicLaurentMatrix e b r K R rows` over `ℤ`
(with zero denominators and zero external axioms), reusing `det_updateCol_finset_sum`,
`card_sum_ge_tri`, `tri_plus_rem_ge_tri`, `nat_choose_le_pow`, and
`natAbs_det_le_factorial_mul_pow` from `PadicLaurentMatrixArchimedean`:
1. Exact Chu-Vandermonde product formula `chu_vandermonde_choose_mul`.
2. Pure-`ℤ` column expansion modulo `2 ^ (3 * K * (R - 1))` when `2^E ∣ (3^e * b - r)`.
3. Multilinear determinant expansion `twoAdicLaurentMatrix_val_lower` forcing
   `3 * M * (M + 1) / 2 ≤ padicValNat 2 M_mat.det.natAbs` (`M = K * (R - 1)`).
4. Archimedean upper bound `twoAdicLaurentMatrix_arch_upper`.
-/

namespace CollatzAnalytic.TwoAdicLaurentDetValuationBase

noncomputable section

open scoped BigOperators Classical
open Matrix
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoAdicLaurentZeroGridBase

/-! ## 1. Exact Chu-Vandermonde Binomial Product Identity -/

/-- Exact integer Chu-Vandermonde identity expanding `C(x, k) * C(x, m)` in the `C(x, t)` basis. -/
lemma chu_vandermonde_choose_mul (x k m : ℕ) :
    x.choose k * x.choose m =
      ∑ t ∈ Finset.Icc (max k m) (k + m), t.choose k * k.choose (t - m) * x.choose t := by
  by_cases hkx : x < k
  · rw [Nat.choose_eq_zero_of_lt hkx, zero_mul]
    symm; refine Finset.sum_eq_zero fun t ht => ?_
    have h1 : k ≤ t := le_trans (le_max_left k m) (Finset.mem_Icc.mp ht).1
    rw [Nat.choose_eq_zero_of_lt (by omega : x < t), mul_zero]
  · push Not at hkx
    have hvand : x.choose m = ∑ j ∈ Finset.range (m + 1), k.choose j * (x - k).choose (m - j) := by
      have h := Nat.add_choose_eq k (x - k) m
      rw [show k + (x - k) = x by omega] at h
      rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => k.choose i * (x - k).choose j)]
    rw [hvand, Finset.mul_sum]
    have hsub_eq : ∑ j ∈ Finset.range (m + 1), x.choose k * (k.choose j * (x - k).choose (m - j)) =
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ k),
          x.choose k * (k.choose j * (x - k).choose (m - j)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have hjk : k < j := by
        simp only [Finset.mem_filter, hj, true_and, not_le] at hnot; exact hnot
      rw [Nat.choose_eq_zero_of_lt hjk, zero_mul, mul_zero]
    rw [hsub_eq]
    symm
    have hsub2 : ∑ t ∈ Finset.Icc (max k m) (k + m), t.choose k * k.choose (t - m) * x.choose t =
        ∑ t ∈ (Finset.Icc (max k m) (k + m)).filter (fun t => t ≤ x),
          t.choose k * k.choose (t - m) * x.choose t := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      have htx : x < t := by
        simp only [Finset.mem_filter, ht, true_and, not_le] at hnot; exact hnot
      rw [Nat.choose_eq_zero_of_lt htx, mul_zero]
    have hsub1 : ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ k),
          x.choose k * (k.choose j * (x - k).choose (m - j)) =
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ k ∧ k + (m - j) ≤ x),
          x.choose k * (k.choose j * (x - k).choose (m - j)) := by
      symm; refine Finset.sum_subset (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact ⟨hj.1, hj.2.1⟩) fun j hj hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
      have hlt : x - k < m - j := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero]
    rw [hsub2, hsub1]
    refine Finset.sum_bij (fun t _ => k + m - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
      omega
    · intro t₁ h1 t₂ h2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨k + m - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      have hcm : k.choose (t - m) = k.choose (k + m - t) := by
        rw [← Nat.choose_symm (by omega : t - m ≤ k)]; congr 1; omega
      have hmul : x.choose t * t.choose k = x.choose k * (x - k).choose (t - k) :=
        Nat.choose_mul (by omega : k ≤ t)
      rw [hcm, show m - (k + m - t) = t - k by omega]
      calc t.choose k * k.choose (k + m - t) * x.choose t
          = (x.choose t * t.choose k) * k.choose (k + m - t) := by ring
        _ = (x.choose k * (x - k).choose (t - k)) * k.choose (k + m - t) := by rw [hmul]
        _ = x.choose k * (k.choose (k + m - t) * (x - k).choose (t - k)) := by ring

/-! ## 2. Pure-`ℤ` `2`-Adic Column Expansion Modulo `2 ^ (3 * M)` -/

private lemma nine_pow_eq_one_add_eight_mul (s : ℕ) : ∃ c : ℕ, 9 ^ s = 1 + 8 * c := by
  induction s with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨1 + 9 * c, by rw [pow_succ, hc]; ring⟩

private lemma int_pow_sub_pow_dvd {a b : ℤ} {n : ℕ} : (a - b) ∣ (a ^ n - b ^ n) := by
  simpa using sub_dvd_pow_sub_pow a b n

private lemma int_binom_trunc_dvd (c : ℤ) (x M : ℕ) :
    (2 : ℤ) ^ (3 * M) ∣
      ((1 + 8 * c) ^ x - ∑ m ∈ Finset.range M, (x.choose m : ℤ) * (8 * c) ^ m) := by
  have hbin : (1 + 8 * c) ^ x =
      ∑ m ∈ Finset.range (x + 1), (x.choose m : ℤ) * (8 * c) ^ m := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_; simp [mul_comm]
  rw [hbin]
  by_cases hMx : M ≤ x + 1
  · have hsplit : ∑ m ∈ Finset.range (x + 1), (x.choose m : ℤ) * (8 * c) ^ m =
        ∑ m ∈ Finset.range M, (x.choose m : ℤ) * (8 * c) ^ m +
        ∑ m ∈ Finset.Ico M (x + 1), (x.choose m : ℤ) * (8 * c) ^ m :=
      (Finset.sum_range_add_sum_Ico _ hMx).symm
    rw [hsplit, add_sub_cancel_left]
    refine Finset.dvd_sum fun m hm => ?_
    have hmM : M ≤ m := (Finset.mem_Ico.mp hm).1
    have h8 : (2 : ℤ) ^ (3 * M) ∣ (8 * c) ^ m := by
      have : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
      rw [mul_pow, this, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _
    exact dvd_mul_of_dvd_right h8 _
  · have hsub : ∑ m ∈ Finset.range M, (x.choose m : ℤ) * (8 * c) ^ m =
        ∑ m ∈ Finset.range (x + 1), (x.choose m : ℤ) * (8 * c) ^ m := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
      have hxm : x < m := by simp only [Finset.mem_range] at hm hnot; omega
      rw [Nat.choose_eq_zero_of_lt hxm, Nat.cast_zero, zero_mul]
    rw [hsub, sub_self]; exact dvd_zero _

/-- Pure-`ℤ` multilinear column expansion over a finite column set `T`. -/
lemma det_expand_cols_int {N : ℕ} (T : Finset (Fin N))
    (opt : Fin N → Finset (Option ℕ))
    (c : Fin N → Option ℕ → ℤ) (v : Fin N → Option ℕ → Fin N → ℤ)
    (A : Matrix (Fin N) (Fin N) ℤ)
    (hA : ∀ j ∈ T, (fun idx => A idx j) = ∑ o ∈ opt j, c j o • v j o) :
    A.det = ∑ f ∈ Fintype.piFinset (fun j => if j ∈ T then opt j else {none}),
      (∏ j ∈ T, c j (f j)) *
        (Matrix.of fun idx j => if j ∈ T then v j (f j) idx else A idx j).det := by
  induction T using Finset.induction generalizing A with
  | empty =>
    have hset : Fintype.piFinset (fun j : Fin N => if j ∈ (∅ : Finset (Fin N)) then opt j else {none}) =
        {fun _ => none} := by
      ext f; simp only [Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    rw [hset, Finset.sum_singleton]; simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, one_mul]
    rfl
  | @insert a s ha ih =>
    have hAa : A = A.updateCol a (∑ o ∈ opt a, c a o • v a o) := by
      ext idx j; by_cases hj : j = a
      · subst hj; rw [Matrix.updateCol_self]
        exact congrFun (hA j (Finset.mem_insert_self j s)) idx
      · rw [Matrix.updateCol_ne hj]
    conv_lhs => rw [hAa]
    rw [det_updateCol_finset_sum]
    have hsum_ih : ∀ o ∈ opt a,
        (A.updateCol a (v a o)).det =
          ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ s, c j (f j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
      intro o _
      have hAu : ∀ j ∈ s, (fun idx => (A.updateCol a (v a o)) idx j) = ∑ o' ∈ opt j, c j o' • v j o' := by
        intro j hj; have hja : j ≠ a := fun h => ha (h ▸ hj)
        ext idx; rw [Matrix.updateCol_ne hja]
        exact congrFun (hA j (Finset.mem_insert_of_mem hj)) idx
      rw [ih (A.updateCol a (v a o)) hAu]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 2; ext idx j
      by_cases hjs : j ∈ s
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        simp [hjs, Function.update_of_ne hja]
      · by_cases hja : j = a
        · subst hja; simp [ha, Function.update_self, Matrix.updateCol_self]
        · simp [Finset.mem_insert, hjs, hja]
    calc ∑ o ∈ opt a, c a o * (A.updateCol a (v a o)).det
        = ∑ o ∈ opt a, ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ insert a s, c j (Function.update f a o j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
          refine Finset.sum_congr rfl fun o ho => ?_
          rw [hsum_ih o ho, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_insert ha, Function.update_self]
          have hp : ∏ j ∈ s, c j (Function.update f a o j) = ∏ j ∈ s, c j (f j) :=
            Finset.prod_congr rfl fun j hj => by
              have hja : j ≠ a := by intro h; subst h; exact ha hj
              rw [Function.update_of_ne hja]
          rw [hp, mul_assoc]
      _ = ∑ p ∈ (opt a) ×ˢ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ insert a s, c j (Function.update p.2 a p.1 j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update p.2 a p.1 j) idx else A idx j).det := by
          rw [Finset.sum_product]
      _ = ∑ g ∈ Fintype.piFinset (fun j => if j ∈ insert a s then opt j else {none}),
            (∏ j ∈ insert a s, c j (g j)) *
              (Matrix.of fun idx j => if j ∈ insert a s then v j (g j) idx else A idx j).det := by
          refine Finset.sum_bij (fun p _ => Function.update p.2 a p.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨o, f⟩ hof
            rw [Finset.mem_product, Fintype.mem_piFinset] at hof
            rw [Fintype.mem_piFinset]; intro j
            by_cases hja : j = a
            · subst hja; simp [Function.update_self, hof.1]
            · have := hof.2 j; rw [Function.update_of_ne hja]
              simpa [Finset.mem_insert, hja] using this
          · intro ⟨o₁, f₁⟩ h1 ⟨o₂, f₂⟩ h2 heq
            dsimp only at heq
            rw [Finset.mem_product, Fintype.mem_piFinset] at h1 h2
            refine Prod.ext (by simpa [Function.update_self] using congrFun heq a) ?_
            funext j; by_cases hja : j = a
            · subst hja
              have ha1 := h1.2 j; have ha2 := h2.2 j
              simp only [ha, ↓reduceIte, Finset.mem_singleton] at ha1 ha2; exact ha1.trans ha2.symm
            · have := congrFun heq j
              simp only [Function.update_of_ne hja] at this
              exact this
          · intro g hg
            rw [Fintype.mem_piFinset] at hg
            refine ⟨(g a, Function.update g a none), ?_, by ext j; by_cases h : j = a <;> simp [h]⟩
            rw [Finset.mem_product, Fintype.mem_piFinset]
            refine ⟨by simpa [Finset.mem_insert_self] using hg a, fun j => ?_⟩
            by_cases hja : j = a
            · subst hja; simp [ha, Function.update_self]
            · simpa [Finset.mem_insert, hja, Function.update_of_ne hja] using hg j

/-! ## 3. Pure-Integer `2`-Adic Determinant Valuation Lower Bound -/

/-- For `M = K * (R - 1)`, `E ≥ 3 * M`, odd `b, r` with `2^E ∣ (3^e * b - r)`, and non-vanishing
`twoAdicLaurentMatrix e b r K R rows`, proves `3 * M * (M + 1) / 2 ≤ v_2(det M_mat)`. -/
theorem twoAdicLaurentMatrix_val_lower {e K R E : ℕ} {b r : ℤ}
    (hb_odd : Odd b) (hr_odd : Odd r) (_hK : 1 ≤ K) (hR : 2 ≤ R)
    (hE_ge : 3 * (K * (R - 1)) ≤ E)
    (hdvd : (2 : ℤ) ^ E ∣ ((3 : ℤ) ^ e * b - r))
    (rows : Fin (K * R) → ℕ × ℕ)
    (hdet : (twoAdicLaurentMatrix e b r K R rows).det ≠ 0) :
    3 * (K * (R - 1)) * (K * (R - 1) + 1) / 2 ≤
      padicValNat 2 (twoAdicLaurentMatrix e b r K R rows).det.natAbs := by
  set M_cnt : ℕ := K * (R - 1)
  have hR_pos : 0 < R := by omega
  have hsum_even : (2 : ℤ) ∣ ((3 : ℤ) ^ e * b + r) := by
    have h3_odd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases (h3_odd.mul hb_odd) with ⟨u, hu⟩
    rcases hr_odd with ⟨v, hv⟩
    exact ⟨u + v + 1, by omega⟩
  have hdvd_sq : (2 : ℤ) ^ (3 * M_cnt) ∣ ((9 : ℤ) ^ e * b ^ 2 - r ^ 2) := by
    have hfac : (9 : ℤ) ^ e * b ^ 2 - r ^ 2 = ((3 : ℤ) ^ e * b - r) * ((3 : ℤ) ^ e * b + r) := by
      have h9 : (9 : ℤ) ^ e = ((3 : ℤ) ^ e) ^ 2 := by
        calc (9 : ℤ) ^ e = ((3 : ℤ) ^ 2) ^ e := by norm_num
          _ = (3 : ℤ) ^ (2 * e) := (pow_mul 3 2 e).symm
          _ = (3 : ℤ) ^ (e * 2) := by rw [mul_comm]
          _ = ((3 : ℤ) ^ e) ^ 2 := pow_mul 3 e 2
      rw [h9]; ring
    rw [hfac]
    exact (pow_dvd_pow (2 : ℤ) hE_ge).trans (dvd_mul_of_dvd_left hdvd _)
  let A := twoAdicLaurentMatrix e b r K R rows
  let T : Finset (Fin (K * R)) := Finset.univ.filter fun col => col.val % R ≠ 0
  have hT_card : T.card = M_cnt := by
    have hcompl : (Finset.univ.filter fun col : Fin (K * R) => col.val % R = 0).card = K := by
      refine Finset.card_bij (fun (col : Fin (K * R)) _ =>
          (⟨col.val / R, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))⟩ : Fin K))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro c₁ h1 c₂ h2 heq
        have hm1 : c₁.val % R = 0 := (Finset.mem_filter.mp h1).2
        have hm2 : c₂.val % R = 0 := (Finset.mem_filter.mp h2).2
        have hd : c₁.val / R = c₂.val / R := congrArg Fin.val heq
        apply Fin.ext
        have hd1 := Nat.div_add_mod c₁.val R
        have hd2 := Nat.div_add_mod c₂.val R
        rw [hm1, add_zero] at hd1; rw [hm2, add_zero] at hd2
        rw [← hd1, ← hd2, hd]
      · intro k _
        refine ⟨⟨k.val * R, by have := k.isLt; nlinarith⟩, ?_, ?_⟩
        · simp [Nat.mul_mod_left]
        · ext; dsimp; exact Nat.mul_div_cancel _ hR_pos
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (K * R))))
      (p := fun col => col.val % R = 0)
    have ht_eq : (Finset.univ.filter fun col : Fin (K * R) => ¬ col.val % R = 0) = T := rfl
    rw [hcompl, ht_eq, Finset.card_univ, Fintype.card_fin] at hpart
    dsimp only [M_cnt]; have : K * (R - 1) + K = K * R := by
      calc K * (R - 1) + K = K * ((R - 1) + 1) := by ring
        _ = K * R := by congr 1; omega
    omega
  let cStep : ℕ → ℕ := fun s => Classical.choose (nine_pow_eq_one_add_eight_mul s)
  have hcStep : ∀ s : ℕ, 9 ^ s = 1 + 8 * cStep s := fun s =>
    Classical.choose_spec (nine_pow_eq_one_add_eight_mul s)
  let baseVec : ℕ → Fin (K * R) → ℤ := fun t idx =>
    let ij := rows idx
    ((b ^ 2) ^ (ij.2 * (R - 1))) * (((ij.1 + ij.2 * e).choose t : ℕ) : ℤ)
  let coeffFn : Fin (K * R) → ℕ → ℤ := fun col t =>
    let k := col.val / R
    let s := col.val % R
    ∑ m ∈ Finset.range M_cnt,
      if t ∈ Finset.Icc (max k m) (k + m) then
        ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (8 * (cStep s : ℤ)) ^ m
      else 0
  let remVec : Fin (K * R) → Fin (K * R) → ℤ := fun col idx =>
    let ij := rows idx
    let k := col.val / R
    let s := col.val % R
    let x := ij.1 + ij.2 * e
    let q_sq : ℤ := Classical.choose
      (int_pow_sub_pow_dvd (a := r ^ 2) (b := (9 : ℤ) ^ e * b ^ 2) (n := ij.2 * s))
    let q_sq_0 : ℤ := Classical.choose hdvd_sq
    let q_bin : ℤ := Classical.choose (int_binom_trunc_dvd (cStep s : ℤ) x M_cnt)
    (-(x.choose k : ℤ) * 9 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * q_sq * q_sq_0 +
      (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) * q_bin)
  have hcol_decomp : ∀ col : Fin (K * R),
      (fun idx => A idx col) =
        ∑ o ∈ ((Finset.range (K + M_cnt)).image some) ∪ {none},
          (match o with | some t => coeffFn col t | none => (2 : ℤ) ^ (3 * M_cnt)) •
            (match o with | some t => baseVec t | none => remVec col) := by
    intro col; ext idx
    have hk_lt : col.val / R < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))
    have hs_lt : col.val % R < R := Nat.mod_lt col.val hR_pos
    set k := col.val / R; set s := col.val % R
    set ij := rows idx; set x := ij.1 + ij.2 * e
    have hnot_mem : (none : Option ℕ) ∉ (Finset.range (K + M_cnt)).image some := by simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_union (by simp [hnot_mem]), Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hsum_eq : ∑ t ∈ Finset.range (K + M_cnt), coeffFn col t * baseVec t idx =
        (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) *
          ∑ m ∈ Finset.range M_cnt, (x.choose m : ℤ) * (8 * (cStep s : ℤ)) ^ m := by
      dsimp only [coeffFn, baseVec]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < M_cnt := Finset.mem_range.mp hm
      have hsub_icc : Finset.Icc (max k m) (k + m) ⊆ Finset.range (K + M_cnt) := fun t ht =>
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp ht).2; omega)
      have hfilter : ∑ t ∈ Finset.range (K + M_cnt),
            (if t ∈ Finset.Icc (max k m) (k + m) then
              ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (8 * (cStep s : ℤ)) ^ m else 0) *
            ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) =
          (b ^ 2) ^ (ij.2 * (R - 1)) * (8 * (cStep s : ℤ)) ^ m *
            ∑ t ∈ Finset.Icc (max k m) (k + m),
              ((t.choose k * k.choose (t - m) * x.choose t : ℕ) : ℤ) := by
        have hite : ∀ t : ℕ,
            (if t ∈ Finset.Icc (max k m) (k + m) then
              ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (8 * (cStep s : ℤ)) ^ m else 0) *
            ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) =
            if t ∈ Finset.Icc (max k m) (k + m) then
              (((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (8 * (cStep s : ℤ)) ^ m) *
                ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) else 0 := fun t => by
          split_ifs <;> ring
        simp_rw [hite]
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hfeq : (Finset.range (K + M_cnt)).filter (fun t => t ∈ Finset.Icc (max k m) (k + m)) =
            Finset.Icc (max k m) (k + m) := by
          ext t; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub_icc h
        rw [hfeq]
        refine Finset.sum_congr rfl fun t _ => ?_; push_cast; ring
      rw [show (∑ t ∈ Finset.range (K + M_cnt),
          (if t ∈ Finset.Icc (max k m) (k + m) then
            ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (8 * (cStep s : ℤ)) ^ m else 0) *
          ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ))) = _ from hfilter]
      have hcv : ((x.choose k * x.choose m : ℕ) : ℤ) =
          ∑ t ∈ Finset.Icc (max k m) (k + m), ((t.choose k * k.choose (t - m) * x.choose t : ℕ) : ℤ) := by
        exact_mod_cast chu_vandermonde_choose_mul x k m
      rw [← hcv]; push_cast; ring
    have hq_sq := Classical.choose_spec
      (int_pow_sub_pow_dvd (a := r ^ 2) (b := (9 : ℤ) ^ e * b ^ 2) (n := ij.2 * s))
    have hq_sq_0 := Classical.choose_spec hdvd_sq
    have hq_bin := Classical.choose_spec (int_binom_trunc_dvd (cStep s : ℤ) x M_cnt)
    have h9x : (9 : ℤ) ^ (ij.1 * s) * ((9 : ℤ) ^ e * b ^ 2) ^ (ij.2 * s) *
          (b ^ 2) ^ (ij.2 * (R - 1 - s)) =
        (b ^ 2) ^ (ij.2 * (R - 1)) * (1 + 8 * (cStep s : ℤ)) ^ x := by
      have hcs : (1 + 8 * (cStep s : ℤ)) = (9 : ℤ) ^ s := by exact_mod_cast (hcStep s).symm
      rw [hcs, mul_pow, ← pow_mul (9 : ℤ) e, ← pow_mul (9 : ℤ) s x]
      have hsplit : ij.2 * (R - 1) = ij.2 * s + ij.2 * (R - 1 - s) := by
        rw [← mul_add]; congr 1; omega
      have h9eq : ij.1 * s + e * (ij.2 * s) = s * x := by dsimp only [x]; ring
      calc (9 : ℤ) ^ (ij.1 * s) * ((9 : ℤ) ^ (e * (ij.2 * s)) * (b ^ 2) ^ (ij.2 * s)) *
              (b ^ 2) ^ (ij.2 * (R - 1 - s))
          = ((b ^ 2) ^ (ij.2 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s))) *
              ((9 : ℤ) ^ (ij.1 * s) * (9 : ℤ) ^ (e * (ij.2 * s))) := by ring
        _ = (b ^ 2) ^ (ij.2 * (R - 1)) * (9 : ℤ) ^ (s * x) := by
              rw [← pow_add, ← hsplit, ← pow_add, h9eq]
    have hsum_rem : (∑ t ∈ Finset.range (K + M_cnt), coeffFn col t * baseVec t idx) +
          (2 : ℤ) ^ (3 * M_cnt) * remVec col idx =
        (x.choose k : ℤ) * 9 ^ (ij.1 * s) * (r ^ 2) ^ (ij.2 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) := by
      set q1 : ℤ := Classical.choose (int_pow_sub_pow_dvd (a := r ^ 2) (b := (9 : ℤ) ^ e * b ^ 2) (n := ij.2 * s))
      set q0 : ℤ := Classical.choose hdvd_sq
      set qb : ℤ := Classical.choose (int_binom_trunc_dvd (cStep s : ℤ) x M_cnt)
      have hq_sq' : (r ^ 2) ^ (ij.2 * s) - ((9 : ℤ) ^ e * b ^ 2) ^ (ij.2 * s) = (r ^ 2 - (9 : ℤ) ^ e * b ^ 2) * q1 := hq_sq
      have hq_sq0' : (9 : ℤ) ^ e * b ^ 2 - r ^ 2 = (2 : ℤ) ^ (3 * M_cnt) * q0 := hq_sq_0
      have hq_bin' : (1 + 8 * (cStep s : ℤ)) ^ x - ∑ m ∈ Finset.range M_cnt, (x.choose m : ℤ) * (8 * (cStep s : ℤ)) ^ m =
          (2 : ℤ) ^ (3 * M_cnt) * qb := hq_bin
      have hrem_eq : remVec col idx =
          -(x.choose k : ℤ) * 9 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * q1 * q0 +
            (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) * qb := rfl
      rw [hsum_eq, hrem_eq]
      linear_combination -(x.choose k : ℤ) * 9 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * hq_sq' +
        (x.choose k : ℤ) * 9 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * q1 * hq_sq0' -
        (x.choose k : ℤ) * h9x -
        (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) * hq_bin'
    exact hsum_rem.symm
  let optAll : Finset (Option ℕ) := ((Finset.range (K + M_cnt)).image some) ∪ {none}
  have hexp := det_expand_cols_int T (fun _ => optAll)
    (fun col o => match o with | some t => coeffFn col t | none => (2 : ℤ) ^ (3 * M_cnt))
    (fun col o => match o with | some t => baseVec t | none => remVec col)
    A (fun col _ => hcol_decomp col)
  have hcol_s0 : ∀ (t : ℕ) (ht : t < K),
      (fun idx => A idx ⟨t * R, by nlinarith⟩) = baseVec t := by
    intro t ht; ext idx
    have hdiv : (t * R) / R = t := Nat.mul_div_cancel t hR_pos
    have hmod : (t * R) % R = 0 := Nat.mul_mod_left t R
    dsimp only [A, twoAdicLaurentMatrix, Matrix.of_apply, baseVec]
    rw [hdiv, hmod, mul_zero, pow_zero, mul_one, mul_zero, pow_zero, mul_one, Nat.sub_zero]; ring
  have hdvd_det : (2 : ℤ) ^ (3 * M_cnt * (M_cnt + 1) / 2) ∣ A.det := by
    rw [hexp]; refine Finset.dvd_sum fun f hf => ?_
    set Mf : Matrix (Fin (K * R)) (Fin (K * R)) ℤ :=
      Matrix.of fun idx j => if j ∈ T then (match f j with | some t => baseVec t | none => remVec j) idx else A idx j
    by_cases hzero : Mf.det = 0
    · rw [hzero, mul_zero]; exact dvd_zero _
    · have hf_mem := Fintype.mem_piFinset.mp hf
      -- Every `j ∈ T` with `f j = some t` has `K ≤ t` (else duplicate with `s = 0` col).
      have hge_K : ∀ j ∈ T, ∀ t : ℕ, f j = some t → K ≤ t := by
        intro j hj t hft; by_contra hlt; push Not at hlt
        let j₀ : Fin (K * R) := ⟨t * R, by nlinarith⟩
        have hj0_notT : j₀ ∉ T := by simp [T, j₀, Nat.mul_mod_left]
        have hne : j ≠ j₀ := fun h => hj0_notT (h ▸ hj)
        have hdup : Mf.det = 0 := Matrix.det_zero_of_column_eq hne fun idx => by
          dsimp only [Mf, Matrix.of_apply]; simp only [hj, hj0_notT, ↓reduceIte, hft]
          exact (congrFun (hcol_s0 t hlt) idx).symm
        exact hzero hdup
      -- Distinct `j₁, j₂ ∈ T` picking `some t₁, some t₂` must have `t₁ ≠ t₂`.
      have hsome_inj : ∀ j₁ ∈ T, ∀ j₂ ∈ T, ∀ t : ℕ, f j₁ = some t → f j₂ = some t → j₁ = j₂ := by
        intro j₁ h1 j₂ h2 t hf1 hf2; by_contra hne
        have hdup : Mf.det = 0 := Matrix.det_zero_of_column_eq hne fun idx => by
          dsimp only [Mf, Matrix.of_apply]; simp only [h1, h2, ↓reduceIte, hf1, hf2]
        exact hzero hdup
      let T_s := T.filter fun j => (f j).isSome
      let T_n := T.filter fun j => ¬ (f j).isSome
      have hsplit_prod : ∏ j ∈ T, (match f j with | some t => coeffFn j t | none => (2 : ℤ) ^ (3 * M_cnt)) =
          (∏ j ∈ T_s, (match f j with | some t => coeffFn j t | none => (2 : ℤ) ^ (3 * M_cnt))) *
          (∏ j ∈ T_n, (2 : ℤ) ^ (3 * M_cnt)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not T (fun j => (f j).isSome)]
        congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        have hn : f j = none := by
          cases hfj : f j with
          | none => rfl
          | some t => exfalso; exact (Finset.mem_filter.mp hj).2 (by simp [hfj])
        rw [hn]
      have hdvd_coeff : ∀ j ∈ T, ∀ t : ℕ, K ≤ t → (2 : ℤ) ^ (3 * (t - K + 1)) ∣ coeffFn j t := by
        intro j _ t hKt; dsimp only [coeffFn]
        have hk_lt : j.val / R < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm K R))
        refine Finset.dvd_sum fun m _ => ?_
        split_ifs with ht
        · have hle_m : t - K + 1 ≤ m := by have := (Finset.mem_Icc.mp ht).2; omega
          have h8 : (2 : ℤ) ^ (3 * (t - K + 1)) ∣ (8 * (cStep (j.val % R) : ℤ)) ^ m := by
            rw [mul_pow, show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_mul]
            exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _
          exact dvd_mul_of_dvd_right h8 _
        · exact dvd_zero _
      let wVal : Fin (K * R) → ℕ := fun j => match f j with | some t => t - K + 1 | none => 0
      have hdvd_Ts : (2 : ℤ) ^ (3 * ∑ j ∈ T_s, wVal j) ∣
          ∏ j ∈ T_s, (match f j with | some t => coeffFn j t | none => (2 : ℤ) ^ (3 * M_cnt)) := by
        rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => ?_
        have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
        cases hfj : f j with
        | none =>
          have hm := (Finset.mem_filter.mp hj).2; rw [hfj] at hm; simp at hm
        | some t =>
          dsimp only [wVal]; rw [hfj]
          exact hdvd_coeff j hjT t (hge_K j hjT t hfj)
      let S_w : Finset ℕ := T_s.image wVal
      have hinj_w : Set.InjOn wVal ↑T_s := by
        intro j₁ h1 j₂ h2 heq
        have hj1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
        have hj2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
        cases hf1 : f j₁ with
        | none =>
          have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2; rw [hf1] at hm; simp at hm
        | some t₁ =>
          cases hf2 : f j₂ with
          | none =>
            have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2; rw [hf2] at hm; simp at hm
          | some t₂ =>
            dsimp only [wVal] at heq; rw [hf1, hf2] at heq; dsimp only at heq
            have ht1 := hge_K j₁ hj1 t₁ hf1; have ht2 := hge_K j₂ hj2 t₂ hf2
            have ht_eq : t₁ = t₂ := by omega
            exact hsome_inj j₁ hj1 j₂ hj2 t₁ hf1 (ht_eq ▸ hf2)
      have hcard_Sw : S_w.card = T_s.card := Finset.card_image_of_injOn hinj_w
      have hsum_Sw : ∑ x ∈ S_w, x = ∑ j ∈ T_s, wVal j := Finset.sum_image (fun a ha b hb h => hinj_w ha hb h)
      have htri_s : T_s.card * (T_s.card + 1) / 2 ≤ ∑ j ∈ T_s, wVal j := by
        rw [← hcard_Sw, ← hsum_Sw]
        refine card_sum_ge_tri S_w fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        cases hfj : f j with
        | none =>
          have hm := (Finset.mem_filter.mp hj).2; rw [hfj] at hm; simp at hm
        | some t =>
          have htK := hge_K j (Finset.mem_filter.mp hj).1 t hfj
          dsimp only [wVal]; rw [hfj]; dsimp only; omega
      have hcard_add : T_s.card + T_n.card = M_cnt := by
        rw [← hT_card]; exact Finset.card_filter_add_card_filter_not (s := T) (p := fun j => (f j).isSome)
      have htri_all : M_cnt * (M_cnt + 1) / 2 ≤ (∑ j ∈ T_s, wVal j) + T_n.card * M_cnt := by
        have h1 := tri_plus_rem_ge_tri (t := T_s.card) (M := M_cnt) (E := M_cnt) (by omega) le_rfl
        rw [show M_cnt - T_s.card = T_n.card by omega] at h1; omega
      have hdvd_Tn : (∏ j ∈ T_n, (2 : ℤ) ^ (3 * M_cnt)) = (2 : ℤ) ^ (3 * (T_n.card * M_cnt)) := by
        rw [Finset.prod_const, ← pow_mul]; congr 1; ring
      have hdvd_prod : (2 : ℤ) ^ (3 * (M_cnt * (M_cnt + 1) / 2)) ∣
          ∏ j ∈ T, (match f j with | some t => coeffFn j t | none => (2 : ℤ) ^ (3 * M_cnt)) := by
        rw [hsplit_prod, hdvd_Tn]
        exact (pow_dvd_pow (2 : ℤ) (by omega : 3 * (M_cnt * (M_cnt + 1) / 2) ≤
          3 * ∑ j ∈ T_s, wVal j + 3 * (T_n.card * M_cnt))).trans
          (by rw [pow_add]; exact mul_dvd_mul hdvd_Ts dvd_rfl)
      have h3_div : 3 * M_cnt * (M_cnt + 1) / 2 = 3 * (M_cnt * (M_cnt + 1) / 2) := by
        have hd2 : 2 ∣ M_cnt * (M_cnt + 1) := by
          rcases Nat.even_or_odd M_cnt with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact ⟨q * (M_cnt + 1), by rw [hq]; ring⟩
          · exact ⟨M_cnt * (q + 1), by rw [hq]; ring⟩
        obtain ⟨q, hq⟩ := hd2
        rw [show 3 * M_cnt * (M_cnt + 1) = 2 * (3 * q) by linarith, hq,
          Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      rw [h3_div]; exact dvd_mul_of_dvd_left hdvd_prod _
  have hdvd_nat : 2 ^ (3 * M_cnt * (M_cnt + 1) / 2) ∣ A.det.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_det
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using h1
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (Int.natAbs_ne_zero.mpr hdet)).mp
    (by exact hdvd_nat)

/-! ## 4. Archimedean Determinant Upper Bound -/

/-- Exact Leibniz upper bound on `(twoAdicLaurentMatrix e b r K R rows).det.natAbs`. -/
lemma twoAdicLaurentMatrix_arch_upper {e K R L₁ L₂ H : ℕ} {b r : ℤ}
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r.natAbs < 2 ^ H)
    (hL_pos : 1 ≤ L₁ + L₂ * e)
    (rows : Fin (K * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) :
    (twoAdicLaurentMatrix e b r K R rows).det.natAbs ≤
      (K * R).factorial *
        ((L₁ + L₂ * e) ^ K * 9 ^ (L₁ * (R - 1)) * (2 ^ (2 * H)) ^ (L₂ * (R - 1))) ^ (K * R) := by
  refine natAbs_det_le_factorial_mul_pow _ _ fun idx col => ?_
  dsimp only [twoAdicLaurentMatrix, Matrix.of_apply]
  have ⟨hi, hj⟩ := hrows idx
  have hR_pos : 0 < R := by
    by_contra h0; push Not at h0
    have : R = 0 := by omega
    subst this; exact Fin.elim0 (col.cast (by simp))
  have hs_lt : col.val % R < R := Nat.mod_lt col.val hR_pos
  have hk_le : col.val / R ≤ K := by
    by_cases hK : K = 0
    · subst hK; exact Fin.elim0 (col.cast (by simp))
    · exact (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))).le
  have hc_le : ((rows idx).1 + (rows idx).2 * e).choose (col.val / R) ≤ (L₁ + L₂ * e) ^ K := by
    have h1 := nat_choose_le_pow ((rows idx).1 + (rows idx).2 * e) (col.val / R)
    have hx : (rows idx).1 + (rows idx).2 * e ≤ L₁ + L₂ * e := by nlinarith
    exact h1.trans ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hL_pos hk_le))
  have h9_le : 9 ^ ((rows idx).1 * (col.val % R)) ≤ 9 ^ (L₁ * (R - 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hi (by omega))
  have hbr_le : (r.natAbs ^ 2) ^ ((rows idx).2 * (col.val % R)) *
        (b.natAbs ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R)) ≤
      (2 ^ (2 * H)) ^ (L₂ * (R - 1)) := by
    have hsq_r : r.natAbs ^ 2 ≤ 2 ^ (2 * H) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hr_lt.le 2
    have hsq_b : b.natAbs ^ 2 ≤ 2 ^ (2 * H) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hb_lt.le 2
    calc (r.natAbs ^ 2) ^ ((rows idx).2 * (col.val % R)) *
            (b.natAbs ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))
        ≤ (2 ^ (2 * H)) ^ ((rows idx).2 * (col.val % R)) *
            (2 ^ (2 * H)) ^ ((rows idx).2 * (R - 1 - col.val % R)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hsq_r _) (Nat.pow_le_pow_left hsq_b _)
      _ = (2 ^ (2 * H)) ^ ((rows idx).2 * (R - 1)) := by
          rw [← pow_add]; congr 1; rw [← mul_add]; congr 1; omega
      _ ≤ (2 ^ (2 * H)) ^ (L₂ * (R - 1)) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) (Nat.mul_le_mul_right _ hj)
  have hna : (((rows idx).1 + (rows idx).2 * e).choose (col.val / R) : ℤ).natAbs *
        ((9 : ℤ) ^ ((rows idx).1 * (col.val % R))).natAbs *
        ((r ^ 2) ^ ((rows idx).2 * (col.val % R))).natAbs *
        ((b ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))).natAbs =
      ((rows idx).1 + (rows idx).2 * e).choose (col.val / R) *
        9 ^ ((rows idx).1 * (col.val % R)) *
        ((r.natAbs ^ 2) ^ ((rows idx).2 * (col.val % R)) *
          (b.natAbs ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))) := by
    simp only [Int.natAbs_pow, Int.natAbs_natCast]; ring
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hna]
  exact Nat.mul_le_mul (Nat.mul_le_mul hc_le h9_le) hbr_le

lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [Real.log_two_gt_d9]

lemma R_param_upper_of_bounds {X a c : ℝ} {m₀ : ℕ}
    (hX : 4 ≤ X) (ha : 0 ≤ a)
    (hm0 : (m₀ : ℝ) ≤ c * Real.log 4)
    (ha_le : a / Real.log 2 + 1 ≤ c) :
    (max m₀ (Nat.ceil (a * Real.log X / Real.log 2)) : ℝ) ≤ c * Real.log X := by
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL4 : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hLX1 : (1 : ℝ) < Real.log X := lt_of_lt_of_le log_four_gt_one hL4
  have hc_nn : 0 ≤ c := le_trans (by positivity) ha_le
  refine max_le (hm0.trans (mul_le_mul_of_nonneg_left hL4 hc_nn)) ?_
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a * Real.log X / Real.log 2)).le
  have h1 : a * Real.log X / Real.log 2 + 1 ≤ (a / Real.log 2 + 1) * Real.log X := by
    have heq : a * Real.log X / Real.log 2 = a / Real.log 2 * Real.log X := by ring
    nlinarith only [heq, hLX1]
  exact hceil.trans (h1.trans (mul_le_mul_of_nonneg_right ha_le (by linarith)))

lemma det_arch_lt_val_bound_of_log_sum {detNat K R L₁ L₂ H : ℕ} {B_base : ℝ}
    (hK : 1 ≤ K) (hR : 2 ≤ R) (hB : 0 < B_base)
    (harch : (detNat : ℝ) ≤ (K * R).factorial *
      (B_base ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
        ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ^ (K * R))
    (hlog_sum :
      Real.log (K * R : ℝ) + (K : ℝ) * Real.log B_base +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 <
      3 * ((K * (R - 1) : ℕ) : ℝ) ^ 2 / (2 * (K * R : ℝ)) * Real.log 2) :
    detNat < 2 ^ (3 * (K * (R - 1)) * (K * (R - 1) + 1) / 2) := by
  let M_cnt := K * (R - 1)
  by_contra hge; push Not at hge
  have hdet_pos : 0 < detNat := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hge
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hKR_pos : (0 : ℝ) < (K * R : ℝ) := by positivity
  have hRm1_r : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; simp
  have hfac_le : ((K * R).factorial : ℝ) ≤ ((K : ℝ) * (R : ℝ)) ^ (K * R) := by
    simpa [Nat.cast_mul] using
      (show ((K * R).factorial : ℝ) ≤ ((K * R : ℕ) : ℝ) ^ (K * R) by
        exact_mod_cast Nat.factorial_le_pow (K * R))
  have hrhs_log : Real.log (detNat : ℝ) ≤
      (K * R : ℝ) * (Real.log (K * R : ℝ) + (K : ℝ) * Real.log B_base +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by
    have h1 : (detNat : ℝ) ≤
        ((K * R : ℝ) * (B_base ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) ^ (K * R) := by
      rw [mul_pow]
      exact harch.trans (mul_le_mul_of_nonneg_right hfac_le (by positivity))
    have hlog := Real.log_le_log (by exact_mod_cast hdet_pos) h1
    rw [Real.log_pow] at hlog; push_cast at hlog
    have hlog_prod : Real.log ((K * R : ℝ) * (B_base ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) =
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log B_base +
          (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 := by
      have hl1 := Real.log_mul (by positivity : ((K : ℝ) * (R : ℝ)) ≠ 0)
        (by positivity : (B_base ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ≠ 0)
      have hl2 := Real.log_mul (by positivity : (B_base ^ K * (9 : ℝ) ^ (L₁ * (R - 1))) ≠ 0)
        (by positivity : (((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ≠ 0)
      have hl3 := Real.log_mul (by positivity : (B_base ^ K) ≠ 0)
        (by positivity : ((9 : ℝ) ^ (L₁ * (R - 1))) ≠ 0)
      rw [hl1, hl2, hl3, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; rw [hRm1_r]; ring
    rwa [hlog_prod] at hlog
  have hlhs_log :
      (3 * (M_cnt : ℝ) ^ 2 / 2) * Real.log 2 ≤ Real.log (detNat : ℝ) := by
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast hge : ((2 : ℝ) ^ (3 * M_cnt * (M_cnt + 1) / 2)) ≤ (detNat : ℝ))
    rw [Real.log_pow] at hlog
    have heven : 2 ∣ 3 * M_cnt * (M_cnt + 1) := by
      rcases Nat.even_or_odd M_cnt with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨3 * k * (M_cnt + 1), by rw [hk]; ring⟩
      · exact ⟨3 * M_cnt * (k + 1), by rw [hk]; ring⟩
    have hm_r : 2 * ((3 * M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) =
        3 * (M_cnt : ℝ) * ((M_cnt : ℝ) + 1) := by exact_mod_cast Nat.mul_div_cancel' heven
    have hle : 3 * (M_cnt : ℝ) ^ 2 / 2 ≤ ((3 * M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) := by
      nlinarith only [hm_r, show (0 : ℝ) ≤ (M_cnt : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_right hle hlog2_pos.le).trans hlog
  have hlt := mul_lt_mul_of_pos_left hlog_sum hKR_pos
  have hcancel : (K * R : ℝ) * (3 * (M_cnt : ℝ) ^ 2 / (2 * (K * R : ℝ)) * Real.log 2) =
      (3 * (M_cnt : ℝ) ^ 2 / 2) * Real.log 2 := by field_simp [hKR_pos.ne']
  rw [hcancel] at hlt
  linarith only [hlhs_log, hrhs_log, hlt]

end

end CollatzAnalytic.TwoAdicLaurentDetValuationBase

/- APAF Bioinformatics | TwoAdicLaurentDetValuationBase.lean | Approved | 2026-12-20 -/
