/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Sharp Chebyshev `lcm(1..n)` Cascade: Binomial & Factorial Splitters (Base 1A)

Extracted pure `ℕ` binomial max-term inequalities and list factorial product splitters for
`CollatzAnalytic.LcmBoundChebyshev` (same `CollatzAnalytic` namespace for exact API parity).
-/

namespace CollatzAnalytic


/-! ## 1. Pure `ℕ` Binomial Max-Term & List Factorial Splitters -/

private theorem mul_choose_succ_eq {N m : ℕ} (hm : m < N) :
    (m + 1) * N.choose (m + 1) = (N - m) * N.choose m := by
  have hpos : 0 < m.factorial * (N - (m + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.le_antisymm <;> refine Nat.le_of_mul_le_mul_right ?_ hpos
  · have hL : (m + 1) * N.choose (m + 1) * (m.factorial * (N - (m + 1)).factorial) =
        N.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ N)
      rw [Nat.factorial_succ] at hc
      linarith [hc]
    have hR : (N - m) * N.choose m * (m.factorial * (N - (m + 1)).factorial) = N.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ N)
      have hfac : (N - m).factorial = (N - m) * (N - (m + 1)).factorial := by
        rw [show N - m = (N - (m + 1)) + 1 by omega, Nat.factorial_succ]
      rw [hfac] at hc
      linarith [hc]
    rw [hL, hR]
  · have hL : (m + 1) * N.choose (m + 1) * (m.factorial * (N - (m + 1)).factorial) =
        N.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ N)
      rw [Nat.factorial_succ] at hc
      linarith [hc]
    have hR : (N - m) * N.choose m * (m.factorial * (N - (m + 1)).factorial) = N.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ N)
      have hfac : (N - m).factorial = (N - m) * (N - (m + 1)).factorial := by
        rw [show N - m = (N - (m + 1)) + 1 by omega, Nat.factorial_succ]
      rw [hfac] at hc
      linarith [hc]
    rw [hL, hR]

private theorem choose_term_asc {N K B C m : ℕ} (hKN : K ≤ N) (hNB : B * (N - K) = C * K)
    (hm : m < K) :
    B ^ m * C ^ (N - m) * N.choose m ≤
      B ^ (m + 1) * C ^ (N - (m + 1)) * N.choose (m + 1) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
  have h_ch := mul_choose_succ_eq (by omega : m < N)
  have hC : C ^ (N - m) = C ^ (N - (m + 1)) * C := by
    rw [← pow_succ]; congr 1; omega
  have hBC : C * (m + 1) ≤ B * (N - m) := by
    have h1 : C * (m + 1) ≤ C * K := Nat.mul_le_mul_left C hm
    have h2 : B * (N - K) ≤ B * (N - m) := Nat.mul_le_mul_left B (by omega)
    omega
  calc (m + 1) * (B ^ m * C ^ (N - m) * N.choose m)
      = B ^ m * C ^ (N - (m + 1)) * (C * (m + 1)) * N.choose m := by rw [hC]; ring
    _ ≤ B ^ m * C ^ (N - (m + 1)) * (B * (N - m)) * N.choose m := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBC)
    _ = B ^ (m + 1) * C ^ (N - (m + 1)) * ((N - m) * N.choose m) := by
        rw [pow_succ]; ring
    _ = (m + 1) * (B ^ (m + 1) * C ^ (N - (m + 1)) * N.choose (m + 1)) := by
        rw [← h_ch]; ring

private theorem choose_term_desc {N K B C m : ℕ} (hNB : B * (N - K) = C * K)
    (hKm : K ≤ m) (hmN : m < N) :
    B ^ (m + 1) * C ^ (N - (m + 1)) * N.choose (m + 1) ≤
      B ^ m * C ^ (N - m) * N.choose m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
  have h_ch := mul_choose_succ_eq hmN
  have hC : C ^ (N - m) = C ^ (N - (m + 1)) * C := by
    rw [← pow_succ]; congr 1; omega
  have hBC : B * (N - m) ≤ C * (m + 1) := by
    have h1 : B * (N - m) ≤ B * (N - K) := Nat.mul_le_mul_left B (by omega)
    have h2 : C * K ≤ C * (m + 1) := Nat.mul_le_mul_left C (by omega)
    omega
  calc (m + 1) * (B ^ (m + 1) * C ^ (N - (m + 1)) * N.choose (m + 1))
      = B ^ (m + 1) * C ^ (N - (m + 1)) * ((N - m) * N.choose m) := by
        rw [mul_left_comm, h_ch]
    _ = B ^ m * C ^ (N - (m + 1)) * (B * (N - m)) * N.choose m := by
        rw [pow_succ]; ring
    _ ≤ B ^ m * C ^ (N - (m + 1)) * (C * (m + 1)) * N.choose m := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBC)
    _ = (m + 1) * (B ^ m * C ^ (N - m) * N.choose m) := by rw [hC]; ring

/-- 1D binomial max-term inequality in pure `ℕ`. -/
theorem pow_le_succ_mul_choose {A B : ℕ} (hBA : B < A) (T : ℕ) :
    A ^ (A * T) ≤ (A * T + 1) * (A * T).choose (B * T) * B ^ (B * T) * (A - B) ^ ((A - B) * T) := by
  set N := A * T
  set K := B * T
  set C := A - B
  have hKN : K ≤ N := Nat.mul_le_mul_right T (le_of_lt hBA)
  have hsub : N - K = C * T := (Nat.sub_mul A B T).symm
  have hNB : B * (N - K) = C * K := by
    rw [hsub]; dsimp [K]; ring
  have hsum : A ^ N = ∑ i ∈ Finset.range (N + 1), B ^ i * C ^ (N - i) * N.choose i := by
    rw [show A = B + C from (Nat.add_sub_cancel' (le_of_lt hBA)).symm, add_pow]
    simp only [Nat.cast_id]
  have hle_left : ∀ d i, i + d = K →
      B ^ i * C ^ (N - i) * N.choose i ≤ B ^ K * C ^ (N - K) * N.choose K := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have : i = K := by omega
      subst this; exact le_rfl
    | succ d ih =>
      intro i hi
      have h_asc := choose_term_asc hKN hNB (by omega : i < K)
      exact le_trans h_asc (ih (i + 1) (by omega))
  have hle_right : ∀ d i, K + d = i → i ≤ N →
      B ^ i * C ^ (N - i) * N.choose i ≤ B ^ K * C ^ (N - K) * N.choose K := by
    intro d
    induction d with
    | zero =>
      intro i hi _
      have : i = K := by omega
      subst this; exact le_rfl
    | succ d ih =>
      intro i hi hiN
      subst hi
      have h_desc := choose_term_desc hNB (by omega : K ≤ K + d) (by omega : K + d < N)
      have h_prev := ih (K + d) rfl (by omega)
      rw [show K + (d + 1) = K + d + 1 by omega]
      exact le_trans h_desc h_prev
  have h_all : ∀ i ∈ Finset.range (N + 1),
      B ^ i * C ^ (N - i) * N.choose i ≤ B ^ K * C ^ (N - K) * N.choose K := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases le_or_gt i K with h | h
    · exact hle_left (K - i) i (by omega)
    · exact hle_right (i - K) i (by omega) hiN
  rw [hsum]
  have hcard := Finset.sum_le_card_nsmul (Finset.range (N + 1))
    (fun i => B ^ i * C ^ (N - i) * N.choose i) (B ^ K * C ^ (N - K) * N.choose K) h_all
  rw [Finset.card_range, smul_eq_mul] at hcard
  rw [← hsub]
  calc ∑ i ∈ Finset.range (N + 1), B ^ i * C ^ (N - i) * N.choose i
      ≤ (N + 1) * (B ^ K * C ^ (N - K) * N.choose K) := hcard
    _ = (N + 1) * N.choose K * B ^ K * C ^ (N - K) := by ring

theorem pow_mul_fact_le {A B : ℕ} (hBA : B < A) (T : ℕ) :
    A ^ (A * T) * ((B * T).factorial * ((A - B) * T).factorial) ≤
      (A * T + 1) * (A * T).factorial * (B ^ (B * T) * (A - B) ^ ((A - B) * T)) := by
  have h1 := pow_le_succ_mul_choose hBA T
  have h2 := Nat.mul_le_mul_right ((B * T).factorial * ((A - B) * T).factorial) h1
  have hsub : A * T - B * T = (A - B) * T := (Nat.sub_mul A B T).symm
  have h_ch : (A * T).choose (B * T) * (B * T).factorial * ((A - B) * T).factorial =
      (A * T).factorial := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right T (le_of_lt hBA))
  calc A ^ (A * T) * ((B * T).factorial * ((A - B) * T).factorial)
      ≤ ((A * T + 1) * (A * T).choose (B * T) * B ^ (B * T) * (A - B) ^ ((A - B) * T)) *
          ((B * T).factorial * ((A - B) * T).factorial) := h2
    _ = (A * T + 1) * ((A * T).choose (B * T) * (B * T).factorial * ((A - B) * T).factorial) *
          (B ^ (B * T) * (A - B) ^ ((A - B) * T)) := by ring
    _ = (A * T + 1) * (A * T).factorial * (B ^ (B * T) * (A - B) ^ ((A - B) * T)) := by
        rw [h_ch]

theorem fact_mul_pow_le (B C T : ℕ) :
    ((B + C) * T).factorial * (B ^ (B * T) * C ^ (C * T)) ≤
      (B + C) ^ ((B + C) * T) * ((B * T).factorial * (C * T).factorial) := by
  set N := (B + C) * T
  set K := B * T
  have hKN : K ≤ N := by dsimp [N, K]; nlinarith
  have hsub : N - K = C * T := by dsimp [N, K]; rw [add_mul]; omega
  have h_term : B ^ K * C ^ (N - K) * N.choose K ≤ (B + C) ^ N := by
    rw [add_pow]
    exact Finset.single_le_sum (f := fun i => B ^ i * C ^ (N - i) * N.choose i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have h_mul := Nat.mul_le_mul_right (K.factorial * (N - K).factorial) h_term
  have h_ch := Nat.choose_mul_factorial_mul_factorial hKN
  rw [hsub] at h_mul h_ch
  calc N.factorial * (B ^ K * C ^ (C * T))
      = (B ^ K * C ^ (C * T)) * (N.choose K * K.factorial * (C * T).factorial) := by
        rw [h_ch]; ring
    _ = (B ^ K * C ^ (C * T) * N.choose K) * (K.factorial * (C * T).factorial) := by ring
    _ ≤ (B + C) ^ N * (K.factorial * (C * T).factorial) := h_mul

def listFactProd (Ks : List ℕ) (T : ℕ) : ℕ :=
  Ks.foldr (fun k acc => (k * T).factorial * acc) 1

def listSelfPow (Ks : List ℕ) : ℕ :=
  Ks.foldr (fun k acc => k ^ k * acc) 1

theorem listSelfPow_pos (Ks : List ℕ) : 0 < listSelfPow Ks := by
  induction Ks with
  | nil => simp [listSelfPow]
  | cons k rest ih =>
    change 0 < k ^ k * listSelfPow rest
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using ih
    · exact Nat.mul_pos (Nat.pow_pos hk) ih

theorem fact_mul_listSelfPow_le (Ms : List ℕ) (T : ℕ) :
    (Ms.sum * T).factorial * (listSelfPow Ms) ^ T ≤
      Ms.sum ^ (Ms.sum * T) * listFactProd Ms T := by
  induction Ms with
  | nil => simp [listFactProd, listSelfPow]
  | cons m rest ih =>
    have hm_pow : (m ^ m) ^ T = m ^ (m * T) := by rw [← pow_mul]
    rcases Nat.eq_zero_or_pos rest.sum with h0 | _hpos
    · have hrest : listFactProd rest T = 1 := by
        clear ih
        induction rest with
        | nil => simp [listFactProd]
        | cons r rs ihr =>
          simp only [List.sum_cons] at h0
          have hr0 : r = 0 := by omega
          have hrs0 : rs.sum = 0 := by omega
          subst hr0
          dsimp only [listFactProd]
          rw [List.foldr_cons, zero_mul, Nat.factorial_zero, one_mul]
          exact ihr hrs0
      have hsp : listSelfPow rest = 1 := by
        clear ih hrest
        induction rest with
        | nil => simp [listSelfPow]
        | cons r rs ihr =>
          simp only [List.sum_cons] at h0
          have hr0 : r = 0 := by omega
          have hrs0 : rs.sum = 0 := by omega
          subst hr0
          dsimp only [listSelfPow]
          rw [List.foldr_cons, pow_zero, one_mul]
          exact ihr hrs0
      simp only [List.sum_cons]
      change ((m + rest.sum) * T).factorial * (m ^ m * listSelfPow rest) ^ T ≤
        (m + rest.sum) ^ ((m + rest.sum) * T) * ((m * T).factorial * listFactProd rest T)
      rw [h0, add_zero, hrest, hsp, mul_one, mul_one, hm_pow, mul_comm]
    · have h1 := fact_mul_pow_le m rest.sum T
      have h_mul := Nat.mul_le_mul h1 ih
      have h_cancel : 0 < rest.sum ^ (rest.sum * T) * (rest.sum * T).factorial :=
        Nat.mul_pos (Nat.pow_pos _hpos) (Nat.factorial_pos _)
      simp only [List.sum_cons]
      change ((m + rest.sum) * T).factorial * (m ^ m * listSelfPow rest) ^ T ≤
        (m + rest.sum) ^ ((m + rest.sum) * T) * ((m * T).factorial * listFactProd rest T)
      rw [mul_pow, hm_pow]
      apply Nat.le_of_mul_le_mul_left _ h_cancel
      calc (rest.sum ^ (rest.sum * T) * (rest.sum * T).factorial) *
              (((m + rest.sum) * T).factorial * (m ^ (m * T) * (listSelfPow rest) ^ T))
          = (((m + rest.sum) * T).factorial * (m ^ (m * T) * rest.sum ^ (rest.sum * T))) *
              ((rest.sum * T).factorial * (listSelfPow rest) ^ T) := by ring
        _ ≤ ((m + rest.sum) ^ ((m + rest.sum) * T) * ((m * T).factorial * (rest.sum * T).factorial)) *
              (rest.sum ^ (rest.sum * T) * listFactProd rest T) := h_mul
        _ = (rest.sum ^ (rest.sum * T) * (rest.sum * T).factorial) *
              ((m + rest.sum) ^ ((m + rest.sum) * T) * ((m * T).factorial * listFactProd rest T)) := by
            ring

theorem sum_pow_mul_listFactProd_le :
    ∀ (Ks : List ℕ), Ks ≠ [] → (∀ k ∈ Ks, 0 < k) → ∀ T : ℕ,
      Ks.sum ^ (Ks.sum * T) * listFactProd Ks T ≤
        (Ks.sum * T + 1) ^ (Ks.length - 1) * (Ks.sum * T).factorial * (listSelfPow Ks) ^ T
  | [], hne, _, _ => absurd rfl hne
  | [k], _, _, T => by
    simp [listFactProd, listSelfPow, pow_mul, mul_comm]
  | k :: k2 :: rest, _, hpos, T => by
    have hk_pos : 0 < k := hpos k (by simp)
    have hk2 : 0 < k2 := hpos k2 (by simp)
    set tail := k2 :: rest
    have htail_ne : tail ≠ [] := by simp [tail]
    have htail_mem : ∀ x ∈ tail, 0 < x := fun x hx => hpos x (by simp [tail, hx])
    have htail_pos : 0 < tail.sum := by
      simp only [tail, List.sum_cons]; omega
    have ih := sum_pow_mul_listFactProd_le tail htail_ne htail_mem T
    set A := k + tail.sum
    have hk_lt_A : k < A := by dsimp [A]; omega
    have hstep := pow_mul_fact_le hk_lt_A T
    have hsub : A - k = tail.sum := by dsimp [A]; omega
    rw [hsub] at hstep
    have h_mul := Nat.mul_le_mul hstep ih
    have h_succ_mono : (tail.sum * T + 1) ^ (tail.length - 1) ≤ (A * T + 1) ^ (tail.length - 1) :=
      Nat.pow_le_pow_left (by dsimp [A]; nlinarith) _
    have h_cancel : 0 < (tail.sum * T).factorial * tail.sum ^ (tail.sum * T) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos htail_pos)
    have hk_pow : k ^ (k * T) = (k ^ k) ^ T := by rw [← pow_mul]
    simp only [List.sum_cons, List.length_cons, listFactProd, listSelfPow, List.foldr_cons]
    change A ^ (A * T) * ((k * T).factorial * listFactProd tail T) ≤
      (A * T + 1) ^ tail.length * (A * T).factorial * ((k ^ k * listSelfPow tail) ^ T)
    rw [mul_pow, ← hk_pow]
    apply Nat.le_of_mul_le_mul_left _ h_cancel
    have h_len : tail.length = (tail.length - 1) + 1 := by
      have : 1 ≤ tail.length := by simp [tail]
      omega
    calc ((tail.sum * T).factorial * tail.sum ^ (tail.sum * T)) *
            (A ^ (A * T) * ((k * T).factorial * listFactProd tail T))
        = (A ^ (A * T) * ((k * T).factorial * (tail.sum * T).factorial)) *
            (tail.sum ^ (tail.sum * T) * listFactProd tail T) := by ring
      _ ≤ ((A * T + 1) * (A * T).factorial * (k ^ (k * T) * tail.sum ^ (tail.sum * T))) *
            ((tail.sum * T + 1) ^ (tail.length - 1) * (tail.sum * T).factorial *
              (listSelfPow tail) ^ T) := h_mul
      _ ≤ ((A * T + 1) * (A * T).factorial * (k ^ (k * T) * tail.sum ^ (tail.sum * T))) *
            ((A * T + 1) ^ (tail.length - 1) * (tail.sum * T).factorial *
              (listSelfPow tail) ^ T) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_succ_mono)
      _ = ((tail.sum * T).factorial * tail.sum ^ (tail.sum * T)) *
            ((A * T + 1) ^ ((tail.length - 1) + 1) * (A * T).factorial *
              (k ^ (k * T) * (listSelfPow tail) ^ T)) := by
          rw [pow_succ]; ring
      _ = ((tail.sum * T).factorial * tail.sum ^ (tail.sum * T)) *
            ((A * T + 1) ^ tail.length * (A * T).factorial *
              (k ^ (k * T) * (listSelfPow tail) ^ T)) := by rw [← h_len]

theorem chebyshev_listFactProd_le {Ks Ms : List ℕ} (hne : Ks ≠ []) (hpos : ∀ k ∈ Ks, 0 < k)
    (hsum : Ks.sum = Ms.sum) (hsum_pos : 0 < Ks.sum) {R : ℕ}
    (hR : listSelfPow Ks = R * listSelfPow Ms) (T : ℕ) :
    listFactProd Ks T ≤ (Ks.sum * T + 1) ^ (Ks.length - 1) * R ^ T * listFactProd Ms T := by
  have h1 := sum_pow_mul_listFactProd_le Ks hne hpos T
  have h2 := fact_mul_listSelfPow_le Ms T
  rw [← hsum] at h2
  have h_mul := Nat.mul_le_mul h1 h2
  have h_cancel : 0 < Ks.sum ^ (Ks.sum * T) * (Ks.sum * T).factorial * (listSelfPow Ms) ^ T :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hsum_pos) (Nat.factorial_pos _))
      (Nat.pow_pos (listSelfPow_pos Ms))
  apply Nat.le_of_mul_le_mul_left _ h_cancel
  calc (Ks.sum ^ (Ks.sum * T) * (Ks.sum * T).factorial * (listSelfPow Ms) ^ T) * listFactProd Ks T
      = (Ks.sum ^ (Ks.sum * T) * listFactProd Ks T) *
          ((Ks.sum * T).factorial * (listSelfPow Ms) ^ T) := by ring
    _ ≤ ((Ks.sum * T + 1) ^ (Ks.length - 1) * (Ks.sum * T).factorial * (listSelfPow Ks) ^ T) *
          (Ks.sum ^ (Ks.sum * T) * listFactProd Ms T) := h_mul
    _ = (Ks.sum ^ (Ks.sum * T) * (Ks.sum * T).factorial * (listSelfPow Ms) ^ T) *
          ((Ks.sum * T + 1) ^ (Ks.length - 1) * R ^ T * listFactProd Ms T) := by
        rw [hR, mul_pow]; ring

end CollatzAnalytic

-- APAF Bioinformatics | LcmBoundChebyshevFactBase.lean | Approved | 2026-12-26
