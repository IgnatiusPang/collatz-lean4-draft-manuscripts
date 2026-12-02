import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import CollatzAnalytic.LcmBoundSharp
import CollatzAnalytic.LcmBase291Cert

/-!
# Phase 52A: Sharp Chebyshev `lcm(1..n)` Cascade (`2.91 ^ n`)

Proves the unconditional bound
`lcmUpTo n ≤ 11801 ^ 1525 * (291 / 100) ^ n` for all `n : ℕ`,
via a zero-`ofReduceBool`, zero-Stirling two-gear algebraic Chebyshev factorial-quotient engine:

1. **Pure `ℕ` 1D Binomial Max-Term & List Factorial Splitters:**
   Bounds arbitrary balanced list factorial quotients
   `∏ (K_i * T)! / ∏ (M_j * T)! ≤ (W * T + 1)^(|K|-1) * R^T` purely in `ℕ`.
2. **Parametric Chebyshev `lcmUpTo` Divisibility:**
   Via Legendre's formula (`Nat.factorization_factorial`) and period-`L` floor-sum periodicity,
   any certified divisor configuration satisfies `lcmUpTo n ∣ lcmUpTo (n / M₁) * F(n)`.
3. **Gear 1 (`L = 42, M₁ = 42` → base `31 / 10`) & Gear 2 (`L = 1260, M₁ = 84` → base `291 / 100`):**
   Upgrades `LcmBoundSharp`'s `(18 / 5) ^ n` cleanly to `(291 / 100) ^ n` using monotone
   round-up `T := (n + L - 1) / L`.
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

theorem listFactProd_pos (Ks : List ℕ) (T : ℕ) : 0 < listFactProd Ks T := by
  induction Ks with
  | nil => simp [listFactProd]
  | cons k rest ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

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

/-! ## 2. Parametric Chebyshev `lcmUpTo` Divisibility -/

def divFloorSum (ds : List ℕ) (u : ℕ) : ℕ :=
  (ds.map (u / ·)).sum

def factDivProd (ds : List ℕ) (n : ℕ) : ℕ :=
  (ds.map (fun d => (n / d).factorial)).prod

theorem factDivProd_pos (ds : List ℕ) (n : ℕ) : 0 < factDivProd ds n := by
  induction ds with
  | nil => simp [factDivProd]
  | cons d rest ih =>
    simp only [factDivProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem factDivProd_mul_eq_listFactProd (ds : List ℕ) (L T : ℕ) (hdvd : ∀ d ∈ ds, d ∣ L) :
    factDivProd ds (L * T) = listFactProd (ds.map (L / ·)) T := by
  induction ds with
  | nil => simp [factDivProd, listFactProd]
  | cons d rest ih =>
    have hd : d ∣ L := hdvd d (by simp)
    have h_div : L * T / d = L / d * T := by
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp
      · obtain ⟨k, hk⟩ := hd
        subst hk
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0]
    simp only [factDivProd, List.map_cons, List.prod_cons, listFactProd, List.foldr_cons]
    rw [h_div]
    congr 1
    exact ih (fun x hx => hdvd x (by simp [hx]))

theorem factor_div_eq_div_factor (n d q : ℕ) : (n / d) / q = (n / q) / d := by
  rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]

theorem factDivProd_factorization {p : ℕ} (hp : p.Prime) (ds : List ℕ) (n : ℕ) :
    (factDivProd ds n).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), divFloorSum ds (n / p ^ i) := by
  induction ds with
  | nil => simp [factDivProd, divFloorSum]
  | cons d rest ih =>
    have h1 : (n / d).factorial ≠ 0 := Nat.factorial_ne_zero _
    have h2 : factDivProd rest n ≠ 0 := (factDivProd_pos rest n).ne'
    change ((n / d).factorial * factDivProd rest n).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (divFloorSum (d :: rest) (n / p ^ i))
    rw [Nat.factorization_mul h1 h2, Finsupp.add_apply, ih]
    have hlog : Nat.log p (n / d) < Nat.log p n + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self n d))
    rw [Nat.factorization_factorial hp hlog]
    simp only [divFloorSum, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact factor_div_eq_div_factor n d (p ^ i)

def chebyshevRangeOk (M1 : ℕ) (pos neg : List ℕ) (u : ℕ) : Bool :=
  decide (divFloorSum neg u ≤ divFloorSum pos u) &&
  if 1 ≤ u ∧ u < M1 then decide (divFloorSum neg u + 1 ≤ divFloorSum pos u) else true

def chebyshevValidB (L M1 : ℕ) (pos neg : List ℕ) : Bool :=
  decide (0 < L) && decide (0 < M1) && decide (M1 ≤ L) &&
  pos.all (fun d => decide (0 < d) && (L % d == 0)) &&
  neg.all (fun d => decide (0 < d) && (L % d == 0)) &&
  (divFloorSum pos L == divFloorSum neg L) &&
  (List.range L).all (chebyshevRangeOk M1 pos neg)

def checkChebRange (M1 : ℕ) (pos neg : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, 0 => true
  | 0, _, _ + 1 => false
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => chebyshevRangeOk M1 pos neg lo
  | fuel + 1, lo, n + 2 =>
    let half := (n + 2) / 2
    checkChebRange M1 pos neg fuel lo half &&
      checkChebRange M1 pos neg fuel (lo + half) (n + 2 - half)

theorem checkChebRange_sound (M1 : ℕ) (pos neg : List ℕ) :
    ∀ fuel lo len, checkChebRange M1 pos neg fuel lo len = true →
      ∀ u, lo ≤ u → u < lo + len → chebyshevRangeOk M1 pos neg u = true
  | 0, _, 0, _, u, hlo, hu => by omega
  | 0, _, _ + 1, hck, _, _, _ => by simp [checkChebRange] at hck
  | _ + 1, _, 0, _, u, hlo, hu => by omega
  | _ + 1, lo, 1, hck, u, hlo, hu => by
    have : u = lo := by omega
    subst this
    exact hck
  | fuel + 1, lo, n + 2, hck, u, hlo, hu => by
    simp only [checkChebRange, Bool.and_eq_true] at hck
    rcases lt_or_ge u (lo + (n + 2) / 2) with hleft | hright
    · exact checkChebRange_sound M1 pos neg fuel lo ((n + 2) / 2) hck.1 u hlo hleft
    · exact checkChebRange_sound M1 pos neg fuel (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2)
        hck.2 u hright (by omega)

theorem divFloorSum_add_period (ds : List ℕ) (L u q : ℕ) (hdvd : ∀ d ∈ ds, 0 < d ∧ d ∣ L) :
    divFloorSum ds (u + L * q) = divFloorSum ds u + q * divFloorSum ds L := by
  induction ds with
  | nil => simp [divFloorSum]
  | cons d rest ih =>
    obtain ⟨hd0, hdiv⟩ := hdvd d (by simp)
    obtain ⟨k, hk⟩ := hdiv
    have h_head : (u + L * q) / d = u / d + q * (L / d) := by
      rw [hk, Nat.mul_div_cancel_left _ hd0, show d * k * q = (k * q) * d by ring,
        Nat.add_mul_div_right _ _ hd0]
      ring
    have h_rest := ih (fun x hx => hdvd x (by simp [hx]))
    change (u + L * q) / d + divFloorSum rest (u + L * q) =
      u / d + divFloorSum rest u + q * (L / d + divFloorSum rest L)
    rw [h_head, h_rest]
    ring

theorem chebyshevValidB_props {L M1 : ℕ} {pos neg : List ℕ}
    (hv : chebyshevValidB L M1 pos neg = true) :
    0 < L ∧ 0 < M1 ∧ M1 ≤ L ∧
    (∀ d ∈ pos, 0 < d ∧ d ∣ L) ∧
    (∀ d ∈ neg, 0 < d ∧ d ∣ L) ∧
    (∀ u : ℕ, divFloorSum neg u ≤ divFloorSum pos u) ∧
    (∀ u : ℕ, 1 ≤ u → u < M1 → divFloorSum neg u + 1 ≤ divFloorSum pos u) := by
  unfold chebyshevValidB at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hL, hM1⟩, hML⟩, hpos_m⟩, hneg_m⟩, hsum⟩, hrange⟩
  have hpos_d : ∀ d ∈ pos, 0 < d ∧ d ∣ L := fun d hd => by
    have hm := hpos_m d hd
    exact ⟨hm.1, Nat.dvd_of_mod_eq_zero hm.2⟩
  have hneg_d : ∀ d ∈ neg, 0 < d ∧ d ∣ L := fun d hd => by
    have hm := hneg_m d hd
    exact ⟨hm.1, Nat.dvd_of_mod_eq_zero hm.2⟩
  have h_small : ∀ u < L, divFloorSum neg u ≤ divFloorSum pos u := by
    intro u hu
    have hr := hrange u (List.mem_range.mpr hu)
    unfold chebyshevRangeOk at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1
  have h_mid : ∀ u, 1 ≤ u → u < M1 → divFloorSum neg u + 1 ≤ divFloorSum pos u := by
    intro u hu1 huM
    have huL : u < L := lt_of_lt_of_le huM hML
    have hr := hrange u (List.mem_range.mpr huL)
    unfold chebyshevRangeOk at hr
    have hite : (if 1 ≤ u ∧ u < M1 then decide (divFloorSum neg u + 1 ≤ divFloorSum pos u) else true) =
        decide (divFloorSum neg u + 1 ≤ divFloorSum pos u) :=
      ite_eq_left_of_eq_true _ _ (eq_true (And.intro hu1 huM))
    rw [hite] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.2
  have h_all : ∀ u : ℕ, divFloorSum neg u ≤ divFloorSum pos u := by
    intro u
    have hu_eq : u = u % L + L * (u / L) := by
      have hdm := Nat.div_add_mod u L
      omega
    rw [hu_eq, divFloorSum_add_period pos L _ _ hpos_d,
      divFloorSum_add_period neg L _ _ hneg_d, hsum]
    exact Nat.add_le_add_right (h_small (u % L) (Nat.mod_lt u hL)) _
  exact ⟨hL, hM1, hML, hpos_d, hneg_d, h_all, h_mid⟩

theorem factDivProd_neg_dvd_pos {pos neg : List ℕ}
    (h_all : ∀ u : ℕ, divFloorSum neg u ≤ divFloorSum pos u) (n : ℕ) :
    factDivProd neg n ∣ factDivProd pos n := by
  refine (Nat.factorization_le_iff_dvd (factDivProd_pos neg n).ne' (factDivProd_pos pos n).ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · rw [factDivProd_factorization hp neg n, factDivProd_factorization hp pos n]
    exact Finset.sum_le_sum (fun i _ => h_all _)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem sum_sub_eq_sub_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  have hadd : (∑ i ∈ s, g i) + (∑ i ∈ s, (f i - g i)) = ∑ i ∈ s, f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => Nat.add_sub_cancel' (h i hi))
  omega

theorem chebyshev_lcmUpTo_dvd {M1 : ℕ} {pos neg : List ℕ}
    (hM1 : 0 < M1)
    (h_all : ∀ u : ℕ, divFloorSum neg u ≤ divFloorSum pos u)
    (h_mid : ∀ u : ℕ, 1 ≤ u → u < M1 → divFloorSum neg u + 1 ≤ divFloorSum pos u)
    (n : ℕ) :
    lcmUpTo n ∣ lcmUpTo (n / M1) * (factDivProd pos n / factDivProd neg n) := by
  set P := factDivProd pos n
  set Q := factDivProd neg n
  set F := P / Q
  have hdvd : Q ∣ P := factDivProd_neg_dvd_pos h_all n
  have hQ_pos : 0 < Q := factDivProd_pos neg n
  have hP_eq : P = Q * F := (Nat.mul_div_cancel' hdvd).symm
  have hF_pos : 0 < F := Nat.div_pos (Nat.le_of_dvd (factDivProd_pos pos n) hdvd) hQ_pos
  show (Finset.Icc 1 n).lcm id ∣ lcmUpTo (n / M1) * F
  apply Finset.lcm_dvd
  intro j hj
  rw [Finset.mem_Icc] at hj
  simp only [id]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · simp
  have hpe_n : p ^ e ≤ n := le_trans (Nat.le_of_dvd (by omega) hpe) hj.2
  rcases le_or_gt (p ^ e) (n / M1) with hle | hgt
  · exact Dvd.dvd.mul_right (dvd_lcmUpTo (Nat.pow_pos hp.pos) hle) F
  · have h_log_e : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpe_n
    have hF_fac : F.factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          (divFloorSum pos (n / p ^ i) - divFloorSum neg (n / p ^ i)) := by
      have hPQ_fac := Nat.factorization_mul hQ_pos.ne' hF_pos.ne'
      have hPQ_p : P.factorization p = Q.factorization p + F.factorization p := by
        rw [hP_eq, hPQ_fac, Finsupp.add_apply]
      rw [factDivProd_factorization hp pos n, factDivProd_factorization hp neg n] at hPQ_p
      have hsub := sum_sub_eq_sub_sum (Finset.Ico 1 (Nat.log p n + 1))
        (fun i => divFloorSum pos (n / p ^ i)) (fun i => divFloorSum neg (n / p ^ i))
        (fun i _ => h_all _)
      omega
    have h_interval_sum : ∀ r : ℕ, r < e →
        (n / M1 = 0 ∨ r = Nat.log p (n / M1)) →
        e - r ≤ F.factorization p := by
      intro r hr_e hr_case
      have hsub : Finset.Ico (r + 1) (e + 1) ⊆ Finset.Ico 1 (Nat.log p n + 1) := by
        intro i hi
        rw [Finset.mem_Ico] at hi ⊢
        omega
      have hterm : ∀ i ∈ Finset.Ico (r + 1) (e + 1),
          1 ≤ divFloorSum pos (n / p ^ i) - divFloorSum neg (n / p ^ i) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hpi_n : p ^ i ≤ n := le_trans (Nat.pow_le_pow_right hp.pos (by omega)) hpe_n
        have h1_div : 1 ≤ n / p ^ i :=
          (Nat.one_le_div_iff (Nat.pow_pos hp.pos)).mpr hpi_n
        have hq_lt_pi : n / M1 < p ^ i := by
          rcases hr_case with h0 | rfl
          · rw [h0]; exact Nat.pow_pos hp.pos
          · have hlt_succ : n / M1 < p ^ (Nat.log p (n / M1) + 1) :=
              Nat.lt_pow_succ_log_self hp.one_lt (n / M1)
            exact lt_of_lt_of_le hlt_succ (Nat.pow_le_pow_right hp.pos hi.1)
        have hdiv_lt_M1 : n / p ^ i < M1 := by
          by_contra hge
          push Not at hge
          have hmul : p ^ i * M1 ≤ n := by
            calc p ^ i * M1 ≤ p ^ i * (n / p ^ i) := Nat.mul_le_mul_left _ hge
              _ ≤ n := Nat.mul_div_le n (p ^ i)
          have hle_q : p ^ i ≤ n / M1 := (Nat.le_div_iff_mul_le hM1).mpr hmul
          omega
        have hdiff := h_mid (n / p ^ i) h1_div hdiv_lt_M1
        omega
      have hcard : e - r = (Finset.Ico (r + 1) (e + 1)).card := by simp
      calc e - r = (Finset.Ico (r + 1) (e + 1)).card := hcard
        _ = ∑ _i ∈ Finset.Ico (r + 1) (e + 1), 1 := by simp
        _ ≤ ∑ i ∈ Finset.Ico (r + 1) (e + 1),
              (divFloorSum pos (n / p ^ i) - divFloorSum neg (n / p ^ i)) :=
            Finset.sum_le_sum hterm
        _ ≤ F.factorization p := by
            rw [hF_fac]
            exact Finset.sum_le_sum_of_subset hsub
    rcases Nat.eq_zero_or_pos (n / M1) with h0 | hq_pos
    · have hfac := h_interval_sum 0 he_pos (Or.inl h0)
      rw [Nat.sub_zero] at hfac
      have hdvd_F : p ^ e ∣ F := (hp.pow_dvd_iff_le_factorization hF_pos.ne').mpr hfac
      exact Dvd.dvd.mul_left hdvd_F (lcmUpTo (n / M1))
    · set r := Nat.log p (n / M1)
      have hpr_le : p ^ r ≤ n / M1 := Nat.pow_log_le_self p hq_pos.ne'
      have hpr_lt_pe : p ^ r < p ^ e := lt_of_le_of_lt hpr_le hgt
      have hr_lt_e : r < e := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpr_lt_pe
      have hpr_dvd : p ^ r ∣ lcmUpTo (n / M1) := dvd_lcmUpTo (Nat.pow_pos hp.pos) hpr_le
      have hfac := h_interval_sum r hr_lt_e (Or.inr rfl)
      have hper_dvd : p ^ (e - r) ∣ F := (hp.pow_dvd_iff_le_factorization hF_pos.ne').mpr hfac
      have hpow_eq : p ^ e = p ^ r * p ^ (e - r) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_eq]
      exact mul_dvd_mul hpr_dvd hper_dvd

theorem chebyshev_mul_lcm_le {L M1 : ℕ} {pos neg : List ℕ}
    (hv : chebyshevValidB L M1 pos neg = true)
    (hne : pos ≠ []) {R : ℕ}
    (hR : listSelfPow (pos.map (L / ·)) = R * listSelfPow (neg.map (L / ·)))
    (T : ℕ) :
    lcmUpTo (L * T) ≤
      lcmUpTo (L * T / M1) *
        (((pos.map (L / ·)).sum * T + 1) ^ (pos.length - 1) * R ^ T) := by
  obtain ⟨hL, hM1, _, hpos_d, hneg_d, h_all, h_mid⟩ := chebyshevValidB_props hv
  have hdvd := chebyshev_lcmUpTo_dvd hM1 h_all h_mid (L * T)
  have hQ_dvd : factDivProd neg (L * T) ∣ factDivProd pos (L * T) :=
    factDivProd_neg_dvd_pos h_all (L * T)
  have h_pos_pos : 0 < factDivProd pos (L * T) := factDivProd_pos pos (L * T)
  have h_neg_pos : 0 < factDivProd neg (L * T) := factDivProd_pos neg (L * T)
  have hF_pos : 0 < factDivProd pos (L * T) / factDivProd neg (L * T) :=
    Nat.div_pos (Nat.le_of_dvd h_pos_pos hQ_dvd) h_neg_pos
  have h_lcm_dvd := Nat.le_of_dvd (Nat.mul_pos (lcmUpTo_pos _) hF_pos) hdvd
  set Ks := pos.map (L / ·)
  set Ms := neg.map (L / ·)
  have hKs_ne : Ks ≠ [] := by simp [Ks, hne]
  have hKs_pos : ∀ k ∈ Ks, 0 < k := by
    intro k hk
    rw [List.mem_map] at hk
    obtain ⟨d, hd_mem, rfl⟩ := hk
    obtain ⟨hd0, hdL⟩ := hpos_d d hd_mem
    exact Nat.div_pos (Nat.le_of_dvd hL hdL) hd0
  have h_sum_eq : Ks.sum = Ms.sum := by
    have hv_sum := hv
    unfold chebyshevValidB at hv_sum
    simp only [Bool.and_eq_true, beq_iff_eq] at hv_sum
    exact hv_sum.1.2
  have h_sum_pos : 0 < Ks.sum := by
    cases hKs_eq : Ks with
    | nil => exact absurd hKs_eq hKs_ne
    | cons k rest =>
      have hk0 : 0 < k := hKs_pos k (by rw [hKs_eq]; simp)
      simp only [List.sum_cons]; omega
  have h_list := chebyshev_listFactProd_le hKs_ne hKs_pos h_sum_eq h_sum_pos hR T
  rw [← factDivProd_mul_eq_listFactProd pos L T (fun d hd => (hpos_d d hd).2),
    ← factDivProd_mul_eq_listFactProd neg L T (fun d hd => (hneg_d d hd).2)] at h_list
  have h_quot_le : factDivProd pos (L * T) / factDivProd neg (L * T) ≤
      (Ks.sum * T + 1) ^ (Ks.length - 1) * R ^ T := by
    rw [mul_comm ((Ks.sum * T + 1) ^ (Ks.length - 1) * R ^ T)] at h_list
    exact Nat.div_le_of_le_mul h_list
  rw [show Ks.length = pos.length by simp [Ks]] at h_quot_le
  exact le_trans h_lcm_dvd (Nat.mul_le_mul_left _ h_quot_le)

/-! ## 3. Gear 1 (`L = 42 → base 31 / 10`) & Gear 2 (`L = 1260 → base 291 / 100`) -/

private lemma chebyshev_42_valid : chebyshevValidB 42 42 [1] [2, 3, 7, 42] = true := by
  decide

private def R42 : ℕ := 2 ^ 22 * 3 ^ 15 * 7 ^ 7

private theorem listSelfPow_42_eq :
    listSelfPow ([1].map (42 / ·)) = R42 * listSelfPow ([2, 3, 7, 42].map (42 / ·)) := by
  norm_num [listSelfPow, R42]

theorem lcmUpTo_42_mul_le (T : ℕ) : lcmUpTo (42 * T) ≤ lcmUpTo T * R42 ^ T := by
  have h := chebyshev_mul_lcm_le chebyshev_42_valid (by simp) listSelfPow_42_eq T
  simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul,
    show 42 * T / 42 = T by omega] at h
  exact h

private theorem R42_pow_dom_82 : R42 ^ 2 * 10 ^ 81 ≤ 31 ^ 81 := by
  norm_num [R42]

private theorem R42_pow_dom_41 : R42 * 10 ^ 41 ≤ 31 ^ 41 := by
  norm_num [R42]

private theorem R42_pow_dom {T : ℕ} (hT : 82 ≤ T) :
    R42 ^ T * 10 ^ (41 * T - 41) ≤ 31 ^ (41 * T - 41) := by
  have h82 : R42 ^ 82 * 10 ^ 3321 ≤ 31 ^ 3321 := by
    calc R42 ^ 82 * 10 ^ 3321
        = (R42 ^ 2) ^ 41 * (10 ^ 81) ^ 41 := by rw [← pow_mul, ← pow_mul]
      _ = (R42 ^ 2 * 10 ^ 81) ^ 41 := (mul_pow _ _ _).symm
      _ ≤ (31 ^ 81) ^ 41 := Nat.pow_le_pow_left R42_pow_dom_82 41
      _ = 31 ^ 3321 := by rw [← pow_mul]
  have hrem : R42 ^ (T - 82) * 10 ^ (41 * (T - 82)) ≤ 31 ^ (41 * (T - 82)) := by
    calc R42 ^ (T - 82) * 10 ^ (41 * (T - 82))
        = (R42 * 10 ^ 41) ^ (T - 82) := by rw [pow_mul, ← mul_pow]
      _ ≤ (31 ^ 41) ^ (T - 82) := Nat.pow_le_pow_left R42_pow_dom_41 _
      _ = 31 ^ (41 * (T - 82)) := by rw [← pow_mul]
  have h_mul := Nat.mul_le_mul h82 hrem
  have e1 : 82 + (T - 82) = T := by omega
  have e2 : 3321 + 41 * (T - 82) = 41 * T - 41 := by omega
  calc R42 ^ T * 10 ^ (41 * T - 41)
      = R42 ^ (82 + (T - 82)) * 10 ^ (3321 + 41 * (T - 82)) := by rw [e1, e2]
    _ = (R42 ^ 82 * 10 ^ 3321) * (R42 ^ (T - 82) * 10 ^ (41 * (T - 82))) := by
        rw [pow_add, pow_add]; ring
    _ ≤ 31 ^ 3321 * 31 ^ (41 * (T - 82)) := h_mul
    _ = 31 ^ (41 * T - 41) := by rw [← pow_add, e2]

theorem lcmUpTo_le_31_div_10_pow (n : ℕ) :
    (lcmUpTo n : ℝ) ≤ (11801 ^ 56 : ℝ) * (31 / 10 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 3402 with h_base | h_big
    · have hU_le : n ≤ 6 * ((n + 5) / 6) := by omega
      have hU_exp : 6 * ((n + 5) / 6) ≤ n + 5 := by omega
      have h_lcm1 : (lcmUpTo n : ℝ) ≤ (18 / 5 : ℝ) ^ (n + 5) := by
        calc (lcmUpTo n : ℝ)
            ≤ (lcmUpTo (6 * ((n + 5) / 6)) : ℝ) := by exact_mod_cast lcmUpTo_mono hU_le
          _ ≤ (18 / 5 : ℝ) ^ (6 * ((n + 5) / 6)) := lcmUpTo_six_mul_le_pow _
          _ ≤ (18 / 5 : ℝ) ^ (n + 5) := pow_le_pow_right₀ (by norm_num) hU_exp
      have h_pow_5 : (18 / 5 : ℝ) ^ 5 ≤ 11801 := by norm_num
      have h_36_31 : (36 : ℕ) ^ 62 ≤ 11801 * 31 ^ 62 := by norm_num
      have h_36_3410 : (36 : ℕ) ^ 3410 ≤ 11801 ^ 55 * 31 ^ 3410 := by
        calc (36 : ℕ) ^ 3410
            = (36 ^ 62) ^ 55 := by rw [← pow_mul]
          _ ≤ (11801 * 31 ^ 62) ^ 55 := Nat.pow_le_pow_left h_36_31 55
          _ = 11801 ^ 55 * 31 ^ 3410 := by rw [mul_pow, ← pow_mul]
      have h_ratio_3410 : ((36 / 31 : ℝ)) ^ 3410 ≤ (11801 ^ 55 : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        exact_mod_cast h_36_3410
      have h_ratio_n : ((18 / 5 : ℝ) / (31 / 10 : ℝ)) ^ n ≤ (11801 ^ 55 : ℝ) := by
        have e_rat : ((18 / 5 : ℝ) / (31 / 10 : ℝ)) = 36 / 31 := by norm_num
        rw [e_rat]
        exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ 3410)) h_ratio_3410
      have h_split : (18 / 5 : ℝ) ^ n = ((18 / 5 : ℝ) / (31 / 10 : ℝ)) ^ n * (31 / 10 : ℝ) ^ n := by
        rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
      calc (lcmUpTo n : ℝ)
          ≤ (18 / 5 : ℝ) ^ 5 * (18 / 5 : ℝ) ^ n := by rw [← pow_add, add_comm 5 n]; exact h_lcm1
        _ ≤ 11801 * (11801 ^ 55 * (31 / 10 : ℝ) ^ n) := by
            rw [h_split]
            exact mul_le_mul h_pow_5 (mul_le_mul_of_nonneg_right h_ratio_n (by positivity))
              (by positivity) (by positivity)
        _ = (11801 ^ 56 : ℝ) * (31 / 10 : ℝ) ^ n := by rw [pow_succ']; ring
    · set T := (n + 41) / 42
      have hT_ge : 82 ≤ T := by dsimp [T]; omega
      have hT_lt : T < n := by dsimp [T]; omega
      have hn_le : n ≤ 42 * T := by dsimp [T]; omega
      have hexp_le : 41 * T - 41 ≤ n - T := by dsimp [T]; omega
      have h_lcm_nat : lcmUpTo n ≤ lcmUpTo T * R42 ^ T :=
        le_trans (lcmUpTo_mono hn_le) (lcmUpTo_42_mul_le T)
      have h_dom_real : (R42 : ℝ) ^ T ≤ (31 / 10 : ℝ) ^ (41 * T - 41) := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact_mod_cast R42_pow_dom hT_ge
      have h_dom_n : (R42 : ℝ) ^ T ≤ (31 / 10 : ℝ) ^ (n - T) :=
        le_trans h_dom_real (pow_le_pow_right₀ (by norm_num) hexp_le)
      have h_ih := ih T hT_lt
      calc (lcmUpTo n : ℝ)
          ≤ (lcmUpTo T : ℝ) * (R42 : ℝ) ^ T := by exact_mod_cast h_lcm_nat
        _ ≤ ((11801 ^ 56 : ℝ) * (31 / 10 : ℝ) ^ T) * (31 / 10 : ℝ) ^ (n - T) :=
            mul_le_mul h_ih h_dom_n (by positivity) (by positivity)
        _ = (11801 ^ 56 : ℝ) * (31 / 10 : ℝ) ^ (T + (n - T)) := by rw [mul_assoc, ← pow_add]
        _ = (11801 ^ 56 : ℝ) * (31 / 10 : ℝ) ^ n := by
            congr 2; omega

/-! ### Gear 2 (`L = 1260, M₁ = 84 → 291 / 100`) -/

private def pos1260 : List ℕ := [1, 6, 10, 15, 28, 36, 126, 210, 315]
private def neg1260 : List ℕ := [2, 3, 5, 7, 12, 18, 30, 42, 45, 105, 140, 1260, 1260]

private theorem chebyshev_1260_range_ok :
    checkChebRange 84 pos1260 neg1260 12 0 1260 = true := by decide

private theorem chebyshev_1260_header :
    (decide (0 < 1260) && decide (0 < 84) && decide (84 ≤ 1260) &&
      pos1260.all (fun d => decide (0 < d) && (1260 % d == 0)) &&
      neg1260.all (fun d => decide (0 < d) && (1260 % d == 0)) &&
      (divFloorSum pos1260 1260 == divFloorSum neg1260 1260)) = true := by decide

private theorem chebyshev_1260_valid : chebyshevValidB 1260 84 pos1260 neg1260 = true := by
  unfold chebyshevValidB
  rw [chebyshev_1260_header, Bool.true_and, List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  exact checkChebRange_sound 84 pos1260 neg1260 12 0 1260 chebyshev_1260_range_ok u (Nat.zero_le u) hu

private def eval2357 (e : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2.1 * 7 ^ e.2.2.2

private def R1260 : ℕ := eval2357 (492, 411, 125, 168)

private lemma factor_selfPow_helper (a b c d k : ℕ) (hk : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k ^ k = eval2357 (a * k, b * k, c * k, d * k) := by
  conv_lhs => lhs; rw [hk]
  simp only [eval2357, mul_pow, ← pow_mul]

private lemma p2357_mul (a1 b1 c1 d1 a2 b2 c2 d2 : ℕ) :
    (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1) * (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2) =
      2 ^ (a1 + a2) * 3 ^ (b1 + b2) * 5 ^ (c1 + c2) * 7 ^ (d1 + d2) := by
  calc (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1) * (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2)
      = (2 ^ a1 * 2 ^ a2) * (3 ^ b1 * 3 ^ b2) * (5 ^ c1 * 5 ^ c2) * (7 ^ d1 * 7 ^ d2) := by ac_rfl
    _ = 2 ^ (a1 + a2) * 3 ^ (b1 + b2) * 5 ^ (c1 + c2) * 7 ^ (d1 + d2) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]

private lemma eval2357_mul (e1 e2 : ℕ × ℕ × ℕ × ℕ) :
    eval2357 e1 * eval2357 e2 =
      eval2357 (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2.1 + e2.2.2.1, e1.2.2.2 + e2.2.2.2) :=
  p2357_mul _ _ _ _ _ _ _ _

private lemma eval2357_pow (e : ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    (eval2357 e) ^ m = eval2357 (e.1 * m, e.2.1 * m, e.2.2.1 * m, e.2.2.2 * m) := by
  dsimp [eval2357]
  simp only [mul_pow, ← pow_mul]

private def list2357 (es : List (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e acc => eval2357 e * acc) 1

private def sum2357 (es : List (ℕ × ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  es.foldr (fun e acc => (e.1 + acc.1, e.2.1 + acc.2.1, e.2.2.1 + acc.2.2.1, e.2.2.2 + acc.2.2.2))
    (0, 0, 0, 0)

private theorem list2357_eq_eval2357 (es : List (ℕ × ℕ × ℕ × ℕ)) :
    list2357 es = eval2357 (sum2357 es) := by
  induction es with
  | nil => simp [list2357, sum2357, eval2357]
  | cons e rest ih =>
    change eval2357 e * list2357 rest = eval2357 (e.1 + (sum2357 rest).1, e.2.1 + (sum2357 rest).2.1,
      e.2.2.1 + (sum2357 rest).2.2.1, e.2.2.2 + (sum2357 rest).2.2.2)
    rw [ih]
    exact eval2357_mul e (sum2357 rest)

private def listSelfPow2357 (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  es.all (fun t => t.1 == 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2.1 * 7 ^ t.2.2.2.2)

private lemma listSelfPow_eq_list2357 :
    ∀ es : List (ℕ × ℕ × ℕ × ℕ × ℕ), listSelfPow2357 es = true →
      listSelfPow (es.map Prod.fst) =
        list2357 (es.map (fun t => (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2 * t.1)))
  | [], _ => rfl
  | t :: rest, h => by
    simp only [listSelfPow2357, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := listSelfPow_eq_list2357 rest h.2
    change t.1 ^ t.1 * listSelfPow (rest.map Prod.fst) =
      eval2357 (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2 * t.1) *
        list2357 (rest.map _)
    rw [factor_selfPow_helper _ _ _ _ t.1 h.1, ih]

private def pos1260Factors : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1260, 2, 2, 1, 1), (210, 1, 1, 1, 1), (126, 1, 2, 0, 1), (84, 2, 1, 0, 1),
   (45, 0, 2, 1, 0), (35, 0, 0, 1, 1), (10, 1, 0, 1, 0), (6, 1, 1, 0, 0), (4, 2, 0, 0, 0)]

private def neg1260Factors : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(630, 1, 2, 1, 1), (420, 2, 1, 1, 1), (252, 2, 2, 0, 1), (180, 2, 2, 1, 0),
   (105, 0, 1, 1, 1), (70, 1, 0, 1, 1), (42, 1, 1, 0, 1), (30, 1, 1, 1, 0),
   (28, 2, 0, 0, 1), (12, 2, 1, 0, 0), (9, 0, 2, 0, 0), (1, 0, 0, 0, 0), (1, 0, 0, 0, 0)]

private theorem listSelfPow_pos1260 :
    listSelfPow (pos1260.map (1260 / ·)) = eval2357 (3048, 3162, 1560, 1715) := by
  have hmap : pos1260.map (1260 / ·) = pos1260Factors.map Prod.fst := by decide
  have hok : listSelfPow2357 pos1260Factors = true := by decide
  have hs : sum2357 (pos1260Factors.map
      (fun t => (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2 * t.1))) =
      (3048, 3162, 1560, 1715) := by decide
  rw [hmap, listSelfPow_eq_list2357 _ hok, list2357_eq_eval2357, hs]

private theorem listSelfPow_neg1260 :
    listSelfPow (neg1260.map (1260 / ·)) = eval2357 (2556, 2751, 1435, 1547) := by
  have hmap : neg1260.map (1260 / ·) = neg1260Factors.map Prod.fst := by decide
  have hok : listSelfPow2357 neg1260Factors = true := by decide
  have hs : sum2357 (neg1260Factors.map
      (fun t => (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2 * t.1))) =
      (2556, 2751, 1435, 1547) := by decide
  rw [hmap, listSelfPow_eq_list2357 _ hok, list2357_eq_eval2357, hs]

private theorem listSelfPow_1260_eq :
    listSelfPow (pos1260.map (1260 / ·)) = R1260 * listSelfPow (neg1260.map (1260 / ·)) := by
  rw [listSelfPow_pos1260, listSelfPow_neg1260]
  dsimp [R1260]
  exact (eval2357_mul (492, 411, 125, 168) (2556, 2751, 1435, 1547)).symm

theorem lcmUpTo_1260_mul_le (T : ℕ) :
    lcmUpTo (1260 * T) ≤ lcmUpTo (15 * T) * ((1780 * T + 1) ^ 8 * R1260 ^ T) := by
  have h := chebyshev_mul_lcm_le chebyshev_1260_valid (by decide) listSelfPow_1260_eq T
  have hsum : (pos1260.map (1260 / ·)).sum = 1780 := by decide
  have hlen : pos1260.length - 1 = 8 := by decide
  have hdiv : 1260 * T / 84 = 15 * T := by omega
  rw [hsum, hlen, hdiv] at h
  exact h

private lemma R1260_piece1 : eval2357 (80, 67, 22, 28) * 100 ^ 205 ≤ 291 ^ 205 := by
  norm_num [eval2357]

private lemma R1260_piece2 : eval2357 (80, 67, 20, 29) * 100 ^ 204 ≤ 291 ^ 204 := by
  norm_num [eval2357]

private lemma R1260_piece3 : eval2357 (92, 76, 19, 26) * 100 ^ 214 ≤ 291 ^ 214 := by
  norm_num [eval2357]

private lemma dom_combine_id (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ) (k1 k2 k3 : ℕ) :
    (eval2357 e1 * 100 ^ k1) ^ 3 * (eval2357 e2 * 100 ^ k2) ^ 2 * (eval2357 e3 * 100 ^ k3) =
      eval2357 (e1.1 * 3 + e2.1 * 2 + e3.1, e1.2.1 * 3 + e2.2.1 * 2 + e3.2.1,
        e1.2.2.1 * 3 + e2.2.2.1 * 2 + e3.2.2.1, e1.2.2.2 * 3 + e2.2.2.2 * 2 + e3.2.2.2) *
        100 ^ (k1 * 3 + k2 * 2 + k3) := by
  rw [mul_pow, mul_pow, eval2357_pow, eval2357_pow, ← pow_mul, ← pow_mul]
  calc (eval2357 (e1.1 * 3, e1.2.1 * 3, e1.2.2.1 * 3, e1.2.2.2 * 3) * 100 ^ (k1 * 3)) *
          (eval2357 (e2.1 * 2, e2.2.1 * 2, e2.2.2.1 * 2, e2.2.2.2 * 2) * 100 ^ (k2 * 2)) *
          (eval2357 e3 * 100 ^ k3)
      = (eval2357 (e1.1 * 3, e1.2.1 * 3, e1.2.2.1 * 3, e1.2.2.2 * 3) *
            eval2357 (e2.1 * 2, e2.2.1 * 2, e2.2.2.1 * 2, e2.2.2.2 * 2) * eval2357 e3) *
          (100 ^ (k1 * 3) * 100 ^ (k2 * 2) * 100 ^ k3) := by ring
    _ = _ := by rw [eval2357_mul, eval2357_mul, ← pow_add, ← pow_add]

private theorem R1260_dom_step : R1260 * 100 ^ 1237 ≤ 291 ^ 1237 := by
  have h1 : (eval2357 (80, 67, 22, 28) * 100 ^ 205) ^ 3 ≤ (291 ^ 205) ^ 3 :=
    Nat.pow_le_pow_left R1260_piece1 3
  have h2 : (eval2357 (80, 67, 20, 29) * 100 ^ 204) ^ 2 ≤ (291 ^ 204) ^ 2 :=
    Nat.pow_le_pow_left R1260_piece2 2
  have h_mul := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) R1260_piece3
  have hL := dom_combine_id (80, 67, 22, 28) (80, 67, 20, 29) (92, 76, 19, 26) 205 204 214
  have hL_eq :
      eval2357 (80 * 3 + 80 * 2 + 92, 67 * 3 + 67 * 2 + 76,
        22 * 3 + 20 * 2 + 19, 28 * 3 + 29 * 2 + 26) *
        100 ^ (205 * 3 + 204 * 2 + 214) = R1260 * 100 ^ 1237 :=
    congrArg₂ (· * ·) (congrArg eval2357 (by decide)) (congrArg (100 ^ ·) (by decide))
  have hR : (291 ^ 205) ^ 3 * (291 ^ 204) ^ 2 * 291 ^ 214 = 291 ^ 1237 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  rw [hL, hL_eq, hR] at h_mul
  exact h_mul

private theorem poly8_dom_base : (1780 * 170 + 1 : ℕ) ^ 8 * 100 ^ 101 ≤ 291 ^ 101 := by
  norm_num

private theorem poly8_dom_step : 256 * (100 : ℕ) ^ 8 ≤ 291 ^ 8 := by
  norm_num

private theorem poly8_dom_all {T : ℕ} (hT : 170 ≤ T) :
    (1780 * T + 1) ^ 8 * 100 ^ (8 * T - 1259) ≤ 291 ^ (8 * T - 1259) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  clear hT
  induction k with
  | zero => exact poly8_dom_base
  | succ k ih =>
    have hm1 : 1780 * (170 + (k + 1)) + 1 ≤ 2 * (1780 * (170 + k) + 1) := by omega
    have hm8 : (1780 * (170 + (k + 1)) + 1) ^ 8 ≤ 256 * (1780 * (170 + k) + 1) ^ 8 := by
      calc (1780 * (170 + (k + 1)) + 1) ^ 8
          ≤ (2 * (1780 * (170 + k) + 1)) ^ 8 := Nat.pow_le_pow_left hm1 8
        _ = 256 * (1780 * (170 + k) + 1) ^ 8 := by rw [mul_pow]; norm_num
    have hexp : 8 * (170 + (k + 1)) - 1259 = (8 * (170 + k) - 1259) + 8 := by omega
    rw [hexp, pow_add, pow_add]
    calc (1780 * (170 + (k + 1)) + 1) ^ 8 * (100 ^ (8 * (170 + k) - 1259) * 100 ^ 8)
        ≤ (256 * (1780 * (170 + k) + 1) ^ 8) * (100 ^ (8 * (170 + k) - 1259) * 100 ^ 8) :=
          Nat.mul_le_mul_right _ hm8
      _ = ((1780 * (170 + k) + 1) ^ 8 * 100 ^ (8 * (170 + k) - 1259)) * (256 * 100 ^ 8) := by
          ring
      _ ≤ 291 ^ (8 * (170 + k) - 1259) * 291 ^ 8 := Nat.mul_le_mul ih poly8_dom_step

private theorem cheb1260_dom_all {T : ℕ} (hT : 170 ≤ T) :
    ((1780 * T + 1) ^ 8 * R1260 ^ T) * 100 ^ (1245 * T - 1259) ≤ 291 ^ (1245 * T - 1259) := by
  have h1 : R1260 ^ T * 100 ^ (1237 * T) ≤ 291 ^ (1237 * T) := by
    calc R1260 ^ T * 100 ^ (1237 * T)
        = (R1260 * 100 ^ 1237) ^ T := by rw [pow_mul, ← mul_pow]
      _ ≤ (291 ^ 1237) ^ T := Nat.pow_le_pow_left R1260_dom_step T
      _ = 291 ^ (1237 * T) := by rw [← pow_mul]
  have h2 := poly8_dom_all hT
  have e : 1237 * T + (8 * T - 1259) = 1245 * T - 1259 := by omega
  calc ((1780 * T + 1) ^ 8 * R1260 ^ T) * 100 ^ (1245 * T - 1259)
      = ((1780 * T + 1) ^ 8 * R1260 ^ T) * 100 ^ (1237 * T + (8 * T - 1259)) := by rw [e]
    _ = (R1260 ^ T * 100 ^ (1237 * T)) * ((1780 * T + 1) ^ 8 * 100 ^ (8 * T - 1259)) := by
        rw [pow_add]; ring
    _ ≤ 291 ^ (1237 * T) * 291 ^ (8 * T - 1259) := Nat.mul_le_mul h1 h2
    _ = 291 ^ (1245 * T - 1259) := by rw [← pow_add, e]

private theorem ratio_310_291_step : (310 : ℕ) ^ 145 ≤ 11801 * 291 ^ 145 := by
  norm_num

/-- **Phase 52 Sharpened LCM Bound (`2.91 ^ n`):**
For every `n : ℕ`, `lcm(1, …, n) ≤ 11801 ^ 1525 * (291 / 100) ^ n`. -/
theorem lcmUpTo_le_291_div_100_pow (n : ℕ) :
    (lcmUpTo n : ℝ) ≤ (11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 212940 with h_base | h_big
    · have h31 := lcmUpTo_le_31_div_10_pow n
      have h_pow_big : (310 : ℕ) ^ 213005 ≤ 11801 ^ 1469 * 291 ^ 213005 := by
        calc (310 : ℕ) ^ 213005
            = (310 ^ 145) ^ 1469 := by rw [← pow_mul]
          _ ≤ (11801 * 291 ^ 145) ^ 1469 := Nat.pow_le_pow_left ratio_310_291_step 1469
          _ = 11801 ^ 1469 * 291 ^ 213005 := by rw [mul_pow, ← pow_mul]
      have h_ratio_213005 : ((310 / 291 : ℝ)) ^ 213005 ≤ (11801 ^ 1469 : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        exact_mod_cast h_pow_big
      have h_ratio_n : ((31 / 10 : ℝ) / (291 / 100 : ℝ)) ^ n ≤ (11801 ^ 1469 : ℝ) := by
        have e_rat : ((31 / 10 : ℝ) / (291 / 100 : ℝ)) = 310 / 291 := by norm_num
        rw [e_rat]
        exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ 213005)) h_ratio_213005
      have h_split : (31 / 10 : ℝ) ^ n =
          ((31 / 10 : ℝ) / (291 / 100 : ℝ)) ^ n * (291 / 100 : ℝ) ^ n := by
        rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
      calc (lcmUpTo n : ℝ)
          ≤ (11801 ^ 56 : ℝ) * (((31 / 10 : ℝ) / (291 / 100 : ℝ)) ^ n * (291 / 100 : ℝ) ^ n) := by
            rw [← h_split]; exact h31
        _ ≤ (11801 ^ 56 : ℝ) * ((11801 ^ 1469 : ℝ) * (291 / 100 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_ratio_n (by positivity))
              (by positivity)
        _ = (11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ n := by
            rw [← mul_assoc, ← pow_add]
    · set T := (n + 1259) / 1260
      have hT_ge : 170 ≤ T := by dsimp [T]; omega
      have hsub_lt : 15 * T < n := by dsimp [T]; omega
      have hn_le : n ≤ 1260 * T := by dsimp [T]; omega
      have hexp_le : 1245 * T - 1259 ≤ n - 15 * T := by dsimp [T]; omega
      have h_lcm_nat : lcmUpTo n ≤ lcmUpTo (15 * T) * ((1780 * T + 1) ^ 8 * R1260 ^ T) :=
        le_trans (lcmUpTo_mono hn_le) (lcmUpTo_1260_mul_le T)
      have h_dom_real : (((1780 * T + 1) ^ 8 * R1260 ^ T : ℕ) : ℝ) ≤
          (291 / 100 : ℝ) ^ (1245 * T - 1259) := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact_mod_cast cheb1260_dom_all hT_ge
      have h_dom_n : (((1780 * T + 1) ^ 8 * R1260 ^ T : ℕ) : ℝ) ≤
          (291 / 100 : ℝ) ^ (n - 15 * T) :=
        le_trans h_dom_real (pow_le_pow_right₀ (by norm_num) hexp_le)
      have h_ih := ih (15 * T) hsub_lt
      calc (lcmUpTo n : ℝ)
          ≤ (lcmUpTo (15 * T) : ℝ) * (((1780 * T + 1) ^ 8 * R1260 ^ T : ℕ) : ℝ) := by
            exact_mod_cast h_lcm_nat
        _ ≤ ((11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ (15 * T)) *
              (291 / 100 : ℝ) ^ (n - 15 * T) :=
            mul_le_mul h_ih h_dom_n (by positivity) (by positivity)
        _ = (11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ (15 * T + (n - 15 * T)) := by
            rw [mul_assoc, ← pow_add]
        _ = (11801 ^ 1525 : ℝ) * (291 / 100 : ℝ) ^ n := by
            congr 2; omega

/-- **Phase 69A Tight LCM Bound (`2.91 ^ n`, no prefactor):**
For every `n : ℕ`, `lcm(1, …, n) ≤ (291 / 100) ^ n`. The base range `n ≤ 212940` is the kernel
certificate `lcmUpTo_le_291_pow_of_le`; above it the Gear-2 Chebyshev step applies verbatim. -/
theorem lcmUpTo_le_291_div_100_pow_tight (n : ℕ) :
    (lcmUpTo n : ℝ) ≤ (291 / 100 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 212940 with h_base | h_big
    · rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast lcmUpTo_le_291_pow_of_le n h_base
    · set T := (n + 1259) / 1260
      have hT_ge : 170 ≤ T := by dsimp [T]; omega
      have hsub_lt : 15 * T < n := by dsimp [T]; omega
      have hn_le : n ≤ 1260 * T := by dsimp [T]; omega
      have hexp_le : 1245 * T - 1259 ≤ n - 15 * T := by dsimp [T]; omega
      have h_lcm_nat : lcmUpTo n ≤ lcmUpTo (15 * T) * ((1780 * T + 1) ^ 8 * R1260 ^ T) :=
        le_trans (lcmUpTo_mono hn_le) (lcmUpTo_1260_mul_le T)
      have h_dom_real : (((1780 * T + 1) ^ 8 * R1260 ^ T : ℕ) : ℝ) ≤
          (291 / 100 : ℝ) ^ (1245 * T - 1259) := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact_mod_cast cheb1260_dom_all hT_ge
      have h_dom_n : (((1780 * T + 1) ^ 8 * R1260 ^ T : ℕ) : ℝ) ≤
          (291 / 100 : ℝ) ^ (n - 15 * T) :=
        le_trans h_dom_real (pow_le_pow_right₀ (by norm_num) hexp_le)
      have h_ih := ih (15 * T) hsub_lt
      calc (lcmUpTo n : ℝ)
          ≤ (lcmUpTo (15 * T) : ℝ) * (((1780 * T + 1) ^ 8 * R1260 ^ T : ℕ) : ℝ) := by
            exact_mod_cast h_lcm_nat
        _ ≤ (291 / 100 : ℝ) ^ (15 * T) * (291 / 100 : ℝ) ^ (n - 15 * T) :=
            mul_le_mul h_ih h_dom_n (by positivity) (by positivity)
        _ = (291 / 100 : ℝ) ^ (15 * T + (n - 15 * T)) := by rw [← pow_add]
        _ = (291 / 100 : ℝ) ^ n := by congr 1; omega

/-- Non-vacuity above the certified base range. -/
example : (lcmUpTo 1000000 : ℝ) ≤ (291 / 100 : ℝ) ^ 1000000 :=
  lcmUpTo_le_291_div_100_pow_tight 1000000

end CollatzAnalytic

#print axioms CollatzAnalytic.lcmUpTo_le_291_div_100_pow_tight
