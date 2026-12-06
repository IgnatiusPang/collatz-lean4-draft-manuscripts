/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiophantineCycleCore

namespace CollatzAnalytic.DiophantineCycleBounds

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.CycleWordFoundations

/-! ## 3. Route 1 — Baker–Rhin Universal Polynomial Ceiling & Infinite Stern–Brocot Tower Closure -/

/-- **Universal Baker–Rhin / Padé Cycle-Minimum Polynomial Ceiling:**
for **every** parity word `w : List Bool` with `1 ≤ shortcutOnes w` and `3 ^ shortcutOnes w < 2 ^ w.length`,
every `w.length`-periodic `IsCollatzStep` trajectory `x` along `wordAt w` satisfies
`x r₀ ≤ 5 * 10 ^ 55 * w.length ^ 15` at its global minimum `x r₀`. -/
theorem baker_rhin_cycle_min_poly_bound (w : List Bool)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) :
    ∃ r₀ < w.length, (∀ k, x r₀ ≤ x k) ∧ x r₀ ≤ 5 * 10 ^ 55 * w.length ^ 15 := by
  set S := w.length
  set A := shortcutOnes w
  have hAS : A < S := CollatzAnalytic.exponent_lt A S hratio
  have hS_pos : 1 ≤ S := by omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hones x hstep
  obtain ⟨r₀, hr₀_lt, hr₀_min, hpow⟩ :=
    periodic_collatz_exists_min_pow_bound w hS_pos x hx_pos hx_per hstep
  refine ⟨r₀, hr₀_lt, hr₀_min, ?_⟩
  set m : ℕ := x r₀
  have hm_pos : 1 ≤ m := hx_pos r₀
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpowR : (2 : ℝ) ^ S * (m : ℝ) ^ A ≤ (3 * (m : ℝ) + 1) ^ A := by exact_mod_cast hpow
  have h3m_eq : 3 * (m : ℝ) + 1 = (3 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ))) := by
    field_simp
  have hexp_step : (1 + 1 / (3 * (m : ℝ))) ^ A ≤ Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by
    have h1 := Real.add_one_le_exp (1 / (3 * (m : ℝ)))
    have hle : 1 + 1 / (3 * (m : ℝ)) ≤ Real.exp (1 / (3 * (m : ℝ))) := by linarith
    have hnn : 0 ≤ 1 + 1 / (3 * (m : ℝ)) := by positivity
    calc (1 + 1 / (3 * (m : ℝ))) ^ A
        ≤ (Real.exp (1 / (3 * (m : ℝ)))) ^ A := pow_le_pow_left₀ hnn hle A
      _ = Real.exp ((A : ℝ) * (1 / (3 * (m : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by ring_nf
  have h_prod_R : (2 : ℝ) ^ S * (m : ℝ) ^ A ≤
      (3 : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by
    calc (2 : ℝ) ^ S * (m : ℝ) ^ A
        ≤ (3 * (m : ℝ) + 1) ^ A := hpowR
      _ = ((3 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ)))) ^ A := by rw [h3m_eq]
      _ = (3 : ℝ) ^ A * (m : ℝ) ^ A * (1 + 1 / (3 * (m : ℝ))) ^ A := by
          rw [mul_pow, mul_pow]
      _ ≤ (3 : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_step (by positivity)
  have hmA_pos : (0 : ℝ) < (m : ℝ) ^ A := by positivity
  have h_cancel : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by
    have hrhs : (3 : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) =
        ((3 : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ)))) * (m : ℝ) ^ A := by ring
    rw [hrhs] at h_prod_R
    exact le_of_mul_le_mul_right h_prod_R hmA_pos
  have hlog : Real.log ((2 : ℝ) ^ S) ≤ Real.log ((3 : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ)))) :=
    Real.log_le_log (by positivity) h_cancel
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
    Real.log_exp] at hlog
  have hlin_le : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 ≤ (A : ℝ) / (3 * (m : ℝ)) := by
    linarith
  have h3m_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hmul_3m : ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (3 * (m : ℝ)) ≤ (S : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlin_le h3m_pos.le
    have hdiv : (A : ℝ) / (3 * (m : ℝ)) * (3 * (m : ℝ)) = (A : ℝ) := by field_simp
    have hAS_R : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS.le
    linarith
  have hrhin := CollatzAnalytic.linear_form_kappa14_tight_small S A hS_pos hAS.le
  have hlf_pos := CollatzAnalytic.linear_form_pos A S hratio
  rw [abs_of_pos hlf_pos] at hrhin
  set L : ℝ := (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3
  have h3m_le : 3 * (m : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
    have hstep1 : 3 * (m : ℝ) ≤
        3 * (m : ℝ) * (L * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) := by
      calc 3 * (m : ℝ) = 3 * (m : ℝ) * 1 := by ring
        _ ≤ 3 * (m : ℝ) * (L * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) :=
          mul_le_mul_of_nonneg_left hrhin h3m_pos.le
    have hstep2 : 3 * (m : ℝ) * (L * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) =
        (L * (3 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by ring
    have hstep3 : (L * (3 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤
        (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) :=
      mul_le_mul_of_nonneg_right hmul_3m (by positivity)
    have hstep4 : (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) =
        (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
      rw [show (15 : ℕ) = 14 + 1 by decide, pow_succ]; ring
    linarith
  have h15_eq : ((15 * 10 ^ 55 * S ^ 15 : ℕ) : ℝ) = (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hcast : ((3 * m : ℕ) : ℝ) ≤ ((15 * 10 ^ 55 * S ^ 15 : ℕ) : ℝ) := by
    rw [h15_eq, Nat.cast_mul, Nat.cast_ofNat]
    exact h3m_le
  have hnat : 3 * m ≤ 15 * 10 ^ 55 * S ^ 15 := by exact_mod_cast hcast
  omega

/-- Suffix growth bound `3 ^ |v|₁ ≤ 6 * 2 ^ |v|` across every suffix `v <:+ B`. -/
def SuffixBounded6 (B : List Bool) : Prop :=
  ∀ v : List Bool, v <:+ B → 3 ^ shortcutOnes v ≤ 6 * 2 ^ v.length

/-- Any `SuffixBounded6` block `u` satisfies `shortcutWordDrift u ≤ 6 * u.length * 2 ^ u.length`. -/
theorem drift_le_of_suffixBounded6 {u : List Bool} (h : SuffixBounded6 u) :
    shortcutWordDrift u ≤ 6 * u.length * 2 ^ u.length := by
  induction u with
  | nil => simp [shortcutWordDrift]
  | cons b bs ih =>
    have hbs_suf : bs <:+ b :: bs := ⟨[b], rfl⟩
    have hbs : SuffixBounded6 bs := fun v hv => h v (hv.trans hbs_suf)
    have ih' := ih hbs
    cases b
    · simp only [shortcutWordDrift, List.length_cons, pow_succ]
      have hmul : 2 * shortcutWordDrift bs ≤ 2 * (6 * bs.length * 2 ^ bs.length) :=
        Nat.mul_le_mul_left 2 ih'
      calc 2 * shortcutWordDrift bs
          ≤ 6 * bs.length * (2 ^ bs.length * 2) := by linarith
        _ ≤ 6 * (bs.length + 1) * (2 ^ bs.length * 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.le_succ _))
    · have h3bs : 3 ^ shortcutOnes bs ≤ 6 * 2 ^ bs.length := h bs hbs_suf
      simp only [shortcutWordDrift, List.length_cons, pow_succ]
      calc 3 ^ shortcutOnes bs + 2 * shortcutWordDrift bs
          ≤ 6 * 2 ^ bs.length + 2 * (6 * bs.length * 2 ^ bs.length) := by omega
        _ = 6 * (bs.length + 1) * (2 ^ bs.length * 2) - 6 * 2 ^ bs.length := by
            have : 6 * (bs.length + 1) * (2 ^ bs.length * 2) =
                6 * 2 ^ bs.length + 2 * (6 * bs.length * 2 ^ bs.length) + 6 * 2 ^ bs.length := by ring
            omega
        _ ≤ 6 * (bs.length + 1) * (2 ^ bs.length * 2) := Nat.sub_le _ _

/-- Lower mechanical word of length `P` and `Q` ones:
bit `k` is `true` iff `((k + 1) * Q) / P ≠ (k * Q) / P`. -/
def mechList (P Q : ℕ) : List Bool :=
  (List.range P).map fun k => decide (((k + 1) * Q) / P ≠ (k * Q) / P)

private def mechSlice (P Q k : ℕ) : ℕ → List Bool
  | 0 => []
  | m + 1 => decide (((k + 1) * Q) / P ≠ (k * Q) / P) :: mechSlice P Q (k + 1) m

private theorem mechList_drop_eq_mechSlice {P Q i : ℕ} (_hi : i ≤ P) :
    (mechList P Q).drop i = mechSlice P Q i (P - i) := by
  have hlen_slice : ∀ k m, (mechSlice P Q k m).length = m := by
    intro k m
    induction m generalizing k with
    | zero => rfl
    | succ m ih => simp [mechSlice, ih]
  have hget_slice : ∀ k m t (ht : t < m),
      (mechSlice P Q k m)[t]'(by rw [hlen_slice]; exact ht) =
        decide (((k + t + 1) * Q) / P ≠ ((k + t) * Q) / P) := by
    intro k m
    induction m generalizing k with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t ht
      cases t with
      | zero => simp [mechSlice]
      | succ t =>
        have h' := ih (k + 1) t (by omega)
        simp only [mechSlice, List.getElem_cons_succ]
        rw [h']
        have h1 : k + 1 + t + 1 = k + (t + 1) + 1 := by omega
        have h2 : k + 1 + t = k + (t + 1) := by omega
        rw [h1, h2]
  apply List.ext_getElem
  · rw [List.length_drop, hlen_slice]; simp [mechList]
  · intro t ht1 ht2
    rw [List.getElem_drop, hget_slice i (P - i) t (by rw [hlen_slice] at ht2; exact ht2)]
    simp only [mechList, List.getElem_map, List.getElem_range]

private theorem shortcutOnes_mechSlice {P Q : ℕ} (hP : 1 ≤ P) (hQP : Q ≤ P) :
    ∀ m k : ℕ, k + m = P →
      shortcutOnes (mechSlice P Q k m) = Q - (k * Q) / P := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hkP : k = P := by omega
    rw [hkP, Nat.mul_comm P Q, Nat.mul_div_left Q (by omega : 0 < P), Nat.sub_self]
    rfl
  | succ m ih =>
    intro k hk
    have ihk := ih (k + 1) (by omega)
    have hq_le : (k * Q) / P ≤ ((k + 1) * Q) / P :=
      Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hq_step : ((k + 1) * Q) / P ≤ (k * Q) / P + 1 := by
      have h1 : (k + 1) * Q ≤ k * Q + P := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left hQP _
      calc ((k + 1) * Q) / P ≤ (k * Q + P) / P := Nat.div_le_div_right h1
        _ = (k * Q) / P + 1 := Nat.add_div_right _ (by omega)
    have hq_top : ((k + 1) * Q) / P ≤ Q := by
      have h1 : (k + 1) * Q ≤ P * Q := Nat.mul_le_mul_right Q (by omega)
      calc ((k + 1) * Q) / P ≤ (P * Q) / P := Nat.div_le_div_right h1
        _ = Q := by rw [Nat.mul_comm P Q]; exact Nat.mul_div_left Q (by omega)
    rw [mechSlice, shortcutOnes, ihk]
    by_cases hne : ((k + 1) * Q) / P ≠ (k * Q) / P
    · have hbit : decide (((k + 1) * Q) / P ≠ (k * Q) / P) = true := decide_eq_true hne
      rw [hbit]
      simp only [↓reduceIte]
      omega
    · have hbit : decide (((k + 1) * Q) / P ≠ (k * Q) / P) = false :=
        decide_eq_false hne
      rw [hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have heq : ((k + 1) * Q) / P = (k * Q) / P := by omega
      rw [heq]

private theorem isSuffix_eq_drop {v B : List Bool} (hv : v <:+ B) :
    v = B.drop (B.length - v.length) := by
  rcases hv with ⟨p, hp⟩
  have hlen : p.length + v.length = B.length := by
    rw [← hp, List.length_append]
  have hp_len : B.length - v.length = p.length := by omega
  rw [hp_len, ← hp, List.drop_left]

/-- **Unconditional Suffix Boundedness of Lower Mechanical Words:**
whenever `1 ≤ P`, `Q ≤ P`, and `3 ^ Q ≤ 2 ^ (P + 1)` (which holds for **every** convergent of
`log₃ 2`, both lower and upper!), every suffix `v <:+ mechList P Q` satisfies
`3 ^ shortcutOnes v ≤ 6 * 2 ^ v.length`. -/
theorem mechList_suffixBounded6 {P Q : ℕ} (hP : 1 ≤ P) (hQP : Q ≤ P) (hpow : 3 ^ Q ≤ 2 ^ (P + 1)) :
    SuffixBounded6 (mechList P Q) := by
  intro v hv
  have hml_len : (mechList P Q).length = P := by simp [mechList]
  have hv_len : v.length ≤ P := by
    rw [← hml_len]
    exact hv.length_le
  set i := P - v.length
  have hi_le : i ≤ P := Nat.sub_le P v.length
  have hv_drop : v = (mechList P Q).drop i := by
    have hs := isSuffix_eq_drop hv
    rwa [hml_len] at hs
  have hsub_len : P - i = v.length := by omega
  have hv_slice : v = mechSlice P Q i v.length := by
    calc v = (mechList P Q).drop i := hv_drop
      _ = mechSlice P Q i (P - i) := mechList_drop_eq_mechSlice hi_le
      _ = mechSlice P Q i v.length := congrArg (mechSlice P Q i) hsub_len
  have hones_v : shortcutOnes v = Q - (i * Q) / P := by
    rw [hv_slice]
    exact shortcutOnes_mechSlice hP hQP v.length i (by omega)
  set a := shortcutOnes v
  set m := v.length
  by_cases ha0 : a = 0
  · rw [ha0, pow_zero]
    have h2pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have ha_le : (a - 1) * P ≤ m * Q := by
      have hi_lt : i * Q < ((i * Q) / P + 1) * P := by
        have hdiv := Nat.div_add_mod (i * Q) P
        have hmod := Nat.mod_lt (i * Q) (by omega : 0 < P)
        have hmul : ((i * Q) / P + 1) * P = P * ((i * Q) / P) + P := by ring
        omega
      have ha_sub : a - 1 = Q - ((i * Q) / P + 1) := by omega
      have hmul_sub : (a - 1) * P = Q * P - ((i * Q) / P + 1) * P := by
        rw [ha_sub, Nat.sub_mul]
      have hm_eq : m * Q = Q * P - i * Q := by
        have hiP : i + m = P := by omega
        calc m * Q = Q * m := by ring
          _ = Q * (P - i) := by rw [show m = P - i by omega]
          _ = Q * P - Q * i := Nat.mul_sub_left_distrib Q P i
          _ = Q * P - i * Q := by rw [Nat.mul_comm Q i]
      have hq_le_Q : (i * Q) / P + 1 ≤ Q := by omega
      have hqp : ((i * Q) / P + 1) * P ≤ Q * P := Nat.mul_le_mul_right P hq_le_Q
      omega
    have hpow_P : (3 ^ (a - 1)) ^ P ≤ (2 ^ (m + 1)) ^ P := by
      calc (3 ^ (a - 1)) ^ P
          = 3 ^ ((a - 1) * P) := by rw [← Nat.pow_mul]
        _ ≤ 3 ^ (m * Q) := Nat.pow_le_pow_right (by decide) ha_le
        _ = (3 ^ Q) ^ m := by rw [Nat.mul_comm m Q, Nat.pow_mul]
        _ ≤ (2 ^ (P + 1)) ^ m := Nat.pow_le_pow_left hpow m
        _ = 2 ^ (m * P + m) := by rw [← Nat.pow_mul]; congr 1; ring
        _ ≤ 2 ^ (m * P + P) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ (m + 1)) ^ P := by rw [← Nat.pow_mul]; congr 1; ring
    have h3_le : 3 ^ (a - 1) ≤ 2 ^ (m + 1) :=
      (Nat.pow_le_pow_iff_left (by omega : P ≠ 0)).mp hpow_P
    calc 3 ^ a = 3 ^ ((a - 1) + 1) := by rw [Nat.sub_add_cancel ha_pos]
      _ = 3 * 3 ^ (a - 1) := by rw [pow_succ]; ring
      _ ≤ 3 * 2 ^ (m + 1) := Nat.mul_le_mul_left 3 h3_le
      _ = 6 * 2 ^ m := by rw [pow_succ]; ring

theorem asyncBlockOffset_append_suffix (U V : List Bool) :
    ∀ (j : ℕ) (bs suf : List Bool), j ≤ bs.length →
      asyncBlockOffset U V j (bs ++ suf) = asyncBlockOffset U V j bs := by
  intro j
  induction j with
  | zero => intro bs suf _; simp [asyncBlockOffset]
  | succ j ih =>
    intro bs suf hj
    cases bs with
    | nil => simp at hj
    | cons b bs =>
      have hj' : j ≤ bs.length := by simp at hj; omega
      simp only [List.cons_append, asyncBlockOffset, rotateWordLeft1]
      have hl : bs ++ suf ++ [b] = bs ++ (suf ++ [b]) := List.append_assoc bs suf [b]
      have hr : j ≤ bs.length := hj'
      have hleft := ih bs (suf ++ [b]) hr
      have hright := ih bs [b] hr
      rw [hl, hleft, hright]

theorem asyncBlocksWord_split_at (U V : List Bool) :
    ∀ (s : List Bool) (r₀ : ℕ), r₀ < (asyncBlocksWord U V s).length →
      ∃ (j : ℕ) (pref u suf : List Bool),
        j ≤ s.length ∧
        (u <:+ U ∨ u <:+ V) ∧
        1 ≤ u.length ∧
        asyncBlocksWord U V s = pref ++ u ++ suf ∧
        pref.length = r₀ ∧
        ((j < s.length ∧ pref.length + u.length = asyncBlockOffset U V j s) ∨
         (j = s.length ∧ suf = [])) := by
  intro s
  induction s with
  | nil =>
    intro r₀ hr₀
    simp [asyncBlocksWord, genBlocksWord] at hr₀
  | cons b bs ih =>
    intro r₀ hr₀
    set B := if b then V else U
    have hw_eq : asyncBlocksWord U V (b :: bs) = B ++ asyncBlocksWord U V bs := rfl
    by_cases hlt : r₀ < B.length
    · refine ⟨1, B.take r₀, B.drop r₀, asyncBlocksWord U V bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · cases b
        · left; exact ⟨B.take r₀, by simp [B]⟩
        · right; exact ⟨B.take r₀, by simp [B]⟩
      · simp only [List.length_drop]; omega
      · rw [hw_eq, List.take_append_drop]
      · rw [List.length_take]; omega
      · cases bs with
        | nil =>
          right
          refine ⟨rfl, rfl⟩
        | cons b2 bs2 =>
          left
          refine ⟨by simp, ?_⟩
          have hadd : (B.take r₀).length + (B.drop r₀).length = B.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [hadd]
          cases b <;> simp [B, asyncBlockOffset]
    · have hr₀' : r₀ - B.length < (asyncBlocksWord U V bs).length := by
        rw [hw_eq, List.length_append] at hr₀
        omega
      obtain ⟨j', pref', u, suf, hj'_le, hu_suf, hu_pos, hsplit', hpref', hbdry'⟩ :=
        ih (r₀ - B.length) hr₀'
      refine ⟨j' + 1, B ++ pref', u, suf, ?_, hu_suf, hu_pos, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [hw_eq, hsplit']; simp only [List.append_assoc]
      · rw [List.length_append, hpref']; omega
      · rcases hbdry' with ⟨hj'_lt, hsum'⟩ | ⟨hj'_eq, hsuf'⟩
        · left
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          have h_off : asyncBlockOffset U V (j' + 1) (b :: bs) =
              B.length + asyncBlockOffset U V j' (bs ++ [b]) := by
            cases b <;> rfl
          have h_app : asyncBlockOffset U V j' (bs ++ [b]) = asyncBlockOffset U V j' bs :=
            asyncBlockOffset_append_suffix U V j' bs [b] hj'_le
          rw [h_off, h_app, ← hsum', List.length_append, Nat.add_assoc]
        · right
          refine ⟨by simp only [List.length_cons]; omega, hsuf'⟩

private theorem baker_rhin_async_smooth_det_lt
    (U V : List Bool) (a b : ℕ)
    (hU_len_pos : 1 ≤ U.length) (hV_len_pos : 1 ≤ V.length)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hV_sup : 2 ^ V.length ≤ 3 ^ shortcutOnes V)
    (hdet : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hsuf_U : SuffixBounded6 U) (hsuf_V : SuffixBounded6 V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord U V s)
        (k % (asyncBlocksWord U V s).length)) (x k) (x (k + 1))) →
      2 ^ a * 3 ^ b < 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 * 3 ^ shortcutOnes U := by
  set w := asyncBlocksWord U V s
  have hw_ones_ge : 1 ≤ shortcutOnes w := by
    have hc : 1 ≤ s.count false ∨ 1 ≤ s.count true := by
      cases s with
      | nil => contradiction
      | cons hd tl => cases hd <;> simp
    change 1 ≤ shortcutOnes (asyncBlocksWord U V s)
    rw [asyncBlocksWord_shortcutOnes]
    rcases hc with hf | ht <;> nlinarith
  have hf_mem : 1 ≤ s.count false := by
    by_contra hc0
    have hcf : s.count false = 0 := by omega
    have hw_len : w.length = V.length * s.count true := by
      dsimp [w]; rw [asyncBlocksWord_length, hcf]; ring
    have hw_ones : shortcutOnes w = shortcutOnes V * s.count true := by
      dsimp [w]; rw [asyncBlocksWord_shortcutOnes, hcf]; ring
    have hge : 2 ^ w.length ≤ 3 ^ shortcutOnes w := by
      rw [hw_len, hw_ones, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hV_sup (s.count true)
    omega
  have hU_le_w : U.length ≤ w.length := by
    dsimp [w]; rw [asyncBlocksWord_length]
    nlinarith
  intro x hx_per hstep
  obtain ⟨r₀, hr₀_lt, _, hr₀_poly⟩ :=
    baker_rhin_cycle_min_poly_bound w hw_ones_ge hratio x hx_per hstep
  obtain ⟨j, pref, u, suf, _, hu_suf, hu_pos, hw_split, hpref_len, hbdry⟩ :=
    asyncBlocksWord_split_at U V s r₀ hr₀_lt
  have hsuf_u : SuffixBounded6 u := by
    rcases hu_suf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · intro v hv; exact hsuf_U v (hv.trans ⟨p, rfl⟩)
    · intro v hv; exact hsuf_V v (hv.trans ⟨p, rfl⟩)
  have hw_len_split : w.length = pref.length + u.length + suf.length := by
    change (asyncBlocksWord U V s).length = pref.length + u.length + suf.length
    rw [hw_split, List.length_append, List.length_append]
  have hu_le_w : u.length ≤ w.length := by omega
  have hu_steps : ∀ k < u.length, IsCollatzStep (wordAt u k) (x (r₀ + k)) (x (r₀ + k + 1)) := by
    intro k hk
    have hlt_w : r₀ + k < w.length := by omega
    have hmod : (r₀ + k) % w.length = r₀ + k := Nat.mod_eq_of_lt hlt_w
    have hwat : wordAt w (r₀ + k) = wordAt u k := by
      dsimp [w]
      rw [hw_split, ← hpref_len]
      exact wordAt_append_middle pref u suf hk
    have hs := hstep (r₀ + k)
    rw [hmod, hwat] at hs
    exact hs
  have hblk_u := collatz_block_eq_wordC u.length (wordAt u) (fun k => x (r₀ + k))
    (fun k hk => by simpa [Nat.add_assoc] using hu_steps k hk)
  rw [onesTotal_eq_shortcutOnes u, wordC_eq_shortcutWordDrift u] at hblk_u
  have h3_u : 3 ^ shortcutOnes u ≤ 6 * 2 ^ u.length := hsuf_u u ⟨[], rfl⟩
  have hdr_u : shortcutWordDrift u ≤ 6 * u.length * 2 ^ u.length :=
    drift_le_of_suffixBounded6 hsuf_u
  have hnext_le : x (r₀ + u.length) ≤ 6 * x r₀ + 6 * u.length := by
    have h2pos : 0 < 2 ^ u.length := Nat.pow_pos (by decide)
    have hmul : 2 ^ u.length * x (r₀ + u.length) ≤ 2 ^ u.length * (6 * x r₀ + 6 * u.length) := by
      calc 2 ^ u.length * x (r₀ + u.length)
          = 3 ^ shortcutOnes u * x r₀ + shortcutWordDrift u := hblk_u
        _ ≤ (6 * 2 ^ u.length) * x r₀ + 6 * u.length * 2 ^ u.length := by
            have h1 : 3 ^ shortcutOnes u * x r₀ ≤ (6 * 2 ^ u.length) * x r₀ :=
              Nat.mul_le_mul_right _ h3_u
            omega
        _ = 2 ^ u.length * (6 * x r₀ + 6 * u.length) := by ring
    exact Nat.le_of_mul_le_mul_left hmul h2pos
  have hfloor_bdry : ∀ j',
      2 ^ a * 3 ^ b ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (asyncBlockOffset U V j' s) +
          shortcutWordDrift U := by
    intro j'
    have hrot := periodic_collatz_trajectory_rot_eq w (by omega) hratio.le x hx_per hstep
      (asyncBlockOffset U V j' s)
    exact async_smooth_det_all_block_boundaries_floor U V a b
      hU_len_pos hV_len_pos hU_ones hV_ones hU_sub (Or.inl hdet) hnd_U
      s hs_ne hratio j' (x (asyncBlockOffset U V j' s)) hrot
  have hbdry_bound : ∃ j', x (asyncBlockOffset U V j' s) ≤ 6 * x r₀ + 6 * u.length := by
    rcases hbdry with ⟨_, hsum_eq⟩ | ⟨_, hsuf_nil⟩
    · refine ⟨j, ?_⟩
      rw [← hsum_eq, hpref_len]
      exact hnext_le
    · refine ⟨0, ?_⟩
      have hlen_w : r₀ + u.length = w.length := by
        rw [hsuf_nil, List.length_nil, hpref_len] at hw_len_split
        omega
      have hper0 : x (r₀ + u.length) = x 0 := by
        rw [hlen_w]
        simpa using hx_per 0
      simpa [asyncBlockOffset, hper0] using hnext_le
  obtain ⟨j', hx_bdry⟩ := hbdry_bound
  have hfl := hfloor_bdry j'
  have hdr_U : shortcutWordDrift U ≤ 6 * U.length * 2 ^ U.length :=
    drift_le_of_suffixBounded6 hsuf_U
  have hU_diff_le : 2 ^ U.length - 3 ^ shortcutOnes U ≤ 3 ^ shortcutOnes U := by omega
  have hdr_U_scaled : shortcutWordDrift U ≤ 12 * w.length * 3 ^ shortcutOnes U := by
    calc shortcutWordDrift U ≤ 6 * U.length * 2 ^ U.length := hdr_U
      _ ≤ 6 * U.length * (2 * 3 ^ shortcutOnes U) := Nat.mul_le_mul_left _ hU_two
      _ = 12 * U.length * 3 ^ shortcutOnes U := by ring
      _ ≤ 12 * w.length * 3 ^ shortcutOnes U :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hU_le_w)
  have h3U_pos : 0 < 3 ^ shortcutOnes U := Nat.pow_pos (by decide)
  have h2V_mul : 2 ^ a * 3 ^ b ≤
      (x (asyncBlockOffset U V j' s) + 12 * w.length) * 3 ^ shortcutOnes U := by
    calc 2 ^ a * 3 ^ b
        ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * x (asyncBlockOffset U V j' s) +
            shortcutWordDrift U := hfl
      _ ≤ 3 ^ shortcutOnes U * x (asyncBlockOffset U V j' s) +
            12 * w.length * 3 ^ shortcutOnes U := by
          have h1 := Nat.mul_le_mul_right (x (asyncBlockOffset U V j' s)) hU_diff_le
          omega
      _ = (x (asyncBlockOffset U V j' s) + 12 * w.length) * 3 ^ shortcutOnes U := by ring
  have hw_pos : 1 ≤ w.length := by omega
  have hw_le_pow15 : w.length ≤ w.length ^ 15 := Nat.le_self_pow (by decide) w.length
  have hconst_lt : 30 * 10 ^ 55 + 18 < 2 ^ 189 := by norm_num
  have hw15_pos : 0 < w.length ^ 15 := Nat.pow_pos hw_pos
  have h6x : 6 * x r₀ ≤ 6 * (5 * 10 ^ 55 * w.length ^ 15) := Nat.mul_le_mul_left 6 hr₀_poly
  have h6x' : 6 * (5 * 10 ^ 55 * w.length ^ 15) = 30 * 10 ^ 55 * w.length ^ 15 := by ring
  have h18_pow : 18 * w.length ≤ 18 * w.length ^ 15 := Nat.mul_le_mul_left 18 hw_le_pow15
  have hcap_lt : x (asyncBlockOffset U V j' s) + 12 * w.length < 2 ^ 189 * w.length ^ 15 := by
    calc x (asyncBlockOffset U V j' s) + 12 * w.length
        ≤ (6 * x r₀ + 6 * u.length) + 12 * w.length := Nat.add_le_add_right hx_bdry _
      _ ≤ 6 * x r₀ + 18 * w.length := by
          have : 6 * u.length ≤ 6 * w.length := Nat.mul_le_mul_left 6 hu_le_w
          omega
      _ ≤ 30 * 10 ^ 55 * w.length ^ 15 + 18 * w.length ^ 15 := by
          exact Nat.add_le_add (h6x' ▸ h6x) h18_pow
      _ = (30 * 10 ^ 55 + 18) * w.length ^ 15 := by ring
      _ < 2 ^ 189 * w.length ^ 15 := Nat.mul_lt_mul_of_pos_right hconst_lt hw15_pos
  exact lt_of_le_of_lt h2V_mul (Nat.mul_lt_mul_of_pos_right hcap_lt h3U_pos)

/-- **Theorem (Baker–Rhin × Lower Stern–Brocot Infinite Tower Exclusion):**
for **any** lower Stern–Brocot convergent pair `(U, V)` (`IsLowerSternBrocotPair U V`) satisfying:
- straddling slopes `3 ^ |U|₁ < 2 ^ |U| ≤ 2 * 3 ^ |U|₁` (`1 ≤ |U|₁`) and `2 ^ |V| ≤ 3 ^ |V|₁` (`1 ≤ |V|₁`),
- base non-divisibility `(2 ^ |U| - 3 ^ |U|₁) ∤ C(U)`, and
- suffix bounds `SuffixBounded6 U` and `SuffixBounded6 V` (proved unconditionally for all
  mechanical blocks in `mechList_suffixBounded6`),
**every** asynchronous selector `s ≠ []` whose word `w = asyncBlocksWord U V s` satisfies
`3 ^ |w|₁ < 2 ^ |w|` and `2 ^ 189 * |w| ^ 15 ≤ 2 ^ (|V| - 1)` admits **no** `|w|`-periodic
`IsCollatzStep` Collatz trajectory. -/
theorem baker_rhin_stern_brocot_tower_no_cycle
    (U V : List Bool)
    (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hV_sup : 2 ^ V.length ≤ 3 ^ shortcutOnes V)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hsuf_U : SuffixBounded6 U) (hsuf_V : SuffixBounded6 V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (hS_cap : 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 ≤ 2 ^ (V.length - 1)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord U V s)
        (k % (asyncBlocksWord U V s).length)) (x k) (x (k + 1))) →
      False := by
  have hU_len_pos : 1 ≤ U.length := by
    have h2 : 1 < 2 ^ U.length := by
      have h3 : 1 ≤ 3 ^ shortcutOnes U := Nat.one_le_pow _ _ (by decide)
      omega
    by_contra h0
    have hlen0 : U.length = 0 := by omega
    rw [hlen0] at h2
    simp at h2
  have hV_len_pos : 1 ≤ V.length := by
    have hle := shortcutOnes_le_length V
    omega
  intro x hx_per hstep
  have hlt := baker_rhin_async_smooth_det_lt U V (V.length - 1) (shortcutOnes U)
    hU_len_pos hV_len_pos hU_ones hV_ones hU_sub hU_two hV_sup
    (lowerSternBrocotPair_stammerDet hsb) hnd_U hsuf_U hsuf_V s hs_ne hratio x hx_per hstep
  have h3U_pos : 0 < 3 ^ shortcutOnes U := Nat.pow_pos (by decide)
  have h2V_lt : 2 ^ (V.length - 1) < 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 :=
    Nat.lt_of_mul_lt_mul_right hlt
  exact absurd h2V_lt (not_lt_of_ge hS_cap)

/-- **Theorem (Baker–Rhin × Upper Stern–Brocot Infinite Tower Exclusion):**
for **any** upper Stern–Brocot convergent pair `(U, V)` (`IsUpperSternBrocotPair U V`) satisfying
the same straddling-slope, base non-divisibility, and suffix hypotheses, **every** asynchronous
selector `s ≠ []` whose word `w = asyncBlocksWord U V s` satisfies `3 ^ |w|₁ < 2 ^ |w|` and
`2 ^ 189 * |w| ^ 15 * 3 ^ |U|₁ ≤ 2 ^ (|U| - 1) * 3 ^ (|V|₁ - 1)` admits **no** `|w|`-periodic
`IsCollatzStep` Collatz trajectory. -/
theorem baker_rhin_upper_stern_brocot_tower_no_cycle
    (U V : List Bool)
    (hsb : IsUpperSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hV_sup : 2 ^ V.length ≤ 3 ^ shortcutOnes V)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hsuf_U : SuffixBounded6 U) (hsuf_V : SuffixBounded6 V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (hS_cap : 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 * 3 ^ shortcutOnes U ≤
      2 ^ (U.length - 1) * 3 ^ (shortcutOnes V - 1)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord U V s)
        (k % (asyncBlocksWord U V s).length)) (x k) (x (k + 1))) →
      False := by
  have hU_len_pos : 1 ≤ U.length := by
    have h2 : 1 < 2 ^ U.length := by
      have h3 : 1 ≤ 3 ^ shortcutOnes U := Nat.one_le_pow _ _ (by decide)
      omega
    by_contra h0
    have hlen0 : U.length = 0 := by omega
    rw [hlen0] at h2
    simp at h2
  have hV_len_pos : 1 ≤ V.length := by
    have hle := shortcutOnes_le_length V
    omega
  intro x hx_per hstep
  have hlt := baker_rhin_async_smooth_det_lt U V (U.length - 1) (shortcutOnes V - 1)
    hU_len_pos hV_len_pos hU_ones hV_ones hU_sub hU_two hV_sup
    (upperSternBrocotPair_stammerDet hsb) hnd_U hsuf_U hsuf_V s hs_ne hratio x hx_per hstep
  exact absurd hlt (not_lt_of_ge hS_cap)

/-- Stern–Brocot Level 4 upper partner `c1054List := mechList 1054 665` (`2^1054 < 3^665 ≤ 2^1055`),
paired with `c485List` (`|U| = 485, |V| = 1054`, `(c485List, c1054List)` is 2 right steps
past `(c485List, c84List)`). -/
def c1054List : List Bool := mechList 1054 665

private theorem c485List_eq_mechList : c485List = mechList 485 306 := by
  rfl

private theorem c1054List_eq_append : c485List ++ (c485List ++ c84List) = c1054List := by
  set_option maxRecDepth 8192 in decide

private theorem c485_c1054_specs :
    c485List.length = 485 ∧ (fastOnesDrift c485List).1 = 306 ∧
    c1054List.length = 1054 ∧ (fastOnesDrift c1054List).1 = 665 ∧
    3 ^ 306 < 2 ^ 485 ∧ 2 ^ 485 ≤ 2 * 3 ^ 306 ∧
    2 ^ 1054 < 3 ^ 665 ∧ 3 ^ 665 ≤ 2 ^ 1055 := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 2048 in decide

/-- **Corollary (Explicit Level-4 Stern–Brocot Closure `{c485, c1054}^*` up to `S ≤ 2^57`):**
combining `baker_rhin_stern_brocot_tower_no_cycle` with `(c485List, c1054List)` unconditionally
excludes **every** asynchronous word `w = asyncBlocksWord c485List c1054List s` (`s ≠ []`) with
`3 ^ |w|₁ < 2 ^ |w|` and total length `|w| ≤ 2 ^ 57 ≈ 1.44 × 10^17` (across arbitrary block counts
and slopes accumulating near `log₃ 2`, where `x₀` exceeds `2^92`). -/
theorem c485_c1054_sub_two_pow_57_no_cycle
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 57) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord c485List c1054List s)
        (k % (asyncBlocksWord c485List c1054List s).length)) (x k) (x (k + 1))) →
      False := by
  set_option exponentiation.threshold 2048 in
  have hsp := c485_c1054_specs
  have hs485 := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := by
    rw [← fastOnesDrift_fst c485List]; exact hsp.2.1
  have h1054_ones : shortcutOnes c1054List = 665 := by
    rw [← fastOnesDrift_fst c1054List]; exact hsp.2.2.2.1
  have hnd_485 : ¬ ((2 ^ c485List.length - 3 ^ shortcutOnes c485List) ∣ shortcutWordDrift c485List) := by
    rw [hsp.1, h485_ones, ← fastOnesDrift_snd c485List]
    exact hs485.2.2.2.2.2.2.2.1
  have hsb : IsLowerSternBrocotPair c485List c1054List := by
    rw [← c1054List_eq_append]
    exact .right (.right cf_tower_levels_sternBrocot_witnesses.2.2)
  have hsuf_485 : SuffixBounded6 c485List := by
    rw [c485List_eq_mechList]
    exact mechList_suffixBounded6 (by decide) (by decide)
      (le_trans hsp.2.2.2.2.1.le (by set_option exponentiation.threshold 2048 in decide))
  have hsuf_1054 : SuffixBounded6 c1054List := by
    exact mechList_suffixBounded6 (by decide) (by decide) hsp.2.2.2.2.2.2.2
  have hS_cap : 2 ^ 189 * (asyncBlocksWord c485List c1054List s).length ^ 15 ≤
      2 ^ (c1054List.length - 1) := by
    rw [hsp.2.2.1]
    have hpow15 : (asyncBlocksWord c485List c1054List s).length ^ 15 ≤ (2 ^ 57) ^ 15 :=
      Nat.pow_le_pow_left hS_le 15
    calc 2 ^ 189 * (asyncBlocksWord c485List c1054List s).length ^ 15
        ≤ 2 ^ 189 * (2 ^ 57) ^ 15 := Nat.mul_le_mul_left _ hpow15
      _ = 2 ^ 1044 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (1054 - 1) := Nat.pow_le_pow_right (by decide) (by decide)
  exact baker_rhin_stern_brocot_tower_no_cycle c485List c1054List hsb
    (by rw [h485_ones]; decide) (by rw [h1054_ones]; decide)
    (by rw [hsp.1, h485_ones]; exact hsp.2.2.2.2.1)
    (by rw [hsp.1, h485_ones]; exact hsp.2.2.2.2.2.1)
    (by rw [hsp.2.2.1, h1054_ones]; exact hsp.2.2.2.2.2.2.1.le)
    hnd_485 hsuf_485 hsuf_1054 s hs_ne hratio hS_cap

end CollatzAnalytic.DiophantineCycleBounds
