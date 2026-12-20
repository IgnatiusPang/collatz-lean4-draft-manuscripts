/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic

/-!
# Elementary `2`-Adic Valuation Peeling on Ordered `K`-Slack `{2, 3}`-Unit Sums (`#598` Base)

Proves unconditionally (`0` axioms, constructive finite bounds):
1. `two_adic_ordered_unit_peeling`: Master peeling induction preserving the slack constant `K`
   identically at every merge step `(c₀, e₀, E₀) + (c₁, e₁, E₁) ↦ (c₀ · 3^Δe / 2^ΔE + c₁, e₁, E₁)`.
2. `alpha0_ne_zero_altitude_collapse` (**Theorem A**): Repeatedly stripping proper vanishing
   prefixes proves `2 ^ (T - E_last) * |rhs| ≤ M(cs, K)` for every non-zero `rhs`.
3. `alpha0_eq_zero_bounded_vanishing_slice` (**Theorem B**): Setting `rhs = 0` on the non-zero
   support of a linear relation produces a contiguous vanishing slice `[m₀, m₁]` (`m₀ < m₁`) with
   bounded spans `E_{m₁} - E_{m₀} ≤ M` and `e_{m₀} - e_{m₁} ≤ M`, and `mergeSlice` strictly reduces
   list length while preserving `IsOrderedSlack (2 * K + M) T` and `E'_0 = 0` when `X₀` is odd.
-/

namespace CollatzAnalytic.TwoAdicValuationPeelingBase

open scoped BigOperators Classical

/-- Single term `coeff * 3^e * 2^E` in an ordered `{2, 3}`-unit sum. -/
structure OrderedUnitTerm where
  coeff : ℤ
  e : ℕ
  E : ℕ
  deriving Repr, DecidableEq

/-- Integer evaluation of a single ordered `{2, 3}`-unit term. -/
def OrderedUnitTerm.eval (t : OrderedUnitTerm) : ℤ :=
  t.coeff * (3 : ℤ) ^ t.e * (2 : ℤ) ^ t.E

/-- Integer sum of a list of ordered `{2, 3}`-unit terms. -/
def unitSum : List OrderedUnitTerm → ℤ
  | [] => 0
  | t :: rest => t.eval + unitSum rest

@[simp] lemma unitSum_nil : unitSum [] = 0 := rfl
@[simp] lemma unitSum_cons (t : OrderedUnitTerm) (rest : List OrderedUnitTerm) :
    unitSum (t :: rest) = t.eval + unitSum rest := rfl

lemma unitSum_append (l₁ l₂ : List OrderedUnitTerm) :
    unitSum (l₁ ++ l₂) = unitSum l₁ + unitSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons t rest ih => simp [ih]; ring

/-- Ordered `K`-slack predicate: non-zero coefficients, strictly increasing `2`-exponents `< T`,
non-increasing `3`-exponents, `eᵢ - e_{i+1} ≤ (E_{i+1} - Eᵢ) + K`, and terminal
`e_last ≤ (T - E_last) + K`. -/
def IsOrderedSlack (K T : ℕ) : List OrderedUnitTerm → Prop
  | [] => False
  | [t] => t.coeff ≠ 0 ∧ t.E < T ∧ t.e ≤ (T - t.E) + K
  | t₀ :: t₁ :: rest =>
      t₀.coeff ≠ 0 ∧ t₀.E < t₁.E ∧ t₁.e ≤ t₀.e ∧
        t₀.e - t₁.e ≤ (t₁.E - t₀.E) + K ∧
        IsOrderedSlack K T (t₁ :: rest)

lemma isOrderedSlack_ne_nil {K T : ℕ} {ts : List OrderedUnitTerm}
    (h : IsOrderedSlack K T ts) : ts ≠ [] := by
  cases ts <;> simp_all [IsOrderedSlack]

lemma isOrderedSlack_head_coeff_ne_zero {K T : ℕ} {t : OrderedUnitTerm}
    {rest : List OrderedUnitTerm} (h : IsOrderedSlack K T (t :: rest)) : t.coeff ≠ 0 := by
  cases rest <;> exact h.1

lemma isOrderedSlack_all_coeff_ne_zero {K T : ℕ} {ts : List OrderedUnitTerm}
    (h : IsOrderedSlack K T ts) : ∀ t ∈ ts, t.coeff ≠ 0 := by
  induction ts with
  | nil => exact absurd rfl (isOrderedSlack_ne_nil h)
  | cons t₀ rest ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact isOrderedSlack_head_coeff_ne_zero h
      · cases rest with
        | nil => simp at ht'
        | cons t₁ rest' => exact ih h.2.2.2.2 t ht'

lemma isOrderedSlack_drop {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm} {m : ℕ}, IsOrderedSlack K T ts → m < ts.length →
      IsOrderedSlack K T (ts.drop m)
  | [], _, h, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | _ :: _, 0, h, _ => by simpa using h
  | [_], _ + 1, _, hm => by simp at hm
  | _ :: t₁ :: rest, m + 1, h, hm =>
      isOrderedSlack_drop (ts := t₁ :: rest) (m := m) h.2.2.2.2 (by simp at hm ⊢; omega)

lemma isOrderedSlack_mono_K {K₁ K₂ T : ℕ} (hK : K₁ ≤ K₂) :
    ∀ {ts : List OrderedUnitTerm}, IsOrderedSlack K₁ T ts → IsOrderedSlack K₂ T ts
  | [], h => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], h => ⟨h.1, h.2.1, le_trans h.2.2 (by omega)⟩
  | _ :: t₁ :: rest, h =>
      ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2.1 (by omega),
        isOrderedSlack_mono_K hK (ts := t₁ :: rest) h.2.2.2.2⟩

lemma isOrderedSlack_getLast_props {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm} (h : IsOrderedSlack K T ts),
      let last := ts[ts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr (isOrderedSlack_ne_nil h))
        Nat.one_pos)
      last.coeff ≠ 0 ∧ last.E < T ∧ last.e ≤ (T - last.E) + K
  | [], h => absurd rfl (isOrderedSlack_ne_nil h)
  | [t], h => h
  | _ :: t₁ :: rest, h => by
      have ih := isOrderedSlack_getLast_props (ts := t₁ :: rest) h.2.2.2.2
      simpa using ih

lemma isOrderedSlack_E_lt_T {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm}, IsOrderedSlack K T ts → ∀ (i : ℕ) (hi : i < ts.length),
      (ts[i]'hi).E < T
  | [], h, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], h, 0, _ => h.2.1
  | [_], _, _ + 1, hi => by simp at hi
  | _ :: t₁ :: rest, h, 0, _ => by
      have h1 := isOrderedSlack_E_lt_T h.2.2.2.2 0 (by simp)
      simp at h1 ⊢
      exact lt_trans h.2.1 h1
  | _ :: t₁ :: rest, h, i + 1, hi =>
      isOrderedSlack_E_lt_T (ts := t₁ :: rest) h.2.2.2.2 i (by simp at hi ⊢; omega)

lemma isOrderedSlack_E_mono {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm}, IsOrderedSlack K T ts → ∀ {i j : ℕ}
      (hi : i < ts.length) (hj : j < ts.length), i ≤ j →
      (ts[i]'hi).E ≤ (ts[j]'hj).E
  | [], h, _, _, _, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], _, 0, 0, _, _, _ => le_rfl
  | [_], _, _ + 1, _, hi, _, _ => by simp at hi
  | [_], _, _, _ + 1, _, hj, _ => by simp at hj
  | _ :: _ :: _, _, 0, 0, _, _, _ => le_rfl
  | _ :: t₁ :: rest, h, 0, j + 1, _, hj, _ => by
      have ih := isOrderedSlack_E_mono (ts := t₁ :: rest) h.2.2.2.2
        (i := 0) (j := j) (by simp) (by simp at hj ⊢; omega) (Nat.zero_le j)
      simp at ih ⊢
      exact le_trans (le_of_lt h.2.1) ih
  | _ :: _ :: _, _, _ + 1, 0, _, _, hij => by omega
  | _ :: t₁ :: rest, h, i + 1, j + 1, hi, hj, hij =>
      isOrderedSlack_E_mono (ts := t₁ :: rest) h.2.2.2.2
        (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)

lemma isOrderedSlack_E_strict_mono {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm} (_h : IsOrderedSlack K T ts) {i j : ℕ}
      (hi : i < ts.length) (hj : j < ts.length), i < j →
      (ts[i]'hi).E < (ts[j]'hj).E
  | [], h, _, _, _, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], _, 0, 0, _, _, hij => by omega
  | [_], _, _ + 1, _, hi, _, _ => by simp at hi
  | [_], _, _, _ + 1, _, hj, _ => by simp at hj
  | _ :: t₁ :: rest, h, 0, j + 1, _, hj, _ => by
      have ih := isOrderedSlack_E_mono (ts := t₁ :: rest) h.2.2.2.2
        (i := 0) (j := j) (by simp) (by simp at hj ⊢; omega) (Nat.zero_le j)
      simp at ih ⊢
      exact lt_of_lt_of_le h.2.1 ih
  | _ :: _ :: _, _, _ + 1, 0, _, _, hij => by omega
  | _ :: _ :: _, _, 0, 0, _, _, hij => by omega
  | _ :: t₁ :: rest, h, i + 1, j + 1, hi, hj, hij =>
      isOrderedSlack_E_strict_mono (ts := t₁ :: rest) h.2.2.2.2
        (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)

lemma isOrderedSlack_e_anti {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm} (_h : IsOrderedSlack K T ts) {i j : ℕ}
      (hi : i < ts.length) (hj : j < ts.length), i ≤ j →
      (ts[j]'hj).e ≤ (ts[i]'hi).e
  | [], h, _, _, _, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], _, 0, 0, _, _, _ => le_rfl
  | [_], _, _ + 1, _, hi, _, _ => by simp at hi
  | [_], _, _, _ + 1, _, hj, _ => by simp at hj
  | _ :: _ :: _, _, 0, 0, _, _, _ => le_rfl
  | _ :: t₁ :: rest, h, 0, j + 1, _, hj, _ => by
      have ih := isOrderedSlack_e_anti (ts := t₁ :: rest) h.2.2.2.2
        (i := 0) (j := j) (by simp) (by simp at hj ⊢; omega) (Nat.zero_le j)
      simp at ih ⊢
      exact le_trans ih h.2.2.1
  | _ :: _ :: _, _, _ + 1, 0, _, _, hij => by omega
  | _ :: t₁ :: rest, h, i + 1, j + 1, hi, hj, hij =>
      isOrderedSlack_e_anti (ts := t₁ :: rest) h.2.2.2.2
        (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)

lemma isOrderedSlack_tail_two_pow_dvd {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm}, IsOrderedSlack K T ts → ∀ {i : ℕ} (hi : i < ts.length),
      (2 : ℤ) ^ (ts[i]'hi).E ∣ unitSum (ts.drop i)
  | [], h, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], _, 0, _ => by
      simp [OrderedUnitTerm.eval]
  | [_], _, _ + 1, hi => by simp at hi
  | t₀ :: t₁ :: rest, h, 0, _ => by
      have h1 : (2 : ℤ) ^ t₁.E ∣ unitSum (t₁ :: rest) :=
        isOrderedSlack_tail_two_pow_dvd h.2.2.2.2 (i := 0) (by simp)
      have hpow : (2 : ℤ) ^ t₀.E ∣ (2 : ℤ) ^ t₁.E := pow_dvd_pow 2 (le_of_lt h.2.1)
      simp only [List.drop_zero, List.getElem_cons_zero, unitSum_cons]
      refine dvd_add ?_ (dvd_trans hpow h1)
      exact ⟨t₀.coeff * (3 : ℤ) ^ t₀.e, by simp [OrderedUnitTerm.eval]; ring⟩
  | _ :: t₁ :: rest, h, i + 1, hi =>
      isOrderedSlack_tail_two_pow_dvd (ts := t₁ :: rest) h.2.2.2.2 (i := i) (by simp at hi ⊢; omega)

/-! ## 1. Elementary `2`-Adic Divisibility Helpers -/

lemma two_pow_dvd_of_mul_three_pow {a e : ℕ} {c : ℤ}
    (h : (2 : ℤ) ^ a ∣ c * (3 : ℤ) ^ e) : (2 : ℤ) ^ a ∣ c := by
  have hcop : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ e) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (by decide : Nat.Coprime 2 3).pow a e
  exact hcop.dvd_of_dvd_mul_right h

lemma le_natAbs_of_two_pow_dvd {a : ℕ} {c : ℤ} (hc : c ≠ 0) (h : (2 : ℤ) ^ a ∣ c) :
    a ≤ c.natAbs := by
  have hdvd_nat : 2 ^ a ∣ c.natAbs := by
    have : ((2 ^ a : ℕ) : ℤ) ∣ c := by simpa using h
    exact Int.natCast_dvd.mp this
  have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hle : 2 ^ a ≤ c.natAbs := Nat.le_of_dvd hpos hdvd_nat
  exact le_trans (le_of_lt Nat.lt_two_pow_self) hle

/-! ## 2. Master `2`-Adic Valuation-Peeling Lemma (Constant Slack `K`) -/

/-- Exact statement of the conclusion of the Master `2`-Adic Valuation-Peeling Lemma. -/
def PeelConclusion (M T : ℕ) (rhs : ℤ) (ts : List OrderedUnitTerm) : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ m ≤ ts.length ∧
    (rhs ≠ 0 → m < ts.length) ∧
    unitSum (ts.take m) = 0 ∧
    (∃ (h0 : 0 < ts.length) (hm : m - 1 < ts.length),
      (ts[m - 1]'hm).E - (ts[0]'h0).E ≤ M ∧
      (ts[0]'h0).e - (ts[m - 1]'hm).e ≤ M)) ∨
  (rhs ≠ 0 ∧
    (∃ (h0 : 0 < ts.length) (hl : ts.length - 1 < ts.length),
      T - (ts[0]'h0).E ≤ M ∧
      (ts[0]'h0).e ≤ M ∧
      (2 : ℤ) ^ (T - (ts[ts.length - 1]'hl).E) * |rhs| ≤ M))

lemma peelConclusion_mono {M₁ M₂ T : ℕ} {rhs : ℤ} {ts : List OrderedUnitTerm}
    (hM : M₁ ≤ M₂) (hc : PeelConclusion M₁ T rhs ts) : PeelConclusion M₂ T rhs ts := by
  rcases hc with ⟨m, hm1, hm2, hmr, hsum, h0, hm, hE, he⟩ | ⟨hr, h0, hl, hT, he, hbd⟩
  · left
    exact ⟨m, hm1, hm2, hmr, hsum, h0, hm, le_trans hE hM, le_trans he hM⟩
  · right
    refine ⟨hr, h0, hl, le_trans hT hM, le_trans he hM, le_trans hbd (by exact_mod_cast hM)⟩

/-- **Master `2`-Adic Valuation-Peeling Lemma:**
For any non-empty list `cs` of non-zero integers and slack `K : ℕ`, there exists an explicit
bound `M : ℕ` such that every ordered `K`-slack solution `unitSum ts = 2^T * rhs` satisfies
`PeelConclusion M T rhs ts`. Merging the two lowest-`2`-exponent terms preserves `K` literally. -/
theorem two_adic_ordered_unit_peeling :
    ∀ (cs : List ℤ) (K : ℕ), cs ≠ [] → (∀ c ∈ cs, c ≠ 0) →
      ∃ M : ℕ, ∀ (T : ℕ) (rhs : ℤ) (ts : List OrderedUnitTerm),
        ts.map (·.coeff) = cs →
        IsOrderedSlack K T ts →
        unitSum ts = (2 : ℤ) ^ T * rhs →
        PeelConclusion M T rhs ts := by
  intro cs
  induction hlen : cs.length using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
      intro K hne hnz
      match cs with
      | [] => exact absurd rfl hne
      | [c₀] =>
          have hc₀ : c₀ ≠ 0 := hnz c₀ (by simp)
          refine ⟨c₀.natAbs * 3 ^ (c₀.natAbs + K) + (c₀.natAbs + K),
            fun T rhs ts hmap hsl hsum => ?_⟩
          match ts with
          | [t₀] =>
              have ht0c : t₀.coeff = c₀ := by simpa using hmap
              have hE_lt : t₀.E < T := hsl.2.1
              have he_le : t₀.e ≤ (T - t₀.E) + K := hsl.2.2
              have heq : t₀.coeff * (3 : ℤ) ^ t₀.e * (2 : ℤ) ^ t₀.E = (2 : ℤ) ^ T * rhs := by
                simpa [OrderedUnitTerm.eval] using hsum
              have hrhs_ne : rhs ≠ 0 := by
                intro h0
                rw [h0, mul_zero] at heq
                have h3 : (3 : ℤ) ^ t₀.e ≠ 0 := by positivity
                have h2 : (2 : ℤ) ^ t₀.E ≠ 0 := by positivity
                exact hsl.1 (by
                  rcases mul_eq_zero.mp heq with hL | hR
                  · rcases mul_eq_zero.mp hL with hc | h3z
                    · exact hc
                    · exact absurd h3z h3
                  · exact absurd hR h2)
              have hgap_eq : (2 : ℤ) ^ (T - t₀.E) * rhs = c₀ * (3 : ℤ) ^ t₀.e := by
                have h2T : (2 : ℤ) ^ T = (2 : ℤ) ^ (T - t₀.E) * (2 : ℤ) ^ t₀.E := by
                  conv_lhs => rw [show T = (T - t₀.E) + t₀.E by omega]
                  rw [pow_add]
                rw [h2T, ht0c] at heq
                have h2ne : (2 : ℤ) ^ t₀.E ≠ 0 := by positivity
                have hmul : ((2 : ℤ) ^ (T - t₀.E) * rhs) * (2 : ℤ) ^ t₀.E =
                    (c₀ * (3 : ℤ) ^ t₀.e) * (2 : ℤ) ^ t₀.E := by linarith
                exact mul_right_cancel₀ h2ne hmul
              have hdvd : (2 : ℤ) ^ (T - t₀.E) ∣ c₀ :=
                two_pow_dvd_of_mul_three_pow (e := t₀.e) ⟨rhs, by linarith⟩
              have hgap_le : T - t₀.E ≤ c₀.natAbs := le_natAbs_of_two_pow_dvd hc₀ hdvd
              have he_bd : t₀.e ≤ c₀.natAbs + K := by omega
              have hprod_bd : (2 : ℤ) ^ (T - t₀.E) * |rhs| ≤
                  (c₀.natAbs * 3 ^ (c₀.natAbs + K) + (c₀.natAbs + K) : ℕ) := by
                have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (T - t₀.E) := by positivity
                have habs : (2 : ℤ) ^ (T - t₀.E) * |rhs| = |c₀| * (3 : ℤ) ^ t₀.e := by
                  calc (2 : ℤ) ^ (T - t₀.E) * |rhs|
                      = |(2 : ℤ) ^ (T - t₀.E) * rhs| := by
                        rw [abs_mul, abs_of_nonneg hpos]
                    _ = |c₀ * (3 : ℤ) ^ t₀.e| := by rw [hgap_eq]
                    _ = |c₀| * (3 : ℤ) ^ t₀.e := by
                        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ t₀.e)]
                rw [habs]
                have h3le : (3 : ℤ) ^ t₀.e ≤ (3 : ℤ) ^ (c₀.natAbs + K) :=
                  pow_le_pow_right₀ (by norm_num) he_bd
                have hc_abs : |c₀| = (c₀.natAbs : ℤ) := Int.abs_eq_natAbs c₀
                rw [hc_abs]
                push_cast
                have hm : (c₀.natAbs : ℤ) * (3 : ℤ) ^ t₀.e ≤
                    (c₀.natAbs : ℤ) * (3 : ℤ) ^ (c₀.natAbs + K) :=
                  mul_le_mul_of_nonneg_left h3le (by positivity)
                rw [← hc_abs] at hm
                have hnn' : (0 : ℤ) ≤ |c₀| + (K : ℤ) := by positivity
                linarith
              right
              exact ⟨hrhs_ne, by simp, by simp, by simp; omega, by simp; omega, by simpa using hprod_bd⟩
      | c₀ :: c₁ :: rest =>
          have hc₀ : c₀ ≠ 0 := hnz c₀ (by simp)
          have hrest_nz : ∀ c ∈ rest, c ≠ 0 := fun c hc => hnz c (by simp [hc])
          -- For every valid `(ΔE, Δe)` pair, fetch a bound `M_pair` for the shortened list.
          let pairs : Finset (ℕ × ℕ) :=
            Finset.Icc 1 c₀.natAbs ×ˢ Finset.range (c₀.natAbs + K + 1)
          let boundFor : ℕ × ℕ → ℕ := fun p =>
            if hdiv : (2 : ℤ) ^ p.1 ∣ c₀ * (3 : ℤ) ^ p.2 then
              let c' : ℤ := (c₀ * (3 : ℤ) ^ p.2) / (2 : ℤ) ^ p.1 + c₁
              if hc' : c' ≠ 0 then
                Classical.choose (ih (rest.length + 1) (by simp at hlen ⊢; omega) (c' :: rest)
                  rfl K (by simp) (fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hcr
                    · exact hc'
                    · exact hrest_nz c hcr))
              else 0
            else 0
          let M_sup : ℕ := pairs.sup boundFor
          let M_tot : ℕ := (c₀.natAbs + K) + M_sup
          refine ⟨M_tot, fun T rhs ts hmap hsl hsum => ?_⟩
          match ts with
          | t₀ :: t₁ :: trest =>
              have hmap_cons := List.cons.inj hmap
              have ht0c : t₀.coeff = c₀ := hmap_cons.1
              have hmap_tail := List.cons.inj hmap_cons.2
              have ht1c : t₁.coeff = c₁ := hmap_tail.1
              have hmap_rest : trest.map (·.coeff) = rest := hmap_tail.2
              have hE01 : t₀.E < t₁.E := hsl.2.1
              have he10 : t₁.e ≤ t₀.e := hsl.2.2.1
              have hslack01 : t₀.e - t₁.e ≤ (t₁.E - t₀.E) + K := hsl.2.2.2.1
              have hsl_tail : IsOrderedSlack K T (t₁ :: trest) := hsl.2.2.2.2
              set ΔE : ℕ := t₁.E - t₀.E
              set Δe : ℕ := t₀.e - t₁.e
              have hdvd_tail : (2 : ℤ) ^ t₁.E ∣ unitSum (t₁ :: trest) :=
                isOrderedSlack_tail_two_pow_dvd hsl_tail (i := 0) (by simp)
              have hE1_lt : t₁.E < T :=
                isOrderedSlack_E_lt_T hsl_tail 0 (by simp)
              have hdvd_rhs : (2 : ℤ) ^ t₁.E ∣ (2 : ℤ) ^ T * rhs :=
                dvd_mul_of_dvd_left (pow_dvd_pow 2 (le_of_lt hE1_lt)) rhs
              have hdvd_t0 : (2 : ℤ) ^ t₁.E ∣ t₀.eval := by
                have hdiff : t₀.eval = (2 : ℤ) ^ T * rhs - unitSum (t₁ :: trest) := by
                  rw [unitSum_cons] at hsum; linarith
                rw [hdiff]
                exact dvd_sub hdvd_rhs hdvd_tail
              have hdvd_gap : (2 : ℤ) ^ ΔE ∣ c₀ * (3 : ℤ) ^ Δe := by
                have hE_eq : t₁.E = ΔE + t₀.E := by omega
                have he_eq : t₀.e = Δe + t₁.e := by omega
                rcases hdvd_t0 with ⟨q, hq⟩
                have h2ne : (2 : ℤ) ^ t₀.E ≠ 0 := by positivity
                have hmul : (c₀ * (3 : ℤ) ^ Δe) * (3 : ℤ) ^ t₁.e * (2 : ℤ) ^ t₀.E =
                    ((2 : ℤ) ^ ΔE * q) * (2 : ℤ) ^ t₀.E := by
                  simp only [OrderedUnitTerm.eval, ht0c] at hq
                  rw [he_eq, hE_eq, pow_add, pow_add] at hq
                  linarith
                have hmul' : (2 : ℤ) ^ ΔE ∣ (c₀ * (3 : ℤ) ^ Δe) * (3 : ℤ) ^ t₁.e :=
                  ⟨q, mul_right_cancel₀ h2ne hmul⟩
                exact two_pow_dvd_of_mul_three_pow hmul'
              have hdvd_c0 : (2 : ℤ) ^ ΔE ∣ c₀ := two_pow_dvd_of_mul_three_pow hdvd_gap
              have hΔE_le : ΔE ≤ c₀.natAbs := le_natAbs_of_two_pow_dvd hc₀ hdvd_c0
              have hΔe_le : Δe ≤ c₀.natAbs + K := by omega
              have hpair_mem : (ΔE, Δe) ∈ pairs :=
                Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hΔE_le⟩,
                  Finset.mem_range.mpr (by omega)⟩
              set q0 : ℤ := (c₀ * (3 : ℤ) ^ Δe) / (2 : ℤ) ^ ΔE
              have hq0_eq : (2 : ℤ) ^ ΔE * q0 = c₀ * (3 : ℤ) ^ Δe :=
                Int.mul_ediv_cancel' hdvd_gap
              have hpair_sum : t₀.eval + t₁.eval =
                  (q0 + c₁) * (3 : ℤ) ^ t₁.e * (2 : ℤ) ^ t₁.E := by
                have hE_eq : t₁.E = ΔE + t₀.E := by omega
                have he_eq : t₀.e = Δe + t₁.e := by omega
                simp only [OrderedUnitTerm.eval, ht0c, ht1c]
                rw [he_eq, hE_eq, pow_add, pow_add]
                linear_combination -hq0_eq * (3 : ℤ) ^ t₁.e * (2 : ℤ) ^ t₀.E
              by_cases hc'_zero : q0 + c₁ = 0
              · -- Prefix `[t₀, t₁]` vanishes identically!
                have htake2 : unitSum ((t₀ :: t₁ :: trest).take 2) = 0 := by
                  simp [hpair_sum, hc'_zero]
                have hlt_if_nz : rhs ≠ 0 → 2 < (t₀ :: t₁ :: trest).length := by
                  intro hrhs_ne
                  by_contra hnot
                  have hnil : trest = [] := by
                    cases trest with
                    | nil => rfl
                    | cons _ _ => simp at hnot
                  subst hnil
                  simp only [unitSum_cons, unitSum_nil, add_zero] at hsum
                  rw [hpair_sum, hc'_zero, zero_mul, zero_mul] at hsum
                  have h2T : (2 : ℤ) ^ T ≠ 0 := by positivity
                  exact hrhs_ne (by
                    rcases mul_eq_zero.mp hsum.symm with hL | hR
                    · exact absurd hL h2T
                    · exact hR)
                left
                exact ⟨2, by omega, by simp, hlt_if_nz, htake2,
                  by simp, by simp, by simp; omega, by simp; omega⟩
              · -- Non-zero merged coefficient: apply IH with the EXACT SAME slack `K`!
                let merged : OrderedUnitTerm := ⟨q0 + c₁, t₁.e, t₁.E⟩
                have hsl_new : IsOrderedSlack K T (merged :: trest) := by
                  cases trest with
                  | nil =>
                      exact ⟨hc'_zero, hsl_tail.2.1, hsl_tail.2.2⟩
                  | cons t₂ rest' =>
                      exact ⟨hc'_zero, hsl_tail.2.1, hsl_tail.2.2.1, hsl_tail.2.2.2.1,
                        hsl_tail.2.2.2.2⟩
                have hsum_new : unitSum (merged :: trest) = (2 : ℤ) ^ T * rhs := by
                  rw [unitSum_cons]
                  rw [unitSum_cons, unitSum_cons] at hsum
                  have hmev : merged.eval = t₀.eval + t₁.eval := by
                    simpa [merged, OrderedUnitTerm.eval] using hpair_sum.symm
                  linarith
                have hmap_new : (merged :: trest).map (·.coeff) = (q0 + c₁) :: rest := by
                  simp [merged, hmap_rest]
                have hih_spec := Classical.choose_spec
                  (ih (rest.length + 1) (by simp at hlen ⊢; omega) ((q0 + c₁) :: rest)
                    rfl K (by simp) (fun c hc => by
                      rcases List.mem_cons.mp hc with rfl | hcr
                      · exact hc'_zero
                      · exact hrest_nz c hcr))
                have hM_le : Classical.choose
                    (ih (rest.length + 1) (by simp at hlen ⊢; omega) ((q0 + c₁) :: rest)
                      rfl K (by simp) (fun c hc => by
                        rcases List.mem_cons.mp hc with rfl | hcr
                        · exact hc'_zero
                        · exact hrest_nz c hcr)) ≤ M_sup := by
                  have hbf : boundFor (ΔE, Δe) = Classical.choose
                      (ih (rest.length + 1) (by simp at hlen ⊢; omega) ((q0 + c₁) :: rest)
                        rfl K (by simp) (fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hcr
                          · exact hc'_zero
                          · exact hrest_nz c hcr)) := by
                    simp only [boundFor, dite_eq_left hdvd_gap, q0, dite_eq_left hc'_zero]
                  rw [← hbf]
                  exact Finset.le_sup (f := boundFor) hpair_mem
                rcases hih_spec T rhs (merged :: trest) hmap_new hsl_new hsum_new with
                  ⟨m', hm'1, hm'2, hm'r, htake_m', h0', hm', hE', he'⟩ |
                  ⟨hrhs_ne, h0', hl', hT', he', hbd'⟩
                · left
                  have htake_eq : unitSum ((t₀ :: t₁ :: trest).take (m' + 1)) =
                      unitSum ((merged :: trest).take m') := by
                    cases m' with
                    | zero => omega
                    | succ k =>
                        simp only [List.take_succ_cons, unitSum_cons]
                        have hev : merged.eval = t₀.eval + t₁.eval := by
                          simpa [merged, OrderedUnitTerm.eval] using hpair_sum.symm
                        linarith
                  have hm_idx : (t₀ :: t₁ :: trest)[m']'(by simp at hm'2 ⊢; omega) =
                      (if m' = 1 then t₁ else (merged :: trest)[m' - 1]'hm') := by
                    cases m' with
                    | zero => omega
                    | succ k =>
                        cases k with
                        | zero => simp
                        | succ j => simp [merged]
                  have hE_idx : ((t₀ :: t₁ :: trest)[m']'(by simp at hm'2 ⊢; omega)).E =
                      ((merged :: trest)[m' - 1]'hm').E := by
                    cases m' with
                    | zero => omega
                    | succ k =>
                        cases k with
                        | zero => simp [merged]
                        | succ j => simp [merged]
                  have he_idx : ((t₀ :: t₁ :: trest)[m']'(by simp at hm'2 ⊢; omega)).e =
                      ((merged :: trest)[m' - 1]'hm').e := by
                    cases m' with
                    | zero => omega
                    | succ k =>
                        cases k with
                        | zero => simp [merged]
                        | succ j => simp [merged]
                  refine ⟨m' + 1, by omega, by simp at hm'2 ⊢; omega,
                    fun hr => by have := hm'r hr; simp at this ⊢; omega,
                    by rwa [htake_eq], by simp, by simp at hm'2 ⊢; omega, ?_, ?_⟩
                  · simp only [Nat.add_sub_cancel, List.getElem_cons_zero]
                    rw [hE_idx]
                    have hEm : t₁.E ≤ ((merged :: trest)[m' - 1]'hm').E := by
                      have h0m := isOrderedSlack_E_mono hsl_new (i := 0) (j := m' - 1)
                        (by simp) hm' (Nat.zero_le _)
                      simpa [List.getElem_cons_zero, merged] using h0m
                    change ((merged :: trest)[m' - 1]'hm').E - t₁.E ≤ _ at hE'
                    change ((merged :: trest)[m' - 1]'hm').E - t₀.E ≤ M_tot
                    have hE_eq : ((merged :: trest)[m' - 1]'hm').E - t₀.E =
                        ΔE + (((merged :: trest)[m' - 1]'hm').E - t₁.E) := by omega
                    omega
                  · simp only [Nat.add_sub_cancel, List.getElem_cons_zero]
                    rw [he_idx]
                    have hem : ((merged :: trest)[m' - 1]'hm').e ≤ t₁.e := by
                      have h0m := isOrderedSlack_e_anti hsl_new (i := 0) (j := m' - 1)
                        (by simp) hm' (Nat.zero_le _)
                      simpa [List.getElem_cons_zero, merged] using h0m
                    change t₁.e - ((merged :: trest)[m' - 1]'hm').e ≤ _ at he'
                    change t₀.e - ((merged :: trest)[m' - 1]'hm').e ≤ M_tot
                    have he_eq : t₀.e - ((merged :: trest)[m' - 1]'hm').e =
                        Δe + (t₁.e - ((merged :: trest)[m' - 1]'hm').e) := by omega
                    omega
                · right
                  have hlast_eq :
                      ((t₀ :: t₁ :: trest)[(t₀ :: t₁ :: trest).length - 1]'(by simp)).E =
                      ((merged :: trest)[(merged :: trest).length - 1]'hl').E := by
                    cases trest with
                    | nil => simp [merged]
                    | cons t₂ rest' => simp
                  refine ⟨hrhs_ne, by simp, by simp, ?_, ?_, ?_⟩
                  · simp only [List.getElem_cons_zero] at hT' ⊢
                    simp only [merged] at hT'
                    omega
                  · simp only [List.getElem_cons_zero] at he' ⊢
                    simp only [merged] at he'
                    omega
                  · rw [hlast_eq]
                    exact le_trans hbd' (by exact_mod_cast (show _ ≤ M_tot by omega))

/-! ## 3. Theorem A (`α₀ ≠ 0` Altitude Collapse) & Theorem B (`α₀ = 0` Contiguous Block Merge) -/

/-- **Theorem A (`α₀ ≠ 0` Altitude Collapse, `0` Axioms):**
Repeatedly stripping proper vanishing prefixes from `two_adic_ordered_unit_peeling` forces
`2 ^ (T - E_last) * |rhs| ≤ M(cs, K)` for every ordered `K`-slack solution with `rhs ≠ 0`. -/
theorem alpha0_ne_zero_altitude_collapse :
    ∀ (cs : List ℤ) (K : ℕ), cs ≠ [] → (∀ c ∈ cs, c ≠ 0) →
      ∃ M : ℕ, ∀ (T : ℕ) (rhs : ℤ) (ts : List OrderedUnitTerm),
        ts.map (·.coeff) = cs →
        IsOrderedSlack K T ts →
        rhs ≠ 0 →
        unitSum ts = (2 : ℤ) ^ T * rhs →
        ∃ (hl : ts.length - 1 < ts.length),
          (2 : ℤ) ^ (T - (ts[ts.length - 1]'hl).E) * |rhs| ≤ M := by
  intro cs
  induction hlen : cs.length using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
      intro K hne hnz
      obtain ⟨M₀, hM₀⟩ := two_adic_ordered_unit_peeling cs K hne hnz
      -- Bound over every proper non-empty suffix `cs.drop m` (`1 ≤ m < cs.length`).
      let boundSuffix : ℕ → ℕ := fun m =>
        if hm : 1 ≤ m ∧ m < cs.length then
          Classical.choose (ih (cs.length - m) (by omega) (cs.drop m) (by simp) K
            (by intro h0; have := congrArg List.length h0; simp at this; omega)
            (fun c hc => hnz c (List.mem_of_mem_drop hc)))
        else 0
      let M_tot : ℕ := max M₀ ((Finset.Ico 1 cs.length).sup boundSuffix)
      refine ⟨M_tot, fun T rhs ts hmap hsl hrhs hsum => ?_⟩
      have hts_len : ts.length = cs.length := by
        simpa using congrArg List.length hmap
      rcases hM₀ T rhs ts hmap hsl hsum with
        ⟨m, hm1, _, hmr, htake, _⟩ | ⟨_, _, hl, _, _, hbd⟩
      · have hm_lt : m < ts.length := hmr hrhs
        have hm_lt_cs : m < cs.length := by omega
        have hdrop_map : (ts.drop m).map (·.coeff) = cs.drop m := by
          rw [← hmap, List.map_drop]
        have hdrop_sl : IsOrderedSlack K T (ts.drop m) := isOrderedSlack_drop hsl hm_lt
        have hdrop_sum : unitSum (ts.drop m) = (2 : ℤ) ^ T * rhs := by
          have hsplit : ts.take m ++ ts.drop m = ts := List.take_append_drop m ts
          have hadd := unitSum_append (ts.take m) (ts.drop m)
          rw [hsplit] at hadd
          linarith
        have hspec := Classical.choose_spec
          (ih (cs.length - m) (by omega) (cs.drop m) (by simp) K
            (by intro h0; have := congrArg List.length h0; simp at this; omega)
            (fun c hc => hnz c (List.mem_of_mem_drop hc)))
        obtain ⟨hl', hbd'⟩ := hspec T rhs (ts.drop m) hdrop_map hdrop_sl hrhs hdrop_sum
        have hlast_eq :
            ((ts.drop m)[(ts.drop m).length - 1]'hl').E =
            (ts[ts.length - 1]'(by omega)).E := by
          rw [List.getElem_drop]
          have hidx : m + ((ts.drop m).length - 1) = ts.length - 1 := by
            rw [List.length_drop]; omega
          simp only [hidx]
        rw [hlast_eq] at hbd'
        have hle_sup : Classical.choose
            (ih (cs.length - m) (by omega) (cs.drop m) (by simp) K
              (by intro h0; have := congrArg List.length h0; simp at this; omega)
              (fun c hc => hnz c (List.mem_of_mem_drop hc))) ≤ M_tot := by
          have hbf : boundSuffix m = Classical.choose
              (ih (cs.length - m) (by omega) (cs.drop m) (by simp) K
                (by intro h0; have := congrArg List.length h0; simp at this; omega)
                (fun c hc => hnz c (List.mem_of_mem_drop hc))) := by
            change (if hm : 1 ≤ m ∧ m < cs.length then _ else 0) = _
            rw [dite_eq_left ⟨hm1, hm_lt_cs⟩]
          rw [← hbf]
          exact le_trans (Finset.le_sup (f := boundSuffix) (Finset.mem_Ico.mpr ⟨hm1, hm_lt_cs⟩))
            (le_max_right _ _)
        exact ⟨by omega, le_trans hbd' (by exact_mod_cast hle_sup)⟩
      · exact ⟨hl, le_trans hbd (by exact_mod_cast le_max_left M₀ _)⟩

/-- **Theorem B (`α₀ = 0` Bounded Vanishing Slice, `0` Axioms):**
Applying `two_adic_ordered_unit_peeling` with `rhs = 0` to any non-empty ordered `K`-slack
sublist produces a vanishing prefix `[0, m]` (`2 ≤ m ≤ ts.length`) with bounded endpoint spans
`E_{m-1} - E_0 ≤ M` and `e_0 - e_{m-1} ≤ M`. -/
theorem alpha0_eq_zero_bounded_vanishing_prefix
    (cs : List ℤ) (K : ℕ) (hne : cs ≠ []) (hnz : ∀ c ∈ cs, c ≠ 0) :
    ∃ M : ℕ, ∀ (T : ℕ) (ts : List OrderedUnitTerm),
      ts.map (·.coeff) = cs →
      IsOrderedSlack K T ts →
      unitSum ts = 0 →
      ∃ m : ℕ, 2 ≤ m ∧ m ≤ ts.length ∧
        unitSum (ts.take m) = 0 ∧
        (∃ (h0 : 0 < ts.length) (hm : m - 1 < ts.length),
          (ts[m - 1]'hm).E - (ts[0]'h0).E ≤ M ∧
          (ts[0]'h0).e - (ts[m - 1]'hm).e ≤ M) := by
  obtain ⟨M, hM⟩ := two_adic_ordered_unit_peeling cs K hne hnz
  refine ⟨M, fun T ts hmap hsl hsum => ?_⟩
  rcases hM T 0 ts hmap hsl (by simpa using hsum) with
    ⟨m, hm1, hm2, _, htake, h0, hm, hE, he⟩ | ⟨hr, _⟩
  · have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      have h1 : (ts[0]'h0).eval = 0 := by
        cases ts with
        | nil => simp at h0
        | cons t rest => simpa using htake
      have hc0 : (ts[0]'h0).coeff ≠ 0 := by
        cases ts with
        | nil => simp at h0
        | cons t rest => exact isOrderedSlack_head_coeff_ne_zero hsl
      have h3 : (3 : ℤ) ^ (ts[0]'h0).e ≠ 0 := by positivity
      have h2 : (2 : ℤ) ^ (ts[0]'h0).E ≠ 0 := by positivity
      simp only [OrderedUnitTerm.eval] at h1
      rcases mul_eq_zero.mp h1 with hL | hR
      · rcases mul_eq_zero.mp hL with hc | h3z
        · exact hc0 hc
        · exact absurd h3z h3
      · exact absurd hR h2
    exact ⟨m, hm_ge2, hm2, htake, h0, hm, hE, he⟩
  · exact absurd rfl hr

end CollatzAnalytic.TwoAdicValuationPeelingBase

/- APAF Bioinformatics | TwoAdicValuationPeelingBase.lean | Approved | 2026-12-19 -/
