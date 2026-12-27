/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
import Mathlib.Tactic

/-!
# Same-Sum Injectivity & Sharp Archimedean Anti-Collision Foundations (`SB #717` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; pure
`Finset`/`Nat`/`Int`/`Real`, zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689` hub imports, zero
private helper clones):

1. **Cleared-denominator integer prefix-word map** (`suffixSum`, `syrWordInt`,
   `prefixPartialSum_add_suffixSum`, `syrWordInt_succ`, `syrWordInt_odd`,
   `syrWordInt_eq_imp_suffix_eq`, `syrWordInt_sameSum_injective`) reusing `SB #715`
   `prefixPartialSum`.
2. **Sharp Archimedean sandwich for same-sum positive words** (`syrWordIntMin`, `syrWordIntMax`,
   `sub_two_mul_syrWordIntMin`, `syrWordIntMin_le_syrWordInt`, `syrWordInt_le_syrWordIntMax`,
   exact span identity `sub_two_mul_syrWordIntMax_sub_min`, explicit tightness witnesses
   `syrWordInt_min_witness` and `syrWordInt_max_witness`, and strict Archimedean separation
   `syrWordInt_sameSum_archimedean_sep` with sufficient corollary
   `syrWordInt_sameSum_archimedean_sep_pow`).
3. **`K`-mode and bimodal pigeonhole floor with `c0 = 1 / 2` sharpness counterexample**
   (`k_mode_pigeonhole_floor`, `bimodal_pigeonhole_ge_half_of_sum`, `bimodal_pigeonhole_ge_half`,
   `balanced_bimodal_exceeds_half_forces_full_gap`).
-/

namespace CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase

/-! ## 1. Cleared-Denominator Integer Prefix-Word Map & Same-Sum Injectivity -/

/-- Strict suffix sum `∑_{i > j} w i`. -/
def suffixSum {b : ℕ} (w : Fin b → ℕ) (j : Fin b) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin b => j < i), w i

/-- Cleared-denominator integer prefix-word map `∑_{j < b} p^j * 2^{suffixSum w j}`. -/
def syrWordInt (p : ℕ) {b : ℕ} (w : Fin b → ℕ) : ℕ :=
  ∑ j : Fin b, p ^ j.val * 2 ^ (suffixSum w j)

/-- Exact partition: `prefixPartialSum w j + suffixSum w j = ∑ i, w i`. -/
theorem prefixPartialSum_add_suffixSum {b : ℕ} (w : Fin b → ℕ) (j : Fin b) :
    prefixPartialSum w j + suffixSum w j = ∑ i : Fin b, w i := by
  unfold prefixPartialSum suffixSum
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin b => i ≤ j) w
  have hfilt : Finset.univ.filter (fun i : Fin b => ¬ i ≤ j) =
      Finset.univ.filter (fun i : Fin b => j < i) := by
    ext i; simp [not_le]
  rwa [hfilt] at hsplit

/-- The strict suffix sum at `Fin.last b` vanishes. -/
lemma suffixSum_last {b : ℕ} (w : Fin (b + 1) → ℕ) :
    suffixSum w (Fin.last b) = 0 := by
  unfold suffixSum
  refine Finset.sum_eq_zero fun i hi => ?_
  have hlt : b < i.val := (Finset.mem_filter.mp hi).2
  exact absurd i.isLt (by omega)

/-- Suffix-sum shift under `Fin.castSucc`: adds `w (Fin.last b)`. -/
lemma suffixSum_castSucc {b : ℕ} (w : Fin (b + 1) → ℕ) (j : Fin b) :
    suffixSum w j.castSucc = w (Fin.last b) + suffixSum (fun k : Fin b => w k.castSucc) j := by
  unfold suffixSum
  have hmem : Fin.last b ∈ Finset.univ.filter (fun i : Fin (b + 1) => j.castSucc < i) := by
    simp [Fin.lt_def, Fin.last, Fin.castSucc]
  rw [← Finset.add_sum_erase _ w hmem]
  congr 1
  symm
  refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    refine Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Fin.castSucc_lt_castSucc_iff.mpr hjk
  · intro k₁ _ k₂ _ heq
    exact Fin.castSucc_inj.mp heq
  · intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hif⟩
    have hlt : j.castSucc < i := (Finset.mem_filter.mp hif).2
    have hi_lt : i.val < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h => hne (Fin.ext h)
    refine ⟨⟨i.val, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    exact hlt

/-- Exact top-step recurrence for `syrWordInt`. -/
theorem syrWordInt_succ (p : ℕ) {b : ℕ} (w : Fin (b + 1) → ℕ) :
    syrWordInt p w = p ^ b + 2 ^ (w (Fin.last b)) * syrWordInt p (fun j : Fin b => w j.castSucc) := by
  unfold syrWordInt
  rw [Fin.sum_univ_castSucc, suffixSum_last, pow_zero, mul_one, Fin.val_last, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [suffixSum_castSucc, pow_add, Fin.val_castSucc]
  ring

/-- Cancellation of powers of `2` times odd naturals. -/
lemma two_pow_mul_odd_eq {a c x y : ℕ} (hx : Odd x) (hy : Odd y)
    (heq : 2 ^ a * x = 2 ^ c * y) : a = c ∧ x = y := by
  have hx_mod : x % 2 = 1 := Nat.odd_iff.mp hx
  have hy_mod : y % 2 = 1 := Nat.odd_iff.mp hy
  by_cases hac : a < c
  · have hdiv : x = 2 ^ (c - a) * y := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) a)
      rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hac.le]
    have heven : x % 2 = 0 := by
      rw [hdiv]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c - a ≠ 0)
      rw [hk, pow_succ', mul_assoc, Nat.mul_mod_right]
    omega
  · by_cases hca : c < a
    · have hdiv : 2 ^ (a - c) * x = y := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) c)
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hca.le, heq]
      have heven : y % 2 = 0 := by
        rw [← hdiv]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a - c ≠ 0)
        rw [hk, pow_succ', mul_assoc, Nat.mul_mod_right]
      omega
    · have haeq : a = c := by omega
      subst haeq
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) a) heq⟩

/-- **Strict odd parity of `syrWordInt`:** for odd `p`, `1 ≤ b`, and positive word `w`,
`syrWordInt p w` is odd. -/
theorem syrWordInt_odd {p b : ℕ} (hp : p % 2 = 1) (hb : 1 ≤ b) {w : Fin b → ℕ}
    (hw : ∀ j, 1 ≤ w j) : Odd (syrWordInt p w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [syrWordInt_succ]
  have hp_odd : Odd (p ^ k) := (Nat.odd_iff.mpr hp).pow
  have h2_even : Even (2 ^ (w (Fin.last k)) * syrWordInt p (fun j : Fin k => w j.castSucc)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hw (Fin.last k); omega : w (Fin.last k) ≠ 0)
    rw [hm, pow_succ', mul_assoc]
    exact even_two_mul _
  exact hp_odd.add_even h2_even

/-- **Suffix recovery & injectivity:** for odd `p`, `1 ≤ b`, and positive words `u, v : Fin b → ℕ`,
`syrWordInt p u = syrWordInt p v` forces `u j = v j` at every index `j` with `0 < j.val`. -/
theorem syrWordInt_eq_imp_suffix_eq {p b : ℕ} (hp : p % 2 = 1) (hb : 1 ≤ b)
    {u v : Fin b → ℕ} (hu : ∀ j, 1 ≤ u j) (hv : ∀ j, 1 ≤ v j)
    (heq : syrWordInt p u = syrWordInt p v) :
    ∀ j : Fin b, 0 < j.val → u j = v j := by
  induction b with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk; intro j hj; exact absurd j.isLt (by omega)
      · have hk1 : 1 ≤ k := by omega
        rw [syrWordInt_succ, syrWordInt_succ] at heq
        have hmul : 2 ^ (u (Fin.last k)) * syrWordInt p (fun j : Fin k => u j.castSucc) =
            2 ^ (v (Fin.last k)) * syrWordInt p (fun j : Fin k => v j.castSucc) := by omega
        have hodd_u : Odd (syrWordInt p (fun j : Fin k => u j.castSucc)) :=
          syrWordInt_odd hp hk1 fun j => hu j.castSucc
        have hodd_v : Odd (syrWordInt p (fun j : Fin k => v j.castSucc)) :=
          syrWordInt_odd hp hk1 fun j => hv j.castSucc
        obtain ⟨hlast, hrest⟩ := two_pow_mul_odd_eq hodd_u hodd_v hmul
        have hih := ih hk1 (fun j => hu j.castSucc) (fun j => hv j.castSucc) hrest
        intro j hj
        by_cases hj_last : j = Fin.last k
        · subst hj_last; exact hlast
        · have hj_lt : j.val < k :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h => hj_last (Fin.ext h)
          have h := hih ⟨j.val, hj_lt⟩ hj
          simpa using h

/-- **Same-Sum Full Word Injectivity:** for odd `p` and positive words `u, v : Fin b → ℕ`
with the same total sum `∑ j, u j = ∑ j, v j`, `syrWordInt p u = syrWordInt p v` forces `u = v`. -/
theorem syrWordInt_sameSum_injective {p b : ℕ} (hp : p % 2 = 1)
    {u v : Fin b → ℕ} (hu : ∀ j, 1 ≤ u j) (hv : ∀ j, 1 ≤ v j)
    (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (heq : syrWordInt p u = syrWordInt p v) : u = v := by
  by_cases hb : b = 0
  · subst hb; funext j; exact j.elim0
  have hb1 : 1 ≤ b := by omega
  have hsuf := syrWordInt_eq_imp_suffix_eq hp hb1 hu hv heq
  funext j
  by_cases hj0 : 0 < j.val
  · exact hsuf j hj0
  · let j0 : Fin b := ⟨0, by omega⟩
    have hjeq : j = j0 := Fin.ext (show j.val = 0 by omega)
    rw [hjeq]
    rw [← Finset.add_sum_erase _ u (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ v (Finset.mem_univ j0)] at hsum
    have hrest : ∑ i ∈ Finset.univ.erase j0, u i = ∑ i ∈ Finset.univ.erase j0, v i :=
      Finset.sum_congr rfl fun i hi => by
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        exact hsuf i (by omega)
    omega

/-! ## 2. Sharp Archimedean Sandwich for Same-Sum Words -/

/-- Minimum value of `syrWordInt p w` over positive length-`b` words. -/
def syrWordIntMin (p b : ℕ) : ℕ :=
  ∑ j : Fin b, p ^ j.val * 2 ^ (b - 1 - j.val)

/-- Maximum value of `syrWordInt p w` over positive length-`b` words of total sum `S`. -/
def syrWordIntMax (p b S : ℕ) : ℕ :=
  p ^ (b - 1) + 2 ^ (S - b + 1) * syrWordIntMin p (b - 1)

/-- Recurrence for `syrWordIntMin`. -/
lemma syrWordIntMin_succ (p b : ℕ) :
    syrWordIntMin p (b + 1) = p ^ b + 2 * syrWordIntMin p b := by
  unfold syrWordIntMin
  rw [Fin.sum_univ_castSucc, Fin.val_last, show b + 1 - 1 - b = 0 by omega, pow_zero, mul_one,
    add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_castSucc, show b + 1 - 1 - j.val = (b - 1 - j.val) + 1 by omega, pow_succ]
  ring

/-- Exact closed form `(p - 2) * syrWordIntMin p b = p ^ b - 2 ^ b` for `3 ≤ p`. -/
theorem sub_two_mul_syrWordIntMin {p : ℕ} (hp : 3 ≤ p) (b : ℕ) :
    (p - 2) * syrWordIntMin p b = p ^ b - 2 ^ b := by
  induction b with
  | zero => simp [syrWordIntMin]
  | succ k ih =>
      rw [syrWordIntMin_succ, mul_add, mul_left_comm (p - 2) 2, ih]
      have h2pk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
      have h2p1 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
      have hlhs : (p - 2) * p ^ k + 2 * (p ^ k - 2 ^ k) + 2 ^ (k + 1) = p ^ (k + 1) := by
        zify [show 2 ≤ p by omega, h2pk, h2p1]
        ring
      omega

/-- Cardinality of the strict suffix index set `{i : Fin b | j < i}`. -/
lemma card_filter_gt_fin {b : ℕ} (j : Fin b) :
    (Finset.univ.filter (fun i : Fin b => j < i)).card = b - 1 - j.val := by
  have hbij : (Finset.univ.filter (fun i : Fin b => j < i)).card =
      (Finset.Ico (j.val + 1) b).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
      exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.val < n by omega⟩, rfl⟩
  rw [hbij, Nat.card_Ico]; omega

/-- Cardinality of the weak prefix index set `{i : Fin b | i ≤ j}`. -/
lemma card_filter_le_fin {b : ℕ} (j : Fin b) :
    (Finset.univ.filter (fun i : Fin b => i ≤ j)).card = j.val + 1 := by
  have hbij : (Finset.univ.filter (fun i : Fin b => i ≤ j)).card =
      (Finset.range (j.val + 1)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      have hle : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro n hn
      have hlt : n < j.val + 1 := Finset.mem_range.mp hn
      exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show n ≤ j.val by omega⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Lower bound: `syrWordIntMin p b ≤ syrWordInt p w` for every positive word `w`. -/
theorem syrWordIntMin_le_syrWordInt {p b : ℕ} {w : Fin b → ℕ} (hw : ∀ j, 1 ≤ w j) :
    syrWordIntMin p b ≤ syrWordInt p w := by
  unfold syrWordIntMin syrWordInt
  refine Finset.sum_le_sum fun j _ => ?_
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ?_)
  unfold suffixSum
  calc b - 1 - j.val
      = (Finset.univ.filter (fun i : Fin b => j < i)).card := (card_filter_gt_fin j).symm
    _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin b => j < i), 1 := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin b => j < i), w i :=
        Finset.sum_le_sum fun i _ => hw i

/-- Upper bound: `syrWordInt p w ≤ syrWordIntMax p b S` for every positive word `w` of sum `S`. -/
theorem syrWordInt_le_syrWordIntMax {p b S : ℕ} (hb : 1 ≤ b) {w : Fin b → ℕ}
    (hw : ∀ j, 1 ≤ w j) (hsum : ∑ j : Fin b, w j = S) :
    syrWordInt p w ≤ syrWordIntMax p b S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [syrWordInt_succ]
  unfold syrWordIntMax
  rw [Nat.succ_sub_one]
  suffices h : 2 ^ w (Fin.last k) * syrWordInt p (fun j : Fin k => w j.castSucc) ≤
      2 ^ (S - k.succ + 1) * syrWordIntMin p k by omega
  unfold syrWordInt syrWordIntMin
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsuf_eq : w (Fin.last k) + suffixSum (fun i : Fin k => w i.castSucc) j =
      suffixSum w j.castSucc := (suffixSum_castSucc w j).symm
  have hpre_ge : j.val + 1 ≤ prefixPartialSum w j.castSucc := by
    unfold prefixPartialSum
    calc j.val + 1
        = (Finset.univ.filter (fun i : Fin (k + 1) => i ≤ j.castSucc)).card :=
            (card_filter_le_fin j.castSucc).symm
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i ≤ j.castSucc), 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i ≤ j.castSucc), w i :=
          Finset.sum_le_sum fun i _ => hw i
  have hpart := prefixPartialSum_add_suffixSum w j.castSucc
  rw [hsum] at hpart
  have hexp_le : suffixSum w j.castSucc ≤ (S - (k + 1) + 1) + (k - 1 - j.val) := by omega
  have hrew : 2 ^ (w (Fin.last k)) *
      (p ^ j.val * 2 ^ suffixSum (fun i : Fin k => w i.castSucc) j) =
      p ^ j.val * 2 ^ suffixSum w j.castSucc := by
    rw [← hsuf_eq, pow_add]; ring
  rw [hrew, show 2 ^ (S - (k + 1) + 1) * (p ^ j.val * 2 ^ (k - 1 - j.val)) =
      p ^ j.val * 2 ^ ((S - (k + 1) + 1) + (k - 1 - j.val)) by rw [pow_add]; ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hexp_le)

/-- **Exact sharp Archimedean span identity:**
for `3 ≤ p` and `1 ≤ b ≤ S`,
`(p - 2) * (syrWordIntMax p b S - syrWordIntMin p b) = (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2)`. -/
theorem sub_two_mul_syrWordIntMax_sub_min {p b S : ℕ} (hp : 3 ≤ p) (hb : 1 ≤ b) (hS : b ≤ S) :
    (p - 2) * (syrWordIntMax p b S - syrWordIntMin p b) =
      (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  unfold syrWordIntMax
  rw [Nat.succ_sub_one, syrWordIntMin_succ]
  have h2_le : 2 ≤ 2 ^ (S - (k + 1) + 1) := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ S - (k + 1) + 1)
    simpa using this
  have hdiff : p ^ k + 2 ^ (S - (k + 1) + 1) * syrWordIntMin p k -
      (p ^ k + 2 * syrWordIntMin p k) = (2 ^ (S - (k + 1) + 1) - 2) * syrWordIntMin p k := by
    rw [Nat.sub_mul]; omega
  rw [hdiff, mul_left_comm (p - 2), sub_two_mul_syrWordIntMin hp k, mul_comm]

/-- **Tightness witness for `syrWordIntMin`:** achieved by `(S - b + 1, 1, ..., 1)`. -/
theorem syrWordInt_min_witness (p : ℕ) {b S : ℕ} (hb : 1 ≤ b) (hS : b ≤ S) :
    let wMin : Fin b → ℕ := fun j => if j.val = 0 then S - b + 1 else 1
    (∀ j, 1 ≤ wMin j) ∧ (∑ j : Fin b, wMin j = S) ∧ syrWordInt p wMin = syrWordIntMin p b := by
  intro wMin
  refine ⟨fun j => by dsimp only [wMin]; split_ifs <;> omega, ?_, ?_⟩
  · have hmem : (⟨0, by omega⟩ : Fin b) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ wMin hmem]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin b), wMin j = b - 1 := by
      have : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin b), wMin j =
          ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin b), 1 :=
        Finset.sum_congr rfl fun j hj => by
          have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [wMin, hne]
      rw [this]; simp
    have h0 : wMin ⟨0, by omega⟩ = S - b + 1 := by simp [wMin]
    rw [h0, hrest]; omega
  · unfold syrWordInt syrWordIntMin
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    unfold suffixSum
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin b => j < i), wMin i
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin b => j < i), 1 :=
          Finset.sum_congr rfl fun i hi => by
            have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
            simp [wMin, show i.val ≠ 0 by omega]
      _ = b - 1 - j.val := by simp [card_filter_gt_fin j]

/-- **Tightness witness for `syrWordIntMax`:** achieved by `(1, ..., 1, S - b + 1)`. -/
theorem syrWordInt_max_witness (p : ℕ) {b S : ℕ} (hb : 1 ≤ b) (hS : b ≤ S) :
    let wMax : Fin b → ℕ := fun j => if j.val = b - 1 then S - b + 1 else 1
    (∀ j, 1 ≤ wMax j) ∧ (∑ j : Fin b, wMax j = S) ∧ syrWordInt p wMax = syrWordIntMax p b S := by
  intro wMax
  refine ⟨fun j => by dsimp only [wMax]; split_ifs <;> omega, ?_, ?_⟩
  · have hmem : (⟨b - 1, by omega⟩ : Fin b) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ wMax hmem]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b), wMax j = b - 1 := by
      have : ∑ j ∈ Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b), wMax j =
          ∑ _j ∈ Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b), 1 :=
        Finset.sum_congr rfl fun j hj => by
          have hne : j.val ≠ b - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [wMax, hne]
      rw [this]; simp
    have hlast : wMax ⟨b - 1, by omega⟩ = S - b + 1 := by simp [wMax]
    rw [hlast, hrest]; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [syrWordInt_succ]
    unfold syrWordIntMax
    rw [Nat.succ_sub_one]
    have hlast : wMax (Fin.last k) = S - (k + 1) + 1 := by simp [wMax]
    rw [hlast]
    congr 2
    unfold syrWordInt syrWordIntMin
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    unfold suffixSum
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => j < i), wMax i.castSucc
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin k => j < i), 1 :=
          Finset.sum_congr rfl fun i _ => by
            simp [wMax, Fin.val_castSucc, show i.val ≠ k by omega]
      _ = k - 1 - j.val := by simp [card_filter_gt_fin j]

/-- **Strict Archimedean separation for distinct same-sum positive words:**
whenever the sharp span satisfies `(p^(b-1) - 2^(b-1)) * (2^(S-b+1) - 2) < (p - 2) * p^(b+d)`,
any two distinct positive words `u ≠ v` of sum `S` have `0 < |M(u) - M(v)| < p^(b+d)` and hence
`¬ (p^(b+d) ∣ M(u) - M(v))` in `ℤ`. -/
theorem syrWordInt_sameSum_archimedean_sep {p b S d : ℕ} (hp : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hb : 1 ≤ b) (hS : b ≤ S)
    (hspan : (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2) < (p - 2) * p ^ (b + d))
    {u v : Fin b → ℕ} (hu : ∀ j, 1 ≤ u j) (hv : ∀ j, 1 ≤ v j)
    (hsu : ∑ j : Fin b, u j = S) (hsv : ∑ j : Fin b, v j = S) (hne : u ≠ v) :
    0 < |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| ∧
    |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| < (p ^ (b + d) : ℤ) ∧
    ¬ ((p ^ (b + d) : ℤ) ∣ (syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)) := by
  have hval_ne : syrWordInt p u ≠ syrWordInt p v := fun heq =>
    hne (syrWordInt_sameSum_injective hp_odd hu hv (hsu.trans hsv.symm) heq)
  have hspan_lt : syrWordIntMax p b S - syrWordIntMin p b < p ^ (b + d) := by
    rw [← sub_two_mul_syrWordIntMax_sub_min hp hb hS] at hspan
    exact Nat.lt_of_mul_lt_mul_left hspan
  have hmin_u := syrWordIntMin_le_syrWordInt (p := p) hu
  have hmax_u := syrWordInt_le_syrWordIntMax (p := p) hb hu hsu
  have hmin_v := syrWordIntMin_le_syrWordInt (p := p) hv
  have hmax_v := syrWordInt_le_syrWordIntMax (p := p) hb hv hsv
  have hpos : 0 < |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hval_ne))
  have hlt : |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| < (p ^ (b + d) : ℤ) := by
    have hsp_z : (syrWordIntMax p b S : ℤ) - (syrWordIntMin p b : ℤ) < (p ^ (b + d) : ℤ) := by
      have h : ((syrWordIntMax p b S - syrWordIntMin p b : ℕ) : ℤ) < ((p ^ (b + d) : ℕ) : ℤ) := by
        exact_mod_cast hspan_lt
      have hle_mm : syrWordIntMin p b ≤ syrWordIntMax p b S := le_trans hmin_u hmax_u
      rw [Nat.cast_sub hle_mm, Nat.cast_pow] at h
      exact h
    rw [abs_lt]
    constructor <;> omega
  refine ⟨hpos, hlt, fun hdvd => ?_⟩
  have hle : (p ^ (b + d) : ℤ) ≤ |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| := by
    set x : ℤ := (syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; exact Int.le_of_dvd (by rwa [abs_of_nonneg hx] at hpos) hdvd
    · rw [abs_of_neg (lt_of_not_ge hx)]
      exact Int.le_of_dvd (by linarith) (dvd_neg.mpr hdvd)
  linarith

/-- Clean sufficient corollary: `2 ^ (S - b + 1) ≤ (p - 2) * p ^ (d + 1)` implies the sharp
Archimedean span inequality. -/
theorem span_lt_of_two_pow_le {p b S d : ℕ} (hp : 3 ≤ p) (hb : 1 ≤ b) (hS : b ≤ S)
    (hsuff : 2 ^ (S - b + 1) ≤ (p - 2) * p ^ (d + 1)) :
    (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2) < (p - 2) * p ^ (b + d) := by
  have hp2_pos : 0 < p - 2 := by omega
  have hrhs_pos : 0 < (p - 2) * p ^ (b + d) := Nat.mul_pos hp2_pos (pow_pos (by omega) _)
  by_cases hzero : 2 ^ (S - b + 1) - 2 = 0
  · rw [hzero, mul_zero]; exact hrhs_pos
  have hb_cases : b = 1 ∨ 2 ≤ b := by omega
  rcases hb_cases with rfl | hb2
  · simp [hrhs_pos]
  have h1 : p ^ (b - 1) - 2 ^ (b - 1) < p ^ (b - 1) := by
    have h2pos : 0 < 2 ^ (b - 1) := pow_pos (by norm_num) _
    have h2le : 2 ^ (b - 1) ≤ p ^ (b - 1) := Nat.pow_le_pow_left (by omega) _
    omega
  have h2 : 2 ^ (S - b + 1) - 2 ≤ (p - 2) * p ^ (d + 1) := le_trans (Nat.sub_le _ _) hsuff
  calc (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2)
      < p ^ (b - 1) * (2 ^ (S - b + 1) - 2) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    _ ≤ p ^ (b - 1) * ((p - 2) * p ^ (d + 1)) := Nat.mul_le_mul_left _ h2
    _ = (p - 2) * (p ^ (b - 1) * p ^ (d + 1)) := by ring
    _ = (p - 2) * p ^ (b + d) := by rw [← pow_add]; congr 2; omega

/-- Sufficient-condition corollary of `syrWordInt_sameSum_archimedean_sep`. -/
theorem syrWordInt_sameSum_archimedean_sep_pow {p b S d : ℕ} (hp : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hb : 1 ≤ b) (hS : b ≤ S) (hsuff : 2 ^ (S - b + 1) ≤ (p - 2) * p ^ (d + 1))
    {u v : Fin b → ℕ} (hu : ∀ j, 1 ≤ u j) (hv : ∀ j, 1 ≤ v j)
    (hsu : ∑ j : Fin b, u j = S) (hsv : ∑ j : Fin b, v j = S) (hne : u ≠ v) :
    0 < |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| ∧
    |(syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)| < (p ^ (b + d) : ℤ) ∧
    ¬ ((p ^ (b + d) : ℤ) ∣ (syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)) :=
  syrWordInt_sameSum_archimedean_sep hp hp_odd hb hS (span_lt_of_two_pow_le hp hb hS hsuff)
    hu hv hsu hsv hne

/-! ## 3. `K`-Mode & Bimodal Pigeonhole Floor + `c0 = 1/2` Sharpness Counterexample -/

/-- **`K`-mode pigeonhole floor:** if `1 ≤ K` and `M ≤ ∑ j : Fin K, m j`, then some mode
carries at least `M / K`. -/
theorem k_mode_pigeonhole_floor {K : ℕ} (hK : 1 ≤ K) {m : Fin K → ℝ} {M : ℝ}
    (hsum : M ≤ ∑ j : Fin K, m j) : ∃ j : Fin K, M / (K : ℝ) ≤ m j := by
  by_contra hall
  push Not at hall
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ∑ j : Fin K, m j < ∑ _j : Fin K, (M / (K : ℝ)) :=
    Finset.sum_lt_sum (fun j _ => (hall j).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hall ⟨0, by omega⟩⟩
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ M hK_pos.ne'] at hlt
  linarith

/-- General bimodal pigeonhole floor: `c0 - δ ≤ m₁ + m₂ → (c0 - δ) / 2 ≤ max m₁ m₂`. -/
theorem bimodal_pigeonhole_ge_half_of_sum {m₁ m₂ c0 δ : ℝ} (hsum : c0 - δ ≤ m₁ + m₂) :
    (c0 - δ) / 2 ≤ max m₁ m₂ := by
  linarith [le_max_left m₁ m₂, le_max_right m₁ m₂]

/-- Specialised bimodal pigeonhole floor: `1 - δ ≤ m₁ + m₂ → (1 - δ) / 2 ≤ max m₁ m₂`. -/
theorem bimodal_pigeonhole_ge_half {m₁ m₂ δ : ℝ} (hsum : 1 - δ ≤ m₁ + m₂) :
    (1 - δ) / 2 ≤ max m₁ m₂ :=
  bimodal_pigeonhole_ge_half_of_sum hsum

/-- **Sharp `c0 = 1/2` bimodal gap theorem:** for every `c0 > 1 / 2` and every `G : ℕ`,
the balanced 2-point law on `{0, G}` forces every interval `[a, b]` capturing mass `≥ c0`
to span the full gap `G ≤ b - a`, whereas any `c1 ≤ 1 / 2` is captured at width `0`. -/
theorem balanced_bimodal_exceeds_half_forces_full_gap {c0 : ℝ} (hc0 : 1 / 2 < c0) (G : ℕ) :
    ∃ (pts : Fin 2 → ℕ) (prob : Fin 2 → ℝ),
      pts 0 = 0 ∧ pts 1 = G ∧ (∀ i, 0 ≤ prob i) ∧ (∑ i : Fin 2, prob i = 1) ∧
      (∀ a b : ℕ, c0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ pts i ∧ pts i ≤ b), prob i →
        G ≤ b - a) ∧
      (∀ c1 : ℝ, c1 ≤ 1 / 2 →
        ∃ a : ℕ, c1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ pts i ∧ pts i ≤ a), prob i) := by
  refine ⟨![0, G], ![1 / 2, 1 / 2], rfl, rfl,
    fun i => by fin_cases i <;> norm_num,
    by rw [Fin.sum_univ_two]; norm_num, ?_, ?_⟩
  · intro a b hmass
    have h0 : a ≤ 0 ∧ 0 ≤ b := by
      by_contra hnot
      have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ (![0, G] : Fin 2 → ℕ) i ∧
          (![0, G] : Fin 2 → ℕ) i ≤ b), (![1 / 2, 1 / 2] : Fin 2 → ℝ) i ≤ 1 / 2 := by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hnot, ↓reduceIte, zero_add]
        by_cases hG : a ≤ G ∧ G ≤ b <;> simp [hG]
      linarith
    have h1 : a ≤ G ∧ G ≤ b := by
      by_contra hnot
      have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ (![0, G] : Fin 2 → ℕ) i ∧
          (![0, G] : Fin 2 → ℕ) i ≤ b), (![1 / 2, 1 / 2] : Fin 2 → ℝ) i ≤ 1 / 2 := by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hnot, ↓reduceIte, add_zero]
        by_cases hz : a ≤ 0 ∧ 0 ≤ b
        · simp [hz]
        · exact absurd h0 hz
      linarith
    omega
  · intro c1 hc1
    refine ⟨0, ?_⟩
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, and_self, ↓reduceIte]
    by_cases hG : G = 0 <;> simp [hG] <;> linarith

end CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase

/- APAF Bioinformatics | KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase.lean | Approved | 2026-12-28 -/
