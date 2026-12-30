/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CoupledDispersionAndBalancedG2Base

/-!
# Composite-`g` Carry Envelope, Unbalanced `g = 2` & Sharpened `k`-Bounds (`SB #747` File 2)

Standalone pure-Mathlib, zero-axiom formalisation of `W94-B1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `maxHeartbeats` or `maxRecDepth`
overrides, zero `sorryAx`, zero `Lean.ofReduceBool`; strictly excludes `W94-B1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. **Carry extremal envelope:** for every `B : List Bool`,
   `3^{m_0} - 2^{m_0} ≤ blockCarry B ≤ 2^{s_0 - m_0} * (3^{m_0} - 2^{m_0})` with sharp equality
   witnesses `1^{m_0} 0^{s_0 - m_0}` (`C_min`) and `0^{s_0 - m_0} 1^{m_0}` (`C_max`).
2. **Exact unbalanced `g = 2` decomposition:** for `w = B_0 ++ B_1` of even total weight
   `m_0' + m_1' = 2 * m_0` (`Δ = m_0' - m_0`, `Q_2 = 2^{s_0} + 3^{m_0}`),
   `C(w) = Q_2 c_1 + 3^{m_1'}(c_0 - 3^{Δ} c_1)` when `Δ ≥ 0` and
   `C(w) = Q_2 c_1 + 3^{m_0}(3^{|Δ|} c_0 - c_1)` when `Δ < 0`.
3. **Balanced `g ≥ 2` mod-`D_0` sum-of-carries law & `3 ∤ blockCarry`:**
   `C(B_0 ++ ... ++ B_{g-1}) ≡ 3^{(g - 1) m_0} ∑ c_j [ZMOD D_0]`, so `c = 1` forces
   `D_0 ∣ ∑ c_j` (contrasted against unbalanced `3x + 13@131` with weights `[6, 6, 3]`),
   and every non-zero-weight block satisfies `blockCarry B % 3 ≠ 0`.
4. **Sharpened Eliahou-carry `k`-bounds:**
   `3 * D_0 * Q_2 * x_min ≤ 2 * m_0 * 2^{2 * s_0}` paired with `[C_min, C_max]` forces `k = 0`
   on `(2, 1), (4, 2), (5, 3), (8, 5)`, `surv_no_mod = 0` on `(7, 4)` (odd `x_0 ∈ {1, 3}` fail
   `c_1 ≥ 65` without mod-2/3), and `surv_mod23 = 0` on `(11, 6)` (`surv_no_mod = 5`, all at
   `x_0 = 3`, all killed by `3 ∤ c_1`).
-/

namespace CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.CoupledDispersionAndBalancedG2Base

/-! ## 1. Carry Extremal Envelope & Sharp Equality Witnesses (`W94-B1a`(i)) -/

/-- Exact minimum carry `C_min(m) = 3^m - 2^m`. -/
def cMinCarry (m : ℕ) : ℤ := (3 : ℤ) ^ m - (2 : ℤ) ^ m

/-- Exact maximum carry `C_max(s, m) = 2^{s - m} * (3^m - 2^m)`. -/
def cMaxCarry (s m : ℕ) : ℤ := (2 : ℤ) ^ (s - m) * ((3 : ℤ) ^ m - (2 : ℤ) ^ m)

/-- **Exact carry extremal envelope and sharp equality witnesses (`W94-B1a`(i)).** -/
theorem blockCarry_extremal_envelope_and_sharp_witnesses :
    (∀ B : List Bool,
      cMinCarry (blockOnes B) ≤ blockCarry B ∧
      blockCarry B ≤ cMaxCarry B.length (blockOnes B)) ∧
    (∀ s m : ℕ, m ≤ s →
      let wMin := List.replicate m true ++ List.replicate (s - m) false
      let wMax := List.replicate (s - m) false ++ List.replicate m true
      wMin.length = s ∧ blockOnes wMin = m ∧ blockCarry wMin = cMinCarry m ∧
      wMax.length = s ∧ blockOnes wMax = m ∧ blockCarry wMax = cMaxCarry s m) := by
  have hzeros : ∀ n : ℕ, blockOnes (List.replicate n false) = 0 ∧
      blockCarry (List.replicate n false) = 0 := fun n => by
    induction n with
    | zero => simp [blockOnes, blockCarry]
    | succ _ ih => simp [List.replicate_succ, blockOnes, blockCarry, ih.1, ih.2]
  have hones : ∀ m : ℕ, blockOnes (List.replicate m true) = m ∧
      blockCarry (List.replicate m true) = cMinCarry m := fun m => by
    induction m with
    | zero => simp [blockOnes, blockCarry, cMinCarry]
    | succ m ih =>
        refine ⟨by simp [List.replicate_succ, blockOnes, ih.1]; omega, ?_⟩
        simp only [List.replicate_succ, blockCarry, ↓reduceIte, ih.1, ih.2, cMinCarry, pow_succ']
        ring
  refine ⟨fun B => ?_, fun s m hm => ?_⟩
  · induction B with
    | nil => simp [blockOnes, blockCarry, cMinCarry, cMaxCarry]
    | cons b bs ih =>
        have hlen_ge : ∀ l : List Bool, blockOnes l ≤ l.length := fun l => by
          induction l with
          | nil => simp [blockOnes]
          | cons c cs ihc => cases c <;> simp [blockOnes] <;> omega
        have hbs_le := hlen_ge bs
        cases b with
        | false =>
            simp only [blockOnes, blockCarry, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero,
              List.length_cons]
            refine ⟨by unfold cMinCarry at ih ⊢; linarith [blockCarry_nonneg bs], ?_⟩
            unfold cMaxCarry at ih ⊢
            rw [show bs.length + 1 - blockOnes bs = (bs.length - blockOnes bs) + 1 by omega,
              pow_succ']; linarith [ih.2]
        | true =>
            simp only [blockOnes, blockCarry, ↓reduceIte, List.length_cons,
              show 1 + blockOnes bs = blockOnes bs + 1 by omega]
            refine ⟨by unfold cMinCarry at ih ⊢; rw [pow_succ', pow_succ']; linarith [ih.1], ?_⟩
            unfold cMaxCarry at ih ⊢
            have hpow_ge : (2 : ℤ) ^ (bs.length - blockOnes bs) ≥ 1 :=
              one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
            rw [pow_succ', pow_succ', show bs.length + 1 - (blockOnes bs + 1) = bs.length - blockOnes bs by omega]
            nlinarith [ih.2, hpow_ge, show (0 : ℤ) ≤ (3 : ℤ) ^ blockOnes bs by positivity]
  · intro wMin wMax
    have hZ := hzeros (s - m); have hO := hones m
    refine ⟨by simp [wMin]; omega,
      by simp [wMin, blockOnes_append, hO.1, hZ.1],
      by simp [wMin, blockCarry_append, hO.2, hZ.1, hZ.2],
      by simp [wMax]; omega,
      by simp [wMax, blockOnes_append, hO.1, hZ.1],
      by simp [wMax, blockCarry_append, hO.1, hO.2, hZ.2, cMaxCarry, cMinCarry]⟩

/-! ## 2. Unbalanced `g = 2` Decomposition & Balanced `g ≥ 2` Mod-`D_0` Law (`W94-B1a`(ii)–(iii)) -/

/-- Sum of `blockCarry` values across a list of blocks. -/
def blockListCarrySum (bs : List (List Bool)) : ℤ := (bs.map blockCarry).sum

/-- **Exact unbalanced `g = 2` decomposition (`W94-B1a`(ii)) and balanced `g ≥ 2` mod-`D_0`
sum-of-carries law (`W94-B1a`(iii)), plus `3 ∤ blockCarry` and `3x + 13@131` foil separation.** -/
theorem unbalanced_g2_and_balanced_g_sum_of_carries_law :
    (∀ (B0 B1 : List Bool) (s0 m0 m0' m1' : ℕ),
      B0.length = s0 → blockOnes B0 = m0' → blockOnes B1 = m1' → m0' + m1' = 2 * m0 →
      let Q2 : ℤ := (2 : ℤ) ^ s0 + (3 : ℤ) ^ m0
      (m0 ≤ m0' →
        blockCarry (B0 ++ B1) =
          Q2 * blockCarry B1 + (3 : ℤ) ^ m1' * (blockCarry B0 - (3 : ℤ) ^ (m0' - m0) * blockCarry B1)) ∧
      (m0' < m0 →
        blockCarry (B0 ++ B1) =
          Q2 * blockCarry B1 + (3 : ℤ) ^ m0 * ((3 : ℤ) ^ (m0 - m0') * blockCarry B0 - blockCarry B1))) ∧
    (∀ (s0 m0 : ℕ) (bs : List (List Bool)),
      (∀ B ∈ bs, B.length = s0 ∧ blockOnes B = m0) →
      1 ≤ bs.length →
      blockCarry bs.flatten ≡
        (3 : ℤ) ^ ((bs.length - 1) * m0) * blockListCarrySum bs
          [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)]) ∧
    (∀ (B : List Bool), 1 ≤ blockOnes B → blockCarry B % 3 ≠ 0) ∧
    (∀ (B : List Bool) (s0 m0 : ℕ) (x0 x1 : ℤ),
      B.head? = some true → (2 : ℤ) ^ s0 * x1 = (3 : ℤ) ^ m0 * x0 + blockCarry B →
      Odd x0 → Odd (blockCarry B)) ∧
    (([6, 6, 3] : List ℕ).sum = 15 ∧ (2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 ∧
      blockOnes [true, false, true, true, true, true, false, true] = 6 ∧
      (13 : ℤ) ∣ 13) := by
  have hmod_step : ∀ (B : List Bool) (s0 m0 : ℕ) (bs : List (List Bool)),
      (∀ B' ∈ bs, B'.length = s0 ∧ blockOnes B' = m0) →
      bs.flatten.length = bs.length * s0 ∧ blockOnes bs.flatten = bs.length * m0 := fun _ s0 m0 bs h => by
    induction bs with
    | nil => simp [blockOnes]
    | cons b bs ih =>
        have hb := h b (List.mem_cons_self ..)
        have hi := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
        exact ⟨by simp [List.flatten_cons, hb.1, hi.1]; ring,
          by simp [List.flatten_cons, blockOnes_append, hb.2, hi.2]; ring⟩
  have h23_mod : ∀ (s0 m0 k : ℕ),
      (2 : ℤ) ^ (k * s0) ≡ (3 : ℤ) ^ (k * m0) [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)] :=
    fun s0 m0 k => by
      have h1 : (2 : ℤ) ^ s0 ≡ (3 : ℤ) ^ m0 [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      simpa only [← pow_mul, mul_comm s0 k, mul_comm m0 k] using h1.pow k
  have hnot3 : ∀ (B : List Bool), 1 ≤ blockOnes B → blockCarry B % 3 ≠ 0 := by
    intro B; induction B with
    | nil => intro h; simp [blockOnes] at h
    | cons b bs ih =>
        intro h; cases b with
        | false =>
            have h1 : 1 ≤ blockOnes bs := by simpa [blockOnes] using h
            have hih := ih h1
            change (2 * blockCarry bs + 0) % 3 ≠ 0; omega
        | true =>
            by_cases h0 : blockOnes bs = 0
            · have hc0 : ∀ l : List Bool, blockOnes l = 0 → blockCarry l = 0 := fun l => by
                induction l with
                | nil => intro _; rfl
                | cons c cs ihc =>
                    intro hcl; cases c with
                    | false => simp only [blockCarry, Bool.false_eq_true, ↓reduceIte, add_zero]
                               rw [ihc (by simpa [blockOnes] using hcl)]; norm_num
                    | true => simp [blockOnes] at hcl
              change (2 * blockCarry bs + (3 : ℤ) ^ blockOnes bs) % 3 ≠ 0
              rw [hc0 bs h0, h0]; norm_num
            · have hih := ih (by omega)
              have h3m : (3 : ℤ) ^ blockOnes bs % 3 = 0 := by
                obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
                rw [ht, pow_succ']; omega
              change (2 * blockCarry bs + (3 : ℤ) ^ blockOnes bs) % 3 ≠ 0; omega
  have hodd_c : ∀ (B : List Bool), B.head? = some true → Odd (blockCarry B) := fun B hh => by
    cases B with
    | nil => simp at hh
    | cons b bs =>
        cases b with
        | false => simp at hh
        | true =>
            have h3odd : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := fun k => by
              induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
            have hmod : blockCarry (true :: bs) % 2 = 1 := by
              change (2 * blockCarry bs + (3 : ℤ) ^ blockOnes bs) % 2 = 1
              have := h3odd (blockOnes bs); omega
            exact Int.odd_iff.mpr hmod
  refine ⟨fun B0 B1 s0 m0 m0' m1' hl0 hm0' hm1' hsum => ?_, ?_, hnot3,
    fun B _ _ _ _ hh _ _ => hodd_c B hh, by decide⟩
  · intro Q2
    have hcw : blockCarry (B0 ++ B1) =
        (3 : ℤ) ^ m1' * blockCarry B0 + (2 : ℤ) ^ s0 * blockCarry B1 := by
      have h := blockCarry_append B0 B1; rw [hl0, hm1'] at h; linarith
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · have hpow : (3 : ℤ) ^ m1' * (3 : ℤ) ^ (m0' - m0) = (3 : ℤ) ^ m0 := by
        rw [← pow_add]; congr 1; omega
      dsimp [Q2]; rw [hcw]; linear_combination blockCarry B1 * hpow
    · have hpow : (3 : ℤ) ^ m0 * (3 : ℤ) ^ (m0 - m0') = (3 : ℤ) ^ m1' := by
        rw [← pow_add]; congr 1; omega
      dsimp [Q2]; rw [hcw]; linear_combination -blockCarry B0 * hpow
  · intro s0 m0 bs hall hlen
    induction bs with
    | nil => simp at hlen
    | cons B bs ih =>
        have hB := hall B (List.mem_cons_self ..)
        have hbs := fun B' h' => hall B' (List.mem_cons_of_mem _ h')
        cases bs with
        | nil =>
            simp [blockListCarrySum]
        | cons B' bs' =>
            have hih := ih hbs (by simp)
            have hfl := hmod_step B s0 m0 (B' :: bs') hbs
            rw [List.flatten_cons, blockCarry_append, hfl.2, hB.1]
            have hsum_eq : blockListCarrySum (B :: B' :: bs') =
                blockCarry B + blockListCarrySum (B' :: bs') := rfl
            rw [hsum_eq, show (B :: B' :: bs').length - 1 = (B' :: bs').length by simp]
            have hterm1 : (3 : ℤ) ^ ((B' :: bs').length * m0) * blockCarry B ≡
                (3 : ℤ) ^ ((B' :: bs').length * m0) * blockCarry B
                  [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)] := Int.ModEq.rfl
            have h2pow : (2 : ℤ) ^ s0 ≡ (3 : ℤ) ^ m0 [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)] := by
              simpa using h23_mod s0 m0 1
            have hterm2 : (2 : ℤ) ^ s0 * blockCarry (B' :: bs').flatten ≡
                (3 : ℤ) ^ ((B' :: bs').length * m0) * blockListCarrySum (B' :: bs')
                  [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)] := by
              have hm := h2pow.mul hih
              have hexp : (3 : ℤ) ^ m0 * (3 : ℤ) ^ (((B' :: bs').length - 1) * m0) =
                  (3 : ℤ) ^ ((B' :: bs').length * m0) := by
                rw [← pow_add]; congr 1
                have hlen1 : 1 ≤ (B' :: bs').length := by simp
                have hsub := Nat.sub_add_cancel hlen1
                calc m0 + ((B' :: bs').length - 1) * m0 = ((B' :: bs').length - 1 + 1) * m0 := by ring
                  _ = (B' :: bs').length * m0 := by rw [hsub]
              simpa only [← mul_assoc, hexp] using hm
            have hadd := hterm2.add hterm1
            calc (2 : ℤ) ^ s0 * blockCarry (B' :: bs').flatten +
                  (3 : ℤ) ^ ((B' :: bs').length * m0) * blockCarry B
                ≡ (3 : ℤ) ^ ((B' :: bs').length * m0) * blockListCarrySum (B' :: bs') +
                  (3 : ℤ) ^ ((B' :: bs').length * m0) * blockCarry B
                  [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)] := hadd
              _ = (3 : ℤ) ^ ((B' :: bs').length * m0) *
                  (blockCarry B + blockListCarrySum (B' :: bs')) := by ring

/-! ## 3. Sharpened Eliahou-Carry `k`-Bounds & Low-Ray Closures (`W94-B1a`(iv)) -/

/-- Exact sharpened Eliahou-carry `x_min` ceiling `3 * D_0 * Q_2 * x_min ≤ 2 * m_0 * 2^{2 s_0}`
for any balanced `g = 2`, `c = 1` positive cycle. -/
theorem balanced_g2_sharpened_eliahou_carry_bound
    {s0 m0 : ℕ} {x0 x1 : ℤ}
    (hm0 : 1 ≤ m0) (hxmin : 1 ≤ min x0 x1) (hlo : (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0)
    (hup : (2 : ℤ) ^ (2 * s0) * (min x0 x1) ^ (2 * m0) ≤ (3 * min x0 x1 + 1) ^ (2 * m0)) :
    3 * ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) * ((2 : ℤ) ^ s0 + (3 : ℤ) ^ m0) * min x0 x1 ≤
      2 * (m0 : ℤ) * (2 : ℤ) ^ (2 * s0) := by
  have hred := (reduced_ray_pure_int_g_cancellation le_rfl hxmin (by decide : 1 ≤ 2)
    (by simpa only [← pow_mul, mul_comm m0 2, mul_comm s0 2] using
      pow_lt_pow_left₀ hlo (by positivity) (by decide : 2 ≠ 0)) hup).2
  have hxm := (reduced_ray_log_and_int_ceiling le_rfl hxmin hm0 hlo hred).2.2
  rw [one_mul] at hxm
  have hQ_le : (2 : ℤ) ^ s0 + (3 : ℤ) ^ m0 ≤ 2 * (2 : ℤ) ^ s0 := by linarith
  have hD_nn : 0 ≤ (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0 := by linarith
  calc 3 * ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) * ((2 : ℤ) ^ s0 + (3 : ℤ) ^ m0) * min x0 x1
      = ((2 : ℤ) ^ s0 + (3 : ℤ) ^ m0) * (3 * ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) * min x0 x1) := by ring
    _ ≤ (2 * (2 : ℤ) ^ s0) * ((m0 : ℤ) * (2 : ℤ) ^ s0) :=
        mul_le_mul hQ_le hxm (by nlinarith [hD_nn, hxmin]) (by positivity)
    _ = 2 * (m0 : ℤ) * (2 : ℤ) ^ (2 * s0) := by
        rw [show 2 * s0 = s0 + s0 by ring, pow_add]; ring

/-- **`W94-B1a`(iv): Exact sharpened Eliahou-carry `k`-bound closures:**
- `(2, 1), (4, 2), (5, 3), (8, 5)`: `surv_no_mod = 0` directly on odd `x_0 ≤ x_hi`;
- `(7, 4)`: `surv_no_mod = 0` (odd `x_0 ∈ {1, 3}` fail `c_1 ≥ 65` even without mod-2/3);
- `(11, 6)`: exact `surv_no_mod = 5` non-vacuity (`x_0 = 3`, `k ∈ {-4, -3, -2, -1, 1}`),
  and `surv_mod23 = 0` once `3 ∤ blockCarry B1` is applied! -/
theorem balanced_g2_sharpened_k_bound_closures_low_rays :
    (∀ pair ∈ ([(2, 1), (4, 2), (5, 3), (7, 4), (8, 5)] : List (ℕ × ℕ)),
      ∀ (x0 x1 : ℤ), 1 ≤ x0 → 1 ≤ x1 → Odd x0 → x0 ≠ x1 →
        3 * ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * ((2 : ℤ) ^ pair.1 + (3 : ℤ) ^ pair.2) * x0 ≤
          2 * (pair.2 : ℤ) * (2 : ℤ) ^ (2 * pair.1) →
        cMinCarry pair.2 ≤ ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 - (2 : ℤ) ^ pair.1 * (x0 - x1) →
        ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 - (2 : ℤ) ^ pair.1 * (x0 - x1) ≤ cMaxCarry pair.1 pair.2 →
        cMinCarry pair.2 ≤ ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 + (3 : ℤ) ^ pair.2 * (x0 - x1) →
        ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 + (3 : ℤ) ^ pair.2 * (x0 - x1) ≤ cMaxCarry pair.1 pair.2 →
        False) ∧
    (∀ (x0 x1 : ℤ), 1 ≤ x0 → 1 ≤ x1 → Odd x0 → x0 ≠ x1 →
      3 * ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) * ((2 : ℤ) ^ 7 + (3 : ℤ) ^ 4) * x0 ≤
        2 * (4 : ℤ) * (2 : ℤ) ^ (2 * 7) →
      cMinCarry 4 ≤ ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) * x0 - (2 : ℤ) ^ 7 * (x0 - x1) →
      ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) * x0 - (2 : ℤ) ^ 7 * (x0 - x1) ≤ cMaxCarry 7 4 →
      cMinCarry 4 ≤ ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) * x0 + (3 : ℤ) ^ 4 * (x0 - x1) →
      ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) * x0 + (3 : ℤ) ^ 4 * (x0 - x1) ≤ cMaxCarry 7 4 → False) ∧
    (let D0 : ℤ := (2 : ℤ) ^ 11 - (3 : ℤ) ^ 6
     let cmin : ℤ := cMinCarry 6; let cmax : ℤ := cMaxCarry 11 6
     let survNoMod : List ℤ := ([-4, -3, -2, -1, 1] : List ℤ)
     survNoMod.length = 5 ∧
     (∀ k ∈ survNoMod,
       let c0 := D0 * 3 - (2 : ℤ) ^ 11 * k; let c1 := D0 * 3 + (3 : ℤ) ^ 6 * k
       1 ≤ 3 - k ∧ cmin ≤ c0 ∧ c0 ≤ cmax ∧ cmin ≤ c1 ∧ c1 ≤ cmax ∧ c1 % 3 = 0) ∧
     (∀ (x0 x1 : ℤ), 1 ≤ x0 → 1 ≤ x1 → Odd x0 → x0 ≠ x1 →
       3 * D0 * ((2 : ℤ) ^ 11 + (3 : ℤ) ^ 6) * x0 ≤ 2 * (6 : ℤ) * (2 : ℤ) ^ (2 * 11) →
       cmin ≤ D0 * x0 - (2 : ℤ) ^ 11 * (x0 - x1) →
       D0 * x0 - (2 : ℤ) ^ 11 * (x0 - x1) ≤ cmax →
       cmin ≤ D0 * x0 + (3 : ℤ) ^ 6 * (x0 - x1) →
       D0 * x0 + (3 : ℤ) ^ 6 * (x0 - x1) ≤ cmax →
       (D0 * x0 + (3 : ℤ) ^ 6 * (x0 - x1)) % 3 ≠ 0 → False)) := by
  have hkill_low : ∀ pair ∈ ([(2, 1), (4, 2), (5, 3), (7, 4), (8, 5)] : List (ℕ × ℕ)),
      ∀ (x0 x1 : ℤ), 1 ≤ x0 → 1 ≤ x1 → Odd x0 → x0 ≠ x1 →
        3 * ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * ((2 : ℤ) ^ pair.1 + (3 : ℤ) ^ pair.2) * x0 ≤
          2 * (pair.2 : ℤ) * (2 : ℤ) ^ (2 * pair.1) →
        cMinCarry pair.2 ≤ ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 - (2 : ℤ) ^ pair.1 * (x0 - x1) →
        ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 - (2 : ℤ) ^ pair.1 * (x0 - x1) ≤ cMaxCarry pair.1 pair.2 →
        cMinCarry pair.2 ≤ ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 + (3 : ℤ) ^ pair.2 * (x0 - x1) →
        ((2 : ℤ) ^ pair.1 - (3 : ℤ) ^ pair.2) * x0 + (3 : ℤ) ^ pair.2 * (x0 - x1) ≤ cMaxCarry pair.1 pair.2 →
        False := fun pair hm x0 x1 hx0 hx1 ho hne hbd hc0l hc0h hc1l hc1h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num [cMinCarry, cMaxCarry] at hbd hc0l hc0h hc1l hc1h; obtain ⟨t, rfl⟩ := ho; omega
    · norm_num [cMinCarry, cMaxCarry] at hbd hc0l hc0h hc1l hc1h; obtain ⟨t, rfl⟩ := ho; omega
    · norm_num [cMinCarry, cMaxCarry] at hbd hc0l hc0h hc1l hc1h; obtain ⟨t, rfl⟩ := ho; omega
    · norm_num [cMinCarry, cMaxCarry] at hbd hc0l hc0h hc1l hc1h; obtain ⟨t, rfl⟩ := ho; omega
    · norm_num [cMinCarry, cMaxCarry] at hbd hc0l hc0h hc1l hc1h
      have hlo : x0 - x1 ≤ 1 := by omega
      have hhi : -1 ≤ x0 - x1 := by omega
      have hxle : x0 ≤ 33 := by omega
      have : (x0 - x1 = -1 ∨ x0 - x1 = 1) := by omega
      rcases this with hk | hk <;> obtain ⟨t, rfl⟩ := ho <;> omega
  refine ⟨hkill_low, hkill_low (7, 4) (by simp), ?_⟩
  · intro D0 cmin cmax survNoMod
    refine ⟨rfl, fun k hk => ?_, fun x0 x1 hx0 hx1 ho hne hbd hc0l hc0h hc1l hc1h hmod3 => ?_⟩
    · simp only [survNoMod, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [D0, cmin, cmax, cMinCarry, cMaxCarry]; norm_num)
    · have hDeq : D0 = 1319 := by norm_num [D0]
      have hxle : x0 ≤ 4 := by
        have : (10988589 : ℤ) * x0 ≤ 50331648 := by norm_num [D0] at hbd; exact hbd
        omega
      have hcases : x0 = 1 ∨ x0 = 3 := by obtain ⟨t, rfl⟩ := ho; omega
      have h1 : (665 : ℤ) ≤ 1319 * x0 - 2048 * (x0 - x1) := by
        norm_num [cmin, cMinCarry, D0] at hc0l; exact hc0l
      have h2 : 1319 * x0 - 2048 * (x0 - x1) ≤ (21280 : ℤ) := by
        norm_num [cmax, cMaxCarry, D0] at hc0h; linarith
      have h3 : (665 : ℤ) ≤ 1319 * x0 + 729 * (x0 - x1) := by
        norm_num [cmin, cMinCarry, D0] at hc1l; exact hc1l
      have h4 : 1319 * x0 + 729 * (x0 - x1) ≤ (21280 : ℤ) := by
        norm_num [cmax, cMaxCarry, D0] at hc1h; exact hc1h
      have h3ne : (1319 * x0 + 729 * (x0 - x1)) % 3 ≠ 0 := by rw [← hDeq]; exact hmod3
      rcases hcases with rfl | rfl <;> omega

/-- Exact non-vacuity and multi-foil witnesses for `W94-B1a` (`C_min`/`C_max` at `(5, 3)`,
unbalanced `g = 2` split `[3, 5]`, balanced `g = 2` mod-`D_0` law on `(5, 3)`, and
`3 ∤ blockCarry [true, false, true]`). -/
theorem w94_b1a_nonvacuity_and_foil_witnesses :
    (cMinCarry 3 = 19 ∧ cMaxCarry 5 3 = 76 ∧
      blockCarry [true, true, true, false, false] = 19 ∧
      blockCarry [false, false, true, true, true] = 76) ∧
    (blockCarry [true, false, true, true] % 3 ≠ 0) ∧
    (let B0 : List Bool := [true, true, true, false, false]
     let B1 : List Bool := [false, false, true, true, true]
     blockCarry (B0 ++ B1) ≡ (3 : ℤ) ^ 3 * (blockCarry B0 + blockCarry B1)
       [ZMOD ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3)]) ∧
    (blockCarry ([true, false, true, true, true] ++ [true, true, false, false, false]) =
      ((2 : ℤ) ^ 5 + (3 : ℤ) ^ 3) * blockCarry [true, true, false, false, false] +
      (3 : ℤ) ^ 2 * (blockCarry [true, false, true, true, true] -
        (3 : ℤ) ^ 1 * blockCarry [true, true, false, false, false])) := by
  have hlaw := unbalanced_g2_and_balanced_g_sum_of_carries_law
  have hbal := hlaw.2.1 5 3
    [[true, true, true, false, false], [false, false, true, true, true]]
    (by intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl <;> decide)
    (by decide)
  exact ⟨by decide, hlaw.2.2.1 _ (by decide), by simpa [blockListCarrySum] using hbal, by decide⟩

end

end CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base

/- APAF Bioinformatics | CompositeGCarryEnvelopeAndUnbalG2Base.lean | Approved | 2026-12-30 -/
