/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase

/-!
# OpenAI Family 148 Exact Collatz Run-Block & Contractive Syracuse IFS `NoExactOverlaps` (`#455`)

Formalises exact zero-premise `OAINoExactOverlaps` proofs (and hence exact entropy-rate collapse
`S.entropyRate = shannonEntropy S.weight`) for:
1. **Contractive Collatz Run-Block IFS (`{x ↦ x / 2, x ↦ (3 x + 1) / 4}`):**
   Right-peeling (`Fin.init` + `Fin.last`) shows `N(snoc u 0) = 2 * N(u)` (even) vs
   `N(snoc u 1) = 3^k + 4 * N(u)` (odd), proving `OAINoExactOverlaps` unconditionally.
2. **Contractive Bounded-Cutoff Syracuse IFS (`{x ↦ (3 x + 1) / 2^a : 2 ≤ a ≤ A_max}`):**
   Right-peeling proves `syrNum w` is strictly odd for every nonempty word (`1 ≤ n`), so for
   `n ≥ 2`, `N(snoc u i) - 3^{n-1} = 2^{i+2} * N(u)` uniquely peels both `i` and `u` by `2`-adic
   factorisation (`0` premises).
-/

namespace CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksAndSyracuseNoOverlapsCore

open scoped BigOperators
open Filter
open CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore
open CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase
open OAISelfSimilarSystem

noncomputable section

private lemma fin_eq_append_init_last {ι : Type*} {m : ℕ} (w : Fin (m + 1) → ι) :
    w = fun idx : Fin (m + 1) =>
      Fin.append (Fin.init w) (fun _ : Fin 1 => w (Fin.last m)) idx := by
  ext idx
  refine Fin.lastCases ?_ (fun i => ?_) idx
  · change w (Fin.last m) = Fin.append (Fin.init w) (fun _ => w (Fin.last m)) (Fin.natAdd m 0)
    rw [Fin.append_right]
  · change w i.castSucc = Fin.append (Fin.init w) (fun _ => w (Fin.last m)) (Fin.castAdd 1 i)
    rw [Fin.append_left]; rfl

private lemma completeMap_singleton {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι)
    (i : ι) : S.completeMap (fun _ : Fin 1 => i) = S.affine i := by
  simp [completeMap, affine]

private lemma three_pow_mod_two (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_mul_odd_eq_local {a₁ a₂ n₁ n₂ : ℕ} (h1 : n₁ % 2 = 1) (h2 : n₂ % 2 = 1)
    (heq : 2 ^ a₁ * n₁ = 2 ^ a₂ * n₂) : a₁ = a₂ ∧ n₁ = n₂ := by
  have hexp : a₁ = a₂ := by
    by_contra hne
    rcases Nat.lt_trichotomy a₁ a₂ with hlt | he | hgt
    · have hpow : 2 ^ a₂ = 2 ^ a₁ * 2 ^ (a₂ - a₁) := by rw [← pow_add]; congr 1; omega
      have hmul : 2 ^ a₁ * n₁ = 2 ^ a₁ * (2 ^ (a₂ - a₁) * n₂) := by rw [heq, hpow, mul_assoc]
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
      have hdvd : 2 ∣ 2 ^ (a₂ - a₁) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (a₂ - a₁) * n₂) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdvd _)
      omega
    · exact hne he
    · have hpow : 2 ^ a₁ = 2 ^ a₂ * 2 ^ (a₁ - a₂) := by rw [← pow_add]; congr 1; omega
      have hmul : 2 ^ a₂ * (2 ^ (a₁ - a₂) * n₁) = 2 ^ a₂ * n₂ := by rw [← mul_assoc, ← hpow, heq]
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
      have hdvd : 2 ∣ 2 ^ (a₁ - a₂) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (a₁ - a₂) * n₁) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdvd _)
      omega
  subst hexp
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq⟩

/-! ## 1. Contractive Collatz Run-Block IFS `{x / 2, (3x + 1) / 4}` (`NoExactOverlaps`) -/

/-- Contractive Collatz run-block IFS `{x ↦ x / 2, x ↦ (3 x + 1) / 4}` with weights `(p, 1 - p)`. -/
def collatzRunBlockIFS (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : OAISelfSimilarSystem (Fin 2) where
  ratio i := if i = 0 then (1 / 2 : ℝ) else 3 / 4
  offset i := if i = 0 then (0 : ℝ) else 1 / 4
  weight i := if i = 0 then p else 1 - p
  ratio_pos i := by fin_cases i <;> norm_num
  ratio_lt_one i := by fin_cases i <;> norm_num
  weight_pos i := by
    by_cases hi : i = 0
    · simp [hi, hp0]
    · simp [hi]; linarith
  weight_sum := by simp [Fin.sum_univ_two]

private def rbOnes : {n : ℕ} → (Fin n → Fin 2) → ℕ
  | 0, _ => 0
  | _ + 1, w => rbOnes (Fin.init w) + if w (Fin.last _) = 1 then 1 else 0

private def rbNum : {n : ℕ} → (Fin n → Fin 2) → ℕ
  | 0, _ => 0
  | _ + 1, w =>
      if w (Fin.last _) = 0 then 2 * rbNum (Fin.init w)
      else 3 ^ rbOnes (Fin.init w) + 4 * rbNum (Fin.init w)

private lemma collatzRunBlockIFS_completeMap_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ {n : ℕ} (w : Fin n → Fin 2),
      (collatzRunBlockIFS p hp0 hp1).completeMap w =
        ((3 : ℝ) ^ rbOnes w / (2 : ℝ) ^ (n + rbOnes w),
         (rbNum w : ℝ) / (2 : ℝ) ^ (n + rbOnes w))
  | 0, w => by simp [completeMap, rbOnes, rbNum]
  | m + 1, w => by
      have hw := fin_eq_append_init_last w
      have hc : (collatzRunBlockIFS p hp0 hp1).completeMap w =
          affineComp ((collatzRunBlockIFS p hp0 hp1).completeMap (Fin.init w))
            ((collatzRunBlockIFS p hp0 hp1).affine (w (Fin.last m))) := by
        conv_lhs => rw [hw]
        rw [completeMap_append, completeMap_singleton]
      have ih := collatzRunBlockIFS_completeMap_eq p hp0 hp1 (Fin.init w)
      rw [hc, ih]
      let k := rbOnes (Fin.init w)
      let N := rbNum (Fin.init w)
      have hden : (2 : ℝ) ^ (m + k) ≠ 0 := by positivity
      by_cases hlast : w (Fin.last m) = 0
      · have hone : rbOnes w = k := by simp [rbOnes, hlast, k]
        have hnum : rbNum w = 2 * N := by simp [rbNum, hlast, N]
        have haff : (collatzRunBlockIFS p hp0 hp1).affine (w (Fin.last m)) = (1 / 2, 0) := by
          simp [affine, collatzRunBlockIFS, hlast]
        rw [haff, hone, hnum]
        simp only [affineComp, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [show m + 1 + k = (m + k) + 1 by omega, pow_succ]
          dsimp only [k]
          field_simp [hden]
        · rw [show m + 1 + k = (m + k) + 1 by omega, pow_succ]
          dsimp only [k, N]
          push_cast; field_simp [hden]; ring
      · have hlast1 : w (Fin.last m) = 1 := by omega
        have hone : rbOnes w = k + 1 := by simp [rbOnes, hlast1, k]
        have hnum : rbNum w = 3 ^ k + 4 * N := by simp [rbNum, hlast1, N, k]
        have haff : (collatzRunBlockIFS p hp0 hp1).affine (w (Fin.last m)) = (3 / 4, 1 / 4) := by
          simp [affine, collatzRunBlockIFS, hlast]
        rw [haff, hone, hnum]
        simp only [affineComp, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [show m + 1 + (k + 1) = (m + k) + 2 by omega, pow_add, pow_succ]
          dsimp only [k]
          field_simp [hden]; ring
        · rw [show m + 1 + (k + 1) = (m + k) + 2 by omega, pow_add]
          push_cast; field_simp [hden]; ring

private lemma rb_inj_of_eq : ∀ {n : ℕ} {u v : Fin n → Fin 2},
    rbOnes u = rbOnes v → rbNum u = rbNum v → u = v
  | 0, u, v, _, _ => Subsingleton.elim u v
  | m + 1, u, v, hk, hN => by
      have hlast : u (Fin.last m) = v (Fin.last m) := by
        by_cases hu : u (Fin.last m) = 0 <;> by_cases hv : v (Fin.last m) = 0
        · exact hu.trans hv.symm
        · have hv1 : v (Fin.last m) = 1 := by omega
          have hL : rbNum u = 2 * rbNum (Fin.init u) := by simp [rbNum, hu]
          have hR : rbNum v = 3 ^ rbOnes (Fin.init v) + 4 * rbNum (Fin.init v) := by simp [rbNum, hv]
          have h3odd := three_pow_mod_two (rbOnes (Fin.init v))
          omega
        · have hu1 : u (Fin.last m) = 1 := by omega
          have hL : rbNum u = 3 ^ rbOnes (Fin.init u) + 4 * rbNum (Fin.init u) := by simp [rbNum, hu]
          have hR : rbNum v = 2 * rbNum (Fin.init v) := by simp [rbNum, hv]
          have h3odd := three_pow_mod_two (rbOnes (Fin.init u))
          omega
        · omega
      have hinit_k : rbOnes (Fin.init u) = rbOnes (Fin.init v) := by
        unfold rbOnes at hk; rw [hlast] at hk; omega
      have hinit_N : rbNum (Fin.init u) = rbNum (Fin.init v) := by
        by_cases hl : u (Fin.last m) = 0
        · have hv : v (Fin.last m) = 0 := hlast.symm.trans hl
          simp only [rbNum, hl, hv, ↓reduceIte] at hN
          omega
        · have hv : v (Fin.last m) ≠ 0 := fun hc => hl (hlast.trans hc)
          simp only [rbNum, hl, hv, ↓reduceIte] at hN
          rw [hinit_k] at hN
          omega
      have hinit : Fin.init u = Fin.init v := rb_inj_of_eq hinit_k hinit_N
      rw [fin_eq_append_init_last u, fin_eq_append_init_last v, hinit, hlast]

/-- **`0`-Premise `NoExactOverlaps` & Exact Entropy Rate for Collatz Run-Block IFS `{x / 2, (3x+1)/4}`:** -/
theorem collatzRunBlockIFS_noExactOverlaps_and_entropyRate (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    OAINoExactOverlaps (collatzRunBlockIFS p hp0 hp1) ∧
    (collatzRunBlockIFS p hp0 hp1).entropyRate =
      shannonEntropy (collatzRunBlockIFS p hp0 hp1).weight := by
  have hsame : OAISameLengthNoExactOverlaps (collatzRunBlockIFS p hp0 hp1) := by
    intro n u v heq
    dsimp only at heq
    rw [collatzRunBlockIFS_completeMap_eq, collatzRunBlockIFS_completeMap_eq] at heq
    simp only [Prod.mk.injEq] at heq
    have hslope := heq.1
    have hden1 : (2 : ℝ) ^ (n + rbOnes u) ≠ 0 := by positivity
    have hden2 : (2 : ℝ) ^ (n + rbOnes v) ≠ 0 := by positivity
    have hcrossR : (3 : ℝ) ^ rbOnes u * (2 : ℝ) ^ (n + rbOnes v) =
        (3 : ℝ) ^ rbOnes v * (2 : ℝ) ^ (n + rbOnes u) := by
      exact (div_eq_div_iff hden1 hden2).mp hslope
    have hcross : 3 ^ rbOnes u * 2 ^ (n + rbOnes v) = 3 ^ rbOnes v * 2 ^ (n + rbOnes u) := by
      exact_mod_cast hcrossR
    have hcross2 : 2 ^ n * (3 ^ rbOnes u * 2 ^ rbOnes v) = 2 ^ n * (3 ^ rbOnes v * 2 ^ rbOnes u) := by
      calc 2 ^ n * (3 ^ rbOnes u * 2 ^ rbOnes v) = 3 ^ rbOnes u * 2 ^ (n + rbOnes v) := by
            rw [pow_add]; ring
        _ = 3 ^ rbOnes v * 2 ^ (n + rbOnes u) := hcross
        _ = 2 ^ n * (3 ^ rbOnes v * 2 ^ rbOnes u) := by rw [pow_add]; ring
    have hred := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hcross2
    have hone_eq : rbOnes u = rbOnes v := by
      by_contra hne
      rcases Nat.lt_trichotomy (rbOnes u) (rbOnes v) with hlt | he | hgt
      · have h3dvd : 3 ∣ 3 ^ rbOnes v * 2 ^ rbOnes u :=
          dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        have h3dvd' : 3 ^ rbOnes v ∣ 3 ^ rbOnes u * 2 ^ rbOnes v := ⟨2 ^ rbOnes u, by linarith⟩
        have hcop : Nat.Coprime (3 ^ rbOnes v) (2 ^ rbOnes v) :=
          Nat.Coprime.pow (rbOnes v) (rbOnes v) (by decide)
        have h3le : 3 ^ rbOnes v ∣ 3 ^ rbOnes u := hcop.dvd_of_dvd_mul_right h3dvd'
        have hp_le := Nat.le_of_dvd (Nat.pow_pos (by decide)) h3le
        have hp_lt : 3 ^ rbOnes u < 3 ^ rbOnes v := Nat.pow_lt_pow_right (by decide) hlt
        omega
      · exact hne he
      · have h3dvd' : 3 ^ rbOnes u ∣ 3 ^ rbOnes v * 2 ^ rbOnes u := ⟨2 ^ rbOnes v, by linarith⟩
        have hcop : Nat.Coprime (3 ^ rbOnes u) (2 ^ rbOnes u) :=
          Nat.Coprime.pow (rbOnes u) (rbOnes u) (by decide)
        have h3le : 3 ^ rbOnes u ∣ 3 ^ rbOnes v := hcop.dvd_of_dvd_mul_right h3dvd'
        have hp_le := Nat.le_of_dvd (Nat.pow_pos (by decide)) h3le
        have hp_lt : 3 ^ rbOnes v < 3 ^ rbOnes u := Nat.pow_lt_pow_right (by decide) hgt
        omega
    have hoff := heq.2
    rw [hone_eq] at hoff
    have hnumR : (rbNum u : ℝ) = (rbNum v : ℝ) :=
      mul_right_cancel₀ hden2 ((div_eq_div_iff hden2 hden2).mp hoff)
    have hnum_eq : rbNum u = rbNum v := by exact_mod_cast hnumR
    exact rb_inj_of_eq hone_eq hnum_eq
  have hov := oai_noExactOverlaps_iff_sameLength_and_shannon (collatzRunBlockIFS p hp0 hp1)
  exact ⟨hov.1.mpr hsame, (hov.2 hsame).2⟩

/-! ## 2. Arbitrary-Cutoff Contractive Syracuse IFS `{(3x + 1)/2^a : 2 ≤ a ≤ A_max}` (`NoExactOverlaps`) -/

/-- Contractive bounded-cutoff Syracuse IFS `{(3 x + 1) / 2^(i + 2) : i : Fin (A_max - 1)}`
for any finite cutoff `2 ≤ A_max` and positive normalised weights. -/
def syracuseCutoffIFS (A_max : ℕ) (_hA : 2 ≤ A_max) (w : Fin (A_max - 1) → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) : OAISelfSimilarSystem (Fin (A_max - 1)) where
  ratio i := (3 : ℝ) / (2 : ℝ) ^ (i.val + 2)
  offset i := (1 : ℝ) / (2 : ℝ) ^ (i.val + 2)
  weight := w
  ratio_pos i := by
    rw [abs_of_pos (by positivity)]
    positivity
  ratio_lt_one i := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (i.val + 2) := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (i.val + 2) by
        exact Nat.pow_le_pow_right (by decide) (by omega))
    linarith
  weight_pos := hw_pos
  weight_sum := hw_sum

private def syrWordExpSum {A_max : ℕ} : {n : ℕ} → (Fin n → Fin (A_max - 1)) → ℕ
  | 0, _ => 0
  | _ + 1, w => syrWordExpSum (Fin.init w) + ((w (Fin.last _)).val + 2)

private def syrWordNum {A_max : ℕ} : {n : ℕ} → (Fin n → Fin (A_max - 1)) → ℕ
  | 0, _ => 0
  | m + 1, w => 3 ^ m + 2 ^ ((w (Fin.last m)).val + 2) * syrWordNum (Fin.init w)

private lemma syrWordNum_odd {A_max : ℕ} : ∀ {n : ℕ} (_hn : 1 ≤ n) (w : Fin n → Fin (A_max - 1)),
    syrWordNum w % 2 = 1
  | 0, h, _ => by omega
  | m + 1, _, w => by
      have h3odd := three_pow_mod_two m
      have h2ev : 2 ^ ((w (Fin.last m)).val + 2) % 2 = 0 := by
        have : 2 ∣ 2 ^ ((w (Fin.last m)).val + 2) := dvd_pow_self 2 (by omega)
        omega
      unfold syrWordNum
      rw [Nat.add_mod, Nat.mul_mod, h2ev, zero_mul, Nat.zero_mod, h3odd]

private lemma syracuseCutoffIFS_completeMap_eq (A_max : ℕ) (hA : 2 ≤ A_max)
    (w_wt : Fin (A_max - 1) → ℝ) (hw_pos : ∀ i, 0 < w_wt i) (hw_sum : ∑ i, w_wt i = 1) :
    ∀ {n : ℕ} (w : Fin n → Fin (A_max - 1)),
      (syracuseCutoffIFS A_max hA w_wt hw_pos hw_sum).completeMap w =
        ((3 : ℝ) ^ n / (2 : ℝ) ^ syrWordExpSum w,
         (syrWordNum w : ℝ) / (2 : ℝ) ^ syrWordExpSum w)
  | 0, w => by simp [completeMap, syrWordExpSum, syrWordNum]
  | m + 1, w => by
      have hw := fin_eq_append_init_last w
      have hc : (syracuseCutoffIFS A_max hA w_wt hw_pos hw_sum).completeMap w =
          affineComp ((syracuseCutoffIFS A_max hA w_wt hw_pos hw_sum).completeMap (Fin.init w))
            ((syracuseCutoffIFS A_max hA w_wt hw_pos hw_sum).affine (w (Fin.last m))) := by
        conv_lhs => rw [hw]
        rw [completeMap_append, completeMap_singleton]
      have ih := syracuseCutoffIFS_completeMap_eq A_max hA w_wt hw_pos hw_sum (Fin.init w)
      rw [hc, ih]
      let a := (w (Fin.last m)).val + 2
      let S := syrWordExpSum (Fin.init w)
      let N := syrWordNum (Fin.init w)
      have hexp : syrWordExpSum w = S + a := rfl
      have hnum : syrWordNum w = 3 ^ m + 2 ^ a * N := rfl
      have haff : (syracuseCutoffIFS A_max hA w_wt hw_pos hw_sum).affine (w (Fin.last m)) =
          ((3 : ℝ) / (2 : ℝ) ^ a, (1 : ℝ) / (2 : ℝ) ^ a) := rfl
      rw [haff, hexp, hnum]
      have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
      have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
      simp only [affineComp, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · field_simp [h2S, h2a]; rw [pow_add, pow_succ]; ring
      · rw [pow_add]; push_cast; field_simp [h2S, h2a]; ring

private lemma syrWord_inj_of_eq {A_max : ℕ} :
    ∀ {n : ℕ} {u v : Fin n → Fin (A_max - 1)},
      syrWordExpSum u = syrWordExpSum v → syrWordNum u = syrWordNum v → u = v
  | 0, u, v, _, _ => Subsingleton.elim u v
  | 1, u, v, hS, _ => by
      have hu : syrWordExpSum u = (u (Fin.last 0)).val + 2 := by
        simp [syrWordExpSum]
      have hv : syrWordExpSum v = (v (Fin.last 0)).val + 2 := by
        simp [syrWordExpSum]
      rw [hu, hv] at hS
      have h0 : u 0 = v 0 := Fin.ext (by
        have h : (u (Fin.last 0)).val = (v (Fin.last 0)).val := by omega
        simpa using h)
      funext j
      rw [Fin.eq_zero j]
      exact h0
  | m + 2, u, v, hS, hN => by
      have hN' : 3 ^ (m + 1) + 2 ^ ((u (Fin.last (m + 1))).val + 2) * syrWordNum (Fin.init u) =
          3 ^ (m + 1) + 2 ^ ((v (Fin.last (m + 1))).val + 2) * syrWordNum (Fin.init v) := hN
      have hpow_eq : 2 ^ ((u (Fin.last (m + 1))).val + 2) * syrWordNum (Fin.init u) =
          2 ^ ((v (Fin.last (m + 1))).val + 2) * syrWordNum (Fin.init v) := by omega
      have hpair := two_pow_mul_odd_eq_local (syrWordNum_odd (by omega) (Fin.init u))
        (syrWordNum_odd (by omega) (Fin.init v)) hpow_eq
      have hlast : u (Fin.last (m + 1)) = v (Fin.last (m + 1)) := Fin.ext (by omega)
      have hinit_N : syrWordNum (Fin.init u) = syrWordNum (Fin.init v) := hpair.2
      have hinit_S : syrWordExpSum (Fin.init u) = syrWordExpSum (Fin.init v) := by
        unfold syrWordExpSum at hS
        rw [hlast] at hS
        omega
      have hinit := syrWord_inj_of_eq hinit_S hinit_N
      rw [fin_eq_append_init_last u, fin_eq_append_init_last v, hinit, hlast]

/-- **`0`-Premise `NoExactOverlaps` & Exact Entropy Rate for Contractive Syracuse IFS (`2 ≤ A_max`):** -/
theorem syracuseCutoffIFS_noExactOverlaps_and_entropyRate (A_max : ℕ) (hA : 2 ≤ A_max)
    (w : Fin (A_max - 1) → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    have : Nonempty (Fin (A_max - 1)) := ⟨⟨0, by omega⟩⟩
    OAINoExactOverlaps (syracuseCutoffIFS A_max hA w hw_pos hw_sum) ∧
    (syracuseCutoffIFS A_max hA w hw_pos hw_sum).entropyRate = shannonEntropy w := by
  have : Nonempty (Fin (A_max - 1)) := ⟨⟨0, by omega⟩⟩
  have hsame : OAISameLengthNoExactOverlaps (syracuseCutoffIFS A_max hA w hw_pos hw_sum) := by
    intro n u v heq
    dsimp only at heq
    rw [syracuseCutoffIFS_completeMap_eq, syracuseCutoffIFS_completeMap_eq] at heq
    simp only [Prod.mk.injEq] at heq
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have h2u : (2 : ℝ) ^ syrWordExpSum u ≠ 0 := by positivity
    have h2v : (2 : ℝ) ^ syrWordExpSum v ≠ 0 := by positivity
    have h2_eqR : (2 : ℝ) ^ syrWordExpSum v = (2 : ℝ) ^ syrWordExpSum u := by
      have hc := (div_eq_div_iff h2u h2v).mp heq.1
      exact mul_left_cancel₀ h3pos.ne' (by linarith)
    have h2_eq : 2 ^ syrWordExpSum v = 2 ^ syrWordExpSum u := by exact_mod_cast h2_eqR
    have hS_eq : syrWordExpSum u = syrWordExpSum v := by
      by_contra hne
      rcases Nat.lt_trichotomy (syrWordExpSum u) (syrWordExpSum v) with hlt | h_eq | hgt
      · exact absurd h2_eq (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt))
      · exact hne h_eq
      · exact absurd h2_eq (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt))
    have hoff := heq.2
    rw [hS_eq] at hoff
    have hnumR : (syrWordNum u : ℝ) = (syrWordNum v : ℝ) :=
      mul_right_cancel₀ h2v ((div_eq_div_iff h2v h2v).mp hoff)
    have hnum_eq : syrWordNum u = syrWordNum v := by exact_mod_cast hnumR
    exact syrWord_inj_of_eq hS_eq hnum_eq
  have hov := oai_noExactOverlaps_iff_sameLength_and_shannon
    (syracuseCutoffIFS A_max hA w hw_pos hw_sum)
  exact ⟨hov.1.mpr hsame, (hov.2 hsame).2⟩

/-- **Principal Declaration `#455`:**
OpenAI Family 148 two-parameter walk-entropy subadditivity (`0` premises), Fekete limit,
`b`-fold block exact entropy-rate scaling `(oaiBlocks S b hb).entropyRate = b * S.entropyRate`,
`NoExactOverlaps ↔ SameLengthNoExactOverlaps`, and `0`-premise `NoExactOverlaps` (exact
Shannon-entropy rate collapse) for both Collatz run-block and Syracuse cutoff IFSs. -/
theorem openai_self_similar_fekete_subadditivity_blocks_and_syracuse_no_overlaps :
    (∀ {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) (m n : ℕ),
      S.walkEntropy (m + n) ≤ S.walkEntropy m + S.walkEntropy n ∧
      Tendsto (fun k : ℕ => S.walkEntropy k / (k : ℝ)) atTop (nhds S.entropyRate)) ∧
    (∀ {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) (b : ℕ) (hb : 1 ≤ b),
      (oaiBlocks S b hb).lyapunov = (b : ℝ) * S.lyapunov ∧
      (∀ n : ℕ, (oaiBlocks S b hb).walkEntropy n = S.walkEntropy (n * b)) ∧
      (oaiBlocks S b hb).entropyRate = (b : ℝ) * S.entropyRate) ∧
    (∀ {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι),
      (OAINoExactOverlaps S ↔ OAISameLengthNoExactOverlaps S) ∧
      (OAISameLengthNoExactOverlaps S →
        (∀ n : ℕ, S.walkEntropy n = (n : ℝ) * shannonEntropy S.weight) ∧
        (∀ [Nonempty ι], S.entropyRate = shannonEntropy S.weight))) ∧
    (∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      OAINoExactOverlaps (collatzRunBlockIFS p hp0 hp1) ∧
      (collatzRunBlockIFS p hp0 hp1).entropyRate =
        shannonEntropy (collatzRunBlockIFS p hp0 hp1).weight) ∧
    (∀ (A_max : ℕ) (hA : 2 ≤ A_max) (w : Fin (A_max - 1) → ℝ)
      (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1),
      OAINoExactOverlaps (syracuseCutoffIFS A_max hA w hw_pos hw_sum) ∧
      (syracuseCutoffIFS A_max hA w hw_pos hw_sum).entropyRate = shannonEntropy w) :=
  ⟨fun S m n => ⟨oai_walkEntropy_add_le S m n, oai_walkEntropy_div_tendsto_entropyRate S⟩,
   fun S b hb => oaiBlocks_lyapunov_walkEntropy_and_exact_entropyRate S b hb,
   fun S => oai_noExactOverlaps_iff_sameLength_and_shannon S,
   collatzRunBlockIFS_noExactOverlaps_and_entropyRate,
   fun A_max hA w hw_pos hw_sum =>
     syracuseCutoffIFS_noExactOverlaps_and_entropyRate A_max hA w hw_pos hw_sum⟩

end

end CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksAndSyracuseNoOverlapsCore

-- APAF Bioinformatics | OpenAISelfSimilarSubadditivityBlocksAndSyracuseNoOverlapsCore.lean | Approved | 2026-12-16
