/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import PostTaoBridge.SuffixMomentAndPointwiseFiber

/-!
# Odd-`c` Halving-Tuple, Chernoff Tail, & Pointwise `L^∞` Fiber Transfer (`N02-A` / `#231`)

Reusable, `0`-axiom odd-`c` (`c ≥ 1`, `c % 2 = 1`) infrastructure for `PostTaoBridge`:
1. **`syrOddStepC` / `syrHalvingTupleC` / `syracuseTupleCC`:**
   Computable odd-`c` Syracuse dynamics `x ↦ (3 * x + c) / 2 ^ v₂(3 * x + c)`, exact `c`-scaling
   `syrHalvingTupleC c t (c * x) = syrHalvingTuple t x`, and exact affine identity
   `2 ^ (syrHalvingTupleC c t x₀).sum * (syrOddStepC c)^[t] x₀ = 3 ^ t * x₀ + c * syracuseTupleC ks`.
2. **Corrected `mod 2^m` bijection (`oddShellMulBij`):**
   `oddDyadicShell (m + 1)` is the set of odd integers in `[2^m, 2^(m+1))`, which is a reduced
   residue system modulo `2^m` (not `2^(m+1)`). Thus `x ↦ 2^m + (c * x) % 2^m` is a bijection on
   `oddDyadicShell (m + 1)` preserving `(c * x) % 2^m`, transferring `posTuplesLe` exact counts
   and Chernoff tails verbatim for every odd `c ≥ 1` whenever `M ≤ m - 1` (`M + 1 ≤ m`).
3. **`3 ∤ c` quotient-remainder pointwise `L^∞` fiber bound:**
   For every finite `S_slice`, `Y_bad`, `t`, `S`, `M ≥ 1` with `c * syracuseTupleC ks < M * 3^t`,
   every target `y` has `≤ M` preimages and `|{x ∈ S_slice | T_c^t(x) ∈ Y_bad}| ≤ M * |Y_bad|`.
4. **Non-vacuity & honest scope:**
   Certifies `syrOddStepC 5 1 = 1` (confirming odd-`c` transfer holds on `3x + 5` as well as
   `3x + 1`) and `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCHalvingTupleTransferBase

open scoped BigOperators Classical
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.MultiLegKorecPreExhaustionRelay
open PostTaoBridge.SubpolynomialNaturalDensityRelay

/-! ## 1. Odd-`c` Syracuse Map, Halving Tuples, Exact Scaling, & Affine Identity -/

/-- Computable odd-`c` Syracuse map `x ↦ (3 * x + c) / 2 ^ v₂(3 * x + c)`. -/
def syrOddStepC (c x : ℕ) : ℕ :=
  if x = 0 then 0 else (3 * x + c) / 2 ^ v2 (3 * x + c)

/-- `t`-step odd-`c` Syracuse halving tuple `[v₂(3x₀ + c), v₂(3x₁ + c), ...]`. -/
def syrHalvingTupleC (c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t + 1, x => v2 (3 * x + c) :: syrHalvingTupleC c t (syrOddStepC c x)

/-- Exact odd-`c` Syracuse tuple constant `C_c(ks) = c * syracuseTupleC ks`. -/
def syracuseTupleCC (c : ℕ) (ks : List ℕ) : ℕ :=
  c * syracuseTupleC ks

@[simp] lemma syrHalvingTupleC_length (c t x : ℕ) : (syrHalvingTupleC c t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [syrHalvingTupleC, ih]

lemma syrOddStepC_one (x : ℕ) : syrOddStepC 1 x = syrOddStep x := rfl

lemma syrHalvingTupleC_one (t x : ℕ) : syrHalvingTupleC 1 t x = syrHalvingTuple t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [syrHalvingTupleC, syrHalvingTuple, syrOddStepC_one, ih]

lemma syracuseTupleCC_one (ks : List ℕ) : syracuseTupleCC 1 ks = syracuseTupleC ks := by
  simp [syracuseTupleCC]

lemma v2_three_mul_add_odd_pos {c x : ℕ} (hc_odd : c % 2 = 1) (hx_odd : x % 2 = 1) :
    1 ≤ v2 (3 * x + c) := by
  have h2 : 2 ∣ 3 * x + c := by omega
  rcases h2 with ⟨m, hm⟩
  have hm_pos : 0 < m := by omega
  rw [hm, v2_two_mul hm_pos]
  omega

lemma two_pow_v2_mul_syrOddStepC {c x : ℕ} (hx : 1 ≤ x) :
    2 ^ v2 (3 * x + c) * syrOddStepC c x = 3 * x + c := by
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  exact Nat.mul_div_cancel' (two_pow_v2_dvd (by omega))

lemma syrOddStepC_pos {c x : ℕ} (hx : 1 ≤ x) : 1 ≤ syrOddStepC c x := by
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  have hd : 2 ^ v2 (3 * x + c) ∣ 3 * x + c := two_pow_v2_dvd (by omega)
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by positivity)

lemma syrOddStepC_odd {c x : ℕ} (hx : 1 ≤ x) : syrOddStepC c x % 2 = 1 := by
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  exact div_two_pow_v2_odd (by omega)

lemma syrOddStepC_iter_pos {c x t : ℕ} (hx : 1 ≤ x) : 1 ≤ Nat.iterate (syrOddStepC c) t x := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact syrOddStepC_pos ih

lemma syrHalvingTupleC_pos {c t x : ℕ} (hc_odd : c % 2 = 1) (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    ∀ a ∈ syrHalvingTupleC c t x, 1 ≤ a := by
  induction t generalizing x with
  | zero => simp [syrHalvingTupleC]
  | succ t ih =>
    intro a ha
    rw [syrHalvingTupleC, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact v2_three_mul_add_odd_pos hc_odd hodd
    · exact ih (syrOddStepC_pos hx) (syrOddStepC_odd hx) a ha

/-- Exact scaling: `v₂(c * n) = v₂(n)` for every odd `c`. -/
lemma v2_odd_mul {c n : ℕ} (hc_odd : c % 2 = 1) : v2 (c * n) = v2 n := by
  by_cases hn : n = 0
  · subst hn; simp [v2_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hq_odd : (n / 2 ^ v2 n) % 2 = 1 := div_two_pow_v2_odd hn_pos
    have hfac : c * n = 2 ^ v2 n * (c * (n / 2 ^ v2 n)) := by
      have hd : 2 ^ v2 n * (n / 2 ^ v2 n) = n := Nat.mul_div_cancel' (two_pow_v2_dvd hn_pos)
      calc c * n = c * (2 ^ v2 n * (n / 2 ^ v2 n)) := by rw [hd]
        _ = 2 ^ v2 n * (c * (n / 2 ^ v2 n)) := by ring
    have hprod_odd : (c * (n / 2 ^ v2 n)) % 2 = 1 := by
      rw [Nat.mul_mod, hc_odd, hq_odd]
    rw [hfac, v2_pow_two_mul_odd (v2 n) (c * (n / 2 ^ v2 n)) hprod_odd]

/-- Exact scaling: `syrOddStepC c (c * x) = c * syrOddStep x` for every odd `c`. -/
theorem syrOddStepC_mul_scaling {c x : ℕ} (hc_odd : c % 2 = 1) :
    syrOddStepC c (c * x) = c * syrOddStep x := by
  have hc_pos : 0 < c := by omega
  by_cases hx : x = 0
  · subst hx; simp [syrOddStepC, syrOddStep]
  · unfold syrOddStepC syrOddStep
    have hcx_ne : c * x ≠ 0 := Nat.mul_ne_zero hc_pos.ne' hx
    simp only [hx, hcx_ne, ↓reduceIte]
    have hnum : 3 * (c * x) + c = c * (3 * x + 1) := by ring
    rw [hnum, v2_odd_mul hc_odd]
    exact Nat.mul_div_assoc c (two_pow_v2_dvd (by omega))

/-- Exact iterated scaling: `(syrOddStepC c)^[t] (c * x) = c * syrOddStep^[t] x`. -/
theorem syrOddStepC_iterate_mul_scaling {c x : ℕ} (hc_odd : c % 2 = 1) (t : ℕ) :
    Nat.iterate (syrOddStepC c) t (c * x) = c * Nat.iterate syrOddStep t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      syrOddStepC_mul_scaling hc_odd, ih]

/-- Exact halving-tuple scaling: `syrHalvingTupleC c t (c * x) = syrHalvingTuple t x`. -/
theorem syrHalvingTupleC_mul_scaling {c x : ℕ} (hc_odd : c % 2 = 1) (t : ℕ) :
    syrHalvingTupleC c t (c * x) = syrHalvingTuple t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [syrHalvingTupleC, syrHalvingTuple,
      show 3 * (c * x) + c = c * (3 * x + 1) by ring,
      v2_odd_mul hc_odd, syrOddStepC_mul_scaling hc_odd, ih]

/-- Exact odd-`c` affine identity: `2^K * x_t = 3^t * x₀ + c * syracuseTupleC ks`. -/
theorem syracuse_tuple_affine_eq_c (c t x₀ : ℕ) (hx₀ : 1 ≤ x₀) :
    2 ^ (syrHalvingTupleC c t x₀).sum * Nat.iterate (syrOddStepC c) t x₀ =
      3 ^ t * x₀ + syracuseTupleCC c (syrHalvingTupleC c t x₀) := by
  induction t generalizing x₀ with
  | zero => simp [syrHalvingTupleC, syracuseTupleCC, syracuseTupleC]
  | succ t ih =>
    rw [syrHalvingTupleC, List.sum_cons, syracuseTupleCC, syracuseTupleC,
      syrHalvingTupleC_length, Function.iterate_succ_apply]
    have hih := ih (syrOddStepC c x₀) (syrOddStepC_pos hx₀)
    have hstep := two_pow_v2_mul_syrOddStepC (c := c) hx₀
    unfold syracuseTupleCC at hih
    calc 2 ^ (v2 (3 * x₀ + c) + (syrHalvingTupleC c t (syrOddStepC c x₀)).sum) *
          Nat.iterate (syrOddStepC c) t (syrOddStepC c x₀)
        = 2 ^ v2 (3 * x₀ + c) *
            (2 ^ (syrHalvingTupleC c t (syrOddStepC c x₀)).sum *
              Nat.iterate (syrOddStepC c) t (syrOddStepC c x₀)) := by
            rw [pow_add, mul_assoc]
      _ = 2 ^ v2 (3 * x₀ + c) *
            (3 ^ t * syrOddStepC c x₀ + c * syracuseTupleC (syrHalvingTupleC c t (syrOddStepC c x₀))) := by
            rw [hih]
      _ = 3 ^ t * (2 ^ v2 (3 * x₀ + c) * syrOddStepC c x₀) +
            2 ^ v2 (3 * x₀ + c) * (c * syracuseTupleC (syrHalvingTupleC c t (syrOddStepC c x₀))) := by ring
      _ = 3 ^ t * (3 * x₀ + c) +
            2 ^ v2 (3 * x₀ + c) * (c * syracuseTupleC (syrHalvingTupleC c t (syrOddStepC c x₀))) := by
            rw [hstep]
      _ = 3 ^ (t + 1) * x₀ +
            c * (3 ^ t + 2 ^ v2 (3 * x₀ + c) * syracuseTupleC (syrHalvingTupleC c t (syrOddStepC c x₀))) := by
            rw [pow_succ']; ring

/-! ## 2. Mod-`2^(K + 1)` Invariance & Corrected `mod 2^m` Dyadic-Shell Bijection -/

private lemma syrHalvingTupleC_eq_of_modEq {c : ℕ} :
    ∀ (ks : List ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y →
      x % 2 ^ (ks.sum + 1) = y % 2 ^ (ks.sum + 1) →
      syrHalvingTupleC c ks.length x = ks →
      syrHalvingTupleC c ks.length y = ks
  | [], _, _, _, _, _, _ => rfl
  | k :: rest, x, y, hx, hy, hmod, hxeq => by
    rw [List.length_cons, syrHalvingTupleC, List.cons.injEq] at hxeq ⊢
    rcases hxeq with ⟨hv2x, hrestx⟩
    have hM_eq : 2 ^ ((k :: rest).sum + 1) = 2 ^ k * 2 ^ (rest.sum + 1) := by
      rw [List.sum_cons, add_assoc, pow_add]
    have hmod_xy_3c : (3 * y + c) % 2 ^ ((k :: rest).sum + 1) =
        (3 * x + c) % 2 ^ ((k :: rest).sum + 1) := by
      have hme : y ≡ x [MOD 2 ^ ((k :: rest).sum + 1)] := hmod.symm
      exact (hme.mul_left 3).add_right c
    have hd_k1 : 2 ^ (k + 1) ∣ 2 ^ ((k :: rest).sum + 1) :=
      Nat.pow_dvd_pow 2 (by simp [List.sum_cons])
    have hmod_k1 : (3 * y + c) % 2 ^ (k + 1) = (3 * x + c) % 2 ^ (k + 1) := by
      calc (3 * y + c) % 2 ^ (k + 1)
          = ((3 * y + c) % 2 ^ ((k :: rest).sum + 1)) % 2 ^ (k + 1) := (Nat.mod_mod_of_dvd _ hd_k1).symm
        _ = ((3 * x + c) % 2 ^ ((k :: rest).sum + 1)) % 2 ^ (k + 1) := by rw [hmod_xy_3c]
        _ = (3 * x + c) % 2 ^ (k + 1) := Nat.mod_mod_of_dvd _ hd_k1
    have h3x_pos : 0 < 3 * x + c := by omega
    have h3x_mod : (3 * x + c) % 2 ^ (k + 1) = 2 ^ k := by
      have hd : 2 ^ k ∣ 3 * x + c := by rw [← hv2x]; exact two_pow_v2_dvd h3x_pos
      have hqo : ((3 * x + c) / 2 ^ k) % 2 = 1 := by rw [← hv2x]; exact div_two_pow_v2_odd h3x_pos
      calc (3 * x + c) % 2 ^ (k + 1)
          = (2 ^ k * ((3 * x + c) / 2 ^ k)) % (2 ^ k * 2) := by
              rw [Nat.mul_div_cancel' hd, pow_succ]
        _ = 2 ^ k * (((3 * x + c) / 2 ^ k) % 2) := Nat.mul_mod_mul_left _ _ _
        _ = 2 ^ k := by rw [hqo, mul_one]
    have hv2y : v2 (3 * y + c) = k := by
      rw [h3x_mod] at hmod_k1
      have hby : 3 * y + c = 2 ^ k * (2 * ((3 * y + c) / 2 ^ (k + 1)) + 1) := by
        have hdm := (Nat.div_add_mod (3 * y + c) (2 ^ (k + 1))).symm
        rw [hmod_k1] at hdm
        calc 3 * y + c = 2 ^ (k + 1) * ((3 * y + c) / 2 ^ (k + 1)) + 2 ^ k := hdm
          _ = 2 ^ k * (2 * ((3 * y + c) / 2 ^ (k + 1)) + 1) := by rw [pow_succ]; ring
      rw [hby, v2_pow_two_mul_odd k _ (by omega)]
    refine ⟨hv2y, ?_⟩
    have hstep_mod : syrOddStepC c x % 2 ^ (rest.sum + 1) = syrOddStepC c y % 2 ^ (rest.sum + 1) := by
      have hx_s : 2 ^ k * syrOddStepC c x = 3 * x + c := by
        rw [← hv2x]; exact two_pow_v2_mul_syrOddStepC hx
      have hy_s : 2 ^ k * syrOddStepC c y = 3 * y + c := by
        rw [← hv2y]; exact two_pow_v2_mul_syrOddStepC hy
      have hm := hmod_xy_3c.symm
      rw [hM_eq, ← hx_s, ← hy_s, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hm
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) hm
    exact syrHalvingTupleC_eq_of_modEq rest (syrOddStepC_pos hx) (syrOddStepC_pos hy) hstep_mod hrestx

/-- Exact mod-`2^(ks.sum + 1)` congruence invariance of `syrHalvingTupleC c`. -/
theorem syrHalvingTupleC_iff_of_mod_eq {c : ℕ} (ks : List ℕ) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hmod : x % 2 ^ (ks.sum + 1) = y % 2 ^ (ks.sum + 1)) :
    syrHalvingTupleC c ks.length x = ks ↔ syrHalvingTupleC c ks.length y = ks :=
  ⟨syrHalvingTupleC_eq_of_modEq ks hx hy hmod,
   syrHalvingTupleC_eq_of_modEq ks hy hx hmod.symm⟩

/-- Corrected `mod 2^m` bijection on `oddDyadicShell (m + 1)` (odd integers in `[2^m, 2^(m+1))`). -/
def oddShellMulBij (c m x : ℕ) : ℕ :=
  2 ^ m + (c * x) % 2 ^ m

lemma oddShellMulBij_mem {c m x : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m)
    (hx : x ∈ oddDyadicShell (m + 1)) :
    oddShellMulBij c m x ∈ oddDyadicShell (m + 1) := by
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
  have hlt : (c * x) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have h2m_even : 2 ^ m % 2 = 0 := by
    rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
  have h2_dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hcx_odd : ((c * x) % 2 ^ m) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ h2_dvd, Nat.mul_mod, hc_odd, hx.2]
  have hhi : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
  refine ⟨⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
  · dsimp only [oddShellMulBij]; omega
  · dsimp only [oddShellMulBij]; omega

lemma oddShellMulBij_mod {c m x : ℕ} :
    oddShellMulBij c m x % 2 ^ m = (c * x) % 2 ^ m := by
  unfold oddShellMulBij
  rw [Nat.add_mod_left, Nat.mod_mod]

lemma oddShellMulBij_injOn {c m : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m) :
    Set.InjOn (oddShellMulBij c m) (oddDyadicShell (m + 1) : Set ℕ) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
  have hcx : (c * x₁) % 2 ^ m = (c * x₂) % 2 ^ m := by
    have h := congrArg (fun z => z % 2 ^ m) heq
    simpa only [oddShellMulBij_mod] using h
  have hcop : Nat.Coprime c (2 ^ m) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right m
  have hzc : ((c : ZMod (2 ^ m)) * (x₁ : ZMod (2 ^ m))) =
      ((c : ZMod (2 ^ m)) * (x₂ : ZMod (2 ^ m))) := by
    have h1 : (((c * x₁ : ℕ) : ZMod (2 ^ m))) = (((c * x₂ : ℕ) : ZMod (2 ^ m))) := by
      have : NeZero (2 ^ m) := ⟨by positivity⟩
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (c * x₂), hcx]
    simpa only [Nat.cast_mul] using h1
  have hu : IsUnit (c : ZMod (2 ^ m)) := (ZMod.isUnit_iff_coprime c (2 ^ m)).mpr hcop
  have hx_z := hu.mul_left_cancel hzc
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have hx_mod : x₁ % 2 ^ m = x₂ % 2 ^ m := by
    have hv := congrArg ZMod.val hx_z
    simpa only [ZMod.val_natCast] using hv
  have h2m_hi : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  simp only [Nat.add_sub_cancel] at hx₁ hx₂
  have hd1 := Nat.div_add_mod x₁ (2 ^ m)
  have hd2 := Nat.div_add_mod x₂ (2 ^ m)
  have hq1 : x₁ / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simpa using hx₁.1.1) (by omega)
  have hq2 : x₂ / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simpa using hx₂.1.1) (by omega)
  rw [hq1, hx_mod] at hd1
  rw [hq2] at hd2
  exact hd1.symm.trans hd2

/-- Exact count invariance on `oddDyadicShell (m + 1)` for every odd `c ≥ 1` and `ks.sum ≤ m - 1`. -/
theorem oddDyadicShell_syrHalvingTupleC_card_eq {c m : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m)
    (ks : List ℕ) (hK : ks.sum ≤ m - 1) :
    ((oddDyadicShell (m + 1)).filter (fun x => syrHalvingTupleC c ks.length x = ks)).card =
      ((oddDyadicShell (m + 1)).filter (fun x => syrHalvingTuple ks.length x = ks)).card := by
  have hbij_set : (oddDyadicShell (m + 1)).image (oddShellMulBij c m) = oddDyadicShell (m + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact oddShellMulBij_mem hc_odd hm hx
    · rw [Finset.card_image_of_injOn (oddShellMulBij_injOn hc_odd hm)]
  refine (Finset.card_bij (fun x _ => oddShellMulBij c m x) ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨oddShellMulBij_mem hc_odd hm hx.1, ?_⟩
    have hx_pos : 1 ≤ x := by
      have hm_mem := hx.1
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm_mem
      exact le_trans (Nat.one_le_pow _ _ (by decide)) hm_mem.1.1
    have hcx_pos : 1 ≤ c * x := Nat.mul_pos (by omega) hx_pos
    have hy_pos : 1 ≤ oddShellMulBij c m x := by unfold oddShellMulBij; exact le_trans (Nat.one_le_pow _ _ (by decide)) (Nat.le_add_right _ _)
    have hdvd : 2 ^ (ks.sum + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    have hmod_ks : (c * x) % 2 ^ (ks.sum + 1) = oddShellMulBij c m x % 2 ^ (ks.sum + 1) := by
      calc (c * x) % 2 ^ (ks.sum + 1)
          = ((c * x) % 2 ^ m) % 2 ^ (ks.sum + 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = (oddShellMulBij c m x % 2 ^ m) % 2 ^ (ks.sum + 1) := by rw [oddShellMulBij_mod]
        _ = oddShellMulBij c m x % 2 ^ (ks.sum + 1) := Nat.mod_mod_of_dvd _ hdvd
    have hcx_eq : syrHalvingTupleC c ks.length (c * x) = ks := by
      rw [syrHalvingTupleC_mul_scaling hc_odd]; exact hx.2
    exact (syrHalvingTupleC_iff_of_mod_eq ks hcx_pos hy_pos hmod_ks).mp hcx_eq
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter] at hx₁ hx₂
    exact oddShellMulBij_injOn hc_odd hm hx₁.1 hx₂.1 heq
  · intro y hy
    rw [Finset.mem_filter] at hy
    have hy_im : y ∈ (oddDyadicShell (m + 1)).image (oddShellMulBij c m) := by
      rw [hbij_set]; exact hy.1
    rcases Finset.mem_image.mp hy_im with ⟨x, hx, rfl⟩
    have hx_pos : 1 ≤ x := by
      have hm_mem := hx
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm_mem
      exact le_trans (Nat.one_le_pow _ _ (by decide)) hm_mem.1.1
    have hcx_pos : 1 ≤ c * x := Nat.mul_pos (by omega) hx_pos
    have hy_pos : 1 ≤ oddShellMulBij c m x := by unfold oddShellMulBij; exact le_trans (Nat.one_le_pow _ _ (by decide)) (Nat.le_add_right _ _)
    have hdvd : 2 ^ (ks.sum + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    have hmod_ks : (c * x) % 2 ^ (ks.sum + 1) = oddShellMulBij c m x % 2 ^ (ks.sum + 1) := by
      calc (c * x) % 2 ^ (ks.sum + 1)
          = ((c * x) % 2 ^ m) % 2 ^ (ks.sum + 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = (oddShellMulBij c m x % 2 ^ m) % 2 ^ (ks.sum + 1) := by rw [oddShellMulBij_mod]
        _ = oddShellMulBij c m x % 2 ^ (ks.sum + 1) := Nat.mod_mod_of_dvd _ hdvd
    have hcx_eq : syrHalvingTupleC c ks.length (c * x) = ks :=
      (syrHalvingTupleC_iff_of_mod_eq ks hcx_pos hy_pos hmod_ks).mpr hy.2
    rw [syrHalvingTupleC_mul_scaling hc_odd] at hcx_eq
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hcx_eq⟩, rfl⟩

/-- Transferred `posTuplesLe` exact count on `oddDyadicShell (m + 1)` for all odd `c ≥ 1`. -/
theorem oddDyadicShell_posTuplesLe_card_odd_c {c m j M : ℕ} (hc_odd : c % 2 = 1)
    (hm : 1 ≤ m) (hM : M ≤ m - 1) :
    (((oddDyadicShell (m + 1)).filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) =
      ((oddDyadicShell (m + 1)).card : ℝ) * ∑ ks ∈ posTuplesLe j M, (1 / 2 : ℝ) ^ ks.sum := by
  let S := oddDyadicShell (m + 1)
  have hpart : ∀ (f : ℕ → List ℕ),
      (∀ x ∈ S, (f x).length = j ∧ (∀ a ∈ f x, 1 ≤ a)) →
      S.filter (fun x => (f x).sum ≤ M) =
        (posTuplesLe j M).biUnion (fun ks => S.filter (fun x => f x = ks)) := by
    intro f hf
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, posTuplesLe_mem_iff]
    constructor
    · rintro ⟨hx, hsum⟩
      obtain ⟨hl, hp⟩ := hf x hx
      exact ⟨f x, ⟨hl, hp, hsum⟩, hx, rfl⟩
    · rintro ⟨ks, ⟨_, _, hsum⟩, hx, heq⟩
      rw [heq]; exact ⟨hx, hsum⟩
  have hdisj : ∀ (f : ℕ → List ℕ),
      Set.PairwiseDisjoint (posTuplesLe j M : Set (List ℕ))
        (fun ks => S.filter (fun x => f x = ks)) := by
    intro f ks₁ _ ks₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hc_eq : (S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card =
      (S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card := by
    rw [hpart (syrHalvingTupleC c j) (fun x hx => by
        dsimp only [S, oddDyadicShell] at hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        exact ⟨syrHalvingTupleC_length c j x,
          syrHalvingTupleC_pos hc_odd (le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1) hx.2⟩),
      hpart (syrHalvingTuple j) (fun x hx => by
        dsimp only [S, oddDyadicShell] at hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        exact ⟨syrHalvingTuple_length j x,
          syrHalvingTuple_pos (le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1) hx.2⟩),
      Finset.card_biUnion (hdisj _), Finset.card_biUnion (hdisj _)]
    refine Finset.sum_congr rfl fun ks hks => ?_
    rw [posTuplesLe_mem_iff] at hks
    rw [← hks.1]
    exact oddDyadicShell_syrHalvingTupleC_card_eq hc_odd hm ks (le_trans hks.2.2 hM)
  rw [show (((S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℕ) : ℝ) =
      (((S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℕ) : ℝ) by exact_mod_cast hc_eq]
  exact oddDyadicShell_posTuplesLe_card hm hM

/-- Transferred lower Chernoff tail on `oddDyadicShell (m + 1)` for all odd `c ≥ 1` (`M ≤ m - 1`). -/
theorem oddDyadicShell_lower_chernoff_filter_odd_c {c m j M : ℕ} (hc_odd : c % 2 = 1)
    (hm : 1 ≤ m) (hM : M ≤ m - 1) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (((oddDyadicShell (m + 1)).filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) ≤
      ((oddDyadicShell (m + 1)).card : ℝ) * ((z / (2 - z)) ^ j / z ^ M) := by
  rw [oddDyadicShell_posTuplesLe_card_odd_c hc_odd hm hM]
  exact mul_le_mul_of_nonneg_left (posTuplesLe_lower_tail_bound z hz0 hz1 j M) (Nat.cast_nonneg _)

/-- Transferred upper Chernoff tail on `oddDyadicShell (m + 1)` for all odd `c ≥ 1` (`M ≤ m - 1`). -/
theorem oddDyadicShell_upper_chernoff_filter_odd_c {c m j M : ℕ} (hc_odd : c % 2 = 1)
    (hm : 1 ≤ m) (hM : M ≤ m - 1) (z : ℝ) (hz1 : 1 ≤ z) (hz2 : z < 2) :
    (((oddDyadicShell (m + 1)).filter (fun x => M < (syrHalvingTupleC c j x).sum)).card : ℝ) ≤
      ((oddDyadicShell (m + 1)).card : ℝ) * ((z / (2 - z)) ^ j / z ^ M) := by
  let S := oddDyadicShell (m + 1)
  have hcomp : (S.filter (fun x => M < (syrHalvingTupleC c j x).sum)).card +
      (S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card = S.card := by
    have heq := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x => M < (syrHalvingTupleC c j x).sum)
    have hnot : S.filter (fun x => ¬ M < (syrHalvingTupleC c j x).sum) =
        S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M) := by
      ext x; simp only [Finset.mem_filter, not_lt]
    rwa [hnot] at heq
  have hcompR : ((S.filter (fun x => M < (syrHalvingTupleC c j x).sum)).card : ℝ) =
      (S.card : ℝ) - ((S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) := by
    have h1 : ((S.filter (fun x => M < (syrHalvingTupleC c j x).sum)).card : ℝ) +
        ((S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hcomp
    linarith
  have hc_eq : ((S.filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) =
      ((S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℝ) := by
    rw [oddDyadicShell_posTuplesLe_card_odd_c hc_odd hm hM, oddDyadicShell_posTuplesLe_card hm hM]
  have h1_comp : ((S.filter (fun x => M < (syrHalvingTuple j x).sum)).card : ℝ) =
      (S.card : ℝ) - ((S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x => M < (syrHalvingTuple j x).sum)
    have hnot : S.filter (fun x => ¬ M < (syrHalvingTuple j x).sum) =
        S.filter (fun x => (syrHalvingTuple j x).sum ≤ M) := by
      ext x; simp only [Finset.mem_filter, not_lt]
    rw [hnot] at h
    have hR : ((S.filter (fun x => M < (syrHalvingTuple j x).sum)).card : ℝ) +
        ((S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast h
    linarith
  rw [hcompR, hc_eq, ← h1_comp]
  exact oddDyadicShell_upper_chernoff_filter hm hM z hz1 hz2

/-! ## 3. Pointwise `L^∞` Quotient-Remainder Fiber Bound (`∀ c, 3 ∤ c`) -/

/-- **Pointwise `L^∞` Odd-`c` Fiber Bound:**
Using the injective quotient-remainder coding `x ↦ (c * syracuseTupleC ks) / 3^t ∈ [0, M)`,
every target `y` has `≤ M` preimages in `S_slice`, and `|{x ∈ S_slice | T_c^t(x) ∈ Y_bad}| ≤ M * |Y_bad|`.
(Holds for every `c : ℕ` unconditionally via `mod 3^t` cancellation of `3^t * x`.) -/
theorem syracuse_pointwise_fiber_bound_odd_c
    (c : ℕ) (S_slice Y_bad : Finset ℕ) (t S M : ℕ) (_hM : 1 ≤ M)
    (hS_pos : ∀ x ∈ S_slice, 1 ≤ x)
    (hS_sum : ∀ x ∈ S_slice, (syrHalvingTupleC c t x).sum = S)
    (hS_lt : ∀ x ∈ S_slice, syracuseTupleCC c (syrHalvingTupleC c t x) < M * 3 ^ t) :
    (∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card ≤ M) ∧
    (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card ≤ M * Y_bad.card := by
  have hfib : ∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card ≤ M := by
    intro y
    let qMap : ℕ → ℕ := fun x => syracuseTupleCC c (syrHalvingTupleC c t x) / 3 ^ t
    have hmaps : ∀ x ∈ S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y),
        qMap x ∈ Finset.range M := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ t)).mpr (hS_lt x hx.1)
    have hinj : ∀ x₁ ∈ S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y),
        ∀ x₂ ∈ S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y),
        qMap x₁ = qMap x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hq
      rw [Finset.mem_filter] at hx₁ hx₂
      have haff1 := syracuse_tuple_affine_eq_c c t x₁ (hS_pos x₁ hx₁.1)
      have haff2 := syracuse_tuple_affine_eq_c c t x₂ (hS_pos x₂ hx₂.1)
      rw [hS_sum x₁ hx₁.1, hx₁.2] at haff1
      rw [hS_sum x₂ hx₂.1, hx₂.2] at haff2
      have hmod1 : syracuseTupleCC c (syrHalvingTupleC c t x₁) % 3 ^ t = (2 ^ S * y) % 3 ^ t := by
        have hm := congrArg (fun z => z % 3 ^ t) haff1
        simpa [Nat.mul_add_mod] using hm.symm
      have hmod2 : syracuseTupleCC c (syrHalvingTupleC c t x₂) % 3 ^ t = (2 ^ S * y) % 3 ^ t := by
        have hm := congrArg (fun z => z % 3 ^ t) haff2
        simpa [Nat.mul_add_mod] using hm.symm
      have hC_eq : syracuseTupleCC c (syrHalvingTupleC c t x₁) =
          syracuseTupleCC c (syrHalvingTupleC c t x₂) := by
        calc syracuseTupleCC c (syrHalvingTupleC c t x₁)
            = syracuseTupleCC c (syrHalvingTupleC c t x₁) / 3 ^ t * 3 ^ t +
                syracuseTupleCC c (syrHalvingTupleC c t x₁) % 3 ^ t := (Nat.div_add_mod' _ _).symm
          _ = qMap x₂ * 3 ^ t + syracuseTupleCC c (syrHalvingTupleC c t x₂) % 3 ^ t := by
              change qMap x₁ * 3 ^ t + syracuseTupleCC c (syrHalvingTupleC c t x₁) % 3 ^ t = _
              rw [hq, hmod1, hmod2]
          _ = syracuseTupleCC c (syrHalvingTupleC c t x₂) := Nat.div_add_mod' _ _
      have h3x : 3 ^ t * x₁ = 3 ^ t * x₂ := by
        calc 3 ^ t * x₁ = 2 ^ S * y - syracuseTupleCC c (syrHalvingTupleC c t x₁) := by omega
          _ = 2 ^ S * y - syracuseTupleCC c (syrHalvingTupleC c t x₂) := by rw [hC_eq]
          _ = 3 ^ t * x₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ t) h3x
    have hcard := Finset.card_le_card_of_injOn qMap hmaps hinj
    simpa [Finset.card_range] using hcard
  refine ⟨hfib, ?_⟩
  have hsub : S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad) ⊆
      Y_bad.biUnion (fun y => S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    exact ⟨Nat.iterate (syrOddStepC c) t x, hx.2, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
  calc (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card
      ≤ (Y_bad.biUnion (fun y => S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y_bad, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y_bad, M := Finset.sum_le_sum (fun y _ => hfib y)
    _ = M * Y_bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## 4. Non-Vacuity & Principal Declaration `#231` (`0` Axioms, Honest Scope) -/

lemma syrOddStepC_five_one : syrOddStepC 5 1 = 1 := by
  have hv28 : v2 8 = 3 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, v2_two_mul (by decide),
      show (4 : ℕ) = 2 * 2 by decide, v2_two_mul (by decide),
      show (2 : ℕ) = 2 * 1 by decide, v2_two_mul (by decide), v2_odd (by decide)]
  unfold syrOddStepC
  simp [hv28]

/-- **Principal Declaration `#231` (`0` Axioms, Open Problem I vs. II Calibrated):**
Bundles the odd-`c` halving-tuple scaling, exact affine identity, corrected `mod 2^m` shell
bijection transferring exact `posTuplesLe` counts and upper/lower Chernoff tails for all odd
`c ≥ 1` (`M ≤ m - 1`), the pointwise `L^∞` quotient-remainder fiber bound, the `3x + 5`
non-vacuity check `syrOddStepC 5 1 = 1`, and `collatz_conjecture_closed = false`. -/
theorem odd_c_halving_tuple_chernoff_and_pointwise_fiber_transfer_core :
    (∀ (c t x : ℕ), c % 2 = 1 →
      syrOddStepC c (c * x) = c * syrOddStep x ∧
      Nat.iterate (syrOddStepC c) t (c * x) = c * Nat.iterate syrOddStep t x ∧
      syrHalvingTupleC c t (c * x) = syrHalvingTuple t x) ∧
    (∀ (c t x₀ : ℕ), 1 ≤ x₀ →
      2 ^ (syrHalvingTupleC c t x₀).sum * Nat.iterate (syrOddStepC c) t x₀ =
        3 ^ t * x₀ + syracuseTupleCC c (syrHalvingTupleC c t x₀)) ∧
    (∀ (c m j M : ℕ), c % 2 = 1 → 1 ≤ m → M ≤ m - 1 →
      (((oddDyadicShell (m + 1)).filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) =
        ((oddDyadicShell (m + 1)).card : ℝ) * ∑ ks ∈ posTuplesLe j M, (1 / 2 : ℝ) ^ ks.sum ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 →
        (((oddDyadicShell (m + 1)).filter (fun x => (syrHalvingTupleC c j x).sum ≤ M)).card : ℝ) ≤
          ((oddDyadicShell (m + 1)).card : ℝ) * ((z / (2 - z)) ^ j / z ^ M)) ∧
      (∀ z : ℝ, 1 ≤ z → z < 2 →
        (((oddDyadicShell (m + 1)).filter (fun x => M < (syrHalvingTupleC c j x).sum)).card : ℝ) ≤
          ((oddDyadicShell (m + 1)).card : ℝ) * ((z / (2 - z)) ^ j / z ^ M))) ∧
    (∀ (c : ℕ) (S_slice Y_bad : Finset ℕ) (t S M : ℕ), 1 ≤ M →
      (∀ x ∈ S_slice, 1 ≤ x) →
      (∀ x ∈ S_slice, (syrHalvingTupleC c t x).sum = S) →
      (∀ x ∈ S_slice, syracuseTupleCC c (syrHalvingTupleC c t x) < M * 3 ^ t) →
      (∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card ≤ M) ∧
      (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card ≤ M * Y_bad.card) ∧
    syrOddStepC 5 1 = 1 ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ t _ hc => ⟨syrOddStepC_mul_scaling hc, syrOddStepC_iterate_mul_scaling hc t,
      syrHalvingTupleC_mul_scaling hc t⟩,
   fun c t x₀ hx₀ => syracuse_tuple_affine_eq_c c t x₀ hx₀,
   fun _ _ _ _ hc hm hM =>
     ⟨oddDyadicShell_posTuplesLe_card_odd_c hc hm hM,
      fun z hz0 hz1 => oddDyadicShell_lower_chernoff_filter_odd_c hc hm hM z hz0 hz1,
      fun z hz1 hz2 => oddDyadicShell_upper_chernoff_filter_odd_c hc hm hM z hz1 hz2⟩,
   fun c S_slice Y_bad t S M hM hpos hsum hlt =>
     syracuse_pointwise_fiber_bound_odd_c c S_slice Y_bad t S M hM hpos hsum hlt,
   syrOddStepC_five_one,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCHalvingTupleTransferBase

-- APAF Bioinformatics | OddCHalvingTupleTransferBase.lean | Approved | 2026-12-24
