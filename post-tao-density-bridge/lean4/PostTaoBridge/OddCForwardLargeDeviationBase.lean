/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Forward-Orbit `2`-Adic Large-Deviation Base (`PT #312` Base)

Foundational definitions, exact affine identity, `1`-halving cylinder bijection, finite-`N`
tail bounds, and finite binomial Chernoff inequalities for general odd-`p` affine Syracuse maps
`T_{p,c}(x) = (p x + c) / 2^{v_2(p x + c)}`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCForwardLargeDeviationBase

open scoped BigOperators
open Real

/-! ## 1. General Odd-`p` Syracuse Map, Affine Identity & Cylinder Bijection -/

/-- General odd-`p` accelerated Syracuse step `T_{p,c}(x) = (p x + c) / 2^{v_2(p x + c)}`. -/
noncomputable def syrOddStepP (p c x : ℕ) : ℕ :=
  (p * x + c) / 2 ^ padicValNat 2 (p * x + c)

/-- Cumulative `2`-adic valuation sum over `k` odd Syracuse steps. -/
noncomputable def syrValSumP (p c x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => padicValNat 2 (p * x + c) + syrValSumP p c (syrOddStepP p c x) k

/-- Affine additive term in `2^{S_k} T_{p,c}^k(x) = p^k x + syrTupleCP p c x k`. -/
noncomputable def syrTupleCP (p c x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => p * syrTupleCP p c x k + c * 2 ^ syrValSumP p c x k

/-- Vector of the first `k` step valuations along the odd orbit of `x`. -/
noncomputable def valVecP (p c x : ℕ) (k : ℕ) : Fin k → ℕ :=
  fun j => padicValNat 2 (p * (syrOddStepP p c)^[j.val] x + c)

/-- Single-bit halving step matching `T_{p,c}` when compressed to odd iterates. -/
def halveStepP (p c n : ℕ) : ℕ :=
  if n % 2 = 1 then (p * n + c) / 2 else n / 2

/-- Number of odd iterates encountered during the first `s` single-bit halvings. -/
def oddStepsInHalvings (p c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, n => (n % 2) + oddStepsInHalvings p c s (halveStepP p c n)

private lemma mod_two_pow_succ_mod_two (n s : ℕ) : n % 2 ^ (s + 1) % 2 = n % 2 := by
  have hdvd : 2 ∣ 2 ^ (s + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
  exact Nat.mod_mod_of_dvd n hdvd

private lemma odd_mul_add_odd_even {p c x : ℕ} (hp : p % 2 = 1) (hc : c % 2 = 1)
    (hx : x % 2 = 1) : (p * x + c) ≠ 0 ∧ 2 ∣ p * x + c := by
  have hm : (p * x) % 2 = 1 := by rw [Nat.mul_mod, hp, hx]
  exact ⟨by omega, by omega⟩

lemma syrOddStepP_spec {p c x : ℕ} (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    1 ≤ padicValNat 2 (p * x + c) ∧
      2 ^ padicValNat 2 (p * x + c) * syrOddStepP p c x = p * x + c ∧
      syrOddStepP p c x % 2 = 1 := by
  obtain ⟨hne, h2⟩ := odd_mul_add_odd_even hp hc hx
  set v := padicValNat 2 (p * x + c)
  have hv_eq : v = multiplicity 2 (p * x + c) := Nat.padicValNat_def
  have hv1 : 1 ≤ v := by
    rw [hv_eq]
    exact one_le_multiplicity_of_dvd hne h2
  have hdvd : 2 ^ v ∣ p * x + c := by
    rw [hv_eq]; exact pow_multiplicity_dvd 2 (p * x + c)
  have hmul : 2 ^ v * syrOddStepP p c x = p * x + c := Nat.mul_div_cancel' hdvd
  have hndvd : ¬ (2 ^ (v + 1) ∣ p * x + c) := by
    intro h
    have hfin : FiniteMultiplicity 2 (p * x + c) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
    have hle : v + 1 ≤ multiplicity 2 (p * x + c) := hfin.le_multiplicity_of_pow_dvd h
    omega
  have hodd : syrOddStepP p c x % 2 = 1 := by
    by_contra h
    apply hndvd
    rw [← hmul, pow_succ]
    exact Nat.mul_dvd_mul_left (2 ^ v) (by omega : 2 ∣ syrOddStepP p c x)
  exact ⟨hv1, hmul, hodd⟩

lemma syrOddStepP_eq_of_factor {p c x v y : ℕ} (hy : y % 2 = 1) (h : 2 ^ v * y = p * x + c) :
    syrOddStepP p c x = y := by
  unfold syrOddStepP
  have hval : padicValNat 2 (p * x + c) = v := by
    rw [Nat.padicValNat_def, ← h]
    have hfin : FiniteMultiplicity 2 (2 ^ v * y) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos (by positivity) (by omega)⟩
    refine (hfin.multiplicity_eq_iff).mpr ⟨dvd_mul_right _ _, ?_⟩
    intro hdv
    rw [pow_succ] at hdv
    have : 2 ∣ y := (mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ v ≠ 0)).mp hdv
    omega
  rw [hval, ← h, Nat.mul_div_right y (by positivity)]

lemma syrOddStepP_scale_odd {p c x : ℕ} (hp : p % 2 = 1) :
    syrOddStepP p (p * c) (p * x) = p * syrOddStepP p c x := by
  unfold syrOddStepP
  have hlin : p * (p * x) + p * c = p * (p * x + c) := by ring
  rw [hlin]
  by_cases hz : p * x + c = 0
  · simp [hz]
  · have hval : padicValNat 2 (p * (p * x + c)) = padicValNat 2 (p * x + c) := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def]
      have hfin : FiniteMultiplicity 2 (p * (p * x + c)) :=
        Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos (by omega) (by omega)⟩
      have hcop : Nat.Coprime (2 ^ multiplicity 2 (p * (p * x + c))) p :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
      have hfin2 : FiniteMultiplicity 2 (p * x + c) :=
        Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
      have hcop2 : ∀ m, Nat.Coprime (2 ^ m) p :=
        fun m => (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
      refine le_antisymm ?_ ?_
      · exact hfin2.le_multiplicity_of_pow_dvd
          ((hcop2 _).dvd_of_dvd_mul_left (pow_multiplicity_dvd 2 (p * (p * x + c))))
      · exact hfin.le_multiplicity_of_pow_dvd
          (dvd_mul_of_dvd_right (pow_multiplicity_dvd 2 (p * x + c)) p)
    have hdvd : 2 ^ padicValNat 2 (p * x + c) ∣ p * x + c := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (p * x + c)
    rw [hval, Nat.mul_div_assoc p hdvd]

lemma syrOddStepP_iter_odd {p c x k : ℕ} (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    (syrOddStepP p c)^[k] x % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (syrOddStepP_spec hp hc hx).2.2

lemma syrValSumP_succ_right (p c x k : ℕ) :
    syrValSumP p c x (k + 1) =
      syrValSumP p c x k + padicValNat 2 (p * (syrOddStepP p c)^[k] x + c) := by
  induction k generalizing x with
  | zero => simp [syrValSumP]
  | succ k ih =>
      show padicValNat 2 (p * x + c) + syrValSumP p c (syrOddStepP p c x) (k + 1) = _
      rw [ih (syrOddStepP p c x)]
      simp only [syrValSumP, Function.iterate_succ_apply]
      ring

lemma syrValSumP_mono {p c x t k : ℕ} (htk : t ≤ k) :
    syrValSumP p c x t ≤ syrValSumP p c x k := by
  induction htk with
  | refl => exact le_rfl
  | step _ ih => rw [syrValSumP_succ_right]; exact le_trans ih (Nat.le_add_right _ _)

/-- Exact affine identity for general odd-`p` Syracuse iterates. -/
theorem syr_affine_identity_general_p (p c k x : ℕ)
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    2 ^ syrValSumP p c x k * (syrOddStepP p c)^[k] x = p ^ k * x + syrTupleCP p c x k := by
  induction k with
  | zero => simp [syrValSumP, syrTupleCP]
  | succ k ih =>
      have hxk_odd := syrOddStepP_iter_odd (k := k) hp hc hx
      have hstep := (syrOddStepP_spec hp hc hxk_odd).2.1
      rw [syrValSumP_succ_right, syrTupleCP, Function.iterate_succ_apply', pow_add]
      calc 2 ^ syrValSumP p c x k * 2 ^ padicValNat 2 (p * (syrOddStepP p c)^[k] x + c) *
              syrOddStepP p c ((syrOddStepP p c)^[k] x)
          = 2 ^ syrValSumP p c x k * (p * (syrOddStepP p c)^[k] x + c) := by
              rw [mul_assoc, hstep]
        _ = p * (2 ^ syrValSumP p c x k * (syrOddStepP p c)^[k] x) +
              c * 2 ^ syrValSumP p c x k := by ring
        _ = p ^ (k + 1) * x + (p * syrTupleCP p c x k + c * 2 ^ syrValSumP p c x k) := by
              rw [ih]; ring

lemma syrTupleCP_eq_sum (p c x k : ℕ) :
    syrTupleCP p c x k =
      c * ∑ r ∈ Finset.range k, p ^ r * 2 ^ syrValSumP p c x (k - 1 - r) := by
  induction k with
  | zero => simp [syrTupleCP]
  | succ k ih =>
      rw [syrTupleCP, ih, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
      have hcongr : ∑ r ∈ Finset.range k, p ^ (r + 1) * 2 ^ syrValSumP p c x (k - (r + 1)) =
          p * ∑ r ∈ Finset.range k, p ^ r * 2 ^ syrValSumP p c x (k - 1 - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : k - (r + 1) = k - 1 - r := by omega
        rw [hsub]; ring
      rw [hcongr]; ring

lemma syrValSumP_eq_sum_valVec (p c x k : ℕ) :
    syrValSumP p c x k = ∑ j : Fin k, valVecP p c x k j := by
  induction k with
  | zero => simp [syrValSumP]
  | succ k ih => rw [syrValSumP_succ_right, ih, Fin.sum_univ_castSucc]; simp [valVecP]

lemma syrValSumP_sub_eq_sum_suffix (p c x k r : ℕ) :
    syrValSumP p c x k - syrValSumP p c x (k - r) =
      ∑ j : Fin k, if k - r ≤ j.val then valVecP p c x k j else 0 := by
  have hpref : ∀ n m : ℕ, m ≤ n →
      (∑ j : Fin n, if j.val < m then valVecP p c x n j else 0) = syrValSumP p c x m := by
    intro n
    induction n with
    | zero => intro m hm; simp [show m = 0 by omega, syrValSumP]
    | succ n ih =>
        intro m hm
        by_cases hmn : m ≤ n
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, show ¬ (n < m) by omega, ↓reduceIte, add_zero]
          simpa [valVecP] using ih m hmn
        · have : m = n + 1 := by omega
          subst this
          rw [syrValSumP_eq_sum_valVec]
          refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  have hsplit : ∑ j : Fin k, valVecP p c x k j =
      (∑ j : Fin k, if j.val < k - r then valVecP p c x k j else 0) +
      (∑ j : Fin k, if k - r ≤ j.val then valVecP p c x k j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      by_cases hj : j.val < k - r
      · simp [hj, show ¬ (k - r ≤ j.val) by omega]
      · simp [hj, show k - r ≤ j.val by omega]
  rw [syrValSumP_eq_sum_valVec, hsplit, hpref k (k - r) (Nat.sub_le k r)]; omega

private lemma halveStepP_mod_pow (p c s : ℕ) (n : ℕ) :
    halveStepP p c n % 2 ^ s = halveStepP p c (n % 2 ^ (s + 1)) % 2 ^ s := by
  have hmod2 := mod_two_pow_succ_mod_two n s
  unfold halveStepP
  rw [hmod2]
  set r := n % 2 ^ (s + 1)
  set q := n / 2 ^ (s + 1)
  have hdiv : n = 2 ^ (s + 1) * q + r := (Nat.div_add_mod _ _).symm
  by_cases hn : n % 2 = 1
  · simp only [hn, ↓reduceIte]
    have heq : (p * n + c) / 2 = p * q * 2 ^ s + (p * r + c) / 2 := by
      have h1 : p * n + c = 2 * (p * q * 2 ^ s) + (p * r + c) := by rw [hdiv, pow_succ']; ring
      rw [h1, Nat.mul_add_div (by omega)]
    rw [heq]; simp [Nat.add_mod]
  · simp only [hn, ↓reduceIte]
    have heq : n / 2 = q * 2 ^ s + r / 2 := by
      have h1 : n = 2 * (q * 2 ^ s) + r := by rw [hdiv, pow_succ']; ring
      rw [h1, Nat.mul_add_div (by omega)]
    rw [heq]; simp [Nat.add_mod]

lemma oddStepsInHalvings_mod_pow (p c s : ℕ) (n : ℕ) :
    oddStepsInHalvings p c s n = oddStepsInHalvings p c s (n % 2 ^ s) := by
  induction s generalizing n with
  | zero => simp [oddStepsInHalvings]
  | succ s ih =>
      simp only [oddStepsInHalvings, mod_two_pow_succ_mod_two]
      rw [ih (halveStepP p c n), ih (halveStepP p c (n % 2 ^ (s + 1))),
        halveStepP_mod_pow p c s n]

private lemma odd_affine_mod_two_pow_card {p a s : ℕ} (hp : p % 2 = 1) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.range (2 ^ s)).filter (fun q => P ((p * q + a) % 2 ^ s))).card =
      ((Finset.range (2 ^ s)).filter P).card := by
  have hcop : Nat.Coprime p (2 ^ s) :=
    Nat.Coprime.pow_right s (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hbij : Function.Bijective (fun q : ZMod (2 ^ s) => (p : ZMod (2 ^ s)) * q + a) := by
    have hu : IsUnit (p : ZMod (2 ^ s)) := (ZMod.isUnit_iff_coprime p (2 ^ s)).mpr hcop
    refine ⟨fun x y hxy => hu.mul_left_cancel (add_right_cancel hxy), fun y => ?_⟩
    obtain ⟨u, hu_eq⟩ := hu
    exact ⟨(u⁻¹ : (ZMod (2 ^ s))ˣ) * (y - a), by rw [← hu_eq]; simp⟩
  let f : ℕ → ℕ := fun q => (p * q + a) % 2 ^ s
  have hM : 0 < 2 ^ s := by positivity
  have hcast : ∀ q : ℕ, ((f q : ℕ) : ZMod (2 ^ s)) = (p : ZMod (2 ^ s)) * q + a := fun q => by
    simp [f, ZMod.natCast_mod]
  refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; exact ⟨Nat.mod_lt _ hM, hq.2⟩
  · intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hq1 hq2
    have hzeq : (q1 : ZMod (2 ^ s)) = q2 := by
      apply hbij.1; dsimp only; rw [← hcast q1, ← hcast q2, heq]
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hq1.1, Nat.mod_eq_of_lt hq2.1] using congrArg ZMod.val hzeq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨qz, hqz⟩ := hbij.2 (r : ZMod (2 ^ s))
    dsimp only at hqz
    have hfr : f qz.val = r := by
      have hzeq : ((f qz.val : ℕ) : ZMod (2 ^ s)) = r := by rw [hcast, ZMod.natCast_zmod_val, hqz]
      have hval := congrArg ZMod.val hzeq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hM),
        Nat.mod_eq_of_lt hr.1] at hval
      exact hval
    have hPr : P (f qz.val) := hfr.symm ▸ hr.2
    exact ⟨qz.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt qz), hPr⟩, hfr⟩

private lemma halveStepP_odd_eq (p c q : ℕ) :
    halveStepP p c (2 * q + 1) = p * q + (p + c) / 2 := by
  unfold halveStepP
  simp only [show (2 * q + 1) % 2 = 1 by omega, ↓reduceIte]
  rw [show p * (2 * q + 1) + c = 2 * (p * q) + (p + c) by ring, Nat.mul_add_div (by omega)]

private lemma oddStepsInHalvings_card_eq_choose (p c s j : ℕ) (hp : p % 2 = 1) :
    ((Finset.range (2 ^ s)).filter (fun n => oddStepsInHalvings p c s n = j)).card =
      Nat.choose s j := by
  induction s generalizing j with
  | zero => cases j <;> simp [oddStepsInHalvings]
  | succ s ih =>
      let S := (Finset.range (2 ^ (s + 1))).filter (fun n => oddStepsInHalvings p c (s + 1) n = j)
      have hpart : S.card =
          (S.filter (fun n => n % 2 = 0)).card + (S.filter (fun n => n % 2 = 1)).card := by
        have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun n => n % 2 = 0)
        rw [show S.filter (fun n => ¬ n % 2 = 0) = S.filter (fun n => n % 2 = 1) by
          refine Finset.filter_congr fun n _ => by omega] at h
        exact h.symm
      have heven : (S.filter (fun n => n % 2 = 0)).card = Nat.choose s j := by
        rw [← ih j]
        refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
        · intro n hn; simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
          have hs : oddStepsInHalvings p c (s + 1) n = oddStepsInHalvings p c s (n / 2) := by
            simp [oddStepsInHalvings, halveStepP, hn.2]
          exact ⟨by rw [pow_succ'] at hn; omega, hs.symm.trans hn.1.2⟩
        · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_filter] at hn1 hn2; omega
        · intro q hq; simp only [S, Finset.mem_filter, Finset.mem_range] at hq ⊢
          exact ⟨2 * q, ⟨⟨by rw [pow_succ']; omega, by simpa [oddStepsInHalvings, halveStepP] using hq.2⟩,
            by omega⟩, by omega⟩
      have hodd : (S.filter (fun n => n % 2 = 1)).card =
          match j with | 0 => 0 | j' + 1 => Nat.choose s j' := by
        cases j with
        | zero =>
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_)
            simp only [S, Finset.mem_filter] at hn
            simp only [oddStepsInHalvings, hn.2] at hn; omega
        | succ j' =>
            let a := (p + c) / 2
            have hbi : (S.filter (fun n => n % 2 = 1)).card =
                ((Finset.range (2 ^ s)).filter
                  (fun q => oddStepsInHalvings p c s ((p * q + a) % 2 ^ s) = j')).card := by
              refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
              · intro n hn; simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
                have hst : oddStepsInHalvings p c (s + 1) n =
                    1 + oddStepsInHalvings p c s ((p * (n / 2) + a) % 2 ^ s) := by
                  have heq : n = 2 * (n / 2) + 1 := by omega
                  conv_lhs => rw [heq]
                  rw [oddStepsInHalvings, show (2 * (n / 2) + 1) % 2 = 1 by omega,
                    halveStepP_odd_eq, oddStepsInHalvings_mod_pow p c s]
                exact ⟨by rw [pow_succ'] at hn; omega, by omega⟩
              · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_filter] at hn1 hn2; omega
              · intro q hq; simp only [S, Finset.mem_filter, Finset.mem_range] at hq ⊢
                have hst : oddStepsInHalvings p c (s + 1) (2 * q + 1) =
                    1 + oddStepsInHalvings p c s ((p * q + a) % 2 ^ s) := by
                  rw [oddStepsInHalvings, show (2 * q + 1) % 2 = 1 by omega,
                    halveStepP_odd_eq, oddStepsInHalvings_mod_pow p c s]
                exact ⟨2 * q + 1, ⟨⟨by rw [pow_succ']; omega, by omega⟩, by omega⟩, by omega⟩
            rw [hbi, odd_affine_mod_two_pow_card hp (fun n => oddStepsInHalvings p c s n = j'), ih j']
      rw [hpart, heven, hodd]
      cases j with
      | zero => simp
      | succ j' => simp [Nat.choose_succ_succ, add_comm]

private lemma oddStepsInHalvings_even_pow (p c t r x : ℕ) :
    (r < t → oddStepsInHalvings p c r (2 ^ t * x) = 0) ∧
    (t ≤ r → oddStepsInHalvings p c r (2 ^ t * x) = oddStepsInHalvings p c (r - t) x) := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
      have hev : (2 ^ (t + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc, Nat.mul_mod_right]
      have hhalf : halveStepP p c (2 ^ (t + 1) * x) = 2 ^ t * x := by
        unfold halveStepP
        simp only [hev, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by omega)]
      constructor
      · intro hr; cases r with
        | zero => simp [oddStepsInHalvings]
        | succ r' => rw [oddStepsInHalvings, hev, hhalf, (ih r').1 (by omega), zero_add]
      · intro hr; cases r with
        | zero => omega
        | succ r' =>
            rw [oddStepsInHalvings, hev, hhalf, (ih r').2 (by omega), zero_add, Nat.succ_sub_succ]

lemma le_syrValSumP_iff_oddSteps_le (p c k S0 x : ℕ)
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    S0 ≤ syrValSumP p c x k ↔ oddStepsInHalvings p c S0 x ≤ k := by
  induction k generalizing S0 x with
  | zero =>
      simp only [syrValSumP, Nat.le_zero]
      cases S0 with
      | zero => simp [oddStepsInHalvings]
      | succ s => simp [oddStepsInHalvings, hx]
  | succ k ih =>
      obtain ⟨hv1, hmul, hx1_odd⟩ := syrOddStepP_spec hp hc hx
      set v := padicValNat 2 (p * x + c)
      set x1 := syrOddStepP p c x
      cases S0 with
      | zero => simp [oddStepsInHalvings]
      | succ s =>
          have hhalf : halveStepP p c x = 2 ^ (v - 1) * x1 := by
            unfold halveStepP; simp only [hx, ↓reduceIte, ← hmul]
            have : 2 ^ v * x1 = 2 * (2 ^ (v - 1) * x1) := by
              conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
              ring
            rw [this, Nat.mul_div_right _ (by omega)]
          rw [syrValSumP, oddStepsInHalvings, hx, hhalf]
          by_cases hlt : s < v - 1
          · rw [(oddStepsInHalvings_even_pow p c (v - 1) s x1).1 hlt]; omega
          · rw [(oddStepsInHalvings_even_pow p c (v - 1) s x1).2 (by omega)]
            have h1 : s + 1 ≤ v + syrValSumP p c x1 k ↔ s - (v - 1) ≤ syrValSumP p c x1 k := by omega
            have h2 : 1 + oddStepsInHalvings p c (s - (v - 1)) x1 ≤ k + 1 ↔
                oddStepsInHalvings p c (s - (v - 1)) x1 ≤ k := by omega
            rw [h1, h2]; exact ih (s - (v - 1)) x1 hx1_odd

/-- Exact count of odd residues mod `2^{S_0}` with `S_k^{(p,c)}(x) ≥ S_0`. -/
theorem prefix_stopping_cylinder_count_eq (p c k S0 : ℕ)
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hk : 1 ≤ k) (hS0 : k ≤ S0) :
    ((Finset.range (2 ^ (S0 - 1))).filter (fun i => S0 ≤ syrValSumP p c (2 * i + 1) k)).card =
      ∑ j ∈ Finset.range k, Nat.choose (S0 - 1) j := by
  set s := S0 - 1
  set a := (p + c) / 2
  have hS : S0 = s + 1 := by omega
  have hiff : ∀ i, S0 ≤ syrValSumP p c (2 * i + 1) k ↔
      oddStepsInHalvings p c s ((p * i + a) % 2 ^ s) < k := fun i => by
    rw [le_syrValSumP_iff_oddSteps_le p c k S0 (2 * i + 1) hp hc (by omega), hS,
      oddStepsInHalvings, show (2 * i + 1) % 2 = 1 by omega, halveStepP_odd_eq,
      oddStepsInHalvings_mod_pow p c s]
    show 1 + oddStepsInHalvings p c s ((p * i + a) % 2 ^ s) ≤ k ↔ _
    omega
  have hconv : ((Finset.range (2 ^ s)).filter (fun i => S0 ≤ syrValSumP p c (2 * i + 1) k)).card =
      ((Finset.range (2 ^ s)).filter
        (fun i => oddStepsInHalvings p c s ((p * i + a) % 2 ^ s) < k)).card := by
    congr 1; ext i; simp only [Finset.mem_filter, hiff]
  rw [hconv, odd_affine_mod_two_pow_card hp (fun n => oddStepsInHalvings p c s n < k)]
  have hpart : (Finset.range (2 ^ s)).filter (fun n => oddStepsInHalvings p c s n < k) =
      (Finset.range k).biUnion
        (fun j => (Finset.range (2 ^ s)).filter (fun n => oddStepsInHalvings p c s n = j)) := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hn, hj⟩ => ⟨oddStepsInHalvings p c s n, hj, hn, rfl⟩,
      fun ⟨_, hj, hn, heq⟩ => ⟨hn, heq ▸ hj⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => oddStepsInHalvings_card_eq_choose p c s j hp
  · intro j1 _ j2 _ hne
    exact Finset.disjoint_left.mpr fun n h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma valVecP_injective_mod (p c k x y : ℕ) (hp : p % 2 = 1) (hc : c % 2 = 1)
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hvec : valVecP p c x k = valVecP p c y k) :
    2 ^ (syrValSumP p c x k + 1) ∣ (x : ℤ) - (y : ℤ) := by
  induction k generalizing x y with
  | zero => simp only [syrValSumP, zero_add, pow_one]; omega
  | succ k ih =>
      have hv0 : padicValNat 2 (p * x + c) = padicValNat 2 (p * y + c) := by
        simpa [valVecP] using congrFun hvec ⟨0, Nat.succ_pos k⟩
      set v := padicValNat 2 (p * x + c)
      have hx1 := syrOddStepP_spec hp hc hx
      have hy1 := syrOddStepP_spec hp hc hy
      have htail : valVecP p c (syrOddStepP p c x) k = valVecP p c (syrOddStepP p c y) k := by
        funext j; simpa [valVecP, Function.iterate_succ_apply] using
          congrFun hvec ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have hdvd := ih (syrOddStepP p c x) (syrOddStepP p c y) hx1.2.2 hy1.2.2 htail
      rw [syrValSumP]
      have hmul_dvd : (2 : ℤ) ^ (v + syrValSumP p c (syrOddStepP p c x) k + 1) ∣
          (p : ℤ) * ((x : ℤ) - (y : ℤ)) := by
        have h1 : (2 : ℤ) ^ v * (syrOddStepP p c x : ℤ) = p * x + c := by exact_mod_cast hx1.2.1
        have h2 : (2 : ℤ) ^ v * (syrOddStepP p c y : ℤ) = p * y + c := by
          rw [← hv0] at hy1; exact_mod_cast hy1.2.1
        have hlin : (p : ℤ) * ((x : ℤ) - (y : ℤ)) =
            (2 : ℤ) ^ v * ((syrOddStepP p c x : ℤ) - (syrOddStepP p c y : ℤ)) := by linarith
        rw [hlin, show v + syrValSumP p c (syrOddStepP p c x) k + 1 =
            v + (syrValSumP p c (syrOddStepP p c x) k + 1) by omega, pow_add]
        exact mul_dvd_mul_left _ hdvd
      have hcop : IsCoprime ((2 : ℤ) ^ (v + syrValSumP p c (syrOddStepP p c x) k + 1)) (p : ℤ) := by
        have h2p : Nat.Coprime (2 ^ (v + syrValSumP p c (syrOddStepP p c x) k + 1)) p :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
        exact_mod_cast h2p.isCoprime
      exact hcop.dvd_of_dvd_mul_left hmul_dvd

/-! ## 2. Finite-`N` Tail Bounds & Finite Binomial Chernoff Inequalities -/

private lemma card_odd_mod_class_le {M N r : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card : ℝ) ≤
      (N : ℝ) / (M : ℝ) := by
  let L := (N + 1) / 2
  let Q := (L + M - 1) / M
  have hle_nat : ((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card ≤ Q := by
    have hcard : ((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card ≤
        (Finset.range Q).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x - 1) / 2 / M) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
        have hq : (x - 1) / 2 / M * M ≤ (x - 1) / 2 := Nat.div_mul_le_self _ _
        have hL : L ≤ Q * M := by
          have hd := Nat.div_add_mod (L + M - 1) M
          have hm := Nat.mod_lt (L + M - 1) hM
          have hc : Q * M = M * Q := mul_comm Q M
          change M * Q + (L + M - 1) % M = L + M - 1 at hd
          omega
        have hlt_L : (x - 1) / 2 < L := by omega
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hq (lt_of_lt_of_le hlt_L hL))
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        dsimp only at heq
        have h1 := Nat.div_add_mod ((x1 - 1) / 2) M
        have h2 := Nat.div_add_mod ((x2 - 1) / 2) M
        rw [heq, hx1.2.2, ← hx2.2.2] at h1
        have : (x1 - 1) / 2 = (x2 - 1) / 2 := by linarith
        have hx1p : 1 ≤ x1 := (Finset.mem_Icc.mp hx1.1).1
        have hx2p : 1 ≤ x2 := (Finset.mem_Icc.mp hx2.1).1
        omega
    rwa [Finset.card_range] at hcard
  have hQM : Q * M ≤ N := by
    have h1 : Q * M ≤ L + M - 1 := Nat.div_mul_le_self (L + M - 1) M
    omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM_pos]
  calc (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card : ℝ) * M
      ≤ (Q : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat) hM_pos.le
    _ ≤ (N : ℝ) := by exact_mod_cast hQM

private lemma finite_N_periodic_odd_le {M N : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hM : 1 ≤ M) (h2M : 2 * M ≤ N)
    (hper : ∀ x, x % 2 = 1 → (P x ↔ P (2 * ((x - 1) / 2 % M) + 1))) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ P x)).card : ℝ) ≤
      (N : ℝ) * (((Finset.range M).filter (fun i => P (2 * i + 1))).card : ℝ) / (M : ℝ) := by
  let R := (Finset.range M).filter (fun i => P (2 * i + 1))
  have hsub : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ P x) ⊆
      R.biUnion (fun r => (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range] at hx ⊢
    exact ⟨(x - 1) / 2 % M, ⟨Nat.mod_lt _ hM, (hper x hx.2.1).mp hx.2.2⟩, hx.1, hx.2.1, rfl⟩
  calc (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ P x)).card : ℝ)
      ≤ ∑ r ∈ R, (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R, (N : ℝ) / (M : ℝ) := Finset.sum_le_sum fun _ _ => card_odd_mod_class_le hM h2M
    _ = (N : ℝ) * (R.card : ℝ) / (M : ℝ) := by simp [Finset.sum_const]; ring

private lemma odd_rep_mod_eq {S0 x : ℕ} (hS01 : 1 ≤ S0) (hx : x % 2 = 1) :
    x % 2 ^ S0 = (2 * ((x - 1) / 2 % 2 ^ (S0 - 1)) + 1) % 2 ^ S0 := by
  set M := 2 ^ (S0 - 1)
  have h2eq : 2 ^ S0 = 2 * M := by conv_lhs => rw [show S0 = (S0 - 1) + 1 by omega, pow_succ']
  rw [h2eq]
  have hdiv := Nat.div_add_mod ((x - 1) / 2) M
  have heq : x = (2 * M) * ((x - 1) / 2 / M) + (2 * ((x - 1) / 2 % M) + 1) := by
    have : x = 2 * ((x - 1) / 2) + 1 := by omega
    calc x = 2 * ((x - 1) / 2) + 1 := this
      _ = 2 * (M * ((x - 1) / 2 / M) + (x - 1) / 2 % M) + 1 := by rw [hdiv]
      _ = (2 * M) * ((x - 1) / 2 / M) + (2 * ((x - 1) / 2 % M) + 1) := by ring
  conv_lhs => rw [heq]
  rw [Nat.mul_add_mod]

/-- Finite-`N` upper-tail bound for `S_k^{(p,c)}(x) ≥ S_0` when `2^{S_0} ≤ N`. -/
theorem finite_N_prefix_stopping_upper_tail (p c k S0 N : ℕ)
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hk : 1 ≤ k) (hS0 : k ≤ S0) (hpow : 2 ^ S0 ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x k)).card : ℝ) ≤
      (N : ℝ) * (∑ j ∈ Finset.range k, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) := by
  have hS01 : 1 ≤ S0 := le_trans hk hS0
  set M := 2 ^ (S0 - 1)
  have h2M : 2 * M ≤ N := by
    have : 2 * M = 2 ^ S0 := by conv_rhs => rw [show S0 = (S0 - 1) + 1 by omega, pow_succ']
    omega
  have hper : ∀ x, x % 2 = 1 →
      (S0 ≤ syrValSumP p c x k ↔ S0 ≤ syrValSumP p c (2 * ((x - 1) / 2 % M) + 1) k) := fun x hx => by
    rw [le_syrValSumP_iff_oddSteps_le p c k S0 x hp hc hx,
      le_syrValSumP_iff_oddSteps_le p c k S0 _ hp hc (by omega),
      oddStepsInHalvings_mod_pow p c S0 x,
      odd_rep_mod_eq hS01 hx,
      ← oddStepsInHalvings_mod_pow p c S0 (2 * ((x - 1) / 2 % M) + 1)]
  have h1 := finite_N_periodic_odd_le (fun x => S0 ≤ syrValSumP p c x k)
    (Nat.one_le_pow _ 2 (by decide)) h2M hper
  rw [prefix_stopping_cylinder_count_eq p c k S0 hp hc hk hS0] at h1
  push_cast at h1; simpa [M] using h1

/-- Finite-`N` lower-tail bound for `S_k^{(p,c)}(x) < S_0` when `2^{S_0} ≤ N`. -/
theorem finite_N_prefix_stopping_lower_tail (p c k S0 N : ℕ)
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hk : 1 ≤ k) (hS0 : k ≤ S0) (hpow : 2 ^ S0 ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < S0)).card : ℝ) ≤
      (N : ℝ) * (∑ j ∈ Finset.Ico k S0, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) := by
  have hS01 : 1 ≤ S0 := le_trans hk hS0
  set M := 2 ^ (S0 - 1)
  have h2M : 2 * M ≤ N := by
    have : 2 * M = 2 ^ S0 := by conv_rhs => rw [show S0 = (S0 - 1) + 1 by omega, pow_succ']
    omega
  have hper : ∀ x, x % 2 = 1 →
      (syrValSumP p c x k < S0 ↔ syrValSumP p c (2 * ((x - 1) / 2 % M) + 1) k < S0) := fun x hx => by
    simp only [← not_le]
    rw [le_syrValSumP_iff_oddSteps_le p c k S0 x hp hc hx,
      le_syrValSumP_iff_oddSteps_le p c k S0 _ hp hc (by omega),
      oddStepsInHalvings_mod_pow p c S0 x,
      odd_rep_mod_eq hS01 hx,
      ← oddStepsInHalvings_mod_pow p c S0 (2 * ((x - 1) / 2 % M) + 1)]
  have h1 := finite_N_periodic_odd_le (fun x => syrValSumP p c x k < S0)
    (Nat.one_le_pow _ 2 (by decide)) h2M hper
  have hcnt : ((Finset.range M).filter (fun i => syrValSumP p c (2 * i + 1) k < S0)).card =
      ∑ j ∈ Finset.Ico k S0, Nat.choose (S0 - 1) j := by
    have hc' := Finset.card_filter_add_card_filter_not
      (s := Finset.range M) (p := fun i => S0 ≤ syrValSumP p c (2 * i + 1) k)
    have hflt : (Finset.range M).filter (fun i => ¬ S0 ≤ syrValSumP p c (2 * i + 1) k) =
        (Finset.range M).filter (fun i => syrValSumP p c (2 * i + 1) k < S0) :=
      Finset.filter_congr fun _ _ => by omega
    rw [hflt, Finset.card_range, prefix_stopping_cylinder_count_eq p c k S0 hp hc hk hS0] at hc'
    have htot : ∑ j ∈ Finset.range S0, Nat.choose (S0 - 1) j = M := by
      have := Nat.sum_range_choose (S0 - 1); rwa [show (S0 - 1) + 1 = S0 by omega] at this
    have hsp := Finset.sum_range_add_sum_Ico (fun j => Nat.choose (S0 - 1) j) hS0
    omega
  rw [hcnt] at h1; push_cast at h1; simpa [M] using h1

/-- Finite binomial lower-tail Chernoff inequality (`0 < s ≤ 1`). -/
theorem binomial_lower_chernoff (n k : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) ≤ (1 + s) ^ n * s / s ^ k := by
  rw [le_div_iff₀ (pow_pos hs0 k)]
  have hterm : ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * s ^ k ≤
      ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * (s * s ^ j) :=
    Finset.sum_le_sum fun j hj => by
      have hpow := pow_le_pow_of_le_one hs0.le hs1 (Finset.mem_range.mp hj)
      rw [pow_succ'] at hpow
      exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hsub : ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * s ^ j ≤
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * s ^ j := by
    by_cases hkn : k ≤ n + 1
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) (fun _ _ _ => by positivity)
    · rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ k)) fun j _ hj => by
        simp only [Finset.mem_range, not_lt] at hj
        simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]]
  have hbin : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * s ^ j = (1 + s) ^ n := by
    rw [show (1 + s) ^ n = (s + 1) ^ n by ring, add_pow]; simp [mul_comm]
  calc (∑ j ∈ Finset.range k, (Nat.choose n j : ℝ)) * s ^ k
      = ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * s ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * (s * s ^ j) := hterm
    _ = (∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * s ^ j) * s := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (1 + s) ^ n * s := by rw [← hbin]; exact mul_le_mul_of_nonneg_right hsub hs0.le

/-- Finite binomial upper-tail Chernoff inequality (`1 ≤ t`). -/
theorem binomial_upper_chernoff (n k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ) ≤ (1 + t) ^ n / t ^ k := by
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ (pow_pos ht0 k)]
  have hbin : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * t ^ j = (1 + t) ^ n := by
    rw [show (1 + t) ^ n = (t + 1) ^ n by ring, add_pow]; simp [mul_comm]
  calc (∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ)) * t ^ k
      = ∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ) * t ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ) * t ^ j :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Finset.mem_Ico.mp hj).1) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * t ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ => by positivity)
    _ = (1 + t) ^ n := hbin

lemma geom_Icc_sum_le {M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ a ∈ Finset.Icc 1 M, q ^ a ≤ q / (1 - q) := by
  have hshift : ∑ a ∈ Finset.Icc 1 M, q ^ a = q * ∑ b ∈ Finset.range M, q ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
    · intro a1 ha1 a2 ha2 h; simp only [Finset.mem_Icc] at ha1 ha2; omega
    · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢
      exact ⟨b + 1, by omega, by omega⟩
    · intro a ha; simp only [Finset.mem_Icc] at ha
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  have hgeom : (1 - q) * ∑ b ∈ Finset.range M, q ^ b ≤ 1 := by
    nlinarith [geom_sum_mul q M, pow_nonneg hq0 M]
  rw [hshift, le_div_iff₀ (by linarith : 0 < 1 - q)]; nlinarith

/-- Finite-`N` suffix-run tail bound over `k`-step valuation tuples with `S_k < S_hi`. -/
lemma finite_N_suffix_tail_bound {p c k r Shi N : ℕ} {u M : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hr : r ≤ k) (hShi : 2 ^ Shi ≤ N) (hu : 1 < u) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
        ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) < M)).card : ℝ) ≤
      (N : ℝ) * u ^ M * (2 * u - 1)⁻¹ ^ r := by
  have hu0 : 0 < u := by linarith
  have h2u : 0 < 2 * u - 1 := by linarith
  let bad := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
    ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) < M)
  let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 Shi)
  let Vbad := box.filter (fun v => (∑ j : Fin k, v j) < Shi ∧
    (∑ j : Fin k, if k - r ≤ j.val then (v j : ℝ) else 0) < M)
  have hmap : ∀ x ∈ bad, valVecP p c x k ∈ Vbad := fun x hx => by
    simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hx
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_, ?_⟩
    · have hv1 := (syrOddStepP_spec hp hc (syrOddStepP_iter_odd (k := j.val) hp hc hx.2.1)).1
      have hle := Finset.single_le_sum (f := valVecP p c x k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [← syrValSumP_eq_sum_valVec] at hle; exact ⟨hv1, by omega⟩
    · rw [← syrValSumP_eq_sum_valVec]; exact hx.2.2.1
    · have hsub : ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) =
          ∑ j : Fin k, if k - r ≤ j.val then (valVecP p c x k j : ℝ) else 0 := by
        rw [syrValSumP_sub_eq_sum_suffix p c x k r]; push_cast
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [← hsub]; exact hx.2.2.2
  have hfibre : ∀ v ∈ Vbad,
      ((bad.filter (fun x => valVecP p c x k = v)).card : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ (∑ j : Fin k, v j) := by
    intro v hv
    set m := ∑ j : Fin k, v j
    have h2m : 2 * 2 ^ m ≤ N := le_trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Finset.mem_filter.mp hv).2.1)) hShi
    by_cases hne : (bad.filter (fun x => valVecP p c x k = v)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hsub : bad.filter (fun x => valVecP p c x k = v) ⊆
          (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % 2 ^ m = (x0 - 1) / 2 % 2 ^ m) := by
        intro x hx; simp only [Finset.mem_filter, bad] at hx0 hx ⊢; refine ⟨hx.1.1, hx.1.2.1, ?_⟩
        have hdvd := valVecP_injective_mod p c k x x0 hp hc hx.1.2.1 hx0.1.2.1 (hx.2.trans hx0.2.symm)
        rw [syrValSumP_eq_sum_valVec, hx.2, show (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m by ring,
          show (x : ℤ) - x0 = 2 * (((x - 1) / 2 : ℤ) - (x0 - 1) / 2) by omega] at hdvd
        have hnat := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd))
        rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by have := (Finset.mem_Icc.mp hx.1.1).1; omega,
          show (x0 : ℤ) - 1 = ((x0 - 1 : ℕ) : ℤ) by have := (Finset.mem_Icc.mp hx0.1.1).1; omega] at hnat
        exact_mod_cast hnat
      simpa using le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (card_odd_mod_class_le (M := 2 ^ m) (r := (x0 - 1) / 2 % 2 ^ m) (Nat.one_le_pow m 2 (by decide)) h2m)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  let wt : Fin k → ℕ → ℝ := fun j a => if k - r ≤ j.val then (2 * u)⁻¹ ^ a else (2 : ℝ)⁻¹ ^ a
  have hwt_nn : ∀ j a, 0 ≤ wt j a := fun _ _ => by dsimp [wt]; split_ifs <;> positivity
  have hterm : ∀ v ∈ Vbad, ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ ≤ u ^ M * ∏ j : Fin k, wt j (v j) := fun v hv => by
    set ss : ℝ := ∑ j : Fin k, if k - r ≤ j.val then (v j : ℝ) else 0
    have hprod : ∏ j : Fin k, wt j (v j) = ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ * (u ^ ss)⁻¹ := by
      have h1 : ∀ j : Fin k, wt j (v j) = (2 : ℝ)⁻¹ ^ v j * u ^ (-(if k - r ≤ j.val then (v j : ℝ) else 0)) := fun j => by
        dsimp [wt]; split_ifs
        · rw [mul_inv, mul_pow, inv_pow, inv_pow, rpow_neg hu0.le, rpow_natCast]
        · simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← rpow_sum_of_pos hu0, Finset.sum_neg_distrib, inv_pow, rpow_neg hu0.le]; rfl
    rw [hprod]
    have hle : u ^ ss ≤ u ^ M := rpow_le_rpow_of_exponent_le hu.le (Finset.mem_filter.mp hv).2.2.le
    have hpos : 0 < u ^ ss := rpow_pos_of_pos hu0 ss
    calc ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹
        = (u ^ ss) * (((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ * (u ^ ss)⁻¹) := by field_simp [hpos.ne']
      _ ≤ u ^ M * (((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ * (u ^ ss)⁻¹) := mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) (inv_nonneg.mpr hpos.le))
  have hcol : ∀ j : Fin k, ∑ a ∈ Finset.Icc 1 Shi, wt j a ≤ if k - r ≤ j.val then (2 * u - 1)⁻¹ else 1 := fun j => by
    dsimp [wt]; split_ifs
    · exact (geom_Icc_sum_le (by positivity) (by rw [inv_lt_one_iff₀]; right; linarith)).trans_eq (by field_simp [hu0.ne', h2u.ne'])
    · linarith [geom_Icc_sum_le (M := Shi) (q := (2 : ℝ)⁻¹) (by positivity) (by norm_num)]
  have hcsuf : (Finset.univ.filter (fun j : Fin k => k - r ≤ j.val)).card = r :=
    (Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, (Finset.mem_Ico.mp ha).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ha).1⟩, rfl⟩)).trans (by simp; omega)
  have hpart : (bad.card : ℝ) = ∑ v ∈ Vbad, ((bad.filter (fun x => valVecP p c x k = v)).card : ℝ) := by
    have : bad = Vbad.biUnion (fun v => bad.filter (fun x => valVecP p c x k = v)) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx => ⟨valVecP p c x k, hmap x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    conv_lhs => rw [this]
    rw [Finset.card_biUnion (fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]; push_cast; rfl
  calc (bad.card : ℝ)
      ≤ ∑ v ∈ Vbad, (N : ℝ) / (2 : ℝ) ^ (∑ j : Fin k, v j) := hpart ▸ Finset.sum_le_sum hfibre
    _ = (N : ℝ) * ∑ v ∈ Vbad, ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _
    _ ≤ (N : ℝ) * u ^ M * ∑ v ∈ box, ∏ j : Fin k, wt j (v j) := by
          have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg N)
          have h2 : ∑ v ∈ Vbad, ∏ j : Fin k, wt j (v j) ≤ ∑ v ∈ box, ∏ j : Fin k, wt j (v j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => Finset.prod_nonneg fun j _ => hwt_nn j (v j))
          rw [← Finset.mul_sum] at h1
          linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg N) (rpow_pos_of_pos hu0 M).le),
            show (N : ℝ) * (u ^ M * ∑ v ∈ Vbad, ∏ j : Fin k, wt j (v j)) = (N : ℝ) * u ^ M * ∑ v ∈ Vbad, ∏ j : Fin k, wt j (v j) by ring]
    _ = (N : ℝ) * u ^ M * ∏ j : Fin k, ∑ a ∈ Finset.Icc 1 Shi, wt j a := by rw [Finset.prod_univ_sum]
    _ ≤ (N : ℝ) * u ^ M * (2 * u - 1)⁻¹ ^ r := by
          have hp : ∏ j : Fin k, ∑ a ∈ Finset.Icc 1 Shi, wt j a ≤ ∏ j : Fin k, (if k - r ≤ j.val then (2 * u - 1)⁻¹ else 1) := by gcongr with j _; exact hcol j
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcsuf] at hp
          exact mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) (rpow_pos_of_pos hu0 M).le)

end PostTaoBridge.OddCForwardLargeDeviationBase

/- APAF Bioinformatics | OddCForwardLargeDeviationBase.lean | Approved | 2026-12-28 -/
