import CollatzAnalytic.CubicShiftHornerResultant
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Phase 60 Milestone 3: Arbitrary-Rank `r × r` Lax–Hankel Cycle Operator & Archimedean Squeeze

Lifts the `2 × 2` (`circShift2`) and `3 × 3` (`circShift3`) Collatz cycle resultants to arbitrary
dimension `S × S` and rank `r × r` (`r ≥ 1`):

1. **Cyclic `S × S` Lax Operator (`laxMatrix S w`):**
   - `laxMatrix_mulVec_wordC`: `(laxMatrix S w).mulVec (wordCVec S w) = (2^S - 3^A) • wordBitVec S w`.
   - `laxMatrix_det`: for all `2 ≤ S`, `(laxMatrix S w).det = (-1)^(S - 1) * (2^S - 3^A)`.
2. **All-Rank `r × r` Hankel Shift Operator (`hankelShift S w r idx`):**
   - Subsumes `circShift2` (`r = 2`) and `circShift3` (`r = 3`, `hankelShift_three_eq_circShift3`).
   - Proves `integer_cycle_hankelShift_pow_dvd`: `(2^S - 3^A)^r ∣ (hankelShift S w r idx).det` for
     ALL `r ≥ 1` on every `S`-periodic integer Collatz trajectory.
3. **Mod-`D` Local-Global Factorization (`hankelShift_mod_D_factorization`):**
   - Factorizes `2^(r*(r-1)) * det(hankelShift) ≡ (∏ u, C_{idx u}) * det(slopeMat) (mod D)` over
     `ℤ ⧸ Ideal.span {D}`, separating the global denominator `D` from the pure local `{1, 2, 3}`
     slope matrix `slopeMat`.
4. **Cross-Fiber Archimedean × `D^r` Cycle Squeeze
   (`integer_cycle_hankelShift_rank_vertex_lower_bound`, `integer_cycle_hankelShift_hadamard_bound`):**
   - Whenever `(hankelShift S w r idx).det ≠ 0` (`1 ≤ r`) on a positive `S`-periodic trajectory,
     the sampled orbit vertices `u ↦ x (idx u)` are pairwise distinct (`∃ u, r ≤ x (idx u)`), and
     `D^r ≤ |det(H_r)| ≤ r! * (M * D)^r`, paired with 4-foil breaks (`ghostWord57`,
     `minusCycle5Word`) and rank-`4` non-vacuity on `-17`.
-/

namespace CollatzAnalytic.LaxHankelCycleOperator

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.CubicShiftHornerResultant

/-- Cyclic-shift numerator vector `i ↦ wordC S (rotateWord i.val w)` over `ℤ`. -/
def wordCVec (S : ℕ) (w : ℕ → Bool) : Fin S → ℤ :=
  fun i => (wordC S (rotateWord i.val w) : ℤ)

/-- Parity indicator vector `i ↦ (if w i.val then 1 else 0)` over `ℤ`. -/
def wordBitVec (S : ℕ) (w : ℕ → Bool) : Fin S → ℤ :=
  fun i => if w i.val then 1 else 0

/-- Cyclic `S × S` bidiagonal Lax cycle operator:
    `(laxMatrix S w) i j = 2 * δ_{j, (i+1)%S} - (if w i then 3 else 1) * δ_{j, i}`. -/
def laxMatrix (S : ℕ) (w : ℕ → Bool) : Matrix (Fin S) (Fin S) ℤ :=
  Matrix.of fun i j =>
    (if j.val = (i.val + 1) % S then (2 : ℤ) else 0) -
      (if j = i then (if w i.val then (3 : ℤ) else 1) else 0)

private lemma rotateWord_periodic_mod {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (j : ℕ) :
    rotateWord ((j + 1) % S) w = rotateWord (j + 1) w := by
  have hmul : ∀ q m : ℕ, w (m + S * q) = w m := by
    intro q
    induction q with
    | zero => intro m; simp
    | succ q ih =>
      intro m
      rw [show m + S * (q + 1) = (m + S * q) + S by rw [mul_add, mul_one, ← add_assoc], h_per, ih]
  funext k
  simp only [rotateWord]
  have hdiv : j + 1 = (j + 1) % S + S * ((j + 1) / S) :=
    (Nat.mod_add_div (j + 1) S).symm
  conv_rhs =>
    rw [hdiv, show k + ((j + 1) % S + S * ((j + 1) / S)) =
      (k + (j + 1) % S) + S * ((j + 1) / S) by omega]
  exact (hmul ((j + 1) / S) (k + (j + 1) % S)).symm

/-- **Cyclic Lax Vector Identity:**
    `(laxMatrix S w).mulVec (wordCVec S w) = (2^S - 3^A) • wordBitVec S w`. -/
theorem laxMatrix_mulVec_wordC {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) :
    (laxMatrix S w).mulVec (wordCVec S w) =
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) • wordBitVec S w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, wordBitVec, wordCVec]
  rcases eq_or_ne S 1 with rfl | hS_ne1
  · have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have hwc : wordC 1 (rotateWord 0 w) = if w 0 then 1 else 0 := by
      unfold wordC onesAfter rotateWord
      have hio : Finset.Ioo 0 1 = ∅ := by decide
      by_cases hw0 : w 0 = true <;> simp [Finset.range_one, hio, hw0]
    have hot : onesTotal 1 w = if w 0 then 1 else 0 := by
      unfold onesTotal
      by_cases hw0 : w 0 = true <;> simp [Finset.range_one, Finset.filter_singleton, hw0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, laxMatrix,
      Matrix.of_apply, Fin.val_zero, Nat.zero_add, Nat.mod_self, ↓reduceIte, hwc, hot]
    by_cases hw0 : w 0 = true <;> simp [hw0]
  · have hS2 : 2 ≤ S := by omega
    let nxt : Fin S := ⟨(i.val + 1) % S, Nat.mod_lt _ (by omega)⟩
    have hne : nxt ≠ i := by
      intro heq
      have hv : (i.val + 1) % S = i.val := congrArg Fin.val heq
      rcases Nat.lt_or_ge (i.val + 1) S with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hi_eq : i.val = S - 1 := by omega
        rw [hi_eq, show S - 1 + 1 = S by omega, Nat.mod_self] at hv
        omega
    have hsum :
        ∑ j : Fin S, laxMatrix S w i j * (wordC S (rotateWord j.val w) : ℤ) =
          laxMatrix S w i nxt * (wordC S (rotateWord nxt.val w) : ℤ) +
            laxMatrix S w i i * (wordC S (rotateWord i.val w) : ℤ) := by
      have hsub :
          ∑ j : Fin S, laxMatrix S w i j * (wordC S (rotateWord j.val w) : ℤ) =
            ∑ j ∈ ({nxt, i} : Finset (Fin S)),
              laxMatrix S w i j * (wordC S (rotateWord j.val w) : ℤ) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
        have hjn : j.val ≠ (i.val + 1) % S := fun hv => hj_not.1 (Fin.ext hv)
        simp [laxMatrix, hjn, hj_not.2]
      rw [hsub, Finset.sum_pair hne]
    rw [hsum]
    have hnxt_val : laxMatrix S w i nxt = 2 := by
      have : nxt ≠ i := hne
      simp [laxMatrix, nxt, this]
    have hii_val : laxMatrix S w i i = -(if w i.val then (3 : ℤ) else 1) := by
      have : i.val ≠ (i.val + 1) % S := fun hv => hne (Fin.ext hv.symm)
      simp [laxMatrix, this]
    rw [hnxt_val, hii_val, show nxt.val = (i.val + 1) % S from rfl,
      rotateWord_periodic_mod hS w h_per i.val]
    have hstep := wordC_rotate_step w h_per i.val
    cases hwi : w i.val <;> simp only [hwi, Bool.false_eq_true, ↓reduceIte] at hstep ⊢ <;> linarith

private lemma val_finRotate {S : ℕ} (hS : 1 ≤ S) (i : Fin S) :
    (finRotate S i).val = (i.val + 1) % S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
  rw [coe_finRotate]
  split_ifs with hlast
  · subst hlast
    simp
  · have hi_lt : i.val + 1 < m + 1 := by
      have hne : i.val ≠ m := fun hv => hlast (Fin.ext hv)
      omega
    rw [Nat.mod_eq_of_lt hi_lt]

private lemma lax_perm_dichotomy {S : ℕ} (hS : 2 ≤ S) (w : ℕ → Bool)
    (σ : Equiv.Perm (Fin S))
    (hnz : ∏ i : Fin S, laxMatrix S w i (σ i) ≠ 0) :
    σ = 1 ∨ σ = finRotate S := by
  have hentry : ∀ i : Fin S, σ i = i ∨ (σ i).val = (i.val + 1) % S := by
    intro i
    have hne0 : laxMatrix S w i (σ i) ≠ 0 := fun hz =>
      hnz (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    by_cases h1 : σ i = i
    · exact Or.inl h1
    · by_cases h2 : (σ i).val = (i.val + 1) % S
      · exact Or.inr h2
      · exfalso; apply hne0; simp [laxMatrix, h1, h2]
  have step_fix : ∀ i : Fin S, σ i = i →
      σ ⟨(i.val + 1) % S, Nat.mod_lt _ (by omega)⟩ =
        ⟨(i.val + 1) % S, Nat.mod_lt _ (by omega)⟩ := by
    intro i hi
    let nxt : Fin S := ⟨(i.val + 1) % S, Nat.mod_lt _ (by omega)⟩
    obtain ⟨j, hj⟩ := σ.surjective nxt
    rcases hentry j with hjj | hjn
    · rw [hjj] at hj
      rw [hj] at hjj
      exact hjj
    · have hval : (σ j).val = nxt.val := congrArg Fin.val hj
      rw [hjn] at hval
      have hjeq : (j.val + 1) % S = (i.val + 1) % S := hval
      have hj_eq_i : j = i := by
        apply Fin.ext
        rcases Nat.lt_or_ge (j.val + 1) S with hj1 | hj1 <;>
          rcases Nat.lt_or_ge (i.val + 1) S with hi1 | hi1
        · rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hi1] at hjeq; omega
        · have hi_top : i.val = S - 1 := by omega
          rw [hi_top, show S - 1 + 1 = S by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hjeq
          omega
        · have hj_top : j.val = S - 1 := by omega
          rw [hj_top, show S - 1 + 1 = S by omega, Nat.mod_self, Nat.mod_eq_of_lt hi1] at hjeq
          omega
        · omega
      rw [hj_eq_i, hi] at hj
      have hne_nxt : i ≠ nxt := by
        intro heq
        have hv : i.val = (i.val + 1) % S := congrArg Fin.val heq
        rcases Nat.lt_or_ge (i.val + 1) S with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hi_top : i.val = S - 1 := by omega
          rw [hi_top, show S - 1 + 1 = S by omega, Nat.mod_self] at hv; omega
      exact False.elim (hne_nxt hj)
  let finMod : ℕ → Fin S := fun m => ⟨m % S, Nat.mod_lt _ (by omega)⟩
  have finMod_step : ∀ m : ℕ,
      (⟨((finMod m).val + 1) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = finMod (m + 1) := by
    intro m
    apply Fin.ext
    change (m % S + 1) % S = (m + 1) % S
    simp [Nat.add_mod]
  have fix_zero_imp_all : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ = 1 := by
    intro h0
    have hwalk : ∀ m : ℕ, σ (finMod m) = finMod m := by
      intro m
      induction m with
      | zero => simpa [finMod] using h0
      | succ m ih =>
        have hstep := step_fix (finMod m) ih
        rwa [finMod_step m] at hstep
    ext i
    have hi := hwalk i.val
    have hfi : finMod i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hfi] at hi
    exact congrArg Fin.val hi
  rcases hentry ⟨0, by omega⟩ with h0 | h0_rot
  · exact Or.inl (fix_zero_imp_all h0)
  · right
    have hno_fix : ∀ i : Fin S, σ i ≠ i := by
      intro i hi
      have hwalk : ∀ m : ℕ, σ (finMod (i.val + m)) = finMod (i.val + m) := by
        intro m
        induction m with
        | zero =>
          have hfi : finMod (i.val + 0) = i := Fin.ext (by simp [finMod, Nat.mod_eq_of_lt i.isLt])
          rw [hfi]
          exact hi
        | succ m ih =>
          have hstep := step_fix (finMod (i.val + m)) ih
          rwa [finMod_step (i.val + m), show i.val + m + 1 = i.val + (m + 1) by omega] at hstep
      have hS0 := hwalk (S - i.val)
      have hmodS : finMod (i.val + (S - i.val)) = ⟨0, by omega⟩ := by
        apply Fin.ext
        change (i.val + (S - i.val)) % S = 0
        rw [show i.val + (S - i.val) = S by omega, Nat.mod_self]
      rw [hmodS] at hS0
      have hsig0 := congrArg Fin.val hS0
      change (σ ⟨0, by omega⟩).val = 0 at hsig0
      rw [h0_rot] at hsig0
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < S)] at hsig0
      omega
    ext i
    rcases hentry i with hfix | hrot
    · exact False.elim (hno_fix i hfix)
    · rw [hrot, val_finRotate (by omega)]

private lemma prod_wordBit_eq_three_pow (S : ℕ) (w : ℕ → Bool) :
    (∏ i : Fin S, if w i.val then (3 : ℤ) else 1) = (3 : ℤ) ^ onesTotal S w := by
  have hcard : (Finset.univ.filter (fun i : Fin S => w i.val = true)).card = onesTotal S w := by
    unfold onesTotal
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard]

/-- **Universal Cyclic Lax Determinant (`S ≥ 2`):**
    `(laxMatrix S w).det = (-1)^(S - 1) * (2^S - 3^(onesTotal S w))`. -/
theorem laxMatrix_det {S : ℕ} (hS : 2 ≤ S) (w : ℕ → Bool) :
    (laxMatrix S w).det = (-1 : ℤ) ^ (S - 1) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have htr : ∀ σ : Equiv.Perm (Fin S),
      ∏ i : Fin S, (laxMatrix S w).transpose (σ i) i = ∏ i : Fin S, laxMatrix S w i (σ i) :=
    fun _ => rfl
  simp_rw [htr]
  have hne_perm : (1 : Equiv.Perm (Fin S)) ≠ finRotate S := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin S) => (p ⟨0, by omega⟩).val) h
    simp only [Equiv.Perm.coe_one, id_eq, val_finRotate (by omega : 1 ≤ S),
      Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < S)] at h0
    omega
  have hsub :
      (∑ σ : Equiv.Perm (Fin S),
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin S, laxMatrix S w i (σ i)) =
        ∑ σ ∈ ({1, finRotate S} : Finset (Equiv.Perm (Fin S))),
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin S, laxMatrix S w i (σ i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    by_cases hnz : ∏ i : Fin S, laxMatrix S w i (σ i) = 0
    · simp [hnz]
    · exfalso
      rcases lax_perm_dichotomy hS w σ hnz with rfl | rfl
      · exact hσ.1 rfl
      · exact hσ.2 rfl
  trans (∑ σ ∈ ({1, finRotate S} : Finset (Equiv.Perm (Fin S))),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin S, laxMatrix S w i (σ i))
  · exact hsub
  rw [Finset.sum_pair hne_perm]
  have h_one :
      ((Equiv.Perm.sign (1 : Equiv.Perm (Fin S)) : ℤ)) *
          ∏ i : Fin S, laxMatrix S w i ((1 : Equiv.Perm (Fin S)) i) =
        (-1 : ℤ) ^ S * (3 : ℤ) ^ onesTotal S w := by
    simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
    have hdiag : ∀ i : Fin S,
        laxMatrix S w i i = (-1 : ℤ) * (if w i.val then (3 : ℤ) else 1) := by
      intro i
      have hne_i : i.val ≠ (i.val + 1) % S := by
        intro heq
        rcases Nat.lt_or_ge (i.val + 1) S with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at heq; omega
        · have hi_top : i.val = S - 1 := by omega
          rw [hi_top, show S - 1 + 1 = S by omega, Nat.mod_self] at heq; omega
      simp [laxMatrix, hne_i]
      cases w i.val <;> norm_num
    simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [prod_wordBit_eq_three_pow]
  have h_rot :
      ((Equiv.Perm.sign (finRotate S) : ℤ)) *
          ∏ i : Fin S, laxMatrix S w i (finRotate S i) =
        (-1 : ℤ) ^ (S - 1) * (2 : ℤ) ^ S := by
    rw [sign_finRotate]
    have hanti : ∀ i : Fin S, laxMatrix S w i (finRotate S i) = (2 : ℤ) := by
      intro i
      have hne_fr : finRotate S i ≠ i := by
        intro heq
        have hv := congrArg Fin.val heq
        rw [val_finRotate (by omega)] at hv
        rcases Nat.lt_or_ge (i.val + 1) S with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hi_top : i.val = S - 1 := by omega
          rw [hi_top, show S - 1 + 1 = S by omega, Nat.mod_self] at hv; omega
      simp only [laxMatrix, Matrix.of_apply]
      rw [val_finRotate (by omega)]
      simp only [↓reduceIte, hne_fr, sub_zero]
    simp only [hanti, Finset.prod_const, Finset.card_fin, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  rw [h_one, h_rot]
  have hpS : (-1 : ℤ) ^ S = -((-1 : ℤ) ^ (S - 1)) := by
    have hsp : S = (S - 1) + 1 := by omega
    conv_lhs => rw [hsp, pow_succ]
    ring
  rw [hpS]
  ring

/-- Arbitrary-rank `r × r` Hankel cyclic-shift numerator matrix
    `(u, v) ↦ wordC S (rotateWord (idx u + v.val) w)`. -/
def hankelShift (S : ℕ) (w : ℕ → Bool) (r : ℕ) (idx : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun u v => (wordC S (rotateWord (idx u + v.val) w) : ℤ)

/-- `hankelShift` at rank `r = 3` coincides with `circShift3` (`CubicShiftHornerResultant`). -/
theorem hankelShift_three_eq_circShift3 (S : ℕ) (w : ℕ → Bool) (a b c : ℕ) :
    hankelShift S w 3 ![a, b, c] = circShift3 S w a b c := by
  ext u v
  fin_cases u <;> simp [hankelShift, circShift3]

/-- **Universal All-Rank Hankel Divisibility (`∀ r : ℕ`):**
    whenever `(2^S - 3^A) ∣ wordC S w` (`1 ≤ S`, `w` `S`-periodic),
    `(2^S - 3^A)^r ∣ (hankelShift S w r idx).det`. -/
theorem dvd_wordC_imp_hankelShift_pow_dvd {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k)
    (hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ))
    (r : ℕ) (idx : Fin r → ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ r ∣ (hankelShift S w r idx).det := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hex : ∀ u v : Fin r, ∃ y : ℤ,
      (wordC S (rotateWord (idx u + v.val) w) : ℤ) = D * y := by
    intro u v
    exact (dvd_wordC_rotate_iff hS w h_per (idx u + v.val)).mpr hdvd
  choose M hM using hex
  have hmat : hankelShift S w r idx = D • Matrix.of M := by
    ext u v
    simp only [hankelShift, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hM u v]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  exact dvd_mul_right _ _

/-- **All-Rank Integer Trajectory Hankel `D^r` Divisibility:**
    every `S`-periodic integer trajectory (`1 ≤ S`) satisfies `(2^S - 3^A)^r ∣ det(hankelShift)`. -/
theorem integer_cycle_hankelShift_pow_dvd {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (r : ℕ) (idx : Fin r → ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ r ∣ (hankelShift S w r idx).det := by
  have hblk := collatz_block_eq_wordC S w x (fun k _ => h_step k)
  have hS0 : x S = x 0 := by simpa using hx_per 0
  rw [hS0] at hblk
  have hz : ((2 ^ S * x 0 : ℕ) : ℤ) = ((3 ^ onesTotal S w * x 0 + wordC S w : ℕ) : ℤ) :=
    congrArg Nat.cast hblk
  push_cast at hz
  have hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ) :=
    ⟨(x 0 : ℤ), by linarith⟩
  exact dvd_wordC_imp_hankelShift_pow_dvd hS w h_per hdvd r idx

/-- Local `{1, 3}` product along `[start, start + len)`. -/
def slopeProd (w : ℕ → Bool) (start len : ℕ) : ℤ :=
  ∏ m ∈ Finset.range len, if w (start + m) then (3 : ℤ) else 1

/-- Pure local `{1, 2, 3}` window matrix `(u, v) ↦ 2^(r - 1 - v) * slopeProd w (idx u) v`. -/
def slopeMat (w : ℕ → Bool) (r : ℕ) (idx : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun u v => (2 : ℤ) ^ (r - 1 - v.val) * slopeProd w (idx u) v.val

/-- **Mod-`D` Local-Global Hankel Factorization (`∀ r ≥ 1`):**
    `(2^S - 3^A) ∣ (2^(r*(r-1)) * det(hankelShift S w r idx) - (∏ u, C_{idx u}) * det(slopeMat w r idx))`. -/
theorem hankelShift_mod_D_factorization {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) {r : ℕ} (hr : 1 ≤ r) (idx : Fin r → ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣
      ((2 : ℤ) ^ (r * (r - 1)) * (hankelShift S w r idx).det -
        (∏ u : Fin r, (wordC S (rotateWord (idx u) w) : ℤ)) * (slopeMat w r idx).det) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  let I : Ideal ℤ := Ideal.span {D}
  let q : ℤ →+* ℤ ⧸ I := Ideal.Quotient.mk I
  have hD0 : q D = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton D))
  have hstep_q : ∀ j : ℕ,
      (2 : ℤ ⧸ I) * q (wordC S (rotateWord (j + 1) w) : ℤ) =
        q (if w j then (3 : ℤ) else 1) * q (wordC S (rotateWord j w) : ℤ) := by
    intro j
    have hst := wordC_rotate_step w h_per j
    have hq := congrArg q hst
    cases hwj : w j
    · simp only [hwj, Bool.false_eq_true, ↓reduceIte, add_zero, map_mul, map_ofNat, map_one] at hq ⊢
      exact hq
    · simp only [hwj, ↓reduceIte, map_add, map_mul, map_ofNat] at hq ⊢
      change (2 : ℤ ⧸ I) * q (wordC S (rotateWord (j + 1) w) : ℤ) =
        (3 : ℤ ⧸ I) * q (wordC S (rotateWord j w) : ℤ) + q D at hq
      rw [hD0, add_zero] at hq
      exact hq
  have hiter_q : ∀ (start len : ℕ),
      (2 : ℤ ⧸ I) ^ len * q (wordC S (rotateWord (start + len) w) : ℤ) =
        q (slopeProd w start len) * q (wordC S (rotateWord start w) : ℤ) := by
    intro start len
    induction len with
    | zero => simp [slopeProd]
    | succ len ih =>
      have hs := hstep_q (start + len)
      rw [show start + len + 1 = start + (len + 1) by omega] at hs
      have hsp : slopeProd w start (len + 1) =
          slopeProd w start len * (if w (start + len) then (3 : ℤ) else 1) := by
        unfold slopeProd
        rw [Finset.prod_range_succ]
      rw [hsp, map_mul, pow_succ']
      calc
        ((2 : ℤ ⧸ I) * (2 : ℤ ⧸ I) ^ len) * q (wordC S (rotateWord (start + (len + 1)) w) : ℤ)
            = (2 : ℤ ⧸ I) ^ len * ((2 : ℤ ⧸ I) * q (wordC S (rotateWord (start + (len + 1)) w) : ℤ)) := by ring
        _ = (2 : ℤ ⧸ I) ^ len * (q (if w (start + len) then (3 : ℤ) else 1) *
              q (wordC S (rotateWord (start + len) w) : ℤ)) := by rw [hs]
        _ = q (if w (start + len) then (3 : ℤ) else 1) *
              ((2 : ℤ ⧸ I) ^ len * q (wordC S (rotateWord (start + len) w) : ℤ)) := by ring
        _ = q (if w (start + len) then (3 : ℤ) else 1) *
              (q (slopeProd w start len) * q (wordC S (rotateWord start w) : ℤ)) := by rw [ih]
        _ = (q (slopeProd w start len) * q (if w (start + len) then (3 : ℤ) else 1)) *
              q (wordC S (rotateWord start w) : ℤ) := by ring
  have hentry_q : ∀ u v : Fin r,
      (2 : ℤ ⧸ I) ^ (r - 1) * q ((hankelShift S w r idx) u v) =
        q (wordC S (rotateWord (idx u) w) : ℤ) * q ((slopeMat w r idx) u v) := by
    intro u v
    have hv_le : v.val ≤ r - 1 := by omega
    have hpow : (2 : ℤ ⧸ I) ^ (r - 1) = (2 : ℤ ⧸ I) ^ (r - 1 - v.val) * (2 : ℤ ⧸ I) ^ v.val := by
      rw [← pow_add, show r - 1 - v.val + v.val = r - 1 by omega]
    simp only [hankelShift, slopeMat, Matrix.of_apply, map_mul, map_pow, map_ofNat]
    rw [hpow, mul_assoc, hiter_q (idx u) v.val]
    ring
  let Hq : Matrix (Fin r) (Fin r) (ℤ ⧸ I) := q.mapMatrix (hankelShift S w r idx)
  let Uq : Matrix (Fin r) (Fin r) (ℤ ⧸ I) := q.mapMatrix (slopeMat w r idx)
  have hmat_eq :
      (Matrix.of fun u v : Fin r => (2 : ℤ ⧸ I) ^ (r - 1) * Hq u v).det =
        (Matrix.of fun u v : Fin r =>
          q (wordC S (rotateWord (idx u) w) : ℤ) * Uq u v).det := by
    congr 1
    ext u v
    exact hentry_q u v
  rw [Matrix.det_mul_column (fun _ : Fin r => (2 : ℤ ⧸ I) ^ (r - 1)) Hq,
    Matrix.det_mul_column (fun u : Fin r => q (wordC S (rotateWord (idx u) w) : ℤ)) Uq] at hmat_eq
  have hprod2 : (∏ _ : Fin r, (2 : ℤ ⧸ I) ^ (r - 1)) = (2 : ℤ ⧸ I) ^ (r * (r - 1)) := by
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
  have hdet_map1 : Hq.det = q ((hankelShift S w r idx).det) := (RingHom.map_det q _).symm
  have hdet_map2 : Uq.det = q ((slopeMat w r idx).det) := (RingHom.map_det q _).symm
  rw [hprod2, hdet_map1, hdet_map2] at hmat_eq
  have hq_eq :
      q ((2 : ℤ) ^ (r * (r - 1)) * (hankelShift S w r idx).det) =
        q ((∏ u : Fin r, (wordC S (rotateWord (idx u) w) : ℤ)) * (slopeMat w r idx).det) := by
    simp only [map_mul, map_pow, map_ofNat, map_prod]
    exact hmat_eq
  exact (Ideal.mem_span_singleton).mp ((Ideal.Quotient.eq).mp hq_eq)

private lemma trajectory_determinism {S : ℕ} (w : ℕ → Bool) (_h_per : ∀ k, w (k + S) = w k)
    (x : ℕ → ℕ) (_hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) {a b : ℕ}
    (hab : x a = x b) :
    ∀ v : ℕ, x (a + v) = x (b + v) := by
  intro v
  induction v with
  | zero => simpa using hab
  | succ v ih =>
    have hSa := h_step (a + v)
    have hSb := h_step (b + v)
    unfold IsCollatzStep at hSa hSb
    cases hwa : w (a + v) <;> cases hwb : w (b + v) <;>
      simp only [hwa, hwb, Bool.false_eq_true, ↓reduceIte] at hSa hSb
    · rw [show a + (v + 1) = a + v + 1 by omega, show b + (v + 1) = b + v + 1 by omega]
      omega
    · omega
    · omega
    · rw [show a + (v + 1) = a + v + 1 by omega, show b + (v + 1) = b + v + 1 by omega]
      omega

/-- **Cross-Fiber Rank × Archimedean Vertex Lower Bound:**
    if `(hankelShift S w r idx).det ≠ 0` (`1 ≤ r`) on a positive `S`-periodic trajectory (`3^A < 2^S`),
    all `r` sampled orbit values `x (idx u)` are pairwise distinct, forcing `∃ u, r ≤ x (idx u)`. -/
theorem integer_cycle_hankelShift_rank_vertex_lower_bound {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + S) = x k) (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (_hratio : 3 ^ onesTotal S w < 2 ^ S) {r : ℕ} (hr : 1 ≤ r) (idx : Fin r → ℕ)
    (hdet : (hankelShift S w r idx).det ≠ 0) :
    Function.Injective (fun u : Fin r => x (idx u)) ∧ ∃ u : Fin r, r ≤ x (idx u) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hxC : ∀ m : ℕ, (wordC S (rotateWord m w) : ℤ) = D * (x m : ℤ) := by
    intro m
    have hblk := collatz_block_eq_wordC S (rotateWord m w) (fun k => x (k + m))
      (fun k _ => by simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 m] using h_step (k + m))
    simp only [Nat.zero_add] at hblk
    have hxm : x (S + m) = x m := by rw [Nat.add_comm, hx_per]
    rw [hxm, onesTotal_rotate m S w h_per] at hblk
    have hz : ((2 ^ S * x m : ℕ) : ℤ) =
        ((3 ^ onesTotal S w * x m + wordC S (rotateWord m w) : ℕ) : ℤ) :=
      congrArg Nat.cast hblk
    push_cast at hz
    dsimp [D]
    linarith
  have hinj : Function.Injective (fun u : Fin r => x (idx u)) := by
    intro u1 u2 heq
    by_contra hne
    have hrow : hankelShift S w r idx u1 = hankelShift S w r idx u2 := by
      ext v
      simp only [hankelShift, Matrix.of_apply, hxC]
      rw [trajectory_determinism w h_per x hx_per h_step heq v.val]
    exact hdet (Matrix.det_zero_of_row_eq hne hrow)
  refine ⟨hinj, ?_⟩
  let Svals : Finset ℕ := (Finset.univ : Finset (Fin r)).image (fun u => x (idx u))
  have hcard : Svals.card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : Svals ⊆ Finset.Icc 1 (r - 1) → False := by
    intro hle
    have hcl := Finset.card_le_card hle
    rw [hcard, Nat.card_Icc] at hcl
    omega
  have hnot : ¬ Svals ⊆ Finset.Icc 1 (r - 1) := hsub
  rw [Finset.not_subset] at hnot
  obtain ⟨m, hmS, hmI⟩ := hnot
  simp only [Svals, Finset.mem_image, Finset.mem_univ, true_and] at hmS
  obtain ⟨u, rfl⟩ := hmS
  have hx1 := hx_pos (idx u)
  simp only [Finset.mem_Icc, not_and, not_le] at hmI
  exact ⟨u, by have := hmI hx1; omega⟩

/-- **Cross-Fiber Hadamard/Leibniz × `D^r` Cycle Squeeze:**
    on any positive `S`-periodic trajectory bounded by `M` (`1 ≤ x k ≤ M`) with
    `det(hankelShift S w r idx) ≠ 0` (`1 ≤ r`, `3^A < 2^S`):
    `D^r ≤ |(hankelShift S w r idx).det| ≤ r! * (M * D)^r`, and `r ≤ M` (so `2 ≤ M` when `2 ≤ r`). -/
theorem integer_cycle_hankelShift_hadamard_bound {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + S) = x k) (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) {r M : ℕ} (hr : 1 ≤ r) (hM : ∀ k, x k ≤ M)
    (idx : Fin r → ℕ) (hdet : (hankelShift S w r idx).det ≠ 0) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ r ≤ |(hankelShift S w r idx).det| ∧
      |(hankelShift S w r idx).det| ≤
        (Nat.factorial r : ℤ) * ((M : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) ^ r ∧
      r ≤ M := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hD_pos : 0 < D := by
    have h32 : (3 : ℤ) ^ onesTotal S w < (2 : ℤ) ^ S := by exact_mod_cast hratio
    dsimp [D]; omega
  have hdvd : D ^ r ∣ (hankelShift S w r idx).det :=
    integer_cycle_hankelShift_pow_dvd hS w h_per x hx_per h_step r idx
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hdet hq
  have hDr_pos : 0 < D ^ r := pow_pos hD_pos r
  have hlo : D ^ r ≤ |(hankelShift S w r idx).det| := by
    rw [hq, abs_mul, abs_of_pos hDr_pos]
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq_ne
    nlinarith
  have hxC : ∀ m : ℕ, (wordC S (rotateWord m w) : ℤ) = D * (x m : ℤ) := by
    intro m
    have hblk := collatz_block_eq_wordC S (rotateWord m w) (fun k => x (k + m))
      (fun k _ => by simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 m] using h_step (k + m))
    simp only [Nat.zero_add] at hblk
    have hxm : x (S + m) = x m := by rw [Nat.add_comm, hx_per]
    rw [hxm, onesTotal_rotate m S w h_per] at hblk
    have hz : ((2 ^ S * x m : ℕ) : ℤ) =
        ((3 ^ onesTotal S w * x m + wordC S (rotateWord m w) : ℕ) : ℤ) :=
      congrArg Nat.cast hblk
    push_cast at hz
    dsimp [D]
    linarith
  have hentry_abs : ∀ u v : Fin r, |(hankelShift S w r idx) u v| ≤ (M : ℤ) * D := by
    intro u v
    simp only [hankelShift, Matrix.of_apply, hxC]
    have hxm_nonneg : 0 ≤ (x (idx u + v.val) : ℤ) := Nat.cast_nonneg _
    have hprod_nonneg : 0 ≤ D * (x (idx u + v.val) : ℤ) := mul_nonneg (le_of_lt hD_pos) hxm_nonneg
    rw [abs_of_nonneg hprod_nonneg]
    have hxle : (x (idx u + v.val) : ℤ) ≤ M := by exact_mod_cast hM (idx u + v.val)
    nlinarith
  have hhi : |(hankelShift S w r idx).det| ≤
      (Nat.factorial r : ℤ) * ((M : ℤ) * D) ^ r := by
    rw [Matrix.det_apply']
    have hsum_abs :
        |∑ σ : Equiv.Perm (Fin r),
            (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, (hankelShift S w r idx) (σ i) i| ≤
          ∑ σ : Equiv.Perm (Fin r),
            |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, (hankelShift S w r idx) (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ σ : Equiv.Perm (Fin r),
        |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, (hankelShift S w r idx) (σ i) i| ≤
          ((M : ℤ) * D) ^ r := by
      intro σ
      rw [abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hsign, one_mul, Finset.abs_prod]
      have hprod_ind : ∀ s : Finset (Fin r),
          (∏ i ∈ s, |(hankelShift S w r idx) (σ i) i|) ≤ ((M : ℤ) * D) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hentry_abs (σ a) a) ih
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
      simpa [Finset.card_fin] using hprod_ind Finset.univ
    have hsum_le :
        (∑ σ : Equiv.Perm (Fin r),
            |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, (hankelShift S w r idx) (σ i) i|) ≤
          ∑ _σ : Equiv.Perm (Fin r), ((M : ℤ) * D) ^ r :=
      Finset.sum_le_sum (fun σ _ => hterm_le σ)
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin r))).card = Nat.factorial r := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [Finset.sum_const, hcard_perm, nsmul_eq_mul] at hsum_le
    exact le_trans hsum_abs hsum_le
  obtain ⟨_, u, hu⟩ :=
    integer_cycle_hankelShift_rank_vertex_lower_bound hS w h_per x hx_pos hx_per h_step
      hratio hr idx hdet
  exact ⟨hlo, hhi, le_trans hu (hM (idx u))⟩

/-- **4-Foil Break 1 (`ℤ[1/6]` ghost `5/7`, all ranks `r ∈ {2, 3}`):**
    `7^2 ∤ det(hankelShift 4 ghostWord57 2 ![0, 1])` and `7^3 ∤ det(hankelShift 4 ghostWord57 3 ![2, 1, 0])`. -/
theorem hankelShift_breaks_ghostWord57 :
    ¬ (((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ^ 2) ∣
        (hankelShift 4 ghostWord57 2 ![0, 1]).det ∧
    ¬ (((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ^ 3) ∣
        (hankelShift 4 ghostWord57 3 ![2, 1, 0]).det := by
  refine ⟨by decide, by decide⟩

/-- **4-Foil Break 2 (`3n - 1` cycle `5`, all ranks `r ∈ {2, 3}`):**
    `5^2 ∤ det(hankelShift 5 minusCycle5Word 2 ![0, 1])` and `5^3 ∤ det(hankelShift 5 minusCycle5Word 3 ![4, 1, 0])`. -/
theorem hankelShift_breaks_minusCycle5 :
    ¬ (((2 : ℤ) ^ 5 - (3 : ℤ) ^ onesTotal 5 minusCycle5Word) ^ 2) ∣
        (hankelShift 5 minusCycle5Word 2 ![0, 1]).det ∧
    ¬ (((2 : ℤ) ^ 5 - (3 : ℤ) ^ onesTotal 5 minusCycle5Word) ^ 3) ∣
        (hankelShift 5 minusCycle5Word 3 ![4, 1, 0]).det := by
  refine ⟨by decide, by decide⟩

/-- Explicit Rank-`4` Non-Vacuity Witness on `-17` (`S = 11, D = -139`):
    `det(laxMatrix 11 minus17Word) = (-1)^10 * (-139) = -139`,
    `det(hankelShift 11 minus17Word 4 ![0, 3, 4, 8]) ≠ 0`, and `(-139)^4 ∣ det`. -/
example :
    (laxMatrix 11 minus17Word).det = -139 ∧
    (hankelShift 11 minus17Word 4 ![0, 3, 4, 8]).det ≠ 0 ∧
    (((2 : ℤ) ^ 11 - (3 : ℤ) ^ onesTotal 11 minus17Word) ^ 4) ∣
      (hankelShift 11 minus17Word 4 ![0, 3, 4, 8]).det := by
  refine ⟨?_, by decide, by decide⟩
  rw [laxMatrix_det (by decide) minus17Word]
  decide

end CollatzAnalytic.LaxHankelCycleOperator
