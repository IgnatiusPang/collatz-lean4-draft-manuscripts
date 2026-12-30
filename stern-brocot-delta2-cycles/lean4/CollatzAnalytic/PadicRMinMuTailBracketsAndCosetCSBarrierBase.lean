/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinShiftAutocorrBase
import CollatzAnalytic.PadicH1CosetTensorEliminationBase
import CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/-!
# Exact Twin-Root `r_min_mu` Brackets & `DE-0645(a)` Coset-CS Barrier (`SB-740` Module 3 of 4)
Unconditional, non-closing interval-certified bounds for `p ∈ {7, 11, 13, 19, 23, 29}`:
1. `muMargin`, `trivTailBound`, and strict monotonicity on `(0, 1)`.
2. Flat `48`-bit dyadic binary-powering certificate checker (`by decide`, zero `Nat.log2`,
   zero `native_decide`, zero `maxHeartbeats`) certifying exact twin-root brackets (`v = 200` for
   `p ∈ {7, 11, 13, 19}` and tightened `v = 1000` for `p ∈ {23, 29}`).
3. Exact `r_min_mu` upper (`triv_r < mu`) and sharp lower (`mu < triv_{r-1}`) bounds across all
   six primes using `ord_two_mod_prime_pow_eq_of_non_wieferich`.
4. Exact `DE-0645(a)` full-tail off-diagonal coset Cauchy-Schwarz barrier with `pre_eta = 2 / (1 - w ^ dCod)`
   and `bCoset`: `etaCsCosetSumBound > muMargin` for `p ∈ {7, 11, 13, 19, 23}`, while
   `etaCsCosetR1Bound < muMargin` for `p ∈ {19, 23}` and `muMargin < etaCsCosetR1Bound` for `p = 7`.
**Honest non-closure:** `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689`/`ChernoffExpTail` hubs,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`.
-/

namespace CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase

noncomputable section
open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/-! ## 1. `muMargin`, `trivTailBound`, and Strict Monotonicity on `(0, 1)` -/

/-- Exact contraction margin `μ(p, w) = (1 + w) / (p (1 - w)) - 1 = 1 / C₂(p, w) - 1`. -/
def muMargin (p : ℕ) (w : ℝ) : ℝ := (1 + w) / ((p : ℝ) * (1 - w)) - 1
/-- Agreement of `muMargin` with `1 / cTwoConst p w - 1`. -/
lemma muMargin_eq_inv_cTwoConst_sub_one {p : ℕ} (hp : 0 < p) {w : ℝ} (_hw0 : 0 < w) (hw1 : w < 1) : muMargin p w = 1 / cTwoConst p w - 1 := by
  unfold muMargin cTwoConst; field_simp [Nat.cast_ne_zero.mpr hp.ne', (by linarith : 1 - w ≠ 0), (by linarith : 1 + w ≠ 0)]
/-- Trivial geometric tail bound `2 w^{(r+1) d₁} / ((1 - w^{d₁})(1 - w^{dCod}))`. -/
def trivTailBound (r d₁ dCod : ℕ) (w : ℝ) : ℝ := 2 * w ^ ((r + 1) * d₁) / ((1 - w ^ d₁) * (1 - w ^ dCod))
/-- Strict monotonicity of `muMargin p` on `(0, 1)` for every `p ≥ 1`. -/
theorem muMargin_strictMono_on_unit {p : ℕ} (hp : 1 ≤ p) : StrictMonoOn (muMargin p) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp; unfold muMargin; refine sub_lt_sub_right ?_ 1; rw [div_lt_div_iff₀ (mul_pos hp_pos (by linarith [hx.2])) (mul_pos hp_pos (by linarith [hy.2]))]; nlinarith [hx.1, hy.1]
/-- Strict monotonicity of `trivTailBound r d₁ dCod` on `(0, 1)` for `d₁ ≥ 1, dCod ≥ 1`. -/
theorem trivTailBound_strictMono_on_unit {r d₁ dCod : ℕ} (hd₁ : 1 ≤ d₁) (hdCod : 1 ≤ dCod) : StrictMonoOn (trivTailBound r d₁ dCod) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h1x1 : 0 < 1 - x ^ d₁ := by { linarith [pow_lt_one₀ hx.1.le hx.2 (by omega : d₁ ≠ 0)] }; have h1y1 : 0 < 1 - y ^ d₁ := by { linarith [pow_lt_one₀ hy.1.le hy.2 (by omega : d₁ ≠ 0)] }; have h1xC : 0 < 1 - x ^ dCod := by { linarith [pow_lt_one₀ hx.1.le hx.2 (by omega : dCod ≠ 0)] }
  have h1yC : 0 < 1 - y ^ dCod := by { linarith [pow_lt_one₀ hy.1.le hy.2 (by omega : dCod ≠ 0)] }; have hnum : 2 * x ^ ((r + 1) * d₁) < 2 * y ^ ((r + 1) * d₁) := by { linarith [pow_lt_pow_left₀ hxy hx.1.le (by positivity : (r + 1) * d₁ ≠ 0)] }
  have hden : (1 - y ^ d₁) * (1 - y ^ dCod) ≤ (1 - x ^ d₁) * (1 - x ^ dCod) :=
    mul_le_mul (by linarith [pow_lt_pow_left₀ hxy hx.1.le (by omega : d₁ ≠ 0)]) (by linarith [pow_lt_pow_left₀ hxy hx.1.le (by omega : dCod ≠ 0)]) h1yC.le h1x1.le
  unfold trivTailBound; exact (div_lt_div_of_pos_right hnum (mul_pos h1x1 h1xC)).trans_le
    (div_le_div_of_nonneg_left (by have := pow_nonneg hy.1.le ((r + 1) * d₁); linarith) (mul_pos h1y1 h1yC) hden)

/-! ## 2. Flat `48`-Bit Dyadic Binary-Powering Certificate Checker -/
private abbrev Chain := ℕ × ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ
private def dval (m e : ℕ) : ℝ := (m : ℝ) / (2 : ℝ) ^ e
private def expSteps : ℕ → List (ℕ × ℕ × ℕ) → ℕ | k, [] => k | k, (b, _, _) :: xs => expSteps (2 * k + b) xs
private def chkSteps (isHi : Bool) (bm be pm pe : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ → Bool
  | [], (fm, fe) => decide (pm = fm ∧ pe = fe)
  | (b, sm, se) :: xs, fin =>
    let rm := if b = 0 then pm * pm else pm * pm * bm; let re := if b = 0 then 2 * pe else 2 * pe + be
    decide ((b = 0 ∨ b = 1) ∧ se ≤ re ∧ re - se ≤ 120 ∧
      (if isHi then rm ≤ sm * 2 ^ (re - se) else sm * 2 ^ (re - se) ≤ rm)) && chkSteps isHi bm be sm se xs fin
private def chkHi (num den n : ℕ) (c : Chain) : Bool :=
  decide (num * 2 ^ c.2.1 ≤ c.1 * den ∧ expSteps 1 c.2.2.1 = n) && chkSteps true c.1 c.2.1 c.1 c.2.1 c.2.2.1 c.2.2.2
private def chkLo (num den n : ℕ) (c : Chain) : Bool :=
  decide (c.1 * den ≤ num * 2 ^ c.2.1 ∧ expSteps 1 c.2.2.1 = n) && chkSteps false c.1 c.2.1 c.1 c.2.1 c.2.2.1 c.2.2.2
private def dLt (m1 e1 m2 e2 : ℕ) : Bool :=
  if e1 ≤ e2 then if e2 - e1 ≤ 64 then decide (m1 * 2 ^ (e2 - e1) < m2) else false
  else if e1 - e2 ≤ 64 then decide (m1 < m2 * 2 ^ (e1 - e2)) else decide (m1 < 2 ^ 64 ∧ 1 ≤ m2)
private lemma dval_lt_of_dLt {m1 e1 m2 e2 : ℕ} (h : dLt m1 e1 m2 e2 = true) : dval m1 e1 < dval m2 e2 := by
  unfold dval; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; have hnat : m1 * 2 ^ e2 < m2 * 2 ^ e1 := by
    unfold dLt at h
    by_cases hle : e1 ≤ e2
    · rw [ite_eq_left hle] at h
      by_cases h1 : e2 - e1 ≤ 64
      · rw [ite_eq_left h1] at h
        have := Nat.mul_lt_mul_of_pos_right (of_decide_eq_true h) (Nat.pow_pos (by decide : 0 < 2) (n := e1))
        rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at this
      · rw [ite_eq_right h1] at h; cases h
    · rw [ite_eq_right hle] at h
      by_cases h2 : e1 - e2 ≤ 64
      · rw [ite_eq_left h2] at h
        have := Nat.mul_lt_mul_of_pos_right (of_decide_eq_true h) (Nat.pow_pos (by decide : 0 < 2) (n := e2))
        rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at this
      · rw [ite_eq_right h2] at h; obtain ⟨ha, hb⟩ := of_decide_eq_true h
        have hpw : 2 ^ 64 ≤ m2 * 2 ^ (e1 - e2) :=
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 64 ≤ e1 - e2)).trans (by simpa using Nat.mul_le_mul_right (2 ^ (e1 - e2)) hb)
        have := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ha hpw) (Nat.pow_pos (by decide : 0 < 2) (n := e2))
        rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at this
  exact_mod_cast hnat
private lemma chkSteps_hi_sound {x : ℝ} {bm be : ℕ} (hx : 0 ≤ x) (hb : x ≤ dval bm be) : ∀ st k pm pe fm fe, x ^ k ≤ dval pm pe → chkSteps true bm be pm pe st (fm, fe) = true → x ^ expSteps k st ≤ dval fm fe
  | [], _, _, _, _, _, hp, hc => by obtain ⟨rfl, rfl⟩ := of_decide_eq_true hc; exact hp
  | (b, sm, se) :: xs, k, pm, pe, fm, fe, hp, hc => by
    have ⟨hh, ht⟩ := (Bool.and_eq_true _ _).mp hc; obtain ⟨hb01, hse, _, hstep⟩ := of_decide_eq_true hh; refine chkSteps_hi_sound hx hb xs (2 * k + b) sm se fm fe ?_ ht
    rcases hb01 with rfl | rfl
    · simp only [↓reduceIte, add_zero] at hse hstep ⊢
      have hr : (pm : ℝ) * pm ≤ sm * (2 : ℝ) ^ (2 * pe - se) := by { exact_mod_cast hstep }; have h2e : (2 : ℝ) ^ (2 * pe) = (2 : ℝ) ^ (2 * pe - se) * (2 : ℝ) ^ se := by { rw [← pow_add, Nat.sub_add_cancel hse] }
      calc x ^ (2 * k) = x ^ k * x ^ k := by rw [← pow_add, two_mul]
        _ ≤ dval pm pe * dval pm pe := mul_le_mul hp hp (pow_nonneg hx _) (by unfold dval; positivity)
        _ = ((pm : ℝ) * pm) / (2 : ℝ) ^ (2 * pe) := by unfold dval; rw [div_mul_div_comm, ← pow_add, two_mul]
        _ ≤ dval sm se := by unfold dval; rw [h2e, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ se by positivity]
    · simp only [one_ne_zero, ↓reduceIte] at hse hstep ⊢
      have hr : (pm : ℝ) * pm * bm ≤ sm * (2 : ℝ) ^ (2 * pe + be - se) := by { exact_mod_cast hstep }; have h2e : (2 : ℝ) ^ (2 * pe + be) = (2 : ℝ) ^ (2 * pe + be - se) * (2 : ℝ) ^ se := by { rw [← pow_add, Nat.sub_add_cancel hse] }
      calc x ^ (2 * k + 1) = x ^ k * x ^ k * x := by rw [pow_succ, two_mul, pow_add]
        _ ≤ dval pm pe * dval pm pe * dval bm be := mul_le_mul (mul_le_mul hp hp (pow_nonneg hx _) (by unfold dval; positivity)) hb hx (by unfold dval; positivity)
        _ = ((pm : ℝ) * pm * bm) / (2 : ℝ) ^ (2 * pe + be) := by unfold dval; rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, two_mul]
        _ ≤ dval sm se := by unfold dval; rw [h2e, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ se by positivity]
private lemma chkSteps_lo_sound {x : ℝ} {bm be : ℕ} (hb : dval bm be ≤ x) : ∀ st k pm pe fm fe, dval pm pe ≤ x ^ k → chkSteps false bm be pm pe st (fm, fe) = true → dval fm fe ≤ x ^ expSteps k st
  | [], _, _, _, _, _, hp, hc => by obtain ⟨rfl, rfl⟩ := of_decide_eq_true hc; exact hp
  | (b, sm, se) :: xs, k, pm, pe, fm, fe, hp, hc => by
    have ⟨hh, ht⟩ := (Bool.and_eq_true _ _).mp hc; obtain ⟨hb01, hse, _, hstep⟩ := of_decide_eq_true hh; refine chkSteps_lo_sound hb xs (2 * k + b) sm se fm fe ?_ ht
    rcases hb01 with rfl | rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hse hstep ⊢
      have hr : (sm : ℝ) * (2 : ℝ) ^ (2 * pe - se) ≤ pm * pm := by { exact_mod_cast hstep }; have h2e : (2 : ℝ) ^ (2 * pe) = (2 : ℝ) ^ (2 * pe - se) * (2 : ℝ) ^ se := by { rw [← pow_add, Nat.sub_add_cancel hse] }
      calc dval sm se ≤ ((pm : ℝ) * pm) / (2 : ℝ) ^ (2 * pe) := by unfold dval; rw [h2e, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ se by positivity]
        _ = dval pm pe * dval pm pe := by unfold dval; rw [div_mul_div_comm, ← pow_add, two_mul]
        _ ≤ x ^ k * x ^ k := mul_le_mul hp hp (by unfold dval; positivity) ((by unfold dval; positivity : 0 ≤ dval pm pe).trans hp)
        _ = x ^ (2 * k) := by rw [← pow_add, two_mul]
    · simp only [Bool.false_eq_true, one_ne_zero, ↓reduceIte] at hse hstep ⊢
      have hr : (sm : ℝ) * (2 : ℝ) ^ (2 * pe + be - se) ≤ pm * pm * bm := by { exact_mod_cast hstep }; have h2e : (2 : ℝ) ^ (2 * pe + be) = (2 : ℝ) ^ (2 * pe + be - se) * (2 : ℝ) ^ se := by { rw [← pow_add, Nat.sub_add_cancel hse] }
      calc dval sm se ≤ ((pm : ℝ) * pm * bm) / (2 : ℝ) ^ (2 * pe + be) := by unfold dval; rw [h2e, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ se by positivity]
        _ = dval pm pe * dval pm pe * dval bm be := by unfold dval; rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, two_mul]
        _ ≤ x ^ k * x ^ k * x := mul_le_mul (mul_le_mul hp hp (by unfold dval; positivity) ((by unfold dval; positivity : 0 ≤ dval pm pe).trans hp)) hb (by unfold dval; positivity) (mul_nonneg ((by unfold dval; positivity : 0 ≤ dval pm pe).trans hp) ((by unfold dval; positivity : 0 ≤ dval pm pe).trans hp))
        _ = x ^ (2 * k + 1) := by rw [pow_succ, two_mul, pow_add]
private lemma pow_le_chkHi {num den n : ℕ} {c : Chain} (hden : 0 < den) (hc : chkHi num den n c = true) : ((num : ℝ) / den) ^ n ≤ dval c.2.2.2.1 c.2.2.2.2 := by
  rcases c with ⟨bm, be, st, fm, fe⟩; have ⟨h0, hs⟩ := (Bool.and_eq_true _ _).mp hc; obtain ⟨hb, hexp⟩ := of_decide_eq_true h0
  have hbr : (num : ℝ) / den ≤ dval bm be := by unfold dval; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden) (by positivity)]; exact_mod_cast hb
  rw [← hexp]; exact chkSteps_hi_sound (by positivity) hbr st 1 bm be fm fe (by simpa using hbr) hs
private lemma le_pow_chkLo {num den n : ℕ} {c : Chain} (hden : 0 < den) (hc : chkLo num den n c = true) : dval c.2.2.2.1 c.2.2.2.2 ≤ ((num : ℝ) / den) ^ n := by
  rcases c with ⟨bm, be, st, fm, fe⟩; have ⟨h0, hs⟩ := (Bool.and_eq_true _ _).mp hc; obtain ⟨hb, hexp⟩ := of_decide_eq_true h0
  have hbr : dval bm be ≤ (num : ℝ) / den := by unfold dval; rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hden)]; exact_mod_cast hb
  rw [← hexp]; exact chkSteps_lo_sound hbr st 1 bm be fm fe (by simpa using hbr) hs
private lemma dval_two_inv (u : ℕ) : dval (2 ^ 48) (u + 48) = (2 : ℝ)⁻¹ ^ u := by unfold dval; rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, inv_pow]; field_simp [show (2 : ℝ) ^ 48 ≠ 0 by positivity, show (2 : ℝ) ^ u ≠ 0 by positivity]
private lemma twin_lo_ch {p u v a D : ℕ} {c1 c2 c3 : Chain} (hp : 0 < p) (hv : 0 < v) (huv : u ≤ v) (hD : 0 < D) (hDa : D < a)
    (hc1 : chkHi D a v c1 = true) (hc2 : chkHi (a - D) D v c2 = true) (hc3 : chkLo 1 p (v - u) c3 = true)
    (h1 : dLt c1.2.2.2.1 c1.2.2.2.2 (2 ^ 48) (u + 48) = true) (h2 : dLt c2.2.2.2.1 c2.2.2.2.2 c3.2.2.2.1 c3.2.2.2.2 = true) :
    (2 : ℝ) ^ ((u : ℝ) / v) - 1 < (p : ℝ) ^ ((u : ℝ) / v - 1) := by
  have ha_pos : 0 < a := lt_trans hD hDa; have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv; have h1r : ((D : ℝ) / a) ^ v < (2 : ℝ)⁻¹ ^ u := (pow_le_chkHi ha_pos hc1).trans_lt ((dval_lt_of_dLt h1).trans_eq (dval_two_inv u)); have h2r : (((a - D : ℕ) : ℝ) / D) ^ v < ((1 : ℝ) / p) ^ (v - u) := (pow_le_chkHi hD hc2).trans_lt ((dval_lt_of_dLt h2).trans_le (le_pow_chkLo hp hc3))
  have ht_pos : (0 : ℝ) < (a : ℝ) / D := div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hD)
  have ht_gt2 : (2 : ℝ) ^ ((u : ℝ) / v) < (a : ℝ) / D := by
    have hpow : (2 : ℝ) ^ u < ((a : ℝ) / D) ^ v := by
      rw [inv_pow, div_pow] at h1r; rw [div_pow, lt_div_iff₀ (by positivity)]; have hm := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) ^ v)).mp h1r) (by positivity : (0 : ℝ) < (2 : ℝ) ^ u); rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ u ≠ 0), one_mul] at hm
    have hr := Real.rpow_lt_rpow (by positivity) hpow (inv_pos.mpr hv_pos)
    rwa [← Real.rpow_natCast (2 : ℝ) u, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ((a : ℝ) / D) v,
      ← Real.rpow_mul ht_pos.le, mul_inv_cancel₀ hv_pos.ne', Real.rpow_one, ← div_eq_mul_inv] at hr
  have htm1_pos : (0 : ℝ) < (a : ℝ) / D - 1 := by linarith [(one_lt_div (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hDa : (D : ℝ) < a)]
  have htm1_lt : (a : ℝ) / D - 1 < (p : ℝ) ^ ((u : ℝ) / v - 1) := by
    rw [show (((a - D : ℕ) : ℝ) / D) = (a : ℝ) / D - 1 by rw [Nat.cast_sub hDa.le, sub_div, div_self (Nat.cast_pos.mpr hD).ne']] at h2r
    have hr := Real.rpow_lt_rpow (pow_nonneg htm1_pos.le v) h2r (inv_pos.mpr hv_pos); rw [← Real.rpow_natCast _ v, ← Real.rpow_mul htm1_pos.le, mul_inv_cancel₀ hv_pos.ne', Real.rpow_one] at hr
    exact hr.trans_eq (by have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp; rw [one_div, inv_pow, ← Real.rpow_natCast (p : ℝ) (v - u), ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul hp_pos.le, Nat.cast_sub huv]; congr 1; field_simp [hv_pos.ne']; ring)
  linarith
private lemma twin_hi_ch {p u v b D : ℕ} {c1 c2 c3 : Chain} (hp : 0 < p) (hv : 0 < v) (huv : u ≤ v) (hD : 0 < D) (hDb : D < b)
    (hc1 : chkLo D b v c1 = true) (hc2 : chkHi 1 p (v - u) c2 = true) (hc3 : chkLo (b - D) D v c3 = true)
    (h1 : dLt (2 ^ 48) (u + 48) c1.2.2.2.1 c1.2.2.2.2 = true) (h2 : dLt c2.2.2.2.1 c2.2.2.2.2 c3.2.2.2.1 c3.2.2.2.2 = true) :
    (p : ℝ) ^ ((u : ℝ) / v - 1) < (2 : ℝ) ^ ((u : ℝ) / v) - 1 := by
  have hb_pos : 0 < b := lt_trans hD hDb; have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv; have h1r : (2 : ℝ)⁻¹ ^ u < ((D : ℝ) / b) ^ v := (dval_two_inv u).symm.trans_lt ((dval_lt_of_dLt h1).trans_le (le_pow_chkLo hb_pos hc1)); have h2r : ((1 : ℝ) / p) ^ (v - u) < (((b - D : ℕ) : ℝ) / D) ^ v := (pow_le_chkHi hp hc2).trans_lt ((dval_lt_of_dLt h2).trans_le (le_pow_chkLo hD hc3))
  have ht_pos : (0 : ℝ) < (b : ℝ) / D := div_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hD)
  have ht_lt2 : (b : ℝ) / D < (2 : ℝ) ^ ((u : ℝ) / v) := by
    have hpow : ((b : ℝ) / D) ^ v < (2 : ℝ) ^ u := by
      rw [inv_pow, div_pow] at h1r; rw [div_pow, div_lt_iff₀ (by positivity)]; have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1r (by positivity : (0 : ℝ) < (2 : ℝ) ^ u)) (by positivity : (0 : ℝ) < (b : ℝ) ^ v)
      rw [mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ u ≠ 0), one_mul] at hm; linarith [show (2 : ℝ) ^ u * ((D : ℝ) ^ v / (b : ℝ) ^ v) * (b : ℝ) ^ v = (2 : ℝ) ^ u * (D : ℝ) ^ v by field_simp [show (b : ℝ) ^ v ≠ 0 by positivity]]
    have hr := Real.rpow_lt_rpow (pow_nonneg ht_pos.le v) hpow (inv_pos.mpr hv_pos)
    rwa [← Real.rpow_natCast _ v, ← Real.rpow_mul ht_pos.le, mul_inv_cancel₀ hv_pos.ne', Real.rpow_one, ← Real.rpow_natCast (2 : ℝ) u, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at hr
  have htm1_gt : (p : ℝ) ^ ((u : ℝ) / v - 1) < (b : ℝ) / D - 1 := by
    rw [show (((b - D : ℕ) : ℝ) / D) = (b : ℝ) / D - 1 by rw [Nat.cast_sub hDb.le, sub_div, div_self (Nat.cast_pos.mpr hD).ne']] at h2r
    have htm1_nn : (0 : ℝ) ≤ (b : ℝ) / D - 1 := by { linarith [(one_lt_div (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hDb : (D : ℝ) < b)] }; have hr := Real.rpow_lt_rpow (by positivity) h2r (inv_pos.mpr hv_pos)
    rw [← Real.rpow_natCast _ v, ← Real.rpow_mul htm1_nn, mul_inv_cancel₀ hv_pos.ne', Real.rpow_one] at hr; exact (by have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp; rw [one_div, inv_pow, ← Real.rpow_natCast (p : ℝ) (v - u), ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul hp_pos.le, Nat.cast_sub huv]; congr 1; field_simp [hv_pos.ne']; ring :
      (p : ℝ) ^ ((u : ℝ) / v - 1) = (((1 : ℝ) / p) ^ (v - u)) ^ (v : ℝ)⁻¹).trans_lt hr
  linarith
private lemma w_lo_lt_rpow_ch {wl D u v : ℕ} {c : Chain} (hD : 0 < D) (hv : 0 < v) (hc : chkHi wl D v c = true) (h : dLt c.2.2.2.1 c.2.2.2.2 (2 ^ 48) (u + 48) = true) : (wl : ℝ) / D < (2 : ℝ) ^ (-((u : ℝ) / v)) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv; have hr := Real.rpow_lt_rpow (by positivity) ((pow_le_chkHi hD hc).trans_lt ((dval_lt_of_dLt h).trans_eq (dval_two_inv u))) (inv_pos.mpr hv_pos); rw [← Real.rpow_natCast _ v, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hv_pos.ne', Real.rpow_one] at hr
  exact hr.trans_eq (by rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) u, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; field_simp [hv_pos.ne'])
private lemma rpow_lt_w_hi_ch {wh D u v : ℕ} {c : Chain} (hD : 0 < D) (hv : 0 < v) (hc : chkLo wh D v c = true) (h : dLt (2 ^ 48) (u + 48) c.2.2.2.1 c.2.2.2.2 = true) : (2 : ℝ) ^ (-((u : ℝ) / v)) < (wh : ℝ) / D := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv; have hr := Real.rpow_lt_rpow (by positivity) ((dval_two_inv u).symm.trans_lt ((dval_lt_of_dLt h).trans_le (le_pow_chkLo hD hc))) (inv_pos.mpr hv_pos); rw [← Real.rpow_natCast _ v, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hv_pos.ne', Real.rpow_one] at hr
  exact (by rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) u, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; field_simp [hv_pos.ne'] :
    (2 : ℝ) ^ (-((u : ℝ) / v)) = ((2 : ℝ)⁻¹ ^ u) ^ (v : ℝ)⁻¹).trans_lt hr
private def ordOfTwoCheck (p d : ℕ) : Bool := decide (2 ^ d % p = 1) && (List.range (d - 1)).all fun k => decide (2 ^ (k + 1) % p ≠ 1)
private lemma orderOf_two_mod_p_eq_of_check {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hchk : ordOfTwoCheck p d = true) : orderOf (2 : ZMod p) = d := by
  have : NeZero p := ⟨hp.pos.ne'⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩; have h1 : 2 ^ d % p = 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hchk).1
  have hlt : ∀ m, 0 < m → m < d → 2 ^ m % p ≠ 1 := fun m hm0 hmd => by
    simpa [Nat.sub_add_cancel hm0] using of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hchk).2 (m - 1) (List.mem_range.mpr (by omega)))
  have hpow : ∀ k : ℕ, (2 : ZMod p) ^ k = 1 ↔ 2 ^ k % p = 1 := fun k => by
    have hc : (2 : ZMod p) ^ k = ((2 ^ k : ℕ) : ZMod p) := by push_cast; rfl
    exact ⟨fun h => by have := congrArg ZMod.val h; rwa [hc, ZMod.val_natCast, ZMod.val_one] at this,
      fun h => ZMod.val_injective p (by rw [hc, ZMod.val_natCast, h, ZMod.val_one])⟩
  exact (orderOf_eq_iff hd).mpr ⟨(hpow d).mpr h1, fun m hmd hm0 => mt (hpow m).mp (hlt m hm0 hmd)⟩
/-- `orderOf (2 : ZMod p)` and `orderOf (2 : ZMod (p ^ 3))` for `p ∈ {7, 11, 13, 19, 23, 29}`. -/
lemma orders_two_mod_p_and_p3_six : (orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod (7 ^ 3)) = 147) ∧ (orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod (11 ^ 3)) = 1210) ∧
    (orderOf (2 : ZMod 13) = 12 ∧ orderOf (2 : ZMod (13 ^ 3)) = 2028) ∧ (orderOf (2 : ZMod 19) = 18 ∧ orderOf (2 : ZMod (19 ^ 3)) = 6498) ∧
    (orderOf (2 : ZMod 23) = 11 ∧ orderOf (2 : ZMod (23 ^ 3)) = 5819) ∧ (orderOf (2 : ZMod 29) = 28 ∧ orderOf (2 : ZMod (29 ^ 3)) = 23548) := by
  have mk : ∀ {p d : ℕ}, p.Prime → p % 2 = 1 → ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) → 0 < d → ordOfTwoCheck p d = true → orderOf (2 : ZMod p) = d ∧ orderOf (2 : ZMod (p ^ 3)) = p ^ 2 * d :=
    fun hp hodd hnw hd hc => let h1 := orderOf_two_mod_p_eq_of_check hp hd hc; ⟨h1, by rw [ord_two_mod_prime_pow_eq_of_non_wieferich hp hodd hnw 2, h1]⟩
  exact ⟨mk (by decide) (by decide) (by decide) (by decide) (by decide), mk (by decide) (by decide) (by decide) (by decide) (by decide),
    mk (by decide) (by decide) (by decide) (by decide) (by decide), mk (by decide) (by decide) (by decide) (by decide) (by decide),
    mk (by decide) (by decide) (by decide) (by decide) (by decide), mk (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ## 3. Exact `v = 200` / `v = 1000` Twin-Root Brackets & Sharp `r_min_mu` Bounds -/
private def twinBracket (p uLo uHi v : ℕ) : Prop :=
  (2 : ℝ) ^ ((uLo : ℝ) / v) - 1 < (p : ℝ) ^ ((uLo : ℝ) / v - 1) ∧ (p : ℝ) ^ ((uHi : ℝ) / v - 1) < (2 : ℝ) ^ ((uHi : ℝ) / v) - 1
/-- Exact certified twin-root brackets: `v = 200` for `p ∈ {7, 11, 13, 19}` and tightened `v = 1000` for `p ∈ {23, 29}`. -/
theorem twin_root_exact_nat_bracket_p7_to_p29 : twinBracket 7 74 76 200 ∧ twinBracket 11 38 40 200 ∧ twinBracket 13 30 32 200 ∧
    twinBracket 19 19 21 200 ∧ twinBracket 23 77 79 1000 ∧ twinBracket 29 59 61 1000 :=
  ⟨⟨twin_lo_ch (p:=7) (u:=74) (v:=200) (a:=12924) (D:=10000) (c1:=(217792461088407,48,[(1,521565594600113,50),(0,483223540240675,51),(0,414788185741222,53),(1,472950854944954,58),(0,397339958612199,67),(0,560899034631547,86),(0,558855587674503,123)],558855587674503,123)) (c2:=(82303283190196,48,[(1,450351766618077,54),(0,360274856518613,59),(0,461135031455865,70),(1,441798059396693,93),(0,346719142794932,137),(0,427086504758920,226),(0,324012607939024,403)],324012607939024,403)) (c3:=(40210710958665,48,[(1,420160898180333,57),(1,358387971459104,68),(1,521505634710637,91),(1,552128505779883,136),(1,309437186370560,225),(0,340177210165850,402)],340177210165850,402)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=7) (u:=76) (v:=200) (b:=13013) (D:=10000) (c1:=(216302909944406,48,[(1,510937164897313,50),(0,463730008123704,51),(0,381997581006051,53),(1,398385941040116,58),(0,281928006306519,67),(0,282381765046468,86),(0,283291474654698,124)],283291474654698,124)) (c2:=(40210710958666,48,[(1,420160898180365,57),(1,358387971459168,68),(1,521505634710838,91),(1,552128505780323,136),(0,541515076149346,223),(0,520896353068125,397)],520896353068125,397)) (c3:=(84808410482920,48,[(1,492739253110596,54),(0,431285179224950,59),(0,330414639327431,69),(1,467452937138675,92),(0,388155727008364,135),(0,535269138912723,222),(0,508949417849834,395)],508949417849834,395)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩,
   ⟨twin_lo_ch (p:=11) (u:=38) (v:=200) (a:=11408) (D:=10000) (c1:=(246734727130660,48,[(1,379176357273614,49),(0,510790378581616,50),(0,463463597902260,51),(1,334465985498989,53),(0,397433181319009,58),(0,561162258397546,68),(0,559380240349999,87)],559380240349999,87)) (c2:=(39631676720861,48,[(1,402270066476788,57),(0,287452206718867,65),(0,293556365518364,82),(1,344854465620258,119),(0,422505061899279,190),(0,317098396128504,331),(0,357230308719884,614)],357230308719884,614)) (c3:=(25588634246423,48,[(0,297758653049282,55),(1,458159069455228,66),(0,372874589736370,83),(0,493953179411712,118),(0,433412849522587,187),(1,485356751977113,329),(0,418458470878442,609)],418458470878442,609)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=11) (u:=40) (v:=200) (b:=11486) (D:=10000) (c1:=(245059182231112,48,[(1,371503878111257,49),(0,490328245389916,50),(0,427074887858143,51),(1,282078166174945,53),(0,282682648249803,58),(0,283895501317210,68),(0,286336841057810,88)],286336841057810,88)) (c2:=(25588634246424,48,[(0,297758653049306,55),(1,458159069455320,66),(0,372874589736520,83),(0,493953179412110,118),(0,433412849523287,187),(0,333682766985347,325),(0,395574023254843,602)],395574023254843,602)) (c3:=(41827181539203,48,[(1,472896588626635,57),(0,397248782375052,65),(0,560641649011235,82),(1,331878965971956,117),(0,391308845076617,186),(0,544000799021645,324),(0,525689481876036,599)],525689481876036,599)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩,
   ⟨twin_lo_ch (p:=13) (u:=30) (v:=200) (a:=11096) (D:=10000) (c1:=(253672473603692,48,[(1,412069474043683,49),(0,301627614331746,49),(0,323223111306918,50),(1,334501887641771,52),(0,397518508193813,56),(0,561403241607063,64),(0,559860779402255,79)],559860779402255,79)) (c2:=(30849657447488,48,[(1,379464725713326,58),(0,511567599164273,68),(0,464875086895764,87),(1,336591619532547,128),(0,402500853409801,208),(0,287782130562452,367),(0,294230612038377,686)],294230612038377,686)) (c3:=(21651921285435,48,[(0,426376296082410,56),(1,397459560481003,67),(0,561236753845236,86),(1,344325395674000,126),(0,421209655975675,204),(1,387885441864336,363),(0,534523948695277,678)],534523948695277,678)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=13) (u:=32) (v:=200) (b:=11172) (D:=10000) (c1:=(251946810517952,48,[(1,403716971252026,49),(0,289523770072913,49),(0,297802719150414,50),(1,282024344708760,52),(0,282574784934316,56),(0,283678890442739,64),(0,285900060542671,80)],285900060542671,80)) (c2:=(21651921285436,48,[(0,426376296082451,56),(1,397459560481099,67),(0,561236753845508,86),(1,344325395674351,126),(0,421209655976535,204),(0,315156921516062,359),(0,352869325508754,670)],352869325508754,670)) (c3:=(32988867270488,48,[(1,464004917871242,58),(0,382450629048310,67),(0,519650042674328,86),(1,449748522939143,126),(0,359310330619317,203),(0,458669240152299,358),(0,373705460997597,667)],373705460997597,667)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩,
   ⟨twin_lo_ch (p:=19) (u:=19) (v:=200) (a:=10681) (D:=10000) (c1:=(263528674010539,48,[(1,461991560763044,49),(0,379138857582493,49),(0,510689351532385,50),(1,433742423984738,51),(0,334190435971771,53),(0,396778601068357,58),(0,559315290138907,68)],559315290138907,68)) (c2:=(19168445913996,48,[(1,364117100360541,60),(0,471023265813274,72),(0,394107709911045,95),(1,300626436611300,145),(0,321080955208715,242),(0,366259839515738,436),(0,476583288538614,824)],476583288538614,824)) (c3:=(14814472458455,48,[(0,399211047301508,57),(1,476794999197195,70),(1,340063466523211,95),(0,410847040881574,142),(1,504994812005775,240),(0,453006095129545,431),(1,306976185345485,817)],306976185345485,817)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=19) (u:=21) (v:=200) (b:=10754) (D:=10000) (c1:=(261739796085787,48,[(1,452647046652610,49),(0,363956596138113,49),(0,470608099591776,50),(1,365829712154160,51),(0,475464568320644,54),(0,401574872427688,59),(0,286459528391904,69)],286459528391904,69)) (c2:=(14814472458456,48,[(0,399211047301563,57),(1,476794999197360,70),(1,340063466523471,95),(0,410847040882203,142),(0,299840669629359,235),(1,537944737969688,427),(1,432884386371521,809)],432884386371521,809)) (c3:=(21223213243983,48,[(1,494212558873219,60),(0,433868147361264,71),(0,334384199076068,93),(1,479228933807989,142),(0,407958770762814,235),(0,295639705858097,421),(0,310517249885798,794)],310517249885798,794)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩,
   ⟨twin_lo_ch (p:=23) (u:=77) (v:=1000) (a:=10549) (D:=10000) (c1:=(266826217376677,48,[(1,479552225221676,49),(1,387249389025480,49),(1,505045374878920,50),(1,429516366121554,51),(0,327709963638983,53),(1,361683092507066,58),(0,464747029857460,68),(0,383674961599445,87),(0,522982461455739,126)],522982461455739,126)) (c2:=(15452976221416,48,[(1,381545880462263,61),(1,454303489816854,78),(1,322043609378461,111),(1,323654691109658,178),(0,372155138980504,308),(1,432215737537344,572),(0,331842009471029,1095),(0,391221701256124,2142),(0,543758529878375,4236)],543758529878375,4236)) (c3:=(12238042465680,48,[(1,379032301999391,62),(1,355062495400264,80),(0,447888395313578,112),(0,356344313446349,175),(1,313828239238532,306),(1,486817734304917,569),(0,420981483333400,1089),(1,438004268441851,2134),(1,474142669361967,4224)],474142669361967,4224)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=23) (u:=79) (v:=1000) (b:=10562) (D:=10000) (c1:=(266497800331997,48,[(1,477783665608761,49),(1,383925223237911,49),(1,495800928687393,50),(1,413426890630229,51),(0,303618097590038,53),(1,310076857822888,58),(0,341585098899043,68),(0,414531981327105,88),(0,305243410179967,127)],305243410179967,127)) (c2:=(12238042465681,48,[(1,379032301999485,62),(1,355062495400470,80),(0,447888395314098,112),(0,356344313447178,175),(1,313828239240019,306),(1,486817734309571,569),(0,420981483341450,1089),(0,314815567954639,2129),(1,489885687718195,4215)],489885687718195,4215)) (c3:=(15818893691138,48,[(1,409297113823907,61),(1,535172600792344,78),(1,457482254043441,111),(1,334298952036922,177),(0,397036321448440,306),(1,503589867484531,568),(0,450488987683228,1087),(0,360494439675313,2125),(0,461697315176997,4202)],461697315176997,4202)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩,
   ⟨twin_lo_ch (p:=29) (u:=59) (v:=1000) (a:=10418) (D:=10000) (c1:=(270181394423744,48,[(1,497870883098657,49),(1,422648484308462,49),(1,304582180237419,49),(1,316362382269366,50),(0,355573906017343,52),(1,431157177375448,56),(0,330218539805507,63),(0,387403119472940,78),(0,533195450377964,108)],533195450377964,108)) (c2:=(11765654026506,48,[(1,336812791255440,62),(1,539092911318149,81),(1,345265925204785,117),(1,283246081988547,190),(0,285028331468108,332),(1,386066865202225,621),(0,529523534023728,1194),(0,498081883444319,2339),(0,440688485908397,4629)],440688485908397,4629)) (c3:=(9706033679677,48,[(1,378177540565521,63),(1,560665269922281,83),(0,558389858612827,117),(1,305581628796591,189),(0,331752871780031,330),(1,431461024627301,617),(1,364892833479316,1190),(0,473032386326237,2332),(1,438595270902224,4620)],438595270902224,4620)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=29) (u:=61) (v:=1000) (b:=10431) (D:=10000) (c1:=(269844671374418,48,[(1,496011734846313,49),(1,418975057960711,49),(1,298937643361906,49),(1,304365536683470,50),(0,329117639525892,52),(1,368923722269197,56),(0,483541075101923,64),(0,415333494371458,79),(0,306424950385785,109)],306424950385785,109)) (c2:=(9706033679678,48,[(1,378177540565639,63),(1,560665269922690,83),(0,558389858613643,117),(1,305581628797516,189),(0,331752871782040,330),(1,431461024632572,617),(0,330684130348738,1185),(1,428685600129184,2327),(1,360213498891604,4610)],360213498891604,4610)) (c3:=(12131571496229,48,[(1,369225376188152,62),(1,333995445200635,80),(1,546598637876797,117),(1,365986069739099,189),(0,475871087399584,330),(1,554799548670254,616),(0,546767145701063,1183),(0,531049536110983,2317),(0,500956804578738,4585)],500956804578738,4585)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩⟩
private lemma r_min_mu_lt_cert {p r d₁ dCod k wlN whN D aN bN cN : ℕ} {ca cb cc : Chain}
    (hp : 1 ≤ p) (hd₁ : 1 ≤ d₁) (hk : 1 ≤ k) (hge : k ≤ dCod) (hD : 0 < D) (hwl0 : 0 < wlN) (hwh1 : whN < D)
    (hca : chkHi whN D ((r + 1) * d₁) ca = true) (hcb : chkHi whN D d₁ cb = true) (hcc : chkHi whN D k cc = true)
    (ha : dLt ca.2.2.2.1 ca.2.2.2.2 ((aN * 281474976710656) / 10000) 48 = true) (hb : dLt cb.2.2.2.1 cb.2.2.2.2 ((bN * 281474976710656) / 10000) 48 = true)
    (hc : dLt cc.2.2.2.1 cc.2.2.2.2 ((cN * 281474976710656) / 10000) 48 = true) (hb_lt : bN < 10000) (hc_lt : cN < 10000)
    (hineq : 2 * ((aN : ℝ) / 10000) / ((1 - (bN : ℝ) / 10000) * (1 - (cN : ℝ) / 10000)) < muMargin p ((wlN : ℝ) / D)) :
    ∀ w : ℝ, (wlN : ℝ) / D ≤ w → w ≤ (whN : ℝ) / D → trivTailBound r d₁ dCod w < muMargin p w := by
  intro w hw_l hw_h
  have rat_le : ∀ n : ℕ, dval ((n * 281474976710656) / 10000) 48 ≤ (n : ℝ) / 10000 := fun n => by { unfold dval; rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast Nat.div_mul_le_self (n * 281474976710656) 10000 }; have hA := (pow_le_chkHi hD hca).trans ((dval_lt_of_dLt ha).le.trans (rat_le aN)); have hB := (pow_le_chkHi hD hcb).trans ((dval_lt_of_dLt hb).le.trans (rat_le bN))
  have hC := (pow_le_chkHi hD hcc).trans ((dval_lt_of_dLt hc).le.trans (rat_le cN)); have hwlR0 : 0 < (wlN : ℝ) / D := div_pos (Nat.cast_pos.mpr hwl0) (Nat.cast_pos.mpr hD); have hwhR1 : (whN : ℝ) / D < 1 := (div_lt_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hwh1)
  have hw0 : 0 < w := lt_of_lt_of_le hwlR0 hw_l; have hw1 : w < 1 := lt_of_le_of_lt hw_h hwhR1; have h1B : 0 < 1 - (bN : ℝ) / 10000 := by { linarith [show (bN : ℝ) < 10000 by exact_mod_cast hb_lt] }; have h1C : 0 < 1 - (cN : ℝ) / 10000 := by { linarith [show (cN : ℝ) < 10000 by exact_mod_cast hc_lt] }
  have h1bw : 0 < 1 - ((whN : ℝ) / D) ^ d₁ := by { linarith }; have h1cw : 0 < 1 - ((whN : ℝ) / D) ^ k := by { linarith }; have h1dw : 0 < 1 - w ^ d₁ := by { linarith [pow_lt_one₀ hw0.le hw1 (by omega : d₁ ≠ 0)] }
  have hmono_mu := (muMargin_strictMono_on_unit hp).monotoneOn ⟨hwlR0, lt_of_le_of_lt hw_l hw1⟩ ⟨hw0, hw1⟩ hw_l
  have hstep1 : trivTailBound r d₁ dCod w ≤ trivTailBound r d₁ k w := by
    unfold trivTailBound; exact div_le_div_of_nonneg_left (by positivity) (mul_pos h1dw (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : k ≠ 0)]))
      (mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_of_le_one hw0.le hw1.le hge]) h1dw.le)
  have hstep2 := (trivTailBound_strictMono_on_unit (r := r) hd₁ hk).monotoneOn ⟨hw0, hw1⟩ ⟨lt_of_lt_of_le hw0 hw_h, hwhR1⟩ hw_h
  have htop : trivTailBound r d₁ k ((whN : ℝ) / D) ≤ 2 * ((aN : ℝ) / 10000) / ((1 - (bN : ℝ) / 10000) * (1 - (cN : ℝ) / 10000)) := by
    unfold trivTailBound; exact (div_le_div_of_nonneg_right (by linarith) (mul_pos h1bw h1cw).le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos h1B h1C) (mul_le_mul (by linarith) (by linarith) h1C.le h1bw.le))
  linarith
private lemma r_min_mu_gt_cert {p r d₁ dCod wlN whN D aN bN : ℕ} {ca cb : Chain}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hd₁ : 1 ≤ d₁) (hdCod : 1 ≤ dCod) (hD : 0 < D) (hwl0 : 0 < wlN) (hwl1 : wlN < D) (hwh1 : whN < D)
    (hca : chkLo wlN D (r * d₁) ca = true) (hcb : chkLo wlN D d₁ cb = true)
    (ha : dLt ((aN * 281474976710656 + 9999) / 10000) 48 ca.2.2.2.1 ca.2.2.2.2 = true) (hb : dLt ((bN * 281474976710656 + 9999) / 10000) 48 cb.2.2.2.1 cb.2.2.2.2 = true)
    (hineq : muMargin p ((whN : ℝ) / D) < 2 * ((aN : ℝ) / 10000) / (1 - (bN : ℝ) / 10000)) :
    ∀ w : ℝ, (wlN : ℝ) / D ≤ w → w ≤ (whN : ℝ) / D → muMargin p w < trivTailBound (r - 1) d₁ dCod w := by
  intro w hw_l hw_h; have rat_ge : ∀ n : ℕ, (n : ℝ) / 10000 ≤ dval ((n * 281474976710656 + 9999) / 10000) 48 := fun n => by
    unfold dval; rw [div_le_div_iff₀ (by positivity) (by positivity)]; have hnat : n * 281474976710656 ≤ 10000 * ((n * 281474976710656 + 9999) / 10000) := by
      have h1 := Nat.div_add_mod (n * 281474976710656 + 9999) 10000; have h2 := Nat.mod_lt (n * 281474976710656 + 9999) (by decide : 0 < 10000); omega
    have h2 : (2 : ℝ) ^ 48 = 281474976710656 := by norm_num
    rw [h2]; exact_mod_cast (by linarith : n * 281474976710656 ≤ ((n * 281474976710656 + 9999) / 10000) * 10000)
  have hA := (rat_ge aN).trans ((dval_lt_of_dLt ha).le.trans (le_pow_chkLo hD hca)); have hB := (rat_ge bN).trans ((dval_lt_of_dLt hb).le.trans (le_pow_chkLo hD hcb)); have hwlR0 : 0 < (wlN : ℝ) / D := div_pos (Nat.cast_pos.mpr hwl0) (Nat.cast_pos.mpr hD)
  have hwlR1 : (wlN : ℝ) / D < 1 := (div_lt_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hwl1); have hwhR1 : (whN : ℝ) / D < 1 := (div_lt_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hwh1); have hw0 : 0 < w := lt_of_lt_of_le hwlR0 hw_l; have hw1 : w < 1 := lt_of_le_of_lt hw_h hwhR1; have h1bw : 0 < 1 - ((wlN : ℝ) / D) ^ d₁ := by { linarith [pow_lt_one₀ hwlR0.le hwlR1 (by omega : d₁ ≠ 0)] }
  have h1B : 0 < 1 - (bN : ℝ) / 10000 := by { linarith }; have hmono_mu := (muMargin_strictMono_on_unit hp).monotoneOn ⟨hw0, hw1⟩ ⟨lt_of_lt_of_le hw0 hw_h, hwhR1⟩ hw_h
  have hdrop : 2 * ((wlN : ℝ) / D) ^ (r * d₁) / (1 - ((wlN : ℝ) / D) ^ d₁) ≤ trivTailBound (r - 1) d₁ dCod ((wlN : ℝ) / D) := by
    unfold trivTailBound; rw [Nat.sub_add_cancel hr]
    have h1C : 0 < 1 - ((wlN : ℝ) / D) ^ dCod := by linarith [pow_lt_one₀ hwlR0.le hwlR1 (by omega : dCod ≠ 0)]
    calc 2 * ((wlN : ℝ) / D) ^ (r * d₁) / (1 - ((wlN : ℝ) / D) ^ d₁) = 2 * ((wlN : ℝ) / D) ^ (r * d₁) / ((1 - ((wlN : ℝ) / D) ^ d₁) * 1) := by rw [mul_one]
      _ ≤ 2 * ((wlN : ℝ) / D) ^ (r * d₁) / ((1 - ((wlN : ℝ) / D) ^ d₁) * (1 - ((wlN : ℝ) / D) ^ dCod)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos h1bw h1C) (mul_le_mul_of_nonneg_left (by linarith [pow_pos hwlR0 dCod]) h1bw.le)
  have hbot : 2 * ((aN : ℝ) / 10000) / (1 - (bN : ℝ) / 10000) ≤ 2 * ((wlN : ℝ) / D) ^ (r * d₁) / (1 - ((wlN : ℝ) / D) ^ d₁) :=
    (div_le_div_of_nonneg_right (by linarith) h1B.le).trans (div_le_div_of_nonneg_left (by positivity) h1bw (by linarith))
  have hmono_t := (trivTailBound_strictMono_on_unit (r := r - 1) hd₁ hdCod).monotoneOn ⟨hwlR0, hwlR1⟩ ⟨hw0, hw1⟩ hw_l; linarith
/-- Certified `r_min_mu = 1` upper bounds for `p ∈ {11, 13, 19, 29}`. -/
theorem r_min_mu_triv1_lt_mu_p11_p13_p19_p29 : (∀ w : ℝ, (2 : ℝ) ^ (-((40 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((38 : ℝ) / 200)) → trivTailBound 1 (orderOf (2 : ZMod 11)) (orderOf (2 : ZMod (11 ^ 3))) w < muMargin 11 w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((32 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((30 : ℝ) / 200)) → trivTailBound 1 (orderOf (2 : ZMod 13)) (orderOf (2 : ZMod (13 ^ 3))) w < muMargin 13 w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((21 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((19 : ℝ) / 200)) → trivTailBound 1 (orderOf (2 : ZMod 19)) (orderOf (2 : ZMod (19 ^ 3))) w < muMargin 19 w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((61 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((59 : ℝ) / 1000)) → trivTailBound 1 (orderOf (2 : ZMod 29)) (orderOf (2 : ZMod (29 ^ 3))) w < muMargin 29 w) := by
  have hO := orders_two_mod_p_and_p3_six; refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hwl hwh; rw [hO.2.1.1]; exact r_min_mu_lt_cert (p:=11) (r:=1) (d₁:=10) (dCod:=orderOf (2 : ZMod (11 ^ 3))) (k:=32) (wlN:=870) (whN:=877) (D:=1000) (aN:=726) (bN:=2693) (cN:=151) (ca:=(246853554575246,48,[(0,432981134724983,49),(1,292057090467998,49),(0,303037041123249,50),(0,326250842493656,52)],326250842493656,52)) (cb:=(246853554575246,48,[(0,432981134724983,49),(1,292057090467998,49),(0,303037041123249,50)],303037041123249,50)) (cc:=(246853554575246,48,[(0,432981134724983,49),(0,333018347169894,49),(0,394000279697224,50),(0,551509843665666,52),(0,540302216585302,55)],540302216585302,55))
      (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=870) (D:=1000) (u:=40) (v:=200) (c:=(244883229738271,48,[(1,370704233177796,49),(0,488219699320559,50),(0,423409706948265,51),(1,554116498627174,54),(0,545421652821501,59),(0,528439122445225,69),(0,496043927943432,89)],496043927943432,89)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=877) (D:=1000) (u:=38) (v:=200) (c:=(246853554575245,48,[(1,379724455153806,49),(0,512268136680855,50),(0,466149152804140,51),(1,338516314789023,53),(0,407117167989457,58),(0,294421178054015,67),(0,307962828879887,86)],307962828879887,86)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.1.1]; exact r_min_mu_lt_cert (p:=13) (r:=1) (d₁:=12) (dCod:=orderOf (2 : ZMod (13 ^ 3))) (k:=32) (wlN:=895) (whN:=902) (D:=1000) (aN:=843) (bN:=2902) (cN:=370) (ca:=(253890428993012,48,[(1,413132537180863,49),(0,303185908872012,49),(0,326571464407792,50),(0,378893081764353,52)],378893081764353,52)) (cb:=(253890428993012,48,[(1,413132537180863,49),(0,303185908872012,49),(0,326571464407792,50)],326571464407792,50)) (cc:=(253890428993012,48,[(0,458018333903395,49),(0,372645548537140,49),(0,493346536403813,50),(0,432348921076267,51),(0,332046549466391,53)],332046549466391,53)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=895) (D:=1000) (u:=32) (v:=200) (c:=(251920104156038,48,[(1,403588602863184,49),(0,289339681744595,49),(0,297424134857009,50),(1,562555860141738,53),(0,562162042747280,57),(0,561375234841312,65),(0,559804921161946,81)],559804921161946,81)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=902) (D:=1000) (u:=30) (v:=200) (c:=(253890428993011,48,[(1,413132537180857,49),(0,303185908872002,49),(0,326571464407770,50),(1,341761559751398,52),(0,414960381518299,56),(0,305874646908343,63),(0,332389403543599,78)],332389403543599,78)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.2.1.1]; exact r_min_mu_lt_cert (p:=19) (r:=1) (d₁:=18) (dCod:=orderOf (2 : ZMod (19 ^ 3))) (k:=32) (wlN:=929) (whN:=937) (D:=1000) (aN:=962) (bN:=3101) (cN:=1248) (ca:=(263742053177885,48,[(0,494252607655358,49),(0,433938467690569,49),(1,313419566452773,49),(0,348989547075875,50),(0,432698158079690,52)],432698158079690,52)) (cb:=(263742053177885,48,[(0,494252607655358,49),(0,433938467690569,49),(1,313419566452773,49),(0,348989547075875,50)],348989547075875,50)) (cc:=(263742053177885,48,[(0,494252607655358,49),(0,433938467690569,49),(0,334492600269768,49),(0,397496434470778,50),(0,561340895249109,52)],561340895249109,52)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=929) (D:=1000) (u:=21) (v:=200) (c:=(261490253364200,48,[(1,451353619507388,49),(0,361879574914817,49),(0,465252109693384,50),(1,357209194238772,51),(0,453320611088916,54),(0,365040578099547,59),(0,473415524237636,70)],473415524237636,70)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=937) (D:=1000) (u:=19) (v:=200) (c:=(263742053177884,48,[(1,463114693373064,49),(0,380984522539810,49),(0,515673571097206,50),(1,442608297242712,51),(0,347992043693233,53),(0,430228164112353,58),(0,328797030838298,67)],328797030838298,67)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.2.2.2.1]; exact r_min_mu_lt_cert (p:=29) (r:=1) (d₁:=28) (dCod:=orderOf (2 : ZMod (29 ^ 3))) (k:=64) (wlN:=958) (whN:=960) (D:=1000) (aN:=1018) (bN:=3190) (cN:=735) (ca:=(270215977642230,48,[(1,498062089990160,49),(1,423027322799555,49),(0,317882814888576,49),(0,358999884047807,50),(0,457876995861067,52)],457876995861067,52)) (cb:=(270215977642230,48,[(1,498062089990160,49),(1,423027322799555,49),(0,317882814888576,49),(0,358999884047807,50)],358999884047807,50)) (cc:=(270215977642230,48,[(0,518814677073083,49),(0,478139606390556,49),(0,406106229887577,49),(0,292960802201317,49),(0,304915316556415,50),(0,330307693270622,52)],330307693270622,52)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.2.2.2.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=958) (D:=1000) (u:=61) (v:=1000) (c:=(269653027688809,48,[(1,494955682607587,49),(1,416896597919401,49),(1,295768843862353,49),(1,297735461961988,50),(0,314935296720330,52),(1,337573535323333,56),(0,404852655402599,64),(0,291154962515591,79),(0,301167845142399,110)],301167845142399,110)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=960) (D:=1000) (u:=59) (v:=1000) (c:=(270215977642229,48,[(1,498062089990153,49),(1,423027322799541,49),(1,305167502293011,49),(1,317620121412873,50),(0,358406785232745,52),(1,438110727262269,56),(0,340955724706536,63),(0,413005829394418,78),(0,302999963099941,107)],302999963099941,107)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
/-- Certified `r_min_mu = 3` upper bound for `p = 23` on the tightened `v = 1000` bracket. -/
theorem r_min_mu_triv3_lt_mu_p23 : ∀ w : ℝ, (2 : ℝ) ^ (-((79 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) → trivTailBound 3 (orderOf (2 : ZMod 23)) (orderOf (2 : ZMod (23 ^ 3))) w < muMargin 23 w := by
  have hO := orders_two_mod_p_and_p3_six
  intro w hwl hwh; rw [hO.2.2.2.2.1.1]
  exact r_min_mu_lt_cert (p:=23) (r:=3) (d₁:=11) (dCod:=orderOf (2 : ZMod (23 ^ 3))) (k:=64) (wlN:=946) (whN:=949) (D:=1000) (aN:=1001) (bN:=5624) (cN:=352) (ca:=(267119752898413,48,[(0,506993291001189,49),(1,433312132960648,49),(1,316517789645215,49),(0,355923330495119,50),(0,450062803703367,52)],450062803703367,52)) (cb:=(267119752898413,48,[(0,506993291001189,49),(1,433312132960648,49),(1,316517789645215,49)],316517789645215,49)) (cc:=(267119752898413,48,[(0,506993291001189,49),(0,456598664868964,49),(0,370339031903414,49),(0,487258228613847,50),(0,421743673498839,51),(0,315956551830779,53)],315956551830779,53)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=946) (D:=1000) (u:=79) (v:=1000) (c:=(266275327968281,48,[(1,476588102808126,49),(1,381687328627550,49),(1,489628658065138,50),(1,402860796753296,51),(0,288297068992273,53),(1,558678288982866,59),(0,554439037935635,69),(0,546056794069814,89),(0,529670569359914,129)],529670569359914,129)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=949) (D:=1000) (u:=77) (v:=1000) (c:=(267119752898412,48,[(1,481136633160123,49),(1,390241340256481,49),(1,513443865767976,50),(1,444408507374891,51),(0,350828559851341,53),(1,414969618875425,58),(0,305888265099013,67),(0,332419001570670,86),(0,392583361748823,124)],392583361748823,124)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
/-- Certified `r_min_mu = 4` upper bound for `p = 7` on the exact `v = 200` bracket. -/
theorem r_min_mu_triv4_lt_mu_p7 : ∀ w : ℝ, (2 : ℝ) ^ (-((76 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((74 : ℝ) / 200)) → trivTailBound 4 (orderOf (2 : ZMod 7)) (orderOf (2 : ZMod (7 ^ 3))) w < muMargin 7 w := by
  have hO := orders_two_mod_p_and_p3_six
  intro w hwl hwh; rw [hO.1.1]
  exact r_min_mu_lt_cert (p:=7) (r:=4) (d₁:=3) (dCod:=orderOf (2 : ZMod (7 ^ 3))) (k:=32) (wlN:=768) (whN:=774) (D:=1000) (aN:=216) (bN:=4638) (cN:=4) (ca:=(217861631974048,48,[(1,522062700145941,50),(1,374728309310444,51),(1,386130561083199,54)],386130561083199,54)) (cb:=(217861631974048,48,[(1,522062700145941,50)],522062700145941,50)) (cc:=(217861631974048,48,[(0,337249806295827,49),(0,404076529912960,50),(0,290039711406286,51),(0,298865054278401,54),(0,317329525035006,60)],317329525035006,60)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=768) (D:=1000) (u:=76) (v:=200) (c:=(216172782113784,48,[(1,510015580149924,50),(0,462058643783194,51),(0,379248970529682,53),(1,392437273097559,58),(0,547142822839846,68),(0,531779542330134,87),(0,502335029823170,125)],502335029823170,125)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=774) (D:=1000) (u:=74) (v:=200) (c:=(217861631974047,48,[(1,522062700145933,50),(0,484145102468258,51),(0,416371790812775,53),(1,476720431574437,58),(0,403699065075566,67),(0,289498087978199,85),(0,297749888542259,122)],297749888542259,122)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
/-- Sharp lower bounds `muMargin p w < trivTailBound (r - 1) d₁ dCod w` across all six primes. -/
theorem r_min_mu_sharp_prev_gt_mu_hi_all_six : (∀ w : ℝ, (2 : ℝ) ^ (-((76 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((74 : ℝ) / 200)) → muMargin 7 w < trivTailBound 3 (orderOf (2 : ZMod 7)) (orderOf (2 : ZMod (7 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((40 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((38 : ℝ) / 200)) → muMargin 11 w < trivTailBound 0 (orderOf (2 : ZMod 11)) (orderOf (2 : ZMod (11 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((32 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((30 : ℝ) / 200)) → muMargin 13 w < trivTailBound 0 (orderOf (2 : ZMod 13)) (orderOf (2 : ZMod (13 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((21 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((19 : ℝ) / 200)) → muMargin 19 w < trivTailBound 0 (orderOf (2 : ZMod 19)) (orderOf (2 : ZMod (19 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((79 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) → muMargin 23 w < trivTailBound 2 (orderOf (2 : ZMod 23)) (orderOf (2 : ZMod (23 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((61 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((59 : ℝ) / 1000)) → muMargin 29 w < trivTailBound 0 (orderOf (2 : ZMod 29)) (orderOf (2 : ZMod (29 ^ 3))) w) := by
  have hO := orders_two_mod_p_and_p3_six; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hwl hwh; rw [hO.1.1]; exact r_min_mu_gt_cert (p:=7) (r:=4) (d₁:=3) (dCod:=orderOf (2 : ZMod (7 ^ 3))) (wlN:=768) (whN:=774) (D:=1000) (aN:=419) (bN:=4527) (ca:=(216172782113783,48,[(1,510015580149915,50),(0,462058643783177,51),(0,379248970529653,53)],379248970529653,53)) (cb:=(216172782113783,48,[(1,510015580149915,50)],510015580149915,50)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=768) (D:=1000) (u:=76) (v:=200) (c:=(216172782113784,48,[(1,510015580149924,50),(0,462058643783194,51),(0,379248970529682,53),(1,392437273097559,58),(0,547142822839846,68),(0,531779542330134,87),(0,502335029823170,125)],502335029823170,125)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=774) (D:=1000) (u:=74) (v:=200) (c:=(217861631974047,48,[(1,522062700145933,50),(0,484145102468258,51),(0,416371790812775,53),(1,476720431574437,58),(0,403699065075566,67),(0,289498087978199,85),(0,297749888542259,122)],297749888542259,122)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.1.1]; exact r_min_mu_gt_cert (p:=11) (r:=1) (d₁:=10) (dCod:=orderOf (2 : ZMod (11 ^ 3))) (wlN:=870) (whN:=877) (D:=1000) (aN:=2482) (bN:=2482) (ca:=(244883229738270,48,[(0,426096819744588,49),(1,561172068184535,50),(0,559399797791308,51)],559399797791308,51)) (cb:=(244883229738270,48,[(0,426096819744588,49),(1,561172068184535,50),(0,559399797791308,51)],559399797791308,51)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=870) (D:=1000) (u:=40) (v:=200) (c:=(244883229738271,48,[(1,370704233177796,49),(0,488219699320559,50),(0,423409706948265,51),(1,554116498627174,54),(0,545421652821501,59),(0,528439122445225,69),(0,496043927943432,89)],496043927943432,89)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=877) (D:=1000) (u:=38) (v:=200) (c:=(246853554575245,48,[(1,379724455153806,49),(0,512268136680855,50),(0,466149152804140,51),(1,338516314789023,53),(0,407117167989457,58),(0,294421178054015,67),(0,307962828879887,86)],307962828879887,86)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.1.1]; exact r_min_mu_gt_cert (p:=13) (r:=1) (d₁:=12) (dCod:=orderOf (2 : ZMod (13 ^ 3))) (wlN:=895) (whN:=902) (D:=1000) (aN:=2639) (bN:=2639) (ca:=(251920104156037,48,[(1,403588602863178,49),(0,289339681744586,49),(0,297424134856990,50)],297424134856990,50)) (cb:=(251920104156037,48,[(1,403588602863178,49),(0,289339681744586,49),(0,297424134856990,50)],297424134856990,50)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=895) (D:=1000) (u:=32) (v:=200) (c:=(251920104156038,48,[(1,403588602863184,49),(0,289339681744595,49),(0,297424134857009,50),(1,562555860141738,53),(0,562162042747280,57),(0,561375234841312,65),(0,559804921161946,81)],559804921161946,81)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=902) (D:=1000) (u:=30) (v:=200) (c:=(253890428993011,48,[(1,413132537180857,49),(0,303185908872002,49),(0,326571464407770,50),(1,341761559751398,52),(0,414960381518299,56),(0,305874646908343,63),(0,332389403543599,78)],332389403543599,78)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.2.1.1]; exact r_min_mu_gt_cert (p:=19) (r:=1) (d₁:=18) (dCod:=orderOf (2 : ZMod (19 ^ 3))) (wlN:=929) (whN:=937) (D:=1000) (aN:=2654) (bN:=2654) (ca:=(261490253364199,48,[(0,485848890750680,49),(0,419307512522355,49),(1,290142409588847,49),(0,299076737924587,50)],299076737924587,50)) (cb:=(261490253364199,48,[(0,485848890750680,49),(0,419307512522355,49),(1,290142409588847,49),(0,299076737924587,50)],299076737924587,50)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=929) (D:=1000) (u:=21) (v:=200) (c:=(261490253364200,48,[(1,451353619507388,49),(0,361879574914817,49),(0,465252109693384,50),(1,357209194238772,51),(0,453320611088916,54),(0,365040578099547,59),(0,473415524237636,70)],473415524237636,70)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=937) (D:=1000) (u:=19) (v:=200) (c:=(263742053177884,48,[(1,463114693373064,49),(0,380984522539810,49),(0,515673571097206,50),(1,442608297242712,51),(0,347992043693233,53),(0,430228164112353,58),(0,328797030838298,67)],328797030838298,67)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.2.2.1.1]; exact r_min_mu_gt_cert (p:=23) (r:=3) (d₁:=11) (dCod:=orderOf (2 : ZMod (23 ^ 3))) (wlN:=946) (whN:=949) (D:=1000) (aN:=1599) (bN:=5428) (ca:=(266275327968280,48,[(0,503792920515984,49),(0,450852345256479,49),(0,361076212881647,49),(0,463188710529580,50),(1,360526572787207,51)],360526572787207,51)) (cb:=(266275327968280,48,[(0,503792920515984,49),(1,426506318612628,49),(1,305683704600321,49)],305683704600321,49)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=946) (D:=1000) (u:=79) (v:=1000) (c:=(266275327968281,48,[(1,476588102808126,49),(1,381687328627550,49),(1,489628658065138,50),(1,402860796753296,51),(0,288297068992273,53),(1,558678288982866,59),(0,554439037935635,69),(0,546056794069814,89),(0,529670569359914,129)],529670569359914,129)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=949) (D:=1000) (u:=77) (v:=1000) (c:=(267119752898412,48,[(1,481136633160123,49),(1,390241340256481,49),(1,513443865767976,50),(1,444408507374891,51),(0,350828559851341,53),(1,414969618875425,58),(0,305888265099013,67),(0,332419001570670,86),(0,392583361748823,124)],392583361748823,124)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; rw [hO.2.2.2.2.2.1]; exact r_min_mu_gt_cert (p:=29) (r:=1) (d₁:=28) (dCod:=orderOf (2 : ZMod (29 ^ 3))) (wlN:=958) (whN:=960) (D:=1000) (aN:=3005) (bN:=3005) (ca:=(269653027688808,48,[(1,494955682607580,49),(1,416896597919387,49),(0,308735745159010,49),(0,338636710988599,50)],338636710988599,50)) (cb:=(269653027688808,48,[(1,494955682607580,49),(1,416896597919387,49),(0,308735745159010,49),(0,338636710988599,50)],338636710988599,50)) (by norm_num) (by norm_num) (by norm_num) (by rw [hO.2.2.2.2.2.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=958) (D:=1000) (u:=61) (v:=1000) (c:=(269653027688809,48,[(1,494955682607587,49),(1,416896597919401,49),(1,295768843862353,49),(1,297735461961988,50),(0,314935296720330,52),(1,337573535323333,56),(0,404852655402599,64),(0,291154962515591,79),(0,301167845142399,110)],301167845142399,110)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=960) (D:=1000) (u:=59) (v:=1000) (c:=(270215977642229,48,[(1,498062089990153,49),(1,423027322799541,49),(1,305167502293011,49),(1,317620121412873,50),(0,358406785232745,52),(1,438110727262269,56),(0,340955724706536,63),(0,413005829394418,78),(0,302999963099941,107)],302999963099941,107)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)

/-! ## 4. Exact `DE-0645(a)` Full-Tail Coset-CS Barrier (`p ∈ {7, 11, 13, 19, 23}`) -/

/-- Exact `DE-0645(a)` full-tail off-diagonal coset Cauchy-Schwarz sum bound matching `SB-734`: `pre_eta = 2 / (1 - w ^ dCod)`. -/
def etaCsCosetSumBound (p d₁ dCod : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  (2 / (1 - w ^ dCod)) * ∑ r ∈ Finset.Icc 1 (min (dCod / d₁) 200), w ^ (r * d₁) * (if r ≤ min p 5 then bCoset p r hp_odd w else 1)
/-- Single-lag `r = 1` contribution to `etaCsCosetSumBound`. -/
def etaCsCosetR1Bound (p d₁ dCod : ℕ) [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (w : ℝ) : ℝ :=
  (2 / (1 - w ^ dCod)) * w ^ d₁ * bCoset p 1 hp_odd w
private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, b, e => if e = 0 then 1 else let h := powModAux m f b (e / 2); let s := h * h % m; if e % 2 = 0 then s else s * b % m
private lemma powModAux_eq {m b : ℕ} (hm : 1 < m) : ∀ f e : ℕ, e < 2 ^ f → powModAux m f b e = b ^ e % m
  | 0, 0, _ => by simp [powModAux, Nat.mod_eq_of_lt hm]
  | 0, _ + 1, he => by simp at he
  | f + 1, e, he => by
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp [Nat.mod_eq_of_lt hm]
    · simp only [h0, ↓reduceIte]
      have ih := powModAux_eq (b := b) hm f (e / 2) (by rw [pow_succ] at he; omega)
      by_cases hm2 : e % 2 = 0
      · simp only [hm2, ↓reduceIte]; rw [ih, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
      · simp only [hm2, ↓reduceIte]; rw [ih]
        calc b ^ (e / 2) % m * (b ^ (e / 2) % m) % m * b % m
            = b ^ (e / 2) * b ^ (e / 2) % m * b % m := by rw [← Nat.mul_mod]
          _ = b ^ (e / 2) * b ^ (e / 2) * b % m := by rw [Nat.mod_mul_mod]
          _ = b ^ e % m := by rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
private def qrModP (p d₁ r : ℕ) : ℕ := (powModAux (p * p) 8 2 (r * d₁) - 1) / p
private lemma qrModP_sound {p d₁ r : ℕ} (hp : 1 < p) (he : r * d₁ < 256) (hdvd : p ∣ 2 ^ (r * d₁) - 1) : (((2 ^ (r * d₁) - 1) / p : ℕ) : ZMod p) = (qrModP p d₁ r : ZMod p) := by
  have hp2 : 1 < p * p := by { nlinarith }; have hpm : qrModP p d₁ r = (2 ^ (r * d₁) % (p * p) - 1) / p := by { unfold qrModP; rw [powModAux_eq hp2 8 _ (by omega)] }; rw [hpm]; have hge1 : 1 ≤ 2 ^ (r * d₁) := Nat.one_le_pow _ 2 (by decide)
  have hsplit : p * p * (2 ^ (r * d₁) / (p * p)) + 2 ^ (r * d₁) % (p * p) = 2 ^ (r * d₁) := Nat.div_add_mod _ _
  have hmod1 : 1 ≤ 2 ^ (r * d₁) % (p * p) := by
    by_contra h0; push Not at h0
    have hdp : p ∣ 2 ^ (r * d₁) := ⟨p * (2 ^ (r * d₁) / (p * p)), by
      have hz : 2 ^ (r * d₁) % (p * p) = 0 := by omega
      calc 2 ^ (r * d₁) = p * p * (2 ^ (r * d₁) / (p * p)) + 2 ^ (r * d₁) % (p * p) := hsplit.symm
        _ = p * (p * (2 ^ (r * d₁) / (p * p))) := by rw [hz, add_zero, mul_assoc]⟩
    have h1 := Nat.dvd_sub hdp hdvd; rw [show 2 ^ (r * d₁) - (2 ^ (r * d₁) - 1) = 1 by omega] at h1; have := Nat.le_of_dvd (by decide) h1; omega
  have heq_div : (2 ^ (r * d₁) - 1) / p = p * (2 ^ (r * d₁) / (p * p)) + (2 ^ (r * d₁) % (p * p) - 1) / p := by
    have hsub : 2 ^ (r * d₁) - 1 = p * (p * (2 ^ (r * d₁) / (p * p))) + (2 ^ (r * d₁) % (p * p) - 1) := by
      have hma : p * (p * (2 ^ (r * d₁) / (p * p))) = p * p * (2 ^ (r * d₁) / (p * p)) := by ring
      omega
    rw [hsub, Nat.mul_add_div (by omega)]
  rw [heq_div, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
private lemma bCoset_eq_geom_mul_survSum {p r d₁ : ℕ} [NeZero p] [NeZero (p ^ 1)]
    (hp_odd : p % 2 = 1) (hd₁_eq : ordTwoModPow p 1 hp_odd = d₁) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    bCoset p r hp_odd w = ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) * ∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) := by
  have hd₁_pos : 1 ≤ d₁ := by rw [← hd₁_eq]; exact ordTwoModPow_pos p 1 hp_odd
  have hgeom : ∑ j ∈ Finset.Icc 1 d₁, w ^ (2 * (j - 1)) = (1 - w ^ (2 * d₁)) / (1 - w ^ 2) := by
    have hrew : ∑ j ∈ Finset.Icc 1 d₁, w ^ (2 * (j - 1)) = ∑ t ∈ Finset.range d₁, (w ^ 2) ^ t :=
      Finset.sum_nbij' (fun j => j - 1) (fun t => t + 1) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun t ht => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩) (fun j hj => by have := Finset.mem_Icc.mp hj; omega) (fun _ _ => by omega) (fun _ _ => by rw [pow_mul])
    rw [hrew, geom_sum_eq (by nlinarith : w ^ 2 ≠ 1), ← pow_mul, div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
  unfold bCoset cosetWeightCoeff; have hsum : (∑ s ∈ cosetActiveSet p r hp_odd, if s ∈ cosetActiveSet p r hp_odd then w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) / ∑ j ∈ Finset.Icc 1 (ordTwoModPow p 1 hp_odd), w ^ (2 * (j - 1)) else 0) =
      (∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1))) / ((1 - w ^ (2 * d₁)) / (1 - w ^ 2)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_left hs, hd₁_eq, hgeom]
  rw [hsum]; field_simp [(by nlinarith : 1 - w ^ 2 ≠ 0), (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)] : 1 - w ^ (2 * d₁) ≠ 0)]
private def survPairsList (p d₁ r : ℕ) : List (ℕ × ℕ) :=
  let qr := qrModP p d₁ r
  (List.range d₁).flatMap fun a => (List.range d₁).filterMap fun b =>
    if (2 ^ (b + 1) + qr * 2 ^ (a + b + 2)) % p = 2 ^ (a + 1) % p then some (a, b) else none
private lemma bCoset_sum_eq_exps {p r d₁ : ℕ} [NeZero p] [NeZero (p ^ 1)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hd₁_eq : ordTwoModPow p 1 hp_odd = d₁) (he : r * d₁ < 256) (hdvd : p ∣ 2 ^ (r * d₁) - 1) (w : ℝ) :
    ∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) = (((survPairsList p d₁ r).map fun ab => ab.1 + ab.2).map fun e => w ^ e).sum := by
  have : Fact p.Prime := ⟨hp⟩; have hqr := qrModP_sound hp.one_lt he hdvd
  have hmem : ∀ s σ : ℕ, ((2 : ZMod p) ^ s)⁻¹ + kappaRModP p r hp_odd = ((2 : ZMod p) ^ σ)⁻¹ ↔ (2 ^ σ + qrModP p d₁ r * 2 ^ (s + σ)) % p = 2 ^ s % p := fun s σ => by
    have h2s := (isUnit_two_pow_mod_p hp_odd s).ne_zero; have h2σ := (isUnit_two_pow_mod_p hp_odd σ).ne_zero
    rw [show kappaRModP p r hp_odd = (qrModP p d₁ r : ZMod p) by unfold kappaRModP; rw [hd₁_eq]; exact hqr]
    have hmul : (((2 : ZMod p) ^ s)⁻¹ + (qrModP p d₁ r : ZMod p) = ((2 : ZMod p) ^ σ)⁻¹) ↔ ((2 : ZMod p) ^ σ + (qrModP p d₁ r : ZMod p) * (2 : ZMod p) ^ (s + σ) = (2 : ZMod p) ^ s) :=
      ⟨fun h => by have hm := congrArg (· * ((2 : ZMod p) ^ s * (2 : ZMod p) ^ σ)) h
                   rw [add_mul, ← mul_assoc, inv_mul_cancel₀ h2s, one_mul, mul_left_comm ((2 : ZMod p) ^ σ)⁻¹, inv_mul_cancel₀ h2σ, mul_one, ← pow_add] at hm; exact hm,
       fun h => by
         have h' : (2 : ZMod p) ^ σ + (qrModP p d₁ r : ZMod p) * ((2 : ZMod p) ^ s * (2 : ZMod p) ^ σ) = (2 : ZMod p) ^ s := by rwa [← pow_add]
         have hm := congrArg (· * (((2 : ZMod p) ^ s)⁻¹ * ((2 : ZMod p) ^ σ)⁻¹)) h'; rw [add_mul, mul_assoc (qrModP p d₁ r : ZMod p), mul_mul_mul_comm, mul_inv_cancel₀ h2s, mul_inv_cancel₀ h2σ, mul_one, mul_one,
                     mul_left_comm ((2 : ZMod p) ^ σ), mul_inv_cancel₀ h2σ, mul_one, ← mul_assoc ((2 : ZMod p) ^ s), mul_inv_cancel₀ h2s, one_mul] at hm; exact hm⟩
    rw [hmul]; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff' (2 ^ σ + qrModP p d₁ r * 2 ^ (s + σ)) (2 ^ s) p)
  have hnodup : (survPairsList p d₁ r).Nodup := by
    unfold survPairsList; refine List.nodup_flatMap.mpr ⟨fun a _ => List.Nodup.filterMap (fun b₁ b₂ y h1 h2 => by
      simp only [Option.mem_def] at h1 h2
      by_cases c1 : (2 ^ (b₁ + 1) + qrModP p d₁ r * 2 ^ (a + b₁ + 2)) % p = 2 ^ (a + 1) % p
      · by_cases c2 : (2 ^ (b₂ + 1) + qrModP p d₁ r * 2 ^ (a + b₂ + 2)) % p = 2 ^ (a + 1) % p
        · simp [c1, c2] at h1 h2; exact (Prod.mk.inj (h1.trans h2.symm)).2
        · simp [c2] at h2
      · simp [c1] at h1) List.nodup_range,
      List.Pairwise.imp (fun {a₁ a₂} hne x h1 h2 => by
        obtain ⟨b₁, _, hb1⟩ := List.mem_filterMap.mp h1; obtain ⟨b₂, _, hb2⟩ := List.mem_filterMap.mp h2
        split_ifs at hb1 hb2; exact hne (congrArg Prod.fst ((Option.some.inj hb1).trans (Option.some.inj hb2).symm))) List.nodup_range⟩
  rw [List.map_map, Function.comp_def, ← List.sum_toFinset _ hnodup]; refine Finset.sum_nbij' (fun s => (s - 1, sigmaCoset p r s hp_odd - 1)) (fun ab => ab.1 + 1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs; have hs1 := ((mem_cosetActiveSet_iff hp_odd).mp hs).1; have hσ1 := (sigmaCoset_spec hp_odd hs).1
    rw [hd₁_eq] at hs1 hσ1; have ⟨_, _⟩ := Finset.mem_Icc.mp hs1; have ⟨_, _⟩ := Finset.mem_Icc.mp hσ1; refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s - 1, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ⟨sigmaCoset p r s hp_odd - 1, List.mem_range.mpr (by omega), ?_⟩⟩); have hc := (hmem s (sigmaCoset p r s hp_odd)).mp (sigmaCoset_spec hp_odd hs).2
    rw [show (s - 1) + 1 = s by omega, show (sigmaCoset p r s hp_odd - 1) + 1 = sigmaCoset p r s hp_odd by omega, show (s - 1) + (sigmaCoset p r s hp_odd - 1) + 2 = s + sigmaCoset p r s hp_odd by omega]; simp [hc]
  · intro ab hab; obtain ⟨a, ha, hfb⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hab); obtain ⟨b, hb, hopt⟩ := List.mem_filterMap.mp hfb; split_ifs at hopt with hc
    have : (a, b) = ab := Option.some.inj hopt; subst this
    exact (mem_cosetActiveSet_iff hp_odd).mpr ⟨by rw [hd₁_eq]; exact Finset.mem_Icc.mpr ⟨by omega, by have := List.mem_range.mp ha; omega⟩,
      ⟨b + 1, by rw [hd₁_eq]; exact Finset.mem_Icc.mpr ⟨by omega, by have := List.mem_range.mp hb; omega⟩, (hmem (a + 1) (b + 1)).mpr (by simpa [show (a + 1) + (b + 1) = a + b + 2 by omega] using hc)⟩⟩
  · intro s hs; have := (Finset.mem_Icc.mp ((mem_cosetActiveSet_iff hp_odd).mp hs).1).1; omega
  · intro ab hab; obtain ⟨a, ha, hfb⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hab); obtain ⟨b, hb, hopt⟩ := List.mem_filterMap.mp hfb; split_ifs at hopt with hc
    have : (a, b) = ab := Option.some.inj hopt; subst this; have hσeq := sigmaCoset_eq_of_mem hp_odd (by rw [hd₁_eq]; exact Finset.mem_Icc.mpr ⟨by omega, by have := List.mem_range.mp hb; omega⟩)
      ((hmem (a + 1) (b + 1)).mpr (by simpa [show (a + 1) + (b + 1) = a + b + 2 by omega] using hc)); simp [hσeq]
private def hornerLo (cs : List ℕ) (num den : ℕ) : ℕ := cs.foldl (fun acc c => c * 2 ^ 32 + (acc * num) / den) 0
private def hornerHi (cs : List ℕ) (num den : ℕ) : ℕ := cs.foldl (fun acc c => c * 2 ^ 32 + (acc * num + den - 1) / den) 0
private def toCoeffsDesc (exps : List ℕ) : List ℕ := let md := exps.foldl max 0; (List.range (md + 1)).reverse.map fun d => exps.count d
private def evalDesc (cs : List ℕ) (x : ℝ) : ℝ := cs.foldl (fun a (c : ℕ) => (c : ℝ) + a * x) 0
private lemma foldl_mono {x : ℝ} (hx : 0 ≤ x) : ∀ (cs : List ℕ) {a b : ℝ}, a ≤ b → cs.foldl (fun r (c : ℕ) => (c : ℝ) + r * x) a ≤ cs.foldl (fun r (c : ℕ) => (c : ℝ) + r * x) b
  | [], _, _, h => h
  | _ :: cs, _, _, h => foldl_mono hx cs (by nlinarith)
private lemma hornerLo_le {num den : ℕ} (hden : 0 < den) : ∀ (cs : List ℕ) (acc : ℕ), ((cs.foldl (fun a c => c * 2 ^ 32 + (a * num) / den) acc : ℕ) : ℝ) / (2 : ℝ) ^ 32 ≤ cs.foldl (fun a (c : ℕ) => (c : ℝ) + a * ((num : ℝ) / den)) ((acc : ℝ) / (2 : ℝ) ^ 32)
  | [], _ => le_rfl
  | c :: cs, acc => (hornerLo_le hden cs _).trans <| foldl_mono (by positivity) cs <| by
      rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]; refine add_le_add_right ?_ _; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hr : ((acc * num / den : ℕ) : ℝ) * den ≤ (acc : ℝ) * num := by exact_mod_cast Nat.div_mul_le_self (acc * num) den
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 32 by positivity]
private lemma le_hornerHi {num den : ℕ} (hden : 0 < den) : ∀ (cs : List ℕ) (acc : ℕ), cs.foldl (fun a (c : ℕ) => (c : ℝ) + a * ((num : ℝ) / den)) ((acc : ℝ) / (2 : ℝ) ^ 32) ≤ ((cs.foldl (fun a c => c * 2 ^ 32 + (a * num + den - 1) / den) acc : ℕ) : ℝ) / (2 : ℝ) ^ 32
  | [], _ => le_rfl
  | c :: cs, acc => (foldl_mono (by positivity) cs <| by
      rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]; refine add_le_add_right ?_ _; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; have hnat : acc * num ≤ den * ((acc * num + den - 1) / den) := by { have h1 := Nat.div_add_mod (acc * num + den - 1) den; have h2 := Nat.mod_lt (acc * num + den - 1) hden; omega }
      have hr : (acc : ℝ) * num ≤ (((acc * num + den - 1) / den : ℕ) : ℝ) * den := by exact_mod_cast (by linarith : acc * num ≤ ((acc * num + den - 1) / den) * den)
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 32 by positivity]).trans (le_hornerHi hden cs _)
private lemma evalDesc_eq_sum_pows (exps : List ℕ) (x : ℝ) : (exps.map fun e => x ^ e).sum = evalDesc (toCoeffsDesc exps) x := by
  have hfold : ∀ (ds : List ℕ) (acc : ℝ), ds.foldl (fun a (c : ℕ) => (c : ℝ) + a * x) acc = acc * x ^ ds.length + (ds.reverse.mapIdx fun i (c : ℕ) => (c : ℝ) * x ^ i).sum := by
    intro ds; induction ds using List.reverseRecOn with
    | nil => intro acc; simp
    | append_singleton ds d ih =>
      intro acc; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append, List.length_singleton,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.mapIdx_cons, List.sum_cons]; simp only [pow_zero, mul_one, pow_succ]
      have hsh : ∀ (xs : List ℕ) (k : ℕ), (xs.mapIdx fun i (c : ℕ) => (c : ℝ) * x ^ (i + k)).sum = x ^ k * (xs.mapIdx fun i (c : ℕ) => (c : ℝ) * x ^ i).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons y ys ihy =>
          intro k; simp only [List.mapIdx_cons, List.sum_cons, zero_add, mul_add]; congr 1; · ring
          · have h1 := ihy (k + 1); have h2 := ihy 1
            have hmap : ∀ (zs : List ℕ) (j : ℕ), zs.mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + 1 + j)) = zs.mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + (j + 1))) := fun zs j => by
              congr 1; funext i c; rw [Nat.add_assoc, Nat.add_comm 1 j]
            rw [hmap ys k, hmap ys 0]
            have h2' : (List.mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + 1)) ys).sum = x * (List.mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ i) ys).sum := by simpa using h2
            rw [h1, h2', pow_succ]; ring
      have h1 := hsh ds.reverse 1; simp only [pow_one] at h1
      have h2 : (List.mapIdx (fun i (c : ℕ) => (c : ℝ) * (x ^ i * x)) ds.reverse).sum = (List.mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + 1)) ds.reverse).sum := by rw [show (fun i (c : ℕ) => (c : ℝ) * (x ^ i * x)) = (fun i (c : ℕ) => (c : ℝ) * x ^ (i + 1)) by funext i c; rw [pow_succ]]
      rw [h2, h1]; ring
  unfold evalDesc toCoeffsDesc; dsimp only; rw [hfold, zero_mul, zero_add, List.map_reverse, List.reverse_reverse]; set md := exps.foldl max 0; have hle : ∀ e ∈ exps, e ≤ md := by
    have aux : ∀ (ls : List ℕ) (acc : ℕ), acc ≤ ls.foldl max acc ∧ ∀ e ∈ ls, e ≤ ls.foldl max acc := fun ls => by
      induction ls with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
      | cons l ls ih =>
        intro acc; have ⟨h1, h2⟩ := ih (max acc l); refine ⟨(le_max_left acc l).trans h1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hmem
        · exact (le_max_right acc e).trans h1
        · exact h2 e hmem
    exact (aux exps 0).2
  have hmi : ((List.range (md + 1)).map (fun d => exps.count d)).mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ i) = (List.range (md + 1)).map fun d => (exps.count d : ℝ) * x ^ d := by
    have aux : ∀ (n k : ℕ), ((List.range' k n).map (fun d => exps.count d)).mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + k)) = (List.range' k n).map fun d => (exps.count d : ℝ) * x ^ d := fun n => by
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro k; simp only [List.range'_succ, List.map_cons, List.mapIdx_cons, zero_add]; congr 1; have hcg : (List.map (fun d => exps.count d) (List.range' (k + 1) m)).mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + 1 + k)) =
            (List.map (fun d => exps.count d) (List.range' (k + 1) m)).mapIdx (fun i (c : ℕ) => (c : ℝ) * x ^ (i + (k + 1))) := by
          congr 1; funext i c; rw [Nat.add_assoc, Nat.add_comm 1 k]
        rw [hcg]; exact ih (k + 1)
    simpa [List.range_eq_range'] using aux (md + 1) 0
  rw [hmi, ← List.sum_toFinset _ List.nodup_range]; have hcnt : ∀ (ls : List ℕ), (∀ e ∈ ls, e ∈ Finset.range (md + 1)) → (ls.map fun e => x ^ e).sum = ∑ d ∈ Finset.range (md + 1), (ls.count d : ℝ) * x ^ d := fun ls => by
    induction ls with
    | nil => intro _; simp
    | cons a as ih =>
      intro ha; simp only [List.map_cons, List.sum_cons, ih (fun e he => ha e (List.mem_cons_of_mem _ he))]; rw [show (∑ d ∈ Finset.range (md + 1), ((a :: as).count d : ℝ) * x ^ d) = (∑ d ∈ Finset.range (md + 1), if d = a then x ^ d else 0) + ∑ d ∈ Finset.range (md + 1), (as.count d : ℝ) * x ^ d by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by
          rw [List.count_cons]; by_cases h : a = d
          · subst h; simp; ring
          · have hbeq : (a == d) = false := beq_false_of_ne h; simp [Ne.symm h, hbeq],
        Finset.sum_ite_eq' _ a, ite_eq_left (ha a (by simp))]
  simpa [List.toFinset_range] using hcnt exps fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle e he))
private def hornerHiStep (num den acc c : ℕ) : ℕ := c * 4294967296 + (acc * num + den - 1) / den
private def pairSumTermHiMid (p d₁ whN D mid : ℕ) : Bool :=
  let cs := toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)
  decide ((cs.take (cs.length / 2)).foldl (hornerHiStep whN D) 0 ≤ mid)
private def pairSumTermHiEnd (p d₁ whN D mid s1N : ℕ) : Bool :=
  let cs := toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)
  decide ((cs.drop (cs.length / 2)).foldl (hornerHiStep whN D) mid * 10000 ≤ s1N * 4294967296)
private def pairSumTermLo (p d₁ wlN D r : ℕ) (c : Chain) (lbN : ℕ) : Bool :=
  chkLo wlN D (r * d₁) c && decide (lbN * 2 ^ (c.2.2.2.2 + 32) ≤ c.2.2.2.1 * hornerLo (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) wlN D * 10000)
private lemma list_sum_pow_mono {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw : w1 ≤ w2) : ∀ es : List ℕ, (es.map fun e => w1 ^ e).sum ≤ (es.map fun e => w2 ^ e).sum
  | [] => le_rfl
  | e :: es => by simp only [List.map_cons, List.sum_cons]; exact add_le_add (pow_le_pow_left₀ hw1 hw e) (list_sum_pow_mono hw1 hw es)
private lemma pairSumTerm_ge {p d₁ wlN D r lbN : ℕ} [NeZero p] [NeZero (p ^ 1)] {c : Chain}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hd₁_eq : ordTwoModPow p 1 hp_odd = d₁)
    (hD : 0 < D) (hwl0 : 0 < wlN) (hre : r * d₁ < 256) (hdvd : p ∣ 2 ^ (r * d₁) - 1)
    (hchk : pairSumTermLo p d₁ wlN D r c lbN = true) {w : ℝ} (hwl : (wlN : ℝ) / D ≤ w) :
    (lbN : ℝ) / 10000 ≤ w ^ (r * d₁) * ∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) := by
  have ⟨hc, hlb⟩ := (Bool.and_eq_true _ _).mp hchk; have hwlR : 0 < (wlN : ℝ) / D := div_pos (Nat.cast_pos.mpr hwl0) (Nat.cast_pos.mpr hD)
  have hhl : ((hornerLo (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) wlN D : ℕ) : ℝ) / (2 : ℝ) ^ 32 ≤
      ∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) := by
    have h0 : ((hornerLo (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) wlN D : ℕ) : ℝ) / (2 : ℝ) ^ 32 ≤
        evalDesc (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) ((wlN : ℝ) / D) := by
      simpa [hornerLo, evalDesc] using hornerLo_le hD (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) 0
    refine h0.trans ?_
    rw [← evalDesc_eq_sum_pows, bCoset_sum_eq_exps hp hp_odd hd₁_eq hre hdvd w]; exact list_sum_pow_mono hwlR.le hwl _
  have hprod : (lbN : ℝ) / 10000 ≤ dval c.2.2.2.1 c.2.2.2.2 * (((hornerLo (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) wlN D : ℕ) : ℝ) / (2 : ℝ) ^ 32) := by
    unfold dval; rw [div_mul_div_comm, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity)]; have hlbN : lbN * 2 ^ (c.2.2.2.2 + 32) ≤ c.2.2.2.1 * hornerLo (toCoeffsDesc ((survPairsList p d₁ r).map fun ab => ab.1 + ab.2)) wlN D * 10000 := of_decide_eq_true hlb; exact_mod_cast hlbN
  exact hprod.trans (mul_le_mul ((le_pow_chkLo hD hc).trans (pow_le_pow_left₀ hwlR.le hwl _)) hhl (by positivity) (pow_nonneg (hwlR.le.trans hwl) _))
private lemma de0645_full_gt {p d₁ dCod wlN whN D t1 t2 t3 t4 t5 : ℕ} [NeZero p] [NeZero (p ^ 1)] {c1 c2 c3 c4 c5 : Chain}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hp7 : 7 ≤ p) (hd₁_eq : ordTwoModPow p 1 hp_odd = d₁)
    (hd₁_pos : 1 ≤ d₁) (hq5 : 5 ≤ dCod / d₁) (hD : 0 < D) (hwl0 : 0 < wlN) (hwhD : whN < D)
    (hq : ∀ r ∈ Finset.Icc 1 5, r * d₁ < 256 ∧ p ∣ 2 ^ (r * d₁) - 1)
    (h1 : pairSumTermLo p d₁ wlN D 1 c1 t1 = true) (h2 : pairSumTermLo p d₁ wlN D 2 c2 t2 = true)
    (h3 : pairSumTermLo p d₁ wlN D 3 c3 t3 = true) (h4 : pairSumTermLo p d₁ wlN D 4 c4 t4 = true) (h5 : pairSumTermLo p d₁ wlN D 5 c5 t5 = true)
    (hineq : muMargin p ((whN : ℝ) / D) < 2 * ((1 - ((whN : ℝ) / D) ^ 2) / (1 - ((wlN : ℝ) / D) ^ (2 * d₁))) * (((t1 + t2 + t3 + t4 + t5 : ℕ) : ℝ) / 10000)) :
    ∀ w : ℝ, (wlN : ℝ) / D ≤ w → w ≤ (whN : ℝ) / D → muMargin p w < etaCsCosetSumBound p d₁ dCod hp_odd w := by
  intro w hwl hwh; have hwlR0 : 0 < (wlN : ℝ) / D := div_pos (Nat.cast_pos.mpr hwl0) (Nat.cast_pos.mpr hD); have hwhR1 : (whN : ℝ) / D < 1 := (div_lt_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hwhD); have hw0 : 0 < w := lt_of_lt_of_le hwlR0 hwl; have hw1 : w < 1 := lt_of_le_of_lt hwh hwhR1
  have hmu := (muMargin_strictMono_on_unit hp.one_le).monotoneOn ⟨hw0, hw1⟩ ⟨lt_of_lt_of_le hw0 hwh, hwhR1⟩ hwh; have hdCod_pos : 0 < dCod := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq5); have h1dC : 0 < 1 - w ^ dCod := by { linarith [pow_lt_one₀ hw0.le hw1 hdCod_pos.ne'] }
  have hpre : 2 ≤ 2 / (1 - w ^ dCod) := (le_div_iff₀ h1dC).mpr (by linarith [pow_pos hw0 dCod])
  have hfac : (1 - ((whN : ℝ) / D) ^ 2) / (1 - ((wlN : ℝ) / D) ^ (2 * d₁)) ≤ (1 - w ^ 2) / (1 - w ^ (2 * d₁)) :=
    (div_le_div_of_nonneg_right (by nlinarith) (by linarith [pow_lt_one₀ hwlR0.le (lt_of_le_of_lt (hwl.trans hwh) hwhR1) (by omega : 2 * d₁ ≠ 0)])).trans
      (div_le_div_of_nonneg_left (by nlinarith) (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)]) (by linarith [pow_le_pow_left₀ hwlR0.le hwl (2 * d₁)]))
  have hsum5 : ((t1 + t2 + t3 + t4 + t5 : ℕ) : ℝ) / 10000 ≤ ∑ r ∈ Finset.Icc 1 5, w ^ (r * d₁) * ∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) := by
    rw [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; push_cast
    linarith [pairSumTerm_ge hp hp_odd hd₁_eq hD hwl0 (hq 1 (by decide)).1 (hq 1 (by decide)).2 h1 hwl, pairSumTerm_ge hp hp_odd hd₁_eq hD hwl0 (hq 2 (by decide)).1 (hq 2 (by decide)).2 h2 hwl,
      pairSumTerm_ge hp hp_odd hd₁_eq hD hwl0 (hq 3 (by decide)).1 (hq 3 (by decide)).2 h3 hwl, pairSumTerm_ge hp hp_odd hd₁_eq hD hwl0 (hq 4 (by decide)).1 (hq 4 (by decide)).2 h4 hwl,
      pairSumTerm_ge hp hp_odd hd₁_eq hD hwl0 (hq 5 (by decide)).1 (hq 5 (by decide)).2 h5 hwl]
  have hsub : Finset.Icc 1 5 ⊆ Finset.Icc 1 (min (dCod / d₁) 200) := fun r hr => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩
  have hfull : ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) * ∑ r ∈ Finset.Icc 1 5, w ^ (r * d₁) * ∑ s ∈ cosetActiveSet p r hp_odd, w ^ ((s - 1) + (sigmaCoset p r s hp_odd - 1)) ≤
      ∑ r ∈ Finset.Icc 1 (min (dCod / d₁) 200), w ^ (r * d₁) * (if r ≤ min p 5 then bCoset p r hp_odd w else 1) := by
    rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun r hr => ?_).trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
      mul_nonneg (pow_nonneg hw0.le _) (by split_ifs; exact Finset.sum_nonneg fun _ _ => cosetWeightCoeff_nonneg hp_odd hw0; norm_num))
    rw [ite_eq_left (by have := (Finset.mem_Icc.mp hr).2; omega), bCoset_eq_geom_mul_survSum hp_odd hd₁_eq hw0 hw1]; ring
  have hlb := mul_le_mul hpre ((mul_le_mul hfac hsum5 (by positivity) (div_nonneg (by nlinarith) (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)]))).trans hfull)
    (mul_nonneg (div_nonneg (by nlinarith) (by linarith [pow_lt_one₀ hwlR0.le (lt_of_le_of_lt (hwl.trans hwh) hwhR1) (by omega : 2 * d₁ ≠ 0)])) (by positivity)) (div_nonneg (by norm_num) h1dC.le)
  unfold etaCsCosetSumBound; linarith
private lemma de0645_r1_lo {p d₁ dCod wlN whN D t1 : ℕ} [NeZero p] [NeZero (p ^ 1)] {c1 : Chain}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hd₁_eq : ordTwoModPow p 1 hp_odd = d₁) (hd₁_pos : 1 ≤ d₁) (hdCod_pos : 1 ≤ dCod)
    (hD : 0 < D) (hwl0 : 0 < wlN) (hwhD : whN < D) (hd1_lt : d₁ < 256) (hdvd : p ∣ 2 ^ d₁ - 1) (h1 : pairSumTermLo p d₁ wlN D 1 c1 t1 = true)
    (hineq : muMargin p ((whN : ℝ) / D) < 2 * ((1 - ((whN : ℝ) / D) ^ 2) / (1 - ((wlN : ℝ) / D) ^ (2 * d₁))) * ((t1 : ℝ) / 10000)) :
    ∀ w : ℝ, (wlN : ℝ) / D ≤ w → w ≤ (whN : ℝ) / D → muMargin p w < etaCsCosetR1Bound p d₁ dCod hp_odd w := by
  intro w hwl hwh; have hwlR0 : 0 < (wlN : ℝ) / D := div_pos (Nat.cast_pos.mpr hwl0) (Nat.cast_pos.mpr hD); have hwhR1 : (whN : ℝ) / D < 1 := (div_lt_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hwhD); have hw0 : 0 < w := lt_of_lt_of_le hwlR0 hwl; have hw1 : w < 1 := lt_of_le_of_lt hwh hwhR1
  have hmu := (muMargin_strictMono_on_unit hp.one_le).monotoneOn ⟨hw0, hw1⟩ ⟨lt_of_lt_of_le hw0 hwh, hwhR1⟩ hwh; have h1dC : 0 < 1 - w ^ dCod := by { linarith [pow_lt_one₀ hw0.le hw1 (by omega : dCod ≠ 0)] }; have hpre : 2 ≤ 2 / (1 - w ^ dCod) := (le_div_iff₀ h1dC).mpr (by linarith [pow_pos hw0 dCod])
  have hfac : (1 - ((whN : ℝ) / D) ^ 2) / (1 - ((wlN : ℝ) / D) ^ (2 * d₁)) ≤ (1 - w ^ 2) / (1 - w ^ (2 * d₁)) :=
    (div_le_div_of_nonneg_right (by nlinarith) (by linarith [pow_lt_one₀ hwlR0.le (lt_of_le_of_lt (hwl.trans hwh) hwhR1) (by omega : 2 * d₁ ≠ 0)])).trans
      (div_le_div_of_nonneg_left (by nlinarith) (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)]) (by linarith [pow_le_pow_left₀ hwlR0.le hwl (2 * d₁)]))
  have ht1 := pairSumTerm_ge hp hp_odd hd₁_eq hD hwl0 (by simpa using hd1_lt) (by simpa using hdvd) h1 hwl; simp only [one_mul] at ht1; unfold etaCsCosetR1Bound; rw [bCoset_eq_geom_mul_survSum hp_odd hd₁_eq hw0 hw1]
  have hprod := mul_le_mul (mul_le_mul hpre hfac (div_nonneg (by nlinarith) (by linarith [pow_lt_one₀ hwlR0.le (lt_of_le_of_lt (hwl.trans hwh) hwhR1) (by omega : 2 * d₁ ≠ 0)])) (div_nonneg (by norm_num) h1dC.le)) ht1 (by positivity)
    (mul_nonneg (div_nonneg (by norm_num) h1dC.le) (div_nonneg (by nlinarith) (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)])))
  linarith
private lemma hornerHi_step_mono {num den a b : ℕ} (hab : a ≤ b) : ∀ cs : List ℕ, cs.foldl (hornerHiStep num den) a ≤ cs.foldl (hornerHiStep num den) b
  | [] => hab
  | c :: cs => hornerHi_step_mono (by unfold hornerHiStep; exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right num hab) den) 1)) _) cs
private lemma de0645_r1_hi {p d₁ dCod wlN whN D wkN wd1N wd2N mid s1N : ℕ} [NeZero p] [NeZero (p ^ 1)] {ck cd1 cd2 : Chain}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hd₁_eq : ordTwoModPow p 1 hp_odd = d₁) (_hd₁_pos : 1 ≤ d₁) (hdCod_ge : 128 ≤ dCod)
    (hD : 0 < D) (hwl0 : 0 < wlN) (hwhD : whN < D) (hd1_lt : d₁ < 256) (hdvd : p ∣ 2 ^ d₁ - 1)
    (hck : chkHi whN D 128 ck = true) (hcd1 : chkHi whN D d₁ cd1 = true) (hcd2 : chkHi whN D (2 * d₁) cd2 = true)
    (hk_b : dLt ck.2.2.2.1 ck.2.2.2.2 ((wkN * 281474976710656) / 10000) 48 = true) (hd1_b : dLt cd1.2.2.2.1 cd1.2.2.2.2 ((wd1N * 281474976710656) / 10000) 48 = true)
    (hd2_b : dLt cd2.2.2.2.1 cd2.2.2.2.2 ((wd2N * 281474976710656) / 10000) 48 = true)
    (hmid : pairSumTermHiMid p d₁ whN D mid = true) (hs1_b : pairSumTermHiEnd p d₁ whN D mid s1N = true)
    (hwd2_lt : wd2N < 10000) (hwk_lt : wkN < 10000)
    (hineq : (2 / (1 - (wkN : ℝ) / 10000)) * ((wd1N : ℝ) / 10000) * (((1 - ((wlN : ℝ) / D) ^ 2) / (1 - (wd2N : ℝ) / 10000)) * ((s1N : ℝ) / 10000)) < muMargin p ((wlN : ℝ) / D)) :
    ∀ w : ℝ, (wlN : ℝ) / D ≤ w → w ≤ (whN : ℝ) / D → etaCsCosetR1Bound p d₁ dCod hp_odd w < muMargin p w := by
  intro w hwl hwh
  have rat_le : ∀ n : ℕ, dval ((n * 281474976710656) / 10000) 48 ≤ (n : ℝ) / 10000 := fun n => by { unfold dval; rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast Nat.div_mul_le_self (n * 281474976710656) 10000 }; have hwlR0 : 0 < (wlN : ℝ) / D := div_pos (Nat.cast_pos.mpr hwl0) (Nat.cast_pos.mpr hD); have hwhR1 : (whN : ℝ) / D < 1 := (div_lt_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast hwhD)
  have hw0 : 0 < w := lt_of_lt_of_le hwlR0 hwl; have hw1 : w < 1 := lt_of_le_of_lt hwh hwhR1; have hmu := (muMargin_strictMono_on_unit hp.one_le).monotoneOn ⟨hwlR0, lt_of_le_of_lt hwl hw1⟩ ⟨hw0, hw1⟩ hwl; have hwk := (pow_le_pow_of_le_one hw0.le hw1.le hdCod_ge).trans ((pow_le_pow_left₀ hw0.le hwh 128).trans ((pow_le_chkHi hD hck).trans ((dval_lt_of_dLt hk_b).le.trans (rat_le wkN))))
  have hwd1 := (pow_le_pow_left₀ hw0.le hwh d₁).trans ((pow_le_chkHi hD hcd1).trans ((dval_lt_of_dLt hd1_b).le.trans (rat_le wd1N))); have hwd2 := (pow_le_pow_left₀ hw0.le hwh (2 * d₁)).trans ((pow_le_chkHi hD hcd2).trans ((dval_lt_of_dLt hd2_b).le.trans (rat_le wd2N))); have h1wk : 0 < 1 - (wkN : ℝ) / 10000 := by { linarith [show (wkN : ℝ) < 10000 by exact_mod_cast hwk_lt] }
  have h1wd2 : 0 < 1 - (wd2N : ℝ) / 10000 := by { linarith [show (wd2N : ℝ) < 10000 by exact_mod_cast hwd2_lt] }; have h1dC : 0 < 1 - w ^ dCod := by { linarith }; have h1w2d : 0 < 1 - w ^ (2 * d₁) := by { linarith }
  have hsum : ∑ s ∈ cosetActiveSet p 1 hp_odd, w ^ ((s - 1) + (sigmaCoset p 1 s hp_odd - 1)) ≤ (s1N : ℝ) / 10000 := by
    rw [bCoset_sum_eq_exps hp hp_odd hd₁_eq (by simpa using hd1_lt) (by simpa using hdvd) w]; refine (list_sum_pow_mono hw0.le hwh _).trans ?_; rw [evalDesc_eq_sum_pows]; have h0 : evalDesc (toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)) ((whN : ℝ) / D) ≤
        ((hornerHi (toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)) whN D : ℕ) : ℝ) / (2 : ℝ) ^ 32 := by
      simpa [hornerHi, evalDesc] using le_hornerHi hD (toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)) 0
    have hs1_nat : hornerHi (toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)) whN D * 10000 ≤ s1N * 2 ^ 32 := by {
      set cs := toCoeffsDesc ((survPairsList p d₁ 1).map fun ab => ab.1 + ab.2)
      have hsp : hornerHi cs whN D = (cs.drop (cs.length / 2)).foldl (hornerHiStep whN D) ((cs.take (cs.length / 2)).foldl (hornerHiStep whN D) 0) := by {
        unfold hornerHi hornerHiStep; rw [← List.foldl_append, List.take_append_drop]; norm_num }
      have hm := of_decide_eq_true hmid; have he := of_decide_eq_true hs1_b
      have hle := hsp.le.trans (hornerHi_step_mono hm (cs.drop (cs.length / 2))); exact (Nat.mul_le_mul_right 10000 hle).trans (by simpa using he) }
    exact h0.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hs1_nat))
  unfold etaCsCosetR1Bound; rw [bCoset_eq_geom_mul_survSum hp_odd hd₁_eq hw0 hw1]; have hpre : 2 / (1 - w ^ dCod) ≤ 2 / (1 - (wkN : ℝ) / 10000) := div_le_div_of_nonneg_left (by norm_num) h1wk (by linarith); have hfac : (1 - w ^ 2) / (1 - w ^ (2 * d₁)) ≤ (1 - ((wlN : ℝ) / D) ^ 2) / (1 - (wd2N : ℝ) / 10000) :=
    (div_le_div_of_nonneg_right (by nlinarith) h1w2d.le).trans (div_le_div_of_nonneg_left (by nlinarith) h1wd2 (by linarith))
  have hprod := mul_le_mul (mul_le_mul hpre hwd1 (pow_nonneg hw0.le _) (div_nonneg (by norm_num) h1wk.le))
    (mul_le_mul hfac hsum (Finset.sum_nonneg fun _ _ => pow_nonneg hw0.le _) (div_nonneg (by nlinarith) h1wd2.le))
    (mul_nonneg (div_nonneg (by nlinarith) h1w2d.le) (Finset.sum_nonneg fun _ _ => pow_nonneg hw0.le _)) (mul_nonneg (div_nonneg (by norm_num) h1wk.le) (by positivity))
  linarith
/-- Certified `DE-0645(a)` full-tail barrier: `muMargin < etaCsCosetSumBound` for `p ∈ {7, 11, 13, 19, 23}`. -/
theorem de0645_coset_cs_full_tail_gt_mu_p7_to_p23 : (twinBracket 7 373 374 1000 ∧ ∀ w : ℝ, (2 : ℝ) ^ (-((374 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((373 : ℝ) / 1000)) → muMargin 7 w < etaCsCosetSumBound 7 3 (orderOf (2 : ZMod (7 ^ 3))) (by decide) w) ∧
    (twinBracket 11 195 196 1000 ∧ ∀ w : ℝ, (2 : ℝ) ^ (-((196 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((195 : ℝ) / 1000)) → muMargin 11 w < etaCsCosetSumBound 11 10 (orderOf (2 : ZMod (11 ^ 3))) (by decide) w) ∧
    (twinBracket 13 157 158 1000 ∧ ∀ w : ℝ, (2 : ℝ) ^ (-((158 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((157 : ℝ) / 1000)) → muMargin 13 w < etaCsCosetSumBound 13 12 (orderOf (2 : ZMod (13 ^ 3))) (by decide) w) ∧
    (twinBracket 19 97 98 1000 ∧ ∀ w : ℝ, (2 : ℝ) ^ (-((98 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((97 : ℝ) / 1000)) → muMargin 19 w < etaCsCosetSumBound 19 18 (orderOf (2 : ZMod (19 ^ 3))) (by decide) w) ∧
    (twinBracket 23 77 78 1000 ∧ ∀ w : ℝ, (2 : ℝ) ^ (-((78 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) → muMargin 23 w < etaCsCosetSumBound 23 11 (orderOf (2 : ZMod (23 ^ 3))) (by decide) w) := by
  have hO := orders_two_mod_p_and_p3_six; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨twin_lo_ch (p:=7) (u:=373) (v:=1000) (a:=12951) (D:=10000) (c1:=(217338411482246,48,[(1,518310340255965,50),(1,368473835684966,51),(1,372451918113201,54),(1,380537390032162,60),(0,514463867817802,72),(1,363025110332142,95),(0,468202297311620,142),(0,389401206760238,235),(0,538709698454659,422)],538709698454659,422)) (c2:=(83063265627315,48,[(1,462942864289397,54),(1,449380478148377,61),(1,423436037898521,75),(1,375954292580778,103),(0,502146342675450,158),(1,528713039119098,269),(0,496558310442469,489),(0,437996582415465,929),(0,340778083454345,1809)],340778083454345,1809)) (c3:=(40210710958665,48,[(0,367640785907792,54),(0,480183883634662,60),(1,468098574966984,74),(1,444832794621968,102),(1,401712877913117,158),(0,286656451964331,267),(0,291933309358607,486),(1,346034544208171,927),(1,486173258493620,1809)],486173258493620,1809)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=7) (u:=374) (v:=1000) (b:=12959) (D:=10000) (c1:=(217204241616371,48,[(1,517351024685146,50),(1,366884487815295,51),(1,369017887110536,54),(1,373321974395523,60),(0,495139206316862,72),(1,336057316374034,95),(0,401224013616703,142),(0,285959183626076,235),(0,290514828904846,422)],290514828904846,422)) (c2:=(40210710958666,48,[(0,367640785907812,54),(0,480183883634715,60),(1,468098574967100,74),(1,444832794622200,102),(1,401712877913547,158),(0,286656451964945,267),(0,291933309359859,486),(1,346034544211149,927),(0,425401601189242,1806)],425401601189242,1806)) (c3:=(83288445608683,48,[(1,466718118870705,54),(1,457977868638335,61),(1,440985340072239,75),(1,408868330907367,103),(0,296959456170100,157),(1,370816869354316,268),(0,488516429434099,488),(0,423924543161719,927),(0,319232672820519,1805)],319232672820519,1805)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩, fun w hwl hwh => by exact de0645_full_gt (p:=7) (d₁:=3) (wlN:=7716) (whN:=7722) (D:=10000) (t1:=2110) (t2:=1628) (t3:=577) (t4:=265) (t5:=157) (c1:=(217186092029942,48,[(1,517221345966839,50)],517221345966839,50)) (c2:=(217186092029942,48,[(1,517221345966839,50),(0,475207288139764,51)],475207288139764,51)) (c3:=(217186092029942,48,[(0,335161577220606,49),(0,399087990548012,50),(1,436606045868081,52)],436606045868081,52)) (c4:=(217186092029942,48,[(1,517221345966839,50),(0,475207288139764,51),(0,401140395036401,53)],401140395036401,53)) (c5:=(217186092029942,48,[(1,517221345966839,50),(1,366669943528642,51),(1,368555630534212,54)],368555630534212,54)) (by norm_num) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.1.1) (by norm_num) (by rw [hO.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (fun r hr => by rcases Finset.mem_Icc.mp hr with ⟨h1, h5⟩; interval_cases r <;> decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=7716) (D:=10000) (u:=374) (v:=1000) (c:=(217186092029943,48,[(1,517221345966847,50),(1,366669943528656,51),(1,368555630534243,54),(1,372356147193351,60),(0,492580555376338,72),(1,332565320504408,95),(0,392929040068423,142),(0,548514942014906,236),(0,534450069291410,423)],534450069291410,423)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=7722) (D:=10000) (u:=373) (v:=1000) (c:=(217354977015968,48,[(1,518428866131942,50),(1,368670476174486,51),(1,372877969660485,54),(1,381437560134132,60),(0,516900699242766,72),(1,366500227940720,95),(0,477209088531792,142),(0,404527103685381,235),(0,290686901422679,421)],290686901422679,421)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)⟩
  · refine ⟨⟨twin_lo_ch (p:=11) (u:=195) (v:=1000) (a:=11448) (D:=10000) (c1:=(245872621165843,48,[(1,375215633632668,49),(1,436910455705984,50),(1,296200281950979,51),(1,544542170670848,55),(0,526736300157394,61),(1,430513812197251,73),(0,329233782445844,97),(0,385095985335218,146),(0,526863594250324,244)],526863594250324,244)) (c2:=(40757576627703,48,[(1,437537658601531,57),(1,393930528022183,68),(1,319321409555395,90),(1,419638023019626,135),(0,312809458982280,221),(1,402697108502489,397),(0,288062837932063,745),(0,294804886626829,1442),(0,308766065796311,2836)],308766065796311,2836)) (c3:=(25588634246423,48,[(1,433103495344406,59),(0,333206595967435,69),(0,394445846993837,90),(1,402005769177765,135),(0,287074610220739,221),(0,292785642249488,394),(1,442982997167106,744),(0,348581493943726,1439),(1,313954103396860,2833)],313954103396860,2833)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=11) (u:=196) (v:=1000) (b:=11455) (D:=10000) (c1:=(245722371637412,48,[(1,374528185862179,49),(1,435044946782979,50),(1,293496803711208,51),(1,534320531219704,55),(0,507147088915805,61),(1,398843935397600,73),(0,282576601768349,97),(0,283682538320377,146),(0,285907413470071,244)],285907413470071,244)) (c2:=(25588634246424,48,[(1,433103495344458,59),(0,333206595967516,69),(0,394445846994030,90),(1,402005769178175,135),(0,287074610221325,221),(0,292785642250684,394),(1,442982997170744,744),(0,348581493949453,1439),(0,431686892184873,2830)],431686892184873,2830)) (c3:=(40954609111400,48,[(1,443913888532785,57),(1,407455944652199,68),(1,343276844661719,90),(1,487306503708044,135),(0,421827246121889,221),(1,367919196556666,396),(0,480911435811402,744),(0,410828365272280,1439),(0,299813410919636,2829)],299813410919636,2829)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩, fun w hwl hwh => by exact de0645_full_gt (p:=11) (d₁:=10) (wlN:=8729) (whN:=8736) (D:=10000) (t1:=6847) (t2:=2118) (t3:=525) (t4:=129) (t5:=35) (c1:=(245699507170731,48,[(0,428942199618661,49),(1,285293748313886,49),(0,289164329199518,50)],289164329199518,50)) (c2:=(245699507170731,48,[(0,428942199618661,49),(1,285293748313886,49),(0,289164329199518,50),(0,297063739940765,52)],297063739940765,52)) (c3:=(245699507170731,48,[(1,374423646047128,49),(1,434761659346389,50),(1,293087422264198,51),(0,305178947319974,54)],305178947319974,54)) (c4:=(245699507170731,48,[(0,428942199618661,49),(1,285293748313886,49),(0,289164329199518,50),(0,297063739940765,52),(0,313515846484316,56)],313515846484316,56)) (c5:=(245699507170731,48,[(1,374423646047128,49),(0,498065825806381,50),(0,440660071696527,51),(1,301094004327647,53),(0,322080493625012,58)],322080493625012,58)) (by norm_num) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.2.1.1) (by norm_num) (by rw [hO.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (fun r hr => by rcases Finset.mem_Icc.mp hr with ⟨h1, h5⟩; interval_cases r <;> decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=8729) (D:=10000) (u:=196) (v:=1000) (c:=(245699507170732,48,[(1,374423646047133,49),(1,434761659346404,50),(1,293087422264220,51),(1,532781406231293,55),(0,504229594656981,61),(1,394231543224213,73),(0,552157465253858,98),(0,541571883224573,147),(0,521005646979608,245)],521005646979608,245)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=8736) (D:=10000) (u:=195) (v:=1000) (c:=(245896539654429,48,[(1,375325147215972,49),(1,437208061091776,50),(1,296632791847918,51),(1,546186734105977,55),(0,529922680871225,61),(1,435780560920742,73),(0,337338507841161,97),(0,404289113733472,146),(0,290344970258964,243)],290344970258964,243)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)⟩
  · refine ⟨⟨twin_lo_ch (p:=13) (u:=157) (v:=1000) (a:=11150) (D:=10000) (c1:=(252443925301037,48,[(1,406111404292928,49),(1,525503619323899,50),(1,439953490953695,51),(1,308367699809250,53),(0,337829811363292,58),(1,363648065946109,68),(0,469810557981794,88),(0,392080963946677,127),(0,546149729136955,206)],546149729136955,206)) (c2:=(32369622321726,48,[(1,438362373329758,58),(1,314039718182353,70),(1,322342220572016,95),(1,339611526777035,145),(0,409755746204002,242),(1,548779829839764,439),(0,534966385215371,829),(0,508373846682277,1609),(0,459088710141727,3169)],459088710141727,3169)) (c3:=(21651921285435,48,[(1,524770825947580,60),(0,489180997515080,71),(1,523173815145670,97),(0,486208124169130,145),(0,419927808096190,241),(1,385528166546512,437),(0,528046822981007,826),(1,304804739135041,1606),(1,406237741288683,3168)],406237741288683,3168)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=13) (u:=158) (v:=1000) (b:=11157) (D:=10000) (c1:=(252285539760380,48,[(1,405347490171394,49),(1,523200019675849,50),(1,435831165548497,51),(1,302426152778466,53),(0,324936798834528,58),(1,336209956390525,68),(0,401588574931532,88),(0,286479077821046,127),(0,291572142533869,206)],291572142533869,206)) (c2:=(21651921285436,48,[(1,524770825947654,60),(0,489180997515219,71),(1,523173815145992,97),(0,486208124169730,145),(0,419927808097228,241),(1,385528166548437,437),(0,528046822986282,826),(1,304804739141146,1606),(0,330068164810279,3164)],330068164810279,3164)) (c3:=(32566654805422,48,[(1,446416075659478,58),(1,327667380427292,70),(1,353061183235653,95),(1,409905267041704,145),(0,298467611423324,241),(1,292939525748279,437),(0,304871028851133,826),(0,330211748550185,1604),(0,387387185016658,3160)],387387185016658,3160)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩, fun w hwl hwh => by exact de0645_full_gt (p:=13) (d₁:=12) (wlN:=8962) (whN:=8969) (D:=10000) (t1:=9846) (t2:=2458) (t3:=718) (t4:=206) (t5:=57) (c1:=(252257874128089,48,[(1,405214153576833,49),(0,291675146717887,49),(0,302244953377698,50)],302244953377698,50)) (c2:=(252257874128089,48,[(1,405214153576833,49),(0,291675146717887,49),(0,302244953377698,50),(0,324547542058037,52)],324547542058037,52)) (c3:=(252257874128089,48,[(0,452147013587185,49),(0,363152924435557,49),(1,419898418956734,50),(0,313197791687906,51),(0,348495833855299,54)],348495833855299,54)) (c4:=(252257874128089,48,[(1,405214153576833,49),(0,291675146717887,49),(0,302244953377698,50),(0,324547542058037,52),(0,374211264840743,56)],374211264840743,56)) (c5:=(252257874128089,48,[(1,405214153576833,49),(1,522798532977139,50),(1,435114816908614,51),(0,336308587899865,53),(0,401824231826712,58)],401824231826712,58)) (by norm_num) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.2.2.1.1) (by norm_num) (by rw [hO.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (fun r hr => by rcases Finset.mem_Icc.mp hr with ⟨h1, h5⟩; interval_cases r <;> decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=8962) (D:=10000) (u:=158) (v:=1000) (c:=(252257874128090,48,[(1,405214153576839,49),(1,522798532977158,50),(1,435114816908649,51),(1,301399756475909,53),(0,322734952375958,58),(1,331632551495024,68),(0,390727980498795,88),(0,542386952221345,128),(0,522575060450876,207)],522575060450876,207)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=8969) (D:=10000) (u:=157) (v:=1000) (c:=(252454906611787,48,[(1,406164404136611,49),(1,525663656059554,50),(1,440240648035709,51),(1,308783805098122,53),(0,338742148254578,58),(1,365630744704506,68),(0,474947517663692,88),(0,400701950793275,127),(0,285215501651123,205)],285215501651123,205)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)⟩
  · refine ⟨⟨twin_lo_ch (p:=19) (u:=97) (v:=1000) (a:=10696) (D:=10000) (c1:=(263159103132626,48,[(1,460050603523255,49),(1,351495709131734,49),(1,410373085261635,50),(1,559366628001129,52),(0,555806111395458,55),(1,513044993282749,61),(0,467564058816976,73),(0,388340291652520,97),(0,535778291495477,146)],535778291495477,146)) (c2:=(19590658379062,48,[(1,388711562008660,60),(1,298892041978700,75),(1,353441982495646,106),(1,494226125927961,168),(0,433891968664854,287),(1,372411134800413,529),(0,492726049555371,1010),(0,431262065899393,1971),(0,330379225281896,3893)],330379225281896,3893)) (c3:=(14814472458455,48,[(1,336177724043362,61),(1,338115013281087,78),(0,406152488374081,108),(0,293027546782656,167),(0,305054268684520,286),(0,330608809103151,524),(1,327005782359814,1004),(1,319917099996826,1964),(1,306197399865856,3884)],306197399865856,3884)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=19) (u:=98) (v:=1000) (b:=107028) (D:=100000) (c1:=(262991905586067,48,[(1,459174284166125,49),(1,349935431529679,49),(1,406479486828890,50),(1,548453819598921,52),(0,534330965664945,55),(1,473863752186286,61),(0,398875342774946,73),(0,282621107092905,97),(0,283771904372611,146)],283771904372611,146)) (c2:=(14814472458456,48,[(1,336177724043431,61),(1,338115013281249,78),(0,406152488374471,108),(0,293027546783220,167),(0,305054268685695,286),(0,330608809105699,524),(1,327005782364877,1004),(1,319917100006755,1964),(0,363609412363289,3880)],363609412363289,3880)) (c3:=(19782061363224,48,[(1,400216508001640,60),(1,319942507767022,75),(1,408936459601510,106),(1,334036260688784,167),(0,396412586152000,286),(1,313889521377984,527),(0,350036911921236,1006),(0,435299226734838,1964),(0,336593716092089,3879)],336593716092089,3879)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩, fun w hwl hwh => by exact de0645_full_gt (p:=19) (d₁:=18) (wlN:=9343) (whN:=9350) (D:=10000) (t1:=17378) (t2:=5217) (t3:=1442) (t4:=470) (t5:=132) (c1:=(262982070740765,48,[(0,491408297386191,49),(0,428958406111226,49),(1,305384455558561,49),(0,331324890001378,50)],331324890001378,50)) (c2:=(262982070740765,48,[(0,491408297386191,49),(0,428958406111226,49),(1,305384455558561,49),(0,331324890001378,50),(0,390003346007095,52)],390003346007095,52)) (c3:=(262982070740765,48,[(1,459122772247917,49),(0,374444866218604,49),(1,465395648445885,50),(1,359468796581812,51),(0,459073901438870,54)],459073901438870,54)) (c4:=(262982070740765,48,[(0,491408297386191,49),(0,428958406111226,49),(1,305384455558561,49),(0,331324890001378,50),(0,390003346007095,52),(0,540377022761368,56)],540377022761368,56)) (c5:=(262982070740765,48,[(0,491408297386191,49),(1,400775838829717,49),(1,533150254093477,50),(0,504927998861040,51),(1,423131607925583,53),(0,318039563797059,57)],318039563797059,57)) (by norm_num) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.2.2.2.1.1) (by norm_num) (by rw [hO.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (fun r hr => by rcases Finset.mem_Icc.mp hr with ⟨h1, h5⟩; interval_cases r <;> decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=9343) (D:=10000) (u:=98) (v:=1000) (c:=(262982070740766,48,[(1,459122772247923,49),(1,349843838508052,49),(1,406251535902682,50),(1,547818366770792,52),(0,533093503512238,55),(1,471653803980594,61),(0,395163565530803,73),(0,554771316966968,98),(0,546711501189038,147)],546711501189038,147)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=9350) (D:=10000) (u:=97) (v:=1000) (c:=(263179103224463,48,[(1,460155503032811,49),(1,351682747489404,49),(1,410841159543855,50),(1,560685999250203,52),(0,558431149775626,55),(1,517941958392755,61),(0,476532364259658,73),(0,403380607471069,97),(0,289041527572437,145)],289041527572437,145)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)⟩
  · refine ⟨⟨twin_lo_ch (p:=23) (u:=77) (v:=1000) (a:=10549) (D:=10000) (c1:=(266826217376677,48,[(1,479552225221676,49),(1,387249389025480,49),(1,505045374878920,50),(1,429516366121554,51),(0,327709963638983,53),(1,361683092507066,58),(0,464747029857460,68),(0,383674961599445,87),(0,522982461455739,126)],522982461455739,126)) (c2:=(15452976221416,48,[(1,381545880462263,61),(1,454303489816854,78),(1,322043609378461,111),(1,323654691109658,178),(0,372155138980504,308),(1,432215737537344,572),(0,331842009471029,1095),(0,391221701256124,2142),(0,543758529878375,4236)],543758529878375,4236)) (c3:=(12238042465680,48,[(1,379032301999391,62),(1,355062495400264,80),(0,447888395313578,112),(0,356344313446349,175),(1,313828239238532,306),(1,486817734304917,569),(0,420981483333400,1089),(1,438004268441851,2134),(1,474142669361967,4224)],474142669361967,4224)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), twin_hi_ch (p:=23) (u:=78) (v:=1000) (b:=105555) (D:=100000) (c1:=(266661907735925,48,[(1,478666856349436,49),(1,385583212144529,49),(1,500400381303933,50),(1,421392368601098,51),(0,315430398805538,53),(1,334879442604107,58),(0,398416379279486,68),(0,281971088750366,87),(0,282468075209389,126)],282468075209389,126)) (c2:=(12238042465681,48,[(1,379032301999485,62),(1,355062495400470,80),(0,447888395314098,112),(0,356344313447178,175),(1,313828239240019,306),(1,486817734309571,569),(0,420981483341450,1089),(1,438004268458639,2134),(0,340790043630058,4219)],340790043630058,4219)) (c3:=(15635934956276,48,[(1,395259143601422,61),(1,493319297894396,78),(1,384229289620820,111),(1,466170932099287,178),(0,386029586846202,307),(1,470549631966808,570),(0,393315524405754,1091),(0,549594509417422,2134),(0,536555910425165,4219)],536555910425165,4219)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)⟩, fun w hwl hwh => by exact de0645_full_gt (p:=23) (d₁:=11) (wlN:=9473) (whN:=9481) (D:=10000) (t1:=18342) (t2:=10108) (t3:=5074) (t4:=2613) (t5:=1390) (c1:=(266641245438004,48,[(0,505178503606841,49),(1,429444924271672,49),(1,310336385722666,49)],310336385722666,49)) (c2:=(266641245438004,48,[(0,505178503606841,49),(1,429444924271672,49),(1,310336385722666,49),(0,342157137479430,50)],342157137479430,50)) (c3:=(266641245438004,48,[(0,505178503606841,49),(0,453335716532960,49),(0,365064906099469,49),(0,473478627559892,50),(1,377240672103264,51)],377240672103264,51)) (c4:=(266641245438004,48,[(0,505178503606841,49),(1,429444924271672,49),(1,310336385722666,49),(0,342157137479430,50),(0,415921543350768,52)],415921543350768,52)) (c5:=(266641245438004,48,[(1,478555596466760,49),(0,406813176762555,49),(1,556977649616402,50),(1,522027384853159,51),(1,458568608890437,53)],458568608890437,53)) (by norm_num) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.2.2.2.2.1.1) (by norm_num) (by rw [hO.2.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (fun r hr => by rcases Finset.mem_Icc.mp hr with ⟨h1, h5⟩; interval_cases r <;> decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=9473) (D:=10000) (u:=78) (v:=1000) (c:=(266641245438005,48,[(1,478555596466766,49),(1,385374122347180,49),(1,499819093803370,50),(1,420381344956179,51),(0,313918624760785,53),(1,331651458598593,58),(0,390772534297577,68),(0,542510653507659,88),(0,522813453275197,127)],522813453275197,127)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=9481) (D:=10000) (u:=77) (v:=1000) (c:=(266866425419372,48,[(1,479769049066026,49),(1,387658056007454,49),(1,506188159150751,50),(1,431527346445508,51),(0,330785800049507,53),(1,368559890774360,58),(0,482587811801267,68),(0,413697513755435,87),(0,304015715513067,125)],304015715513067,125)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)⟩
/-- Exact single-lag `r = 1` dichotomy for `DE-0645(a)`: `r = 1` beats `muMargin` for `p ∈ {19, 23}` and exceeds `muMargin` for `p = 7`. -/
theorem de0645_coset_cs_r1_only_beats_mu_p19_p23 : (∀ w : ℝ, (2 : ℝ) ^ (-((374 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((373 : ℝ) / 1000)) → muMargin 7 w < etaCsCosetR1Bound 7 3 (orderOf (2 : ZMod (7 ^ 3))) (by decide) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((98 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((97 : ℝ) / 1000)) → etaCsCosetR1Bound 19 18 (orderOf (2 : ZMod (19 ^ 3))) (by decide) w < muMargin 19 w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((78 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) → etaCsCosetR1Bound 23 11 (orderOf (2 : ZMod (23 ^ 3))) (by decide) w < muMargin 23 w) := by
  have hO := orders_two_mod_p_and_p3_six; refine ⟨?_, ?_, ?_⟩
  · intro w hwl hwh; exact de0645_r1_lo (p:=7) (d₁:=3) (wlN:=7716) (whN:=7722) (D:=10000) (t1:=2110) (c1:=(217186092029942,48,[(1,517221345966839,50)],517221345966839,50)) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.1.1) (by norm_num) (by rw [hO.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by rfl) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=7716) (D:=10000) (u:=374) (v:=1000) (c:=(217186092029943,48,[(1,517221345966847,50),(1,366669943528656,51),(1,368555630534243,54),(1,372356147193351,60),(0,492580555376338,72),(1,332565320504408,95),(0,392929040068423,142),(0,548514942014906,236),(0,534450069291410,423)],534450069291410,423)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=7722) (D:=10000) (u:=373) (v:=1000) (c:=(217354977015968,48,[(1,518428866131942,50),(1,368670476174486,51),(1,372877969660485,54),(1,381437560134132,60),(0,516900699242766,72),(1,366500227940720,95),(0,477209088531792,142),(0,404527103685381,235),(0,290686901422679,421)],290686901422679,421)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; exact de0645_r1_hi (p:=19) (d₁:=18) (wlN:=9343) (whN:=9350) (D:=10000) (wkN:=3) (wd1N:=2984) (wd2N:=891) (mid:=24132569305) (s1N:=59693) (ck:=(263179103224464,48,[(0,492144923029749,49),(0,430245395335685,49),(0,328823368902605,49),(0,384136484173534,50),(0,524241409299023,52),(0,488194471912753,55),(0,423365951018745,61)],423365951018745,61)) (cd1:=(263179103224464,48,[(0,492144923029749,49),(0,430245395335685,49),(1,307449849923936,49),(0,335821717876609,50)],335821717876609,50)) (cd2:=(263179103224464,48,[(0,492144923029749,49),(0,430245395335685,49),(1,307449849923936,49),(0,335821717876609,50),(0,400661641455702,52)],400661641455702,52)) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.2.2.2.1.1) (by norm_num) (by rw [hO.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=9343) (D:=10000) (u:=98) (v:=1000) (c:=(262982070740766,48,[(1,459122772247923,49),(1,349843838508052,49),(1,406251535902682,50),(1,547818366770792,52),(0,533093503512238,55),(1,471653803980594,61),(0,395163565530803,73),(0,554771316966968,98),(0,546711501189038,147)],546711501189038,147)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=9350) (D:=10000) (u:=97) (v:=1000) (c:=(263179103224463,48,[(1,460155503032811,49),(1,351682747489404,49),(1,410841159543855,50),(1,560685999250203,52),(0,558431149775626,55),(1,517941958392755,61),(0,476532364259658,73),(0,403380607471069,97),(0,289041527572437,145)],289041527572437,145)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
  · intro w hwl hwh; exact de0645_r1_hi (p:=23) (d₁:=11) (wlN:=9473) (whN:=9481) (D:=10000) (wkN:=12) (wd1N:=5566) (wd2N:=3097) (mid:=2804097010) (s1N:=33470) (ck:=(266866425419373,48,[(0,506032115880216,49),(0,454869035419507,49),(0,367538602900682,49),(0,479916993690869,50),(0,409131077165060,51),(0,297341241943348,53),(0,314101861535266,58)],314101861535266,58)) (cd1:=(266866425419373,48,[(0,506032115880216,49),(1,431261332481235,49),(1,313231478103970,49)],313231478103970,49)) (cd2:=(266866425419373,48,[(0,506032115880216,49),(1,431261332481235,49),(1,313231478103970,49),(0,348570803777186,50)],348570803777186,50)) (by norm_num) (by norm_num) ((ordTwoModPow_one_eq_orderOfTwoModP (by norm_num)).trans hO.2.2.2.2.1.1) (by norm_num) (by rw [hO.2.2.2.2.1.2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by norm_num) (by norm_num) (by unfold muMargin; norm_num) w ((w_lo_lt_rpow_ch (wl:=9473) (D:=10000) (u:=78) (v:=1000) (c:=(266641245438005,48,[(1,478555596466766,49),(1,385374122347180,49),(1,499819093803370,50),(1,420381344956179,51),(0,313918624760785,53),(1,331651458598593,58),(0,390772534297577,68),(0,542510653507659,88),(0,522813453275197,127)],522813453275197,127)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le.trans hwl) (hwh.trans (rpow_lt_w_hi_ch (wh:=9481) (D:=10000) (u:=77) (v:=1000) (c:=(266866425419372,48,[(1,479769049066026,49),(1,387658056007454,49),(1,506188159150751,50),(1,431527346445508,51),(0,330785800049507,53),(1,368559890774360,58),(0,482587811801267,68),(0,413697513755435,87),(0,304015715513067,125)],304015715513067,125)) (by norm_num) (by norm_num) (by rfl) (by rfl)).le)
end

end CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase
/- APAF Bioinformatics | PadicRMinMuTailBracketsAndCosetCSBarrierBase.lean | Approved | 2026-12-29 -/
