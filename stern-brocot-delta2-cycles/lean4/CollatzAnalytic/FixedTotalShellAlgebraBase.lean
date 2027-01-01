/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalCharactersBase
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Fixed-Total Syracuse Shell Algebra and Zero-Jacobian Conditioning Base (`SB #763`, File 1)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of un-excised fixed-total Syracuse shells
`U_{p, c, n, s}` for every odd prime `p`, every integer `c` with `p ∤ c`, every step count
`n ≥ 1`, and every valuation total `s ≥ n`:

1. **Positive compositions (`posComps n s`):** exact membership characterisation
   (`mem_posComps_iff`), stars-and-bars cardinality (`card_posComps_eq_choose`), and hockey-stick
   step identity (`hockey_stick_choose`).
2. **Modular Syracuse word residue (`shellWordResNat p c w`):** elementary odd-prime `2⁻¹` step
   without dependent-type friction, exact congruence (`two_pow_mul_shellAffineStepNat_modEq`),
   unit-group containment (`shellWordResNat_mem_unitModPPow`), and exact `ZMod` agreement with the
   invertible affine step `((2 : ZMod (p^m))^a)⁻¹ * (p * z + c)`.
3. **Shell counts and probabilities (`shellCountP`, `shellProbP`, `shellDensityP`):** exact
   conservation (`sum_shellCountP_eq_choose`, `sum_shellProbP_eq_one`), one-step pushforward
   recurrence (`shellCountP_step_recurrence`), and exact odd-`c` twist conjugacy
   (`shellCountP_c_twist_conjugacy`).
4. **Zero-Jacobian conditioning (`tiltedWordWeight_const_on_shell`,
   `fixed_total_shell_finite_mixture_decomp`, `hasSum_negBinomShellWeight`,
   `shell_window_floor_implies_mixture_floor`):** proves for every odd prime `p` and every `α > 0`
   that the product weight `∏ (2^α - 1) 2^{-α a_i}` is strictly constant on each shell `(n, s)`,
   disintegrating the `α`-tilted `n`-step Syracuse law into negative-binomial weights times the
   `α`-independent uniform shell law `U_{p, c, n, s}`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: Positive Compositions and Stars-and-Bars Cardinality -/

/-- Finite set of positive integer compositions of `s` into `n` parts (`a_i ≥ 1`, `∑ a_i = s`). -/
def posComps : ℕ → ℕ → Finset (List ℕ)
  | 0, s => if s = 0 then {[]} else ∅
  | n + 1, s =>
    (Finset.Icc 1 s).biUnion fun a =>
      (posComps n (s - a)).map ⟨List.cons a, List.cons_injective⟩

/-- Exact membership characterisation for `posComps n s`. -/
theorem mem_posComps_iff :
    ∀ (n s : ℕ) (w : List ℕ),
      w ∈ posComps n s ↔ w.length = n ∧ (∀ a ∈ w, 1 ≤ a) ∧ w.sum = s := by
  intro n
  induction n with
  | zero =>
    intro s w
    unfold posComps
    by_cases hs : s = 0
    · subst hs; simp only [↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · simp only [hs, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hlen, _, hsum⟩
      have hnil := List.eq_nil_of_length_eq_zero hlen
      subst hnil; simp at hsum; exact hs hsum.symm
  | succ n ih =>
    intro s w
    unfold posComps
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ⟨ha1, has⟩, tail, htail, rfl⟩
      obtain ⟨hlen, hpos, hsum⟩ := (ih (s - a) tail).mp htail
      refine ⟨by simp [hlen], ?_, by simp [hsum]; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha1
      · exact hpos x hx'
    · rintro ⟨hlen, hpos, hsum⟩
      cases w with
      | nil => simp at hlen
      | cons a tail =>
        have ha1 : 1 ≤ a := hpos a (List.mem_cons_self ..)
        have has : a ≤ s := by simp only [List.sum_cons] at hsum; omega
        refine ⟨a, ⟨ha1, has⟩, tail, ?_, rfl⟩
        exact (ih (s - a) tail).mpr
          ⟨by simpa using hlen, fun x hx => hpos x (List.mem_cons_of_mem a hx),
           by simp only [List.sum_cons] at hsum; omega⟩

/-- `posComps n s` is empty whenever `s < n`. -/
lemma posComps_eq_empty_of_lt {n s : ℕ} (h : s < n) : posComps n s = ∅ := by
  ext w; simp only [Finset.notMem_empty, iff_false]
  intro hw
  obtain ⟨hlen, hpos, hsum⟩ := (mem_posComps_iff n s w).mp hw
  have hge : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hx
      have hx1 : 1 ≤ x := hx x (List.mem_cons_self ..)
      have hxs : xs.length ≤ xs.sum := ih fun y hy => hx y (List.mem_cons_of_mem x hy)
      simp only [List.length_cons, List.sum_cons]; omega
  have := hge w hpos
  omega

/-- Exact card decomposition of `posComps (n + 1) s` by first letter `a ∈ [1, s]`. -/
lemma card_posComps_succ (n s : ℕ) :
    (posComps (n + 1) s).card = ∑ a ∈ Finset.Icc 1 s, (posComps n (s - a)).card := by
  conv_lhs => unfold posComps
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwa hwb
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hwa hwb
    rcases hwa with ⟨ta, _, rfl⟩
    rcases hwb with ⟨tb, _, hcons⟩
    exact hab (List.cons.inj hcons).1.symm

/-- Elementary stars-and-bars hockey-stick identity:
`∑_{a = 1}^{s - n + 1} choose (s - a - 1) (n - 2) = choose (s - 1) (n - 1)` for `2 ≤ n ≤ s`. -/
theorem hockey_stick_choose :
    ∀ (n s : ℕ), 2 ≤ n → n ≤ s →
      ∑ a ∈ Finset.Icc 1 (s - n + 1), Nat.choose (s - a - 1) (n - 2) =
        Nat.choose (s - 1) (n - 1) := by
  intro n s hn hns
  obtain ⟨k, rfl⟩ : ∃ k, s = n + k := ⟨s - n, by omega⟩
  clear hns
  induction k with
  | zero =>
    simp only [add_zero, Nat.sub_self, zero_add, Finset.Icc_self, Finset.sum_singleton]
    have h1 : n - 1 - 1 = n - 2 := by omega
    rw [h1, Nat.choose_self, Nat.choose_self]
  | succ k ih =>
    have htop : n + (k + 1) - n + 1 = k + 2 := by omega
    have hprev : n + k - n + 1 = k + 1 := by omega
    rw [htop]
    rw [hprev] at ih
    have hsplit : Finset.Icc 1 (k + 2) = insert 1 (Finset.Icc 2 (k + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsub1 : n + (k + 1) - 1 - 1 = n + k - 1 := by omega
    have hshift : ∑ a ∈ Finset.Icc 2 (k + 2), Nat.choose (n + (k + 1) - a - 1) (n - 2) =
        ∑ y ∈ Finset.Icc 1 (k + 1), Nat.choose (n + k - y - 1) (n - 2) :=
      Finset.sum_nbij (· - 1)
        (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun a₁ ha₁ a₂ ha₂ h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂; dsimp only at h; omega)
        (fun y hy => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hy
          exact ⟨y + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
        (fun a ha => by simp only [Finset.mem_Icc] at ha; congr 1; omega)
    rw [hsub1, hshift, ih]
    have hpas : Nat.choose (n + (k + 1) - 1) (n - 1) =
        Nat.choose (n + k - 1) (n - 2) + Nat.choose (n + k - 1) (n - 1) := by
      have h1 : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
    rw [hpas]

/-- Exact stars-and-bars cardinality of `posComps n s` for all `1 ≤ n ≤ s`. -/
theorem card_posComps_eq_choose :
    ∀ (n s : ℕ), 1 ≤ n → n ≤ s → (posComps n s).card = Nat.choose (s - 1) (n - 1) := by
  intro n
  induction n with
  | zero => intro _ h0; omega
  | succ n ih =>
    intro s _ hns
    cases n with
    | zero =>
      rw [card_posComps_succ]
      have hsingle : ∑ a ∈ Finset.Icc 1 s, (posComps 0 (s - a)).card = (posComps 0 (s - s)).card := by
        rw [Finset.sum_eq_single s]
        · intro a ha hne
          have hnz : s - a ≠ 0 := by simp only [Finset.mem_Icc] at ha; omega
          simp [posComps, hnz]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      rw [hsingle, Nat.sub_self]
      simp [posComps]
    | succ n' =>
      rw [card_posComps_succ]
      have hcut : ∑ a ∈ Finset.Icc 1 s, (posComps (n' + 1) (s - a)).card =
          ∑ a ∈ Finset.Icc 1 (s - (n' + 2) + 1), (posComps (n' + 1) (s - a)).card := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun a ha hnot => ?_
        simp only [Finset.mem_Icc] at ha hnot
        rw [posComps_eq_empty_of_lt (by omega), Finset.card_empty]
      rw [hcut]
      have hcongr : ∑ a ∈ Finset.Icc 1 (s - (n' + 2) + 1), (posComps (n' + 1) (s - a)).card =
          ∑ a ∈ Finset.Icc 1 (s - (n' + 2) + 1), Nat.choose (s - a - 1) (n' + 2 - 2) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_Icc] at ha
        simpa using ih (s - a) (by omega) (by omega)
      rw [hcongr]
      exact hockey_stick_choose (n' + 2) s (by omega) hns

/-! ## Section 2: Elementary Modular `2⁻¹` Syracuse Step and Word Residue -/

/-- Exact integer inverse of `2` modulo `p^m` for any odd prime `p`: `(p^m + 1) / 2`. -/
def inv2ModPPow (p m : ℕ) : ℕ := (p ^ m + 1) / 2

lemma two_mul_inv2ModPPow {p : ℕ} (hp_odd : p % 2 = 1) (m : ℕ) :
    2 * inv2ModPPow p m = p ^ m + 1 := by
  have hodd : p ^ m % 2 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  unfold inv2ModPPow; omega

/-- One-step affine Syracuse update modulo `p^m`: `((p * z + c) * (2⁻¹)^a) mod p^m` in `[0, p^m)`. -/
def shellAffineStepNat (p : ℕ) (c : ℤ) (m a z : ℕ) : ℕ :=
  ((((p : ℤ) * (z : ℤ) + c) * ((inv2ModPPow p m : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat

/-- `n`-step Syracuse residue of a word `w` modulo `p ^ w.length` in `[0, p ^ w.length)`,
matching El Jaouhari's top-letter convention `(a :: as) ↦ (2^a)⁻¹ * (p * res(as) + c)`. -/
def shellWordResNat (p : ℕ) (c : ℤ) : List ℕ → ℕ
  | [] => 0
  | a :: as => shellAffineStepNat p c (as.length + 1) a (shellWordResNat p c as)

lemma int_modEq_cancel_left_of_coprime {a b c m : ℤ}
    (hcop : IsCoprime a m) (h : a * b ≡ a * c [ZMOD m]) : b ≡ c [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  refine hcop.symm.dvd_of_dvd_mul_left ?_
  rcases h with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

lemma emod_toNat_lt_pow {p : ℕ} (hp : p.Prime) (m : ℕ) (x : ℤ) :
    (x.emod (p ^ m : ℤ)).toNat < p ^ m := by
  have hpos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  have hlt : x.emod ((p ^ m : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have hnn : 0 ≤ x.emod ((p ^ m : ℕ) : ℤ) := Int.emod_nonneg x hpos.ne'
  have hz : ((x.emod ((p ^ m : ℕ) : ℤ)).toNat : ℤ) < ((p ^ m : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnn]; exact hlt
  exact_mod_cast hz

lemma shellAffineStepNat_lt {p : ℕ} (hp : p.Prime) (c : ℤ) (m a z : ℕ) :
    shellAffineStepNat p c m a z < p ^ m := by
  unfold shellAffineStepNat
  simpa using emod_toNat_lt_pow hp m (((p : ℤ) * (z : ℤ) + c) * ((inv2ModPPow p m : ℕ) : ℤ) ^ a)

lemma two_pow_mul_shellAffineStepNat_modEq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) (m a z : ℕ) :
    (2 : ℤ) ^ a * (shellAffineStepNat p c m a z : ℤ) ≡ (p : ℤ) * z + c [ZMOD (p ^ m : ℤ)] := by
  unfold shellAffineStepNat
  have h2i : (2 : ℤ) * (inv2ModPPow p m : ℤ) ≡ 1 [ZMOD (p ^ m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have h := two_mul_inv2ModPPow hp_odd m
    have hz : (2 : ℤ) * (inv2ModPPow p m : ℤ) = (p : ℤ) ^ m + 1 := by exact_mod_cast h
    linarith
  have h2ia : (2 : ℤ) ^ a * (inv2ModPPow p m : ℤ) ^ a ≡ 1 [ZMOD (p ^ m : ℤ)] := by
    rw [← mul_pow]; simpa using h2i.pow a
  calc (2 : ℤ) ^ a * (((((p : ℤ) * z + c) * (inv2ModPPow p m : ℤ) ^ a).emod (p ^ m : ℤ)).toNat : ℤ)
      ≡ (2 : ℤ) ^ a * (((p : ℤ) * z + c) * (inv2ModPPow p m : ℤ) ^ a) [ZMOD (p ^ m : ℤ)] :=
        (univP_emod_toNat_modEq hp m _).mul_left _
    _ = ((p : ℤ) * z + c) * ((2 : ℤ) ^ a * (inv2ModPPow p m : ℤ) ^ a) := by ring
    _ ≡ ((p : ℤ) * z + c) * 1 [ZMOD (p ^ m : ℤ)] := h2ia.mul_left _
    _ = (p : ℤ) * z + c := mul_one _

/-- Every step output `shellAffineStepNat p c m a z` (`m ≥ 1`, `p ∤ c`) is a unit modulo `p^m`. -/
lemma shellAffineStepNat_mem_unitModPPow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {m : ℕ} (hm : 1 ≤ m) (a z : ℕ) :
    shellAffineStepNat p c m a z ∈ unitModPPow p m := by
  rw [univP_mem_unitModPPow_iff hp]
  refine ⟨shellAffineStepNat_lt hp c m a z, fun hd => hc ?_⟩
  have hcong := (two_pow_mul_shellAffineStepNat_modEq hp hp_odd c m a z).of_dvd
    (by exact_mod_cast dvd_pow_self p (by omega : m ≠ 0) : (p : ℤ) ∣ (p ^ m : ℤ))
  have hd_lhs : (p : ℤ) ∣ (2 : ℤ) ^ a * (shellAffineStepNat p c m a z : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  have hd_rhs : (p : ℤ) ∣ (p : ℤ) * z + c :=
    (Int.modEq_iff_dvd.mp hcong).elim fun k hk => by
      rcases hd_lhs with ⟨q, hq⟩
      exact ⟨q + k, by linarith⟩
  exact (dvd_add_right (dvd_mul_right (p : ℤ) z)).mp hd_rhs

/-- Every non-empty word residue `shellWordResNat p c w` lies in `unitModPPow p w.length`. -/
theorem shellWordResNat_mem_unitModPPow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {w : List ℕ} (hw : w ≠ []) :
    shellWordResNat p c w ∈ unitModPPow p w.length := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a as =>
    simpa [shellWordResNat] using
      shellAffineStepNat_mem_unitModPPow hp hp_odd hc (Nat.succ_pos as.length) a
        (shellWordResNat p c as)

/-- Exact `ZMod` identification of `shellAffineStepNat` with the invertible affine map
`((2 : ZMod (p^m)) ^ a)⁻¹ * (p * z + c)` (matching El Jaouhari's `ejAffineStep` at `p = 3, c = 1`). -/
theorem shellAffineStepNat_zmod_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) (m a z : ℕ) :
    (shellAffineStepNat p c m a z : ZMod (p ^ m)) =
      ((2 : ZMod (p ^ m)) ^ a)⁻¹ * ((p : ZMod (p ^ m)) * (z : ZMod (p ^ m)) + (c : ZMod (p ^ m))) := by
  have h2u : IsUnit ((2 : ZMod (p ^ m)) ^ a) :=
    ((ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr
      ((univP_cop_pow hp (univP_ndvd_two hp hp_odd)))).pow a
  have hcong := two_pow_mul_shellAffineStepNat_modEq hp hp_odd c m a z
  have hz : ((2 : ZMod (p ^ m)) ^ a) * (shellAffineStepNat p c m a z : ZMod (p ^ m)) =
      (p : ZMod (p ^ m)) * (z : ZMod (p ^ m)) + (c : ZMod (p ^ m)) := by
    have hzm := (ZMod.intCast_eq_intCast_iff _ _ (p ^ m)).mpr hcong
    simpa [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using hzm
  have hmul := congrArg (((2 : ZMod (p ^ m)) ^ a)⁻¹ * ·) hz
  rw [← mul_assoc, ZMod.inv_mul_of_unit _ h2u, one_mul] at hmul
  exact hmul

/-- Exact odd-`c` twist congruence on every word `w`:
`shellWordResNat p c w ≡ c * shellWordResNat p 1 w [ZMOD p ^ w.length]`. -/
theorem shellWordResNat_c_twist_modEq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) (w : List ℕ) :
    (shellWordResNat p c w : ℤ) ≡ c * (shellWordResNat p 1 w : ℤ) [ZMOD (p ^ w.length : ℤ)] := by
  induction w with
  | nil => simp [shellWordResNat]
  | cons a as ih =>
    simp only [shellWordResNat, List.length_cons]
    have hcop : IsCoprime ((2 : ℤ) ^ a) (p ^ (as.length + 1) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr
        ((univP_cop_pow hp (univP_ndvd_two hp hp_odd)).pow_left a)
    have hlhs := two_pow_mul_shellAffineStepNat_modEq hp hp_odd c (as.length + 1) a
      (shellWordResNat p c as)
    have hrhs := (two_pow_mul_shellAffineStepNat_modEq hp hp_odd 1 (as.length + 1) a
      (shellWordResNat p 1 as)).mul_left c
    have hlift : (p : ℤ) * (shellWordResNat p c as : ℤ) ≡
        (p : ℤ) * (c * (shellWordResNat p 1 as : ℤ)) [ZMOD (p ^ (as.length + 1) : ℤ)] := by
      rcases Int.modEq_iff_dvd.mp ih with ⟨k, hk⟩
      refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
      have hpow : (p : ℤ) ^ (as.length + 1) = (p : ℤ) * (p : ℤ) ^ as.length := by
        rw [pow_succ']
      rw [hpow]; nlinarith
    have hcomb : (2 : ℤ) ^ a * (shellAffineStepNat p c (as.length + 1) a (shellWordResNat p c as) : ℤ) ≡
        (2 : ℤ) ^ a * (c * (shellAffineStepNat p 1 (as.length + 1) a (shellWordResNat p 1 as) : ℤ))
        [ZMOD (p ^ (as.length + 1) : ℤ)] := by
      calc _ ≡ (p : ℤ) * (shellWordResNat p c as : ℤ) + c [ZMOD (p ^ (as.length + 1) : ℤ)] := hlhs
        _ ≡ (p : ℤ) * (c * (shellWordResNat p 1 as : ℤ)) + c [ZMOD (p ^ (as.length + 1) : ℤ)] :=
              hlift.add_right c
        _ = c * ((p : ℤ) * (shellWordResNat p 1 as : ℤ) + 1) := by ring
        _ ≡ c * ((2 : ℤ) ^ a * (shellAffineStepNat p 1 (as.length + 1) a (shellWordResNat p 1 as) : ℤ))
              [ZMOD (p ^ (as.length + 1) : ℤ)] := hrhs.symm
        _ = (2 : ℤ) ^ a * (c * (shellAffineStepNat p 1 (as.length + 1) a (shellWordResNat p 1 as) : ℤ)) :=
              by ring
    exact int_modEq_cancel_left_of_coprime hcop hcomb

/-! ## Section 3: Fixed-Total Shell Counts, Conservation, Recurrence, and Twist Conjugacy -/

/-- Exact integer count `N_{p, c, n, s}(r)` of compositions `w ∈ posComps n s` with residue `r`. -/
def shellCountP (p : ℕ) (c : ℤ) (n s r : ℕ) : ℕ :=
  ((posComps n s).filter (fun w => shellWordResNat p c w = r)).card

/-- Uniform fixed-total shell probability `U_{p, c, n, s}(r) = N_{p, c, n, s}(r) / choose(s-1, n-1)`. -/
noncomputable def shellProbP (p : ℕ) (c : ℤ) (n s r : ℕ) : ℝ :=
  (shellCountP p c n s r : ℝ) / ((posComps n s).card : ℝ)

/-- Unit-Haar normalised density `φ(p^n) * U_{p, c, n, s}(r)` on `unitModPPow p n`. -/
noncomputable def shellUnitDensityP (p : ℕ) (c : ℤ) (n s r : ℕ) : ℝ :=
  (phiPPow p n : ℝ) * shellProbP p c n s r

/-- Full-modulus scaled density `p^n * U_{p, c, n, s}(r)`. -/
noncomputable def shellDensityP (p : ℕ) (c : ℤ) (n s r : ℕ) : ℝ :=
  (p : ℝ) ^ n * shellProbP p c n s r

/-- Exact mass conservation of integer counts over `unitModPPow p n`. -/
theorem sum_shellCountP_eq_choose {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    ∑ r ∈ unitModPPow p n, shellCountP p c n s r = Nat.choose (s - 1) (n - 1) := by
  unfold shellCountP
  rw [← Finset.card_biUnion]
  · have heq : (unitModPPow p n).biUnion
        (fun r => (posComps n s).filter (fun w => shellWordResNat p c w = r)) = posComps n s := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hw, _⟩; exact hw
      · intro hw
        obtain ⟨hlen, _, _⟩ := (mem_posComps_iff n s w).mp hw
        have hne : w ≠ [] := fun h => by subst h; simp at hlen; omega
        refine ⟨shellWordResNat p c w, ?_, hw, rfl⟩
        simpa [hlen] using shellWordResNat_mem_unitModPPow hp hp_odd hc hne
    rw [heq, card_posComps_eq_choose n s hn hns]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Exact probability conservation: `∑_{r ∈ unitModPPow p n} U_{p, c, n, s}(r) = 1`. -/
theorem sum_shellProbP_eq_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    ∑ r ∈ unitModPPow p n, shellProbP p c n s r = 1 := by
  unfold shellProbP
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_shellCountP_eq_choose hp hp_odd hc hn hns,
    card_posComps_eq_choose n s hn hns]
  have hpos : (0 : ℝ) < (Nat.choose (s - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - 1)
  exact div_self hpos.ne'

/-- Exact one-step pushforward recurrence for fixed-total shell counts (`n ≥ 1`, `s ≥ n + 1`). -/
theorem shellCountP_step_recurrence {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n + 1 ≤ s) (r : ℕ) :
    shellCountP p c (n + 1) s r =
      ∑ a ∈ Finset.Icc 1 (s - n),
        ∑ z ∈ unitModPPow p n,
          if shellAffineStepNat p c (n + 1) a z = r then shellCountP p c n (s - a) z else 0 := by
  unfold shellCountP
  have hdecomp : (posComps (n + 1) s).filter (fun w => shellWordResNat p c w = r) =
      (Finset.Icc 1 (s - n)).biUnion fun a =>
        ((posComps n (s - a)).filter
          (fun tail => shellAffineStepNat p c (n + 1) a (shellWordResNat p c tail) = r)).map
            ⟨List.cons a, List.cons_injective⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hw, hres⟩
      rw [mem_posComps_iff] at hw
      cases w with
      | nil => simp at hw
      | cons a tail =>
        obtain ⟨hlen, hpos, hsum⟩ := hw
        have hlen_t : tail.length = n := by simpa using hlen
        have ha1 : 1 ≤ a := hpos a (List.mem_cons_self ..)
        have htail_mem : tail ∈ posComps n (s - a) := (mem_posComps_iff n (s - a) tail).mpr
          ⟨hlen_t, fun x hx => hpos x (List.mem_cons_of_mem a hx),
           by simp only [List.sum_cons] at hsum; omega⟩
        have hge : n ≤ s - a := by
          by_contra hlt
          have hemp := posComps_eq_empty_of_lt (n := n) (s := s - a) (by omega)
          rw [hemp] at htail_mem; exact Finset.notMem_empty _ htail_mem
        refine ⟨a, ⟨ha1, by omega⟩, tail, ⟨htail_mem, ?_⟩, rfl⟩
        simpa [shellWordResNat, hlen_t] using hres
    · rintro ⟨a, ⟨ha1, hau⟩, tail, ⟨htail, hstep⟩, rfl⟩
      obtain ⟨hlen_t, hpos_t, hsum_t⟩ := (mem_posComps_iff n (s - a) tail).mp htail
      refine ⟨(mem_posComps_iff (n + 1) s (a :: tail)).mpr ⟨by simp [hlen_t], ?_, ?_⟩, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha1
        · exact hpos_t x hx'
      · simp [hsum_t]; omega
      · simpa [shellWordResNat, hlen_t] using hstep
  rw [hdecomp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.card_map]
    have hsplit : (posComps n (s - a)).filter
        (fun tail => shellAffineStepNat p c (n + 1) a (shellWordResNat p c tail) = r) =
        (unitModPPow p n).biUnion fun z =>
          if shellAffineStepNat p c (n + 1) a z = r then
            (posComps n (s - a)).filter (fun tail => shellWordResNat p c tail = z)
          else ∅ := by
      ext tail
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨htail, hstep⟩
        obtain ⟨hlen_t, _, _⟩ := (mem_posComps_iff n (s - a) tail).mp htail
        have hne : tail ≠ [] := fun h => by subst h; simp at hlen_t; omega
        refine ⟨shellWordResNat p c tail, ?_, ?_⟩
        · simpa [hlen_t] using shellWordResNat_mem_unitModPPow hp hp_odd hc hne
        · simp only [hstep, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨htail, rfl⟩
      · rintro ⟨z, _, hz⟩
        split_ifs at hz with hstep
        · simp only [Finset.mem_filter] at hz
          exact ⟨hz.1, hz.2.symm ▸ hstep⟩
        · exact absurd hz (Finset.notMem_empty _)
    rw [hsplit, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro tail h1 h2
      split_ifs at h1 h2
      · simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      · exact absurd h2 (Finset.notMem_empty _)
      · exact absurd h1 (Finset.notMem_empty _)
      · exact absurd h1 (Finset.notMem_empty _)
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hc⟩
    exact hab (List.cons.inj hc).1.symm

/-- Exact odd-`c` twist conjugacy on every fixed-total shell:
`N_{p, c, n, s}((c * r) mod p^n) = N_{p, 1, n, s}(r)` for every `p ∤ c`, `n ≥ 1`, `s ≥ n`,
and every unit `r ∈ unitModPPow p n`. -/
theorem shellCountP_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n)
    {r : ℕ} (hr : r ∈ unitModPPow p n) :
    shellCountP p c n s ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat = shellCountP p 1 n s r := by
  unfold shellCountP
  congr 1
  ext w
  simp only [Finset.mem_filter]
  refine and_congr_right fun hw => ?_
  obtain ⟨hlen, _, _⟩ := (mem_posComps_iff n s w).mp hw
  have htw := shellWordResNat_c_twist_modEq hp hp_odd c w
  rw [hlen] at htw
  have hcop : IsCoprime c (p ^ n : ℤ) := by
    have hcp : IsCoprime c (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
        (by simpa using hc) |>.symm
    exact hcp.pow_right
  have hr_lt : r < p ^ n := ((univP_mem_unitModPPow_iff hp).mp hr).1
  have hne : w ≠ [] := fun h => by subst h; simp at hlen; omega
  have hres1_lt : shellWordResNat p 1 w < p ^ n := by
    have h1 := shellWordResNat_mem_unitModPPow hp hp_odd (c := 1)
      (fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))) hne
    rw [hlen] at h1; exact ((univP_mem_unitModPPow_iff hp).mp h1).1
  have hresc_lt : shellWordResNat p c w < p ^ n := by
    have hc' := shellWordResNat_mem_unitModPPow hp hp_odd hc hne
    rw [hlen] at hc'; exact ((univP_mem_unitModPPow_iff hp).mp hc').1
  have hcr_lt : ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat < p ^ n :=
    emod_toNat_lt_pow hp n (c * (r : ℤ))
  constructor
  · intro heq
    have h1 : (shellWordResNat p c w : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ n : ℤ)] := by
      rw [heq]; exact univP_emod_toNat_modEq hp n (c * (r : ℤ))
    have h2 : c * (shellWordResNat p 1 w : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ n : ℤ)] :=
      htw.symm.trans h1
    have h3 : (shellWordResNat p 1 w : ℤ) ≡ (r : ℤ) [ZMOD (p ^ n : ℤ)] :=
      int_modEq_cancel_left_of_coprime hcop h2
    have h4 : shellWordResNat p 1 w ≡ r [MOD p ^ n] := Int.natCast_modEq_iff.mp h3
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hres1_lt, Nat.mod_eq_of_lt hr_lt] using h4
  · intro heq
    have h1 : (shellWordResNat p c w : ℤ) ≡ c * (r : ℤ) [ZMOD (p ^ n : ℤ)] := by
      simpa [heq] using htw
    have h2 : (shellWordResNat p c w : ℤ) ≡
        (((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat : ℤ) [ZMOD (p ^ n : ℤ)] :=
      h1.trans (univP_emod_toNat_modEq hp n (c * (r : ℤ))).symm
    have h3 : shellWordResNat p c w ≡ ((c * (r : ℤ)).emod (p ^ n : ℤ)).toNat [MOD p ^ n] :=
      Int.natCast_modEq_iff.mp h2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hresc_lt, Nat.mod_eq_of_lt hcr_lt] using h3

/-! ## Section 4: Zero-Jacobian Conditioning Identity (Refuting `DE-0664` Universally) -/

/-- `α`-tilted geometric letter weight `(2^α - 1) * 2^{-α a}` (`a ≥ 1`). -/
noncomputable def tiltedLetterWeight (α : ℝ) (a : ℕ) : ℝ :=
  ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(α * (a : ℝ)))

/-- Product weight of an `n`-letter word `w` under the `α`-tilted geometric letter law. -/
noncomputable def tiltedWordWeight (α : ℝ) (w : List ℕ) : ℝ :=
  (w.map (tiltedLetterWeight α)).prod

/-- Exact negative-binomial shell weight `π_{α, n}(s) = choose(s - 1, n - 1) (2^α - 1)^n 2^{-α s}`. -/
noncomputable def negBinomShellWeight (α : ℝ) (n s : ℕ) : ℝ :=
  (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))

/-- **Zero-Jacobian Shell Constancy Theorem:** for every `α > 0` and every composition
`w ∈ posComps n s`, the product weight `tiltedWordWeight α w` depends ONLY on `(n, s)` and equals
`(2^α - 1)^n * 2^{-α s}` (so the Radon-Nikodym Jacobian on each fixed-total shell is identically `1`). -/
theorem tiltedWordWeight_const_on_shell {α : ℝ} {n s : ℕ} {w : List ℕ}
    (hw : w ∈ posComps n s) :
    tiltedWordWeight α w = ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ))) := by
  obtain ⟨hlen, _, hsum⟩ := (mem_posComps_iff n s w).mp hw
  have hgen : ∀ l : List ℕ,
      tiltedWordWeight α l = ((2 : ℝ) ^ α - 1) ^ l.length * (2 : ℝ) ^ (-(α * (l.sum : ℝ))) := by
    intro l
    induction l with
    | nil => simp [tiltedWordWeight]
    | cons a as ih =>
      simp only [tiltedWordWeight, List.map_cons, List.prod_cons, List.length_cons, List.sum_cons,
        Nat.cast_add]
      rw [← tiltedWordWeight, ih]
      unfold tiltedLetterWeight
      have hpow : (2 : ℝ) ^ (-(α * (a : ℝ))) * (2 : ℝ) ^ (-(α * (as.sum : ℝ))) =
          (2 : ℝ) ^ (-(α * ((a : ℝ) + (as.sum : ℝ)))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc (((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(α * (a : ℝ)))) *
            (((2 : ℝ) ^ α - 1) ^ as.length * (2 : ℝ) ^ (-(α * (as.sum : ℝ))))
          = ((2 : ℝ) ^ α - 1) ^ (as.length + 1) *
              ((2 : ℝ) ^ (-(α * (a : ℝ))) * (2 : ℝ) ^ (-(α * (as.sum : ℝ)))) := by
                rw [pow_succ]; ring
        _ = ((2 : ℝ) ^ α - 1) ^ (as.length + 1) * (2 : ℝ) ^ (-(α * ((a : ℝ) + (as.sum : ℝ)))) := by
              rw [hpow]
  rw [hgen w, hlen, hsum]

/-- Exact finite-horizon shell disintegration: for every cutoff `S ≥ n`, the `α`-tilted mass of
all `n`-letter words of total `≤ S` landing at `r` equals
`∑_{s = n}^{S} π_{α, n}(s) * U_{p, c, n, s}(r)`, with `U_{p, c, n, s}` independent of `α`. -/
theorem fixed_total_shell_finite_mixture_decomp {p : ℕ} {c : ℤ} {α : ℝ}
    {n S : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∑ s ∈ Finset.Icc n S,
      ∑ w ∈ (posComps n s).filter (fun w => shellWordResNat p c w = r), tiltedWordWeight α w =
    ∑ s ∈ Finset.Icc n S, negBinomShellWeight α n s * shellProbP p c n s r := by
  refine Finset.sum_congr rfl fun s hs => ?_
  have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
  have hconst : ∑ w ∈ (posComps n s).filter (fun w => shellWordResNat p c w = r),
      tiltedWordWeight α w =
      (shellCountP p c n s r : ℝ) * (((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))) := by
    rw [Finset.sum_congr rfl fun w hw => tiltedWordWeight_const_on_shell (Finset.mem_filter.mp hw).1,
      Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hconst]
  unfold negBinomShellWeight shellProbP
  rw [card_posComps_eq_choose n s hn hns]
  have hpos : (0 : ℝ) < (Nat.choose (s - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - 1)
  field_simp [hpos.ne']

/-- Non-negativity of the negative-binomial shell weight for `α > 0`. -/
lemma negBinomShellWeight_nonneg {α : ℝ} (hα : 0 < α) (n s : ℕ) :
    0 ≤ negBinomShellWeight α n s := by
  unfold negBinomShellWeight
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  positivity

/-- Exact probability normalisation of the negative-binomial shell weights:
`∑'_{k = 0}^∞ π_{α, n}(n + k) = 1` for every `α > 0` and `n ≥ 1`. -/
theorem hasSum_negBinomShellWeight {α : ℝ} (hα : 0 < α) :
    ∀ n : ℕ, 1 ≤ n → HasSum (fun k : ℕ => negBinomShellWeight α n (n + k)) 1 := by
  set z : ℝ := (2 : ℝ) ^ (-α) with hz_def
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz_lt1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h1mz : (1 - z) = ((2 : ℝ) ^ α - 1) * z := by
    rw [hz_def, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2a_pos.ne']
  have hrew : ∀ n k : ℕ, 1 ≤ n →
      negBinomShellWeight α n (n + k) =
        (Nat.choose (n + k - 1) (n - 1) : ℝ) * (1 - z) ^ n * z ^ k := by
    intro n k hn
    unfold negBinomShellWeight
    have hz_pow : (2 : ℝ) ^ (-(α * ((n + k : ℕ) : ℝ))) = z ^ n * z ^ k := by
      rw [← pow_add, hz_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [hz_pow, h1mz, mul_pow]; ring
  -- Induction on `n` using Cauchy product of `HasSum (fun k => (1 - z) * z^k) 1`
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    have hterm : (fun k : ℕ => negBinomShellWeight α 1 (1 + k)) = fun k => (1 - z) * z ^ k := by
      ext k; rw [hrew 1 k le_rfl]; simp
    rw [hterm]
    have hg := hasSum_geometric_of_lt_one hz_pos.le hz_lt1
    have hmul := hg.mul_left (1 - z)
    rwa [mul_inv_cancel₀ (by linarith : 1 - z ≠ 0)] at hmul
  | succ m ih =>
    have hg1 : HasSum (fun k : ℕ => (1 - z) * z ^ k) 1 := by
      have hg := hasSum_geometric_of_lt_one hz_pos.le hz_lt1
      have hmul := hg.mul_left (1 - z)
      rwa [mul_inv_cancel₀ (by linarith : 1 - z ≠ 0)] at hmul
    have hnn1 : ∀ k, 0 ≤ negBinomShellWeight α (m + 1) (m + 1 + k) :=
      fun k => negBinomShellWeight_nonneg hα _ _
    have hnn2 : ∀ k, 0 ≤ (1 - z) * z ^ k := fun k => by
      have : 0 < 1 - z := by linarith
      positivity
    have hs1 : Summable (fun k => ‖negBinomShellWeight α (m + 1) (m + 1 + k)‖) := by
      have : (fun k => ‖negBinomShellWeight α (m + 1) (m + 1 + k)‖) =
          fun k => negBinomShellWeight α (m + 1) (m + 1 + k) :=
        funext fun k => Real.norm_of_nonneg (hnn1 k)
      rw [this]; exact ih.summable
    have hs2 : Summable (fun k => ‖(1 - z) * z ^ k‖) := by
      have : (fun k => ‖(1 - z) * z ^ k‖) = fun k => (1 - z) * z ^ k :=
        funext fun k => Real.norm_of_nonneg (hnn2 k)
      rw [this]; exact hg1.summable
    have hprod := hasSum_sum_range_mul_of_summable_norm hs1 hs2
    have hconv : ∀ k : ℕ,
        ∑ i ∈ Finset.range (k + 1),
          negBinomShellWeight α (m + 1) (m + 1 + i) * ((1 - z) * z ^ (k - i)) =
        negBinomShellWeight α (m + 2) (m + 2 + k) := by
      intro k
      rw [hrew (m + 2) k (by omega)]
      have hsum_eq : ∑ i ∈ Finset.range (k + 1),
          negBinomShellWeight α (m + 1) (m + 1 + i) * ((1 - z) * z ^ (k - i)) =
          (∑ i ∈ Finset.range (k + 1), (Nat.choose (m + i) m : ℝ)) * (1 - z) ^ (m + 2) * z ^ k := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hrew (m + 1) i (by omega)]
        have hsub1 : m + 1 + i - 1 = m + i := by omega
        have hsub2 : m + 1 - 1 = m := by omega
        have hzp : z ^ i * z ^ (k - i) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
        rw [hsub1, hsub2, pow_succ]
        calc (Nat.choose (m + i) m : ℝ) * (1 - z) ^ (m + 1) * z ^ i * ((1 - z) * z ^ (k - i))
            = (Nat.choose (m + i) m : ℝ) * ((1 - z) ^ (m + 1) * (1 - z)) * (z ^ i * z ^ (k - i)) :=
              by ring
          _ = (Nat.choose (m + i) m : ℝ) * ((1 - z) ^ (m + 1) * (1 - z)) * z ^ k := by rw [hzp]
      rw [hsum_eq]
      have hch : ∑ i ∈ Finset.range (k + 1), Nat.choose (m + i) m = Nat.choose (m + 2 + k - 1) (m + 2 - 1) := by
        have hhk := hockey_stick_choose (m + 2) (m + 2 + k) (by omega) (by omega)
        rw [← hhk]
        refine Finset.sum_nbij (fun i => k + 1 - i)
          (fun i hi => by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [Finset.mem_Icc]; omega)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
            dsimp only at heq; omega)
          (fun a ha => by
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha
            refine ⟨k + 1 - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
          (fun i hi => by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            congr 1; omega)
      rw [← Nat.cast_sum, hch]
    have hts : (∑' k, negBinomShellWeight α (m + 1) (m + 1 + k)) * (∑' k, (1 - z) * z ^ k) = 1 := by
      rw [ih.tsum_eq, hg1.tsum_eq, mul_one]
    rw [hts] at hprod
    simpa only [hconv] using hprod

/-- Exact `α`-tilted `n`-step Syracuse residue probability `μ_{p, c, α, n}(r)` defined by the
unconditional shell disintegration `∑'_k π_{α, n}(n + k) * U_{p, c, n, n + k}(r)`. -/
noncomputable def tiltedSyracuseLawP (p : ℕ) (c : ℤ) (α : ℝ) (n r : ℕ) : ℝ :=
  ∑' k : ℕ, negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r

/-- Summability of the shell disintegration series for every `α > 0` and `n ≥ 1`. -/
lemma summable_shell_disintegration {p : ℕ} {c : ℤ} {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) :
    Summable (fun k : ℕ => negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (negBinomShellWeight_nonneg hα _ _) (by unfold shellProbP; positivity))
    (fun k => ?_)
    (hasSum_negBinomShellWeight hα n hn).summable
  have hle1 : shellProbP p c n (n + k) r ≤ 1 := by
    unfold shellProbP shellCountP
    have hpos : (0 : ℝ) < ((posComps n (n + k)).card : ℝ) := by
      rw [card_posComps_eq_choose n (n + k) hn (by omega)]
      exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ n + k - 1)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  calc negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r
      ≤ negBinomShellWeight α n (n + k) * 1 :=
        mul_le_mul_of_nonneg_left hle1 (negBinomShellWeight_nonneg hα _ _)
    _ = negBinomShellWeight α n (n + k) := mul_one _

/-- **Shell-to-Mixture Uniform Floor Transfer:** if a finite window of shell offsets `W : Finset ℕ`
carries negative-binomial weight `∑_{k ∈ W} π_{α, n}(n + k) ≥ δ` and satisfies a per-shell density
floor `ℓ ≤ p^n * U_{p, c, n, n + k}(r)` for every `k ∈ W`, then `δ * ℓ ≤ p^n * μ_{p, c, α, n}(r)`
with ZERO Jacobian loss. -/
theorem shell_window_floor_implies_mixture_floor {p : ℕ} {c : ℤ} {α δ ℓ : ℝ}
    (hα : 0 < α) (hℓ : 0 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (W : Finset ℕ)
    (hW_mass : δ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k))
    (hW_floor : ∀ k ∈ W, ℓ ≤ shellDensityP p c n (n + k) r) :
    δ * ℓ ≤ (p : ℝ) ^ n * tiltedSyracuseLawP p c α n r := by
  have hsum := summable_shell_disintegration (p := p) (c := c) hα hn r
  have hle_tsum : ∑ k ∈ W, negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r ≤
      tiltedSyracuseLawP p c α n r :=
    hsum.sum_le_tsum W fun k _ =>
      mul_nonneg (negBinomShellWeight_nonneg hα _ _) (by unfold shellProbP; positivity)
  have hpn_nn : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  calc δ * ℓ
      ≤ (∑ k ∈ W, negBinomShellWeight α n (n + k)) * ℓ := mul_le_mul_of_nonneg_right hW_mass hℓ
    _ = ∑ k ∈ W, negBinomShellWeight α n (n + k) * ℓ := Finset.sum_mul ..
    _ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k) * shellDensityP p c n (n + k) r :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hW_floor k hk) (negBinomShellWeight_nonneg hα _ _)
    _ = (p : ℝ) ^ n * ∑ k ∈ W, negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r := by
        unfold shellDensityP; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (p : ℝ) ^ n * tiltedSyracuseLawP p c α n r := mul_le_mul_of_nonneg_left hle_tsum hpn_nn

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellAlgebraBase.lean | Approved | 2027-01-01 -/
