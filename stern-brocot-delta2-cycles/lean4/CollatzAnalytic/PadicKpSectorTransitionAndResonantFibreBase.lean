/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase

/-!
# Doubly-Stochastic `K_p` Sector Transition Matrix and Resonant-Fibre Congruence (`SB-738` Module 1 of 4)

Unconditional finite-ring transfer-operator structure for all odd primes `p ≥ 3` (`p ≥ 5` for
strict self-share bounds), all `c : ℤ` with `p ∤ c`, all `M ≥ 2`, and all `0 < w < 1`
(`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`; zero `MeasureTheory`,
zero `Padic`, zero `ChernoffExpTail`, zero legacy `#613`/`#614`/`#689` hub imports,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/

namespace CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase
open CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase

/-! ## 1. Sector Index, Constant-Sector Projection, and Geometric Circulant Matrix -/

/-- Folded top-digit frequency sector index `min(a.val, p - a.val) ∈ {0, ..., (p - 1) / 2}`. -/
def sectorIdx {p : ℕ} (a : ZMod p) : ℕ := min a.val (p - a.val)

lemma sectorIdx_neg {p : ℕ} [NeZero p] (a : ZMod p) : sectorIdx (-a) = sectorIdx a := by
  unfold sectorIdx; by_cases ha : a = 0; · subst ha; simp
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (ZMod.val_injective p (h0.trans (ZMod.val_zero (n := p)).symm))
    have hlt := ZMod.val_lt a; rw [ZMod.neg_val, ite_eq_right ha, show p - (p - a.val) = a.val by omega, min_comm]

lemma sectorIdx_natCast_of_Icc {p k : ℕ} (hp_odd : p % 2 = 1) (hk : k ∈ Finset.Icc 1 ((p - 1) / 2)) :
    sectorIdx (k : ZMod p) = k := by
  have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; have : NeZero p := ⟨by omega⟩; unfold sectorIdx; rw [ZMod.val_natCast_of_lt (by omega)]; omega

lemma sectorIdx_mem_Icc_of_ne_zero {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) {a : ZMod p} (ha : a ≠ 0) :
    sectorIdx a ∈ Finset.Icc 1 ((p - 1) / 2) := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (ZMod.val_injective p (h0.trans (ZMod.val_zero (n := p)).symm))
  have hlt := ZMod.val_lt a; refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> unfold sectorIdx <;> omega

lemma sectorIdx_eq_iff_eq_or_neg {p : ℕ} [NeZero p] (a b : ZMod p) : sectorIdx a = sectorIdx b ↔ a = b ∨ a = -b := by
  constructor
  · intro heq; unfold sectorIdx at heq; have ha_lt := ZMod.val_lt a; have hb_lt := ZMod.val_lt b
    by_cases h1 : a.val = b.val; · exact Or.inl (ZMod.val_injective p h1)
    · by_cases h2 : a.val + b.val = p
      · right; apply ZMod.val_injective p; have hb0 : b ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at h2; omega
        rw [ZMod.neg_val, ite_eq_right hb0]; omega
      · exfalso; have hmin : min a.val (p - a.val) = min b.val (p - b.val) := heq; omega
  · rintro (rfl | rfl) <;> [rfl; exact sectorIdx_neg b]

lemma natCast_ne_zero_of_Icc {p k : ℕ} (hp_odd : p % 2 = 1) (hk : k ∈ Finset.Icc 1 ((p - 1) / 2)) : (k : ZMod p) ≠ 0 := by
  have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; have : NeZero p := ⟨by omega⟩
  intro h0; have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega

lemma natCast_ne_neg_of_Icc {p k : ℕ} (hp_odd : p % 2 = 1) (hk : k ∈ Finset.Icc 1 ((p - 1) / 2)) : (k : ZMod p) ≠ -(k : ZMod p) := by
  have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; have : NeZero p := ⟨by omega⟩
  intro h; have h2 : ((2 * k : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
  have hv := congrArg ZMod.val h2; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega

/-- Constant-sector projection `P_{k₀'}^{const} g` onto top-digit Fourier modes `{± k₀'}`. -/
def constSectorProj {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (k₀' : ℕ) (g : (ZMod (p ^ m))ˣ → ℂ) (v : (ZMod (p ^ m))ˣ) : ℂ :=
  topDigitFT hp hm g v (k₀' : ZMod p) + topDigitFT hp hm g v (-(k₀' : ZMod p))

private lemma topDigitFT_addTopDigit {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (g : (ZMod (p ^ m))ˣ → ℂ) (v : (ZMod (p ^ m))ˣ) (j k : ZMod p) :
    topDigitFT hp hm g (addTopDigit hp hm v j) k = eModP p (k * j) * topDigitFT hp hm g v k := by
  unfold topDigitFT; rw [mul_left_comm (eModP p (k * j))]; congr 1; rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft j)
    (fun i => g (addTopDigit hp hm (addTopDigit hp hm v j) i) * star (eModP p (k * i)))
    (fun l => eModP p (k * j) * (g (addTopDigit hp hm v l) * star (eModP p (k * l))))
    (fun i => by
      change g (addTopDigit hp hm (addTopDigit hp hm v j) i) * star (eModP p (k * i)) =
        eModP p (k * j) * (g (addTopDigit hp hm v (j + i)) * star (eModP p (k * (j + i))))
      rw [addTopDigit_add, star_eModP_eq_neg, star_eModP_eq_neg]
      calc _ = g (addTopDigit hp hm v (j + i)) * (eModP p (k * j) * eModP p (-(k * (j + i)))) := by
              congr 1; rw [eModP_mul_eModP]; congr 1; ring
        _ = _ := by ring)

private lemma topDigit_sum_shift {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (F : (ZMod (p ^ m))ˣ → ℝ) (S : Finset (ZMod (p ^ m))ˣ)
    (hS : ∀ v j, v ∈ S ↔ addTopDigit hp hm v j ∈ S) :
    ∑ v ∈ S, F v = ∑ v ∈ S, (p : ℝ)⁻¹ * ∑ j : ZMod p, F (addTopDigit hp hm v j) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinv : ∀ j : ZMod p, ∑ v ∈ S, F (addTopDigit hp hm v j) = ∑ v ∈ S, F v := fun j =>
    Finset.sum_nbij' (fun v => addTopDigit hp hm v j) (fun z => addTopDigit hp hm z (-j))
      (fun v hv => (hS v j).mp hv) (fun z hz => (hS z (-j)).mp hz)
      (fun _ _ => by rw [addTopDigit_add, add_neg_cancel, addTopDigit_zero])
      (fun _ _ => by rw [addTopDigit_add, neg_add_cancel, addTopDigit_zero]) (fun _ _ => rfl)
  simp_rw [hinv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]

/-- Exact fibre-Parseval formula for `‖P_{k₀'}^{const} g‖²` (`1 ≤ k₀' ≤ (p - 1) / 2`). -/
lemma haarNormSq_constSectorProj_eq {p m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
    [NeZero p] [NeZero (p ^ m)] {k₀' : ℕ} (hk₀' : k₀' ∈ Finset.Icc 1 ((p - 1) / 2))
    (g : (ZMod (p ^ m))ˣ → ℂ) :
    haarNormSq (constSectorProj hp hm k₀' g) =
      ((p ^ m).totient : ℝ)⁻¹ * ∑ v : (ZMod (p ^ m))ˣ,
        (‖topDigitFT hp hm g v (k₀' : ZMod p)‖ ^ 2 + ‖topDigitFT hp hm g v (-(k₀' : ZMod p))‖ ^ 2) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  set k : ZMod p := (k₀' : ZMod p); have hne : k ≠ -k := natCast_ne_neg_of_Icc hp_odd hk₀'
  have hnorm_e : ∀ a : ZMod p, eModP p a * star (eModP p a) = 1 := fun a => by
    rw [star_eModP_eq_neg, eModP_mul_eModP, add_neg_cancel, eModP_zero]
  have hfib : ∀ v : (ZMod (p ^ m))ˣ,
      (p : ℝ)⁻¹ * ∑ j : ZMod p, ‖constSectorProj hp hm k₀' g (addTopDigit hp hm v j)‖ ^ 2 =
      ‖topDigitFT hp hm g v k‖ ^ 2 + ‖topDigitFT hp hm g v (-k)‖ ^ 2 := fun v => Complex.ofReal_injective <| by
    set A := topDigitFT hp hm g v k; set B := topDigitFT hp hm g v (-k)
    have hterm : ∀ j : ZMod p,
        constSectorProj hp hm k₀' g (addTopDigit hp hm v j) * star (constSectorProj hp hm k₀' g (addTopDigit hp hm v j)) =
        (A * star A + B * star B) + (A * star B) * eModP p ((2 * k) * j) + (B * star A) * eModP p ((-(2 * k)) * j) := fun j => by
      unfold constSectorProj; rw [topDigitFT_addTopDigit hp hm g v j k, topDigitFT_addTopDigit hp hm g v j (-k)]
      simp only [star_add, star_mul']
      have h3 : eModP p (k * j) * star (eModP p ((-k) * j)) = eModP p ((2 * k) * j) := by
        rw [star_eModP_eq_neg, eModP_mul_eModP]; congr 1; ring
      have h4 : eModP p ((-k) * j) * star (eModP p (k * j)) = eModP p ((-(2 * k)) * j) := by
        rw [star_eModP_eq_neg, eModP_mul_eModP]; congr 1; ring
      linear_combination (A * star A) * hnorm_e (k * j) + (B * star B) * hnorm_e ((-k) * j) +
        (A * star B) * h3 + (B * star A) * h4
    push_cast; simp_rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h2k_ne : (2 * k : ZMod p) ≠ 0 := fun h0 => hne (by linear_combination h0)
    have hz1 := sum_eModP_orthog (2 * k); rw [ite_eq_right h2k_ne] at hz1
    have hz2 := sum_eModP_orthog (-(2 * k)); rw [ite_eq_right (neg_ne_zero.mpr h2k_ne)] at hz2
    rw [hz1, hz2]; field_simp [hp_ne]; ring
  unfold haarNormSq; congr 1
  rw [topDigit_sum_shift hp hm (fun v => ‖constSectorProj hp hm k₀' g v‖ ^ 2) Finset.univ (fun _ _ => by simp)]
  exact Finset.sum_congr rfl fun v _ => hfib v

/-- Exact `(u, M, c)`-independent geometric circulant sector transition entry `M_{k₀ → k₀'}(p, w)`. -/
def kpTransitionEntry (p : ℕ) (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ 1)] (w : ℝ) (k₀ k₀' : ℕ) : ℝ :=
  let d₁ := ordTwoModPow p 1 hp_odd
  ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) *
    ∑ t ∈ Finset.range d₁, if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) else 0

private lemma sum_w_sq_eq_geom {d₁ : ℕ} {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hd1 : 0 < d₁) :
    ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) * ∑ t ∈ Finset.range d₁, w ^ (2 * t) = 1 := by
  have hw2m1 : w ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 : 1 - w ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 - w ^ (2 * d₁) ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)]
  have hsum : ∑ t ∈ Finset.range d₁, w ^ (2 * t) = (1 - w ^ (2 * d₁)) / (1 - w ^ 2) := by
    simp_rw [show ∀ t : ℕ, w ^ (2 * t) = (w ^ 2) ^ t from fun t => by rw [pow_mul]]
    rw [geom_sum_eq (by nlinarith : w ^ 2 ≠ 1), ← pow_mul]; field_simp [h1, hw2m1]; ring
  rw [hsum]; field_simp [h1, h2]

/-- Row sums of `kpTransitionEntry` equal `1` for every `k₀ ∈ {1, ..., (p - 1) / 2}`. -/
theorem kpTransitionEntry_row_sum_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)) :
    ∑ k₀' ∈ Finset.Icc 1 ((p - 1) / 2), kpTransitionEntry p hp_odd w k₀ k₀' = 1 := by
  have : Fact p.Prime := ⟨hp⟩; unfold kpTransitionEntry; dsimp only; rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.range (ordTwoModPow p 1 hp_odd),
      ∑ k₀' ∈ Finset.Icc 1 ((p - 1) / 2),
        (if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) else 0) = w ^ (2 * t) := fun t _ => by
    have hmem := sectorIdx_mem_Icc_of_ne_zero hp_odd
      (mul_ne_zero (natCast_ne_zero_of_Icc hp_odd hk₀) (isUnit_two_pow_mod_p hp_odd (1 + t)).ne_zero)
    rw [Finset.sum_eq_single (sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)))
      (fun _ _ h => ite_eq_right h.symm) (fun h => absurd hmem h), ite_eq_left rfl]
  rw [Finset.sum_congr rfl hinner]; exact sum_w_sq_eq_geom hw0 hw1 (ordTwoModPow_pos p 1 hp_odd)

/-- Column sums of `kpTransitionEntry` equal `1` for every `k₀' ∈ {1, ..., (p - 1) / 2}`. -/
theorem kpTransitionEntry_col_sum_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {k₀' : ℕ} (hk₀' : k₀' ∈ Finset.Icc 1 ((p - 1) / 2)) :
    ∑ k₀ ∈ Finset.Icc 1 ((p - 1) / 2), kpTransitionEntry p hp_odd w k₀ k₀' = 1 := by
  have : Fact p.Prime := ⟨hp⟩; unfold kpTransitionEntry; dsimp only; rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.range (ordTwoModPow p 1 hp_odd),
      ∑ k₀ ∈ Finset.Icc 1 ((p - 1) / 2),
        (if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) else 0) = w ^ (2 * t) := fun t _ => by
    set u : ZMod p := (2 : ZMod p) ^ (1 + t); have hu_ne : u ≠ 0 := (isUnit_two_pow_mod_p hp_odd (1 + t)).ne_zero
    set target := sectorIdx ((k₀' : ZMod p) * u⁻¹)
    have ht_mem := sectorIdx_mem_Icc_of_ne_zero hp_odd (mul_ne_zero (natCast_ne_zero_of_Icc hp_odd hk₀') (inv_ne_zero hu_ne))
    have hiff : ∀ k₀ ∈ Finset.Icc 1 ((p - 1) / 2), sectorIdx ((k₀ : ZMod p) * u) = k₀' ↔ k₀ = target := fun k₀ hk₀ => by
      rw [← sectorIdx_natCast_of_Icc hp_odd hk₀', sectorIdx_eq_iff_eq_or_neg]
      constructor
      · intro h; rw [← sectorIdx_natCast_of_Icc hp_odd hk₀]
        refine (sectorIdx_eq_iff_eq_or_neg _ _).mpr ?_
        rcases h with h1 | h2
        · left; field_simp [hu_ne]; exact h1
        · right; field_simp [hu_ne]; linear_combination h2
      · intro h
        rcases (sectorIdx_eq_iff_eq_or_neg _ _).mp ((sectorIdx_natCast_of_Icc hp_odd hk₀).trans h) with h1 | h2
        · left; rw [h1]; field_simp [hu_ne]
        · right; rw [h2]; field_simp [hu_ne]
    rw [Finset.sum_eq_single target (fun k₀ hk₀ hne => ite_eq_right fun heq => hne ((hiff k₀ hk₀).mp heq))
      (fun h => absurd ht_mem h), ite_eq_left ((hiff target ht_mem).mpr rfl)]
  rw [Finset.sum_congr rfl hinner]; exact sum_w_sq_eq_geom hw0 hw1 (ordTwoModPow_pos p 1 hp_odd)

/-! ## 2. Exact Diagonal Self-Share Closed Forms and Universal Bounds -/

private lemma self_hit_iff_two_pow_eq_one_or_neg_one {p k₀ t : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)) :
    sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀ ↔
      (2 : ZMod p) ^ (1 + t) = 1 ∨ (2 : ZMod p) ^ (1 + t) = -1 := by
  have : Fact p.Prime := ⟨hp⟩; have hk_ne := natCast_ne_zero_of_Icc hp_odd hk₀
  have hs := sectorIdx_natCast_of_Icc hp_odd hk₀
  constructor
  · intro h; rcases (sectorIdx_eq_iff_eq_or_neg _ _).mp (h.trans hs.symm) with h1 | h2
    · exact Or.inl (mul_left_cancel₀ hk_ne (by linear_combination h1))
    · exact Or.inr (mul_left_cancel₀ hk_ne (by linear_combination h2))
  · rintro (h1 | h2)
    · rw [h1, mul_one, hs]
    · rw [h2, mul_neg_one, sectorIdx_neg, hs]

private lemma two_pow_eq_neg_one_iff_of_even_ord {p t : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] (heven : Even (ordTwoModPow p 1 hp_odd)) (ht : t < ordTwoModPow p 1 hp_odd) :
    (2 : ZMod p) ^ (1 + t) = -1 ↔ t = ordTwoModPow p 1 hp_odd / 2 - 1 := by
  have : Fact p.Prime := ⟨hp⟩; set d₁ := ordTwoModPow p 1 hp_odd; set h := d₁ / 2
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd; have h2h : d₁ = 2 * h := by obtain ⟨k, hk⟩ := heven; omega
  have hhh : (2 : ZMod p) ^ h = -1 := by
    have hsq : ((2 : ZMod p) ^ h) ^ 2 = 1 := by rw [← pow_mul, show h * 2 = d₁ by omega, two_pow_ordTwoModPow_one_mod_p hp_odd]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso; have := Nat.le_of_dvd (by omega : 0 < h) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h1); omega
    · exact hm1
  constructor
  · intro heq; have hpow : (2 : ZMod p) ^ (1 + t) = (2 : ZMod p) ^ h := heq.trans hhh.symm
    have hdvd_diff : ∀ {a b : ℕ}, a ≤ b → b - a < d₁ → (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → a = b := fun {a b} hab hlt he => by
      by_contra hne; have h1 : (2 : ZMod p) ^ (b - a) = 1 := (isUnit_two_pow_mod_p hp_odd a).mul_left_cancel (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, he])
      exact absurd (Nat.le_of_dvd (by omega) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h1)) (not_le_of_gt hlt)
    have h1t : 1 + t = h := by rcases le_total (1 + t) h with hle | hle <;> [exact hdvd_diff hle (by omega) hpow; exact (hdvd_diff hle (by omega) hpow.symm).symm]
    omega
  · intro rfl; rw [show 1 + (h - 1) = h by omega, hhh]

private lemma two_pow_ne_neg_one_of_odd_ord {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] (hodd : Odd (ordTwoModPow p 1 hp_odd)) : (2 : ZMod p) ^ k ≠ -1 := fun hk => by
  have : Fact p.Prime := ⟨hp⟩
  have h2k : (2 : ZMod p) ^ (2 * k) = 1 := by rw [show 2 * k = k * 2 by ring, pow_mul, hk]; norm_num
  have h1 : (2 : ZMod p) ^ k = 1 := (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr
    ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h2k))
  exact (isUnit_two_pow_mod_p hp_odd 1).ne_zero (by rw [pow_one]; linear_combination h1.symm.trans hk)

/-- Strict self-share `< 1` for every odd prime `p ≥ 5` and all `0 < w < 1`. -/
theorem kpTransitionEntry_self_lt_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)) :
    kpTransitionEntry p hp_odd w k₀ k₀ < 1 := by
  have : Fact p.Prime := ⟨hp⟩; set d₁ := ordTwoModPow p 1 hp_odd
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hpref_pos : 0 < (1 - w ^ 2) / (1 - w ^ (2 * d₁)) :=
    div_pos (by nlinarith) (by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * d₁ ≠ 0)])
  have ht0_miss : ¬ (sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + 0)) = k₀) := by
    rw [self_hit_iff_two_pow_eq_one_or_neg_one hp hp_odd hk₀, show 1 + 0 = 1 by omega, pow_one]
    rintro (h1 | h2)
    · have hv : ((1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h1
      have := congrArg ZMod.val hv; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    · have hv : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h2
      have := congrArg ZMod.val hv; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have hsum_lt : ∑ t ∈ Finset.range d₁,
      (if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀ then w ^ (2 * t) else 0) <
      ∑ t ∈ Finset.range d₁, w ^ (2 * t) :=
    Finset.sum_lt_sum (fun t _ => by split_ifs <;> [exact le_rfl; exact pow_nonneg hw0.le _])
      ⟨0, Finset.mem_range.mpr hd1_pos, by rw [ite_eq_right ht0_miss]; positivity⟩
  unfold kpTransitionEntry; dsimp only
  calc _ < ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) * ∑ t ∈ Finset.range d₁, w ^ (2 * t) :=
        mul_lt_mul_of_pos_left hsum_lt hpref_pos
    _ = 1 := sum_w_sq_eq_geom hw0 hw1 hd1_pos

/-- Exact self-share closed form when `d₁ = ord_p(2)` is even. -/
theorem kpTransitionEntry_self_eq_even_d1 {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (heven : Even (ordTwoModPow p 1 hp_odd)) {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)) :
    let d₁ := ordTwoModPow p 1 hp_odd
    kpTransitionEntry p hp_odd w k₀ k₀ = (1 - w ^ 2) * w ^ (d₁ - 2) / (1 - w ^ d₁) := by
  intro d₁; have : Fact p.Prime := ⟨hp⟩
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hd1_ge2 : 2 ≤ d₁ := by obtain ⟨h, hh⟩ := heven; omega
  have h1wd : 1 - w ^ d₁ ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 hd1_pos.ne']
  have hplus_ne : 1 + w ^ d₁ ≠ 0 := by positivity
  set t₁ := d₁ / 2 - 1; set t₂ := d₁ - 1; have ht_ne : t₁ ≠ t₂ := by obtain ⟨h, hh⟩ := heven; omega
  have hhit : ∀ t ∈ Finset.range d₁, sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀ ↔ t = t₁ ∨ t = t₂ := fun t ht => by
    rw [self_hit_iff_two_pow_eq_one_or_neg_one hp hp_odd hk₀, two_pow_mod_p_eq_one_iff_ord_dvd hp_odd,
      two_pow_eq_neg_one_iff_of_even_ord hp hp_odd heven (Finset.mem_range.mp ht)]
    have hlt := Finset.mem_range.mp ht
    constructor
    · rintro (⟨q, hq⟩ | h); · right; have : q = 1 := by by_contra hq1; rcases lt_or_gt_of_ne hq1 with a | b <;> [simp [show q = 0 by omega] at hq; nlinarith]
                              subst this; omega
      · exact Or.inl h
    · rintro (rfl | rfl) <;> [exact Or.inr rfl; exact Or.inl ⟨1, by omega⟩]
  have hsum : ∑ t ∈ Finset.range d₁, (if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀ then w ^ (2 * t) else 0) =
      w ^ (d₁ - 2) * (1 + w ^ d₁) := by
    have h1 := Finset.sum_congr (s₁ := Finset.range d₁) rfl fun t ht => if_congr (hhit t ht) (rfl : w ^ (2 * t) = _) (rfl : (0 : ℝ) = 0)
    have hpair : ({t₁, t₂} : Finset ℕ) ⊆ Finset.range d₁ := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [h1, ← Finset.sum_subset hpair (fun x _ hxn => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxn; exact ite_eq_right (by tauto)),
      Finset.sum_pair ht_ne, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
      show 2 * t₁ = d₁ - 2 by obtain ⟨h, hh⟩ := heven; omega, show 2 * t₂ = (d₁ - 2) + d₁ by omega, pow_add]; ring
  unfold kpTransitionEntry; dsimp only
  change ((1 - w ^ 2) / (1 - w ^ (2 * d₁))) * (∑ t ∈ Finset.range d₁, if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀ then w ^ (2 * t) else 0) = _
  rw [hsum, show 1 - w ^ (2 * d₁) = (1 - w ^ d₁) * (1 + w ^ d₁) by rw [show 2 * d₁ = d₁ * 2 by ring, pow_mul]; ring]
  field_simp [h1wd, hplus_ne]

/-- Exact self-share closed form when `d₁ = ord_p(2)` is odd. -/
theorem kpTransitionEntry_self_eq_odd_d1 {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] (hodd : Odd (ordTwoModPow p 1 hp_odd)) (w : ℝ)
    {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)) :
    let d₁ := ordTwoModPow p 1 hp_odd
    kpTransitionEntry p hp_odd w k₀ k₀ = (1 - w ^ 2) * w ^ (2 * d₁ - 2) / (1 - w ^ (2 * d₁)) := by
  intro d₁; have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hsum : ∑ t ∈ Finset.range d₁,
      (if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀ then w ^ (2 * t) else 0) = w ^ (2 * d₁ - 2) := by
    rw [Finset.sum_eq_single (d₁ - 1)]
    · rw [ite_eq_left ((self_hit_iff_two_pow_eq_one_or_neg_one hp hp_odd hk₀).mpr
        (Or.inl (by rw [show 1 + (d₁ - 1) = d₁ by omega, two_pow_ordTwoModPow_one_mod_p hp_odd])))]
      congr 1; omega
    · intro t ht hne; rw [ite_eq_right]; intro hh
      rcases (self_hit_iff_two_pow_eq_one_or_neg_one hp hp_odd hk₀).mp hh with h1 | h2
      · obtain ⟨q, hq⟩ := (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h1; have hlt := Finset.mem_range.mp ht
        have : q = 1 := by by_contra hq1; rcases lt_or_gt_of_ne hq1 with a | b <;> [simp [show q = 0 by omega] at hq; nlinarith]
        subst this; omega
      · exact two_pow_ne_neg_one_of_odd_ord hp hp_odd hodd h2
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  unfold kpTransitionEntry; dsimp only; rw [hsum, div_mul_eq_mul_div]

private lemma geom_self_share_bound {h : ℕ} (hh : 2 ≤ h) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    (1 - w ^ 2) * w ^ (2 * h - 2) / (1 - w ^ (2 * h)) < 1 / (h : ℝ) := by
  have hw2_lt : w ^ 2 < 1 := by nlinarith
  have h1wh : 0 < 1 - w ^ (2 * h) := by linarith [pow_lt_one₀ hw0.le hw1 (by omega : 2 * h ≠ 0)]
  rw [div_lt_div_iff₀ h1wh (by positivity : (0 : ℝ) < h), one_mul]
  have hsum : 1 - w ^ (2 * h) = (1 - w ^ 2) * ∑ j ∈ Finset.range h, (w ^ 2) ^ j := by
    have hs := geom_sum_mul (w ^ 2) h; rw [← pow_mul] at hs; linarith
  have hlt_sum : (h : ℝ) * w ^ (2 * h - 2) < ∑ j ∈ Finset.range h, (w ^ 2) ^ j := by
    rw [show (h : ℝ) * w ^ (2 * h - 2) = ∑ _j ∈ Finset.range h, (w ^ 2) ^ (h - 1) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pow_mul]; congr 2; omega]
    exact Finset.sum_lt_sum
      (fun j hj => pow_le_pow_of_le_one (sq_nonneg w) hw2_lt.le (by have := Finset.mem_range.mp hj; omega))
      ⟨0, Finset.mem_range.mpr (by omega), pow_lt_pow_right_of_lt_one₀ (sq_pos_of_pos hw0) hw2_lt (by omega)⟩
  rw [hsum]; nlinarith

/-- Universal strict self-share bound `< 2 / (p - 1)` for all `0 < w < 1` on every
primitive-root prime `p ≥ 5`. -/
theorem kpTransitionEntry_self_lt_two_over_p_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ 1)]
    (hprim : ordTwoModPow p 1 hp_odd = p - 1) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.Icc 1 ((p - 1) / 2)) :
    kpTransitionEntry p hp_odd w k₀ k₀ < 2 / ((p : ℝ) - 1) := by
  have heven : Even (ordTwoModPow p 1 hp_odd) := by rw [hprim]; exact ⟨(p - 1) / 2, by omega⟩
  rw [kpTransitionEntry_self_eq_even_d1 hp hp_odd hw0 hw1 heven hk₀, hprim]
  set h := (p - 1) / 2
  have hh_eq : 2 * h = p - 1 := by omega
  have hcast : (h : ℝ) = ((p : ℝ) - 1) / 2 := by
    have : 2 * (h : ℝ) = (p : ℝ) - 1 := by
      rw [← show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
      exact_mod_cast hh_eq
    linarith
  calc (1 - w ^ 2) * w ^ (p - 1 - 2) / (1 - w ^ (p - 1))
      = (1 - w ^ 2) * w ^ (2 * h - 2) / (1 - w ^ (2 * h)) := by rw [hh_eq]
    _ < 1 / (h : ℝ) := geom_self_share_bound (by omega) hw0 hw1
    _ = 2 / ((p : ℝ) - 1) := by rw [hcast]; field_simp [(by linarith [show (5 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp5] : (p : ℝ) - 1 ≠ 0)]

/-! ## 3. Exact Multiplicative Sector-Energy Identity (Independent of `u, M, c`) -/

private lemma two_pow_mod_eq_of_eq {p n t : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] (ht : t < ordTwoModPow p 1 hp_odd)
    (hpow : (2 : ZMod p) ^ (n + 1) = (2 : ZMod p) ^ (1 + t)) : n % ordTwoModPow p 1 hp_odd = t := by
  have : Fact p.Prime := ⟨hp⟩; set d₁ := ordTwoModPow p 1 hp_odd
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hred : (2 : ZMod p) ^ (n % d₁) = (2 : ZMod p) ^ t := by
    have hn : (2 : ZMod p) ^ n = (2 : ZMod p) ^ (n % d₁) := by
      conv_lhs => rw [← Nat.div_add_mod n d₁, pow_add, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow, one_mul]
    rw [← hn]; exact (isUnit_two_pow_mod_p hp_odd 1).mul_left_cancel
      (by rw [pow_one, ← pow_succ', ← pow_succ', show t + 1 = 1 + t by omega]; exact hpow)
  have hlt_n := Nat.mod_lt n hd1_pos
  rcases le_total (n % d₁) t with hle | hle
  · by_contra hne
    have h1 : (2 : ZMod p) ^ (t - n % d₁) = 1 := (isUnit_two_pow_mod_p hp_odd (n % d₁)).mul_left_cancel
      (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hred])
    have := Nat.le_of_dvd (by omega) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h1); omega
  · by_contra hne
    have h1 : (2 : ZMod p) ^ (n % d₁ - t) = 1 := (isUnit_two_pow_mod_p hp_odd t).mul_left_cancel
      (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hred.symm])
    have := Nat.le_of_dvd (by omega) ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h1); omega

private lemma kpOp_eq_w_pow_mul_slice {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (w : ℝ) (u : (ZMod (p ^ m))ˣ → ℂ) (t : ℕ) (ht : t < ordTwoModPow p 1 hp_odd)
    (v : (ZMod (p ^ (m + 1)))ˣ)
    (hres : modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))) = (c : ZMod p) * ((2 : ZMod p) ^ (1 + t))⁻¹) :
    let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (m + 1) hp_odd
    kpOp p c m hp hp_odd hc w u v = ((w ^ t : ℝ) : ℂ) *
      ((((Real.sqrt p * (1 - w) / (1 - w ^ dCod)) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (dCod / d₁), ((w ^ (j * d₁) : ℝ) : ℂ) *
          ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (j * d₁) * (twoUnit p (m + 1) hp_odd ^ (1 + t) * v))) := by
  have : Fact p.Prime := ⟨hp⟩; intro d₁ dCod
  have hdvd : d₁ ∣ dCod := ordTwoModPow_one_dvd_succ hp_odd
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hq_eq : dCod / d₁ * d₁ = dCod := Nat.div_mul_cancel hdvd
  unfold kpOp mwOp; dsimp only
  have hrew : ∑ n ∈ Finset.range dCod,
      ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (n + 1) * v) =
      ∑ n ∈ (Finset.range dCod).filter (fun n => n % d₁ = t),
        ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (n + 1) * v) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hmod : n % d₁ = t
    · simp [hmod]
    · rw [ite_eq_right hmod]
      suffices h0 : ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (n + 1) * v) = 0 by rw [h0, mul_zero]
      refine ecOp_eq_zero_of_not_mem hp hc u fun him => ?_
      rcases Finset.mem_image.mp him with ⟨y, _, hy⟩
      have hm_eq := congrArg (fun z : (ZMod (p ^ (m + 1)))ˣ => modPCast (by omega : 1 ≤ m + 1) (z : ZMod (p ^ (m + 1)))) hy
      rw [ecEmbed_val, map_intCast, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow,
        modPCast_twoUnit (by omega : 1 ≤ m + 1) hp_odd, hres] at hm_eq
      push_cast at hm_eq; simp at hm_eq
      have hmul := congrArg (· * (2 : ZMod p) ^ (1 + t)) hm_eq
      have hu := ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd (1 + t))
      have hpow_eq : (2 : ZMod p) ^ (n + 1) = (2 : ZMod p) ^ (1 + t) :=
        mul_left_cancel₀ hc_ne <| by
          have hm1 : (c : ZMod p) * (2 : ZMod p) ^ (1 + t) =
              (2 : ZMod p) ^ (n + 1) * (c : ZMod p) * (((2 : ZMod p) ^ (1 + t))⁻¹ * (2 : ZMod p) ^ (1 + t)) := by
            linear_combination hmul
          rw [hu, mul_one] at hm1; linear_combination -hm1
      exact hmod (two_pow_mod_eq_of_eq hp hp_odd ht hpow_eq)
  rw [hrew]
  have hbij : ∑ n ∈ (Finset.range dCod).filter (fun n => n % d₁ = t),
      ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (n + 1) * v) =
      ∑ j ∈ Finset.range (dCod / d₁), ((w ^ (j * d₁ + t) : ℝ) : ℂ) *
        ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (j * d₁) * (twoUnit p (m + 1) hp_odd ^ (1 + t) * v)) :=
    (Finset.sum_nbij' (fun j => j * d₁ + t) (fun n => n / d₁)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have hj' := Finset.mem_range.mp hj
        have : j * d₁ + d₁ ≤ dCod := by nlinarith
        omega), by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]⟩)
      (fun n hn => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
        have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        rw [mul_comm]; exact lt_of_lt_of_le hn' hq_eq.symm.le)))
      (fun j _ => by rw [mul_comm j d₁, Nat.mul_add_div hd1_pos, Nat.div_eq_of_lt ht, add_zero])
      (fun n hn => by
        have hm := (Finset.mem_filter.mp hn).2; have hdm := Nat.div_add_mod n d₁
        rw [mul_comm]; omega)
      (fun j _ => by
        rw [← mul_assoc, ← pow_add, show j * d₁ + (1 + t) = j * d₁ + t + 1 by omega])).symm
  rw [hbij, ← mul_assoc, mul_comm ((w ^ t : ℝ) : ℂ), mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_add, Complex.ofReal_mul]; ring

/-- **Pillar 1 (exact multiplicative sector transition theorem):**
for all odd primes `p`, `p ∤ c`, `M ≥ 2`, `0 < w < 1`, `k₀ : ℕ`, `k₀' ∈ {1, ..., (p - 1) / 2}`, and
`u ∈ V_M^{(k₀)}`, `‖P_{k₀'}^{const} K_p u‖² = M_{k₀ → k₀'}(p, w) * ‖K_p u‖²`. -/
theorem kpOp_const_sector_energy_eq_transition_mul {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {k₀ k₀' : ℕ} (hk₀' : k₀' ∈ Finset.Icc 1 ((p - 1) / 2))
    {u : (ZMod (p ^ m))ˣ → ℂ} (hu : inHyperbolaSector hp hm (k₀ : ZMod p) u) :
    haarNormSq (constSectorProj hp (by omega : 2 ≤ m + 1) k₀' (kpOp p c m hp hp_odd hc w u)) =
      kpTransitionEntry p hp_odd w k₀ k₀' * haarNormSq (kpOp p c m hp hp_odd hc w u) := by
  have : Fact p.Prime := ⟨hp⟩
  set d₁ := ordTwoModPow p 1 hp_odd; set dCod := ordTwoModPow p (m + 1) hp_odd
  set g := kpOp p c m hp hp_odd hc w u
  set H : (ZMod (p ^ (m + 1)))ˣ → ℂ := fun z =>
    (((Real.sqrt p * (1 - w) / (1 - w ^ dCod)) : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (dCod / d₁), ((w ^ (j * d₁) : ℝ) : ℂ) * ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (j * d₁) * z)
  set C : ℕ → Finset (ZMod (p ^ (m + 1)))ˣ := fun t =>
    Finset.univ.filter fun v : (ZMod (p ^ (m + 1)))ˣ =>
      modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))) = (c : ZMod p) * ((2 : ZMod p) ^ (1 + t))⁻¹
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  obtain ⟨hsupp, hmodes⟩ := kpOp_maps_sector_to_c_mul_h1_and_hyperbola_modes hp hp_odd hm hc w (k₀ : ZMod p) hu
  have hdisj : Set.PairwiseDisjoint (Finset.range d₁ : Set ℕ) C := fun t₁ ht₁ t₂ ht₂ hne => by
    change Disjoint (C t₁) (C t₂); rw [Finset.disjoint_left]; intro v hv1 hv2
    have heq : ((2 : ZMod p) ^ (1 + t₁))⁻¹ = ((2 : ZMod p) ^ (1 + t₂))⁻¹ :=
      mul_left_cancel₀ hc_ne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    have h1 := Finset.mem_range.mp ht₁; have h2 := Finset.mem_range.mp ht₂
    exact hne (by have := two_pow_inv_inj_Icc hp_odd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) heq; omega)
  have hcover : ∀ v : (ZMod (p ^ (m + 1)))ˣ, g v ≠ 0 → ∃ t ∈ Finset.range d₁, v ∈ C t := fun v hgv => by
    obtain ⟨j, hj, hmod⟩ := hsupp v hgv; have hj_lt := Finset.mem_range.mp hj
    set t := d₁ - 1 - j
    refine ⟨t, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hpow1 : (2 : ZMod p) ^ j * (2 : ZMod p) ^ (1 + t) = 1 := by
      rw [← pow_add, show j + (1 + t) = d₁ by omega, two_pow_ordTwoModPow_one_mod_p hp_odd]
    rw [hmod]; congr 1
    calc (2 : ZMod p) ^ j = (2 : ZMod p) ^ j * ((2 : ZMod p) ^ (1 + t) * ((2 : ZMod p) ^ (1 + t))⁻¹) := by
            rw [ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd (1 + t)), mul_one]
      _ = ((2 : ZMod p) ^ (1 + t))⁻¹ := by rw [← mul_assoc, hpow1, one_mul]
  set SH := ∑ z ∈ Finset.univ.filter (fun z : (ZMod (p ^ (m + 1)))ˣ =>
    modPCast (by omega : 1 ≤ m + 1) (z : ZMod (p ^ (m + 1))) = (c : ZMod p)), ‖H z‖ ^ 2
  have hslice_norm : ∀ t ∈ Finset.range d₁, ∑ v ∈ C t, ‖g v‖ ^ 2 = w ^ (2 * t) * SH := fun t ht => by
    set u2 := twoUnit p (m + 1) hp_odd ^ (1 + t)
    have hinv_u2 : modPCast (by omega : 1 ≤ m + 1) ((u2⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = ((2 : ZMod p) ^ (1 + t))⁻¹ := by
      have hm1 : (2 : ZMod p) ^ (1 + t) * modPCast (by omega : 1 ≤ m + 1) ((u2⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1 := by
        have h1 : modPCast (by omega : 1 ≤ m + 1) (u2 : ZMod (p ^ (m + 1))) *
            modPCast (by omega : 1 ≤ m + 1) ((u2⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        rwa [Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit (by omega : 1 ≤ m + 1) hp_odd] at h1
      calc _ = ((2 : ZMod p) ^ (1 + t))⁻¹ * ((2 : ZMod p) ^ (1 + t) * modPCast (by omega : 1 ≤ m + 1) ((u2⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1)))) := by
                rw [← mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_two_pow_mod_p hp_odd (1 + t)), one_mul]
        _ = _ := by rw [hm1, mul_one]
    calc ∑ v ∈ C t, ‖g v‖ ^ 2
        = ∑ v ∈ C t, w ^ (2 * t) * ‖H (u2 * v)‖ ^ 2 := Finset.sum_congr rfl fun v hv => by
            dsimp only [g, H]
            rw [kpOp_eq_w_pow_mul_slice hp hp_odd hc w u t (Finset.mem_range.mp ht) v (Finset.mem_filter.mp hv).2,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hw0.le t), mul_pow, ← pow_mul, mul_comm t 2]
      _ = w ^ (2 * t) * ∑ v ∈ C t, ‖H (u2 * v)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = w ^ (2 * t) * SH := congrArg (w ^ (2 * t) * ·) <|
            Finset.sum_nbij' (fun v => u2 * v) (fun z => u2⁻¹ * z)
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit (by omega : 1 ≤ m + 1) hp_odd,
                  (Finset.mem_filter.mp hv).2, mul_left_comm, ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod_p hp_odd (1 + t)), mul_one]⟩)
              (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Units.val_mul, map_mul, hinv_u2, (Finset.mem_filter.mp hz).2, mul_comm]⟩)
              (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)
  have hfull_sum : ∑ v : (ZMod (p ^ (m + 1)))ˣ, ‖g v‖ ^ 2 = (∑ t ∈ Finset.range d₁, w ^ (2 * t)) * SH := by
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.range d₁).biUnion C)) (fun v _ hnv => by
      have : g v = 0 := by by_contra hne; obtain ⟨t, ht, hvt⟩ := hcover v hne; exact hnv (Finset.mem_biUnion.mpr ⟨t, ht, hvt⟩)
      rw [this, norm_zero, sq, mul_zero]), Finset.sum_biUnion hdisj, Finset.sum_congr rfl hslice_norm, ← Finset.sum_mul]
  have hmode_slice : ∀ t ∈ Finset.range d₁,
      ∑ v ∈ C t, (‖topDigitFT hp (by omega : 2 ≤ m + 1) g v (k₀' : ZMod p)‖ ^ 2 +
        ‖topDigitFT hp (by omega : 2 ≤ m + 1) g v (-(k₀' : ZMod p))‖ ^ 2) =
      if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) * SH else 0 := fun t ht => by
    have htarget : ∀ v ∈ C t, (k₀ : ZMod p) * (c : ZMod p) * (modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))))⁻¹ =
        (k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t) := fun v hv => by
      rw [(Finset.mem_filter.mp hv).2, mul_inv, inv_inv, mul_assoc, mul_inv_cancel_left₀ hc_ne]
    by_cases hhit : sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀'
    · rw [ite_eq_left hhit, ← hslice_norm t ht,
        topDigit_sum_shift hp (by omega : 2 ≤ m + 1) (fun v => ‖g v‖ ^ 2) (C t) (fun v j => by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, modPCast_addTopDigit])]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hp_eq : (p : ℝ)⁻¹ * ∑ j : ZMod p, ‖g (addTopDigit hp (by omega : 2 ≤ m + 1) v j)‖ ^ 2 =
          ∑ k : ZMod p, ‖topDigitFT hp (by omega : 2 ≤ m + 1) g v k‖ ^ 2 :=
        Complex.ofReal_injective <| by
          have := topDigitFT_fibre_parseval hp (by omega : 2 ≤ m + 1) g g v v
          push_cast; simp_rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
          exact this
      rw [hp_eq, ← Finset.sum_subset (Finset.subset_univ ({(k₀' : ZMod p), -(k₀' : ZMod p)} : Finset (ZMod p))) (fun k _ hkn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkn
        have h1 : k ≠ (k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t) := fun he => by
          have hs : sectorIdx k = sectorIdx (k₀' : ZMod p) := by rw [he, hhit, sectorIdx_natCast_of_Icc hp_odd hk₀']
          rcases (sectorIdx_eq_iff_eq_or_neg _ _).mp hs with a | b <;> [exact hkn.1 a; exact hkn.2 b]
        have h2 : k ≠ -((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) := fun he => by
          have hs : sectorIdx k = sectorIdx (k₀' : ZMod p) := by rw [he, sectorIdx_neg, hhit, sectorIdx_natCast_of_Icc hp_odd hk₀']
          rcases (sectorIdx_eq_iff_eq_or_neg _ _).mp hs with a | b <;> [exact hkn.1 a; exact hkn.2 b]
        rw [hmodes v k (by rw [htarget v hv]; exact h1) (by rw [htarget v hv]; exact h2), norm_zero, sq, mul_zero]),
        Finset.sum_pair (natCast_ne_neg_of_Icc hp_odd hk₀')]
    · rw [ite_eq_right hhit]; refine Finset.sum_eq_zero fun v hv => ?_
      have h1 : (k₀' : ZMod p) ≠ (k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t) := fun he =>
        hhit (by rw [← he, sectorIdx_natCast_of_Icc hp_odd hk₀'])
      have h2 : (k₀' : ZMod p) ≠ -((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) := fun he =>
        hhit (by rw [← sectorIdx_neg, ← he, sectorIdx_natCast_of_Icc hp_odd hk₀'])
      rw [hmodes v (k₀' : ZMod p) (by rw [htarget v hv]; exact h1) (by rw [htarget v hv]; exact h2),
          hmodes v (-(k₀' : ZMod p)) (by rw [htarget v hv]; exact fun he => h2 (by linear_combination -he))
            (by rw [htarget v hv]; exact fun he => h1 (by linear_combination -he))]; simp
  have hproj_sum : ∑ v : (ZMod (p ^ (m + 1)))ˣ,
      (‖topDigitFT hp (by omega : 2 ≤ m + 1) g v (k₀' : ZMod p)‖ ^ 2 +
        ‖topDigitFT hp (by omega : 2 ≤ m + 1) g v (-(k₀' : ZMod p))‖ ^ 2) =
      (∑ t ∈ Finset.range d₁, if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) else 0) * SH := by
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.range d₁).biUnion C)) (fun v _ hnv => by
      have hft0 : ∀ k : ZMod p, topDigitFT hp (by omega : 2 ≤ m + 1) g v k = 0 := fun k => by
        unfold topDigitFT; rw [Finset.sum_eq_zero, mul_zero]; intro j _
        have hg0 : g (addTopDigit hp (by omega : 2 ≤ m + 1) v j) = 0 := by
          by_contra hne; obtain ⟨t, ht, hvt⟩ := hcover _ hne
          exact hnv (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hvt).2; rwa [modPCast_addTopDigit] at this⟩⟩)
        rw [hg0, zero_mul]
      rw [hft0, hft0]; simp), Finset.sum_biUnion hdisj, Finset.sum_congr rfl hmode_slice, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [haarNormSq_constSectorProj_eq hp hp_odd (by omega : 2 ≤ m + 1) hk₀' g, hproj_sum]
  unfold haarNormSq kpTransitionEntry; rw [hfull_sum]; dsimp only [d₁]
  have hS_eq := sum_w_sq_eq_geom hw0 hw1 (ordTwoModPow_pos p 1 hp_odd)
  calc ((p ^ (m + 1)).totient : ℝ)⁻¹ *
        ((∑ t ∈ Finset.range d₁, if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) else 0) * SH)
      = ((1 - w ^ 2) / (1 - w ^ (2 * d₁)) * ∑ t ∈ Finset.range d₁, w ^ (2 * t)) *
          (((p ^ (m + 1)).totient : ℝ)⁻¹ *
            ((∑ t ∈ Finset.range d₁, if sectorIdx ((k₀ : ZMod p) * (2 : ZMod p) ^ (1 + t)) = k₀' then w ^ (2 * t) else 0) * SH)) := by
            rw [hS_eq, one_mul]
    _ = _ := by ring

/-! ## 4. General Resonant-Fibre Congruence and Cardinality Bounds -/

/-- Residue classes `y ∈ c * H_1` with `y + c q_{r d₁} ∈ c * H_1` satisfying `(k₀ ∓ k₀') y ≡ -k₀ c q_{r d₁} (mod p)`. -/
def resonantFibreSet {p : ℕ} (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ 1)] (c : ℤ) (k₀ k₀' : ZMod p) (r : ℕ) : Finset (ZMod p) :=
  let qr : ZMod p := ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p)
  Finset.univ.filter fun y : ZMod p => inCMulH1 hp_odd c y ∧ inCMulH1 hp_odd c (y + (c : ZMod p) * qr) ∧
    ((k₀ - k₀') * y = -k₀ * (c : ZMod p) * qr ∨ (k₀ + k₀') * y = -k₀ * (c : ZMod p) * qr)

private lemma card_linear_sols_le_one {p : ℕ} (hp : p.Prime) [NeZero p] (a b : ZMod p) (hb : b ≠ 0) :
    (Finset.univ.filter fun y : ZMod p => a * y = b).card ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩; by_cases ha : a = 0; · subst ha; simp [hb.symm]
  · exact Finset.card_le_one.mpr fun _ h1 _ h2 => mul_left_cancel₀ ha ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)

/-- At most `2` resonant residue classes for arbitrary `(k₀, k₀', r)` on non-Wieferich odd `p`. -/
theorem resonantFibreSet_card_le_two {p r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] (hc : ¬ ((p : ℤ) ∣ c)) (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1))
    (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) {k₀ : ZMod p} (hk₀ : k₀ ≠ 0) (k₀' : ZMod p) :
    (resonantFibreSet hp_odd c k₀ k₀' r).card ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩; set qr : ZMod p := ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p)
  set rhs : ZMod p := -k₀ * (c : ZMod p) * qr
  have hrhs_ne : rhs ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk₀) (fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)))
    (shiftQuot_ne_zero_mod_p_of_non_wieferich hp hp_odd hnw hr1 hr2)
  set S₁ := Finset.univ.filter fun y : ZMod p => (k₀ - k₀') * y = rhs; set S₂ := Finset.univ.filter fun y : ZMod p => (k₀ + k₀') * y = rhs
  have hsub : resonantFibreSet hp_odd c k₀ k₀' r ⊆ S₁ ∪ S₂ := fun y hy => by
    simp only [resonantFibreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Finset.mem_union.mpr (hy.2.2.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans
    (Nat.add_le_add (card_linear_sols_le_one hp _ rhs hrhs_ne) (card_linear_sols_le_one hp _ rhs hrhs_ne)))

/-- At most `1` diagonal resonant residue class (`k₀ = k₀'`) on non-Wieferich odd `p`. -/
theorem resonantFibreSet_diag_card_le_one {p r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] (hc : ¬ ((p : ℤ) ∣ c)) (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1))
    (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) {k₀ : ZMod p} (hk₀ : k₀ ≠ 0) :
    (resonantFibreSet hp_odd c k₀ k₀ r).card ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩; set qr : ZMod p := ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p)
  set rhs : ZMod p := -k₀ * (c : ZMod p) * qr
  have hrhs_ne : rhs ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk₀) (fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)))
    (shiftQuot_ne_zero_mod_p_of_non_wieferich hp hp_odd hnw hr1 hr2)
  refine (Finset.card_le_card fun y hy => ?_).trans (card_linear_sols_le_one hp (k₀ + k₀) rhs hrhs_ne)
  simp only [resonantFibreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rcases hy.2.2 with h1 | h2; · rw [sub_self, zero_mul] at h1; exact absurd h1.symm hrhs_ne
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩

/-- Empty diagonal resonant-fibre set whenever `ord_p(2)` is odd (e.g. `p = 7, 23`). -/
theorem resonantFibreSet_diag_empty_of_odd_ord {p r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] (hc : ¬ ((p : ℤ) ∣ c)) (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1))
    (hodd : Odd (ordTwoModPow p 1 hp_odd)) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) {k₀ : ZMod p} (hk₀ : k₀ ≠ 0) :
    resonantFibreSet hp_odd c k₀ k₀ r = ∅ := by
  have : Fact p.Prime := ⟨hp⟩; set qr : ZMod p := ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p)
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hrhs_ne : -k₀ * (c : ZMod p) * qr ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk₀) hc_ne)
    (shiftQuot_ne_zero_mod_p_of_non_wieferich hp hp_odd hnw hr1 hr2)
  refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  simp only [resonantFibreSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rcases hy.2.2 with h1 | h2; · rw [sub_self, zero_mul] at h1; exact hrhs_ne h1.symm
  · obtain ⟨j₁, _, hj1⟩ := hy.1; obtain ⟨j₂, _, hj2⟩ := hy.2.1
    have hys_neg : y + (c : ZMod p) * qr = -y := by
      have h0 : y + (y + (c : ZMod p) * qr) = 0 := mul_left_cancel₀ hk₀ (by rw [mul_zero]; linear_combination h2); linear_combination h0
    have hpow : (2 : ZMod p) ^ j₂ = -(2 : ZMod p) ^ j₁ := mul_left_cancel₀ hc_ne (by rw [← hj2, hys_neg, hj1, mul_neg])
    set d₁ := ordTwoModPow p 1 hp_odd; set e := d₁ - j₁ % d₁
    have hinv : (2 : ZMod p) ^ (j₁ + e) = 1 := (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr ⟨j₁ / d₁ + 1, by
      have hdm : d₁ * (j₁ / d₁) + j₁ % d₁ = j₁ := Nat.div_add_mod j₁ d₁
      have hml : j₁ % d₁ < d₁ := Nat.mod_lt j₁ (ordTwoModPow_pos p 1 hp_odd)
      change j₁ + (d₁ - j₁ % d₁) = ordTwoModPow p 1 hp_odd * (j₁ / d₁ + 1)
      have hadd : j₁ + (d₁ - j₁ % d₁) = d₁ * (j₁ / d₁) + d₁ := by omega
      calc j₁ + (d₁ - j₁ % d₁) = d₁ * (j₁ / d₁) + d₁ := hadd
        _ = ordTwoModPow p 1 hp_odd * (j₁ / d₁ + 1) := by ring⟩
    exact two_pow_ne_neg_one_of_odd_ord hp hp_odd hodd (k := j₂ + e) (by rw [pow_add, hpow, neg_mul, ← pow_add, hinv])

end

end CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase

/- APAF Bioinformatics | PadicKpSectorTransitionAndResonantFibreBase.lean | Approved | 2026-12-29 -/
