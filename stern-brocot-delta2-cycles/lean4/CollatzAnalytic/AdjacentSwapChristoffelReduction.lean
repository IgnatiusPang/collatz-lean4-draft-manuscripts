/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ChristoffelClosedFormModD
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.LinearFormBridge

/-!
# Campaign 12 Track 12A Part 2: 3-Term `{2, 3}`-Unit Adjacent-Swap Christoffel Reduction & Padé Cap

Reduces cycle divisibility `(2^S - 3^A) ∣ wordC S w` on perturbations of mechanical words
(and specifically every `Δ(w) = 3` adjacent `[1, 0] <-> [0, 1]` swap on `w^(c)`) to a
non-zero 3-term `{2, 3}`-exponential divisibility condition `(2^S - 3^A) ∣ sturmianSwapY`:
- `swapFront01`, `sturmianSwapY`: front `(0, 1)` swap and 3-term integer form
  `3^(A - jStar) * 2^(mechPos A S c jStar) + ε * (2^(S - r) * 3^A_r - 3^A)`;
- `one_swap_and_adjacent_swap_christoffel_three_term_iff`: exact `iff` reduction for general
  perturbations and adjacent swaps, together with universal non-vanishing `sturmianSwapY ≠ 0`;
- `adjacent_swap_christoffel_archimedean_pade14_and_f2_sharpness`: universal Archimedean bound
  `|sturmianSwapY| < 6 * 2^S`, unconditional sub-quotient non-divisibility (`|Y| < D`),
  effective Padé `κ = 14` quotient cap `|Y| ≤ 180 * 10^55 * S^14 * D`, and Foil `F2`
  (`3x + 5`, `x₀ = 19`, `S = 5, A = 3`) `1`-swap sharpness witness.
-/

namespace CollatzAnalytic.AdjacentSwapChristoffelReduction

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ChristoffelClosedFormModD

/-! ## 1. Front `(0, 1)` Swap Identity & Reduced 3-Term Integer `sturmianSwapY` -/

/-- Periodic swap of indices `0` and `1` modulo `S` on a binary word `w : ℕ → Bool`. -/
def swapFront01 (S : ℕ) (w : ℕ → Bool) (k : ℕ) : Bool :=
  if k % S = 0 then w 1 else if k % S = 1 then w 0 else w k

/-- Reduced 3-term `{2, 3}`-unit integer expression governing `Δ = 3` adjacent Christoffel swaps. -/
def sturmianSwapY (A S c r A_r jStar : ℕ) (ε : ℤ) : ℤ :=
  (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ (mechPos A S c jStar) +
    ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A)

private lemma wordC_swapFront01_eq (A S c : ℕ) (hA : 1 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) :
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    let w_swap : ℕ → Bool := swapFront01 S wc
    onesTotal S wc = A ∧
    (wc 0 ≠ wc 1 →
      onesTotal S w_swap = A ∧
      ((wc 0 = true ∧ wc 1 = false →
          (wordC S w_swap : ℤ) = (christoffelC A S c : ℤ) + (3 : ℤ) ^ (A - 1)) ∧
       (wc 0 = false ∧ wc 1 = true →
          (wordC S w_swap : ℤ) = (christoffelC A S c : ℤ) - (3 : ℤ) ^ (A - 1)))) := by
  intro wc w_swap
  have hS2 : 2 ≤ S := by omega
  have hc_lt : c < S := by omega
  have hones_wc : onesTotal S wc = A := by
    have hcongr : ∀ k < S, wc k = decide (S ≤ (k * A + (S - 1 - c)) % S + A) := fun k hk => by
      simp only [wc, Nat.mod_eq_of_lt hk, decide_eq_decide]
      exact isMechOne_iff_mod hA hAS.le hc_lt hk
    rw [onesTotal_congr hcongr, onesTotal_mod_eq_div A S hA hAS S (S - 1 - c) (by omega),
      Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt (by omega : S - 1 - c < S), add_zero]
  refine ⟨hones_wc, fun hne => ?_⟩
  have hsplit_S : 2 + (S - 2) = S := Nat.add_sub_cancel' hS2
  have h_eq_tail : ∀ k < S - 2, w_swap (k + 2) = wc (k + 2) := by
    intro k hk
    have hk2 : k + 2 < S := by omega
    have hmod : (k + 2) % S = k + 2 := Nat.mod_eq_of_lt hk2
    dsimp only [w_swap, swapFront01]
    rw [hmod]
    simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
  have hones_tail : onesTotal (S - 2) (fun k => w_swap (k + 2)) =
      onesTotal (S - 2) (fun k => wc (k + 2)) := onesTotal_congr h_eq_tail
  have hwc_tail : wordC (S - 2) (fun k => w_swap (k + 2)) =
      wordC (S - 2) (fun k => wc (k + 2)) := wordC_congr h_eq_tail
  have hones2_wc : onesTotal 2 wc = (if wc 0 then 1 else 0) + (if wc 1 then 1 else 0) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, onesTotal_succ, onesTotal_succ]
    simp [onesTotal]
  have hones2_sw : onesTotal 2 w_swap = (if w_swap 0 then 1 else 0) + (if w_swap 1 then 1 else 0) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, onesTotal_succ, onesTotal_succ]
    simp [onesTotal]
  have hw0 : w_swap 0 = wc 1 := by
    dsimp only [w_swap, swapFront01]; simp [Nat.zero_mod]
  have hw1 : w_swap 1 = wc 0 := by
    dsimp only [w_swap, swapFront01]
    have h1m : 1 % S = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m]
    simp
  have hones2_eq : onesTotal 2 w_swap = onesTotal 2 wc := by
    rw [hones2_sw, hones2_wc, hw0, hw1, add_comm]
  have hones_app1 := onesTotal_append 2 (S - 2) wc
  have hones_app2 := onesTotal_append 2 (S - 2) w_swap
  rw [hsplit_S] at hones_app1 hones_app2
  have hones_sw : onesTotal S w_swap = A := by omega
  refine ⟨hones_sw, ?_, ?_⟩
  · rintro ⟨h0, h1⟩
    have hwc_c : wordC S wc = christoffelC A S c :=
      wordC_isMechOne_eq_christoffelC A S c hA hAS.le hc_lt
    have htail_num : onesTotal (S - 2) (fun k => wc (k + 2)) = A - 1 := by
      have h12 : onesTotal 2 wc = 1 := by rw [hones2_wc, h0, h1]; simp
      omega
    have hwc2_wc : wordC 2 wc = 1 := by
      rw [show (2 : ℕ) = 1 + 1 by decide, wordC_succ, wordC_succ]
      simp [wordC, h0, h1]
    have hwc2_sw : wordC 2 w_swap = 2 := by
      rw [show (2 : ℕ) = 1 + 1 by decide, wordC_succ, wordC_succ]
      simp [wordC, hw0, hw1, h0, h1]
    have happ_wc := wordC_append 2 (S - 2) wc
    have happ_sw := wordC_append 2 (S - 2) w_swap
    rw [hsplit_S, hwc_c] at happ_wc
    rw [hsplit_S] at happ_sw
    rw [hwc2_wc, htail_num] at happ_wc
    rw [hwc2_sw, hones_tail, htail_num, hwc_tail] at happ_sw
    have hdiff_nat : wordC S w_swap = christoffelC A S c + 3 ^ (A - 1) := by omega
    exact_mod_cast hdiff_nat
  · rintro ⟨h0, h1⟩
    have hwc_c : wordC S wc = christoffelC A S c :=
      wordC_isMechOne_eq_christoffelC A S c hA hAS.le hc_lt
    have htail_num : onesTotal (S - 2) (fun k => wc (k + 2)) = A - 1 := by
      have h12 : onesTotal 2 wc = 1 := by rw [hones2_wc, h0, h1]; simp
      omega
    have hwc2_wc : wordC 2 wc = 2 := by
      rw [show (2 : ℕ) = 1 + 1 by decide, wordC_succ, wordC_succ]
      simp [wordC, h0, h1]
    have hwc2_sw : wordC 2 w_swap = 1 := by
      rw [show (2 : ℕ) = 1 + 1 by decide, wordC_succ, wordC_succ]
      simp [wordC, hw0, hw1, h0, h1]
    have happ_wc := wordC_append 2 (S - 2) wc
    have happ_sw := wordC_append 2 (S - 2) w_swap
    rw [hsplit_S, hwc_c] at happ_wc
    rw [hsplit_S] at happ_sw
    rw [hwc2_wc, htail_num] at happ_wc
    rw [hwc2_sw, hones_tail, htail_num, hwc_tail] at happ_sw
    have hdiff_nat : wordC S w_swap + 3 ^ (A - 1) = christoffelC A S c := by omega
    have hdiff_Z : (wordC S w_swap : ℤ) + (3 : ℤ) ^ (A - 1) = (christoffelC A S c : ℤ) := by
      exact_mod_cast hdiff_nat
    linarith

private lemma coprime_int_smooth_cycleDen (A S : ℕ) (hA : 1 ≤ A) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S)
    (a b : ℕ) :
    IsCoprime ((3 : ℤ) ^ a * (2 : ℤ) ^ b) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
  have hcop_nat : Nat.Coprime (3 ^ a * 2 ^ b) (2 ^ S - 3 ^ A) :=
    (coprime_diff_smooth (by omega) hA hlt a b).symm
  have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
  rw [← hD_cast, show (3 : ℤ) ^ a * (2 : ℤ) ^ b = ((3 ^ a * 2 ^ b : ℕ) : ℤ) by push_cast; rfl,
    Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  exact hcop_nat

private lemma sturmianSwapY_ne_zero (A S c r A_r jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (_hc : c ≤ S - 2) (hr_lt : r < S) (hSAr : S * A_r = r * A + 1)
    (_hAr_le : A_r ≤ A) (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    sturmianSwapY A S c r A_r jStar ε ≠ 0 := by
  by_cases hspos : 1 ≤ mechPos A S c jStar
  · have hmod2 : sturmianSwapY A S c r A_r jStar ε % 2 ≠ 0 := by
      dsimp only [sturmianSwapY]
      have h1 : (2 : ℤ) ∣ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar :=
        dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h3_odd : ((3 : ℤ) ^ A) % 2 = 1 := by
        have ho : 3 ^ A % 2 = 1 := by simp [Nat.pow_mod]
        exact_mod_cast ho
      rcases h1 with ⟨k1, hk1⟩
      rcases h2 with ⟨k2, hk2⟩
      rw [hk1, hk2]
      rcases hε with rfl | rfl <;> omega
    intro hz
    rw [hz] at hmod2
    simp at hmod2
  · have hs0 : mechPos A S c jStar = 0 := by omega
    have hj0 : jStar = 0 := by
      unfold mechPos at hs0
      by_contra hjnz
      have hge1 : 1 ≤ jStar := by omega
      have hnum : A ≤ jStar * S + c := by nlinarith
      have hdiv : 1 ≤ (jStar * S + c) / A := Nat.div_pos hnum (by omega)
      omega
    subst hj0
    rcases hε with rfl | rfl
    · dsimp only [sturmianSwapY]
      rw [Nat.sub_zero, hs0, pow_zero, mul_one]
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by positivity
      linarith
    · dsimp only [sturmianSwapY]
      rw [Nat.sub_zero, hs0, pow_zero, mul_one]
      intro hz
      have heq_nat : 2 * 3 ^ A = 2 ^ (S - r) * 3 ^ A_r := by
        have heqZ : 2 * (3 : ℤ) ^ A = (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by linarith
        exact_mod_cast heqZ
      by_cases hSr2 : 2 ≤ S - r
      · have h4_dvd : 4 ∣ 2 ^ (S - r) * 3 ^ A_r := by
          have : 4 ∣ 2 ^ (S - r) := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hSr2
            rw [ht, pow_add]
            exact ⟨2 ^ t, by ring⟩
          exact dvd_mul_of_dvd_left this _
        rw [← heq_nat] at h4_dvd
        have h3odd : 3 ^ A % 2 = 1 := by simp [Nat.pow_mod]
        omega
      · have hSr1 : S - r = 1 := by omega
        rw [hSr1, pow_one] at heq_nat
        have h3eq : 3 ^ A = 3 ^ A_r := by omega
        have hA_eq_Ar : A = A_r := (Nat.pow_right_injective (by decide : 1 < 3)) h3eq
        rw [← hA_eq_Ar] at hSAr
        have hr_eq : r = S - 1 := by omega
        rw [hr_eq] at hSAr
        have hSA : S * A = (S - 1) * A + 1 := hSAr
        have hdiff : S * A - (S - 1) * A = A := by
          rw [← Nat.sub_mul, Nat.sub_sub_self (by omega), one_mul]
        omega

/-! ## 2. Exact Reduction Equivalence (`iff`) & Universal Archimedean / Padé `κ = 14` Bounds -/

/-- **Principal Declaration 4 (`one_swap_and_adjacent_swap_christoffel_three_term_iff`):**
1. General perturbation `iff`: for any coprime `1 ≤ A < S` (`3^A < 2^S`), `(2^S - 3^A) ∣ wordC S w`
   holds iff `(2^S - 3^A) ∣ 3^(A-1-j*) * 2^(r + mechPos) + (3^A_r - 2^r) * (wordC S w - C_c)`.
2. Adjacent front `(0, 1)` swap `iff` and non-vanishing: for `2 ≤ A < S`, `3^A < 2^S`, `c ≤ S - 2`,
   and `w_c 0 ≠ w_c 1`, `(2^S - 3^A) ∣ wordC S (swapFront01 S w_c)` is **equivalent** (`↔`) to
   `(2^S - 3^A) ∣ sturmianSwapY A S c r A_r jStar ε`, with `sturmianSwapY A S c r A_r jStar ε ≠ 0`. -/
theorem one_swap_and_adjacent_swap_christoffel_three_term_iff (A S c r jStar : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    (∀ w : ℕ → Bool,
      ((2 ^ S - 3 ^ A) ∣ wordC S w) ↔
        (D ∣ ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
          ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w : ℤ) - (christoffelC A S c : ℤ))))) ∧
    (let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
     wc 0 ≠ wc 1 →
      let ε : ℤ := if wc 0 = true ∧ wc 1 = false then 1 else -1
      ((2 ^ S - 3 ^ A) ∣ wordC S (swapFront01 S wc)) ↔
        (D ∣ sturmianSwapY A S c r A_r jStar ε) ∧
      sturmianSwapY A S c r A_r jStar ε ≠ 0) := by
  intro A_r D
  have hbez := stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨r', hr'_lt, hr'_mod, hbez_rest⟩ := hbez
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq_r' : r = r' := by
    have h1 := hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm
    have h2 := hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod
    exact h1.trans h2.symm
  subst hr_eq_r'
  obtain ⟨hSAr, hr_pos, hAr_pos, hAr_le, _, hpow_cop⟩ := hbez_rest
  obtain ⟨_, hcop_Ar_D⟩ := hpow_cop hlt
  have hclosed := christoffelC_closed_form_monomial_mod_cycleDen A S c r jStar (by omega) hAS hc hcop
    hr hrm hjStar hjStar_mod
  dsimp only at hclosed
  have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = D := by dsimp [D]; zify [hlt.le]
  have h_gen : ∀ w : ℕ → Bool,
      ((2 ^ S - 3 ^ A) ∣ wordC S w) ↔
        (D ∣ ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
          ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w : ℤ) - (christoffelC A S c : ℤ)))) := by
    intro w
    have hnat_int : ((2 ^ S - 3 ^ A) ∣ wordC S w) ↔ (D ∣ (wordC S w : ℤ)) := by
      rw [← hD_cast]; exact Int.natCast_dvd_natCast.symm
    have hcong : ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (wordC S w : ℤ) ≡
        ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
          ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w : ℤ) - (christoffelC A S c : ℤ))) [ZMOD D] := by
      rw [Int.modEq_iff_dvd] at hclosed ⊢
      rcases hclosed with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      linarith [ht]
    have hdvd_eq : (D ∣ ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (wordC S w : ℤ)) ↔
        (D ∣ ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
          ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w : ℤ) - (christoffelC A S c : ℤ)))) :=
      Int.ModEq.dvd_iff hcong
    have hcop_iff : (D ∣ ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (wordC S w : ℤ)) ↔ (D ∣ (wordC S w : ℤ)) :=
      hcop_Ar_D.symm.dvd_of_dvd_mul_left |> fun h1 =>
        ⟨h1, fun hd => dvd_mul_of_dvd_right hd _⟩
    exact hnat_int.trans (hcop_iff.symm.trans hdvd_eq)
  refine ⟨h_gen, ?_⟩
  intro wc hne ε
  have hsw := (wordC_swapFront01_eq A S c (by omega) hAS hc).2 hne
  have hdiffZ : (wordC S (swapFront01 S wc) : ℤ) - (christoffelC A S c : ℤ) =
      ε * (3 : ℤ) ^ (A - 1) := by
    cases h0 : wc 0 <;> cases h1 : wc 1
    · exfalso; exact hne (h0.trans h1.symm)
    · have he : ε = -1 := by dsimp [ε]; simp [h0, h1]
      have h2 := hsw.2.2 ⟨h0, h1⟩
      rw [he, h2]; ring
    · have he : ε = 1 := by dsimp [ε]; simp [h0, h1]
      have h1_res := hsw.2.1 ⟨h0, h1⟩
      rw [he, h1_res]; ring
    · exfalso; exact hne (h0.trans h1.symm)
  have h_eps_cases : ε = 1 ∨ ε = -1 := by
    dsimp [ε]; split_ifs <;> simp
  have hY_ne : sturmianSwapY A S c r A_r jStar ε ≠ 0 :=
    sturmianSwapY_ne_zero A S c r A_r jStar hA hAS hc hr hSAr hAr_le hjStar hjStar_mod ε h_eps_cases
  have hcong2 : (2 : ℤ) ^ (S - r) *
      ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
        ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S (swapFront01 S wc) : ℤ) - (christoffelC A S c : ℤ))) ≡
      (3 : ℤ) ^ (A - 1) * sturmianSwapY A S c r A_r jStar ε [ZMOD D] := by
    rw [hdiffZ, Int.modEq_iff_dvd]
    have hD_split : (2 : ℤ) ^ S = D + (3 : ℤ) ^ A := by dsimp [D]; ring
    have h2S : (2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r = (2 : ℤ) ^ S := by
      rw [← pow_add, Nat.sub_add_cancel hr.le]
    have h3A1 : (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ jStar = (3 : ℤ) ^ (A - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h3Aj : (3 : ℤ) ^ (A - 1) * (3 : ℤ) ^ (A - jStar) =
        (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ A := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    refine ⟨(ε * (3 : ℤ) ^ (A - 1) - (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar), ?_⟩
    dsimp only [sturmianSwapY]
    calc (3 : ℤ) ^ (A - 1) *
            ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
              ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A)) -
          (2 : ℤ) ^ (S - r) *
            ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
              ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (ε * (3 : ℤ) ^ (A - 1)))
        = ((3 : ℤ) ^ (A - 1) * (3 : ℤ) ^ (A - jStar)) * (2 : ℤ) ^ mechPos A S c jStar +
            ε * (3 : ℤ) ^ (A - 1) * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r) -
            ε * (3 : ℤ) ^ (A - 1) * (3 : ℤ) ^ A -
            (3 : ℤ) ^ (A - 1 - jStar) * ((2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r) * (2 : ℤ) ^ mechPos A S c jStar -
            ε * (3 : ℤ) ^ (A - 1) * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r) +
            ε * (3 : ℤ) ^ (A - 1) * ((2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r) := by rw [pow_add]; ring
      _ = (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ A * (2 : ℤ) ^ mechPos A S c jStar -
            ε * (3 : ℤ) ^ (A - 1) * (3 : ℤ) ^ A -
            (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ S * (2 : ℤ) ^ mechPos A S c jStar +
            ε * (3 : ℤ) ^ (A - 1) * (2 : ℤ) ^ S := by rw [h2S, h3Aj]; ring
      _ = D * (ε * (3 : ℤ) ^ (A - 1) - (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar) := by
          rw [hD_split]; ring
  have hcop2 : IsCoprime ((2 : ℤ) ^ (S - r)) D := by
    simpa using coprime_int_smooth_cycleDen A S (by omega) hAS hlt 0 (S - r)
  have hcop3 : IsCoprime ((3 : ℤ) ^ (A - 1)) D := by
    simpa using coprime_int_smooth_cycleDen A S (by omega) hAS hlt (A - 1) 0
  have hdvd_lhs := h_gen (swapFront01 S wc)
  have hdvd_2 : (D ∣ (2 : ℤ) ^ (S - r) *
      ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
        ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S (swapFront01 S wc) : ℤ) - (christoffelC A S c : ℤ)))) ↔
      (D ∣ ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
        ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S (swapFront01 S wc) : ℤ) - (christoffelC A S c : ℤ)))) :=
    ⟨fun h => hcop2.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  have hdvd_3 : (D ∣ (3 : ℤ) ^ (A - 1) * sturmianSwapY A S c r A_r jStar ε) ↔
      (D ∣ sturmianSwapY A S c r A_r jStar ε) :=
    ⟨fun h => hcop3.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  have hdvd_mid := Int.ModEq.dvd_iff hcong2
  constructor
  · exact fun h => ⟨(hdvd_3.mp (hdvd_mid.mp (hdvd_2.mpr (hdvd_lhs.mp h)))), hY_ne⟩
  · rintro ⟨h, _⟩
    exact hdvd_lhs.mpr (hdvd_2.mp (hdvd_mid.mpr (hdvd_3.mpr h)))

/-- **Principal Declaration 5 (`adjacent_swap_christoffel_archimedean_pade14_and_f2_sharpness`):**
1. Universal Archimedean bound `|sturmianSwapY| < 6 * 2^S`;
2. Sub-quotient non-divisibility `|sturmianSwapY| < 2^S - 3^A -> ¬ ((2^S - 3^A) ∣ wordC S (swapFront01 S wc))`;
3. Effective Padé `κ = 14` quotient cap `|sturmianSwapY| ≤ 180 * 10^55 * S^14 * (2^S - 3^A)`;
4. Foil `F2` (`3x + 5`, `x₀ = 19`, `S = 5`, `A = 3`) `1`-swap cycle sharpness witness. -/
theorem adjacent_swap_christoffel_archimedean_pade14_and_f2_sharpness (A S c r jStar : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      |sturmianSwapY A S c r A_r jStar ε| < 6 * (2 : ℤ) ^ S ∧
      (ε = (if wc 0 = true ∧ wc 1 = false then 1 else -1) →
        |sturmianSwapY A S c r A_r jStar ε| < (2 : ℤ) ^ S - (3 : ℤ) ^ A →
        wc 0 ≠ wc 1 → ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (swapFront01 S wc))) ∧
      ((|sturmianSwapY A S c r A_r jStar ε| : ℝ) ≤
        (180 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ))) ∧
    ((2 ^ 5 - 3 ^ 3) ∣ 5 * wordC 5 (fun k => decide (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3)) ∧
      ¬ ((2 ^ 5 - 3 ^ 3) ∣ wordC 5 (fun k => decide (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3)))) := by
  intro A_r wc
  have hbez := stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨r', hr'_lt, hr'_mod, hbez_rest⟩ := hbez
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq_r' : r = r' := by
    have h1 := hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm
    have h2 := hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod
    exact h1.trans h2.symm
  subst hr_eq_r'
  obtain ⟨_, _, _, _, _, hpow_cop⟩ := hbez_rest
  obtain ⟨h2Sr_Ar, _⟩ := hpow_cop hlt
  refine ⟨fun ε hε => ?_, by decide⟩
  have hs_lt_S : mechPos A S c jStar < S := mechPos_lt_S (by omega) (by omega) hjStar
  have hterm1_tight : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar < 4 * (2 : ℤ) ^ S := by
    have hnat_sub : 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar < 2 ^ S := by
      have hS_step1 : A * mechPos A S c jStar ≤ jStar * S + c := Nat.mul_div_le _ _
      have hc_lt_S : c < S := by omega
      have hpowA : (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A < (2 ^ S) ^ A := by
        have hlhs_pow : (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A =
            (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (A * mechPos A S c jStar) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (A - 1 - jStar) A,
            mul_comm (mechPos A S c jStar) A, pow_mul 3 A (A - 1 - jStar)]
        have h2pow_lt : 2 ^ (A * mechPos A S c jStar) < 2 ^ (jStar * S + S) := by
          apply Nat.pow_lt_pow_right (by decide : 1 < 2)
          omega
        have h3pow_le : (3 ^ A) ^ (A - 1 - jStar) ≤ (2 ^ S) ^ (A - 1 - jStar) :=
          Nat.pow_le_pow_left hlt.le _
        calc (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A
            = (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (A * mechPos A S c jStar) := hlhs_pow
          _ < (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (jStar * S + S) :=
              Nat.mul_lt_mul_of_pos_left h2pow_lt (by positivity)
          _ ≤ (2 ^ S) ^ (A - 1 - jStar) * 2 ^ (jStar * S + S) :=
              Nat.mul_le_mul_right _ h3pow_le
          _ = 2 ^ (S * (A - 1 - jStar) + (jStar * S + S)) := by rw [← pow_mul, ← pow_add]
          _ = 2 ^ (S * A) := by
              congr 1
              have hle : jStar + 1 ≤ A := hjStar
              have hexp : S * (A - 1 - jStar) + (jStar * S + S) =
                  S * ((A - 1 - jStar) + (jStar + 1)) := by ring
              rw [hexp, show (A - 1 - jStar) + (jStar + 1) = A by omega]
          _ = (2 ^ S) ^ A := by rw [pow_mul]
      exact (Nat.pow_lt_pow_iff_left (by omega : A ≠ 0)).mp hpowA
    have hnat_tight : 3 ^ (A - jStar) * 2 ^ mechPos A S c jStar < 4 * 2 ^ S := by
      have hsplit : 3 ^ (A - jStar) * 2 ^ mechPos A S c jStar =
          3 * (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) := by
        rw [show A - jStar = (A - 1 - jStar) + 1 by omega, pow_succ', mul_assoc]
      omega
    exact_mod_cast hnat_tight
  have hY_abs : |sturmianSwapY A S c r A_r jStar ε| < 6 * (2 : ℤ) ^ S := by
    have h2SrZ : (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r < 2 * (2 : ℤ) ^ S := by
      have hcast : ((2 ^ (S - r) * 3 ^ A_r : ℕ) : ℤ) < ((2 ^ (S + 1) : ℕ) : ℤ) :=
        Int.ofNat_lt.mpr h2Sr_Ar
      simpa [pow_succ'] using hcast
    have h3AZ : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
    have hdiff_abs : |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 2 * (2 : ℤ) ^ S := by
      rw [abs_lt]
      constructor <;> linarith [show (0 : ℤ) < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r by positivity,
        show (0 : ℤ) < (3 : ℤ) ^ A by positivity]
    have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have h1_pos : (0 : ℤ) ≤ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by positivity
    dsimp only [sturmianSwapY]
    have htri := abs_add_le ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar)
      (ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A))
    rw [abs_of_nonneg h1_pos, abs_mul, heps_abs, one_mul] at htri
    linarith [hterm1_tight, hdiff_abs, htri]
  refine ⟨hY_abs, ?_, ?_⟩
  · intro heps hltD hne h_dvd
    have hiff := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r jStar hA hAS hc hcop hlt
      hr hrm hjStar hjStar_mod).2 hne
    obtain ⟨hdvdY, hYnz⟩ := hiff.mp h_dvd
    dsimp only at hdvdY hYnz
    rw [← heps] at hdvdY hYnz
    have hdvd_abs : (2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ |sturmianSwapY A S c r A_r jStar ε| := by
      rcases le_total 0 (sturmianSwapY A S c r A_r jStar ε) with h | h
      · simpa [abs_of_nonneg h] using hdvdY
      · simpa [abs_of_nonpos h, dvd_neg] using hdvdY
    have hleD := Int.le_of_dvd (abs_pos.mpr hYnz) hdvd_abs
    dsimp only [A_r] at hltD
    omega
  · have hD_R : (0 : ℝ) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := Nat.cast_nonneg _
    have hY_R : (|sturmianSwapY A S c r A_r jStar ε| : ℝ) < 6 * (2 : ℝ) ^ S := by exact_mod_cast hY_abs
    have h15_ge1 : (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
      have hS14 : (1 : ℝ) ≤ (S : ℝ) ^ 14 := one_le_pow₀ hS1
      nlinarith [show (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) by norm_num]
    by_cases h2 : 2 ^ S ≤ 2 * 3 ^ A
    · have hlin := CollatzAnalytic.linear_form_kappa14_tight_small S A (by omega) hAS.le
      have hpow_sub := CollatzAnalytic.pow_sub_ge_linear_form A S
      have hlog_pos : 0 < (S : ℝ) * log 2 - (A : ℝ) * log 3 := by
        have h3_lt_2 : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
          rw [one_lt_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ A)]
          exact_mod_cast hlt
        have hexp : Real.exp ((S : ℝ) * log 2 - (A : ℝ) * log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
            Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        have := Real.log_pos h3_lt_2
        rwa [← hexp, Real.log_exp] at this
      rw [abs_of_pos hlog_pos] at hlin
      have h3A_cap : (3 : ℝ) ^ A ≤ ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
        have hDeq : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
          have hsub : (2 ^ S - 3 ^ A : ℕ) + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
          have hR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) + (3 : ℝ) ^ A = (2 : ℝ) ^ S := by exact_mod_cast hsub
          linarith
        rw [hDeq]
        have hmul := mul_le_mul_of_nonneg_left hpow_sub (by positivity : (0 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)
        nlinarith [hlin, hmul]
      have h2S_R : (2 : ℝ) ^ S ≤ 2 * (3 : ℝ) ^ A := by exact_mod_cast h2
      linarith
    · have hlt2 : 2 * 3 ^ A < 2 ^ S := Nat.not_le.mp h2
      have h2S_le_D : 2 ^ S < 2 * (2 ^ S - 3 ^ A) := by omega
      have h2S_R : (2 : ℝ) ^ S ≤ 2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by exact_mod_cast h2S_le_D.le
      have h12 : (|sturmianSwapY A S c r A_r jStar ε| : ℝ) ≤ 12 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
        linarith
      nlinarith

end CollatzAnalytic.AdjacentSwapChristoffelReduction

/- APAF Bioinformatics | AdjacentSwapChristoffelReduction.lean | Approved | 2026-12-06 -/
