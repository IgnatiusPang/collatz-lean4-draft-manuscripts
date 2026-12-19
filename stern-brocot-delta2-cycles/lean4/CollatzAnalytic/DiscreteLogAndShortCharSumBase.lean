/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/-!
# Discrete-Log Coset Coordinates, Short Character Annihilation, & Dyadic Mellin CS (`#593` Base 2a)

Establishes the multiplicative discrete-logarithm coordinate map `dlogMod` on
`(ℤ/2^(L+2)ℤ)^× / {±1} ≅ ℤ/2^Lℤ`, exact low-conductor vanishing & constant shell `L^2`
of the odd-window short character sum `shortCharSum`, the universal odd-shell DFT-difference
Parseval identity `sum_odd_shell_dft_diff_sq_eq`, and generic dyadic-shell Mellin Plancherel
Cauchy-Schwarz reconstruction.
-/

namespace CollatzAnalytic.DiscreteLogAndShortCharSumBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/-! ## 1. Multiplicative `dlogMod` Coordinates & Projection Consistency -/

lemma three_pow_ne_neg_three_pow_zmod (B : ℕ) (hB : 3 ≤ B) (m₁ m₂ : ℕ) :
    (3 : ZMod (2 ^ B)) ^ m₁ ≠ -((3 : ZMod (2 ^ B)) ^ m₂) := by
  intro heq
  have hc := congrArg (ZMod.castHom (pow_dvd_pow 2 hB) (ZMod (2 ^ 3))) heq
  simp only [map_pow, map_neg, map_ofNat] at hc
  have hsq : (3 : ZMod (2 ^ 3)) ^ 2 = 1 := by decide
  have hpow : ∀ m : ℕ, (3 : ZMod (2 ^ 3)) ^ m = if m % 2 = 0 then 1 else 3 := fun m => by
    have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hsq, one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
  rw [hpow m₁, hpow m₂] at hc
  rcases Nat.mod_two_eq_zero_or_one m₁ with hm1 | hm1 <;>
    rcases Nat.mod_two_eq_zero_or_one m₂ with hm2 | hm2 <;>
    simp [hm1, hm2] at hc <;> revert hc <;> decide

/-- **Existence of `(±1) * 3^m` Representation on the Odd Shell:** Every odd `r` satisfies
`(r : ZMod (2^B)) = ± 3^m` for some `m < 2^(B - 2)` when `B ≥ 3`. -/
theorem odd_shell_pm_three_pow_exists (B : ℕ) (hB : 3 ≤ B) (r : ℕ) (hr : Odd r) :
    ∃ m < 2 ^ (B - 2),
      (r : ZMod (2 ^ B)) = (3 : ZMod (2 ^ B)) ^ m ∨
        (r : ZMod (2 ^ B)) = -((3 : ZMod (2 ^ B)) ^ m) := by
  let f : ZMod (2 ^ B) → ℝ := fun x => if x = (r : ZMod (2 ^ B)) then 1 else 0
  have hbij := odd_shell_pm_three_pow_bij B hB f
  have hr_mod : r % 2 ^ B < 2 ^ B := Nat.mod_lt r (by positivity)
  have hr_odd : (r % 2 ^ B) % 2 = 1 := by
    have hd : 2 ∣ 2 ^ B := dvd_pow_self 2 (by omega)
    rw [Nat.mod_mod_of_dvd r hd]; exact Nat.odd_iff.mp hr
  set u₀ := (r % 2 ^ B) / 2
  have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hu₀_lt : u₀ < 2 ^ (B - 1) := by omega
  have hu₀_eq : ((2 * u₀ + 1 : ℕ) : ZMod (2 ^ B)) = (r : ZMod (2 ^ B)) := by
    have heq : 2 * u₀ + 1 = r % 2 ^ B := by omega
    rw [heq]; exact ZMod.natCast_mod r (2 ^ B)
  have hlhs_ge : (1 : ℝ) ≤
      ∑ u ∈ Finset.range (2 ^ (B - 1)), f ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) := by
    have hmem : u₀ ∈ Finset.range (2 ^ (B - 1)) := Finset.mem_range.mpr hu₀_lt
    have hle := Finset.single_le_sum
      (fun u _ => show (0 : ℝ) ≤ f ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) by
        dsimp [f]; split_ifs <;> norm_num) hmem
    simpa [f, hu₀_eq] using hle
  rw [hbij] at hlhs_ge
  by_contra hnone
  push Not at hnone
  have hsum_zero : (∑ m ∈ Finset.range (2 ^ (B - 2)),
      (f ((3 : ZMod (2 ^ B)) ^ m) + f (-((3 : ZMod (2 ^ B)) ^ m)))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne := hnone m (Finset.mem_range.mp hm)
    have h1 : f ((3 : ZMod (2 ^ B)) ^ m) = 0 := by
      dsimp [f]; simp [Ne.symm hne.1]
    have h2 : f (-((3 : ZMod (2 ^ B)) ^ m)) = 0 := by
      dsimp [f]; simp [Ne.symm hne.2]
    rw [h1, h2, add_zero]
  linarith

/-- Discrete logarithm modulo `2^L` for odd `r` in `(ℤ/2^(L+2)ℤ)^× / {±1}`. -/
def dlogMod (L r : ℕ) : ℕ :=
  if h : 1 ≤ L ∧ Odd r then
    Nat.find (odd_shell_pm_three_pow_exists (L + 2) (by omega) r h.2)
  else 0

theorem dlogMod_lt {L r : ℕ} (hL : 1 ≤ L) (hr : Odd r) : dlogMod L r < 2 ^ L := by
  have hdef : dlogMod L r = Nat.find (odd_shell_pm_three_pow_exists (L + 2) (by omega) r hr) := by
    unfold dlogMod; split_ifs with h; rfl; exact False.elim (h ⟨hL, hr⟩)
  rw [hdef]
  have hspec := (Nat.find_spec (odd_shell_pm_three_pow_exists (L + 2) (by omega) r hr)).1
  simpa [show L + 2 - 2 = L by omega] using hspec

theorem dlogMod_spec {L r : ℕ} (hL : 1 ≤ L) (hr : Odd r) :
    (r : ZMod (2 ^ (L + 2))) = (3 : ZMod (2 ^ (L + 2))) ^ dlogMod L r ∨
      (r : ZMod (2 ^ (L + 2))) = -((3 : ZMod (2 ^ (L + 2))) ^ dlogMod L r) := by
  have hdef : dlogMod L r = Nat.find (odd_shell_pm_three_pow_exists (L + 2) (by omega) r hr) := by
    unfold dlogMod; split_ifs with h; rfl; exact False.elim (h ⟨hL, hr⟩)
  rw [hdef]
  exact (Nat.find_spec (odd_shell_pm_three_pow_exists (L + 2) (by omega) r hr)).2

lemma three_pow_eq_pm_imp_eq {B m₁ m₂ : ℕ} (hB : 3 ≤ B) {x : ZMod (2 ^ B)}
    (hm₁ : m₁ < 2 ^ (B - 2)) (hm₂ : m₂ < 2 ^ (B - 2))
    (hr₁ : x = (3 : ZMod (2 ^ B)) ^ m₁ ∨ x = -((3 : ZMod (2 ^ B)) ^ m₁))
    (hr₂ : x = (3 : ZMod (2 ^ B)) ^ m₂ ∨ x = -((3 : ZMod (2 ^ B)) ^ m₂)) :
    m₁ = m₂ := by
  have hinj := three_pow_injOn_range_two_pow B hB
  rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
  · exact hinj (Finset.mem_range.mpr hm₁) (Finset.mem_range.mpr hm₂) (h1.symm.trans h2)
  · exfalso; exact three_pow_ne_neg_three_pow_zmod B hB m₁ m₂ (h1.symm.trans h2)
  · exfalso; exact three_pow_ne_neg_three_pow_zmod B hB m₂ m₁ (h2.symm.trans h1)
  · exact hinj (Finset.mem_range.mpr hm₁) (Finset.mem_range.mpr hm₂) (neg_inj.mp (h1.symm.trans h2))

/-- **Discrete-Log Tower Projection:** For `1 ≤ L' ≤ L` and odd `r`,
`dlogMod L' r = dlogMod L r % 2 ^ L'`. -/
theorem dlogMod_proj {L' L r : ℕ} (hL' : 1 ≤ L') (hLL : L' ≤ L) (hr : Odd r) :
    dlogMod L' r = dlogMod L r % 2 ^ L' := by
  have hL : 1 ≤ L := by omega
  have hspecL := dlogMod_spec hL hr
  have hspecL' := dlogMod_spec hL' hr
  have hltL' : dlogMod L' r < 2 ^ L' := dlogMod_lt hL' hr
  have hltmod : dlogMod L r % 2 ^ L' < 2 ^ L' := Nat.mod_lt _ (by positivity)
  have hdvd : 2 ^ (L' + 2) ∣ 2 ^ (L + 2) := pow_dvd_pow 2 (by omega)
  have hred : ∀ m : ℕ, (3 : ZMod (2 ^ (L' + 2))) ^ m =
      (3 : ZMod (2 ^ (L' + 2))) ^ (m % 2 ^ L') := fun m => by
    have hdiv : m = 2 ^ L' * (m / 2 ^ L') + m % 2 ^ L' := (Nat.div_add_mod m (2 ^ L')).symm
    have hord := three_pow_two_pow_eq_one_zmod (L' + 2) (by omega)
    rw [show L' + 2 - 2 = L' by omega] at hord
    conv_lhs => rw [hdiv, pow_add, pow_mul, hord, one_pow, one_mul]
  have hcL : (r : ZMod (2 ^ (L' + 2))) = (3 : ZMod (2 ^ (L' + 2))) ^ (dlogMod L r % 2 ^ L') ∨
      (r : ZMod (2 ^ (L' + 2))) = -((3 : ZMod (2 ^ (L' + 2))) ^ (dlogMod L r % 2 ^ L')) := by
    rcases hspecL with h1 | h1
    · left
      have hc := congrArg (ZMod.castHom hdvd (ZMod (2 ^ (L' + 2)))) h1
      simpa [map_pow, map_natCast, map_ofNat, hred] using hc
    · right
      have hc := congrArg (ZMod.castHom hdvd (ZMod (2 ^ (L' + 2)))) h1
      simpa [map_pow, map_neg, map_natCast, map_ofNat, hred] using hc
  exact three_pow_eq_pm_imp_eq (by omega)
    (by simpa [show L' + 2 - 2 = L' by omega] using hltL')
    (by simpa [show L' + 2 - 2 = L' by omega] using hltmod)
    hspecL' hcL

theorem dlogMod_injOn_odd_window {k L : ℕ} (hk : 2 ≤ k) (hL : k - 1 ≤ L) :
    Set.InjOn (fun j : ℕ => dlogMod L (2 * j + 1)) (Finset.range (2 ^ (k - 1))) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have h1 := dlogMod_spec (by omega : 1 ≤ L) ⟨j₁, rfl⟩
  have h2 := dlogMod_spec (by omega : 1 ≤ L) ⟨j₂, rfl⟩
  dsimp only at heq
  rw [heq] at h1
  set x := (3 : ZMod (2 ^ (L + 2))) ^ dlogMod L (2 * j₂ + 1)
  have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsame : ((2 * j₁ + 1 : ℕ) : ZMod (2 ^ (L + 2))) =
      ((2 * j₂ + 1 : ℕ) : ZMod (2 ^ (L + 2))) → j₁ = j₂ := fun hmod => by
    have hv := congrArg ZMod.val hmod
    have hpow : 2 ^ k ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hopp : ∀ a b : ℕ, a < 2 ^ (k - 1) → b < 2 ^ (k - 1) →
      ((2 * a + 1 : ℕ) : ZMod (2 ^ (L + 2))) = x →
      ((2 * b + 1 : ℕ) : ZMod (2 ^ (L + 2))) = -x → False := fun a b ha hb hxa hxb => by
    have hsum : (((2 * a + 1) + (2 * b + 1) : ℕ) : ZMod (2 ^ (L + 2))) = 0 := by
      rw [Nat.cast_add, hxa, hxb, add_neg_cancel]
    have hlt1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']; ring
    have hpow : 2 ^ (k + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsum_lt : (2 * a + 1) + (2 * b + 1) < 2 ^ (L + 2) := by omega
    have hv := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hsum_lt] at hv
    omega
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact hsame (h1a.trans h2a.symm)
  · exfalso; exact hopp j₁ j₂ hj₁ hj₂ h1a h2b
  · exfalso; exact hopp j₂ j₁ hj₂ hj₁ h2a h1b
  · exact hsame (h1b.trans h2b.symm)

/-! ## 2. Short Character Sum Annihilation & Universal Odd-Shell DFT Parseval -/

/-- Short odd-window Dirichlet character sum
`C_k(u / 2^L) = ∑_{j < 2^(k-1)} e(u * dlogMod L (2*j + 1) / 2^L)`. -/
def shortCharSum (k L u : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ (k - 1)), e2Pow L (u * dlogMod L (2 * j + 1))

private lemma sum_range_e2Pow_mul_dvd {A K u : ℕ} (hKA : 2 ^ A ∣ K) :
    (∑ a ∈ Finset.range K, e2Pow A (u * a)) =
      ((K / 2 ^ A : ℕ) : ℂ) * if u % 2 ^ A = 0 then ((2 ^ A : ℕ) : ℂ) else 0 := by
  rcases hKA with ⟨m, rfl⟩
  have hswap : ∀ K' : ℕ, (∑ a ∈ Finset.range (2 ^ A * K'), e2Pow A (u * a)) =
      ((K' : ℕ) : ℂ) * ∑ a₀ ∈ Finset.range (2 ^ A), e2Pow A (u * a₀) := fun K' => by
    induction K' with
    | zero => simp
    | succ k' ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        have hshift : (∑ x ∈ Finset.range (2 ^ A), e2Pow A (u * (2 ^ A * k' + x))) =
            ∑ a₀ ∈ Finset.range (2 ^ A), e2Pow A (u * a₀) := by
          refine Finset.sum_congr rfl fun x _ => e2Pow_congr ?_
          rw [show u * (2 ^ A * k' + x) = u * x + (u * k') * 2 ^ A by ring,
            Nat.add_mul_mod_self_right]
        rw [hshift]
        push_cast; ring
  have hdiv : 2 ^ A * m / 2 ^ A = m := Nat.mul_div_right m (by positivity)
  rw [hswap m, sum_range_e2Pow_eq_ite, hdiv]

/-- **Exact Low-Conductor Annihilation (`C_k(χ) = 0`):** For every `k ≥ 2`, `1 ≤ L ≤ k - 1`,
and odd `u`, `shortCharSum k L u = 0`. -/
theorem shortCharSum_eq_zero_of_le_pred {k L u : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L) (hLk : L ≤ k - 1)
    (hu : Odd u) : shortCharSum k L u = 0 := by
  unfold shortCharSum
  have hproj : ∀ j : ℕ, e2Pow L (u * dlogMod L (2 * j + 1)) =
      e2Pow L (u * dlogMod (k - 1) (2 * j + 1)) := fun j => by
    rw [dlogMod_proj hL hLk ⟨j, rfl⟩]
    exact e2Pow_congr (by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod])
  rw [Finset.sum_congr rfl fun j _ => hproj j]
  have hinj := dlogMod_injOn_odd_window hk (le_refl (k - 1))
  have him : (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod (k - 1) (2 * j + 1)) =
      Finset.range (2 ^ (k - 1)) := Finset.eq_of_subset_of_card_le
    (fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      exact Finset.mem_range.mpr (dlogMod_lt (by omega) ⟨j, rfl⟩))
    (by rw [Finset.card_image_of_injOn hinj])
  have hsum_eq : (∑ j ∈ Finset.range (2 ^ (k - 1)), e2Pow L (u * dlogMod (k - 1) (2 * j + 1))) =
      ∑ a ∈ Finset.range (2 ^ (k - 1)), e2Pow L (u * a) := by
    rw [← Finset.sum_image (f := fun a => e2Pow L (u * a))
      (fun j₁ hj₁ j₂ hj₂ h => hinj hj₁ hj₂ h), him]
  rw [hsum_eq, sum_range_e2Pow_mul_dvd (pow_dvd_pow 2 hLk)]
  have hne0 : u % 2 ^ L ≠ 0 := fun h0 => by
    have h2u : 2 ∣ u := dvd_trans (dvd_pow_self 2 (by omega)) (Nat.dvd_of_mod_eq_zero h0)
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2u) hu
  simp [hne0]

lemma e2Pow_mul_star_e2Pow (L t a b : ℕ) (hb : b ≤ 2 ^ L) :
    e2Pow L (t * a) * starRingEnd ℂ (e2Pow L (t * b)) = e2Pow L ((a + (2 ^ L - b)) * t) := by
  have h1 : e2Pow L ((a + (2 ^ L - b)) * t) * e2Pow L (t * b) = e2Pow L (t * a) := by
    rw [← e2Pow_add]
    have hexp : (a + (2 ^ L - b)) * t + t * b = t * 2 ^ L + t * a := by
      have hsub := Nat.sub_add_cancel hb
      nlinarith
    rw [hexp, e2Pow_mul_two_pow_add]
  have hn : ‖e2Pow L (t * b)‖ = 1 := by
    rw [← addCharB_natCast]; exact norm_addCharB L _
  have hunit : e2Pow L (t * b) * starRingEnd ℂ (e2Pow L (t * b)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  calc e2Pow L (t * a) * starRingEnd ℂ (e2Pow L (t * b))
      = (e2Pow L ((a + (2 ^ L - b)) * t) * e2Pow L (t * b)) * starRingEnd ℂ (e2Pow L (t * b)) := by
          rw [h1]
    _ = e2Pow L ((a + (2 ^ L - b)) * t) := by rw [mul_assoc, hunit, mul_one]

lemma e2Pow_two_mul_pred {L : ℕ} (hL : 1 ≤ L) (x : ℕ) :
    e2Pow L (2 * x) = e2Pow (L - 1) x := by
  have hnat : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2p : ((2 ^ L : ℕ) : ℂ) = 2 * ((2 ^ (L - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
  have hnz : ((2 ^ (L - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  unfold e2Pow
  rw [Nat.cast_mul, Nat.cast_ofNat, h2p]
  congr 1
  field_simp [hnz]

private lemma sum_odd_diff_sq_norm_opaque (L : ℕ) (hL : 1 ≤ L) (d : ℕ → ℝ) :
    ((∑ j ∈ Finset.range (2 ^ (L - 1)),
        ‖∑ a ∈ Finset.range (2 ^ (L - 1)), (d a : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2 : ℝ) : ℂ) =
      (((2 ^ (L - 1) : ℝ) * ∑ a ∈ Finset.range (2 ^ (L - 1)), d a ^ 2 : ℝ) : ℂ) := by
  set N := 2 ^ (L - 1)
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  have hterm_sq : (∑ j ∈ Finset.range N,
      ((‖∑ a ∈ Finset.range N, (d a : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j ∈ Finset.range N,
        (∑ a ∈ Finset.range N, (d a : ℂ) * e2Pow L ((2 * j + 1) * a)) *
          starRingEnd ℂ (∑ a ∈ Finset.range N, (d a : ℂ) * e2Pow L ((2 * j + 1) * a)) :=
    Finset.sum_congr rfl fun j _ => hsq _
  rw [hterm_sq]
  have he_conj : ∀ j a₁ a₂ : ℕ, a₁ < N → a₂ < N →
      e2Pow L ((2 * j + 1) * a₁) * starRingEnd ℂ (e2Pow L ((2 * j + 1) * a₂)) =
        e2Pow L (a₁ + (2 ^ L - a₂)) * e2Pow (L - 1) ((a₁ + (2 ^ L - a₂)) * j) :=
    fun j a₁ a₂ _ ha₂ => by
    have ha₂L : a₂ ≤ 2 ^ L := by
      have h2L : 2 ^ L = 2 * N := by
        have : L = (L - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
    rw [e2Pow_mul_star_e2Pow L (2 * j + 1) a₁ a₂ ha₂L]
    rw [show (a₁ + (2 ^ L - a₂)) * (2 * j + 1) =
        (a₁ + (2 ^ L - a₂)) + 2 * ((a₁ + (2 ^ L - a₂)) * j) by ring, e2Pow_add,
      e2Pow_two_mul_pred hL]
  have hexpand : ∀ j : ℕ,
      (∑ a ∈ Finset.range N, (d a : ℂ) * e2Pow L ((2 * j + 1) * a)) *
        starRingEnd ℂ (∑ a ∈ Finset.range N, (d a : ℂ) * e2Pow L ((2 * j + 1) * a)) =
        ∑ a₁ ∈ Finset.range N, ∑ a₂ ∈ Finset.range N,
          (d a₁ : ℂ) * (d a₂ : ℂ) *
            (e2Pow L (a₁ + (2 ^ L - a₂)) * e2Pow (L - 1) ((a₁ + (2 ^ L - a₂)) * j)) := fun j => by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
    rw [map_mul, Complex.conj_ofReal,
      show ((d a₁ : ℂ) * e2Pow L ((2 * j + 1) * a₁)) *
          ((d a₂ : ℂ) * starRingEnd ℂ (e2Pow L ((2 * j + 1) * a₂))) =
        (d a₁ : ℂ) * (d a₂ : ℂ) *
          (e2Pow L ((2 * j + 1) * a₁) * starRingEnd ℂ (e2Pow L ((2 * j + 1) * a₂))) by ring,
      he_conj j a₁ a₂ (Finset.mem_range.mp ha₁) (Finset.mem_range.mp ha₂)]
  rw [Finset.sum_congr rfl fun j _ => hexpand j, Finset.sum_comm]
  have hswap : ∀ a₁ ∈ Finset.range N, (∑ j ∈ Finset.range N, ∑ a₂ ∈ Finset.range N,
      (d a₁ : ℂ) * (d a₂ : ℂ) *
        (e2Pow L (a₁ + (2 ^ L - a₂)) * e2Pow (L - 1) ((a₁ + (2 ^ L - a₂)) * j))) =
      ((N : ℕ) : ℂ) * (d a₁ : ℂ) ^ 2 := fun a₁ ha₁ => by
    rw [Finset.sum_comm]
    have hdiag : ∀ a₂ ∈ Finset.range N, (∑ j ∈ Finset.range N,
        (d a₁ : ℂ) * (d a₂ : ℂ) *
          (e2Pow L (a₁ + (2 ^ L - a₂)) * e2Pow (L - 1) ((a₁ + (2 ^ L - a₂)) * j))) =
        if a₂ = a₁ then ((N : ℕ) : ℂ) * (d a₁ : ℂ) ^ 2 else 0 := fun a₂ ha₂ => by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_range_e2Pow_eq_ite]
      have ha₁_lt : a₁ < N := Finset.mem_range.mp ha₁
      have ha₂_lt : a₂ < N := Finset.mem_range.mp ha₂
      have h2L : 2 ^ L = N + N := by
        have hnat : 2 ^ L = 2 * N := by
          have : L = (L - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        omega
      have hiff : (a₁ + (2 ^ L - a₂)) % N = 0 ↔ a₂ = a₁ := by
        constructor
        · intro hz
          have hsub : a₁ + (2 ^ L - a₂) = a₁ + (N - a₂) + N := by omega
          rcases Nat.dvd_of_mod_eq_zero hz with ⟨q, hq⟩
          have hq2 : q = 2 := by
            by_contra hne
            rcases (by omega : q ≤ 1 ∨ 3 ≤ q) with hq1 | hq3
            · have : N * q ≤ N := by nlinarith
              omega
            · have : 3 * N ≤ N * q := by nlinarith
              omega
          rw [hq2] at hq; omega
        · intro heq; rw [heq]
          rw [show a₁ + (2 ^ L - a₁) = 2 * N by omega, Nat.mul_mod_left]
      by_cases heq : a₂ = a₁
      · rw [heq]
        have hsum : a₁ + (2 ^ L - a₁) = 2 ^ L := by omega
        have he1 : e2Pow L (2 ^ L) = 1 := by
          unfold e2Pow
          have hnz : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          rw [div_self hnz, mul_one, Complex.exp_two_pi_mul_I]
        have hmod0 : 2 ^ L % 2 ^ (L - 1) = 0 := by
          have hnat : 2 ^ L = 2 * N := by omega
          rw [hnat]; exact Nat.mul_mod_left 2 N
        rw [hsum, he1, hmod0]
        simp only [↓reduceIte]
        dsimp [N]; ring
      · have hne : (a₁ + (2 ^ L - a₂)) % 2 ^ (L - 1) ≠ 0 := by
          dsimp [N] at hiff
          exact fun h0 => heq (hiff.mp h0)
        simp [heq, hne]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
    simp [ha₁]
  rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
  dsimp [N]; push_cast; rfl

private lemma sum_odd_shell_dft_diff_sq_complex (L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℝ) :
    ((∑ j ∈ Finset.range (2 ^ (L - 1)),
        ‖∑ a ∈ Finset.range (2 ^ L), (f a : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2 : ℝ) : ℂ) =
      (((2 ^ (L - 1) : ℝ) *
        ∑ a ∈ Finset.range (2 ^ (L - 1)), (f a - f (a + 2 ^ (L - 1))) ^ 2 : ℝ) : ℂ) := by
  have h2L : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have hsplit : ∀ j : ℕ,
      (∑ a ∈ Finset.range (2 ^ L), (f a : ℂ) * e2Pow L ((2 * j + 1) * a)) =
        ∑ a ∈ Finset.range (2 ^ (L - 1)),
          ((f a - f (a + 2 ^ (L - 1)) : ℝ) : ℂ) * e2Pow L ((2 * j + 1) * a) := fun j => by
    rw [h2L, Finset.sum_range_add]
    have hneg : ∀ a : ℕ, e2Pow L ((2 * j + 1) * (2 ^ (L - 1) + a)) =
        -e2Pow L ((2 * j + 1) * a) := fun a => by
      have hmul : (2 * j + 1) * (2 ^ (L - 1) + a) =
          (2 * j + 1) * a + (2 * j + 1) * 2 ^ (L - 1) := by ring
      rw [hmul, e2Pow_add]
      have hhalf : e2Pow L ((2 * j + 1) * 2 ^ (L - 1)) = -1 := by
        have h2p : 2 ^ L = 2 * 2 ^ (L - 1) := by
          have : L = (L - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hdiv : (2 * j + 1) * 2 ^ (L - 1) = j * 2 ^ L + 2 ^ (L - 1) := by
          rw [h2p]; ring
        rw [hdiv, e2Pow_mul_two_pow_add]
        have hfrac : ((2 ^ (L - 1) : ℕ) : ℂ) / ((2 ^ L : ℕ) : ℂ) = 1 / 2 := by
          have hp : ((2 ^ L : ℕ) : ℂ) = 2 * ((2 ^ (L - 1) : ℕ) : ℂ) := by exact_mod_cast h2p
          have hnz : ((2 ^ (L - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          rw [hp]; field_simp [hnz]
        unfold e2Pow; rw [hfrac]
        have harg : (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I := by ring
        rw [harg, Complex.exp_pi_mul_I]
      rw [hhalf, mul_neg_one]
    have h2 : (∑ x ∈ Finset.range (2 ^ (L - 1)),
        (f (2 ^ (L - 1) + x) : ℂ) * e2Pow L ((2 * j + 1) * (2 ^ (L - 1) + x))) =
        ∑ x ∈ Finset.range (2 ^ (L - 1)),
          -(f (x + 2 ^ (L - 1)) : ℂ) * e2Pow L ((2 * j + 1) * x) :=
      Finset.sum_congr rfl fun x _ => by rw [hneg x, add_comm (2 ^ (L - 1)) x]; ring
    rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by push_cast; ring
  have hnorm_eq : (∑ j ∈ Finset.range (2 ^ (L - 1)),
      ‖∑ a ∈ Finset.range (2 ^ L), (f a : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2) =
      ∑ j ∈ Finset.range (2 ^ (L - 1)),
        ‖∑ a ∈ Finset.range (2 ^ (L - 1)),
          ((f a - f (a + 2 ^ (L - 1)) : ℝ) : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hsplit j]
  rw [hnorm_eq]
  exact sum_odd_diff_sq_norm_opaque L hL (fun a => f a - f (a + 2 ^ (L - 1)))

/-- **Universal Odd-Shell DFT-Difference Parseval Identity (`#593`):** For every `L ≥ 1`
and real vector `f : ℕ → ℝ`, summing `‖fHat L f u‖^2` over odd `u = 2*j + 1 < 2^L` equals
`2^(L - 1) * ∑_{a < 2^(L-1)} (f a - f (a + 2^(L-1)))^2`. -/
theorem sum_odd_shell_dft_diff_sq_eq (L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (2 ^ (L - 1)),
        ‖∑ a ∈ Finset.range (2 ^ L), (f a : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2) =
      (2 ^ (L - 1) : ℝ) *
        ∑ a ∈ Finset.range (2 ^ (L - 1)), (f a - f (a + 2 ^ (L - 1))) ^ 2 :=
  Complex.ofReal_injective (sum_odd_shell_dft_diff_sq_complex L hL f)

/-- **Constant `C_k` Shell `L^2` Energy:** For every `2 ≤ k ≤ L`,
`∑_{j < 2^(L-1)} ‖shortCharSum k L (2*j + 1)‖^2 = 2^(L - 1) * 2^(k - 1)`. -/
theorem shortCharSum_odd_shell_l2_eq {k L : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L) :
    (∑ j ∈ Finset.range (2 ^ (L - 1)), ‖shortCharSum k L (2 * j + 1)‖ ^ 2) =
      (2 ^ (L - 1) : ℝ) * (2 ^ (k - 1) : ℝ) := by
  have hL : 1 ≤ L := by omega
  let ind : ℕ → ℝ := fun a => if ∃ j ∈ Finset.range (2 ^ (k - 1)), dlogMod L (2 * j + 1) = a then 1 else 0
  have hinjL := dlogMod_injOn_odd_window hk (by omega : k - 1 ≤ L)
  have hdft_eq : ∀ u : ℕ,
      (∑ a ∈ Finset.range (2 ^ L), (ind a : ℂ) * e2Pow L (u * a)) = shortCharSum k L u := fun u => by
    have him_sub : (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod L (2 * j + 1)) ⊆
        Finset.range (2 ^ L) := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      exact Finset.mem_range.mpr (dlogMod_lt hL ⟨j, rfl⟩)
    have hsplit_ind : ∀ a ∈ Finset.range (2 ^ L),
        (ind a : ℂ) * e2Pow L (u * a) =
          if a ∈ (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod L (2 * j + 1)) then
            e2Pow L (u * a) else 0 := fun a _ => by
      dsimp [ind]; split_ifs with h1 h2 h2
      · simp
      · exfalso; exact h2 (Finset.mem_image.mpr h1)
      · exfalso; exact h1 (Finset.mem_image.mp h2)
      · simp
    rw [Finset.sum_congr rfl hsplit_ind, ← Finset.sum_filter,
      show (Finset.range (2 ^ L)).filter (fun a => a ∈ (Finset.range (2 ^ (k - 1))).image
        (fun j => dlogMod L (2 * j + 1))) =
        (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod L (2 * j + 1)) from
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr him_sub),
      Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h => hinjL hj₁ hj₂ h)]
    rfl
  rw [show (∑ j ∈ Finset.range (2 ^ (L - 1)), ‖shortCharSum k L (2 * j + 1)‖ ^ 2) =
      ∑ j ∈ Finset.range (2 ^ (L - 1)),
        ‖∑ a ∈ Finset.range (2 ^ L), (ind a : ℂ) * e2Pow L ((2 * j + 1) * a)‖ ^ 2 from
      Finset.sum_congr rfl fun j _ => by rw [hdft_eq],
    sum_odd_shell_dft_diff_sq_eq L hL ind]
  congr 1
  have hinj_prev := dlogMod_injOn_odd_window hk (by omega : k - 1 ≤ L - 1)
  have hdisj : ∀ a ∈ Finset.range (2 ^ (L - 1)),
      ¬ (ind a = 1 ∧ ind (a + 2 ^ (L - 1)) = 1) := fun a _ hboth => by
    rcases hboth with ⟨h1, h2⟩
    have h1' : ∃ j ∈ Finset.range (2 ^ (k - 1)), dlogMod L (2 * j + 1) = a := by
      dsimp [ind] at h1; split_ifs at h1 with he; exact he; norm_num at h1
    have h2' : ∃ j ∈ Finset.range (2 ^ (k - 1)), dlogMod L (2 * j + 1) = a + 2 ^ (L - 1) := by
      dsimp [ind] at h2; split_ifs at h2 with he; exact he; norm_num at h2
    rcases h1' with ⟨j₁, hj₁, rfl⟩
    rcases h2' with ⟨j₂, hj₂, heq2⟩
    have hp1 := dlogMod_proj (by omega : 1 ≤ L - 1) (Nat.sub_le L 1) ⟨j₁, rfl⟩
    have hp2 := dlogMod_proj (by omega : 1 ≤ L - 1) (Nat.sub_le L 1) ⟨j₂, rfl⟩
    have heq_prev : dlogMod (L - 1) (2 * j₁ + 1) = dlogMod (L - 1) (2 * j₂ + 1) := by
      rw [hp1, hp2, heq2, Nat.add_mod_right]
    have hj_eq : j₁ = j₂ := hinj_prev hj₁ hj₂ heq_prev
    subst hj_eq
    omega
  have hterm : ∀ a ∈ Finset.range (2 ^ (L - 1)),
      (ind a - ind (a + 2 ^ (L - 1))) ^ 2 = ind a + ind (a + 2 ^ (L - 1)) := fun a ha => by
    have hno := hdisj a ha
    dsimp [ind] at hno ⊢
    split_ifs at hno ⊢ <;> norm_num at *
  have h2L : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  rw [Finset.sum_congr rfl hterm]
  have hsum_all : (∑ a ∈ Finset.range (2 ^ (L - 1)), (ind a + ind (a + 2 ^ (L - 1)))) =
      ∑ a ∈ Finset.range (2 ^ L), ind a := by
    rw [h2L, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun a _ => by rw [add_comm]
  rw [hsum_all]
  have hcount : ∀ a ∈ Finset.range (2 ^ L), ind a =
      if a ∈ (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod L (2 * j + 1)) then 1 else 0 :=
    fun a _ => by
    dsimp [ind]; split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (Finset.mem_image.mpr h1)
    · exfalso; exact h1 (Finset.mem_image.mp h2)
    · rfl
  rw [Finset.sum_congr rfl hcount, Finset.sum_boole]
  have him_sub : (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod L (2 * j + 1)) ⊆
      Finset.range (2 ^ L) := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (dlogMod_lt hL ⟨j, rfl⟩)
  rw [show ((Finset.range (2 ^ L)).filter (fun a => a ∈ (Finset.range (2 ^ (k - 1))).image
      (fun j => dlogMod L (2 * j + 1)))) =
      (Finset.range (2 ^ (k - 1))).image (fun j => dlogMod L (2 * j + 1)) from
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr him_sub),
    Finset.card_image_of_injOn hinjL, Finset.card_range]
  push_cast; rfl

/-! ## 3. Generic Mellin Plancherel & Dyadic Conductor-Shell Cauchy-Schwarz -/

private lemma sum_window_mellin_opaque (L K : ℕ) (g : ℕ → ℝ)
    (idx : ℕ → ℕ) (hidx : ∀ j, idx j < 2 ^ L) :
    (∑ j ∈ Finset.range K, g (idx j)) =
      (1 / (2 ^ L : ℝ)) *
        ∑ t ∈ Finset.range (2 ^ L),
          ((∑ a ∈ Finset.range (2 ^ L), (g a : ℂ) * e2Pow L (t * a)) *
            starRingEnd ℂ (∑ j ∈ Finset.range K, e2Pow L (t * idx j))).re := by
  have hsum_c : (∑ t ∈ Finset.range (2 ^ L),
      (∑ a ∈ Finset.range (2 ^ L), (g a : ℂ) * e2Pow L (t * a)) *
        starRingEnd ℂ (∑ j ∈ Finset.range K, e2Pow L (t * idx j))) =
      (((2 ^ L : ℝ) * ∑ j ∈ Finset.range K, g (idx j) : ℝ) : ℂ) := by
    have hexp : ∀ t : ℕ,
        (∑ a ∈ Finset.range (2 ^ L), (g a : ℂ) * e2Pow L (t * a)) *
          starRingEnd ℂ (∑ j ∈ Finset.range K, e2Pow L (t * idx j)) =
          ∑ j ∈ Finset.range K, ∑ a ∈ Finset.range (2 ^ L),
            (g a : ℂ) * e2Pow L ((a + (2 ^ L - idx j)) * t) := fun t => by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, e2Pow_mul_star_e2Pow L t a (idx j) (hidx j).le]
    rw [Finset.sum_congr rfl fun t _ => hexp t, Finset.sum_comm]
    have hswap : ∀ j ∈ Finset.range K, (∑ t ∈ Finset.range (2 ^ L),
        ∑ a ∈ Finset.range (2 ^ L), (g a : ℂ) * e2Pow L ((a + (2 ^ L - idx j)) * t)) =
        ((2 ^ L : ℕ) : ℂ) * (g (idx j) : ℂ) := fun j _ => by
      rw [Finset.sum_comm]
      have hdiag : ∀ a ∈ Finset.range (2 ^ L), (∑ t ∈ Finset.range (2 ^ L),
          (g a : ℂ) * e2Pow L ((a + (2 ^ L - idx j)) * t)) =
          if a = idx j then ((2 ^ L : ℕ) : ℂ) * (g (idx j) : ℂ)
          else 0 := fun a ha => by
        rw [← Finset.mul_sum, sum_range_e2Pow_eq_ite]
        have ha_lt : a < 2 ^ L := Finset.mem_range.mp ha
        have hdm_lt : idx j < 2 ^ L := hidx j
        have hiff : (a + (2 ^ L - idx j)) % 2 ^ L = 0 ↔ a = idx j := by
          constructor
          · intro hz
            rcases Nat.dvd_of_mod_eq_zero hz with ⟨q, hq⟩
            have hq1 : q = 1 := by
              by_contra hne
              rcases (by omega : q = 0 ∨ 2 ≤ q) with rfl | hq2
              · rw [mul_zero] at hq; omega
              · have hle : 2 * 2 ^ L ≤ 2 ^ L * q := by
                  rw [Nat.mul_comm 2 (2 ^ L)]; exact Nat.mul_le_mul_left _ hq2
                omega
            rw [hq1, mul_one] at hq; omega
          · intro heq; rw [heq]
            rw [Nat.add_sub_cancel' hdm_lt.le, Nat.mod_self]
        by_cases heq : a = idx j
        · rw [heq]
          simp only [Nat.add_sub_cancel' hdm_lt.le, Nat.mod_self, ↓reduceIte]; ring
        · have hne : (a + (2 ^ L - idx j)) % 2 ^ L ≠ 0 := fun h => heq (hiff.mp h)
          simp only [heq, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr (hidx j)]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
    push_cast; rfl
  have hreal : (∑ t ∈ Finset.range (2 ^ L),
      ((∑ a ∈ Finset.range (2 ^ L), (g a : ℂ) * e2Pow L (t * a)) *
        starRingEnd ℂ (∑ j ∈ Finset.range K, e2Pow L (t * idx j))).re) =
      (2 ^ L : ℝ) * ∑ j ∈ Finset.range K, g (idx j) := by
    have hre := congrArg Complex.re hsum_c
    rw [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  have h2L : (2 ^ L : ℝ) ≠ 0 := by positivity
  rw [hreal]; field_simp [h2L]

/-- Exact Mellin Plancherel reconstruction on `Finset.range (2 ^ L)`:
`∑_{j < 2^(k-1)} g (dlogMod L (2*j + 1)) = (1 / 2^L) * ∑_{t < 2^L} Re(gHat t * conj(C_k(t)))`. -/
theorem sum_odd_window_eq_mellin_generic (k L : ℕ) (hL : 1 ≤ L) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range (2 ^ (k - 1)), g (dlogMod L (2 * j + 1))) =
      (1 / (2 ^ L : ℝ)) *
        ∑ t ∈ Finset.range (2 ^ L),
          ((∑ a ∈ Finset.range (2 ^ L), (g a : ℂ) * e2Pow L (t * a)) *
            starRingEnd ℂ (shortCharSum k L t)).re :=
  sum_window_mellin_opaque L (2 ^ (k - 1)) g (fun j => dlogMod L (2 * j + 1))
    (fun j => dlogMod_lt hL ⟨j, rfl⟩)

/-- Dyadic 2-adic valuation shell partition of `Finset.range (2 ^ L)` into `{0}` and
`∑ l ∈ Icc 1 L, ∑ j ∈ range (2^(l - 1)), f ((2*j + 1) * 2^(L - l))`. -/
theorem sum_range_dyadic_shells_r (L : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range (2 ^ L), f t) =
      f 0 + ∑ l ∈ Finset.Icc 1 L, ∑ j ∈ Finset.range (2 ^ (l - 1)),
        f ((2 * j + 1) * 2 ^ (L - l)) := by
  induction L generalizing f with
  | zero => simp
  | succ L' ih =>
      have hsplit : (∑ t ∈ Finset.range (2 ^ (L' + 1)), f t) =
          (∑ u ∈ Finset.range (2 ^ L'), f (2 * u)) +
            ∑ j ∈ Finset.range (2 ^ L'), f (2 * j + 1) := by
        have hmul : ∀ K (g : ℕ → ℝ), (∑ t ∈ Finset.range (2 * K), g t) =
            (∑ u ∈ Finset.range K, g (2 * u)) + ∑ j ∈ Finset.range K, g (2 * j + 1) := fun K g => by
          induction K with
          | zero => simp
          | succ k' ik =>
              rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, Finset.sum_range_succ,
                Finset.sum_range_succ, ik, Finset.sum_range_succ, Finset.sum_range_succ]
              ring
        rw [pow_succ']; exact hmul (2 ^ L') f
      rw [hsplit, ih (fun u => f (2 * u))]
      have hIcc : Finset.Icc 1 (L' + 1) = insert (L' + 1) (Finset.Icc 1 L') := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hshift : (∑ l ∈ Finset.Icc 1 L', ∑ j ∈ Finset.range (2 ^ (l - 1)),
          f (2 * ((2 * j + 1) * 2 ^ (L' - l)))) =
          ∑ l ∈ Finset.Icc 1 L', ∑ j ∈ Finset.range (2 ^ (l - 1)),
            f ((2 * j + 1) * 2 ^ (L' + 1 - l)) := by
        refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun j _ => ?_
        have hl_le : l ≤ L' := (Finset.mem_Icc.mp hl).2
        have hexp : L' + 1 - l = (L' - l) + 1 := by omega
        rw [hexp, pow_succ']; ring_nf
      rw [mul_zero, hshift]
      simp
      ring

/-- Generic Cauchy-Schwarz shell bound over complex terms:
`∑_{j < N} (F j * starRingEnd ℂ (C j)).re ≤ Real.sqrt (∑ ‖F‖^2) * Real.sqrt (∑ ‖C‖^2)`. -/
theorem sum_re_mul_conj_le_cs (N : ℕ) (F C : ℕ → ℂ) :
    (∑ j ∈ Finset.range N, (F j * starRingEnd ℂ (C j)).re) ≤
      Real.sqrt (∑ j ∈ Finset.range N, ‖F j‖ ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range N, ‖C j‖ ^ 2) := by
  have h1 : (∑ j ∈ Finset.range N, (F j * starRingEnd ℂ (C j)).re) ≤
      ∑ j ∈ Finset.range N, ‖F j‖ * ‖C j‖ := Finset.sum_le_sum fun j _ => by
    have hre := Complex.re_le_norm (F j * starRingEnd ℂ (C j))
    rwa [norm_mul, Complex.norm_conj] at hre
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun j => ‖F j‖) (fun j => ‖C j‖)
  exact h1.trans h2

end

end CollatzAnalytic.DiscreteLogAndShortCharSumBase

/- APAF Bioinformatics | DiscreteLogAndShortCharSumBase.lean | Approved | 2026-12-19 -/
