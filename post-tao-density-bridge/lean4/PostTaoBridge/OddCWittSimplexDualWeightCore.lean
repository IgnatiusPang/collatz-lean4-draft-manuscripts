/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import PostTaoBridge.WittSimplexDualWeightCore
import PostTaoBridge.OddCBohmValleyDriftBase

/-!
# Odd-`c` Dual-Weighted Witt-Jet Simplex & Multi-Block Conservation Barrier (`PT #264`)

Universal odd-`c` (`c ≥ 1`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of
`PostTaoBridge.WittSimplexDualWeightCore` (`#217`), reusing `wittDegWeight`, `wittEnergyWeight`,
`wittMonomialDeg`, `wittMonomialEnergy`, `wittHarmonicSum`, `wittSimplexFourthMomentBound`,
`wittSimplexFourthMomentBound_le_four_div_log`, `multiTermWittQuality`, `primeRadical`, and
`single_orbit_witness_16_11_8_radical_gt` with zero duplicated helpers and zero extra axioms
(`sorryAx`-free, `Lean.ofReduceBool`-free, `maxHeartbeats`-override-free;
`collatz_conjecture_closed = false`):

1. **Odd-`c` Witt scaling & `3 ∤ c` zero Verschiebung shift:**
   Linear scaling of `wittMonomialDeg`, `wittMonomialEnergy`, and the Verschiebung slot identity;
   for every `c` with `3 ∤ c`, `padicValNat 3 c = 0`, placing `c` in slot `0`
   (`wittDegWeight 3 0 = 1`, `wittEnergyWeight 3 0 = 0`) with zero `3`-adic shift on `c * n`
   (sharpness witnessed by `c = 3`, `wittEnergyWeight 3 (padicValNat 3 3) = 3 ≠ 0`).
2. **Odd-`c` `G^e` base-slot divisibility floor:**
   Tracks the additive logarithmic offset `δ_c` in `X = c * G^e` and proves
   `padicValNat 3 (c * G^e) = e * padicValNat 3 G` whenever `3 ∤ c` and `1 ≤ G`.
3. **Odd-`c` `(r + 2)`-term norm-balance & `log (primeRadical c)` barrier:**
   Proves `primeRadical (a * b) = primeRadical a * primeRadical b` for coprime `a, b`,
   monotonicity of `multiTermWittQuality` under `R ↦ R + log (primeRadical c)`, the `Q_r < 1`
   multi-block conservation ceiling tracking `log (primeRadical c)`, and universal coprime
   squarefree odd-`c` scaling of single-orbit radical bounds.
4. **Certified `3x + 5` primitive `(16, 11)` orbit & `{1, 19, 23}` trap-cycle radical sharpness:**
   Verifies `x₀ = 523` (`3 ∤ 523`, `5 ∤ 523`, `S = 16`, `A = 11`, `C = 292363`, `x_S = 1436`)
   satisfies `2^16 * 1436 < primeRadical (3 * 523 * (5 * 292363) * 2 * 1436)`, while trap cycles
   `{1}`, `{19}`, `{23}` yield `rad = 30 > 8`, `rad ≤ 570 < 608`, and `rad ≤ 690 < 736`.
5. **Principal declaration (`PT #264`):**
   `odd_c_witt_simplex_dual_weight_and_multiblock_barrier_core`.
-/

namespace PostTaoBridge.OddCWittSimplexDualWeightCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.WittSimplexDualWeightCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase

/-! ## 1. Odd-`c` Dual Witt Scaling & `3 ∤ c` Zero Verschiebung Shift -/

lemma wittMonomialDeg_smul (c p s : ℕ) (e : Fin s → ℕ) :
    wittMonomialDeg p s (fun j => c * e j) = c * wittMonomialDeg p s e := by
  unfold wittMonomialDeg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma wittMonomialEnergy_smul (c p s : ℕ) (e : Fin s → ℕ) :
    wittMonomialEnergy p s (fun j => c * e j) = c * wittMonomialEnergy p s e := by
  unfold wittMonomialEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Scaled Verschiebung pure-slot energy identity for arbitrary offset multiplier `c : ℕ`. -/
theorem witt_verschiebung_odd_c_slot_scaling (c p i j : ℕ) :
    c * (wittDegWeight p j * wittEnergyWeight p i +
        wittDegWeight p i * wittEnergyWeight p j) =
      c * wittEnergyWeight p (i + j) :=
  congrArg (c * ·) (witt_verschiebung_pure_slot_energy_add p i j)

lemma padicValNat_three_eq_zero_of_not_dvd {c : ℕ} (hc3 : c % 3 ≠ 0) :
    padicValNat 3 c = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

/-- For every `c` with `3 ∤ c`, `c` occupies Witt slot `0` with zero energy weight and induces
zero `3`-adic valuation shift on every positive integer `n`. -/
theorem witt_three_adic_zero_slot_shift_odd_c {c : ℕ} (hc3 : c % 3 ≠ 0) :
    padicValNat 3 c = 0 ∧
      wittDegWeight 3 (padicValNat 3 c) = 1 ∧
      wittEnergyWeight 3 (padicValNat 3 c) = 0 ∧
      (∀ n : ℕ, 1 ≤ n → padicValNat 3 (c * n) = padicValNat 3 n) := by
  have hv0 : padicValNat 3 c = 0 := padicValNat_three_eq_zero_of_not_dvd hc3
  have hc_ne : c ≠ 0 := by omega
  let hI_3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨hv0, by rw [hv0, wittDegWeight_zero], by rw [hv0, wittEnergyWeight_zero], fun n hn => ?_⟩
  have hmul : multiplicity 3 (c * n) = multiplicity 3 c + multiplicity 3 n :=
    @Nat.multiplicity_mul 3 c n hI_3 hc_ne (by omega : n ≠ 0)
  rw [Nat.padicValNat_def, Nat.padicValNat_def, hmul]
  rw [Nat.padicValNat_def] at hv0
  omega

/-- Sharpness witness (`c = 3`): dropping `3 ∤ c` moves `c` to slot `1` with nonzero energy `3`. -/
theorem witt_three_adic_shift_sharpness_c3 :
    padicValNat 3 3 = 1 ∧ wittEnergyWeight 3 (padicValNat 3 3) = 3 := by
  have hv : padicValNat 3 3 = 1 := by
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_self (p := 3) (by decide)
  exact ⟨hv, by rw [hv]; decide⟩

/-! ## 2. Odd-`c` `G^e` Base-Slot Divisibility Floor -/

/-- Generalises `witt_ge_power_base_slot_divisibility_order` to `X = c * G^e` with additive
offset allowance `δ_c` (`log c` contribution), preserving exact `3`-adic valuation `e * v_3(G)`
for all `c` with `3 ∤ c`. -/
theorem witt_ge_power_base_slot_divisibility_order_odd_c
    {c : ℕ} (hc3 : c % 3 ≠ 0)
    (e : ℕ) (D₀ ε z_G i₀ δ_c : ℝ)
    (hD₀ : 0 ≤ D₀)
    (hdeg : (1 / 2 - ε / 4) * (e : ℝ) * D₀ ≤ z_G * D₀ + i₀ + δ_c)
    (hzG : z_G ≤ 1 / 2 + 3 * ε * (e : ℝ) / 4) :
    (((e : ℝ) - 1) / 2 - ε * (e : ℝ)) * D₀ - δ_c ≤ i₀ ∧
      (∀ G : ℕ, 1 ≤ G → padicValNat 3 (c * G ^ e) = e * padicValNat 3 G) := by
  have hz_bound : z_G * D₀ ≤ (1 / 2 + 3 * ε * (e : ℝ) / 4) * D₀ :=
    mul_le_mul_of_nonneg_right hzG hD₀
  have hshift := (witt_three_adic_zero_slot_shift_odd_c hc3).2.2.2
  let hI_3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨by nlinarith, fun G hG => ?_⟩
  rw [hshift (G ^ e) (Nat.one_le_pow e G hG), Nat.padicValNat_def, Nat.padicValNat_def]
  exact @Nat.multiplicity_pow 3 hI_3 G e

/-! ## 3. Odd-`c` Multi-Block Conservation Barrier & Coprime Radical Scaling -/

/-- Multiplicativity of `primeRadical` on coprime positive integers. -/
theorem primeRadical_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    primeRadical (a * b) = primeRadical a * primeRadical b := by
  unfold primeRadical
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hp_a hp_b
  have hpa := Nat.mem_primeFactors.mp hp_a
  have hpb := Nat.mem_primeFactors.mp hp_b
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa.2.1 hpb.2.1
  rw [hcop.gcd_eq_one] at hd
  exact hpa.1.not_dvd_one hd

/-- Upper bound on `primeRadical n` from any finite cover of its prime factors. -/
lemma primeRadical_le_of_prime_cover {n : ℕ} (S : Finset ℕ)
    (hS_pos : ∀ p ∈ S, 0 < p)
    (hcov : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ S) :
    primeRadical n ≤ ∏ p ∈ S, p := by
  unfold primeRadical
  have hsub : n.primeFactors ⊆ S := fun p hp => by
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hcov p hpr hdvd
  exact Nat.le_of_dvd (Finset.prod_pos hS_pos) (Finset.prod_dvd_prod_of_subset _ _ id hsub)

/-- Lower bound on `primeRadical n` from any finite set of distinct prime divisors of `n`. -/
lemma prod_le_primeRadical_of_prime_subset {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hsub : ∀ p ∈ S, Nat.Prime p ∧ p ∣ n) :
    (∏ p ∈ S, p) ≤ primeRadical n := by
  unfold primeRadical
  have hfs : S ⊆ n.primeFactors := fun p hp => by
    obtain ⟨hpr, hdvd⟩ := hsub p hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
  exact Nat.le_of_dvd (primeRadical_pos hn) (Finset.prod_dvd_prod_of_subset _ _ id hfs)

/-- Exact threshold equivalence and `log (primeRadical c)` monotonicity for `(r + 2)`-term
multi-block Witt-jet quality. -/
theorem multiTermWittQuality_odd_c_equiv_and_mono
    (c r : ℕ) (hc : 1 ≤ c) (H R sumTopLogs : ℝ)
    (hsum_nn : 0 ≤ sumTopLogs) (hden : 0 < (r : ℝ) * H + R) :
    let Rc := R + Real.log (primeRadical c : ℝ)
    (1 < multiTermWittQuality r H Rc sumTopLogs ↔
      (r : ℝ) * H + Real.log (primeRadical c : ℝ) < sumTopLogs - R) ∧
    multiTermWittQuality r H Rc sumTopLogs ≤ multiTermWittQuality r H R sumTopLogs := by
  intro Rc
  have hlog_nn : 0 ≤ Real.log (primeRadical c : ℝ) :=
    Real.log_nonneg (by exact_mod_cast primeRadical_pos hc)
  have hden_c : 0 < (r : ℝ) * H + Rc := by dsimp [Rc]; linarith
  refine ⟨?_, ?_⟩
  · have h := multiTermWittQuality_gt_one_iff r H Rc sumTopLogs hden_c
    dsimp [Rc] at h ⊢
    exact h.trans ⟨fun ht => by linarith, fun ht => by linarith⟩
  · unfold multiTermWittQuality
    exact div_le_div_of_nonneg_left hsum_nn hden (by dsimp [Rc]; linarith)

/-- Odd-`c` scale-conservation barrier tracking `log (primeRadical c)` in the denominator. -/
theorem multiblock_scale_conservation_quality_lt_one_odd_c
    (c r : ℕ) (hc : 1 ≤ c) (hr : 1 ≤ r) (H R : ℝ) (hH : 0 < H) (hR : 0 ≤ R)
    (bLog uLog : Fin r → ℝ)
    (halign : ∑ m : Fin r, (bLog m - uLog m) ≤ ((r - 1 : ℕ) : ℝ) * H)
    (hdiv : ∑ m : Fin r, uLog m < R + Real.log (primeRadical c : ℝ)) :
    multiTermWittQuality r H (R + Real.log (primeRadical c : ℝ)) (H + ∑ m : Fin r, bLog m) < 1 :=
  multiblock_scale_conservation_quality_lt_one r hr H (R + Real.log (primeRadical c : ℝ)) hH
    (add_nonneg hR (Real.log_nonneg (by exact_mod_cast primeRadical_pos hc)))
    bLog uLog halign hdiv

/-- Universal coprime squarefree scaling of any single-orbit radical lower bound:
if `3^A * x₀ + C = 2^S * x_S` has `2^S * x_S < primeRadical (3 * x₀ * C * 2 * x_S)`, then for
every squarefree `c ≥ 1` (`primeRadical c = c`) coprime to `3 * x₀ * C * 2 * x_S`, scaling by `c`
yields `3^A * (c * x₀) + c * C = 2^S * (c * x_S)` with strictly super-height radical. -/
theorem odd_c_single_orbit_coprime_scaled_radical_gt
    {c A S x₀ C x_S : ℕ} (hc : 1 ≤ c)
    (hsqfree : primeRadical c = c)
    (heq : 3 ^ A * x₀ + C = 2 ^ S * x_S)
    (hrad : 2 ^ S * x_S < primeRadical (3 * x₀ * C * 2 * x_S))
    (hcop : Nat.Coprime c (3 * x₀ * C * 2 * x_S)) :
    3 ^ A * (c * x₀) + c * C = 2 ^ S * (c * x_S) ∧
      2 ^ S * (c * x_S) < primeRadical (c * (3 * x₀ * C * 2 * x_S)) := by
  refine ⟨by
    calc 3 ^ A * (c * x₀) + c * C = c * (3 ^ A * x₀ + C) := by ring
      _ = c * (2 ^ S * x_S) := by rw [heq]
      _ = 2 ^ S * (c * x_S) := by ring, ?_⟩
  rw [primeRadical_mul_of_coprime hcop, hsqfree]
  calc 2 ^ S * (c * x_S) = c * (2 ^ S * x_S) := by ring
    _ < c * primeRadical (3 * x₀ * C * 2 * x_S) := Nat.mul_lt_mul_of_pos_left hrad (by omega)

/-! ## 4. Certified Primitive `3x + 5` `(16, 11)` Witness & `{1, 19, 23}` Trap-Cycle Cert -/

/-- Certified primitive `3x + 5` strict-valley orbit witness on `(S, A) = (16, 11)`:
seed `x₀ = 523` (`3 ∤ 523`, `5 ∤ 523`) reaches `x_S = 1436` in `16` shortcut steps with
`C = 292363`, `3^11 * 523 + 5 * 292363 = 2^16 * 1436`, and
`2^16 * 1436 < primeRadical (3 * 523 * (5 * 292363) * 2 * 1436)`. -/
theorem primitive_five_orbit_witness_16_11_radical_gt :
    (523 % 3 ≠ 0 ∧ 523 % 5 ≠ 0 ∧ Nat.Coprime 5 523) ∧
      wordOnes (shortcutItineraryC 5 16 523) = 11 ∧
      bohmShortNum (shortcutItineraryC 5 16 523) = 292363 ∧
      Nat.iterate (collatzShortcutC 5) 16 523 = 1436 ∧
      3 ^ 11 * 523 + 5 * 292363 = 2 ^ 16 * 1436 ∧
      2 ^ 16 * 1436 < primeRadical (3 * 523 * (5 * 292363) * 2 * 1436) := by
  have hones : wordOnes (shortcutItineraryC 5 16 523) = 11 := by decide
  have hbohm : bohmShortNum (shortcutItineraryC 5 16 523) = 292363 := by decide
  have hiter : Nat.iterate (collatzShortcutC 5) 16 523 = 1436 := by decide
  refine ⟨⟨by decide, by decide, by decide⟩, hones, hbohm, hiter, by norm_num, ?_⟩
  set N : ℕ := 3 * 523 * (5 * 292363) * 2 * 1436
  have hN_pos : 1 ≤ N := by dsimp [N]; norm_num
  let ps : Finset ℕ := {2, 3, 5, 359, 523, 292363}
  have hsub : ∀ p ∈ ps, Nat.Prime p ∧ p ∣ N := by
    intro p hp
    simp only [ps, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by dsimp [N]; norm_num⟩
  have hle := prod_le_primeRadical_of_prime_subset hN_pos ps hsub
  have hprod : (∏ p ∈ ps, p) = 1646795993730 := by decide
  rw [hprod] at hle
  exact lt_of_lt_of_le (by norm_num : 2 ^ 16 * 1436 < 1646795993730) hle

private lemma primeRadical_trap_upper_bound {q : ℕ} (hq : Nat.Prime q)
    (h2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5) :
    primeRadical (3 * q * (5 * q) * 2 * q) ≤ 2 * 3 * 5 * q := by
  let S : Finset ℕ := {2, 3, 5, q}
  have hS_pos : ∀ p ∈ S, 0 < p := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact hq.pos
  have hcov : ∀ p : ℕ, Nat.Prime p → p ∣ 3 * q * (5 * q) * 2 * q → p ∈ S := by
    intro p hp hdvd
    have hfac : 3 * q * (5 * q) * 2 * q = 2 * (3 * (5 * q ^ 3)) := by ring
    rw [hfac] at hdvd
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hp.dvd_mul.mp hdvd with h2d | hrest
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2d)
    · rcases hp.dvd_mul.mp hrest with h3d | hrest2
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3d))
      · rcases hp.dvd_mul.mp hrest2 with h5d | hq3
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5d)))
        · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hq3))))
  have hle := primeRadical_le_of_prime_cover S hS_pos hcov
  have hprod : (∏ p ∈ S, p) = 2 * 3 * 5 * q := by
    dsimp only [S]
    rw [Finset.prod_insert (by simp [h2.symm]), Finset.prod_insert (by simp [h3.symm]),
      Finset.prod_insert (by simp [h5.symm]), Finset.prod_singleton]
    ring
  exact hle.trans_eq hprod

/-- Certified radical comparison on all three disjoint `3x + 5` trap cycles `{1, 19, 23}`:
`x₀ = 1` satisfies `rad = 30 > 8` (`q < 1`), while `x₀ = 19` (`rad ≤ 570 < 608`) and `x₀ = 23`
(`rad ≤ 690 < 736`) both strictly break the `q < 1` single-orbit radical bound. -/
theorem five_trap_cycles_radical_comparison_cert :
    (HasOddCCycleWith 5 1 1 3 ∧
      2 ^ 3 * 1 < primeRadical (3 * 1 * (5 * 1) * 2 * 1)) ∧
    (HasOddCCycleWith 5 19 3 5 ∧
      primeRadical (3 * 19 * (5 * 19) * 2 * 19) ≤ 570 ∧
      primeRadical (3 * 19 * (5 * 19) * 2 * 19) < 2 ^ 5 * 19) ∧
    (HasOddCCycleWith 5 23 3 5 ∧
      primeRadical (3 * 23 * (5 * 23) * 2 * 23) ≤ 690 ∧
      primeRadical (3 * 23 * (5 * 23) * 2 * 23) < 2 ^ 5 * 23) := by
  have h1_rad : 2 ^ 3 * 1 < primeRadical (3 * 1 * (5 * 1) * 2 * 1) := by
    have hsub : ∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p ∧ p ∣ 3 * 1 * (5 * 1) * 2 * 1 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hle := prod_le_primeRadical_of_prime_subset (by norm_num) {2, 3, 5} hsub
    have hprod : (∏ p ∈ ({2, 3, 5} : Finset ℕ), p) = 30 := by decide
    rw [hprod] at hle
    exact lt_of_lt_of_le (by norm_num : 2 ^ 3 * 1 < 30) hle
  have h19_le : primeRadical (3 * 19 * (5 * 19) * 2 * 19) ≤ 570 :=
    (primeRadical_trap_upper_bound (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)).trans (by norm_num)
  have h23_le : primeRadical (3 * 23 * (5 * 23) * 2 * 23) ≤ 690 :=
    (primeRadical_trap_upper_bound (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide)).trans (by norm_num)
  exact ⟨⟨⟨by decide, by decide, by decide, by decide⟩, h1_rad⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, h19_le, lt_of_le_of_lt h19_le (by norm_num)⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, h23_le, lt_of_le_of_lt h23_le (by norm_num)⟩⟩

/-! ## 5. Principal Declaration (`PT #264`) -/

/-- **PT `#264` (`odd_c_witt_simplex_dual_weight_and_multiblock_barrier_core`):**
Unified odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `WittSimplexDualWeightCore` (`#217`),
reusing `wittSimplexFourthMomentBound_le_four_div_log` and
`single_orbit_witness_16_11_8_radical_gt`, with `c = 3` shift sharpness, primitive `c = 5`
`(16, 11)` radical witness, `{1, 19, 23}` trap-cycle radical comparison, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_witt_simplex_dual_weight_and_multiblock_barrier_core :
    (∀ c p i j : ℕ,
      c * (wittDegWeight p j * wittEnergyWeight p i +
          wittDegWeight p i * wittEnergyWeight p j) =
        c * wittEnergyWeight p (i + j)) ∧
    (∀ m : ℕ, 1 ≤ m →
      wittSimplexFourthMomentBound m ≤ 4 / Real.log ((m + 1 : ℕ) : ℝ)) ∧
    (∀ c : ℕ, c % 3 ≠ 0 →
      padicValNat 3 c = 0 ∧
        wittDegWeight 3 (padicValNat 3 c) = 1 ∧
        wittEnergyWeight 3 (padicValNat 3 c) = 0 ∧
        (∀ n : ℕ, 1 ≤ n → padicValNat 3 (c * n) = padicValNat 3 n)) ∧
    (∀ (c e : ℕ) (D₀ ε z_G i₀ δ_c : ℝ),
      c % 3 ≠ 0 → 0 ≤ D₀ →
      (1 / 2 - ε / 4) * (e : ℝ) * D₀ ≤ z_G * D₀ + i₀ + δ_c →
      z_G ≤ 1 / 2 + 3 * ε * (e : ℝ) / 4 →
      (((e : ℝ) - 1) / 2 - ε * (e : ℝ)) * D₀ - δ_c ≤ i₀ ∧
        (∀ G : ℕ, 1 ≤ G → padicValNat 3 (c * G ^ e) = e * padicValNat 3 G)) ∧
    (∀ (c r : ℕ) (H R : ℝ) (bLog uLog : Fin r → ℝ),
      1 ≤ c → 1 ≤ r → 0 < H → 0 ≤ R →
      ∑ m : Fin r, (bLog m - uLog m) ≤ ((r - 1 : ℕ) : ℝ) * H →
      ∑ m : Fin r, uLog m < R + Real.log (primeRadical c : ℝ) →
      multiTermWittQuality r H (R + Real.log (primeRadical c : ℝ)) (H + ∑ m : Fin r, bLog m) < 1) ∧
    (∀ (c A S x₀ C x_S : ℕ), 1 ≤ c → primeRadical c = c →
      3 ^ A * x₀ + C = 2 ^ S * x_S →
      2 ^ S * x_S < primeRadical (3 * x₀ * C * 2 * x_S) →
      Nat.Coprime c (3 * x₀ * C * 2 * x_S) →
      3 ^ A * (c * x₀) + c * C = 2 ^ S * (c * x_S) ∧
        2 ^ S * (c * x_S) < primeRadical (c * (3 * x₀ * C * 2 * x_S))) ∧
    ((3 ^ 11 * 511 + 179707 = 2 ^ 16 * 1384 ∧
        2 ^ 16 * 1384 < primeRadical (3 * 511 * 179707 * 2 * 1384)) ∧
      (3 ^ 11 * 523 + 5 * 292363 = 2 ^ 16 * 1436 ∧
        2 ^ 16 * 1436 < primeRadical (3 * 523 * (5 * 292363) * 2 * 1436)) ∧
      (2 ^ 3 * 1 < primeRadical (3 * 1 * (5 * 1) * 2 * 1) ∧
        primeRadical (3 * 19 * (5 * 19) * 2 * 19) < 2 ^ 5 * 19 ∧
        primeRadical (3 * 23 * (5 * 23) * 2 * 23) < 2 ^ 5 * 23) ∧
      (padicValNat 3 3 = 1 ∧ wittEnergyWeight 3 (padicValNat 3 3) = 3)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨witt_verschiebung_odd_c_slot_scaling,
   fun _ hm => wittSimplexFourthMomentBound_le_four_div_log hm,
   fun _ hc3 => witt_three_adic_zero_slot_shift_odd_c hc3,
   fun _ e D₀ ε z_G i₀ δ_c hc3 hD₀ hdeg hzG =>
     witt_ge_power_base_slot_divisibility_order_odd_c hc3 e D₀ ε z_G i₀ δ_c hD₀ hdeg hzG,
   fun c r H R bLog uLog hc hr hH hR halign hdiv =>
     multiblock_scale_conservation_quality_lt_one_odd_c c r hc hr H R hH hR bLog uLog halign hdiv,
   fun _ _ _ _ _ _ hc hsq heq hrad hcop =>
     odd_c_single_orbit_coprime_scaled_radical_gt hc hsq heq hrad hcop,
   ⟨⟨single_orbit_witness_16_11_8_radical_gt.2.1,
      single_orbit_witness_16_11_8_radical_gt.2.2⟩,
    ⟨primitive_five_orbit_witness_16_11_radical_gt.2.2.2.2.1,
      primitive_five_orbit_witness_16_11_radical_gt.2.2.2.2.2⟩,
    ⟨five_trap_cycles_radical_comparison_cert.1.2,
      five_trap_cycles_radical_comparison_cert.2.1.2.2,
      five_trap_cycles_radical_comparison_cert.2.2.2.2⟩,
    witt_three_adic_shift_sharpness_c3⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCWittSimplexDualWeightCore

/- APAF Bioinformatics | OddCWittSimplexDualWeightCore.lean | Approved | 2026-12-26 -/
