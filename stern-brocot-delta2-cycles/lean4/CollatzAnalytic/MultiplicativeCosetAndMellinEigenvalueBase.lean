/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

/-!
# Multiplicative Cosets & Mellin Eigenvalue Diagonalisation (`#593` Base 1)

Submodule 1 for `#593` (`MellinConductorShellAndTopShellBarrierCore`):
1. **Primitive Character Orthogonality & LTE Lifting:** Proves `e2Pow` orthogonality
   (`sum_range_e2Pow_eq_ite`), LTE 2-adic lifting `3^(2^L) = 1 + u * 2^(L + 2)` (`Odd u`),
   `orderOf (3 : ZMod (2^B)) = 2^(B - 2)` (`B ≥ 3`), the exact `(±3^m)` bijection onto odd
   residues of `ZMod (2^B)`, and exact additive-multiplicative coset equivalence
   `mult_coset_eq_add_coset_zmod`.
2. **Coset Markov Operator & Mellin Eigenvalue:** Proves `‖μ_B(-r)‖ = ‖μ_B(r)‖`, exact
   Dirichlet-character eigenvalue diagonalisation
   `dirichletEnergyE p B L u = mellinLambda p L u ^ (B - L - 2) * dirichletEnergyE p (L + 2) L u`,
   exact coset sum identity `dirichletEnergyE_eq_sum_cosetEnergyQ`, and exact zero-cross-term Markov
   recurrence `cosetEnergyQ_succ`.
-/

namespace CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

/-! ## 1. Primitive Root Characters & LTE Multiplicative-Additive Cosets -/

lemma coprime_odd_two_pow {u : ℕ} (hu : Odd u) (B : ℕ) : Nat.Coprime u (2 ^ B) :=
  (Nat.coprime_two_right.mpr hu).pow_right B

lemma e2Pow_congr {L a b : ℕ} (h : a % 2 ^ L = b % 2 ^ L) :
    e2Pow L a = e2Pow L b := by
  have ha : e2Pow L a = e2Pow L (a % 2 ^ L) := by
    conv_lhs => rw [← Nat.div_add_mod' a (2 ^ L), e2Pow_mul_two_pow_add]
  have hb : e2Pow L b = e2Pow L (b % 2 ^ L) := by
    conv_lhs => rw [← Nat.div_add_mod' b (2 ^ L), e2Pow_mul_two_pow_add]
  rw [ha, hb, h]

lemma star_e2Pow (L a : ℕ) :
    starRingEnd ℂ (e2Pow L a) = e2Pow L ((2 ^ L - a % 2 ^ L) % 2 ^ L) := by
  rw [← addCharB_natCast, ← addCharB_natCast]
  have hzero : ((a + (2 ^ L - a % 2 ^ L) % 2 ^ L : ℕ) : ZMod (2 ^ L)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    by_cases ha0 : a % 2 ^ L = 0
    · simp only [ha0, Nat.sub_zero, Nat.mod_self, add_zero]
      exact Nat.dvd_of_mod_eq_zero ha0
    · have hlt : a % 2 ^ L < 2 ^ L := Nat.mod_lt a (by positivity)
      have hs : 2 ^ L - a % 2 ^ L < 2 ^ L := by omega
      rw [Nat.mod_eq_of_lt hs]
      have hdiv : 2 ^ L * (a / 2 ^ L) + a % 2 ^ L = a := Nat.div_add_mod a (2 ^ L)
      refine ⟨a / 2 ^ L + 1, ?_⟩
      calc a + (2 ^ L - a % 2 ^ L)
          = 2 ^ L * (a / 2 ^ L) + 2 ^ L := by omega
        _ = 2 ^ L * (a / 2 ^ L + 1) := by rw [mul_add, mul_one]
  have hmul : addCharB L (a : ZMod (2 ^ L)) *
      addCharB L (((2 ^ L - a % 2 ^ L) % 2 ^ L : ℕ) : ZMod (2 ^ L)) = 1 := by
    rw [← addCharB_add, ← Nat.cast_add, hzero, addCharB_zero]
  have hn : ‖addCharB L (a : ZMod (2 ^ L))‖ = 1 := norm_addCharB L _
  have hconj : starRingEnd ℂ (addCharB L (a : ZMod (2 ^ L))) *
      addCharB L (a : ZMod (2 ^ L)) = 1 := by
    rw [Complex.conj_mul', hn]; norm_num
  have hne : addCharB L (a : ZMod (2 ^ L)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; norm_num at hn
  exact mul_right_cancel₀ hne (by rw [hconj, mul_comm, hmul])

lemma sum_range_e2Pow_eq_ite (L u : ℕ) :
    (∑ m ∈ Finset.range (2 ^ L), e2Pow L (u * m)) =
      if u % 2 ^ L = 0 then ((2 ^ L : ℕ) : ℂ) else 0 := by
  by_cases hu : u % 2 ^ L = 0
  · simp only [hu, ↓reduceIte]
    have hterm : ∀ m ∈ Finset.range (2 ^ L), e2Pow L (u * m) = 1 := fun m _ => by
      have hd : 2 ^ L ∣ u * m := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hu) m
      rw [e2Pow_congr (show (u * m) % 2 ^ L = 0 % 2 ^ L by simp [Nat.mod_eq_zero_of_dvd hd])]
      unfold e2Pow; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hu, ↓reduceIte]
    set z : ℂ := e2Pow L u
    have hne1 : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      unfold e2Pow at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2L : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hk' : ((u : ℂ) / ((2 ^ L : ℕ) : ℂ)) = (k : ℂ) := mul_left_cancel₀ h2pi (by
        calc (2 * Real.pi * Complex.I) * ((u : ℂ) / ((2 ^ L : ℕ) : ℂ)) = _ := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = _ := by ring)
      have hu_eq : (u : ℂ) = (k : ℂ) * ((2 ^ L : ℕ) : ℂ) := by
        have := congrArg (· * ((2 ^ L : ℕ) : ℂ)) hk'
        simpa [div_mul_cancel₀ _ h2L] using this
      have hre := congrArg Complex.re hu_eq
      simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_im, mul_zero, sub_zero] at hre
      have hZ : (u : ℤ) = k * ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hre
      have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ (u : ℤ) := ⟨k, by linarith⟩
      rw [Int.natCast_dvd_natCast] at hdvd
      exact hu (Nat.mod_eq_zero_of_dvd hdvd)
    have hpow : z ^ 2 ^ L = 1 := by
      dsimp [z]; unfold e2Pow
      have h2L : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [← Complex.exp_nat_mul]
      have harg : ((2 ^ L : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((u : ℂ) / ((2 ^ L : ℕ) : ℂ))) =
          (u : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [h2L]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hsum : (∑ m ∈ Finset.range (2 ^ L), e2Pow L (u * m)) = ∑ m ∈ Finset.range (2 ^ L), z ^ m :=
      Finset.sum_congr rfl fun m _ => by
        dsimp [z]; unfold e2Pow; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsum]
    have hmul : (z - 1) * ∑ m ∈ Finset.range (2 ^ L), z ^ m = z ^ 2 ^ L - 1 := by
      simpa [mul_comm] using geom_sum_mul z (2 ^ L)
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- **LTE 2-Adic Lifting (`3^(2^L)`):** For every `L ≥ 1`, `3^(2^L) = 1 + u * 2^(L + 2)` with `Odd u`. -/
theorem three_pow_two_pow_sub_one_eq (L : ℕ) (hL : 1 ≤ L) :
    ∃ u : ℕ, Odd u ∧ 3 ^ 2 ^ L = 1 + u * 2 ^ (L + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  clear hL
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k' ih =>
      rcases ih with ⟨u, hu, heq⟩
      refine ⟨u + u ^ 2 * 2 ^ (k' + 2), hu.add_even ((even_two.pow_of_ne_zero (by omega)).mul_left _), ?_⟩
      have hp : 2 ^ (k' + 1 + 1) = 2 ^ (k' + 1) * 2 := by rw [pow_succ]
      rw [hp, pow_mul, heq]
      have hp3 : 2 ^ (k' + 1 + 1 + 2) = 2 * 2 ^ (k' + 1 + 2) := by rw [pow_succ']
      have hp4 : 2 ^ (k' + 1 + 2) * 2 ^ (k' + 1 + 2) =
          2 ^ (k' + 2) * (2 * 2 ^ (k' + 1 + 2)) := by
        have h5 : 2 ^ (k' + 1 + 2) = 2 ^ (k' + 2) * 2 := by rw [show k' + 1 + 2 = (k' + 2) + 1 by omega, pow_succ]
        conv_lhs => rw [h5, mul_assoc]
        ring
      rw [hp3]
      calc (1 + u * 2 ^ (k' + 1 + 2)) ^ 2
          = 1 + u * (2 * 2 ^ (k' + 1 + 2)) +
              u ^ 2 * (2 ^ (k' + 1 + 2) * 2 ^ (k' + 1 + 2)) := by ring
        _ = 1 + u * (2 * 2 ^ (k' + 1 + 2)) +
              u ^ 2 * (2 ^ (k' + 2) * (2 * 2 ^ (k' + 1 + 2))) := by rw [hp4]
        _ = 1 + (u + u ^ 2 * 2 ^ (k' + 2)) * (2 * 2 ^ (k' + 1 + 2)) := by ring

lemma three_pow_two_pow_eq_one_zmod (B : ℕ) (hB : 3 ≤ B) :
    (3 : ZMod (2 ^ B)) ^ 2 ^ (B - 2) = 1 := by
  rcases three_pow_two_pow_sub_one_eq (B - 2) (by omega) with ⟨u, _, heq⟩
  rw [show B - 2 + 2 = B by omega] at heq
  have hz : ((3 ^ 2 ^ (B - 2) : ℕ) : ZMod (2 ^ B)) = ((1 + u * 2 ^ B : ℕ) : ZMod (2 ^ B)) :=
    congrArg Nat.cast heq
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hz

lemma three_pow_two_pow_pred_eq_add_half_zmod (B : ℕ) (hB : 3 ≤ B) :
    (3 : ZMod (2 ^ (B + 1))) ^ 2 ^ (B - 2) = 1 + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) := by
  rcases three_pow_two_pow_sub_one_eq (B - 2) (by omega) with ⟨u, hu, heq⟩
  rw [show B - 2 + 2 = B by omega] at heq
  have hcast : (3 : ZMod (2 ^ (B + 1))) ^ 2 ^ (B - 2) =
      1 + ((u : ZMod (2 ^ (B + 1))) * ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) := by
    have hz := congrArg (Nat.cast : ℕ → ZMod (2 ^ (B + 1))) heq
    simpa [Nat.cast_add, Nat.cast_mul] using hz
  have hunit : IsUnit (u : ZMod (2 ^ (B + 1))) :=
    (ZMod.isUnit_iff_coprime u (2 ^ (B + 1))).mpr (coprime_odd_two_pow hu (B + 1))
  rw [hcast, mul_comm (u : ZMod (2 ^ (B + 1))), odd_mul_half_zmod B _ hunit]

lemma orderOf_three_zmod (B : ℕ) (hB : 3 ≤ B) :
    orderOf (3 : ZMod (2 ^ B)) = 2 ^ (B - 2) := by
  have hdvd : orderOf (3 : ZMod (2 ^ B)) ∣ 2 ^ (B - 2) :=
    orderOf_dvd_of_pow_eq_one (three_pow_two_pow_eq_one_zmod B hB)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, _, hord⟩
  by_cases hlt : k < B - 2
  · have hdvd2 : orderOf (3 : ZMod (2 ^ B)) ∣ 2 ^ (B - 3) := by
      rw [hord]; exact pow_dvd_pow 2 (by omega)
    have hp1 : (3 : ZMod (2 ^ B)) ^ 2 ^ (B - 3) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd2
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have hsplit : (3 : ZMod (2 ^ (B' + 1))) ^ 2 ^ (B' + 1 - 3) =
        (3 : ZMod (2 ^ (B' + 1))) ^ 2 ^ (B' - 2) := rfl
    have hne : (3 : ZMod (2 ^ (B' + 1))) ^ 2 ^ (B' - 2) ≠ 1 := by
      by_cases hB3 : 3 ≤ B'
      · rw [three_pow_two_pow_pred_eq_add_half_zmod B' hB3]
        intro h1
        have hzero : ((2 ^ B' : ℕ) : ZMod (2 ^ (B' + 1))) = 0 := by
          have := congrArg (· - 1) h1; simpa using this
        rw [ZMod.natCast_eq_zero_iff] at hzero
        have hlt2 : 2 ^ B' < 2 ^ (B' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        have hle2 := Nat.le_of_dvd (by positivity) hzero
        omega
      · have hB_eq : B' = 2 := by omega
        subst hB_eq; decide
    exact absurd (hsplit.symm.trans hp1) hne
  · rw [hord, show k = B - 2 by omega]

lemma three_pow_injOn_range_two_pow (B : ℕ) (hB : 3 ≤ B) :
    Set.InjOn (fun m : ℕ => (3 : ZMod (2 ^ B)) ^ m) (Finset.range (2 ^ (B - 2))) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
  · exact (this hm₂ hm₁ heq.symm (le_of_not_ge hle)).symm
  have hsub : (3 : ZMod (2 ^ B)) ^ (m₂ - m₁) = 1 := by
    have hmul := congrArg ((3 : ZMod (2 ^ B))⁻¹ ^ m₁ * ·) heq
    have h1 : (3 : ZMod (2 ^ B))⁻¹ ^ m₁ * (3 : ZMod (2 ^ B)) ^ m₁ = 1 := by
      rw [← mul_pow, mul_comm, three_mul_inv_zmod, one_pow]
    have h2 : (3 : ZMod (2 ^ B))⁻¹ ^ m₁ * (3 : ZMod (2 ^ B)) ^ m₂ =
        (3 : ZMod (2 ^ B)) ^ (m₂ - m₁) := by
      have hm : m₂ = m₁ + (m₂ - m₁) := (Nat.add_sub_cancel' hle).symm
      conv_lhs => rw [hm, pow_add, ← mul_assoc]
      rw [h1, one_mul]
    rw [h1, h2] at hmul; exact hmul.symm
  have hdvd : 2 ^ (B - 2) ∣ (m₂ - m₁) := by
    rw [← orderOf_three_zmod B hB]; exact orderOf_dvd_of_pow_eq_one hsub
  have h0 : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

private lemma three_pow_mod8_ne_neg_three_pow (B : ℕ) (hB : 3 ≤ B) (m₁ m₂ : ℕ) :
    (3 : ZMod (2 ^ B)) ^ m₁ ≠ -((3 : ZMod (2 ^ B)) ^ m₂) := by
  intro heq
  have hsum : ((3 ^ m₁ + 3 ^ m₂ : ℕ) : ZMod (2 ^ B)) = 0 := by
    push_cast; rw [heq, neg_add_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hsum
  have hd8 : 8 ∣ 3 ^ m₁ + 3 ^ m₂ := (show (8 : ℕ) ∣ 2 ^ B from by
    simpa using (pow_dvd_pow 2 hB : 2 ^ 3 ∣ 2 ^ B)).trans hsum
  have hm8 : ∀ m : ℕ, (3 ^ m) % 8 = 1 ∨ (3 ^ m) % 8 = 3 := fun m => by
    induction m with
    | zero => left; decide
    | succ m' ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with h | h <;> rw [h] <;> [right; left] <;> decide
  rcases hm8 m₁ with h1 | h1 <;> rcases hm8 m₂ with h2 | h2 <;>
    have hrem := Nat.dvd_iff_mod_eq_zero.mp hd8 <;> rw [Nat.add_mod, h1, h2] at hrem <;> revert hrem <;> decide

/-- **Odd-Shell `(± 3^m)` Bijection:** For every `B ≥ 3`, `(b, m) ↦ (±1) * 3^m` maps `Bool × Fin (2^(B-2))`
bijectively onto the `2^(B-1)` odd residues of `ZMod (2^B)`. -/
theorem odd_shell_pm_three_pow_bij (B : ℕ) (hB : 3 ≤ B) (f : ZMod (2 ^ B) → ℝ) :
    (∑ u ∈ Finset.range (2 ^ (B - 1)), f ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) =
      ∑ m ∈ Finset.range (2 ^ (B - 2)),
        (f ((3 : ZMod (2 ^ B)) ^ m) + f (-((3 : ZMod (2 ^ B)) ^ m))) := by
  let S_lhs : Finset (ZMod (2 ^ B)) :=
    (Finset.range (2 ^ (B - 1))).image (fun u : ℕ => ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))
  let S_rhs : Finset (ZMod (2 ^ B)) :=
    (Finset.range (2 ^ (B - 2))).image (fun m : ℕ => (3 : ZMod (2 ^ B)) ^ m) ∪
      (Finset.range (2 ^ (B - 2))).image (fun m : ℕ => -((3 : ZMod (2 ^ B)) ^ m))
  have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2B1 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
    have : B - 1 = (B - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hinj_lhs : Set.InjOn (fun u : ℕ => ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))
      (Finset.range (2 ^ (B - 1))) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hu₁ hu₂
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hpos_inj := three_pow_injOn_range_two_pow B hB
  have hneg_inj : Set.InjOn (fun m : ℕ => -((3 : ZMod (2 ^ B)) ^ m))
      (Finset.range (2 ^ (B - 2))) := fun m₁ hm₁ m₂ hm₂ heq => hpos_inj hm₁ hm₂ (neg_inj.mp heq)
  have hdisj : Disjoint
      ((Finset.range (2 ^ (B - 2))).image (fun m : ℕ => (3 : ZMod (2 ^ B)) ^ m))
      ((Finset.range (2 ^ (B - 2))).image (fun m : ℕ => -((3 : ZMod (2 ^ B)) ^ m))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨m₂, _, hm2⟩
    exact three_pow_mod8_ne_neg_three_pow B hB m₁ m₂ hm2.symm
  have hsub : S_rhs ⊆ S_lhs := by
    intro x hx
    have hodd_pow : ∀ m : ℕ, (((3 : ZMod (2 ^ B)) ^ m).val) % 2 = 1 := fun m => by
      have hpc : (3 : ZMod (2 ^ B)) ^ m = ((3 ^ m : ℕ) : ZMod (2 ^ B)) := by push_cast; rfl
      rw [hpc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
      exact Nat.odd_iff.mp (Odd.pow (by decide))
    have hodd_x : x.val % 2 = 1 := by
      rcases Finset.mem_union.mp hx with hpos | hneg
      · rcases Finset.mem_image.mp hpos with ⟨m, _, rfl⟩; exact hodd_pow m
      · rcases Finset.mem_image.mp hneg with ⟨m, _, rfl⟩
        have hnz : (3 : ZMod (2 ^ B)) ^ m ≠ 0 := fun h0 => by
          have hv := congrArg ZMod.val h0; rw [ZMod.val_zero] at hv; have := hodd_pow m; omega
        rw [ZMod.neg_val]; simp [hnz]
        have hlt := ZMod.val_lt ((3 : ZMod (2 ^ B)) ^ m)
        have h2e : 2 ^ B % 2 = 0 := by rw [h2B, Nat.mul_mod_right]
        have := hodd_pow m; omega
    refine Finset.mem_image.mpr ⟨x.val / 2, Finset.mem_range.mpr (by have := ZMod.val_lt x; omega), ?_⟩
    rw [show 2 * (x.val / 2) + 1 = x.val by omega, ZMod.natCast_zmod_val]
  have hset_eq : S_rhs = S_lhs := Finset.eq_of_subset_of_card_le hsub (by
    dsimp [S_rhs, S_lhs]
    rw [Finset.card_image_of_injOn hinj_lhs, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hpos_inj, Finset.card_image_of_injOn hneg_inj,
      Finset.card_range, Finset.card_range, h2B1]
    omega)
  have hsum_lhs : (∑ u ∈ Finset.range (2 ^ (B - 1)), f ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) =
      ∑ x ∈ S_lhs, f x :=
    (Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hinj_lhs hu₁ hu₂ h)).symm
  have hsum_rhs : (∑ x ∈ S_rhs, f x) = ∑ m ∈ Finset.range (2 ^ (B - 2)),
      (f ((3 : ZMod (2 ^ B)) ^ m) + f (-((3 : ZMod (2 ^ B)) ^ m))) := by
    dsimp [S_rhs]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h => hpos_inj hm₁ hm₂ h),
      Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h => hneg_inj hm₁ hm₂ h), Finset.sum_add_distrib]
  rw [hsum_lhs, ← hset_eq, hsum_rhs]

/-- **Exact Additive-Multiplicative Coset Equivalence (LTE):** For every `B ≥ 3`, `1 ≤ L`,
`L + 2 ≤ B`, and odd `r`, summing any function over the multiplicative coset `r * 3^(t * 2^L)`
(`t < 2^(B - L - 2)`) equals summing over the additive coset `r + j * 2^(L + 2)`. -/
theorem mult_coset_eq_add_coset_zmod (B L r : ℕ) (hL : 1 ≤ L) (hLB : L + 2 ≤ B)
    (hr : Odd r) (f : ZMod (2 ^ B) → ℝ) :
    (∑ t ∈ Finset.range (2 ^ (B - L - 2)),
        f ((r : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ (t * 2 ^ L))) =
      ∑ j ∈ Finset.range (2 ^ (B - L - 2)),
        f ((r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B))) := by
  have hB : 3 ≤ B := by omega
  let D : ℕ := B - L - 2
  have hpow_B : 2 ^ D * 2 ^ (L + 2) = 2 ^ B := by rw [← pow_add]; congr 1; omega
  have hpow_B2 : 2 ^ D * 2 ^ L = 2 ^ (B - 2) := by rw [← pow_add]; congr 1; omega
  have hunit_r : IsUnit (r : ZMod (2 ^ B)) :=
    (ZMod.isUnit_iff_coprime r (2 ^ B)).mpr (coprime_odd_two_pow hr B)
  let S_m : Finset (ZMod (2 ^ B)) :=
    (Finset.range (2 ^ D)).image (fun t : ℕ => (r : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ (t * 2 ^ L))
  let S_a : Finset (ZMod (2 ^ B)) :=
    (Finset.range (2 ^ D)).image
      (fun j : ℕ => (r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)))
  have hinj_m : Set.InjOn (fun t : ℕ => (r : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ (t * 2 ^ L))
      (Finset.range (2 ^ D)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
    have hm := three_pow_injOn_range_two_pow B hB
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        calc t₁ * 2 ^ L < 2 ^ D * 2 ^ L := Nat.mul_lt_mul_of_pos_right ht₁ (by positivity)
          _ = 2 ^ (B - 2) := hpow_B2)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        calc t₂ * 2 ^ L < 2 ^ D * 2 ^ L := Nat.mul_lt_mul_of_pos_right ht₂ (by positivity)
          _ = 2 ^ (B - 2) := hpow_B2)))
      (hunit_r.mul_left_cancel heq)
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hm
  have hinj_a : Set.InjOn (fun j : ℕ => (r : ZMod (2 ^ B)) +
      (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B))) (Finset.range (2 ^ D)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ heq.symm (le_of_not_ge hle)).symm
    have hdiff : (((j₂ - j₁) * 2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)) = 0 := by
      have hc := add_left_cancel heq.symm
      push_cast; rw [Nat.cast_sub hle, sub_mul]
      exact sub_eq_zero.mpr (by simpa [Nat.cast_pow] using hc)
    rw [ZMod.natCast_eq_zero_iff, ← hpow_B] at hdiff
    have h0 : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt
      (Nat.dvd_of_mul_dvd_mul_right (by positivity) hdiff) (by omega)
    omega
  rcases three_pow_two_pow_sub_one_eq L hL with ⟨u, _, hu_eq⟩
  have hcongr_pow : ∀ t : ℕ, ∃ s : ℕ, 3 ^ (t * 2 ^ L) = 1 + s * 2 ^ (L + 2) := fun t => by
    rw [show 3 ^ (t * 2 ^ L) = (3 ^ 2 ^ L) ^ t by rw [mul_comm, pow_mul], hu_eq]
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t' iht =>
        rcases iht with ⟨s', hs'⟩
        rw [pow_succ, hs']
        exact ⟨s' + u + s' * u * 2 ^ (L + 2), by ring⟩
  have hsub : S_m ⊆ S_a := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    rcases hcongr_pow t with ⟨s, hs⟩
    let j : ℕ := (r * s) % 2 ^ D
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    have hcast_eq : (r : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ (t * 2 ^ L) =
        (r : ZMod (2 ^ B)) + ((r * s : ℕ) : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)) := by
      have hz := congrArg (Nat.cast : ℕ → ZMod (2 ^ B)) (show r * 3 ^ (t * 2 ^ L) = r + (r * s) * 2 ^ (L + 2) by rw [hs]; ring)
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz
    have hj_eq : (((r * s) * 2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)) = ((j * 2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)) := by
      have hdiv : (r * s) = (r * s / 2 ^ D) * 2 ^ D + j := (Nat.div_add_mod' (r * s) (2 ^ D)).symm
      have hstep : (r * s) * 2 ^ (L + 2) = (r * s / 2 ^ D) * 2 ^ B + j * 2 ^ (L + 2) := by
        conv_lhs => rw [hdiv, add_mul, mul_assoc, hpow_B]
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod (2 ^ B)) hstep
    rw [hcast_eq]; simpa [Nat.cast_mul] using congrArg ((r : ZMod (2 ^ B)) + ·) hj_eq.symm
  have hset_eq : S_m = S_a := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj_m, Finset.card_image_of_injOn hinj_a])
  have hL := (Finset.sum_image (f := f) (fun t₁ ht₁ t₂ ht₂ h => hinj_m ht₁ ht₂ h)).symm
  have hR := (Finset.sum_image (f := f) (fun j₁ hj₁ j₂ hj₂ h => hinj_a hj₁ hj₂ h)).symm
  change ∑ t ∈ Finset.range (2 ^ D), _ = ∑ x ∈ S_m, f x at hL
  change ∑ j ∈ Finset.range (2 ^ D), _ = ∑ x ∈ S_a, f x at hR
  rw [hL, hset_eq, ← hR]

/-! ## 2. Negation Symmetry, Coset Markov Operator, & Mellin Eigenvalue -/

lemma addCharB_neg_zmod (B : ℕ) (x : ZMod (2 ^ B)) :
    addCharB B (-x) = starRingEnd ℂ (addCharB B x) := by
  have hmul : addCharB B (-x) * addCharB B x = 1 := by
    rw [← addCharB_add, neg_add_cancel, addCharB_zero]
  have hconj : starRingEnd ℂ (addCharB B x) * addCharB B x = 1 := by
    rw [Complex.conj_mul', norm_addCharB B x]; norm_num
  have hne : addCharB B x ≠ 0 := fun h0 => by
    have hn := norm_addCharB B x; rw [h0, norm_zero] at hn; norm_num at hn
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

theorem muTwoAdic_neg_norm (p : ℝ) (B : ℕ) (r : ZMod (2 ^ B)) :
    ‖muTwoAdic p B (-r)‖ = ‖muTwoAdic p B r‖ := by
  have hconj : muTwoAdic p B (-r) = starRingEnd ℂ (muTwoAdic p B r) := by
    unfold muTwoAdic
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, Complex.conj_ofReal, show (-r) * zPreimage B w = -(r * zPreimage B w) by ring,
      addCharB_neg_zmod]
  rw [hconj, Complex.norm_conj]

/-- Multiplicative coset-summed `L^2` energy `Q_{B, L}(a)` over `m = a + t * 2^L` (`0 ≤ t < 2^(B-2-L)`). -/
def cosetEnergyQ (p : ℝ) (B L a : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (2 ^ (B - 2 - L)),
    ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L))‖ ^ 2

/-- Even Dirichlet-character moment `E_B(u / 2^L) = ∑_{m < 2^(B-2)} |μ_B(3^m)|^2 e(u m / 2^L)`. -/
def dirichletEnergyE (p : ℝ) (B L u : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (2 ^ (B - 2)),
    (‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 : ℂ) * e2Pow L (u * m)

/-- Exact Mellin transfer eigenvalue `Λ(z) = 2*(1 - p)^2 + 2*p^2 * z` at `z = e(u / 2^L)`. -/
def mellinLambda (p : ℝ) (L u : ℕ) : ℂ :=
  ((2 * (1 - p) ^ 2 : ℝ) : ℂ) + ((2 * p ^ 2 : ℝ) : ℂ) * e2Pow L u

lemma castHom_three_pow (B m : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
      ((3 : ZMod (2 ^ (B + 1))) ^ m) = (3 : ZMod (2 ^ B)) ^ m := by
  rw [map_pow, map_ofNat]

lemma inv_three_mul_three_pow_succ (B m : ℕ) :
    (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ (m + 1) = (3 : ZMod (2 ^ B)) ^ m := by
  rw [pow_succ', ← mul_assoc, mul_comm (3 : ZMod (2 ^ B))⁻¹, three_mul_inv_zmod, one_mul]

lemma range_split_half_c (N : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range (2 * N), f m) = ∑ m ∈ Finset.range N, (f m + f (m + N)) := by
  have h2 : 2 * N = N + N := by ring
  rw [h2, Finset.sum_range_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun m _ => by rw [add_comm])

private lemma sum_shift_succ_mod_c (N : ℕ) (hN : 0 < N) (g : ℕ → ℂ) (hg0 : g N = g 0) :
    (∑ m ∈ Finset.range N, g (m + 1)) = ∑ m ∈ Finset.range N, g m := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hg0]

lemma twin_three_pow_half (B m : ℕ) (hB : 3 ≤ B) :
    (3 : ZMod (2 ^ (B + 1))) ^ (m + 2 ^ (B - 2)) =
      (3 : ZMod (2 ^ (B + 1))) ^ m + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) := by
  have hpred := three_pow_two_pow_pred_eq_add_half_zmod B hB
  rw [pow_add (3 : ZMod (2 ^ (B + 1))) m (2 ^ (B - 2)), hpred, mul_add, mul_one]
  have hunit' : IsUnit ((3 : ZMod (2 ^ (B + 1))) ^ m) :=
    IsUnit.pow m ⟨⟨3, (3 : ZMod (2 ^ (B + 1)))⁻¹, three_mul_inv_zmod _,
      by rw [mul_comm]; exact three_mul_inv_zmod _⟩, rfl⟩
  rw [mul_comm ((3 : ZMod (2 ^ (B + 1))) ^ m) _, odd_mul_half_zmod B _ hunit']

lemma dirichlet_twin_step_gen (c0 c1 : ℝ) (L u N : ℕ) (_hdvd : 2 ^ L ∣ N) (hN : 0 < N)
    (F₁ A B_sh : ℕ → ℝ) (ep : ℕ → ℂ)
    (hep_shift : ∀ m : ℕ, ep (m + N) = ep m)
    (hep_succ : ∀ m : ℕ, ep (m + 1) = e2Pow L u * ep m)
    (hep_N : ep N = ep 0)
    (hpar : ∀ m ∈ Finset.range N, F₁ m + F₁ (m + N) = c0 * A m + c1 * B_sh m)
    (hshift : ∀ m ∈ Finset.range N, B_sh (m + 1) = A m)
    (hper : B_sh N = B_sh 0) :
    (∑ m ∈ Finset.range (2 * N), (F₁ m : ℂ) * ep m) =
      ((c0 : ℂ) + (c1 : ℂ) * e2Pow L u) * ∑ m ∈ Finset.range N, (A m : ℂ) * ep m := by
  rw [range_split_half_c]
  have hterm : ∀ m ∈ Finset.range N,
      (F₁ m : ℂ) * ep m + (F₁ (m + N) : ℂ) * ep (m + N) =
        (c0 : ℂ) * (A m : ℂ) * ep m + (c1 : ℂ) * (B_sh m : ℂ) * ep m := fun m hm => by
    have hp : ((F₁ m : ℂ) + (F₁ (m + N) : ℂ)) =
        (c0 : ℂ) * (A m : ℂ) + (c1 : ℂ) * (B_sh m : ℂ) := by
      exact_mod_cast hpar m hm
    rw [hep_shift m, ← add_mul, hp]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hfst : (∑ m ∈ Finset.range N, (c0 : ℂ) * (A m : ℂ) * ep m) =
      (c0 : ℂ) * ∑ m ∈ Finset.range N, (A m : ℂ) * ep m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hsnd_shift : (∑ m ∈ Finset.range N, (B_sh m : ℂ) * ep m) =
      e2Pow L u * ∑ m ∈ Finset.range N, (A m : ℂ) * ep m := by
    have hstep : ∀ m ∈ Finset.range N,
        e2Pow L u * ((A m : ℂ) * ep m) = (B_sh (m + 1) : ℂ) * ep (m + 1) := fun m hm => by
      rw [hshift m hm, hep_succ m]; ring
    have h0 : (B_sh N : ℂ) * ep N = (B_sh 0 : ℂ) * ep 0 := by rw [hper, hep_N]
    rw [Finset.mul_sum, Finset.sum_congr rfl hstep,
      sum_shift_succ_mod_c N hN (fun m => (B_sh m : ℂ) * ep m) h0]
  have hsnd : (∑ m ∈ Finset.range N, (c1 : ℂ) * (B_sh m : ℂ) * ep m) =
      (c1 : ℂ) * e2Pow L u * ∑ m ∈ Finset.range N, (A m : ℂ) * ep m := by
    calc (∑ m ∈ Finset.range N, (c1 : ℂ) * (B_sh m : ℂ) * ep m)
        = (c1 : ℂ) * ∑ m ∈ Finset.range N, (B_sh m : ℂ) * ep m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [hsnd_shift]; ring
  rw [hfst, hsnd]; ring

theorem dirichletEnergyE_succ (p : ℝ) (B L u : ℕ) (hB : 3 ≤ B) (hLB : L + 2 ≤ B) :
    dirichletEnergyE p (B + 1) L u = mellinLambda p L u * dirichletEnergyE p B L u := by
  unfold dirichletEnergyE
  have hB1 : B + 1 - 2 = B - 2 + 1 := by omega
  have hpow : 2 ^ (B + 1 - 2) = 2 * 2 ^ (B - 2) := by rw [hB1, pow_succ']
  have hdvd : 2 ^ L ∣ 2 ^ (B - 2) := pow_dvd_pow 2 (by omega)
  simp_rw [← Complex.ofReal_pow] at *
  rw [hpow]
  have hgen := dirichlet_twin_step_gen (2 * (1 - p) ^ 2) (2 * p ^ 2) L u (2 ^ (B - 2)) hdvd (by positivity)
    (fun m => ‖muTwoAdic p (B + 1) ((3 : ZMod (2 ^ (B + 1))) ^ m)‖ ^ 2)
    (fun m => ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2)
    (fun m => ‖muTwoAdic p B ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ m)‖ ^ 2)
    (fun m => e2Pow L (u * m))
    (fun m => e2Pow_congr (by
      rw [mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u), add_zero,
        Nat.mod_mod]))
    (fun m => by rw [show u * (m + 1) = u + u * m by ring, e2Pow_add])
    (e2Pow_congr (by rw [mul_zero, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u)))
    (fun m _ => by
      have hpar := muTwoAdic_twin_parallelogram p B ((3 : ZMod (2 ^ (B + 1))) ^ m)
      have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1))) ^ m) = (3 : ZMod (2 ^ B)) ^ m := castHom_three_pow B m
      have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (3 : ZMod (2 ^ (B + 1))) ^ m) =
          (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ m := by
        rw [map_mul, castHom_three_inv, castHom_three_pow]
      rw [twin_three_pow_half B m hB, hpar, hc1, hc2])
    (fun m _ => by rw [inv_three_mul_three_pow_succ])
    (by rw [three_pow_two_pow_eq_one_zmod B hB, pow_zero])
  simpa [mellinLambda] using hgen

/-- **Exact Dirichlet-Character Mellin Eigenvalue Theorem:** For all `B ≥ L + 2` and `1 ≤ L`,
`E_B(u / 2^L) = Λ(e(u / 2^L))^(B - L - 2) * E_{L+2}(u / 2^L)`. -/
theorem dirichletEnergyE_eq_lambda_pow_mul (p : ℝ) (B L u : ℕ) (hL : 1 ≤ L) (hLB : L + 2 ≤ B) :
    dirichletEnergyE p B L u =
      mellinLambda p L u ^ (B - L - 2) * dirichletEnergyE p (L + 2) L u := by
  obtain ⟨k, hk⟩ : ∃ k, B = (L + 2) + k := ⟨B - (L + 2), by omega⟩
  subst hk
  clear hLB
  rw [show L + 2 + k - L - 2 = k by omega]
  induction k with
  | zero => simp
  | succ k' ih =>
      have hB3 : 3 ≤ L + 2 + k' := by omega
      have hLB' : L + 2 ≤ L + 2 + k' := by omega
      rw [show L + 2 + (k' + 1) = (L + 2 + k') + 1 by omega,
        dirichletEnergyE_succ p (L + 2 + k') L u hB3 hLB', ih, pow_succ']
      ring

private lemma sum_range_mul_swap_c (A K : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range (A * K), f m) =
      ∑ a ∈ Finset.range A, ∑ t ∈ Finset.range K, f (a + t * A) := by
  induction K with
  | zero => simp
  | succ K' ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by rw [mul_comm A K', add_comm (K' * A) a]

private lemma sum_coset_split_opaque (L _u K : ℕ) (F : ℕ → ℝ) (ep : ℕ → ℂ)
    (hep : ∀ a t : ℕ, ep (a + t * 2 ^ L) = ep a) :
    (∑ m ∈ Finset.range (2 ^ L * K), (F m : ℂ) * ep m) =
      ∑ a ∈ Finset.range (2 ^ L), ((∑ t ∈ Finset.range K, F (a + t * 2 ^ L) : ℝ) : ℂ) * ep a := by
  rw [sum_range_mul_swap_c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by rw [hep a t]

theorem dirichletEnergyE_eq_sum_cosetEnergyQ (p : ℝ) (B L u : ℕ) (hLB : L + 2 ≤ B) :
    dirichletEnergyE p B L u =
      ∑ a ∈ Finset.range (2 ^ L), (cosetEnergyQ p B L a : ℂ) * e2Pow L (u * a) := by
  unfold dirichletEnergyE cosetEnergyQ
  have hpow : 2 ^ (B - 2) = 2 ^ L * 2 ^ (B - 2 - L) := by rw [← pow_add]; congr 1; omega
  have hmain := sum_coset_split_opaque L u (2 ^ (B - 2 - L))
    (fun m => ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2)
    (fun m => e2Pow L (u * m))
    (fun a t => e2Pow_congr (by
      rw [show u * (a + t * 2 ^ L) = u * a + (u * t) * 2 ^ L by ring, Nat.add_mod,
        Nat.mul_mod_left, add_zero, Nat.mod_mod]))
  rw [← hpow] at hmain
  simpa only [Complex.ofReal_pow] using hmain

private lemma coset_q_step_opaque (p : ℝ) (N : ℕ) (F₁ A B_sh : ℕ → ℝ)
    (hpar : ∀ t ∈ Finset.range N, F₁ t + F₁ (t + N) = 2 * (1 - p) ^ 2 * A t + 2 * p ^ 2 * B_sh t) :
    (∑ t ∈ Finset.range (2 * N), F₁ t) =
      2 * (1 - p) ^ 2 * ∑ t ∈ Finset.range N, A t + 2 * p ^ 2 * ∑ t ∈ Finset.range N, B_sh t := by
  rw [show 2 * N = N + N by ring, Finset.sum_range_add]
  have hcomm : (∑ t ∈ Finset.range N, F₁ (N + t)) = ∑ t ∈ Finset.range N, F₁ (t + N) :=
    Finset.sum_congr rfl fun t _ => by rw [add_comm]
  rw [hcomm, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpar, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

theorem cosetEnergyQ_succ (p : ℝ) (B L a : ℕ) (hB : 3 ≤ B) (_hL : 1 ≤ L) (hLB : L + 2 ≤ B) :
    cosetEnergyQ p (B + 1) L a =
      2 * (1 - p) ^ 2 * cosetEnergyQ p B L a +
        2 * p ^ 2 * cosetEnergyQ p B L ((a + 2 ^ L - 1) % 2 ^ L) := by
  unfold cosetEnergyQ
  have hexp : B + 1 - 2 - L = (B - 2 - L) + 1 := by omega
  have hpow : 2 ^ (B + 1 - 2 - L) = 2 * 2 ^ (B - 2 - L) := by rw [hexp, pow_succ']
  have hpow_B2 : 2 ^ (B - 2 - L) * 2 ^ L = 2 ^ (B - 2) := by rw [← pow_add]; congr 1; omega
  have hstep := coset_q_step_opaque p (2 ^ (B - 2 - L))
    (fun t => ‖muTwoAdic p (B + 1) ((3 : ZMod (2 ^ (B + 1))) ^ (a + t * 2 ^ L))‖ ^ 2)
    (fun t => ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L))‖ ^ 2)
    (fun t => ‖muTwoAdic p B ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L))‖ ^ 2)
    (fun t _ => by
      have ha_eq : a + (t + 2 ^ (B - 2 - L)) * 2 ^ L = (a + t * 2 ^ L) + 2 ^ (B - 2) := by
        rw [add_mul, hpow_B2]; ring
      have hpar := muTwoAdic_twin_parallelogram p B ((3 : ZMod (2 ^ (B + 1))) ^ (a + t * 2 ^ L))
      have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1))) ^ (a + t * 2 ^ L)) =
          (3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L) := castHom_three_pow B _
      have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (3 : ZMod (2 ^ (B + 1))) ^ (a + t * 2 ^ L)) =
          (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L) := by
        rw [map_mul, castHom_three_inv, castHom_three_pow]
      rw [ha_eq, twin_three_pow_half B (a + t * 2 ^ L) hB, hpar, hc1, hc2])
  rw [← hpow] at hstep
  have hrot : (∑ t ∈ Finset.range (2 ^ (B - 2 - L)),
      ‖muTwoAdic p B ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ (a + t * 2 ^ L))‖ ^ 2) =
      ∑ t ∈ Finset.range (2 ^ (B - 2 - L)),
        ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ ((a + 2 ^ L - 1) % 2 ^ L + t * 2 ^ L))‖ ^ 2 := by
    let D : ℕ := 2 ^ (B - 2 - L)
    let c : ℕ := (a / 2 ^ L) + (if a % 2 ^ L = 0 then D - 1 else 0)
    refine Finset.sum_bij (fun t _ => (t + c) % D)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_range] at ht₁ ht₂
      have hm : (((t₁ + c) % D : ℕ) : ZMod D) = (((t₂ + c) % D : ℕ) : ZMod D) :=
        congrArg Nat.cast heq
      simp only [ZMod.natCast_mod, Nat.cast_add] at hm
      have hv := congrArg ZMod.val (add_right_cancel hm)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hv
      exact hv
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨((D - c % D) + s) % D, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      have hm : ((((D - c % D + s) % D + c : ℕ) : ZMod D) = (s : ZMod D)) := by
        have hdc : c / D * D + c % D = c := Nat.div_add_mod' c D
        have hlt : c % D < D := Nat.mod_lt _ (by positivity)
        have hc0 : (D - c % D) + c = (1 + c / D) * D := by
          calc (D - c % D) + c = (D - c % D) + (c / D * D + c % D) := congrArg ((D - c % D) + ·) hdc.symm
            _ = D + c / D * D := by omega
            _ = (1 + c / D) * D := by ring
        have hz : ((D - c % D + c : ℕ) : ZMod D) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr ⟨1 + c / D, by rw [hc0, mul_comm]⟩
        simp only [Nat.cast_add, ZMod.natCast_mod] at hz ⊢
        calc (((D - c % D : ℕ) : ZMod D) + (s : ZMod D)) + (c : ZMod D)
            = (((D - c % D : ℕ) : ZMod D) + (c : ZMod D)) + (s : ZMod D) := by ring
          _ = (s : ZMod D) := by rw [hz, zero_add]
      have hv := congrArg ZMod.val hm
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs] at hv
      exact hv
    · intro t _
      refine congrArg (fun x : ZMod (2 ^ B) => ‖muTwoAdic p B x‖ ^ 2) ?_
      refine zmod_inv_three_mul_left_cancel ?_
      rw [← mul_assoc, three_mul_inv_zmod, one_mul, ← pow_succ']
      have hpow_period : ∀ k n : ℕ, (3 : ZMod (2 ^ B)) ^ (n + k * 2 ^ (B - 2)) =
          (3 : ZMod (2 ^ B)) ^ n := fun k n => by
        rw [pow_add, mul_comm k (2 ^ (B - 2)), pow_mul, three_pow_two_pow_eq_one_zmod B hB,
          one_pow, mul_one]
      have hpos_L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have ha_mod : (a / 2 ^ L) * 2 ^ L + a % 2 ^ L = a := Nat.div_add_mod' a (2 ^ L)
      have hD_pow : D * 2 ^ L = 2 ^ (B - 2) := hpow_B2
      let q : ℕ := (t + c) / D
      have hq : ((t + c) % D) * 2 ^ L + q * 2 ^ (B - 2) = (t + c) * 2 ^ L := by
        have hdiv : q * D + (t + c) % D = t + c := Nat.div_add_mod' (t + c) D
        calc ((t + c) % D) * 2 ^ L + q * 2 ^ (B - 2)
            = ((t + c) % D + q * D) * 2 ^ L := by rw [← hD_pow, ← mul_assoc, add_mul]
          _ = (t + c) * 2 ^ L := congrArg (· * 2 ^ L) (by omega)
      have hexp_lhs : (a + 2 ^ L - 1) % 2 ^ L + ((t + c) % D) * 2 ^ L + 1 + q * 2 ^ (B - 2) =
          a + t * 2 ^ L + (if a % 2 ^ L = 0 then 2 ^ (B - 2) else 0) := by
        by_cases ha0 : a % 2 ^ L = 0
        · have hposD : 1 ≤ D := Nat.one_le_two_pow
          have ha_div : a = (a / 2 ^ L) * 2 ^ L := by omega
          have hrem1 : (a + 2 ^ L - 1) % 2 ^ L = 2 ^ L - 1 := by
            rw [show a + 2 ^ L - 1 = (a / 2 ^ L) * 2 ^ L + (2 ^ L - 1) by omega,
              Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          have hc_eq : c * 2 ^ L = a + (D - 1) * 2 ^ L := by
            dsimp [c]; simp [ha0, add_mul, ← ha_div]
          have hDm1 : (D - 1) * 2 ^ L + 2 ^ L = 2 ^ (B - 2) := by
            calc (D - 1) * 2 ^ L + 2 ^ L = ((D - 1) + 1) * 2 ^ L := by ring
              _ = D * 2 ^ L := by rw [Nat.sub_add_cancel hposD]
              _ = 2 ^ (B - 2) := hD_pow
          have hc_full : c * 2 ^ L + 2 ^ L = a + 2 ^ (B - 2) := by linarith [hc_eq, hDm1]
          rw [hrem1]
          simp only [ha0, ↓reduceIte]
          calc (2 ^ L - 1) + ((t + c) % D) * 2 ^ L + 1 + q * 2 ^ (B - 2)
              = (((t + c) % D) * 2 ^ L + q * 2 ^ (B - 2)) + 2 ^ L := by omega
            _ = (t + c) * 2 ^ L + 2 ^ L := by rw [hq]
            _ = t * 2 ^ L + (c * 2 ^ L + 2 ^ L) := by ring
            _ = a + t * 2 ^ L + 2 ^ (B - 2) := by rw [hc_full]; ring
        · have hpos_rem : 1 ≤ a % 2 ^ L := Nat.pos_of_ne_zero ha0
          have hrem1 : (a + 2 ^ L - 1) % 2 ^ L = a % 2 ^ L - 1 := by
            have hsum_rem : a + 2 ^ L - 1 = (a / 2 ^ L + 1) * 2 ^ L + (a % 2 ^ L - 1) := by
              rw [add_mul, one_mul]; omega
            rw [hsum_rem, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]
          have hc_eq : c * 2 ^ L = (a / 2 ^ L) * 2 ^ L := by dsimp [c]; simp [ha0]
          rw [hrem1]
          simp only [ha0, ↓reduceIte, add_zero]
          calc (a % 2 ^ L - 1) + ((t + c) % D) * 2 ^ L + 1 + q * 2 ^ (B - 2)
              = (((t + c) % D) * 2 ^ L + q * 2 ^ (B - 2)) + a % 2 ^ L := by omega
            _ = t * 2 ^ L + (c * 2 ^ L + a % 2 ^ L) := by rw [hq]; ring
            _ = a + t * 2 ^ L := by rw [hc_eq, ha_mod]; ring
      conv_rhs => rw [← hpow_period q _, hexp_lhs]
      by_cases ha0 : a % 2 ^ L = 0
      · simp only [ha0, ↓reduceIte]; simpa using (hpow_period 1 (a + t * 2 ^ L)).symm
      · simp [ha0]
  rw [hrot] at hstep
  exact hstep

end

end CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/- APAF Bioinformatics | MultiplicativeCosetAndMellinEigenvalueBase.lean | Approved | 2026-12-19 -/
