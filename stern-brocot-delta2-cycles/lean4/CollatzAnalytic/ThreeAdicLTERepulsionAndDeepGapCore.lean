/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore
import CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore

/-!
# Deep `+ (n + 5)` Inter-Block Gap, Dual `3`-Adic LTE Cross-Slice Repulsion, & Equal-Cofactor `corridorQ` Cap

Formalises three Diophantine and `3`-adic exclusion theorems for Bridge 1:

1. **`same_slice_deep_stubborn_interblock_gap`:**
   On any fixed slice `r`, two distinct `q`-line `1 / 160` states with `3^n ∣ s₁` and `3^n ∣ s₂`
   (`a₁ ≤ a₂`) are separated by `a₁ + n + 5 ≤ a₂` (`a₁ + 21 ≤ a₂` on `IsDeepStubborn16`).
2. **`three_pow_dvd_two_pow_pm_one_le_three_mul` & `cross_slice_shared_q_abs_single_postlog_lock`:**
   Elementary `3`-adic Lifting-the-Exponent (`3^A ∣ 2^k ± 1 → 3^A ≤ 3 * k` for `k ≥ 1`) proving
   that any shared-`|q₀|` (`q₀ ≠ 0`) resonance across two slices `r₁ < r₂` satisfies
   `3 ^ min (a₁ + 1 + v₁) (a₂ + 1 + v₂) ≤ 9 * (r₂ - r₁) * q₀.natAbs`, ruling out multiple
   cushioned hits once `9 * L * q₀.natAbs ≤ 2 ^ (3 * r₁ + 8)` (`DE-0102` cross-slice extinction).
3. **`equal_cofactor_corridorQ_polylog_cap_unconditional`:**
   Unconditional `TwoLogWuPadeKappa9` upper bound capping `corridorQ` polynomially in `(ξ_nat, L)`
   whenever `|m_s| = |m_q|`.
-/

namespace CollatzAnalytic.ThreeAdicLTERepulsionAndDeepGapCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore
open CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore

private instance instNeZeroTwoPowTALT (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. General `+ (n + 5)` Deep Stubborn Inter-Block Gap (`+ 21` for `IsDeepStubborn16`) -/

private lemma deep_gap_srem_dvd {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * r) ∣
      srem (L - 3 * r) (proj3Residue L ξ r a₁) -
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - 3 * r))).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod, srem_cast_zmod,
    proj3Residue_cast_mul_three_pow ha ξ, sub_self]

/-- **General Deep Stubborn Inter-Block Gap:**
Inside the `1 / 160` box on slice `r`, distinct `q`-lines (`s₁ ≠ 3^(a₂ - a₁) * s₂`) divisible by
`3^n` (`3^n ∣ s₁` and `3^n ∣ s₂`) are separated by `a₁ + n + 5 ≤ a₂`. -/
theorem same_slice_deep_stubborn_interblock_gap {L r a₁ a₂ n : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L))
    (h1 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h2 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hdiff : srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
      (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂))
    (hdvd1 : (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁))
    (hdvd2 : (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a₂)) :
    a₁ + n + 5 ≤ a₂ := by
  let M := L - 3 * r
  let s₁ := srem M (proj3Residue L ξ r a₁)
  let s₂ := srem M (proj3Residue L ξ r a₂)
  rcases deep_gap_srem_dvd ha ξ with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0 => by subst h0; apply hdiff; linarith
  have hdvd3_rhs : (3 : ℤ) ^ n ∣ (3 : ℤ) ^ (a₂ - a₁) * s₂ := dvd_mul_of_dvd_right hdvd2 _
  have hdvd_prod : (3 : ℤ) ^ n ∣ (2 : ℤ) ^ M * m := by
    have hsub : s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ = (2 : ℤ) ^ M * m := hm
    rw [← hsub]; exact dvd_sub hdvd1 hdvd3_rhs
  have hdvd_nat : 3 ^ n ∣ 2 ^ M * m.natAbs := by
    have hnat : ((3 : ℤ) ^ n) ∣ (((2 ^ M * m.natAbs : ℕ) : ℤ)) := by
      simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd_prod
    exact_mod_cast hnat
  have hm_ge_3n : (3 : ℤ) ^ n ≤ |m| := by
    have hcop : Nat.Coprime (3 ^ n) (2 ^ M) := (by decide : Nat.Coprime 3 2).pow _ _
    have hnat := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne) (hcop.dvd_of_dvd_mul_left hdvd_nat)
    rw [← Int.natCast_natAbs m]; exact_mod_cast hnat
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have hdiff_abs : (3 : ℤ) ^ n * (2 : ℤ) ^ M ≤ |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| := by
    rw [hm, abs_mul, abs_of_pos h2M_pos, mul_comm ((2 : ℤ) ^ M)]
    exact mul_le_mul_of_nonneg_right hm_ge_3n h2M_pos.le
  have htri : |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| ≤ |s₁| + (3 : ℤ) ^ (a₂ - a₁) * |s₂| := by
    calc |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| ≤ |s₁| + |(3 : ℤ) ^ (a₂ - a₁) * s₂| := abs_sub _ _
      _ = |s₁| + (3 : ℤ) ^ (a₂ - a₁) * |s₂| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : ℤ) ≤ 3) _)]
  have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁))
  have h160_mul : 160 * ((3 : ℤ) ^ n * (2 : ℤ) ^ M) ≤ (1 + (3 : ℤ) ^ (a₂ - a₁)) * (2 : ℤ) ^ M := by
    nlinarith
  have hcmp : 160 * (3 : ℤ) ^ n ≤ 1 + (3 : ℤ) ^ (a₂ - a₁) := by nlinarith
  have h3_n4 : (3 : ℤ) ^ (n + 4) < (3 : ℤ) ^ (a₂ - a₁) := by
    have h81 : (3 : ℤ) ^ (n + 4) = 81 * (3 : ℤ) ^ n := by rw [pow_add]; norm_num; ring
    have h3n_pos : (1 : ℤ) ≤ (3 : ℤ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hexp : n + 4 < a₂ - a₁ := by
    by_contra hle
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.le_of_not_lt hle)
    omega
  omega

/-- Specialisation to `IsDeepStubborn16`: distinct `q`-lines satisfy `a₁ + 21 ≤ a₂`. -/
lemma same_slice_deep16_interblock_gap_ge_twenty_one {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂)
    (ξ : ZMod (2 ^ L)) (hs1 : IsDeepStubborn16 L ξ r a₁) (hs2 : IsDeepStubborn16 L ξ r a₂)
    (hdiff : srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
      (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂)) :
    a₁ + 21 ≤ a₂ :=
  same_slice_deep_stubborn_interblock_gap ha ξ hs1.1.2.1 hs2.1.2.1 hdiff hs1.2 hs2.2

/-! ## 2. Elementary `3`-Adic LTE & Cross-Checkpoint Shared-`|q|` Extinction (`DE-0102`) -/

private lemma four_pow_mod_three : ∀ m : ℕ, (4 : ℤ) ^ m % 3 = 1
  | 0 => by norm_num
  | m + 1 => by have ih := four_pow_mod_three m; rw [pow_succ]; omega

private lemma nine_dvd_four_pow_sub_one_sub_three_mul :
    ∀ m : ℕ, (9 : ℤ) ∣ (4 : ℤ) ^ m - (1 + 3 * (m : ℤ))
  | 0 => by decide
  | m + 1 => by
      rcases nine_dvd_four_pow_sub_one_sub_three_mul m with ⟨u, hu⟩
      refine ⟨4 * u + m, ?_⟩
      have h1 : (4 : ℤ) ^ (m + 1) - (1 + 3 * ((m + 1 : ℕ) : ℤ)) =
          4 * ((4 : ℤ) ^ m - (1 + 3 * (m : ℤ))) + 9 * (m : ℤ) := by
        push_cast; rw [pow_succ]; ring
      rw [h1, hu]; ring

/-- Elementary `3`-adic LTE bound: `3^A ∣ 4^k - 1` (`1 ≤ k`) implies `3^A ≤ 3 * k`. -/
theorem three_pow_dvd_four_pow_sub_one_le_three_mul :
    ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, (3 : ℤ) ^ A ∣ (4 : ℤ) ^ k - 1 → 3 ^ A ≤ 3 * k
  | 0, hk, _, _ => by omega
  | k + 1, _, A, hdvd => by
      let n := k + 1
      by_cases hdiv3 : n % 3 = 0
      · rcases A with _ | A'
        · simp; omega
        · let k' := n / 3
          have hn_eq : n = 3 * k' := by dsimp [k']; omega
          have hk'_pos : 1 ≤ k' := by dsimp [k', n]; omega
          have hk'_lt : k' < k + 1 := by dsimp [k', n]; omega
          let y : ℤ := (4 : ℤ) ^ k' - 1
          have hy3 : (3 : ℤ) ∣ y :=
            Int.dvd_of_emod_eq_zero (by have := four_pow_mod_three k'; dsimp [y]; omega)
          rcases hy3 with ⟨u, hu⟩
          have hfac : (4 : ℤ) ^ n - 1 = (3 * y) * (3 * u ^ 2 + 3 * u + 1) := by
            have hp : (4 : ℤ) ^ n = (y + 1) ^ 3 := by
              dsimp [y]; rw [hn_eq, mul_comm, pow_mul]; ring
            calc (4 : ℤ) ^ n - 1 = (y + 1) ^ 3 - 1 := by rw [hp]
              _ = y * (y ^ 2 + 3 * y + 3) := by ring
              _ = (3 * y) * (3 * u ^ 2 + 3 * u + 1) := by rw [hu]; ring
          have hcop : IsCoprime ((3 : ℤ) ^ (A' + 1)) (3 * u ^ 2 + 3 * u + 1) :=
            (show IsCoprime (3 : ℤ) (3 * u ^ 2 + 3 * u + 1) from ⟨-(u ^ 2 + u), 1, by ring⟩).pow_left
          have hdvd_3y : (3 : ℤ) ^ (A' + 1) ∣ 3 * y := by
            change (3 : ℤ) ^ (A' + 1) ∣ (4 : ℤ) ^ n - 1 at hdvd
            rw [hfac] at hdvd
            exact hcop.dvd_of_dvd_mul_right hdvd
          have hdvd_y : (3 : ℤ) ^ A' ∣ (4 : ℤ) ^ k' - 1 := by
            rcases hdvd_3y with ⟨m, hm⟩
            refine ⟨m, ?_⟩
            have h3 : (3 : ℤ) ^ (A' + 1) = 3 * (3 : ℤ) ^ A' := pow_succ' 3 A'
            change (3 : ℤ) * y = (3 : ℤ) ^ (A' + 1) * m at hm
            linarith [show (3 : ℤ) ^ (A' + 1) * m = 3 * ((3 : ℤ) ^ A' * m) by rw [h3]; ring]
          have ih := three_pow_dvd_four_pow_sub_one_le_three_mul k' hk'_pos A' hdvd_y
          calc 3 ^ (A' + 1) = 3 * 3 ^ A' := pow_succ' 3 A'
            _ ≤ 3 * (3 * k') := Nat.mul_le_mul_left 3 ih
            _ = 3 * (k + 1) := by dsimp [n] at hn_eq; omega
      · have hnot9 : ¬ ((9 : ℤ) ∣ (4 : ℤ) ^ n - 1) := by
          intro h9
          have hsub := dvd_sub h9 (nine_dvd_four_pow_sub_one_sub_three_mul n)
          rcases hsub with ⟨t, ht⟩
          have hsub_eq : (4 : ℤ) ^ n - 1 - ((4 : ℤ) ^ n - (1 + 3 * (n : ℤ))) = 3 * (n : ℤ) := by ring
          rw [hsub_eq] at ht
          have h3n : (3 : ℤ) ∣ (n : ℤ) := ⟨t, by linarith⟩
          have hnat : 3 ∣ n := Int.natCast_dvd.mp h3n
          omega
        have hA_le1 : A ≤ 1 := by
          by_contra hA2
          have hd9 : (3 : ℤ) ^ 2 ∣ (3 : ℤ) ^ A := pow_dvd_pow (3 : ℤ) (by omega)
          exact hnot9 (dvd_trans hd9 hdvd)
        calc 3 ^ A ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hA_le1
          _ ≤ 3 * (k + 1) := by omega

/-- **Dual `3`-Adic LTE (`2^k ± 1`):**
For every `1 ≤ k` and `A : ℕ`, both `3^A ∣ 2^k - 1` and `3^A ∣ 2^k + 1` force `3^A ≤ 3 * k`. -/
theorem three_pow_dvd_two_pow_pm_one_le_three_mul {k A : ℕ} (hk : 1 ≤ k) :
    ((3 : ℤ) ^ A ∣ (2 : ℤ) ^ k - 1 → 3 ^ A ≤ 3 * k) ∧
      ((3 : ℤ) ^ A ∣ (2 : ℤ) ^ k + 1 → 3 ^ A ≤ 3 * k) := by
  have hfac : ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ k + 1) = (4 : ℤ) ^ k - 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]; ring
  refine ⟨fun h1 => three_pow_dvd_four_pow_sub_one_le_three_mul k hk A ?_,
    fun h2 => three_pow_dvd_four_pow_sub_one_le_three_mul k hk A ?_⟩
  · rw [← hfac]; exact dvd_mul_of_dvd_left h1 _
  · rw [← hfac]; exact dvd_mul_of_dvd_right h2 _

private lemma three_pow_dvd_mul_split :
    ∀ A B C : ℕ, 3 ^ A ∣ B * C → ∃ A₁ A₂ : ℕ, A = A₁ + A₂ ∧ 3 ^ A₁ ∣ B ∧ 3 ^ A₂ ∣ C
  | 0, _, _, _ => ⟨0, 0, rfl, one_dvd _, one_dvd _⟩
  | A + 1, B, C, hdvd => by
      have hdvdA : 3 ^ A ∣ B * C := dvd_trans (pow_dvd_pow 3 (Nat.le_succ A)) hdvd
      rcases three_pow_dvd_mul_split A B C hdvdA with ⟨A₁, A₂, hsum, ⟨b, hb⟩, ⟨c, hc⟩⟩
      have h3bc : 3 ∣ b * c := by
        rcases hdvd with ⟨q, hq⟩
        have hmul : 3 ^ A * (3 * q) = 3 ^ A * (b * c) := by
          calc 3 ^ A * (3 * q) = 3 ^ (A + 1) * q := by rw [pow_succ]; ring
            _ = B * C := hq.symm
            _ = (3 ^ A₁ * b) * (3 ^ A₂ * c) := by rw [hb, hc]
            _ = (3 ^ A₁ * 3 ^ A₂) * (b * c) := by ring
            _ = 3 ^ A * (b * c) := by rw [← pow_add, ← hsum]
        have hpos : 0 < 3 ^ A := pow_pos (by decide) A
        exact ⟨q, Nat.mul_left_cancel hpos hmul.symm⟩
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3bc with ⟨u, hu⟩ | ⟨v, hv⟩
      · refine ⟨A₁ + 1, A₂, by omega, ⟨u, ?_⟩, ⟨c, hc⟩⟩
        rw [hb, hu, pow_succ']; ring
      · refine ⟨A₁, A₂ + 1, by omega, ⟨b, hb⟩, ⟨v, ?_⟩⟩
        rw [hc, hv, pow_succ']; ring

/-- **Cross-Checkpoint Shared-`|q₀|` Repulsion (`DE-0102` Extinction):**
Any two slices `r₁ < r₂` sharing the same frequency `ξ_z` and cofactor magnitude `|q₁| = |q₂| = |q₀|`
(`q₀ ≠ 0`) satisfy `3 ^ min (a₁ + 1 + v₁) (a₂ + 1 + v₂) ≤ 9 * (r₂ - r₁) * q₀.natAbs`, barring
two cushioned hits whenever `9 * L * q₀.natAbs ≤ 2 ^ (3 * r₁ + 8)`. -/
theorem cross_slice_shared_q_abs_single_postlog_lock
    {L r₁ r₂ a₁ a₂ v₁ v₂ : ℕ} {s₁ s₂ q₁ q₂ q₀ ξ_z : ℤ}
    (hr12 : r₁ < r₂) (hr2L : 3 * r₂ ≤ L) (hq0 : q₀ ≠ 0)
    (hq1 : q₁.natAbs = q₀.natAbs) (hq2 : q₂.natAbs = q₀.natAbs)
    (hv1 : (3 : ℤ) ^ v₁ ∣ s₁) (hv2 : (3 : ℤ) ^ v₂ ∣ s₂)
    (hc1 : (3 : ℤ) ^ (a₁ + 1) * s₁ - (2 : ℤ) ^ (L - 3 * r₁) * q₁ = ξ_z)
    (hc2 : (3 : ℤ) ^ (a₂ + 1) * s₂ - (2 : ℤ) ^ (L - 3 * r₂) * q₂ = ξ_z) :
    let A := min (a₁ + 1 + v₁) (a₂ + 1 + v₂)
    3 ^ A ≤ 9 * (r₂ - r₁) * q₀.natAbs ∧
      (IsThreeStepCushioned r₁ a₁ → IsThreeStepCushioned r₂ a₂ →
        2 ^ (3 * r₁ + 8) < 9 * (r₂ - r₁) * q₀.natAbs) := by
  intro A
  let dM := 3 * (r₂ - r₁)
  let M₂ := L - 3 * r₂
  have hdM3 : 3 ≤ dM := by dsimp [dM]; omega
  have hM1_eq : L - 3 * r₁ = M₂ + dM := by dsimp [M₂, dM]; omega
  have hdvd_lhs1 : (3 : ℤ) ^ A ∣ (3 : ℤ) ^ (a₁ + 1) * s₁ := by
    have hp : (3 : ℤ) ^ A ∣ (3 : ℤ) ^ (a₁ + 1 + v₁) := pow_dvd_pow (3 : ℤ) (min_le_left _ _)
    exact dvd_trans hp (by rw [pow_add]; exact mul_dvd_mul_left _ hv1)
  have hdvd_lhs2 : (3 : ℤ) ^ A ∣ (3 : ℤ) ^ (a₂ + 1) * s₂ := by
    have hp : (3 : ℤ) ^ A ∣ (3 : ℤ) ^ (a₂ + 1 + v₂) := pow_dvd_pow (3 : ℤ) (min_le_right _ _)
    exact dvd_trans hp (by rw [pow_add]; exact mul_dvd_mul_left _ hv2)
  have hsub_eq : (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ =
      (2 : ℤ) ^ M₂ * ((2 : ℤ) ^ dM * q₁ - q₂) := by
    have h2 : (2 : ℤ) ^ (L - 3 * r₁) = (2 : ℤ) ^ M₂ * (2 : ℤ) ^ dM := by rw [hM1_eq, pow_add]
    calc (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂
        = (2 : ℤ) ^ (L - 3 * r₁) * q₁ - (2 : ℤ) ^ M₂ * q₂ := by linarith [hc1, hc2]
      _ = (2 : ℤ) ^ M₂ * ((2 : ℤ) ^ dM * q₁ - q₂) := by rw [h2]; ring
  have hcop32 : IsCoprime ((3 : ℤ) ^ A) ((2 : ℤ) ^ M₂) :=
    (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow_left.pow_right
  have hdvd_qdiff : (3 : ℤ) ^ A ∣ (2 : ℤ) ^ dM * q₁ - q₂ := by
    have hdvd_prod : (3 : ℤ) ^ A ∣ (2 : ℤ) ^ M₂ * ((2 : ℤ) ^ dM * q₁ - q₂) := by
      rw [← hsub_eq]; exact dvd_sub hdvd_lhs1 hdvd_lhs2
    exact hcop32.dvd_of_dvd_mul_left hdvd_prod
  have hq2_abs : q₁ = q₂ ∨ q₁ = -q₂ := Int.natAbs_eq_natAbs_iff.mp (hq1.trans hq2.symm)
  have hpm : (3 : ℤ) ^ A ∣ q₂ * ((2 : ℤ) ^ dM - 1) ∨ (3 : ℤ) ^ A ∣ q₂ * ((2 : ℤ) ^ dM + 1) := by
    rcases hq2_abs with rfl | rfl
    · left; simpa [show (2 : ℤ) ^ dM * q₁ - q₁ = q₁ * ((2 : ℤ) ^ dM - 1) by ring] using hdvd_qdiff
    · have h2e : (2 : ℤ) ^ dM * (-q₂) - q₂ = -(q₂ * ((2 : ℤ) ^ dM + 1)) := by ring
      rw [h2e, dvd_neg] at hdvd_qdiff
      exact Or.inr hdvd_qdiff
  have hbound : 3 ^ A ≤ 9 * (r₂ - r₁) * q₀.natAbs := by
    have hcase : ∀ T : ℤ, ((3 : ℤ) ^ A ∣ q₂ * T) →
        (∀ A₂ : ℕ, (3 : ℤ) ^ A₂ ∣ T → 3 ^ A₂ ≤ 3 * dM) →
        3 ^ A ≤ 9 * (r₂ - r₁) * q₀.natAbs := by
      intro T hdT hT_lte
      have hd_nat : 3 ^ A ∣ q₀.natAbs * T.natAbs := by
        have h1 : ((3 : ℤ) ^ A) ∣ (((q₀.natAbs * T.natAbs : ℕ) : ℤ)) := by
          simpa [Int.natAbs_mul, hq2] using Int.dvd_natAbs.mpr hdT
        exact_mod_cast h1
      rcases three_pow_dvd_mul_split A q₀.natAbs T.natAbs hd_nat with ⟨A₁, A₂, hsum, hB, hC⟩
      have hA1_le : 3 ^ A₁ ≤ q₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hq0) hB
      have hA2_le : 3 ^ A₂ ≤ 3 * dM := hT_lte A₂ (Int.dvd_natAbs.mp (by exact_mod_cast hC))
      calc 3 ^ A = 3 ^ A₁ * 3 ^ A₂ := by rw [hsum, pow_add]
        _ ≤ q₀.natAbs * (3 * dM) := Nat.mul_le_mul hA1_le hA2_le
        _ = 9 * (r₂ - r₁) * q₀.natAbs := by dsimp [dM]; ring
    rcases hpm with h1 | h2
    · exact hcase ((2 : ℤ) ^ dM - 1) h1 fun _ => (three_pow_dvd_two_pow_pm_one_le_three_mul (by omega)).1
    · exact hcase ((2 : ℤ) ^ dM + 1) h2 fun _ => (three_pow_dvd_two_pow_pm_one_le_three_mul (by omega)).2
  refine ⟨hbound, fun hc1' hc2' => ?_⟩
  have h2lt : 2 ^ (3 * r₁ + 8) < 3 ^ A := by
    unfold IsThreeStepCushioned at hc1' hc2'
    rw [show 3 * r₁ + 8 = 3 * (r₁ + 2) + 2 by omega]
    rcases le_total (a₁ + 1 + v₁) (a₂ + 1 + v₂) with hmin | hmin
    · have hAeq : A = a₁ + 1 + v₁ := min_eq_left hmin
      have h1 : 3 ^ a₁ ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) (by rw [hAeq]; omega)
      exact lt_of_lt_of_le hc1' h1
    · have hAeq : A = a₂ + 1 + v₂ := min_eq_right hmin
      have hr : 3 * (r₁ + 2) + 2 ≤ 3 * (r₂ + 2) + 2 := by omega
      have h2pow : 2 ^ (3 * (r₁ + 2) + 2) ≤ 2 ^ (3 * (r₂ + 2) + 2) :=
        Nat.pow_le_pow_right (by decide) hr
      have h3pow : 3 ^ a₂ ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) (by rw [hAeq]; omega)
      exact lt_of_le_of_lt h2pow (lt_of_lt_of_le hc2' h3pow)
  exact lt_of_lt_of_le h2lt hbound

/-! ## 3. Unconditional Equal-Cofactor `corridorQ` Polynomial Bound (`TwoLogWuPadeKappa9`) -/

private lemma pow_nine_le_two_pow_of_ge64 : ∀ n : ℕ, 64 ≤ n → n ^ 9 ≤ 2 ^ n
  | 0, h => by omega
  | n + 1, h => by
      rcases eq_or_lt_of_le h with h64 | hgt
      · have hn : n = 63 := by omega
        subst hn; decide
      · have ih := pow_nine_le_two_pow_of_ge64 n (by omega)
        have hstep : 64 ^ 9 * (n + 1) ^ 9 ≤ 65 ^ 9 * n ^ 9 := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) 9
        have h65 : 65 ^ 9 ≤ 2 * 64 ^ 9 := by decide
        have hmul : 64 ^ 9 * (n + 1) ^ 9 ≤ 64 ^ 9 * (2 * n ^ 9) := calc
          64 ^ 9 * (n + 1) ^ 9 ≤ 65 ^ 9 * n ^ 9 := hstep
          _ ≤ (2 * 64 ^ 9) * n ^ 9 := Nat.mul_le_mul_right _ h65
          _ = 64 ^ 9 * (2 * n ^ 9) := by ring
        have h2 : (n + 1) ^ 9 ≤ 2 * n ^ 9 := Nat.le_of_mul_le_mul_left hmul (by decide)
        calc (n + 1) ^ 9 ≤ 2 * n ^ 9 := h2
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

private lemma nat_log_two_pow_nine_le (x : ℕ) (hx : 1 ≤ x) :
    (Nat.log 2 x : ℝ) ^ 9 ≤ (64 : ℝ) ^ 9 * (x : ℝ) := by
  by_cases h64 : 64 ≤ Nat.log 2 x
  · have hp := pow_nine_le_two_pow_of_ge64 (Nat.log 2 x) h64
    have h2x : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hxr : ((Nat.log 2 x : ℝ) ^ 9) ≤ (x : ℝ) := by exact_mod_cast (hp.trans h2x)
    have h64_ge1 : (1 : ℝ) ≤ (64 : ℝ) ^ 9 := by norm_num
    nlinarith
  · have hlt : (Nat.log 2 x : ℝ) ≤ 64 := by exact_mod_cast (by omega : Nat.log 2 x ≤ 64)
    have hpow : (Nat.log 2 x : ℝ) ^ 9 ≤ (64 : ℝ) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlt 9
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith [show (0 : ℝ) ≤ (64 : ℝ) ^ 9 by norm_num]

private lemma nat_log_add_one_pow_nine_le (x : ℕ) (hx : 1 ≤ x) :
    ((Nat.log 2 x : ℝ) + 1) ^ 9 ≤ (2 : ℝ) ^ 9 * ((64 : ℝ) ^ 9 + 1) * (x : ℝ) := by
  have h9 := nat_log_two_pow_nine_le x hx
  have hlog_nn : 0 ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
  have hlog_le_pow9 : ((Nat.log 2 x : ℝ) + 1) ^ 9 ≤ (2 : ℝ) ^ 9 * ((Nat.log 2 x : ℝ) ^ 9 + 1) := by
    have hmax : ((Nat.log 2 x : ℝ) + 1) ^ 9 ≤ (2 * max (Nat.log 2 x : ℝ) 1) ^ 9 :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_left (Nat.log 2 x : ℝ) 1, le_max_right (Nat.log 2 x : ℝ) 1]) 9
    rw [mul_pow] at hmax
    rcases le_or_gt (Nat.log 2 x : ℝ) 1 with h1 | h1
    · have hmax1 : max (Nat.log 2 x : ℝ) 1 = 1 := max_eq_right h1
      rw [hmax1, one_pow, mul_one] at hmax
      have hpow_nn : 0 ≤ (Nat.log 2 x : ℝ) ^ 9 := pow_nonneg hlog_nn 9
      linarith
    · have hmax1 : max (Nat.log 2 x : ℝ) 1 = (Nat.log 2 x : ℝ) := max_eq_left h1.le
      rw [hmax1] at hmax
      linarith
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h9_x : (Nat.log 2 x : ℝ) ^ 9 + 1 ≤ ((64 : ℝ) ^ 9 + 1) * (x : ℝ) := by nlinarith
  calc ((Nat.log 2 x : ℝ) + 1) ^ 9 ≤ (2 : ℝ) ^ 9 * ((Nat.log 2 x : ℝ) ^ 9 + 1) := hlog_le_pow9
    _ ≤ (2 : ℝ) ^ 9 * (((64 : ℝ) ^ 9 + 1) * (x : ℝ)) := mul_le_mul_of_nonneg_left h9_x (by positivity)
    _ = (2 : ℝ) ^ 9 * ((64 : ℝ) ^ 9 + 1) * (x : ℝ) := by ring

private lemma equal_cofactor_corridorQ_polylog_core
    {C₉ : ℝ} (hC9_pos : 0 < C₉)
    (hpinch : ∀ m_s m_q : ℤ, m_s ≠ 0 → m_s.natAbs = m_q.natAbs → ∀ A B : ℕ, 1 ≤ A ∨ 1 ≤ B →
      (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ) *
        ((((|m_s| : ℤ) : ℝ) * ((|m_q| : ℤ) : ℝ))) ≥
        max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|) /
          (C₉ * ((max A B : ℕ) : ℝ) ^ 9)))
    {L r a ξ_nat v w : ℕ} {s₀ q₀ m_s m_q : ℤ}
    (hrL : 3 * r < L) (har : a ≤ 3 * r) (hξ1 : 1 ≤ ξ_nat) (_hq0 : q₀ ≠ 0)
    (hms_ne : m_s ≠ 0) (hmq_ne : m_q ≠ 0) (heq : m_s.natAbs = m_q.natAbs)
    (hv_def : s₀.natAbs = 3 ^ v * m_s.natAbs) (hw_def : q₀.natAbs = 2 ^ w * m_q.natAbs)
    (hsM : 2 * |s₀| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hcong : (3 : ℤ) ^ (a + 1) * s₀ - (2 : ℤ) ^ (L - 3 * r) * q₀ = (ξ_nat : ℤ))
    (habs_lin : |(3 : ℤ) ^ (a + 1 + v) * m_s - (2 : ℤ) ^ (L - 3 * r + w) * m_q| = (ξ_nat : ℤ))
    (hQ_eq : corridorQ L r s₀ =
      (2 : ℝ) ^ (L - 3 * r) * (3 : ℝ) ^ v / (m_s.natAbs : ℝ)) :
    corridorQ L r s₀ ≤
      (C₉ ^ 2 * (8 : ℝ) ^ 18 * (2 : ℝ) ^ 18 * ((64 : ℝ) ^ 9 + 1) ^ 2) *
        ((ξ_nat : ℝ) ^ 4) * (((L + 1 : ℕ) : ℝ) ^ 18) := by
  let M := L - 3 * r
  let A := a + 1 + v
  let B := M + w
  have hAB : 1 ≤ A ∨ 1 ≤ B := Or.inl (by dsimp [A]; omega)
  have hp := hpinch m_s m_q hms_ne heq A B hAB
  have hms_pos : (0 : ℝ) < (m_s.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hms_ne
  have hms_absR : |(m_s : ℝ)| = (m_s.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hmq_absR : |(m_q : ℝ)| = (m_q.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hms_absZ : (((|m_s| : ℤ) : ℝ)) = (m_s.natAbs : ℝ) := by rw [Int.abs_eq_natAbs, Int.cast_natCast]
  have hmq_absZ : (((|m_q| : ℤ) : ℝ)) = (m_q.natAbs : ℝ) := by rw [Int.abs_eq_natAbs, Int.cast_natCast]
  have hmsq_eq : (m_q.natAbs : ℝ) = (m_s.natAbs : ℝ) := by exact_mod_cast heq.symm
  have h2B_le : (2 : ℝ) ^ B * (m_s.natAbs : ℝ) ≤
      (ξ_nat : ℝ) * (m_s.natAbs : ℝ) ^ 2 * (C₉ * ((max A B : ℕ) : ℝ) ^ 9) := by
    have hmax_ge : (2 : ℝ) ^ B * (m_s.natAbs : ℝ) ≤ max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|) := by
      rw [hmq_absR, hmsq_eq]; exact le_max_right _ _
    have hden_pos : (0 : ℝ) < C₉ * ((max A B : ℕ) : ℝ) ^ 9 := by
      have : 1 ≤ max A B := by dsimp [A]; omega
      positivity
    rw [ge_iff_le, div_le_iff₀ hden_pos] at hp
    have hxi : (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ)) = (ξ_nat : ℝ) := by exact_mod_cast habs_lin
    have habs : (((|m_s| : ℤ) : ℝ)) * (((|m_q| : ℤ) : ℝ)) = (m_s.natAbs : ℝ) ^ 2 := by
      rw [hms_absZ, hmq_absZ, hmsq_eq, sq]
    rw [hxi, habs] at hp
    exact hmax_ge.trans hp
  have h2M_le_2B : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) (by dsimp [B]; omega)
  have h2M_div : (2 : ℝ) ^ M / (m_s.natAbs : ℝ) ≤ C₉ * (ξ_nat : ℝ) * ((max A B : ℕ) : ℝ) ^ 9 := by
    rw [div_le_iff₀ hms_pos]
    have h1 : (2 : ℝ) ^ M * (m_s.natAbs : ℝ) ≤ (2 : ℝ) ^ B * (m_s.natAbs : ℝ) :=
      mul_le_mul_of_nonneg_right h2M_le_2B hms_pos.le
    nlinarith [sq (m_s.natAbs : ℝ)]
  have hs_nat : (3 : ℝ) ^ v * (m_s.natAbs : ℝ) = (s₀.natAbs : ℝ) := by exact_mod_cast hv_def.symm
  have hs_le_2M : (s₀.natAbs : ℝ) ≤ (2 : ℝ) ^ M := by
    have h2s : 2 * |s₀| ≤ (2 : ℤ) ^ M := hsM
    rw [← Int.natCast_natAbs s₀] at h2s
    have h2sR : 2 * (s₀.natAbs : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast h2s
    have hs_nn : (0 : ℝ) ≤ (s₀.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have h3v_le : (3 : ℝ) ^ v ≤ (2 : ℝ) ^ M / (m_s.natAbs : ℝ) := by
    rw [le_div_iff₀ hms_pos]; linarith
  have hQ_sq : corridorQ L r s₀ ≤ (C₉ * (ξ_nat : ℝ) * ((max A B : ℕ) : ℝ) ^ 9) ^ 2 := by
    have h1 : corridorQ L r s₀ ≤ ((2 : ℝ) ^ M / (m_s.natAbs : ℝ)) ^ 2 := by
      rw [hQ_eq]
      calc (2 : ℝ) ^ M * (3 : ℝ) ^ v / (m_s.natAbs : ℝ) = ((2 : ℝ) ^ M / (m_s.natAbs : ℝ)) * (3 : ℝ) ^ v := by ring
        _ ≤ ((2 : ℝ) ^ M / (m_s.natAbs : ℝ)) * ((2 : ℝ) ^ M / (m_s.natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left h3v_le (by positivity)
        _ = ((2 : ℝ) ^ M / (m_s.natAbs : ℝ)) ^ 2 := (sq _).symm
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2M_div 2)
  have hv_le : v ≤ L := by
    have h3v_nat : 3 ^ v ≤ 2 ^ M := by
      have : (3 : ℝ) ^ v ≤ (2 : ℝ) ^ M := by
        calc (3 : ℝ) ^ v ≤ (3 : ℝ) ^ v * (m_s.natAbs : ℝ) :=
              le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.natAbs_pos.mpr hms_ne)
          _ = (s₀.natAbs : ℝ) := hs_nat
          _ ≤ (2 : ℝ) ^ M := hs_le_2M
      exact_mod_cast this
    have h23 : 2 ^ M ≤ 3 ^ L := le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le L (3 * r)))
      (Nat.pow_le_pow_left (by decide) L)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (h3v_nat.trans h23)
  have hA_le : A ≤ 2 * (L + 1) := by dsimp [A]; omega
  have h2B_nat : 2 ^ B ≤ 2 ^ (3 * (L + 1) + 1) * ξ_nat := by
    have h2w_le : 2 ^ w ≤ q₀.natAbs := by
      rw [hw_def]; exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hmq_ne)
    have h2Mq_R : (2 : ℝ) ^ M * (q₀.natAbs : ℝ) ≤ (3 : ℝ) ^ (a + 1) * (2 : ℝ) ^ M + (ξ_nat : ℝ) := by
      have h2m_int : (2 : ℤ) ^ M * q₀ = (3 : ℤ) ^ (a + 1) * s₀ - (ξ_nat : ℤ) := by linarith [hcong]
      have htri : |(2 : ℤ) ^ M * q₀| ≤ |(3 : ℤ) ^ (a + 1) * s₀| + |(ξ_nat : ℤ)| := by
        rw [h2m_int]; exact abs_sub _ _
      have hsM' : |s₀| ≤ (2 : ℤ) ^ M := by have := abs_nonneg s₀; linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ M),
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1)),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (ξ_nat : ℤ)), ← Int.natCast_natAbs q₀] at htri
      have hleZ : (2 : ℤ) ^ M * (q₀.natAbs : ℤ) ≤ (3 : ℤ) ^ (a + 1) * (2 : ℤ) ^ M + (ξ_nat : ℤ) := by
        nlinarith [show (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1) by positivity]
      exact_mod_cast hleZ
    have h2B_nat_R : (2 : ℝ) ^ B ≤ (3 : ℝ) ^ (a + 1) * (2 : ℝ) ^ M + (ξ_nat : ℝ) := by
      have h1 : (2 : ℝ) ^ B ≤ (2 : ℝ) ^ M * (q₀.natAbs : ℝ) := by
        dsimp [B]; rw [pow_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2w_le) (by positivity)
      exact h1.trans h2Mq_R
    have hpow32 : (3 : ℕ) ^ (a + 1) * 2 ^ M ≤ 2 ^ (3 * (L + 1)) := by
      have h3a : 3 ^ (a + 1) ≤ 4 ^ (L + 1) :=
        le_trans (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2m : 2 ^ M ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 3 ^ (a + 1) * 2 ^ M ≤ 4 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul h3a h2m
        _ = 2 ^ (2 * (L + 1)) * 2 ^ (L + 1) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
        _ = 2 ^ (3 * (L + 1)) := by rw [← pow_add, show 2 * (L + 1) + (L + 1) = 3 * (L + 1) by ring]
    have hpow32_R : (3 : ℝ) ^ (a + 1) * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (3 * (L + 1)) := by exact_mod_cast hpow32
    have hsum_R : (2 : ℝ) ^ (3 * (L + 1)) + (ξ_nat : ℝ) ≤ (2 : ℝ) ^ (3 * (L + 1) + 1) * (ξ_nat : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (L + 1)) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (ξ_nat : ℝ) := by exact_mod_cast hξ1
      have hmul : (2 : ℝ) ^ (3 * (L + 1)) + (ξ_nat : ℝ) ≤ 2 * (2 : ℝ) ^ (3 * (L + 1)) * (ξ_nat : ℝ) := by nlinarith
      simpa [pow_succ', mul_assoc] using hmul
    exact_mod_cast (h2B_nat_R.trans (by linarith)).trans hsum_R
  have hB_le : B ≤ 3 * (L + 1) + 1 + (Nat.log 2 ξ_nat + 1) := by
    have hxi_lt : ξ_nat < 2 ^ (Nat.log 2 ξ_nat + 1) := Nat.lt_pow_succ_log_self (by decide) ξ_nat
    have hmul_lt : 2 ^ (3 * (L + 1) + 1) * ξ_nat < 2 ^ (3 * (L + 1) + 1) * 2 ^ (Nat.log 2 ξ_nat + 1) :=
      Nat.mul_lt_mul_of_pos_left hxi_lt (pow_pos (by decide) _)
    have h2B_lt : 2 ^ B < 2 ^ (3 * (L + 1) + 1 + (Nat.log 2 ξ_nat + 1)) := by
      exact lt_of_le_of_lt h2B_nat (hmul_lt.trans_eq (pow_add 2 (3 * (L + 1) + 1) (Nat.log 2 ξ_nat + 1)).symm)
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2B_lt).le
  have hmax_le : ((max A B : ℕ) : ℝ) ≤ 8 * (((L + 1 : ℕ) : ℝ) * ((Nat.log 2 ξ_nat : ℝ) + 1)) := by
    have hmax_nat : max A B ≤ 4 * (L + 1) + (Nat.log 2 ξ_nat + 1) := by omega
    have hmax_R : ((max A B : ℕ) : ℝ) ≤ 4 * ((L + 1 : ℕ) : ℝ) + ((Nat.log 2 ξ_nat : ℝ) + 1) := by
      exact_mod_cast hmax_nat
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + 1)
    have hlog1 : (1 : ℝ) ≤ (Nat.log 2 ξ_nat : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ξ_nat)]
    nlinarith
  have hlog_pow9 := nat_log_add_one_pow_nine_le ξ_nat hξ1
  have hmax_pow9 : ((max A B : ℕ) : ℝ) ^ 9 ≤
      (8 : ℝ) ^ 9 * (2 : ℝ) ^ 9 * ((64 : ℝ) ^ 9 + 1) * (ξ_nat : ℝ) * (((L + 1 : ℕ) : ℝ) ^ 9) := by
    calc ((max A B : ℕ) : ℝ) ^ 9 ≤ (8 * (((L + 1 : ℕ) : ℝ) * ((Nat.log 2 ξ_nat : ℝ) + 1))) ^ 9 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 9
      _ = (8 : ℝ) ^ 9 * (((L + 1 : ℕ) : ℝ) ^ 9) * ((Nat.log 2 ξ_nat : ℝ) + 1) ^ 9 := by ring
      _ ≤ (8 : ℝ) ^ 9 * (((L + 1 : ℕ) : ℝ) ^ 9) * ((2 : ℝ) ^ 9 * ((64 : ℝ) ^ 9 + 1) * (ξ_nat : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow9 (by positivity)
      _ = (8 : ℝ) ^ 9 * (2 : ℝ) ^ 9 * ((64 : ℝ) ^ 9 + 1) * (ξ_nat : ℝ) * (((L + 1 : ℕ) : ℝ) ^ 9) := by ring
  calc corridorQ L r s₀ ≤ (C₉ * (ξ_nat : ℝ) * ((max A B : ℕ) : ℝ) ^ 9) ^ 2 := hQ_sq
    _ ≤ (C₉ * (ξ_nat : ℝ) * ((8 : ℝ) ^ 9 * (2 : ℝ) ^ 9 * ((64 : ℝ) ^ 9 + 1) * (ξ_nat : ℝ) * (((L + 1 : ℕ) : ℝ) ^ 9))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax_pow9 (by positivity)) 2
    _ = (C₉ ^ 2 * (8 : ℝ) ^ 18 * (2 : ℝ) ^ 18 * ((64 : ℝ) ^ 9 + 1) ^ 2) *
          ((ξ_nat : ℝ) ^ 4) * (((L + 1 : ℕ) : ℝ) ^ 18) := by ring

/-- **Unconditional Equal-Cofactor `corridorQ` Polynomial Bound:**
Whenever `(s₀ / 3^v).natAbs = (q₀ / 2^w).natAbs` (`a ≤ 3 * r < L`), `TwoLogWuPadeKappa9`
unconditionally caps `corridorQ L r s₀ ≤ C_eq * ξ_nat^4 * (L + 1)^18`. -/
theorem equal_cofactor_corridorQ_polylog_cap_unconditional :
    ∃ C_eq : ℝ, 0 < C_eq ∧
      ∀ {L r a ξ_nat : ℕ} {q₀ : ℤ},
        3 * r < L → a ≤ 3 * r → 1 ≤ ξ_nat → q₀ ≠ 0 →
        srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a) ≠ 0 →
        (3 : ℤ) ^ (a + 1) *
            srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a) -
          (2 : ℤ) ^ (L - 3 * r) * q₀ = (ξ_nat : ℤ) →
        let s₀ := srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a)
        (s₀ / (3 : ℤ) ^ padicValNat 3 s₀.natAbs).natAbs =
          (q₀ / (2 : ℤ) ^ padicValNat 2 q₀.natAbs).natAbs →
        corridorQ L r s₀ ≤ C_eq * ((ξ_nat : ℝ) ^ 4) * (((L + 1 : ℕ) : ℝ) ^ 18) := by
  obtain ⟨C₉, hC9_pos, hpinch⟩ := equal_cofactor_ridout_pinch_kappa9_unconditional
  let C_eq : ℝ := C₉ ^ 2 * (8 : ℝ) ^ 18 * (2 : ℝ) ^ 18 * ((64 : ℝ) ^ 9 + 1) ^ 2
  refine ⟨C_eq, by positivity, fun {L r a ξ_nat} {q₀} hrL har hξ1 hq0 hsne hcong heq => ?_⟩
  let M := L - 3 * r
  let s₀ := srem M (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a)
  let v := padicValNat 3 s₀.natAbs
  let w := padicValNat 2 q₀.natAbs
  let m_s := s₀ / (3 : ℤ) ^ v
  let m_q := q₀ / (2 : ℤ) ^ w
  have hdual := dual_two_three_cofactor_pinch_inequality (by omega : 3 * r ≤ L) hξ1 hq0 hsne hcong
  rcases hdual with ⟨hms_ne, hmq_ne, habs_lin, hQ_eq, hs_nat, _⟩
  have hv_def : s₀.natAbs = 3 ^ v * m_s.natAbs := by exact_mod_cast hs_nat.symm
  have hw_def : q₀.natAbs = 2 ^ w * m_q.natAbs := by
    have h2d : (2 : ℤ) ^ w ∣ q₀ := Int.natCast_dvd.mpr (by
      change 2 ^ padicValNat 2 q₀.natAbs ∣ q₀.natAbs
      rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hq0)).mpr le_rfl)
    have h := congrArg Int.natAbs (Int.mul_ediv_cancel' h2d)
    rw [Int.natAbs_mul, show ((2 : ℤ) ^ w).natAbs = 2 ^ w by simp] at h
    exact h.symm
  exact equal_cofactor_corridorQ_polylog_core hC9_pos hpinch hrL har hξ1 hq0 hms_ne hmq_ne heq
    hv_def hw_def (abs_two_mul_srem_le _ _) hcong habs_lin hQ_eq

end CollatzAnalytic.ThreeAdicLTERepulsionAndDeepGapCore

-- APAF Bioinformatics | ThreeAdicLTERepulsionAndDeepGapCore.lean | Approved | 2026-12-12
