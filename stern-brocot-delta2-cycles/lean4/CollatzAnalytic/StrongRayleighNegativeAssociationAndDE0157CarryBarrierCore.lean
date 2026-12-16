/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OrliczLLogLCarryTailCompressionAndDE0156Core

/-!
# Strong Rayleigh Negative Association & Universal `DE-0157` Carry-Bit Barrier (`#477`)

Resolves Track 68C (`OAI/Probability/StrongRayleigh/RayleighOffDiagonal` clean-room bivariate
Rayleigh pair-discriminant negative association and variance contraction paired with sharp universal
barrier `DE-0157` on raw `3x + 1` binary carry bits):
1. **Clean-Room `OAI/Probability/StrongRayleigh/RayleighOffDiagonal` (`0` Premises):**
   Proves the normalized Boolean pair-mass covariance identity `Cov = P11 * P00 - P01 * P10`,
   Strong Rayleigh non-positivity (`P00 * P11 ≤ P01 * P10 → Cov ≤ 0`), and sub-independent
   linear-combination variance contraction `Var(∑ c_i X_i) ≤ ∑ c_i^2 Var(X_i)` under non-positive
   pairwise covariances.
2. **Sharp Universal `DE-0157` Barrier (`∀ {M : ℕ}, 4 ≤ M → ...`, `0` Premises):**
   On uniform odd residues `2 * m + 1` modulo `2 ^ M` (`M ≥ 4`), decomposes `m = 8 * q + r` to
   evaluate the joint pair probabilities of adjacent `3x + 1` carry bits `(c_3, c_4)` symbolically
   at `(P00, P01, P10, P11) = (1/4, 0, 1/8, 5/8)`, yielding exact covariance `5 / 32 > 0` and
   refuting raw Strong Rayleigh / determinantal carry-bit ansätze at every dyadic cutoff `M ≥ 4`.
-/

namespace CollatzAnalytic.StrongRayleighNegativeAssociationAndDE0157CarryBarrierCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.OrliczLLogLCarryTailCompressionAndDE0156Core

/-! ## 1. Clean-Room `OAI/Probability/StrongRayleigh/RayleighOffDiagonal` -/

/-- Bivariate pair-mass covariance formula `P11 - (P10 + P11) * (P01 + P11)`. -/
noncomputable def srPairCovariance (_p00 p01 p10 p11 : ℝ) : ℝ :=
  p11 - (p10 + p11) * (p01 + p11)

/-- Exact algebraic determinant identity `Cov = p00 * p11 - p01 * p10` whenever `p00 + p01 + p10 + p11 = 1`. -/
theorem sr_pairCovariance_eq_det {p00 p01 p10 p11 : ℝ}
    (hsum : p00 + p01 + p10 + p11 = 1) :
    srPairCovariance p00 p01 p10 p11 = p00 * p11 - p01 * p10 := by
  unfold srPairCovariance
  have h : p11 = p11 * (p00 + p01 + p10 + p11) := by rw [hsum, mul_one]
  linarith [h]

/-- **Rayleigh Pair-Discriminant Non-Positivity (`OAI` `tiltCovariance_nonpos_of_pairMass`, `0` Premises):**
If `p00 + p01 + p10 + p11 = 1` and `p00 * p11 ≤ p01 * p10`, then `srPairCovariance ≤ 0`. -/
theorem sr_rayleigh_cov_nonpos {p00 p01 p10 p11 : ℝ}
    (hsum : p00 + p01 + p10 + p11 = 1) (hray : p00 * p11 ≤ p01 * p10) :
    srPairCovariance p00 p01 p10 p11 ≤ 0 := by
  rw [sr_pairCovariance_eq_det hsum]
  linarith

/-- Finite variance of a real random variable under probability weights `w` on `Ω`. -/
noncomputable def srFinVariance {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  let μ := ∑ ω ∈ S, w ω * f ω
  ∑ ω ∈ S, w ω * (f ω - μ) ^ 2

/-- Finite covariance between two real random variables under weights `w` on `Ω`. -/
noncomputable def srFinCov {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  let μf := ∑ ω ∈ S, w ω * f ω
  let μg := ∑ ω ∈ S, w ω * g ω
  ∑ ω ∈ S, w ω * (f ω - μf) * (g ω - μg)

/-- **Sub-Independent Variance Contraction Under Non-Positive Off-Diagonal Covariances (`0` Premises):**
If `c i` are real coefficients and `srFinCov S w (X i) (X j) ≤ 0` for all `i ≠ j` (`c i` weighted pairs),
then `Var(∑ i ∈ I, c i * X i) ≤ ∑ i ∈ I, (c i)^2 * Var(X i)`. -/
theorem sr_subindependent_variance_contraction {Ω ι : Type*} [DecidableEq ι]
    (S : Finset Ω) (w : Ω → ℝ) (I : Finset ι) (c : ι → ℝ) (X : ι → Ω → ℝ)
    (hoff : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i * c j * srFinCov S w (X i) (X j) ≤ 0) :
    srFinVariance S w (fun ω => ∑ i ∈ I, c i * X i ω) ≤
      ∑ i ∈ I, (c i) ^ 2 * srFinVariance S w (X i) := by
  let μX : ι → ℝ := fun i => ∑ ω ∈ S, w ω * X i ω
  have hmean : ∑ ω ∈ S, w ω * (∑ i ∈ I, c i * X i ω) = ∑ i ∈ I, c i * μX i := by
    calc ∑ ω ∈ S, w ω * ∑ i ∈ I, c i * X i ω
        = ∑ ω ∈ S, ∑ i ∈ I, w ω * (c i * X i ω) := by
            refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
      _ = ∑ i ∈ I, ∑ ω ∈ S, w ω * (c i * X i ω) := Finset.sum_comm
      _ = ∑ i ∈ I, c i * μX i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [μX, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
  let Y : ι → Ω → ℝ := fun i ω => X i ω - μX i
  have hdiff : ∀ ω : Ω,
      (∑ i ∈ I, c i * X i ω) - (∑ ω' ∈ S, w ω' * ∑ i ∈ I, c i * X i ω') =
        ∑ i ∈ I, c i * Y i ω := by
    intro ω
    rw [hmean, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp only [Y]; ring
  have hexp :
      srFinVariance S w (fun ω => ∑ i ∈ I, c i * X i ω) =
        ∑ i ∈ I, ∑ j ∈ I, c i * c j * srFinCov S w (X i) (X j) := by
    unfold srFinVariance
    have hpt : ∀ ω ∈ S,
        w ω * ((∑ i ∈ I, c i * X i ω) - ∑ ω' ∈ S, w ω' * ∑ i ∈ I, c i * X i ω') ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, c i * c j * (w ω * Y i ω * Y j ω) := by
      intro ω _
      rw [hdiff ω, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hpt]
    calc ∑ ω ∈ S, ∑ i ∈ I, ∑ j ∈ I, c i * c j * (w ω * Y i ω * Y j ω)
        = ∑ i ∈ I, ∑ ω ∈ S, ∑ j ∈ I, c i * c j * (w ω * Y i ω * Y j ω) := Finset.sum_comm
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ ω ∈ S, c i * c j * (w ω * Y i ω * Y j ω) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ I, ∑ j ∈ I, c i * c j * srFinCov S w (X i) (X j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
            rfl
  have hdiag : ∀ i ∈ I,
      ∑ j ∈ I, c i * c j * srFinCov S w (X i) (X j) ≤
        (c i) ^ 2 * srFinVariance S w (X i) := by
    intro i hi
    have hsplit := Finset.add_sum_erase I (fun j => c i * c j * srFinCov S w (X i) (X j)) hi
    have hrest : ∑ j ∈ I.erase i, c i * c j * srFinCov S w (X i) (X j) ≤ 0 :=
      Finset.sum_nonpos fun j hj =>
        hoff i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    have hself : c i * c i * srFinCov S w (X i) (X i) = (c i) ^ 2 * srFinVariance S w (X i) := by
      unfold srFinCov srFinVariance
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun ω _ => by ring
    linarith [hsplit, hrest, hself]
  rw [hexp]
  exact Finset.sum_le_sum hdiag

/-! ## 2. Sharp Universal `DE-0157`: Raw `3x + 1` Carry-Bit Positive Covariance (`∀ M ≥ 4`) -/

/-- Exact `k`-bit binary carry bit generated by `3 * x + 1 = x + (2 * x) + 1`. -/
def collatzCarryBit (k x : ℕ) : ℕ :=
  ((x % 2 ^ k) + ((2 * x) % 2 ^ k) + 1) / 2 ^ k

private lemma de0157_carry3_shift (q r : ℕ) :
    collatzCarryBit 3 (2 * (8 * q + r) + 1) = collatzCarryBit 3 (2 * r + 1) := by
  unfold collatzCarryBit
  have h1 : (2 * (8 * q + r) + 1) % 2 ^ 3 = (2 * r + 1) % 2 ^ 3 := by omega
  have h2 : (2 * (2 * (8 * q + r) + 1)) % 2 ^ 3 = (2 * (2 * r + 1)) % 2 ^ 3 := by omega
  rw [h1, h2]

private lemma de0157_carry4_shift (q r : ℕ) :
    collatzCarryBit 4 (2 * (8 * q + r) + 1) = collatzCarryBit 4 (2 * r + 1) := by
  unfold collatzCarryBit
  have h1 : (2 * (8 * q + r) + 1) % 2 ^ 4 = (2 * r + 1) % 2 ^ 4 := by omega
  have h2 : (2 * (2 * (8 * q + r) + 1)) % 2 ^ 4 = (2 * (2 * r + 1)) % 2 ^ 4 := by omega
  rw [h1, h2]

private lemma de0157_pair_mod8_counts :
    ((Finset.range 8).filter (fun r => collatzCarryBit 3 (2 * r + 1) = 0 ∧ collatzCarryBit 4 (2 * r + 1) = 0)).card = 2 ∧
    ((Finset.range 8).filter (fun r => collatzCarryBit 3 (2 * r + 1) = 0 ∧ collatzCarryBit 4 (2 * r + 1) = 1)).card = 0 ∧
    ((Finset.range 8).filter (fun r => collatzCarryBit 3 (2 * r + 1) = 1 ∧ collatzCarryBit 4 (2 * r + 1) = 0)).card = 1 ∧
    ((Finset.range 8).filter (fun r => collatzCarryBit 3 (2 * r + 1) = 1 ∧ collatzCarryBit 4 (2 * r + 1) = 1)).card = 5 := by
  decide

private lemma de0157_universal_pair_count {M : ℕ} (hM : 4 ≤ M) (a b : ℕ) :
    ((Finset.range (2 ^ (M - 1))).filter (fun m =>
      collatzCarryBit 3 (2 * m + 1) = a ∧ collatzCarryBit 4 (2 * m + 1) = b)).card =
      2 ^ (M - 4) *
        ((Finset.range 8).filter (fun r =>
          collatzCarryBit 3 (2 * r + 1) = a ∧ collatzCarryBit 4 (2 * r + 1) = b)).card := by
  let f : ℕ → ℕ := fun m =>
    if collatzCarryBit 3 (2 * m + 1) = a ∧ collatzCarryBit 4 (2 * m + 1) = b then 1 else 0
  let g : ℕ → ℕ := fun r =>
    if collatzCarryBit 3 (2 * r + 1) = a ∧ collatzCarryBit 4 (2 * r + 1) = b then 1 else 0
  rw [Finset.card_filter, Finset.card_filter]
  have hpow : 2 ^ (M - 1) = 2 ^ (M - 4) * 8 := by
    have hsplit : M - 1 = (M - 4) + 3 := by omega
    rw [hsplit, pow_add]
    norm_num
  have hf_shift : ∀ q r : ℕ, f (8 * q + r) = g r := by
    intro q r
    simp only [f, g, de0157_carry3_shift, de0157_carry4_shift]
  let S := Finset.range (2 ^ (M - 4)) ×ˢ Finset.range 8
  have hbij :
      ∑ p ∈ S, f (8 * p.1 + p.2) = ∑ m ∈ Finset.range (2 ^ (M - 1)), f m := by
    refine Finset.sum_bij (fun p _ => 8 * p.1 + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hq := Finset.mem_range.mp hp1
      have hr := Finset.mem_range.mp hp2
      refine Finset.mem_range.mpr ?_
      rw [hpow]
      nlinarith
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_product.mp hp1 with ⟨_, hr1⟩
      rcases Finset.mem_product.mp hp2 with ⟨_, hr2⟩
      have hr1' := Finset.mem_range.mp hr1
      have hr2' := Finset.mem_range.mp hr2
      ext <;> omega
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      refine ⟨(m / 8, m % 8), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      · rw [hpow] at hm'
        omega
      · omega
  rw [← hbij]
  calc ∑ p ∈ S, f (8 * p.1 + p.2)
      = ∑ p ∈ S, g p.2 := Finset.sum_congr rfl fun p _ => hf_shift p.1 p.2
    _ = ∑ _q ∈ Finset.range (2 ^ (M - 4)), ∑ r ∈ Finset.range 8, g r := by
          dsimp [S]
          rw [Finset.sum_product]
    _ = 2 ^ (M - 4) * ∑ r ∈ Finset.range 8, g r := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Sharp `DE-0157` Universal Carry-Bit Positive Covariance Barrier (`0` Premises):**
For **every** dyadic scale `M ≥ 4`, the empirical frequencies of `(collatzCarryBit 3 (2m+1),
collatzCarryBit 4 (2m+1))` over uniform odd residues `m ∈ [0, 2^(M-1))` are identically
`(1/4, 0, 1/8, 5/8)`, so their covariance equals `5 / 32 > 0`, universally refuting Strong Rayleigh
(`P00 * P11 ≤ P01 * P10`) negative association on raw `3x + 1` carry bits. -/
theorem de0157_universal_carry_bit_positive_covariance {M : ℕ} (hM : 4 ≤ M) :
    let den : ℝ := (2 ^ (M - 1) : ℝ)
    let prob (a b : ℕ) : ℝ :=
      (((Finset.range (2 ^ (M - 1))).filter (fun m =>
        collatzCarryBit 3 (2 * m + 1) = a ∧ collatzCarryBit 4 (2 * m + 1) = b)).card : ℝ) / den
    prob 0 0 = 1 / 4 ∧ prob 0 1 = 0 ∧ prob 1 0 = 1 / 8 ∧ prob 1 1 = 5 / 8 ∧
    srPairCovariance (prob 0 0) (prob 0 1) (prob 1 0) (prob 1 1) = 5 / 32 := by
  intro den prob
  have h2m4_pos : (0 : ℝ) < (2 ^ (M - 4) : ℝ) := by positivity
  have hden_eq : den = (2 ^ (M - 4) : ℝ) * 8 := by
    dsimp [den]
    have hsplit : M - 1 = (M - 4) + 3 := by omega
    rw [hsplit, pow_add]
    norm_num
  obtain ⟨c00, c01, c10, c11⟩ := de0157_pair_mod8_counts
  have hp00 : prob 0 0 = 1 / 4 := by
    dsimp [prob]
    rw [de0157_universal_pair_count hM 0 0, c00, hden_eq]
    push_cast
    field_simp [h2m4_pos.ne']
    norm_num
  have hp01 : prob 0 1 = 0 := by
    dsimp [prob]
    rw [de0157_universal_pair_count hM 0 1, c01]
    simp
  have hp10 : prob 1 0 = 1 / 8 := by
    dsimp [prob]
    rw [de0157_universal_pair_count hM 1 0, c10, hden_eq]
    push_cast
    field_simp [h2m4_pos.ne']
  have hp11 : prob 1 1 = 5 / 8 := by
    dsimp [prob]
    rw [de0157_universal_pair_count hM 1 1, c11, hden_eq]
    push_cast
    field_simp [h2m4_pos.ne']
  refine ⟨hp00, hp01, hp10, hp11, ?_⟩
  rw [hp00, hp01, hp10, hp11]
  unfold srPairCovariance
  norm_num

/-- **Unified Track 68C Principal Theorem (`#477`):**
Combines (1) clean-room `OAI/Probability/StrongRayleigh/RayleighOffDiagonal` discriminant
covariance non-positivity (`p00 * p11 ≤ p01 * p10 → Cov ≤ 0`), (2) sub-independent variance
contraction (`Var(∑ c_i X_i) ≤ ∑ c_i^2 Var(X_i)`), and (3) the universal `DE-0157` positive
carry-bit covariance `5 / 32 > 0` for all `M ≥ 4`. -/
theorem strong_rayleigh_negative_association_and_de0157_carry_barrier :
    (∀ {p00 p01 p10 p11 : ℝ}, p00 + p01 + p10 + p11 = 1 → p00 * p11 ≤ p01 * p10 →
      srPairCovariance p00 p01 p10 p11 ≤ 0) ∧
    (∀ {Ω ι : Type*} [DecidableEq ι] (S : Finset Ω) (w : Ω → ℝ) (I : Finset ι)
      (c : ι → ℝ) (X : ι → Ω → ℝ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i * c j * srFinCov S w (X i) (X j) ≤ 0) →
      srFinVariance S w (fun ω => ∑ i ∈ I, c i * X i ω) ≤
        ∑ i ∈ I, (c i) ^ 2 * srFinVariance S w (X i)) ∧
    (∀ {M : ℕ}, 4 ≤ M →
      let den : ℝ := (2 ^ (M - 1) : ℝ)
      let prob (a b : ℕ) : ℝ :=
        (((Finset.range (2 ^ (M - 1))).filter (fun m =>
          collatzCarryBit 3 (2 * m + 1) = a ∧ collatzCarryBit 4 (2 * m + 1) = b)).card : ℝ) / den
      prob 0 0 = 1 / 4 ∧ prob 0 1 = 0 ∧ prob 1 0 = 1 / 8 ∧ prob 1 1 = 5 / 8 ∧
      srPairCovariance (prob 0 0) (prob 0 1) (prob 1 0) (prob 1 1) = 5 / 32) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p00 p01 p10 p11 hsum hray
    exact sr_rayleigh_cov_nonpos hsum hray
  · intro Ω ι _ S w I c X hoff
    exact sr_subindependent_variance_contraction S w I c X hoff
  · intro M hM
    exact de0157_universal_carry_bit_positive_covariance hM

end CollatzAnalytic.StrongRayleighNegativeAssociationAndDE0157CarryBarrierCore
