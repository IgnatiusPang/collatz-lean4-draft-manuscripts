/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fixed-Sum Suffix Convolution & Character-Spectrum Base (`SB #692` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports;
only `SB #691` Base/Core + Mathlib) base module for `SB #692`:

1. Negative-hypergeometric weights `negHypergeomWeight`, exact prefix/suffix composition sum
   splitting `sum_posWordComp_prefix`, shifted Chu-Vandermonde, and normalisation `∑ w = 1`.
2. Exact prefix-cast residue compatibility `syrResidueMod_castHom_prefix`, fibre cardinality
   `fibre_units_castHom_card = p ^ (M - k)`, exact conditional bulk-saddle ratio convolution
   `fixed_sum_ratio_cond_eq`, and exact Dirichlet-character suffix convolution
   `fixed_sum_char_suffix_convolution_exact` (via `DirichletCharacter.changeLevel`).
3. Dirichlet Fourier coefficients `fourierCoeffUnits`, inversion `fourier_inversion_units`,
   Parseval `fourier_parseval_units`, and `ℓ¹` lower-bound obstruction
   `l1_fourier_lower_bound_of_min`.

Note: `SB #691`'s `syrResidueMod p M v` puts `p^0` at index `0` and `p^{M-1}` at index `M - 1`
(the `Fin.rev` reversal of `X_M(v)` in the `l7` blueprint). Reversing preserves `posWordComp M S`
and `shellCount p M S u`, turning the suffix `mod p^k` projection into the prefix projection.
-/

namespace CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase
open CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore

/-! ## 1. Negative-Hypergeometric Weights & Exact Composition Splitting -/

/-- Negative-hypergeometric weight
`choose (S - T - 1) (M - k - 1) * choose (T - 1) (k - 1) / choose (S - 1) (M - 1)`. -/
def negHypergeomWeight (M k S T : ℕ) : ℝ :=
  ((Nat.choose (S - T - 1) (M - k - 1) * Nat.choose (T - 1) (k - 1) : ℕ) : ℝ) /
    (Nat.choose (S - 1) (M - 1) : ℝ)

lemma negHypergeomWeight_nonneg (M k S T : ℕ) : 0 ≤ negHypergeomWeight M k S T := by
  unfold negHypergeomWeight; positivity

/-- Prefix of length `k ≤ M` of a length-`M` valuation word. -/
def wordPrefix {k M : ℕ} (hk : k ≤ M) (v : Fin M → ℕ) : Fin k → ℕ :=
  fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Suffix of length `M - k` of a length-`M` valuation word. -/
def wordSuffix {k M : ℕ} (hk : k ≤ M) (v : Fin M → ℕ) : Fin (M - k) → ℕ :=
  fun j => v ⟨k + j.val, by have := j.isLt; omega⟩

/-- Concatenation of a length-`k` prefix and a length-`M - k` suffix. -/
def wordCombine {k M : ℕ} (hk : k ≤ M) (u₁ : Fin k → ℕ) (u₂ : Fin (M - k) → ℕ) : Fin M → ℕ :=
  fun t => if h : t.val < k then u₁ ⟨t.val, h⟩ else u₂ ⟨t.val - k, by have := t.isLt; omega⟩

@[simp] lemma wordPrefix_wordCombine {k M : ℕ} (hk : k ≤ M) (u₁ : Fin k → ℕ) (u₂ : Fin (M - k) → ℕ) :
    wordPrefix hk (wordCombine hk u₁ u₂) = u₁ := by
  funext i; simp [wordPrefix, wordCombine, i.isLt]

@[simp] lemma wordSuffix_wordCombine {k M : ℕ} (hk : k ≤ M) (u₁ : Fin k → ℕ) (u₂ : Fin (M - k) → ℕ) :
    wordSuffix hk (wordCombine hk u₁ u₂) = u₂ := by
  funext j
  simp only [wordSuffix, wordCombine, show ¬ (k + j.val < k) by omega, ↓reduceDIte]
  exact congrArg u₂ (Fin.ext (by simp))

@[simp] lemma wordCombine_prefix_suffix {k M : ℕ} (hk : k ≤ M) (v : Fin M → ℕ) :
    wordCombine hk (wordPrefix hk v) (wordSuffix hk v) = v := by
  funext t; unfold wordCombine wordPrefix wordSuffix
  split_ifs with h
  · rfl
  · exact congrArg v (Fin.ext (by dsimp only; omega))

lemma wordSum_eq_prefix_add_suffix {k M : ℕ} (hk : k ≤ M) (v : Fin M → ℕ) :
    wordSum v = wordSum (wordPrefix hk v) + wordSum (wordSuffix hk v) := by
  unfold wordSum; have heq : M = k + (M - k) := by omega
  calc ∑ t : Fin M, v t
      = ∑ t : Fin (k + (M - k)), v (Fin.cast heq.symm t) :=
          (Fintype.sum_equiv (Fin.castOrderIso heq.symm).toEquiv _ _ fun _ => rfl).symm
    _ = ∑ i : Fin k, wordPrefix hk v i + ∑ j : Fin (M - k), wordSuffix hk v j := Fin.sum_univ_add _

lemma mem_posWordComp_iff_pub {M S : ℕ} {v : Fin M → ℕ} :
    v ∈ posWordComp M S ↔ (∀ k : Fin M, 1 ≤ v k) ∧ ∑ k : Fin M, v k = S := by
  simp only [posWordComp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hb, hs⟩ => ⟨fun k => (hb k).1, hs⟩, fun ⟨h1, hs⟩ => ⟨fun k => ⟨h1 k, ?_⟩, hs⟩⟩
  have hle : v k ≤ ∑ t : Fin M, v t :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega

/-- Exact master sum-splitting identity over `posWordComp M S` by prefix sum `T`. -/
theorem sum_posWordComp_prefix {α : Type*} [AddCommMonoid α] {k M S : ℕ}
    (hk : 1 ≤ k) (hkM : k < M) (hMS : M ≤ S) (f : (Fin k → ℕ) → α) :
    ∑ v ∈ posWordComp M S, f (wordPrefix hkM.le v) =
      ∑ T ∈ Finset.Icc k (S - (M - k)),
        Nat.choose (S - T - 1) (M - k - 1) • ∑ u₁ ∈ posWordComp k T, f u₁ := by
  let idx := (Finset.Icc k (S - (M - k))).sigma fun T =>
    posWordComp k T ×ˢ posWordComp (M - k) (S - T)
  have hbij : ∑ v ∈ posWordComp M S, f (wordPrefix hkM.le v) = ∑ x ∈ idx, f x.2.1 := by
    refine (Finset.sum_bij (fun (x : Σ _ : ℕ, (Fin k → ℕ) × (Fin (M - k) → ℕ)) _ =>
        wordCombine hkM.le x.2.1 x.2.2) ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_posWordComp_iff_pub] at hx
      rcases hx with ⟨⟨_, _⟩, ⟨h1p, hsp⟩, ⟨h1s, hss⟩⟩
      rw [mem_posWordComp_iff_pub]
      refine ⟨fun t => by unfold wordCombine; split_ifs with ht; exact h1p _; exact h1s _, ?_⟩
      change wordSum (wordCombine hkM.le x.2.1 x.2.2) = S
      rw [wordSum_eq_prefix_add_suffix hkM.le, wordPrefix_wordCombine, wordSuffix_wordCombine]
      unfold wordSum; omega
    · intro x hx y hy heq
      simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_posWordComp_iff_pub] at hx hy
      have hp : x.2.1 = y.2.1 := by simpa [wordPrefix_wordCombine] using congrArg (wordPrefix hkM.le) heq
      have hs : x.2.2 = y.2.2 := by simpa [wordSuffix_wordCombine] using congrArg (wordSuffix hkM.le) heq
      have hT : x.1 = y.1 := by rw [← hx.2.1.2, hp, hy.2.1.2]
      rcases x with ⟨Tx, ux1, ux2⟩; rcases y with ⟨Ty, uy1, uy2⟩
      dsimp only at hT hp hs; subst hT hp hs; rfl
    · intro v hv
      rw [mem_posWordComp_iff_pub] at hv
      let T := wordSum (wordPrefix hkM.le v)
      have hsum : T + wordSum (wordSuffix hkM.le v) = S := by
        rw [← wordSum_eq_prefix_add_suffix hkM.le]; exact hv.2
      have hT_lo : k ≤ T :=
        calc k = ∑ _i : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, wordPrefix hkM.le v i := Finset.sum_le_sum fun i _ => hv.1 _
      have hS_lo : M - k ≤ wordSum (wordSuffix hkM.le v) :=
        calc M - k = ∑ _j : Fin (M - k), 1 := by simp
          _ ≤ ∑ j : Fin (M - k), wordSuffix hkM.le v j := Finset.sum_le_sum fun j _ => hv.1 _
      refine ⟨⟨T, (wordPrefix hkM.le v, wordSuffix hkM.le v)⟩, ?_, wordCombine_prefix_suffix hkM.le v⟩
      simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_posWordComp_iff_pub]
      exact ⟨⟨hT_lo, by omega⟩, ⟨fun i => hv.1 _, rfl⟩, ⟨fun j => hv.1 _, by unfold wordSum at hsum; omega⟩⟩
    · intro x _; rw [wordPrefix_wordCombine]
  rw [hbij]; dsimp only [idx]; rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTb := Finset.mem_Icc.mp hT
  rw [Finset.sum_product]; simp only [Finset.sum_const]
  rw [posWordComp_card (by omega : 1 ≤ M - k) (by omega : M - k ≤ S - T), ← Finset.smul_sum]

/-- Shifted Chu-Vandermonde identity (corollary of `sum_posWordComp_prefix`). -/
theorem chu_vandermonde_shifted {k M S : ℕ} (hk : 1 ≤ k) (hkM : k < M) (hMS : M ≤ S) :
    ∑ T ∈ Finset.Icc k (S - (M - k)),
      Nat.choose (S - T - 1) (M - k - 1) * Nat.choose (T - 1) (k - 1) =
        Nat.choose (S - 1) (M - 1) := by
  have h := sum_posWordComp_prefix (α := ℕ) hk hkM hMS (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [posWordComp_card (by omega : 1 ≤ M) hMS] at h
  rw [h]; exact Finset.sum_congr rfl fun T hT => by rw [posWordComp_card hk (Finset.mem_Icc.mp hT).1]

/-- Exact normalisation `∑ T, negHypergeomWeight M k S T = 1` for all `1 ≤ k < M ≤ S`. -/
theorem negHypergeomWeight_sum_eq_one {k M S : ℕ} (hk : 1 ≤ k) (hkM : k < M) (hMS : M ≤ S) :
    ∑ T ∈ Finset.Icc k (S - (M - k)), negHypergeomWeight M k S T = 1 := by
  have hden_ne : (Nat.choose (S - 1) (M - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : M - 1 ≤ S - 1)).ne'
  unfold negHypergeomWeight
  rw [← Finset.sum_div, ← Nat.cast_sum, chu_vandermonde_shifted hk hkM hMS, div_self hden_ne]

/-! ## 2. Exact Prefix-Cast Residue Compatibility & Suffix-Convolution Theorems -/

lemma backSyrConst_split {p k M : ℕ} (hk : k ≤ M) (v : Fin M → ℕ) :
    backSyrConst p v =
      2 ^ (wordSum (wordSuffix hk v)) * backSyrConst p (wordPrefix hk v) +
        p ^ k * backSyrConst p (wordSuffix hk v) := by
  unfold backSyrConst; have heq : M = k + (M - k) := by omega
  have hts_l : ∀ i : Fin k, tailSum v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
      tailSum (wordPrefix hk v) i + wordSum (wordSuffix hk v) := fun i => by
    unfold tailSum wordSum wordPrefix wordSuffix
    calc ∑ t : Fin M, (if i.val < t.val then v t else 0)
        = ∑ t : Fin (k + (M - k)), (if i.val < (Fin.cast heq.symm t).val then v (Fin.cast heq.symm t) else 0) :=
            (Fintype.sum_equiv (Fin.castOrderIso heq.symm).toEquiv _ _ fun _ => rfl).symm
      _ = ∑ a : Fin k, (if i.val < a.val then v ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ else 0) +
            ∑ b : Fin (M - k), (if i.val < k + b.val then v ⟨k + b.val, by have := b.isLt; omega⟩ else 0) :=
            Fin.sum_univ_add _
      _ = _ := by
            congr 1; exact Finset.sum_congr rfl fun b _ => by
              simp [show i.val < k + b.val by have := i.isLt; omega]
  have hts_r : ∀ j : Fin (M - k), tailSum v ⟨k + j.val, by have := j.isLt; omega⟩ =
      tailSum (wordSuffix hk v) j := fun j => by
    unfold tailSum wordSuffix
    calc ∑ t : Fin M, (if k + j.val < t.val then v t else 0)
        = ∑ t : Fin (k + (M - k)), (if k + j.val < (Fin.cast heq.symm t).val then v (Fin.cast heq.symm t) else 0) :=
            (Fintype.sum_equiv (Fin.castOrderIso heq.symm).toEquiv _ _ fun _ => rfl).symm
      _ = ∑ a : Fin k, (if k + j.val < a.val then v ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ else 0) +
            ∑ b : Fin (M - k), (if k + j.val < k + b.val then v ⟨k + b.val, by have := b.isLt; omega⟩ else 0) :=
            Fin.sum_univ_add _
      _ = _ := by
            rw [Finset.sum_eq_zero (fun a _ => by simp [show ¬ (k + j.val < a.val) by have := a.isLt; omega]), zero_add]
            exact Finset.sum_congr rfl fun b _ => by simp [show (k + j.val < k + b.val) ↔ (j.val < b.val) by omega]
  calc ∑ t : Fin M, p ^ t.val * 2 ^ tailSum v t
      = ∑ t : Fin (k + (M - k)), p ^ (Fin.cast heq.symm t).val * 2 ^ tailSum v (Fin.cast heq.symm t) :=
          (Fintype.sum_equiv (Fin.castOrderIso heq.symm).toEquiv _ _ fun _ => rfl).symm
    _ = ∑ i : Fin k, p ^ i.val * 2 ^ tailSum v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ +
          ∑ j : Fin (M - k), p ^ (k + j.val) * 2 ^ tailSum v ⟨k + j.val, by have := j.isLt; omega⟩ :=
          Fin.sum_univ_add _
    _ = _ := by
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hts_l i, pow_add]; ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hts_r j, pow_add]; ring

/-- **Exact prefix-cast residue compatibility:** projecting `syrResidueMod p M v` modulo `p ^ k`
depends solely on `wordPrefix hk v`. -/
theorem syrResidueMod_castHom_prefix {p k M : ℕ} (hp_odd : p % 2 = 1) (hk : k ≤ M)
    (v : Fin M → ℕ) :
    ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (syrResidueMod p M v) =
      syrResidueMod p k (wordPrefix hk v) := by
  let φ := ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))
  have hcop : ∀ m : ℕ, Nat.Coprime 2 (p ^ m) := fun m =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by have := Nat.mod_eq_zero_of_dvd h; omega).pow_right m
  have h2M_u : IsUnit ((2 : ZMod (p ^ M)) ^ wordSum v) :=
    ((ZMod.isUnit_iff_coprime 2 (p ^ M)).mpr (hcop M)).pow _
  have h2k_u : IsUnit ((2 : ZMod (p ^ k)) ^ wordSum v) :=
    ((ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (hcop k)).pow _
  have h2p_u : IsUnit ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v)) :=
    ((ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (hcop k)).pow _
  have h2s_u : IsUnit ((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v)) :=
    ((ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (hcop k)).pow _
  have hmul_inv : φ (((2 : ZMod (p ^ M)) ^ wordSum v)⁻¹) =
      ((2 : ZMod (p ^ k)) ^ wordSum v)⁻¹ := by
    have h1 : (2 : ZMod (p ^ k)) ^ wordSum v * φ (((2 : ZMod (p ^ M)) ^ wordSum v)⁻¹) = 1 := by
      have hc : φ ((2 : ZMod (p ^ M)) ^ wordSum v) = (2 : ZMod (p ^ k)) ^ wordSum v := by
        rw [map_pow, map_ofNat]
      rw [← hc, ← map_mul, ZMod.mul_inv_of_unit _ h2M_u, map_one]
    calc φ (((2 : ZMod (p ^ M)) ^ wordSum v)⁻¹)
        = (((2 : ZMod (p ^ k)) ^ wordSum v)⁻¹ * (2 : ZMod (p ^ k)) ^ wordSum v) *
            φ (((2 : ZMod (p ^ M)) ^ wordSum v)⁻¹) := by rw [ZMod.inv_mul_of_unit _ h2k_u, one_mul]
      _ = ((2 : ZMod (p ^ k)) ^ wordSum v)⁻¹ *
            ((2 : ZMod (p ^ k)) ^ wordSum v * φ (((2 : ZMod (p ^ M)) ^ wordSum v)⁻¹)) := by ring
      _ = _ := by rw [h1, mul_one]
  unfold syrResidueMod
  rw [map_mul, hmul_inv,
      show φ (backSyrConst p v : ZMod (p ^ M)) = (backSyrConst p v : ZMod (p ^ k)) by simp [φ],
      backSyrConst_split hk v, wordSum_eq_prefix_add_suffix hk v]
  push_cast
  have hpk0 : ((p : ZMod (p ^ k)) ^ k) = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ k)
  rw [hpk0, zero_mul, add_zero, pow_add]
  have hsplit_inv : ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v) *
      (2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹ =
      ((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹ *
        ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v))⁻¹ := by
    have h1 : ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v) *
        (2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v)) *
        (((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹ *
          ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v))⁻¹) = 1 := by
      calc _ = ((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v) *
                ((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹) *
              ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v) *
                ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v))⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ h2s_u, ZMod.mul_inv_of_unit _ h2p_u, one_mul]
    calc _ = _ * (((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v) *
                  (2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v)) *
                (((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹ *
                  ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v))⁻¹)) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ (h2p_u.mul h2s_u), one_mul]
  rw [hsplit_inv]
  calc (2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v) * (backSyrConst p (wordPrefix hk v) : ZMod (p ^ k)) *
          (((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹ *
            ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v))⁻¹)
      = ((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v) *
          ((2 : ZMod (p ^ k)) ^ wordSum (wordSuffix hk v))⁻¹) *
          ((backSyrConst p (wordPrefix hk v) : ZMod (p ^ k)) *
            ((2 : ZMod (p ^ k)) ^ wordSum (wordPrefix hk v))⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ h2s_u, one_mul]

/-- Exact fibre cardinality of each unit `u ∈ (ZMod (p ^ k))ˣ` under `castHom : ZMod (p^M) → ZMod (p^k)`. -/
theorem fibre_units_castHom_card {p k M : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 1 ≤ k) (hkM : k ≤ M) {u : ZMod (p ^ k)} (hu : IsUnit u) :
    ((unitsModPPow p M).filter fun u' =>
      ZMod.castHom (pow_dvd_pow p hkM) (ZMod (p ^ k)) u' = u).card = p ^ (M - k) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hmul_eq : p ^ k * p ^ (M - k) = p ^ M := by rw [← pow_add]; congr 1; omega
  have hcard : ((unitsModPPow p M).filter fun u' =>
      ZMod.castHom (pow_dvd_pow p hkM) (ZMod (p ^ k)) u' = u).card =
      (Finset.range (p ^ (M - k))).card := by
    refine Finset.card_bij (fun u' _ => u'.val / p ^ k) ?_ ?_ ?_
    · intro u' _; exact Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul (by rw [hmul_eq]; exact ZMod.val_lt u'))
    · intro u₁ hu₁ u₂ hu₂ hdiv
      have hm : ∀ x : ZMod (p ^ M),
          (ZMod.castHom (pow_dvd_pow p hkM) (ZMod (p ^ k)) x).val = x.val % p ^ k := fun x => by
        have hx : ZMod.castHom (pow_dvd_pow p hkM) (ZMod (p ^ k)) x = (x.val : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast _ x.val
        rw [hx, ZMod.val_natCast]
      have hmod : u₁.val % p ^ k = u₂.val % p ^ k := by
        rw [← hm u₁, ← hm u₂, (Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2]
      exact ZMod.val_injective (p ^ M) (by
        rw [← Nat.div_add_mod u₁.val (p ^ k), ← Nat.div_add_mod u₂.val (p ^ k), hdiv, hmod])
    · intro q hq
      have hq_lt : q < p ^ (M - k) := Finset.mem_range.mp hq
      let x := u.val + q * p ^ k
      have hx_lt : x < p ^ M :=
        calc x = u.val + q * p ^ k := rfl
          _ < p ^ k + q * p ^ k := Nat.add_lt_add_right (ZMod.val_lt u) _
          _ = (q + 1) * p ^ k := by ring
          _ ≤ p ^ (M - k) * p ^ k := Nat.mul_le_mul_right _ hq_lt
          _ = p ^ M := by rw [mul_comm, hmul_eq]
      have hcast : ZMod.castHom (pow_dvd_pow p hkM) (ZMod (p ^ k)) (x : ZMod (p ^ M)) = u := by
        rw [map_natCast]; dsimp only [x]
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (p ^ k), mul_zero, add_zero, ZMod.natCast_zmod_val]
      have hcop : Nat.Coprime x (p ^ M) := (hp.coprime_iff_not_dvd.mpr fun hd => by
        have hcop_u : Nat.Coprime u.val (p ^ k) := (ZMod.isUnit_iff_coprime u.val (p ^ k)).mp (by simpa using hu)
        have hgd : p ∣ Nat.gcd u.val (p ^ k) := Nat.dvd_gcd
          ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q)).mp hd) (dvd_pow_self p (by omega))
        rw [hcop_u.gcd_eq_one] at hgd; have := Nat.le_of_dvd Nat.one_pos hgd; have := hp.two_le; omega).symm.pow_right M
      refine ⟨(x : ZMod (p ^ M)), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime x (p ^ M)).mpr hcop⟩, hcast⟩, ?_⟩
      rw [ZMod.val_natCast_of_lt hx_lt]; dsimp only [x]
      rw [Nat.add_mul_div_right _ _ hpk_pos, Nat.div_eq_of_lt (ZMod.val_lt u), zero_add]
  simpa using hcard

lemma card_unitsModPPow_eq {p M : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M) :
    (unitsModPPow p M).card = (p - 1) * p ^ (M - 1) := by
  have hbi : (unitsModPPow p M).card = Nat.totient (p ^ M) := by
    unfold unitsModPPow; rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt u),
        ((ZMod.isUnit_iff_coprime u.val (p ^ M)).mp (by simpa using (Finset.mem_filter.mp hu).2)).symm⟩
    · intro u₁ _ u₂ _ h; exact ZMod.val_injective (p ^ M) h
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hlt, hcop⟩
      exact ⟨(k : ZMod (p ^ M)), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime k (p ^ M)).mpr hcop.symm⟩,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)⟩
  rw [hbi, Nat.totient_prime_pow hp (by omega : 0 < M), mul_comm]

/-- Exact fibre-count suffix-convolution identity for `shellCount`. -/
theorem fibre_shellCount_eq_sum {p k M S : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hkM : k < M) (hMS : M ≤ S)
    (u : ZMod (p ^ k)) :
    ∑ u' ∈ (unitsModPPow p M).filter (fun u' =>
        ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) u' = u),
      shellCount p M S u' =
    ∑ T ∈ Finset.Icc k (S - (M - k)),
      Nat.choose (S - T - 1) (M - k - 1) * shellCount p k T u := by
  let φ := ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k))
  have hlhs : ∑ u' ∈ (unitsModPPow p M).filter (fun u' => φ u' = u), shellCount p M S u' =
      ∑ v ∈ posWordComp M S, if syrResidueMod p k (wordPrefix hkM.le v) = u then (1 : ℕ) else 0 := by
    unfold shellCount
    have hstep1 : ∑ u' ∈ (unitsModPPow p M).filter (fun u' => φ u' = u),
        ((posWordComp M S).filter fun v => syrResidueMod p M v = u').card =
        ((posWordComp M S).filter fun v => φ (syrResidueMod p M v) = u).card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter
        (s := posWordComp M S)
        (t := (unitsModPPow p M).filter (fun u' => φ u' = u))
        (g := syrResidueMod p M)
      rw [Finset.sum_congr rfl fun u' _ => by congr 1]
      rw [hfib]; congr 1; ext v
      simp only [Finset.mem_filter, unitsModPPow, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hv, _, hφ⟩ => ⟨hv, hφ⟩, fun ⟨hv, hφ⟩ => ⟨hv, syrResidueMod_isUnit hp hp_odd (by omega) v, hφ⟩⟩
    rw [hstep1, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by
      dsimp only [φ]
      rw [syrResidueMod_castHom_prefix hp_odd hkM.le v]
  rw [hlhs, sum_posWordComp_prefix (α := ℕ) hk hkM hMS
    (fun u₁ => if syrResidueMod p k u₁ = u then (1 : ℕ) else 0)]
  exact Finset.sum_congr rfl fun T _ => by
    rw [smul_eq_mul, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]; rfl

/-- Bulk-saddle ratio `R_M(u, S) = φ(p^M) * N_M(u, S) / choose (S - 1) (M - 1)`. -/
def bulkSaddleRatio (p M S : ℕ) [NeZero (p ^ M)] (u : ZMod (p ^ M)) : ℝ :=
  (((unitsModPPow p M).card : ℝ) * (shellCount p M S u : ℝ)) / (Nat.choose (S - 1) (M - 1) : ℝ)

/-- Conditional modulus-`p^k` projection `R_M^{(≤ k)}(u, S) = E_{u' ≡ u (p^k)}[R_M(u', S)]`. -/
def condBulkSaddleRatio (p M k S : ℕ) [NeZero (p ^ M)] [NeZero (p ^ k)] (hk : k ≤ M)
    (u : ZMod (p ^ k)) : ℝ :=
  (∑ u' ∈ (unitsModPPow p M).filter (fun u' =>
      ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) u' = u),
    bulkSaddleRatio p M S u') / ((p ^ (M - k) : ℕ) : ℝ)

/-- **Exact fixed-sum bulk-saddle suffix-convolution identity** (`R_M^{(≤ k)}`). -/
theorem fixed_sum_ratio_cond_eq {p k M S : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hkM : k < M) (hMS : M ≤ S)
    (u : ZMod (p ^ k)) :
    condBulkSaddleRatio p M k S hkM.le u =
      ∑ T ∈ Finset.Icc k (S - (M - k)),
        negHypergeomWeight M k S T * bulkSaddleRatio p k T u := by
  have hratio_phi : (((unitsModPPow p M).card : ℝ) / ((p ^ (M - k) : ℕ) : ℝ)) =
      ((unitsModPPow p k).card : ℝ) := by
    rw [card_unitsModPPow_eq hp (by omega), card_unitsModPPow_eq hp hk]; push_cast
    have hpow : (p : ℝ) ^ (M - 1) = (p : ℝ) ^ (k - 1) * (p : ℝ) ^ (M - k) := by
      rw [← pow_add]; congr 1; omega
    have hne : (p : ℝ) ^ (M - k) ≠ 0 := by exact_mod_cast (pow_pos hp.pos (M - k)).ne'
    rw [hpow]; field_simp [hne]
  unfold condBulkSaddleRatio bulkSaddleRatio negHypergeomWeight
  rw [show (∑ u' ∈ (unitsModPPow p M).filter (fun u' =>
      ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) u' = u),
        ((unitsModPPow p M).card : ℝ) * (shellCount p M S u' : ℝ) / (Nat.choose (S - 1) (M - 1) : ℝ)) =
      ((unitsModPPow p M).card : ℝ) / (Nat.choose (S - 1) (M - 1) : ℝ) *
        (∑ u' ∈ (unitsModPPow p M).filter (fun u' =>
          ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) u' = u),
            (shellCount p M S u' : ℝ)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [← Nat.cast_sum, fibre_shellCount_eq_sum hp hp_odd hk hkM hMS u, Nat.cast_sum]
  rw [show (((unitsModPPow p M).card : ℝ) / (Nat.choose (S - 1) (M - 1) : ℝ) *
        ∑ T ∈ Finset.Icc k (S - (M - k)),
          ((Nat.choose (S - T - 1) (M - k - 1) * shellCount p k T u : ℕ) : ℝ)) /
      ((p ^ (M - k) : ℕ) : ℝ) =
      (((unitsModPPow p M).card : ℝ) / ((p ^ (M - k) : ℕ) : ℝ)) / (Nat.choose (S - 1) (M - 1) : ℝ) *
        ∑ T ∈ Finset.Icc k (S - (M - k)),
          ((Nat.choose (S - T - 1) (M - k - 1) * shellCount p k T u : ℕ) : ℝ) by ring]
  rw [hratio_phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hc_ne : (Nat.choose (T - 1) (k - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by have := Finset.mem_Icc.mp hT; omega : k - 1 ≤ T - 1)).ne'
  push_cast; field_simp [hc_ne]

/-- Normalised fixed-sum Dirichlet character sum
`Ñ_M(χ; S) = choose (S - 1) (M - 1)⁻¹ * ∑_{v ∈ posWordComp M S} χ(X_M(v))`. -/
def normCharSum (p M S : ℕ) [NeZero (p ^ M)] (χ : DirichletCharacter ℂ (p ^ M)) : ℂ :=
  ((Nat.choose (S - 1) (M - 1) : ℂ)⁻¹) * ∑ v ∈ posWordComp M S, χ (syrResidueMod p M v)

/-- **Exact fixed-sum Dirichlet-character suffix-convolution theorem:** for every odd prime
`p ≥ 3`, `1 ≤ k < M ≤ S`, and every `χ_k` mod `p ^ k` lifted via `DirichletCharacter.changeLevel`,
`Ñ_M(χ; S) = ∑_T w_{M, k, S}(T) * Ñ_k(χ_k; T)`. -/
theorem fixed_sum_char_suffix_convolution_exact {p k M S : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hkM : k < M) (hMS : M ≤ S)
    (χ_k : DirichletCharacter ℂ (p ^ k)) :
    normCharSum p M S (DirichletCharacter.changeLevel (pow_dvd_pow p hkM.le) χ_k) =
      ∑ T ∈ Finset.Icc k (S - (M - k)),
        (negHypergeomWeight M k S T : ℂ) * normCharSum p k T χ_k := by
  unfold normCharSum negHypergeomWeight
  have hrew : ∑ v ∈ posWordComp M S,
      DirichletCharacter.changeLevel (pow_dvd_pow p hkM.le) χ_k (syrResidueMod p M v) =
      ∑ v ∈ posWordComp M S, χ_k (syrResidueMod p k (wordPrefix hkM.le v)) :=
    Finset.sum_congr rfl fun v _ => by
      obtain ⟨uv, huv⟩ := syrResidueMod_isUnit hp hp_odd (by omega) v
      rw [← huv, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      have : ZMod.cast (uv : ZMod (p ^ M)) =
          ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) (uv : ZMod (p ^ M)) := by
        rw [ZMod.cast_eq_val, ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [this, huv, syrResidueMod_castHom_prefix hp_odd hkM.le v]
  rw [hrew, sum_posWordComp_prefix (α := ℂ) hk hkM hMS (fun u₁ => χ_k (syrResidueMod p k u₁)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hc_ne : (Nat.choose (T - 1) (k - 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by have := Finset.mem_Icc.mp hT; omega : k - 1 ≤ T - 1)).ne'
  rw [nsmul_eq_mul]; push_cast; field_simp [hc_ne]

lemma dirichletChar_norm_eq_one_of_isUnit {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) {a : ZMod n} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  have hpow : (χ a) ^ n.totient = 1 := by
    rw [← map_pow]; rcases ha with ⟨u, rfl⟩
    have hu : u ^ n.totient = 1 := by
      have := pow_card_eq_one (x := u); rwa [ZMod.card_units_eq_totient] at this
    rw [show ((u : ZMod n) ^ n.totient) = ((u ^ n.totient : (ZMod n)ˣ) : ZMod n) from
      (Units.val_pow_eq_pow_val u n.totient).symm, hu, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (Nat.totient_pos.mpr (NeZero.pos n)).ne').mp (by rw [← norm_pow, hpow, norm_one])

lemma dirichletChar_inv_eq_star {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) {a : ZMod n} (ha : IsUnit a) : χ a⁻¹ = star (χ a) := by
  have hmul : χ a * star (χ a) = 1 := by
    change χ a * starRingEnd ℂ (χ a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dirichletChar_norm_eq_one_of_isUnit χ ha]; simp
  have hinv : χ a * χ a⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  exact mul_left_cancel₀ (fun h0 => zero_ne_one (by rwa [h0, zero_mul] at hinv)) (hinv.trans hmul.symm)

lemma normCharSum_norm_le_one {p M S : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hMS : M ≤ S)
    (χ : DirichletCharacter ℂ (p ^ M)) : ‖normCharSum p M S χ‖ ≤ 1 := by
  unfold normCharSum
  have hc_pos : 0 < Nat.choose (S - 1) (M - 1) := Nat.choose_pos (by omega)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (Nat.choose (S - 1) (M - 1) : ℝ)⁻¹ * ‖∑ v ∈ posWordComp M S, χ (syrResidueMod p M v)‖
      ≤ (Nat.choose (S - 1) (M - 1) : ℝ)⁻¹ * ∑ v ∈ posWordComp M S, ‖χ (syrResidueMod p M v)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (Nat.choose (S - 1) (M - 1) : ℝ)⁻¹ * ∑ _v ∈ posWordComp M S, (1 : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun v _ =>
          dirichletChar_norm_eq_one_of_isUnit χ (syrResidueMod_isUnit hp hp_odd hM v)
    _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, posWordComp_card hM hMS,
          inv_mul_cancel₀ (by exact_mod_cast hc_pos.ne')]

/-! ## 3. Dirichlet Fourier Inversion, Exact Parseval & `ℓ¹` Lower-Bound Obstruction -/

/-- Multiplicative Fourier coefficient on `(ZMod n)ˣ`:
`f̂(χ) = φ(n)⁻¹ ∑_{u ∈ (ZMod n)ˣ} f(u) χ(u)`. -/
def fourierCoeffUnits {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (χ : DirichletCharacter ℂ n) : ℂ :=
  ((n.totient : ℂ)⁻¹) * ∑ u : ZMod n, f u * χ u

/-- Exact compatibility: `normCharSum p M S χ = fourierCoeffUnits (bulkSaddleRatio p M S) χ`. -/
theorem normCharSum_eq_fourierCoeffUnits {p M S : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (χ : DirichletCharacter ℂ (p ^ M)) :
    normCharSum p M S χ = fourierCoeffUnits (fun u => (bulkSaddleRatio p M S u : ℂ)) χ := by
  have hcard : (unitsModPPow p M).card = (p ^ M).totient := by
    rw [card_unitsModPPow_eq hp hM, Nat.totient_prime_pow hp (by omega), mul_comm]
  have htot_ne : ((p ^ M).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (p ^ M))).ne'
  unfold fourierCoeffUnits bulkSaddleRatio normCharSum
  have hzero : ∑ u : ZMod (p ^ M),
      ((((unitsModPPow p M).card : ℝ) * (shellCount p M S u : ℝ) /
        (Nat.choose (S - 1) (M - 1) : ℝ) : ℝ) : ℂ) * χ u =
      ∑ u ∈ unitsModPPow p M,
        ((((unitsModPPow p M).card : ℝ) * (shellCount p M S u : ℝ) /
          (Nat.choose (S - 1) (M - 1) : ℝ) : ℝ) : ℂ) * χ u :=
    (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
      rw [MulChar.map_nonunit χ (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]).symm
  rw [hzero, hcard]
  have hfib : ∑ v ∈ posWordComp M S, χ (syrResidueMod p M v) =
      ∑ u ∈ unitsModPPow p M, (shellCount p M S u : ℂ) * χ u := by
    unfold shellCount
    rw [(Finset.sum_fiberwise_of_maps_to
      (s := posWordComp M S) (t := unitsModPPow p M) (g := syrResidueMod p M)
      (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, syrResidueMod_isUnit hp hp_odd hM v⟩)
      (fun v => χ (syrResidueMod p M v))).symm]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
          Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; field_simp [htot_ne]

/-- Exact multiplicative Fourier inversion on `(ZMod n)ˣ`. -/
theorem fourier_inversion_units {n : ℕ} [NeZero n] (f : ZMod n → ℂ)
    {u : ZMod n} (hu : IsUnit u) :
    f u = ∑ χ : DirichletCharacter ℂ n, star (χ u) * fourierCoeffUnits f χ := by
  have htot_ne : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  symm; unfold fourierCoeffUnits
  calc ∑ χ : DirichletCharacter ℂ n, star (χ u) * (((n.totient : ℂ)⁻¹) * ∑ v : ZMod n, f v * χ v)
      = ((n.totient : ℂ)⁻¹) * ∑ v : ZMod n, f v * ∑ χ : DirichletCharacter ℂ n, χ u⁻¹ * χ v := by
          simp_rw [← dirichletChar_inv_eq_star _ hu]
          rw [show ∑ χ : DirichletCharacter ℂ n, χ u⁻¹ * ((n.totient : ℂ)⁻¹ * ∑ v : ZMod n, f v * χ v) =
              (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n, ∑ v : ZMod n, f v * (χ u⁻¹ * χ v) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ => by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ((n.totient : ℂ)⁻¹) * (f u * (n.totient : ℂ)) := by
          congr 1; simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
          rw [Finset.sum_eq_single u] <;> simp +contextual [eq_comm]
    _ = f u := by field_simp [htot_ne]

private lemma sum_mul_oneChar {n : ℕ} [NeZero n] (h : ZMod n → ℂ) :
    ∑ u : ZMod n, h u * (1 : DirichletCharacter ℂ n) u =
      ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), h u := by
  have hsub : ∑ u : ZMod n, h u * (1 : DirichletCharacter ℂ n) u =
      ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), h u * (1 : DirichletCharacter ℂ n) u :=
    (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
      rw [MulChar.map_nonunit _ (fun hx => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)), mul_zero]).symm
  rw [hsub]; exact Finset.sum_congr rfl fun u hu => by rw [MulChar.one_apply (Finset.mem_filter.mp hu).2, mul_one]

/-- Exact multiplicative Parseval identity for mean-1 functions on `(ZMod n)ˣ`. -/
theorem fourier_parseval_units {n : ℕ} [NeZero n] (f : ZMod n → ℂ)
    (hmean : ((n.totient : ℂ)⁻¹) * ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), f u = 1) :
    ((n.totient : ℝ)⁻¹) * ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), ‖f u - 1‖ ^ 2 =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
        ‖fourierCoeffUnits f χ‖ ^ 2 := by
  let g : ZMod n → ℂ := fun u => f u - 1
  have htot_ne : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have hfg : ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 → fourierCoeffUnits g χ = fourierCoeffUnits f χ := fun χ hχ => by
    unfold fourierCoeffUnits g; congr 1
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, MulChar.sum_eq_zero_of_ne_one hχ, sub_zero]
  have hcard : (Finset.univ.filter (fun x : ZMod n => IsUnit x)).card = n.totient := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt u),
        ((ZMod.isUnit_iff_coprime u.val n).mp (by simpa using (Finset.mem_filter.mp hu).2)).symm⟩
    · intro u₁ _ u₂ _ h; exact ZMod.val_injective n h
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hlt, hcop⟩
      exact ⟨(k : ZMod n), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime k n).mpr hcop.symm⟩,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)⟩
  have h1 : fourierCoeffUnits g 1 = 0 := by
    unfold fourierCoeffUnits g
    rw [sum_mul_oneChar, Finset.sum_sub_distrib, mul_sub, hmean, Finset.sum_const, nsmul_eq_mul,
        mul_one, hcard, inv_mul_cancel₀ htot_ne, sub_self]
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hparseval_g : (∑ χ : DirichletCharacter ℂ n, ((‖fourierCoeffUnits g χ‖ ^ 2 : ℝ) : ℂ)) =
      ((n.totient : ℂ)⁻¹) * ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x),
        ((‖g u‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hsq]
    have hexp : ∑ χ : DirichletCharacter ℂ n, fourierCoeffUnits g χ * star (fourierCoeffUnits g χ) =
        ((n.totient : ℂ)⁻¹) ^ 2 * ∑ u : ZMod n, ∑ v : ZMod n,
          (g u * star (g v)) * ∑ χ : DirichletCharacter ℂ n, χ u * star (χ v) := by
      unfold fourierCoeffUnits
      simp_rw [star_mul, star_sum, star_inv₀, Complex.star_def, Complex.conj_natCast]
      have hterm : ∀ χ : DirichletCharacter ℂ n,
          ((n.totient : ℂ)⁻¹ * ∑ u : ZMod n, g u * χ u) *
            ((∑ v : ZMod n, starRingEnd ℂ (g v * χ v)) * (n.totient : ℂ)⁻¹) =
          ((n.totient : ℂ)⁻¹) ^ 2 * ∑ u : ZMod n, ∑ v : ZMod n,
            (g u * starRingEnd ℂ (g v)) * (χ u * starRingEnd ℂ (χ v)) := fun χ => by
        rw [show ((n.totient : ℂ)⁻¹ * ∑ u : ZMod n, g u * χ u) *
              ((∑ v : ZMod n, starRingEnd ℂ (g v * χ v)) * (n.totient : ℂ)⁻¹) =
            ((n.totient : ℂ)⁻¹) ^ 2 * ((∑ u : ZMod n, g u * χ u) *
              (∑ v : ZMod n, starRingEnd ℂ (g v) * starRingEnd ℂ (χ v))) by
          simp_rw [map_mul]; ring]
        congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      calc ∑ χ : DirichletCharacter ℂ n,
              ((n.totient : ℂ)⁻¹ * ∑ u : ZMod n, g u * χ u) *
                ((∑ v : ZMod n, starRingEnd ℂ (g v * χ v)) * (n.totient : ℂ)⁻¹)
          = ((n.totient : ℂ)⁻¹) ^ 2 * ∑ χ : DirichletCharacter ℂ n, ∑ u : ZMod n, ∑ v : ZMod n,
              (g u * starRingEnd ℂ (g v)) * (χ u * starRingEnd ℂ (χ v)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ => hterm χ
        _ = ((n.totient : ℂ)⁻¹) ^ 2 * ∑ u : ZMod n, ∑ v : ZMod n,
              (g u * starRingEnd ℂ (g v)) * ∑ χ : DirichletCharacter ℂ n, χ u * starRingEnd ℂ (χ v) := by
                congr 1; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    have hinner : ∑ u : ZMod n, ∑ v : ZMod n,
        (g u * star (g v)) * ∑ χ : DirichletCharacter ℂ n, χ u * star (χ v) =
        ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), (g u * star (g u)) * (n.totient : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun x : ZMod n => IsUnit x)))
        (fun u _ hu => Finset.sum_eq_zero fun _ _ => by
          rw [Finset.sum_eq_zero fun χ _ => by
            rw [MulChar.map_nonunit χ (fun hx => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)),
                zero_mul], mul_zero])]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : IsUnit u := (Finset.mem_filter.mp hu).2
      rw [Finset.sum_eq_single u]
      · congr 1
        calc ∑ χ : DirichletCharacter ℂ n, χ u * star (χ u)
            = ∑ χ : DirichletCharacter ℂ n, χ u⁻¹ * χ u :=
                Finset.sum_congr rfl fun χ _ => by rw [dirichletChar_inv_eq_star χ hu', mul_comm]
          _ = (n.totient : ℂ) := by simp [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu']
      · intro v _ hne
        have h0 : ∑ χ : DirichletCharacter ℂ n, χ u * star (χ v) = 0 := by
          by_cases hv : IsUnit v
          · calc ∑ χ : DirichletCharacter ℂ n, χ u * star (χ v)
                = ∑ χ : DirichletCharacter ℂ n, χ v⁻¹ * χ u :=
                    Finset.sum_congr rfl fun χ _ => by rw [dirichletChar_inv_eq_star χ hv, mul_comm]
              _ = 0 := by rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hv]; simp [hne]
          · exact Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hv, star_zero, mul_zero]
        rw [h0, mul_zero]
      · simp
    rw [hexp, hinner, ← Finset.sum_mul]; field_simp [htot_ne]
  have hr := congrArg Complex.re hparseval_g
  simp only [Complex.re_sum, Complex.ofReal_re] at hr
  have hre_rhs : ((n.totient : ℂ)⁻¹ *
      ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), ((‖g u‖ ^ 2 : ℝ) : ℂ)).re =
      (n.totient : ℝ)⁻¹ * ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), ‖g u‖ ^ 2 := by
    rw [show ((n.totient : ℂ)⁻¹) = (((n.totient : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_rhs] at hr
  rw [← hr, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ n)),
      h1, norm_zero, sq, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun χ hχ => by rw [hfg χ (Finset.mem_erase.mp hχ).1]

/-- **Exact `ℓ¹` Fourier lower-bound obstruction:** whenever a mean-1 ratio `f` takes value `≤ ε`
at some unit `u`, its non-principal Dirichlet `ℓ¹` sum is at least `1 - ε`. -/
theorem l1_fourier_lower_bound_of_min {n : ℕ} [NeZero n] (f : ZMod n → ℝ)
    (hmean : ((n.totient : ℂ)⁻¹) * ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), (f u : ℂ) = 1)
    {u : ZMod n} (hu : IsUnit u) {ε : ℝ} (hmin : f u ≤ ε) :
    1 - ε ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
      ‖fourierCoeffUnits (fun x => (f x : ℂ)) χ‖ := by
  have hinv := fourier_inversion_units (fun x => (f x : ℂ)) hu
  have h1 : fourierCoeffUnits (fun x => (f x : ℂ)) 1 = 1 := by
    unfold fourierCoeffUnits; rw [sum_mul_oneChar]; exact hmean
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ n)),
      h1, MulChar.one_apply hu, star_one, one_mul] at hinv
  have hdiff : 1 - f u ≤ ‖((f u : ℂ) - 1)‖ :=
    (show 1 - f u ≤ |f u - 1| by linarith [neg_le_abs (f u - 1)]).trans_eq
      (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
  calc 1 - ε ≤ 1 - f u := by linarith
    _ ≤ ‖((f u : ℂ) - 1)‖ := hdiff
    _ = ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
          star (χ u) * fourierCoeffUnits (fun x => (f x : ℂ)) χ‖ := by
          congr 1; exact (eq_sub_of_add_eq' hinv.symm).symm
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
          ‖star (χ u) * fourierCoeffUnits (fun x => (f x : ℂ)) χ‖ := norm_sum_le _ _
    _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
          ‖fourierCoeffUnits (fun x => (f x : ℂ)) χ‖ :=
          Finset.sum_congr rfl fun χ _ => by
            rw [norm_mul, norm_star, dirichletChar_norm_eq_one_of_isUnit χ hu, one_mul]

end

end CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoBase

-- APAF Bioinformatics | FixedSumSuffixConvolutionAndCharSpectrumNoGoBase.lean | Approved | 2026-12-27
