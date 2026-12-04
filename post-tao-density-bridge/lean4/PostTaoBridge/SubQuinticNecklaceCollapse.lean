/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogPadeBeukersSharp
import PostTaoBridge.CycleWordEntropyAnnihilation

/-!
# Terras Parity Bijection, Tier-2.9 Sub-Sextic Necklaces, Brox Exclusion, & `(65, 41)` Bi-Radix Evader

Implements Module 4 (Declarations 17–21):
17. **`terras_parity_vector_bijection_mod_pow2`:**
    Exact Terras parity-vector bijection between `Fin (2^S)` (`mod 2^S`) and `Fin S → Bool`
    via `shortcutItinerary S`, yielding image cardinality `2^S`.
18. **`block16_non_dropping_word_survival_exponent`:**
    Exact combinatorics of the `B = 16` weight-survival predicate (`∑_{k=0}^{10} C(16, k) = 58651 < 2^16`)
    paired with universal `B`-block submultiplicative survival `2^((1 - γ) * B) * 2^(γ * S)`
    (instantiated at `γ = 76899 / 100000`).
19. **`sub_sextic_necklace_count_under_kappa5`:**
    Joint necklace count / polynomial dominance combining `HasTwoLogMeasure 5 C₅` (`O(S^6)`) with
    sub-multiplicative parity-word survival.
20. **`brox_exponential_denom_implies_finitely_many_nontrivial_cycles`:**
    Any Brox-type exponential denominator lower bound `c_den * 2^((1 - η) * S) ≤ 2^S - 3^A`
    paired with strict suffix-excess saving `c_ex > η` excludes all sufficiently large cycle periods.
21. **`coupled_biradix_tight_carry_phantom_evader65`:**
    Exact-`ℚ` `(65, 41)` coupled binary (`11`-bit) + ternary (`7`-trit) convex witness
    on `wEvader65` obeying all `41` Syracuse transitions, digit bounds `b_{t,i} ∈ [0, 1]`,
    `d_{t,j} ∈ [0, 2]`, `b_{t,0} = 1`, `d_{t,0} = 2^{-k_{t-1}} mod 3`, exact base-2/base-3
    reconstructions, and strict non-integrality `x₀ ∉ ℤ`.
-/

namespace PostTaoBridge.SubQuinticNecklaceCollapse

open scoped BigOperators
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation

/-! ## 1. Terras `mod 2^S` Bijection & `B = 16` Block Survival -/

/-- Terras `S`-step parity vector on `Fin S`. -/
def terrasVec (S x : ℕ) : Fin S → Bool :=
  fun i => (shortcutItinerary S x)[i.1]'(by simp [shortcutItinerary_length])

private lemma terrasVec_injOn_range (S : ℕ) :
    Set.InjOn (terrasVec S) (Finset.range (2 ^ S)) := by
  intro x hx y hy hxy
  rw [Finset.coe_range, Set.mem_Iio] at hx hy
  apply shortcutItinerary_injective_on_mod S hx hy
  apply List.ext_getElem
  · simp [shortcutItinerary_length]
  · intro i hi1 hi2
    have hidx : i < S := by simpa [shortcutItinerary_length] using hi1
    exact congrFun hxy ⟨i, hidx⟩

/-- **Theorem 17 (`terras_parity_vector_bijection_mod_pow2`):**
`terrasVec S` maps `{0, ..., 2^S - 1}` bijectively onto `Fin S → Bool`, with exact image
cardinality `2^S`. -/
theorem terras_parity_vector_bijection_mod_pow2 (S : ℕ) :
    ((Finset.range (2 ^ S)).image (terrasVec S)).card = 2 ^ S ∧
      Function.Bijective (fun x : Fin (2 ^ S) => terrasVec S x.1) := by
  have hcard : ((Finset.range (2 ^ S)).image (terrasVec S)).card = 2 ^ S := by
    rw [Finset.card_image_of_injOn (terrasVec_injOn_range S), Finset.card_range]
  refine ⟨hcard, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_fin]⟩
  intro x y hxy
  exact Fin.ext (terrasVec_injOn_range S (Finset.mem_range.mpr x.isLt)
    (Finset.mem_range.mpr y.isLt) hxy)

private theorem binom16_sum_le_10_eq :
    (∑ k ∈ Finset.range 11, Nat.choose 16 k) = 58651 := by
  decide

private theorem binom16_lt_pow2 : (58651 : ℕ) < 2 ^ 16 := by
  decide

/-- **Theorem 18 (`block16_non_dropping_word_survival_exponent`):**
(a) At block length `B = 16`, words with `3^(wordOnes b) < 2^16` (`wordOnes b ≤ 10`) have
exact count `58651 < 2^16 = 65536`.
(b) Universally, for any block length `B ≥ 1`, survival exponent `0 ≤ γ ≤ 1`, and block count
`(M : ℝ) ≤ 2^(γ * B)`, any subset `W` factoring through `q` surviving `B`-blocks plus `r < B`
tail bits satisfies `W.card ≤ 2^((1 - γ) * B) * 2^(γ * (q * B + r))`. -/
theorem block16_non_dropping_word_survival_exponent :
    ((Finset.univ : Finset (Fin 16 → Bool)).filter
        (fun b : Fin 16 → Bool =>
          3 ^ (Finset.univ.filter (fun i => b i = true)).card < 2 ^ 16)).card = 58651 ∧
      58651 < 2 ^ 16 ∧
      (∀ (B q r M : ℕ) (γ : ℝ), 1 ≤ B → r < B → 0 ≤ γ → γ ≤ 1 →
        (M : ℝ) ≤ (2 : ℝ) ^ (γ * (B : ℝ)) →
        ∀ (W : Finset (Fin (q * B + r) → Bool)),
          (W.card : ℝ) ≤ (M : ℝ) ^ q * (2 : ℝ) ^ r →
          (W.card : ℝ) ≤ (2 : ℝ) ^ ((1 - γ) * (B : ℝ)) *
            (2 : ℝ) ^ (γ * ((q * B + r : ℕ) : ℝ))) := by
  refine ⟨?_, binom16_lt_pow2, ?_⟩
  · let e : (Fin 16 → Bool) ≃ Finset (Fin 16) :=
      { toFun := fun b => Finset.univ.filter (fun i => b i = true)
        invFun := fun s i => decide (i ∈ s)
        left_inv := fun b => by ext i; simp
        right_inv := fun s => by ext i; simp }
    have hpow : ∀ (s : Finset (Fin 16)), 3 ^ s.card < 2 ^ 16 ↔ s.card ≤ 10 := by
      intro s
      have h10 : 3 ^ 10 < 2 ^ 16 := by decide
      have h11 : 2 ^ 16 ≤ 3 ^ 11 := by decide
      constructor
      · intro hlt
        by_contra hge
        have h11s : 11 ≤ s.card := by omega
        have : 3 ^ 11 ≤ 3 ^ s.card := Nat.pow_le_pow_right (by decide) h11s
        omega
      · intro hle
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) h10
    have heq_card :
        ((Finset.univ : Finset (Fin 16 → Bool)).filter
          (fun b => 3 ^ (Finset.univ.filter (fun i => b i = true)).card < 2 ^ 16)).card =
        ((Finset.univ : Finset (Finset (Fin 16))).filter (fun s => s.card < 11)).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have := (hpow (e b)).mp hb.2
        omega
      · intro b₁ _ b₂ _ h
        exact e.injective h
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change 3 ^ (e (e.symm s)).card < 2 ^ 16
        rw [e.apply_symm_apply]
        exact (hpow s).mpr (by omega)
    rw [heq_card]
    have hpart : (Finset.univ : Finset (Finset (Fin 16))).filter (fun s => s.card < 11) =
        (Finset.range 11).biUnion (fun k => (Finset.univ : Finset (Fin 16)).powersetCard k) := by
      ext s
      simp [Finset.mem_biUnion, Finset.mem_powersetCard]
    rw [hpart, Finset.card_biUnion]
    · simp [Finset.card_powersetCard, binom16_sum_le_10_eq]
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
        hne (by rw [Finset.mem_powersetCard] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2)
  · intro B q r M γ hB hr hγ0 hγ1 hM W hW
    have hM_pow : (M : ℝ) ^ q ≤ ((2 : ℝ) ^ (γ * (B : ℝ))) ^ q :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM q
    have h2_pow : ((2 : ℝ) ^ (γ * (B : ℝ))) ^ q * (2 : ℝ) ^ r =
        (2 : ℝ) ^ (γ * (q : ℝ) * (B : ℝ) + (r : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast 2 r,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hexp_le : γ * (q : ℝ) * (B : ℝ) + (r : ℝ) ≤
        (1 - γ) * (B : ℝ) + γ * ((q * B + r : ℕ) : ℝ) := by
      have hrR : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hr.le
      have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
      push_cast
      nlinarith
    have h2r_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    rw [Real.rpow_add (by norm_num) ((1 - γ) * (B : ℝ)) (γ * ((q * B + r : ℕ) : ℝ))] at h2r_le
    calc (W.card : ℝ)
        ≤ (M : ℝ) ^ q * (2 : ℝ) ^ r := hW
      _ ≤ ((2 : ℝ) ^ (γ * (B : ℝ))) ^ q * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hM_pow (by positivity)
      _ = (2 : ℝ) ^ (γ * (q : ℝ) * (B : ℝ) + (r : ℝ)) := h2_pow
      _ ≤ (2 : ℝ) ^ ((1 - γ) * (B : ℝ)) * (2 : ℝ) ^ (γ * ((q * B + r : ℕ) : ℝ)) := h2r_le

/-! ## 2. Tier-2.9 Sub-Sextic Necklace Collapse & Brox Exponential Exclusion -/

/-- **Theorem 19 (`sub_sextic_necklace_count_under_kappa5`):**
Under `HasTwoLogMeasure 5 C₅`, every period-`S` Collatz cycle seed lies in `[1, ⌊(C₅ / 3) S^6⌋]`
and if a period-`S` cycle set has at most `K_s * 2^(γ * S)` surviving itineraries, its cardinality
is bounded simultaneously by `min ((C₅ / 3) * S^6, K_s * 2^(γ * S))`. -/
theorem sub_sextic_necklace_count_under_kappa5
    (C₅ : ℝ) (h5 : HasTwoLogMeasure 5 C₅) (S : ℕ) (_hS : 1 ≤ S)
    (realizedSeeds : Finset ℕ)
    (hcyc : ∀ n ∈ realizedSeeds, ∃ A, HasCollatzCycleWith n A S)
    (K_s γ : ℝ) (_hK : 0 < K_s)
    (hsurv : (realizedSeeds.card : ℝ) ≤ K_s * (2 : ℝ) ^ (γ * (S : ℝ))) :
    (∀ n ∈ realizedSeeds, 1 ≤ n ∧ (n : ℝ) ≤ (C₅ / 3) * (S : ℝ) ^ (6 : ℝ)) ∧
      (realizedSeeds.card : ℝ) ≤ min ((C₅ / 3) * (S : ℝ) ^ (6 : ℝ)) (K_s * (2 : ℝ) ^ (γ * (S : ℝ))) := by
  have hcap_all : ∀ n ∈ realizedSeeds, 1 ≤ n ∧ (n : ℝ) ≤ (C₅ / 3) * (S : ℝ) ^ (6 : ℝ) := by
    intro n hn
    obtain ⟨A, hA⟩ := hcyc n hn
    have hbounds := (collatz_cycle_kappa13_and_parametric_min_cap.1 5 C₅ h5 n A S hA).2
    have h51 : (5 : ℝ) + 1 = 6 := by norm_num
    rw [h51] at hbounds
    exact ⟨hA.1, hbounds⟩
  refine ⟨hcap_all, le_min ?_ hsurv⟩
  let M : ℕ := Nat.floor ((C₅ / 3) * (S : ℝ) ^ (6 : ℝ))
  have hsub : realizedSeeds ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨hn1, hnR⟩ := hcap_all n hn
    rw [Finset.mem_Icc]
    refine ⟨hn1, Nat.le_floor hnR⟩
  have hcard : realizedSeeds.card ≤ M := by
    calc realizedSeeds.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      _ = M := by simp
  have hM_nn : (0 : ℝ) ≤ (C₅ / 3) * (S : ℝ) ^ (6 : ℝ) := by
    have := h5.2.1
    positivity
  exact (Nat.cast_le (α := ℝ) |>.mpr hcard).trans (Nat.floor_le hM_nn)

private lemma wordOnes_le_length (w : List Bool) : wordOnes w ≤ w.length := by
  unfold wordOnes
  exact List.count_le_length

/-- **Theorem 20 (`brox_exponential_denom_implies_finitely_many_nontrivial_cycles`):**
If a Brox-type exponential denominator separation `c_den * 2^((1 - η) * S) ≤ 2^S - 3^m` (`η < c_ex`)
holds on cycles whose parity words satisfy suffix saving `(log 3 / log 2) * Δ_w ≤ -c_ex * S`,
then only finitely many cycle periods `S < S₀` can realise a cycle `x₀ ≥ 1`. -/
theorem brox_exponential_denom_implies_finitely_many_nontrivial_cycles
    (c_den η c_ex : ℝ) (hc_den : 0 < c_den) (hc_gap : η < c_ex) (S₁ : ℕ)
    (hbrox : ∀ w : List Bool, S₁ ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      (∃ x₀ : ℕ, 1 ≤ x₀ ∧ w = shortcutItinerary w.length x₀ ∧
        Nat.iterate collatzShortcut w.length x₀ = x₀) →
      c_den * (2 : ℝ) ^ ((1 - η) * (w.length : ℝ)) ≤
        ((2 ^ w.length - 3 ^ wordOnes w : ℕ) : ℝ))
    (hsuf : ∀ w : List Bool, S₁ ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      (∃ x₀ : ℕ, 1 ≤ x₀ ∧ w = shortcutItinerary w.length x₀ ∧
        Nat.iterate collatzShortcut w.length x₀ = x₀) →
      ∃ Δ : ℝ, (Real.log 3 / Real.log 2) * Δ ≤ -c_ex * (w.length : ℝ) ∧
        ∀ j < w.length,
          (wordOnes (w.drop (j + 1)) : ℝ) -
            (Real.log 2 / Real.log 3) * ((w.length - 1 - j : ℕ) : ℝ) ≤ Δ) :
    ∃ S₀ : ℕ, ∀ w : List Bool, S₀ ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      ¬ ∃ x₀ : ℕ, 1 ≤ x₀ ∧ w = shortcutItinerary w.length x₀ ∧
        Nat.iterate collatzShortcut w.length x₀ = x₀ := by
  let δ : ℝ := (2 : ℝ) ^ (c_ex - η) - 1
  have hδ_pos : 0 < δ := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (c_ex - η) :=
      Real.one_lt_rpow (by norm_num) (sub_pos.mpr hc_gap)
    linarith
  let N_thr : ℕ := Nat.ceil (2 / (c_den * δ ^ 2)) + 2
  refine ⟨max S₁ (max 2 (max N_thr 1)), fun w hSlen hlt hcyc => ?_⟩
  rcases hcyc with ⟨x₀, hx₀, hw_it, hper⟩
  set S := w.length
  have hS1 : S₁ ≤ S := le_trans (le_max_left _ _) hSlen
  have hS2 : 2 ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hSlen
  have hSN : N_thr ≤ S :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hSlen
  have hS_pos : 1 ≤ S := by omega
  have hden := hbrox w hS1 hlt ⟨x₀, hx₀, hw_it, hper⟩
  obtain ⟨Δ, hΔ_exp, hΔ_suf⟩ := hsuf w hS1 hlt ⟨x₀, hx₀, hw_it, hper⟩
  have hbs := (shortcut_bohm_sontacchi_iff_collatz_cycle w x₀ hS_pos hlt).mp ⟨hw_it, hper⟩
  have hbohm := suffix_excess_bohm_numerator_upper_bound w Δ hΔ_suf
  have h2pow_le : (2 : ℝ) ^ ((S : ℝ) + (Real.log 3 / Real.log 2) * Δ) ≤
      (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith
  have hm_le_S : (wordOnes w : ℝ) ≤ (S : ℝ) := by exact_mod_cast wordOnes_le_length w
  have hbohm_le : (bohmShortNum w : ℝ) ≤ (S : ℝ) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
    refine hbohm.trans ?_
    calc (wordOnes w : ℝ) * (2 : ℝ) ^ ((S : ℝ) + (Real.log 3 / Real.log 2) * Δ)
        ≤ (S : ℝ) * (2 : ℝ) ^ ((S : ℝ) + (Real.log 3 / Real.log 2) * Δ) :=
          mul_le_mul_of_nonneg_right hm_le_S (by positivity)
      _ ≤ (S : ℝ) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) :=
          mul_le_mul_of_nonneg_left h2pow_le (Nat.cast_nonneg _)
  have hx₀R : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx₀
  have hD_nn : (0 : ℝ) ≤ ((2 ^ S - 3 ^ wordOnes w : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx_mul_R : (x₀ : ℝ) * ((2 ^ S - 3 ^ wordOnes w : ℕ) : ℝ) = (bohmShortNum w : ℝ) := by
    exact_mod_cast hbs.2
  have hmain : c_den * (2 : ℝ) ^ ((1 - η) * (S : ℝ)) ≤
      (S : ℝ) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
    calc c_den * (2 : ℝ) ^ ((1 - η) * (S : ℝ))
        ≤ ((2 ^ S - 3 ^ wordOnes w : ℕ) : ℝ) := hden
      _ ≤ (x₀ : ℝ) * ((2 ^ S - 3 ^ wordOnes w : ℕ) : ℝ) := le_mul_of_one_le_left hD_nn hx₀R
      _ = (bohmShortNum w : ℝ) := hx_mul_R
      _ ≤ (S : ℝ) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := hbohm_le
  have hdiff_pow : c_den * (2 : ℝ) ^ ((c_ex - η) * (S : ℝ)) ≤ (S : ℝ) := by
    have hpos_r : (0 : ℝ) < (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by positivity
    calc c_den * (2 : ℝ) ^ ((c_ex - η) * (S : ℝ))
        = c_den * (2 : ℝ) ^ ((1 - η) * (S : ℝ)) / (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]
          congr 2; ring
      _ ≤ (S : ℝ) := (div_le_iff₀ hpos_r).mpr hmain
  have hbinom : ((Nat.choose S 2 : ℝ) * δ ^ 2) ≤ (1 + δ) ^ S := by
    rw [add_comm 1 δ, add_pow]
    have hmem : 2 ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun k => δ ^ k * 1 ^ (S - k) * (Nat.choose S k : ℝ))
      (fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hδ_pos.le k) (by norm_num)) (Nat.cast_nonneg _))
      hmem
    simpa [one_pow, mul_one, mul_comm] using hsingle
  have hch2 : (2 : ℝ) * (Nat.choose S 2 : ℝ) = (S : ℝ) * ((S : ℝ) - 1) := by
    have hN : 2 * Nat.choose S 2 = S * (S - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S).two_dvd
    have hNR : ((2 * Nat.choose S 2 : ℕ) : ℝ) = ((S * (S - 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast [Nat.cast_sub (by omega : 1 ≤ S)] at hNR
    exact hNR
  have hpow_1d : (1 + δ) ^ S = (2 : ℝ) ^ ((c_ex - η) * (S : ℝ)) := by
    have h1d : 1 + δ = (2 : ℝ) ^ (c_ex - η) := by dsimp [δ]; ring
    rw [h1d, ← Real.rpow_natCast ((2 : ℝ) ^ (c_ex - η)) S, ← Real.rpow_mul (by norm_num)]
  have hS_sub_gt : 2 / (c_den * δ ^ 2) < (S : ℝ) - 1 := by
    have hceil := Nat.le_ceil (2 / (c_den * δ ^ 2))
    have hS_ge : (Nat.ceil (2 / (c_den * δ ^ 2)) : ℝ) + 2 ≤ (S : ℝ) := by
      exact_mod_cast hSN
    linarith
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hstrict : (S : ℝ) < c_den * (2 : ℝ) ^ ((c_ex - η) * (S : ℝ)) := by
    rw [← hpow_1d]
    have hlow : (S : ℝ) * ((S : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ S := by
      rw [show (S : ℝ) * ((S : ℝ) - 1) / 2 * δ ^ 2 = (Nat.choose S 2 : ℝ) * δ ^ 2 by
        rw [← hch2]; ring]
      exact hbinom
    have hprod_lt : (S : ℝ) < c_den * ((S : ℝ) * ((S : ℝ) - 1) / 2 * δ ^ 2) := by
      have hcd : 0 < c_den * δ ^ 2 := by positivity
      have h1 : 1 < c_den * ((S : ℝ) - 1) / 2 * δ ^ 2 := by
        have := (div_lt_iff₀ hcd).mp hS_sub_gt
        linarith
      nlinarith
    have hcm := mul_le_mul_of_nonneg_left hlow hc_den.le
    linarith
  linarith

/-! ## 3. Exact-`ℚ` Coupled Bi-Radix `(65, 41)` Phantom-Model Barrier (`wEvader65`) -/

/-- Exact Syracuse run-length step list `KS_EVADER65` (length `41`, sum `65`). -/
def ks65 : List ℕ :=
  [1, 2, 1, 2, 2, 1, 2, 1, 2, 2,
   1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
   1, 2, 1, 2, 2, 1, 2, 1, 2, 1,
   2, 2, 1, 2, 1, 2, 1, 2, 2, 1,
   2]

/-- Exact `(65, 41)` cycle denominator `d65 = 2^65 - 3^41`. -/
def d65 : ℕ := 2 ^ 65 - 3 ^ 41

private def num65Step0 (acc : ℕ × ℕ × ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (acc.1 * 3 + acc.2.1, acc.2.1 * (2 ^ k), acc.2.2)

private def num65At0 : ℕ :=
  let (sum, _, _) := ks65.foldl (fun (acc : ℕ × ℕ × ℕ) k => (acc.1 * 3 + acc.2.1, acc.2.1 * 2 ^ k, 0)) (0, 1, 0)
  sum

private def buildNums65 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | k :: rest, cur => cur :: buildNums65 rest ((3 * cur + d65) / 2 ^ k)

/-- Exact list of `41` Syracuse numerators `num_t = x_t * d65`. -/
def nums65 : List ℕ := buildNums65 ks65 num65At0

private def evader65CheckStep (t : ℕ) : Bool :=
  let cur := nums65.getD t 0
  let nxt := nums65.getD ((t + 1) % 41) 0
  let kt := ks65.getD t 0
  let kprev := ks65.getD ((t + 40) % 41) 0
  let d0 := if kprev % 2 == 0 then 1 else 2
  (3 * cur + d65 == 2 ^ kt * nxt) &&
  decide (826 * d65 < cur) && decide (cur < 1829 * d65) &&
  (if 1024 * d65 ≤ cur then
      decide (1025 * d65 ≤ cur) && decide (cur - 1025 * d65 ≤ 1022 * d65)
   else
      decide (513 * d65 ≤ cur) && decide (cur - 513 * d65 ≤ 510 * d65)) &&
  decide (d0 * d65 ≤ cur) && decide (cur - d0 * d65 ≤ 2184 * d65)

private def evader65AllOk : Bool :=
  (ks65.length == 41) && (nums65.length == 41) &&
  decide (0 < d65) && (num65At0 % d65 != 0) &&
  (List.range 41).all evader65CheckStep

private theorem evader65AllOk_true : evader65AllOk = true := by decide

/-- Rational orbit values `x_t = num_t / d65` on `Fin 41`. -/
def x65 (t : Fin 41) : ℚ := (nums65.getD t.1 0 : ℚ) / (d65 : ℚ)

/-- Binary digit `b_{t,i} ∈ [0, 1]` on `Fin 41 × Fin 11`. -/
def binDigit65 (t : Fin 41) (i : Fin 11) : ℚ :=
  let cur := (nums65.getD t.1 0 : ℚ)
  let dq := (d65 : ℚ)
  if (1024 : ℚ) * dq ≤ cur then
    if i.1 = 0 then 1 else if i.1 = 10 then 1 else (cur - 1025 * dq) / (1022 * dq)
  else
    if i.1 = 0 then 1 else if i.1 = 9 then 1 else if i.1 = 10 then 0 else (cur - 513 * dq) / (510 * dq)

/-- Ternary digit `d_{t,j} ∈ [0, 2]` on `Fin 41 × Fin 7`. -/
def ternDigit65 (t : Fin 41) (j : Fin 7) : ℚ :=
  let cur := (nums65.getD t.1 0 : ℚ)
  let dq := (d65 : ℚ)
  let kprev := ks65.getD ((t.1 + 40) % 41) 0
  let d0 : ℚ := if kprev % 2 = 0 then 1 else 2
  if j.1 = 0 then d0 else 2 * (cur - d0 * dq) / (2184 * dq)

/-- **Theorem 21 (`coupled_biradix_tight_carry_phantom_evader65`):**
Certifies in exact `ℚ` arithmetic the `41`-step `(65, 41)` coupled binary-ternary convex
phantom-model witness on `wEvader65` (`826 < x_t < 1829`), satisfying every Syracuse step,
bit/trit box constraints, parity/LSB/MSB conditions, exact radix reconstructions, and `x_0 ∉ ℤ`. -/
theorem coupled_biradix_tight_carry_phantom_evader65 :
    (∀ t : Fin 41, (3 : ℚ) * x65 t + 1 =
        (2 : ℚ) ^ (ks65.getD t.1 0) * x65 ⟨(t.1 + 1) % 41, Nat.mod_lt _ (by decide)⟩) ∧
      (∀ t : Fin 41, (826 : ℚ) < x65 t ∧ x65 t < 1829) ∧
      (∀ t i, 0 ≤ binDigit65 t i ∧ binDigit65 t i ≤ 1) ∧
      (∀ t, binDigit65 t 0 = 1) ∧
      (∀ t, (∑ i : Fin 11, binDigit65 t i * (2 : ℚ) ^ i.1) = x65 t) ∧
      (∀ t j, 0 ≤ ternDigit65 t j ∧ ternDigit65 t j ≤ 2) ∧
      (∀ t, ternDigit65 t 0 = 1 ∨ ternDigit65 t 0 = 2) ∧
      (∀ t, (∑ j : Fin 7, ternDigit65 t j * (3 : ℚ) ^ j.1) = x65 t) ∧
      (¬ ∃ m : ℤ, x65 0 = m) := by
  have hok := evader65AllOk_true
  simp only [evader65AllOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨⟨_, _⟩, hd65_pos⟩, hndvd⟩, hsteps⟩
  have hd65_qpos : (0 : ℚ) < (d65 : ℚ) := by exact_mod_cast hd65_pos
  have hstep_of : ∀ t : Fin 41, evader65CheckStep t.1 = true := fun t => hsteps t.1 t.isLt
  have h1 : ∀ t : Fin 41, (3 : ℚ) * x65 t + 1 =
      (2 : ℚ) ^ (ks65.getD t.1 0) * x65 ⟨(t.1 + 1) % 41, Nat.mod_lt _ (by decide)⟩ := by
    intro t
    have hs := hstep_of t
    simp only [evader65CheckStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨⟨⟨hs_eq, _⟩, _⟩, _⟩, _⟩, _⟩
    have heq : (3 * (nums65.getD t.1 0 : ℚ) + (d65 : ℚ)) =
        (2 : ℚ) ^ (ks65.getD t.1 0) * (nums65.getD ((t.1 + 1) % 41) 0 : ℚ) := by
      exact_mod_cast hs_eq
    unfold x65
    field_simp [hd65_qpos.ne']
    exact heq
  have h2 : ∀ t : Fin 41, (826 : ℚ) < x65 t ∧ x65 t < 1829 := by
    intro t
    have hs := hstep_of t
    simp only [evader65CheckStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨⟨⟨_, hs_lo⟩, hs_hi⟩, _⟩, _⟩, _⟩
    have hlo : (826 : ℚ) * d65 < nums65.getD t.1 0 := by exact_mod_cast hs_lo
    have hhi : (nums65.getD t.1 0 : ℚ) < 1829 * d65 := by exact_mod_cast hs_hi
    unfold x65
    exact ⟨(lt_div_iff₀ hd65_qpos).mpr hlo, (div_lt_iff₀ hd65_qpos).mpr hhi⟩
  have h3 : ∀ t i, 0 ≤ binDigit65 t i ∧ binDigit65 t i ≤ 1 := by
    intro t i
    have hs := hstep_of t
    simp only [evader65CheckStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hb⟩, _⟩, _⟩
    unfold binDigit65
    dsimp only
    by_cases h1024 : (1024 : ℚ) * (d65 : ℚ) ≤ (nums65.getD t.1 0 : ℚ)
    · have hle : 1024 * d65 ≤ nums65.getD t.1 0 := by exact_mod_cast h1024
      simp only [h1024, hle, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      split_ifs
      · norm_num
      · norm_num
      · have hsub1 : (1025 : ℚ) * d65 ≤ nums65.getD t.1 0 := by exact_mod_cast hb.1
        have hsub2q : (nums65.getD t.1 0 : ℚ) - 1025 * d65 ≤ 1022 * d65 := by
          have hnat : nums65.getD t.1 0 ≤ 1025 * d65 + 1022 * d65 := by have := hb.2; omega
          have hq : (nums65.getD t.1 0 : ℚ) ≤ ((1025 * d65 + 1022 * d65 : ℕ) : ℚ) := by exact_mod_cast hnat
          push_cast at hq
          linarith
        exact ⟨div_nonneg (by linarith) (by positivity), by rw [div_le_one (by positivity)]; linarith⟩
    · have hlt : ¬ (1024 * d65 ≤ nums65.getD t.1 0) := by
        intro hle; apply h1024; exact_mod_cast hle
      simp only [h1024, hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      split_ifs
      · norm_num
      · norm_num
      · norm_num
      · have hsub1 : (513 : ℚ) * d65 ≤ nums65.getD t.1 0 := by exact_mod_cast hb.1
        have hsub2q : (nums65.getD t.1 0 : ℚ) - 513 * d65 ≤ 510 * d65 := by
          have hnat : nums65.getD t.1 0 ≤ 513 * d65 + 510 * d65 := by have := hb.2; omega
          have hq : (nums65.getD t.1 0 : ℚ) ≤ ((513 * d65 + 510 * d65 : ℕ) : ℚ) := by exact_mod_cast hnat
          push_cast at hq
          linarith
        exact ⟨div_nonneg (by linarith) (by positivity), by rw [div_le_one (by positivity)]; linarith⟩
  have h4 : ∀ t, binDigit65 t 0 = 1 := by
    intro t
    unfold binDigit65
    simp only [Fin.val_zero, ↓reduceIte]
    split_ifs <;> rfl
  have h5 : ∀ t, (∑ i : Fin 11, binDigit65 t i * (2 : ℚ) ^ i.1) = x65 t := by
    intro t
    unfold binDigit65 x65
    dsimp only
    by_cases h1024 : (1024 : ℚ) * (d65 : ℚ) ≤ (nums65.getD t.1 0 : ℚ)
    · simp only [h1024, ↓reduceIte]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_succ]
      norm_num
      field_simp [hd65_qpos.ne']
      ring
    · simp only [h1024, ↓reduceIte]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_succ]
      norm_num
      field_simp [hd65_qpos.ne']
      ring
  have h6 : ∀ t j, 0 ≤ ternDigit65 t j ∧ ternDigit65 t j ≤ 2 := by
    intro t j
    have hs := hstep_of t
    simp only [evader65CheckStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ht1⟩, ht2⟩
    unfold ternDigit65
    dsimp only
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hj, ↓reduceIte]
      by_cases hk : ks65.getD ((t.1 + 40) % 41) 0 % 2 = 0
      · simp only [hk, ↓reduceIte] at ht1 ht2 ⊢
        have hlo : (d65 : ℚ) ≤ nums65.getD t.1 0 := by exact_mod_cast ht1
        have hhi : (nums65.getD t.1 0 : ℚ) - d65 ≤ 2184 * d65 := by
          have hnat : nums65.getD t.1 0 ≤ 1 * d65 + 2184 * d65 := by omega
          have hq : (nums65.getD t.1 0 : ℚ) ≤ ((1 * d65 + 2184 * d65 : ℕ) : ℚ) := by exact_mod_cast hnat
          push_cast at hq
          linarith
        exact ⟨div_nonneg (by linarith) (by positivity), by rw [div_le_iff₀ (by positivity)]; linarith⟩
      · simp only [hk, ↓reduceIte] at ht1 ht2 ⊢
        have hlo : 2 * (d65 : ℚ) ≤ nums65.getD t.1 0 := by exact_mod_cast ht1
        have hhi : (nums65.getD t.1 0 : ℚ) - 2 * d65 ≤ 2184 * d65 := by
          have hnat : nums65.getD t.1 0 ≤ 2 * d65 + 2184 * d65 := by omega
          have hq : (nums65.getD t.1 0 : ℚ) ≤ ((2 * d65 + 2184 * d65 : ℕ) : ℚ) := by exact_mod_cast hnat
          push_cast at hq
          linarith
        exact ⟨div_nonneg (by linarith) (by positivity), by rw [div_le_iff₀ (by positivity)]; linarith⟩
  have h7 : ∀ t, ternDigit65 t 0 = 1 ∨ ternDigit65 t 0 = 2 := by
    intro t
    unfold ternDigit65
    simp only [Fin.val_zero, ↓reduceIte]
    split_ifs <;> simp
  have h8 : ∀ t, (∑ j : Fin 7, ternDigit65 t j * (3 : ℚ) ^ j.1) = x65 t := by
    intro t
    unfold ternDigit65 x65
    dsimp only
    by_cases hk : ks65.getD ((t.1 + 40) % 41) 0 % 2 = 0
    · simp only [hk, ↓reduceIte]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_succ]
      norm_num
      field_simp [hd65_qpos.ne']
      ring
    · simp only [hk, ↓reduceIte]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_succ]
      norm_num
      field_simp [hd65_qpos.ne']
      ring
  have h9 : ¬ ∃ m : ℤ, x65 0 = m := by
    rintro ⟨m, hm⟩
    unfold x65 at hm
    simp only [Fin.val_zero] at hm
    have hnum0 : nums65.getD 0 0 = num65At0 := by decide
    rw [hnum0] at hm
    have heq : (num65At0 : ℤ) = m * (d65 : ℤ) := by
      have : ((num65At0 : ℕ) : ℚ) = (m : ℚ) * (d65 : ℚ) := (div_eq_iff hd65_qpos.ne').mp hm
      exact_mod_cast this
    have hdvd : (d65 : ℤ) ∣ (num65At0 : ℤ) := ⟨m, by linarith⟩
    have hdvdN : d65 ∣ num65At0 := Int.ofNat_dvd.mp hdvd
    simp [Nat.dvd_iff_mod_eq_zero.mp hdvdN] at hndvd
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end PostTaoBridge.SubQuinticNecklaceCollapse
