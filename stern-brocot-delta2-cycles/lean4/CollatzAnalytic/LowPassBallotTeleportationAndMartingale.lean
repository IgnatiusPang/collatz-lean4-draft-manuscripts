/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.ValuationShellCore
import CollatzAnalytic.LowPassFourierCore

/-!
# Low-Pass Vaaler L⁴ Energy, Prepending Teleportation, & Dyadic Martingale (`Track 25A`)

Formalises the post-`DE-0077` `Track 25A` framework on `ZMod (2 ^ L)` (built on `LowPassFourierCore`):

1. **`prepending_disjoint_lift_and_fourier_teleportation`:**
   - Exact physical-space even/odd disjoint lift under bit-0 prepending for any height parameter
     `2 * denH < numH`: `ballotLiftIndH numH denH (L + 1)` splits into `ballotLiftIndH numH (2 * denH) L`
     on even lifts `mulTwoLift L x` and `ballotLiftIndH (3 * numH) (2 * denH) L` on odd lifts
     `oddPrependLift L x = 3⁻¹ * (2x - 1)`.
   - Exact complex Fourier teleportation identity:
     `dftZMod (L + 1) (ballotLiftIndH numH denH (L + 1)) ξ = dftZMod L f₀ (proj ξ) + e(-(ξ * 3⁻¹)) * dftZMod L f₁ (proj (ξ * 3⁻¹))`.
2. **`dyadic_martingale_energy_and_even_step_antipodal_annihilation`:**
   - Exact one-step Parseval odd-frequency energy identity `addEnergy (j+1) g - projAddEnergy (j+1) 1 g / 2 = oddFreqEnergy j g ≥ 0`
     and exact `M`-step dyadic martingale additive-energy telescoping decomposition.
   - Exact even-step antipodal periodicity `ballotLiftInd s₀ L (x + 2^(L-1)) = ballotLiftInd s₀ L x`
     and odd-frequency annihilation `dftZMod L (ballotLiftInd s₀ L) ξ = 0` whenever
     `⌊L log₃ 2⌋ = ⌊(L - 1) log₃ 2⌋`, together with infinitely many such steps `L`.
3. **`low_pass_filtered_l4_energy_threshold_a_reduction`:**
   - Exact low-pass Parseval Cauchy-Schwarz bound and Threshold A reduction (`lowPassL4Energy L M R f < mass^4 / (8 * 2^(L+M))`
     implies `|∑ d, K d * autoZMod L f d| < mass^2 / 2^L` for every `R`-band-limited `2^M`-filtered kernel `K`).
   - Exact exclusion of `DE-0077` high-frequency resonance spikes `R < circDist L ξ → ξ ∉ lowPassFreqs L M R`,
     paired with an explicit `> 2 ^ 27` scale witness (`L₀ = 30, M₀ = 10, R₀ = 4096`).
-/

namespace CollatzAnalytic.LowPassBallotTeleportationAndMartingale

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore

export CollatzAnalytic.LowPassFourierCore
  (eZMod dftZMod ballotValidH ballotLiftIndH prependWord mulTwoLift oddPrependLift
   projTower oddFreqEnergy circDist lowPassFreqs IsLowPassFiltered lowPassL4Energy)

/-! ## 1. Principal Declaration 1: Prepending Disjoint Lift & Fourier Teleportation -/

private lemma onesTotal_prepend (L : ℕ) (b : Bool) (w : Fin L → Bool) (k : ℕ) (hk : k ≤ L) :
    onesTotal (k + 1) (extendWord (L + 1) (prependWord L b w)) =
      (if b then 1 else 0) + onesTotal k (extendWord L w) := by
  let wext := extendWord (L + 1) (prependWord L b w)
  have h0 : wext 0 = b := rfl
  have hA1 : onesTotal 1 wext = if b then 1 else 0 := by
    unfold onesTotal; rw [Finset.range_one, Finset.filter_singleton]; cases b <;> simp [h0]
  have hs : ∀ i < k, wext (i + 1) = extendWord L w i := by
    intro i hi
    have hiL : i < L := lt_of_lt_of_le hi hk
    dsimp [wext, extendWord, prependWord]
    have hi1 : i + 1 < L + 1 := by omega
    split_ifs
    rfl
  rw [Nat.add_comm k 1, onesTotal_append, hA1, onesTotal_congr hs]

private lemma ballotValidH_prepend_iff {L numH denH : ℕ} (hH : 2 * denH < numH)
    (b : Bool) (w : Fin L → Bool) :
    ballotValidH numH denH (L + 1) (prependWord L b w) ↔
      if b then ballotValidH (3 * numH) (2 * denH) L w else ballotValidH numH (2 * denH) L w := by
  constructor
  · intro hv
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro k
      have hk := hv ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      have hA := onesTotal_prepend L false w (k.val + 1) k.isLt
      simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hk hA
      rw [hA, pow_succ 2 (k.val + 1)] at hk
      linarith
    · simp only [↓reduceIte]
      intro k
      have hk := hv ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      have hA := onesTotal_prepend L true w (k.val + 1) k.isLt
      simp only [hb, ↓reduceIte] at hk hA
      rw [hA, Nat.add_comm 1, pow_succ 3, pow_succ 2 (k.val + 1)] at hk
      nlinarith
  · intro hv t
    rcases Nat.eq_zero_or_pos t.val with ht0 | htp
    · have hA1 : onesTotal (t.val + 1) (extendWord (L + 1) (prependWord L b w)) =
          if b then 1 else 0 := by
        rw [ht0]; unfold onesTotal; rw [Finset.range_one, Finset.filter_singleton]
        cases b <;> simp [extendWord, prependWord]
      rw [hA1, ht0, pow_one]
      cases b
      · simpa using hH
      · simp only [↓reduceIte, pow_one]
        nlinarith
    · have hk_lt : t.val - 1 < L := by omega
      have hA := onesTotal_prepend L b w ((t.val - 1) + 1) hk_lt
      have hts : t.val - 1 + 1 = t.val := by omega
      cases hb : b
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv hA
        have hk := hv ⟨t.val - 1, hk_lt⟩
        simp only [hts] at hk hA
        rw [hA, zero_add, show t.val + 1 = (t.val) + 1 from rfl, pow_succ 2 t.val]
        linarith
      · simp only [hb, ↓reduceIte] at hv hA
        have hk := hv ⟨t.val - 1, hk_lt⟩
        simp only [hts] at hk hA
        rw [hA, Nat.add_comm 1, pow_succ 3, show t.val + 1 = (t.val) + 1 from rfl,
          pow_succ 2 t.val]
        nlinarith

private lemma ballotLiftIndH_even_odd_vals {L numH denH : ℕ} (hH : 2 * denH < numH) :
    (∀ x : ZMod (2 ^ L),
      ballotLiftIndH numH denH (L + 1) (mulTwoLift L x) = ballotLiftIndH numH (2 * denH) L x) ∧
    (∀ x : ZMod (2 ^ L),
      ballotLiftIndH numH denH (L + 1) (oddPrependLift L x) = ballotLiftIndH (3 * numH) (2 * denH) L x) := by
  let S := Finset.univ.filter (ballotValidH numH denH (L + 1))
  let S₀ := S.filter (fun u : Fin (L + 1) → Bool => u 0 = false)
  let S₁ := S.filter (fun u : Fin (L + 1) → Bool => u 0 = true)
  have hpart : ∀ F : (Fin (L + 1) → Bool) → ℝ, ∑ u ∈ S, F u = (∑ u ∈ S₀, F u) + ∑ u ∈ S₁, F u := by
    intro F
    have hdisj : Disjoint S₀ S₁ :=
      Finset.disjoint_filter.mpr fun u _ h0 h1 => by rw [h0] at h1; cases h1
    have hunion : S₀ ∪ S₁ = S := by
      ext u; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      cases hu : u 0 <;> simp
    rw [← hunion, Finset.sum_union hdisj]
  have hrep : ∀ u : Fin (L + 1) → Bool,
      u = prependWord L (u 0) (fun j => u j.succ) := by
    intro u; ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hbij : ∀ (b : Bool) (G : (Fin (L + 1) → Bool) → ℝ),
      (∑ u ∈ S.filter (fun u : Fin (L + 1) → Bool => u 0 = b), G u) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => ballotValidH numH denH (L + 1) (prependWord L b w)),
        G (prependWord L b w) := by
    intro b G
    refine Finset.sum_bij (fun u _ => fun j => u j.succ) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have heq := hrep u
      rw [hu.2] at heq
      rw [← heq]
      exact hu.1
    · intro u₁ hu₁ u₂ hu₂ hsucc
      simp only [Finset.mem_filter] at hu₁ hu₂
      ext i
      cases i using Fin.cases with
      | zero => rw [hu₁.2, hu₂.2]
      | succ j => exact congrArg (fun f => f j) hsucc
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨prependWord L b w, ⟨hw, rfl⟩, ?_⟩
      ext j; rfl
    · intro u hu
      simp only [Finset.mem_filter] at hu
      have heq := hrep u
      rw [hu.2] at heq
      exact congrArg G heq
  constructor
  · intro x
    unfold ballotLiftIndH
    change (∑ u ∈ S, if wordLift (L + 1) (extendWord (L + 1) u) = mulTwoLift L x then (1 : ℝ) else 0) = _
    rw [hpart]
    have h1_zero : (∑ u ∈ S₁, if wordLift (L + 1) (extendWord (L + 1) u) = mulTwoLift L x then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu1 : u 0 = true := (Finset.mem_filter.mp hu).2
      have heq := hrep u
      rw [hu1] at heq
      rw [heq, wordLift_prepend_true]
      simp [(mulTwoLift_ne_oddPrependLift L x _).symm]
    rw [h1_zero, add_zero, hbij false]
    have hf : Finset.univ.filter (fun w : Fin L → Bool => ballotValidH numH denH (L + 1) (prependWord L false w)) =
        Finset.univ.filter (ballotValidH numH (2 * denH) L) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using ballotValidH_prepend_iff hH false w
    rw [hf]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordLift_prepend_false]
    simp only [(mulTwoLift_inj L).eq_iff]
  · intro x
    unfold ballotLiftIndH
    change (∑ u ∈ S, if wordLift (L + 1) (extendWord (L + 1) u) = oddPrependLift L x then (1 : ℝ) else 0) = _
    rw [hpart]
    have h0_zero : (∑ u ∈ S₀, if wordLift (L + 1) (extendWord (L + 1) u) = oddPrependLift L x then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu0 : u 0 = false := (Finset.mem_filter.mp hu).2
      have heq := hrep u
      rw [hu0] at heq
      rw [heq, wordLift_prepend_false]
      simp [mulTwoLift_ne_oddPrependLift L _ x]
    rw [h0_zero, zero_add, hbij true]
    have hf : Finset.univ.filter (fun w : Fin L → Bool => ballotValidH numH denH (L + 1) (prependWord L true w)) =
        Finset.univ.filter (ballotValidH (3 * numH) (2 * denH) L) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using ballotValidH_prepend_iff hH true w
    rw [hf]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordLift_prepend_true]
    simp only [(oddPrependLift_inj L).eq_iff]

lemma two_pow_univ_eq_image_mulTwo_union_oddPrepend (L : ℕ) :
    Finset.image (mulTwoLift L) Finset.univ ∪ Finset.image (oddPrependLift L) Finset.univ =
      (Finset.univ : Finset (ZMod (2 ^ (L + 1)))) := by
  have hdisj : Disjoint (Finset.image (mulTwoLift L) Finset.univ)
      (Finset.image (oddPrependLift L) Finset.univ) := by
    rw [Finset.disjoint_left]
    rintro y hy0 hy1
    rcases Finset.mem_image.mp hy0 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨x₂, _, heq⟩
    exact mulTwoLift_ne_oddPrependLift L x₁ x₂ heq.symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (mulTwoLift_inj L),
    Finset.card_image_of_injective _ (oddPrependLift_inj L),
    Finset.card_univ, ZMod.card, ZMod.card, pow_succ]
  ring

/-- **Principal Declaration 1 (`prepending_disjoint_lift_and_fourier_teleportation`):**
Exact physical-space even/odd disjoint ballot lift and exact complex Fourier teleportation
identity `dftZMod (L + 1) (ballotLiftIndH numH denH (L + 1)) ξ` for every `2 * denH < numH`. -/
theorem prepending_disjoint_lift_and_fourier_teleportation (L numH denH : ℕ) (hH : 2 * denH < numH) :
    (∀ x : ZMod (2 ^ L),
      ballotLiftIndH numH denH (L + 1) (mulTwoLift L x) = ballotLiftIndH numH (2 * denH) L x) ∧
    (∀ x : ZMod (2 ^ L),
      ballotLiftIndH numH denH (L + 1) (oddPrependLift L x) = ballotLiftIndH (3 * numH) (2 * denH) L x) ∧
    ∀ ξ : ZMod (2 ^ (L + 1)),
      let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ L)) (ZMod (2 ^ L))
      dftZMod (L + 1) (ballotLiftIndH numH denH (L + 1)) ξ =
        dftZMod L (ballotLiftIndH numH (2 * denH) L) (proj ξ) +
          eZMod (L + 1) (-(ξ * inv3ZMod (L + 1))) *
            dftZMod L (ballotLiftIndH (3 * numH) (2 * denH) L) (proj (ξ * inv3ZMod (L + 1))) := by
  have hev := ballotLiftIndH_even_odd_vals (L := L) hH
  refine ⟨hev.1, hev.2, fun ξ => ?_⟩
  dsimp only
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ L)) (ZMod (2 ^ L))
  let E₀ := Finset.image (mulTwoLift L) Finset.univ
  let E₁ := Finset.image (oddPrependLift L) Finset.univ
  have hdisj : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]
    rintro y hy0 hy1
    rcases Finset.mem_image.mp hy0 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨x₂, _, heq⟩
    exact mulTwoLift_ne_oddPrependLift L x₁ x₂ heq.symm
  unfold dftZMod
  rw [← two_pow_univ_eq_image_mulTwo_union_oddPrepend L, Finset.sum_union hdisj,
    Finset.sum_image (fun x₁ _ x₂ _ h => mulTwoLift_inj L h),
    Finset.sum_image (fun x₁ _ x₂ _ h => oddPrependLift_inj L h)]
  have hleft : (∑ x : ZMod (2 ^ L), (ballotLiftIndH numH denH (L + 1) (mulTwoLift L x) : ℂ) *
      eZMod (L + 1) (ξ * mulTwoLift L x)) =
      ∑ x : ZMod (2 ^ L), (ballotLiftIndH numH (2 * denH) L x : ℂ) * eZMod L (proj ξ * x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hev.1 x, eZMod_mulTwoLift]
  have hright : (∑ x : ZMod (2 ^ L), (ballotLiftIndH numH denH (L + 1) (oddPrependLift L x) : ℂ) *
      eZMod (L + 1) (ξ * oddPrependLift L x)) =
      eZMod (L + 1) (-(ξ * inv3ZMod (L + 1))) *
        ∑ x : ZMod (2 ^ L), (ballotLiftIndH (3 * numH) (2 * denH) L x : ℂ) *
          eZMod L (proj (ξ * inv3ZMod (L + 1)) * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hev.2 x, eZMod_oddPrependLift]
    ring
  rw [hleft, hright]

/-! ## 2. Principal Declaration 2: Dyadic Martingale & Even-Step Antipodal Annihilation -/

private def flipLastBit (m : ℕ) (w : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun i => if i.val = m then !w i else w i

private lemma flipLastBit_invol (m : ℕ) (w : Fin (m + 1) → Bool) :
    flipLastBit m (flipLastBit m w) = w := by
  ext i
  dsimp [flipLastBit]
  split_ifs <;> simp

private lemma flipLastBit_wordLift_false {m : ℕ} (w : Fin (m + 1) → Bool)
    (hm : w ⟨m, Nat.lt_succ_self m⟩ = false) :
    wordLift (m + 1) (extendWord (m + 1) (flipLastBit m w)) =
      wordLift (m + 1) (extendWord (m + 1) w) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
  let wext := extendWord (m + 1) w
  let wext' := extendWord (m + 1) (flipLastBit m w)
  have hpre : ∀ k < m, wext' k = wext k := by
    intro k hk
    dsimp [wext', wext, extendWord, flipLastBit]
    have hk1 : k < m + 1 := by omega
    split_ifs <;> simp_all [Nat.ne_of_lt hk]
  have hA_pre : onesTotal m wext' = onesTotal m wext := onesTotal_congr hpre
  have hC_pre : wordC m wext' = wordC m wext := wordC_congr hpre
  have hwm : wext m = false := by dsimp [wext, extendWord]; simp [hm]
  have hwm' : wext' m = true := by dsimp [wext', extendWord, flipLastBit]; simp [hm]
  have hAm : onesTotal (m + 1) wext = onesTotal m wext := by rw [onesTotal_succ, hwm]; simp
  have hAm' : onesTotal (m + 1) wext' = onesTotal m wext + 1 := by rw [onesTotal_succ, hwm', hA_pre]; simp
  have hCm : wordC (m + 1) wext = wordC m wext := by rw [wordC_succ, hwm]; simp
  have hCm' : wordC (m + 1) wext' = 3 * wordC m wext + 2 ^ m := by rw [wordC_succ, hwm', hC_pre]; simp
  have hz := wordLift_linear_eq_zero (m + 1) wext
  have hz' := wordLift_linear_eq_zero (m + 1) wext'
  push_cast at hz hz'
  rw [ZMod.natCast_zmod_val, hAm, hCm] at hz
  rw [ZMod.natCast_zmod_val, hAm', hCm'] at hz'
  push_cast at hz hz'
  have h2m_neg : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = -((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
    have hsum : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = 0 := by
      have hnat : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [← Nat.cast_add, hnat, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hsum
  have h3_2m : ∀ k : ℕ,
      (3 : ZMod (2 ^ (m + 1))) ^ k * ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) =
        ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h3 : (3 : ZMod (2 ^ (m + 1))) * ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) =
            ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
          have hpow : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = 0 := by
            have hnat : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
            rw [← Nat.cast_add, hnat, ZMod.natCast_self]
          calc (3 : ZMod (2 ^ (m + 1))) * ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
              = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) +
                  (((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) := by ring
            _ = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by rw [hpow, add_zero]
        calc (3 : ZMod (2 ^ (m + 1))) ^ (k + 1) * ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
            = (3 : ZMod (2 ^ (m + 1))) ^ k *
                ((3 : ZMod (2 ^ (m + 1))) * ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) := by ring
          _ = (3 : ZMod (2 ^ (m + 1))) ^ k * ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by rw [h3]
          _ = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := ih
  have hcancel : (3 : ZMod (2 ^ (m + 1))) ^ (onesTotal m wext + 1) *
      (wordLift (m + 1) wext' - (wordLift (m + 1) wext + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))))) = 0 := by
    rw [mul_sub, mul_add, h3_2m]
    rw [pow_add 3 (onesTotal m wext) 1, pow_one] at hz'
    have h2eq : (3 : ZMod (2 ^ (m + 1))) ^ (onesTotal m wext + 1) * wordLift (m + 1) wext' -
        (3 : ZMod (2 ^ (m + 1))) ^ (onesTotal m wext + 1) * wordLift (m + 1) wext =
        -((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
      rw [pow_add 3 (onesTotal m wext) 1, pow_one]
      push_cast
      linear_combination hz' - 3 * hz
    rw [← sub_sub, h2eq]
    conv_lhs => rhs; rw [h2m_neg]
    exact sub_self _
  have hmul := congrArg ((inv3ZMod (m + 1)) ^ (onesTotal m wext + 1) * ·) hcancel
  rw [mul_zero, ← mul_assoc, mul_comm ((inv3ZMod (m + 1)) ^ _), inv3_pow_cancel, one_mul,
    sub_eq_zero] at hmul
  exact hmul

private lemma flipLastBit_wordLift_add {m : ℕ} (w : Fin (m + 1) → Bool) :
    wordLift (m + 1) (extendWord (m + 1) (flipLastBit m w)) =
      wordLift (m + 1) (extendWord (m + 1) w) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
  have h2m_sum : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = 0 := by
    have hnat : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
    rw [← Nat.cast_add, hnat, ZMod.natCast_self]
  cases hm : w ⟨m, Nat.lt_succ_self m⟩
  · exact flipLastBit_wordLift_false w hm
  · have hm' : flipLastBit m w ⟨m, Nat.lt_succ_self m⟩ = false := by
      dsimp [flipLastBit]; simp [hm]
    have hrev := flipLastBit_wordLift_false (flipLastBit m w) hm'
    rw [flipLastBit_invol] at hrev
    calc wordLift (m + 1) (extendWord (m + 1) (flipLastBit m w))
        = (wordLift (m + 1) (extendWord (m + 1) (flipLastBit m w)) +
            ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
            rw [add_assoc, h2m_sum, add_zero]
      _ = wordLift (m + 1) (extendWord (m + 1) w) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
            rw [← hrev]

private lemma even_step_antipodal_period {s₀ L : ℕ} (hs₀ : 1 ≤ s₀) (hL : 1 ≤ L)
    (hstep : ∀ a : ℕ, 2 ^ (L - 1) < 3 ^ (a + s₀) → 2 ^ L < 3 ^ (a + s₀)) :
    (∀ x : ZMod (2 ^ L),
      ballotLiftInd s₀ L (x + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) = ballotLiftInd s₀ L x) ∧
    (∀ ξ : ZMod (2 ^ L), ξ.val % 2 = 1 → dftZMod L (ballotLiftInd s₀ L) ξ = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm 1 m] at hstep ⊢
  simp only [Nat.add_sub_cancel] at hstep
  have hvalid_fwd : ∀ w : Fin (m + 1) → Bool,
      ballotValid s₀ (m + 1) w → ballotValid s₀ (m + 1) (flipLastBit m w) := by
    intro w hw t
    by_cases ht : t.val < m
    · have hpre : ∀ i < t.val + 1,
          extendWord (m + 1) (flipLastBit m w) i = extendWord (m + 1) w i := by
        intro i hi
        dsimp [extendWord, flipLastBit]
        have hi1 : i < m + 1 := by omega
        split_ifs <;> simp_all [show i ≠ m by omega]
      rw [onesTotal_congr hpre]
      exact hw t
    · have htm : t.val = m := by have := t.isLt; omega
      rw [htm]
      cases m with
      | zero =>
          have h0lt : 2 ^ 0 < 3 ^ (0 + s₀) := by
            have h3s : 3 ≤ 3 ^ s₀ :=
              le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 3) hs₀)
            rw [zero_add]
            omega
          have h2lt : 2 ^ 1 < 3 ^ (0 + s₀) := hstep 0 h0lt
          exact lt_of_lt_of_le h2lt (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
      | succ k =>
          have hpre : ∀ i < k + 1,
              extendWord (k + 2) (flipLastBit (k + 1) w) i = extendWord (k + 2) w i := by
            intro i hi
            dsimp [extendWord, flipLastBit]
            have hi1 : i < k + 2 := by omega
            split_ifs <;> simp_all [show i ≠ k + 1 by omega]
          have hk_lt : k < k + 2 := by omega
          have hwk := hw ⟨k, hk_lt⟩
          simp only at hwk
          rw [← onesTotal_congr hpre] at hwk
          have hmono : onesTotal (k + 1) (extendWord (k + 2) (flipLastBit (k + 1) w)) ≤
              onesTotal (k + 2) (extendWord (k + 2) (flipLastBit (k + 1) w)) := by
            rw [onesTotal_succ (k + 1)]
            exact Nat.le_add_right _ _
          have hlt1 : 2 ^ (k + 1) <
              3 ^ (onesTotal (k + 2) (extendWord (k + 2) (flipLastBit (k + 1) w)) + s₀) :=
            lt_of_lt_of_le hwk (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
          exact hstep _ hlt1
  have hper : ∀ x : ZMod (2 ^ (m + 1)),
      ballotLiftInd s₀ (m + 1) (x + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) =
        ballotLiftInd s₀ (m + 1) x := by
    intro x
    unfold ballotLiftInd
    have h2m_sum : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = 0 := by
      have hnat : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [← Nat.cast_add, hnat, ZMod.natCast_self]
    refine Finset.sum_bij (fun w _ => flipLastBit m w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hvalid_fwd w hw
    · intro w₁ _ w₂ _ h
      simpa [flipLastBit_invol] using congrArg (flipLastBit m) h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨flipLastBit m w, hvalid_fwd w hw, flipLastBit_invol m w⟩
    · intro w _
      rw [flipLastBit_wordLift_add]
      have heq_iff : wordLift (m + 1) (extendWord (m + 1) w) =
          x + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) ↔
          wordLift (m + 1) (extendWord (m + 1) w) + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = x := by
        constructor
        · intro h; rw [h, add_assoc, h2m_sum, add_zero]
        · intro h; rw [← h, add_assoc, h2m_sum, add_zero]
      rw [if_congr heq_iff rfl rfl]
  refine ⟨hper, fun ξ hodd => ?_⟩
  let a : ZMod (2 ^ (m + 1)) := ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
  have he : eZMod (m + 1) (ξ * a) = -1 := by
    have hmul : ξ * a = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
      dsimp [a]
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      have hdiv : ξ.val = 2 * (ξ.val / 2) + 1 := by omega
      rw [hdiv, ← Nat.cast_mul, Nat.add_mul, one_mul, mul_comm 2 (ξ.val / 2), Nat.mul_assoc,
        ← pow_succ' 2 m, mul_comm (ξ.val / 2) (2 ^ (m + 1)), Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, zero_add]
    rw [hmul, eZMod_natCast]
    have h2m_ne : ((2 ^ m : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero m
    have hexp : -(2 * (Real.pi : ℂ) * Complex.I * ((2 ^ m : ℕ) : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ)) =
        -(Real.pi * Complex.I) := by
      rw [pow_succ 2 m, mul_comm (2 ^ m) 2]
      push_cast
      field_simp [h2m_ne]
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hshift : dftZMod (m + 1) (ballotLiftInd s₀ (m + 1)) ξ =
      -dftZMod (m + 1) (ballotLiftInd s₀ (m + 1)) ξ := by
    unfold dftZMod
    calc (∑ x : ZMod (2 ^ (m + 1)), (ballotLiftInd s₀ (m + 1) x : ℂ) * eZMod (m + 1) (ξ * x))
        = ∑ x : ZMod (2 ^ (m + 1)),
            (ballotLiftInd s₀ (m + 1) (x + a) : ℂ) * eZMod (m + 1) (ξ * (x + a)) :=
            (Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl).symm
      _ = ∑ x : ZMod (2 ^ (m + 1)),
            (ballotLiftInd s₀ (m + 1) x : ℂ) * (eZMod (m + 1) (ξ * x) * (-1)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hper x, mul_add, eZMod_add, he]
      _ = -∑ x : ZMod (2 ^ (m + 1)), (ballotLiftInd s₀ (m + 1) x : ℂ) * eZMod (m + 1) (ξ * x) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
  have h2z : (2 : ℂ) * dftZMod (m + 1) (ballotLiftInd s₀ (m + 1)) ξ = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero

/-- **Principal Declaration 2 (`dyadic_martingale_energy_and_even_step_antipodal_annihilation`):**
Pairs the exact one-step Parseval odd-frequency energy identity and `M`-step dyadic martingale
additive-energy decomposition with even-step antipodal odd-frequency annihilation and its
infinite-family existence proof (`1 ≤ s₀`). -/
theorem dyadic_martingale_energy_and_even_step_antipodal_annihilation :
    (∀ (j : ℕ) (g : ZMod (2 ^ (j + 1)) → ℝ),
      addEnergy (j + 1) g - projAddEnergy (j + 1) 1 g / 2 = oddFreqEnergy j g ∧ 0 ≤ oddFreqEnergy j g) ∧
    (∀ (L M : ℕ), M ≤ L → ∀ f : ZMod (2 ^ L) → ℝ,
      let E_tower : ℕ → ℝ := fun k => addEnergy (L - k) (projTower L k f) / (2 : ℝ) ^ k
      addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M =
        ∑ k ∈ Finset.range M, (E_tower k - E_tower (k + 1)) ∧
      ∀ k ∈ Finset.range M, 0 ≤ E_tower k - E_tower (k + 1)) ∧
    (∀ (s₀ L : ℕ), 1 ≤ s₀ → 1 ≤ L →
      (∀ a : ℕ, 2 ^ (L - 1) < 3 ^ (a + s₀) → 2 ^ L < 3 ^ (a + s₀)) →
      (∀ x : ZMod (2 ^ L),
        ballotLiftInd s₀ L (x + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) = ballotLiftInd s₀ L x) ∧
      (∀ ξ : ZMod (2 ^ L), ξ.val % 2 = 1 → dftZMod L (ballotLiftInd s₀ L) ξ = 0)) ∧
    (∀ s₀ N : ℕ, 1 ≤ s₀ → ∃ L : ℕ, N ≤ L ∧ 1 ≤ L ∧
      ∀ a : ℕ, 2 ^ (L - 1) < 3 ^ (a + s₀) → 2 ^ L < 3 ^ (a + s₀)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j g
    refine ⟨one_step_martingale_eq_oddFreqEnergy j g, ?_⟩
    unfold oddFreqEnergy
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4)
  · intro L M hML f E_tower
    have htele : addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M =
        ∑ k ∈ Finset.range M, (E_tower k - E_tower (k + 1)) := by
      have h0 : E_tower 0 = addEnergy L f := by
        dsimp [E_tower]
        rw [pow_zero, div_one, projTower_zero]
      have hM : E_tower M = projAddEnergy L M f / (2 : ℝ) ^ M := by
        dsimp [E_tower]
        rw [projAddEnergy_eq_addEnergy_projTower L M]
      rw [← h0, ← hM, ← neg_sub (E_tower M) (E_tower 0), ← Finset.sum_range_sub E_tower M,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine ⟨htele, fun k hk => ?_⟩
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hk_le : k + 1 ≤ L := by omega
    have h1 : 1 ≤ L - k := by omega
    have hvar := (two_pow_filtered_additive_energy_variance_identity (L - k) 1 h1 (projTower L k f)).2.1
    rw [pow_one, projAddEnergy_eq_addEnergy_projTower (L - k) 1 (projTower L k f),
      projTower_succ hk_le f] at hvar
    have heq : E_tower k - E_tower (k + 1) =
        (1 / (2 : ℝ) ^ k) * (addEnergy (L - k) (projTower L k f) -
          addEnergy (L - (k + 1)) (projTower L (k + 1) f) / 2) := by
      dsimp [E_tower]
      rw [pow_succ]
      ring
    rw [heq]
    exact mul_nonneg (by positivity) hvar
  · intro s₀ L hs₀ hL hstep
    exact even_step_antipodal_period hs₀ hL hstep
  · intro s₀ N _
    let n₀ := N + 1
    by_contra hnone
    push Not at hnone
    obtain ⟨a₁, ha₁_lo, ha₁_hi⟩ := hnone n₀ (by omega) (by omega)
    obtain ⟨a₂, ha₂_lo, ha₂_hi⟩ := hnone (n₀ + 1) (by omega) (by omega)
    obtain ⟨a₃, ha₃_lo, ha₃_hi⟩ := hnone (n₀ + 2) (by omega) (by omega)
    have h1 : 2 ^ N < 3 ^ (a₁ + s₀) := by simpa [n₀] using ha₁_lo
    have h2 : 3 ^ (a₁ + s₀) ≤ 2 ^ (N + 1) := by simpa [n₀] using ha₁_hi
    have h3 : 2 ^ (N + 1) < 3 ^ (a₂ + s₀) := by simpa [n₀] using ha₂_lo
    have h4 : 3 ^ (a₂ + s₀) ≤ 2 ^ (N + 2) := by simpa [n₀] using ha₂_hi
    have h5 : 2 ^ (N + 2) < 3 ^ (a₃ + s₀) := by simpa [n₀] using ha₃_lo
    have h6 : 3 ^ (a₃ + s₀) ≤ 2 ^ (N + 3) := by simpa [n₀] using ha₃_hi
    have ha₂_gt : a₁ < a₂ := by
      by_contra hle
      have : 3 ^ (a₂ + s₀) ≤ 3 ^ (a₁ + s₀) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have ha₃_gt : a₂ < a₃ := by
      by_contra hle
      have : 3 ^ (a₃ + s₀) ≤ 3 ^ (a₂ + s₀) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have ha₃_ge : a₁ + s₀ + 2 ≤ a₃ + s₀ := by omega
    have h3_le : 9 * 3 ^ (a₁ + s₀) ≤ 3 ^ (a₃ + s₀) := by
      calc 9 * 3 ^ (a₁ + s₀) = 3 ^ (a₁ + s₀ + 2) := by rw [pow_add]; ring
        _ ≤ 3 ^ (a₃ + s₀) := Nat.pow_le_pow_right (by decide : 0 < 3) ha₃_ge
    have h2_eq : 2 ^ (N + 3) = 8 * 2 ^ N := by rw [pow_add]; ring
    rw [h2_eq] at h6
    omega

/-! ## 3. Principal Declaration 3: Low-Pass Filtered `L⁴` Energy Threshold A Reduction -/

private lemma lowPass_cauchy_schwarz (L M R : ℕ) (K f : ZMod (2 ^ L) → ℝ)
    (hK : IsLowPassFiltered L M R K) :
    |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| ≤
      Real.sqrt (∑ d : ZMod (2 ^ L), (K d) ^ 2) * Real.sqrt (lowPassL4Energy L M R f) := by
  have hparseval := dftZMod_parseval_inner L K (autoZMod L f)
  have hsum_sub : (∑ ξ : ZMod (2 ^ L), dftZMod L K ξ * star (dftZMod L (autoZMod L f) ξ)) =
      ∑ ξ ∈ lowPassFreqs L M R, dftZMod L K ξ * ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ ξ : ZMod (2 ^ L),
        dftZMod L K ξ * star (dftZMod L (autoZMod L f) ξ) =
          dftZMod L K ξ * ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ) := by
      intro ξ
      rw [dftZMod_autoZMod, Complex.star_def, Complex.conj_ofReal]
    simp_rw [hterm]
    refine (Finset.sum_subset (Finset.subset_univ _) fun ξ _ hnot => ?_).symm
    rw [hK ξ hnot, zero_mul]
  rw [hsum_sub] at hparseval
  have hnorm_eq : (2 ^ L : ℝ) * |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| =
      ‖∑ ξ ∈ lowPassFreqs L M R, dftZMod L K ξ * ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
    have hnat : ‖((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((K d * autoZMod L f d : ℝ) : ℂ)‖ =
        ‖∑ ξ ∈ lowPassFreqs L M R, dftZMod L K ξ * ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ)‖ :=
      congrArg norm hparseval
    have hlhs : ‖((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((K d * autoZMod L f d : ℝ) : ℂ)‖ =
        (2 ^ L : ℝ) * |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| := by
      rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_eq_abs]
      norm_cast
    exact hlhs.symm.trans hnat
  have htri : ‖∑ ξ ∈ lowPassFreqs L M R, dftZMod L K ξ * ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ * ‖dftZMod L f ξ‖ ^ 2 := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ξ _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (lowPassFreqs L M R)
    (fun ξ => ‖dftZMod L K ξ‖) (fun ξ => ‖dftZMod L f ξ‖ ^ 2)
  have hK_le : ∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ ^ 2 ≤
      (2 ^ L : ℝ) * ∑ d : ZMod (2 ^ L), (K d) ^ 2 := by
    rw [← dftZMod_parseval_sq L K]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hf_eq : ∑ ξ ∈ lowPassFreqs L M R, (‖dftZMod L f ξ‖ ^ 2) ^ 2 =
      (2 ^ L : ℝ) * lowPassL4Energy L M R f := by
    unfold lowPassL4Energy
    have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    have hsq : ∀ ξ : ZMod (2 ^ L), (‖dftZMod L f ξ‖ ^ 2) ^ 2 = ‖dftZMod L f ξ‖ ^ 4 := by
      intro ξ; ring
    simp_rw [hsq]
    field_simp [h2L.ne']
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hprod_le : (∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ * ‖dftZMod L f ξ‖ ^ 2) ^ 2 ≤
      ((2 ^ L : ℝ) ^ 2) * ((∑ d : ZMod (2 ^ L), (K d) ^ 2) * lowPassL4Energy L M R f) := by
    calc (∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ * ‖dftZMod L f ξ‖ ^ 2) ^ 2
        ≤ (∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ ^ 2) *
            (∑ ξ ∈ lowPassFreqs L M R, (‖dftZMod L f ξ‖ ^ 2) ^ 2) := hCS
      _ ≤ ((2 ^ L : ℝ) * ∑ d : ZMod (2 ^ L), (K d) ^ 2) * ((2 ^ L : ℝ) * lowPassL4Energy L M R f) := by
          rw [hf_eq]
          exact mul_le_mul_of_nonneg_right hK_le (by unfold lowPassL4Energy; positivity)
      _ = ((2 ^ L : ℝ) ^ 2) * ((∑ d : ZMod (2 ^ L), (K d) ^ 2) * lowPassL4Energy L M R f) := by ring
  have hinner_le : ((2 ^ L : ℝ) * |∑ d : ZMod (2 ^ L), K d * autoZMod L f d|) ^ 2 ≤
      ((2 ^ L : ℝ) * (Real.sqrt (∑ d : ZMod (2 ^ L), (K d) ^ 2) *
        Real.sqrt (lowPassL4Energy L M R f))) ^ 2 := by
    have h1 : (2 ^ L : ℝ) * |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| ≤
        ∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ * ‖dftZMod L f ξ‖ ^ 2 := hnorm_eq.symm ▸ htri
    have hsq1 : ((2 ^ L : ℝ) * |∑ d : ZMod (2 ^ L), K d * autoZMod L f d|) ^ 2 ≤
        (∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L K ξ‖ * ‖dftZMod L f ξ‖ ^ 2) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg h2L_pos.le (abs_nonneg (∑ d : ZMod (2 ^ L), K d * autoZMod L f d))]) h1
    have hsq2 : ((2 ^ L : ℝ) ^ 2) * ((∑ d : ZMod (2 ^ L), (K d) ^ 2) * lowPassL4Energy L M R f) =
        ((2 ^ L : ℝ) * (Real.sqrt (∑ d : ZMod (2 ^ L), (K d) ^ 2) *
          Real.sqrt (lowPassL4Energy L M R f))) ^ 2 := by
      have hKs : 0 ≤ ∑ d : ZMod (2 ^ L), (K d) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hLs : 0 ≤ lowPassL4Energy L M R f := by
        unfold lowPassL4Energy; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4)
      rw [mul_pow, mul_pow, Real.sq_sqrt hKs, Real.sq_sqrt hLs]
    exact hsq1.trans (hprod_le.trans_eq hsq2)
  have hsqrt := Real.sqrt_le_sqrt hinner_le
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  exact le_of_mul_le_mul_left hsqrt h2L_pos

/-- **Principal Declaration 3 (`low_pass_filtered_l4_energy_threshold_a_reduction`):**
Proves the low-pass Parseval Cauchy-Schwarz inequality `|⟨K, auto⟩| ≤ √(‖K‖₂²) · √(lowPassL4Energy)`
for every `R`-band-limited `2^M`-filtered kernel `K`, reduces Threshold A unconditionally to
`lowPassL4Energy L M R f < mass^4 / (8 * 2^(L+M))`, and proves that high-frequency spikes
`R < circDist L ξ` (such as `DE-0077`'s `2^(M-1) * 3^a`) lie strictly outside `lowPassFreqs L M R`,
with explicit `> 2 ^ 27` witness `(L₀ = 30, M₀ = 10, R₀ = 4096)`. -/
theorem low_pass_filtered_l4_energy_threshold_a_reduction :
    (∀ (L M R : ℕ) (K f : ZMod (2 ^ L) → ℝ),
      IsLowPassFiltered L M R K →
      |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| ≤
        Real.sqrt (∑ d : ZMod (2 ^ L), (K d) ^ 2) * Real.sqrt (lowPassL4Energy L M R f)) ∧
    (∀ (L M R : ℕ) (K f : ZMod (2 ^ L) → ℝ) (mass : ℝ),
      0 < mass →
      IsLowPassFiltered L M R K →
      ∑ d : ZMod (2 ^ L), (K d) ^ 2 ≤ 8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L →
      lowPassL4Energy L M R f < mass ^ 4 / (8 * (2 : ℝ) ^ (L + M)) →
      |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| < mass ^ 2 / (2 : ℝ) ^ L) ∧
    (∀ (L M R : ℕ) (ξ : ZMod (2 ^ L)), R < circDist L ξ → ξ ∉ lowPassFreqs L M R) ∧
    ∃ L₀ M₀ R₀ a₀ : ℕ, 2 ^ 27 < 2 ^ L₀ ∧
      let ξ₀ : ZMod (2 ^ L₀) := ((2 ^ (M₀ - 1) * 3 ^ a₀ : ℕ) : ZMod (2 ^ L₀))
      ξ₀.val % 2 ^ M₀ ≠ 0 ∧ ξ₀ ∉ lowPassFreqs L₀ M₀ R₀ := by
  refine ⟨lowPass_cauchy_schwarz, ?_, ?_, ?_⟩
  · intro L M R K f mass hmass hK hKnorm hEnorm
    have hE_nn : 0 ≤ lowPassL4Energy L M R f := by
      unfold lowPassL4Energy
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4)
    have hcs := lowPass_cauchy_schwarz L M R K f hK
    have hprod_sq : (∑ d : ZMod (2 ^ L), (K d) ^ 2) * lowPassL4Energy L M R f <
        (mass ^ 2 / (2 : ℝ) ^ L) ^ 2 := by
      have h1 : (∑ d : ZMod (2 ^ L), (K d) ^ 2) * lowPassL4Energy L M R f ≤
          (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) * lowPassL4Energy L M R f :=
        mul_le_mul_of_nonneg_right hKnorm hE_nn
      have h2 : (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) * lowPassL4Energy L M R f <
          (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) * (mass ^ 4 / (8 * (2 : ℝ) ^ (L + M))) :=
        mul_lt_mul_of_pos_left hEnorm (by positivity)
      have h3 : (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) * (mass ^ 4 / (8 * (2 : ℝ) ^ (L + M))) =
          (mass ^ 2 / (2 : ℝ) ^ L) ^ 2 := by
        have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
        have h2L_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
        rw [pow_add]; field_simp [h2M_ne, h2L_ne]
      linarith
    have hsqrt_lt : Real.sqrt (∑ d : ZMod (2 ^ L), (K d) ^ 2) * Real.sqrt (lowPassL4Energy L M R f) <
        mass ^ 2 / (2 : ℝ) ^ L := by
      have hKs : 0 ≤ ∑ d : ZMod (2 ^ L), (K d) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sqrt_mul hKs]
      have hsq : mass ^ 2 / (2 : ℝ) ^ L = Real.sqrt ((mass ^ 2 / (2 : ℝ) ^ L) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      rw [hsq]
      exact Real.sqrt_lt_sqrt (mul_nonneg hKs hE_nn) hprod_sq
    exact lt_of_le_of_lt hcs hsqrt_lt
  · intro L M R ξ hgt hmem
    simp only [lowPassFreqs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  · refine ⟨30, 10, 4096, 10, by decide, ?_, ?_⟩
    · rw [ZMod.val_natCast]; norm_num
    · intro hmem
      have hle : circDist 30 (((2 ^ (10 - 1) * 3 ^ 10 : ℕ) : ZMod (2 ^ 30))) ≤ 4096 :=
        (Finset.mem_filter.mp hmem).2.2.1
      dsimp [circDist] at hle
      have hv : (30233088 : ZMod (2 ^ 30)).val = 30233088 := rfl
      rw [hv] at hle
      norm_num at hle

end CollatzAnalytic.LowPassBallotTeleportationAndMartingale

/- APAF Bioinformatics | LowPassBallotTeleportationAndMartingale.lean | Approved | 2026-12-10 -/
