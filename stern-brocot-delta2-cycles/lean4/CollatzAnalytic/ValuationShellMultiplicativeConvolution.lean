/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.ValuationShellCore

/-!
# 2-Adic Valuation-Shell Multiplicative Convolution & Radial Annihilation (`Track 24A`)

Formalises the exact post-Campaign-23 valuation-shell structure of `ballotLiftInd s₀ L` on
`ZMod (2 ^ L)` and its coarse-filtered `2 ^ M`-coset decoupling (built on `ValuationShellCore`):

1. **`valuation_shell_multiplicative_convolution_and_odd_parity_zero`:**
   - Exact `2`-adic prefix isometry: `wordLift L` is injective on `Fin L → Bool`, and
     `wordLift L w₂ - wordLift L w₁ ∈ valShell L r` iff `w₁` and `w₂` agree on `< r` and differ
     at bit `r`.
   - Exact `2`-adic valuation-shell multiplicative convolution for odd `u ∈ ZMod (2 ^ (L - r))`:
     `autoZMod L (ballotLiftInd s₀ L) (2 ^ r * u) = ∑ a ≤ r, N(s₀, r, a) * cross(3 ^ a * u)`.
   - Exact odd-character annihilation: `∑ v, cross(v) * χ(v) = 0` whenever `χ (-v) = -χ v`.
2. **`coarse_filtered_radial_coset_annihilation_and_shell_pythagoras`:**
   - Every `2 ^ (L - M)`-coarse-filtered kernel `K` (`IsCoarseFiltered L M K`) annihilates
     100% of radial shell sums on all low shells `r < L - M`.
   - Exact radial / non-radial orthogonal decomposition of `⟨K, A⟩` and shell-mean Pythagoras.
3. **`filtered_additive_energy_threshold_a_reduction`:**
   - Exact orthogonality `⟨K, auto⟩ = ⟨K, autoFilt⟩`, Cauchy-Schwarz bound, and identity
     `∑ d, (autoFilt L M f d) ^ 2 = addEnergy L f - projAddEnergy L M f / 2 ^ M`.
   - Sub-Main Threshold A reduction (`addEnergy - projAddEnergy / 2 ^ M < mass^4 / (8 * 2^(L+M))`
     implies `|⟨K, auto⟩| < mass^2 / 2^L`) and explicit `> 2 ^ 27` scale witness (`L₀ = 30`).
-/

namespace CollatzAnalytic.ValuationShellMultiplicativeConvolution

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore

export CollatzAnalytic.ValuationShellCore
  (extendWord joinWord prefWord suffWord wordLift valShell autoZMod crossZMod
   IsCoarseFiltered ballotValid suffixBallotValid ballotLiftInd branchSuffixInd
   ballotPrefixCount projAuto autoFilt shellMean)

/-! ## 1. Principal Declaration 1: Valuation-Shell Multiplicative Convolution -/

private lemma odd_dilation_mul_eq_odd {m : ℕ} (hm : 0 < m) (A : ℕ) (u : ZMod (2 ^ m))
    (hu : u.val % 2 = 1) : ((3 : ZMod (2 ^ m)) ^ A * u).val % 2 = 1 := by
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
  let proj := ZMod.castHom hdvd (ZMod 2)
  rw [← zmod_castHom_val_eq hdvd ((3 : ZMod (2 ^ m)) ^ A * u)]
  have h3 : proj ((3 : ZMod (2 ^ m)) ^ A * u) = (proj 3) ^ A * proj u := by
    simp only [proj, map_mul, map_pow]
  have hp3 : proj 3 = 1 := by
    have h3eq : (3 : ZMod (2 ^ m)) = 1 + 1 + 1 := by norm_num
    rw [h3eq, map_add, map_add, map_one]
    decide
  have hpu : proj u = 1 := by
    apply ZMod.val_injective
    rw [zmod_castHom_val_eq hdvd u, hu]
    rfl
  rw [h3, hp3, hpu, one_pow, one_mul]; decide

private lemma suffix_pair_eq_crossZMod {s₀ r a m : ℕ} (hm : 0 < m) (v : ZMod (2 ^ m))
    (hv : v.val % 2 = 1) :
    (∑ q₁ ∈ Finset.univ.filter (suffixBallotValid s₀ r a m),
      ∑ q₂ ∈ Finset.univ.filter (suffixBallotValid s₀ r a m),
        if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) = v then (1 : ℝ) else 0) =
    crossZMod m (branchSuffixInd s₀ r a m false) (branchSuffixInd s₀ r a m true) v := by
  let S := Finset.univ.filter (suffixBallotValid s₀ r a m)
  let B : Bool → Finset (Fin m → Bool) := fun b => S.filter (fun q : Fin m → Bool => q ⟨0, hm⟩ = b)
  let B₀ := B false
  let B₁ := B true
  have hpart : ∀ (F : (Fin m → Bool) → ℝ),
      ∑ q ∈ S, F q = (∑ q ∈ B₀, F q) + (∑ q ∈ B₁, F q) := by
    intro F
    have hdisj : Disjoint B₀ B₁ := Finset.disjoint_filter.mpr fun q _ h0 h1 => by rw [h0] at h1; cases h1
    have hunion : B₀ ∪ B₁ = S := by
      ext q; simp only [B₀, B₁, B, Finset.mem_union, Finset.mem_filter]
      cases hq : q ⟨0, hm⟩ <;> simp
    rw [← hunion, Finset.sum_union hdisj]
  have hno_same : ∀ q₁ q₂ : Fin m → Bool, q₁ ⟨0, hm⟩ = q₂ ⟨0, hm⟩ →
      wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) ≠ v := by
    cases m with
    | zero => omega
    | succ m' =>
        intro q₁ q₂ hsame heq
        have hm1 : (wordLift (m' + 1) (extendWord (m' + 1) q₁)).val % 2 =
            (wordLift (m' + 1) (extendWord (m' + 1) q₂)).val % 2 := by
          rw [wordLift_bit0_mod_two, wordLift_bit0_mod_two]
          have hext : extendWord (m' + 1) q₁ 0 = extendWord (m' + 1) q₂ 0 := by
            unfold extendWord; split_ifs; exact hsame
          rw [hext]
        have hdvd : 2 ∣ 2 ^ (m' + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m')
        let proj := ZMod.castHom hdvd (ZMod 2)
        have hpi_eq : proj (wordLift (m' + 1) (extendWord (m' + 1) q₁)) =
            proj (wordLift (m' + 1) (extendWord (m' + 1) q₂)) := by
          apply ZMod.val_injective
          rw [zmod_castHom_val_eq hdvd _, zmod_castHom_val_eq hdvd _, hm1]
        have hv0 : proj v = 0 := by rw [← heq, map_sub, hpi_eq, sub_self]
        have hv1 : proj v = 1 := by
          apply ZMod.val_injective
          rw [zmod_castHom_val_eq hdvd v, hv]
          rfl
        rw [hv0] at hv1; revert hv1; decide
  have hb_eq : ∀ b : Bool, B b = Finset.univ.filter (fun q : Fin m → Bool =>
      suffixBallotValid s₀ r a m q ∧ (if h : 0 < m then q ⟨0, h⟩ = b else False)) := by
    intro b; ext q; simp [B, S, hm]
  have hcross_block : ∀ b₁ b₂ : Bool,
      (∑ q₁ ∈ B b₁, ∑ q₂ ∈ B b₂,
        if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) = v then (1 : ℝ) else 0) =
      ∑ x : ZMod (2 ^ m), branchSuffixInd s₀ r a m b₁ x * branchSuffixInd s₀ r a m b₂ (x + v) := by
    intro b₁ b₂
    unfold branchSuffixInd
    rw [← hb_eq b₁, ← hb_eq b₂]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_eq_single (wordLift m (extendWord m q₁))]
    · simp [sub_eq_iff_eq_add']
    · intro x _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h01 := hcross_block false true
  have h10 := hcross_block true false
  have hz00 : (∑ q₁ ∈ B₀, ∑ q₂ ∈ B₀,
      if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) = v then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun q₁ h1 => Finset.sum_eq_zero fun q₂ h2 => ?_
    simp [hno_same q₁ q₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)]
  have hz11 : (∑ q₁ ∈ B₁, ∑ q₂ ∈ B₁,
      if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) = v then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun q₁ h1 => Finset.sum_eq_zero fun q₂ h2 => ?_
    simp [hno_same q₁ q₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)]
  rw [hpart (fun q₁ => ∑ q₂ ∈ S, _)]
  simp_rw [hpart (fun q₂ => _), Finset.sum_add_distrib]
  rw [hz00, hz11, zero_add, add_zero, h01, h10]
  rfl

/-- **Principal Declaration 1 (`valuation_shell_multiplicative_convolution_and_odd_parity_zero`):**
Exact `2`-adic prefix isometry on `Fin L → Bool`, exact valuation-shell multiplicative
convolution identity on `ballotLiftInd s₀ L`, and exact odd-character annihilation for
symmetric branch cross-correlations. -/
theorem valuation_shell_multiplicative_convolution_and_odd_parity_zero (L r s₀ : ℕ) (hr : r < L) :
    (Function.Injective (fun w : Fin L → Bool => wordLift L (extendWord L w))) ∧
    (∀ w₁ w₂ : Fin L → Bool,
      (wordLift L (extendWord L w₂) - wordLift L (extendWord L w₁)) ∈ valShell L r ↔
        (∀ i : Fin r, w₁ ⟨i.val, lt_trans i.isLt hr⟩ = w₂ ⟨i.val, lt_trans i.isLt hr⟩) ∧
          w₁ ⟨r, hr⟩ ≠ w₂ ⟨r, hr⟩) ∧
    (∀ u : ZMod (2 ^ (L - r)), u.val % 2 = 1 →
      autoZMod L (ballotLiftInd s₀ L) ((2 ^ r * u.val : ℕ) : ZMod (2 ^ L)) =
        ∑ a ∈ Finset.range (r + 1),
          (ballotPrefixCount s₀ r a : ℝ) *
            crossZMod (L - r) (branchSuffixInd s₀ r a (L - r) false)
              (branchSuffixInd s₀ r a (L - r) true) ((3 : ZMod (2 ^ (L - r))) ^ a * u)) ∧
    (∀ f₀ f₁ χ : ZMod (2 ^ (L - r)) → ℝ, (∀ v, χ (-v) = -χ v) →
      ∑ v : ZMod (2 ^ (L - r)), crossZMod (L - r) f₀ f₁ v * χ v = 0) := by
  refine ⟨wordLift_inj L, fun w₁ w₂ => diff_mem_valShell_iff hr w₁ w₂, ?_, fun f₀ f₁ χ hodd => ?_⟩
  · obtain ⟨m, hm, hL_eq⟩ : ∃ m, 0 < m ∧ L = r + m := ⟨L - r, by omega, by omega⟩
    subst hL_eq
    rw [Nat.add_sub_cancel_left r m]
    intro u hu
    let eW : (Fin (r + m) → Bool) ≃ (Fin r → Bool) × (Fin m → Bool) :=
      { toFun := fun w => (prefWord (Nat.le_add_right r m) w, fun j : Fin m => w ⟨r + j.val, by omega⟩)
        invFun := fun pq => joinWord r m pq.1 pq.2
        left_inv := fun w => by
          ext i; dsimp [joinWord, prefWord]
          split_ifs with hi
          · rfl
          · simp [show r + (i.val - r) = i.val by omega]
        right_inv := fun ⟨p, q⟩ => by
          ext i
          · dsimp [prefWord, joinWord]; simp [i.isLt]
          · dsimp [joinWord]; split_ifs <;> try omega
            congr 1; exact Fin.ext (Nat.add_sub_cancel_left r i.val) }
    let d : ZMod (2 ^ (r + m)) := ((2 ^ r * u.val : ℕ) : ZMod (2 ^ (r + m)))
    have hd_shell : d ∈ valShell (r + m) r := by
      have hu_lt : u.val < 2 ^ m := ZMod.val_lt u
      have hprod_lt : 2 ^ r * u.val < 2 ^ (r + m) := by
        calc 2 ^ r * u.val < 2 ^ r * 2 ^ m := Nat.mul_lt_mul_of_pos_left hu_lt (pow_pos (by decide) r)
          _ = 2 ^ (r + m) := (pow_add 2 r m).symm
      simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and, d]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt, pow_succ, Nat.mul_mod_mul_left, hu, mul_one]
    have hauto_double : autoZMod (r + m) (ballotLiftInd s₀ (r + m)) d =
        ∑ w₁ ∈ Finset.univ.filter (ballotValid s₀ (r + m)),
          ∑ w₂ ∈ Finset.univ.filter (ballotValid s₀ (r + m)),
            if wordLift (r + m) (extendWord (r + m) w₂) -
                wordLift (r + m) (extendWord (r + m) w₁) = d then (1 : ℝ) else 0 := by
      unfold autoZMod ballotLiftInd
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap1 : ∀ w₁ : Fin (r + m) → Bool,
          (∑ x : ZMod (2 ^ (r + m)),
            ∑ w₂ ∈ Finset.univ.filter (ballotValid s₀ (r + m)),
              (if wordLift (r + m) (extendWord (r + m) w₁) = x then (1 : ℝ) else 0) *
                (if wordLift (r + m) (extendWord (r + m) w₂) = x + d then (1 : ℝ) else 0)) =
          ∑ w₂ ∈ Finset.univ.filter (ballotValid s₀ (r + m)),
            if wordLift (r + m) (extendWord (r + m) w₂) -
                wordLift (r + m) (extendWord (r + m) w₁) = d then (1 : ℝ) else 0 := by
        intro w₁; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        have hsumx : (∑ x : ZMod (2 ^ (r + m)),
            (if wordLift (r + m) (extendWord (r + m) w₁) = x then (1 : ℝ) else 0) *
              (if wordLift (r + m) (extendWord (r + m) w₂) = x + d then (1 : ℝ) else 0)) =
            if wordLift (r + m) (extendWord (r + m) w₂) =
                wordLift (r + m) (extendWord (r + m) w₁) + d then (1 : ℝ) else 0 := by
          rw [Finset.sum_eq_single (wordLift (r + m) (extendWord (r + m) w₁))]
          · simp
          · intro x _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsumx]; simp only [sub_eq_iff_eq_add']
      exact Finset.sum_congr rfl fun w₁ _ => hswap1 w₁
    have hvalid_pq : ∀ p q, ballotValid s₀ (r + m) (eW.symm (p, q)) ↔
        ballotValid s₀ r p ∧ suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m q := by
      intro p q
      have hv := ballotValid_iff_join (s₀ := s₀) (Nat.le_add_right r m) (eW.symm (p, q))
      have hp_eq : prefWord (Nat.le_add_right r m) (eW.symm (p, q)) = p :=
        congrArg Prod.fst (eW.right_inv (p, q))
      have hcongr_suf : ∀ {A k₁ k₂ : ℕ} (hk : k₁ = k₂) (f₁ : Fin k₁ → Bool) (f₂ : Fin k₂ → Bool),
          (∀ i : Fin k₁, f₁ i = f₂ ⟨i.val, hk ▸ i.isLt⟩) →
          (suffixBallotValid s₀ r A k₁ f₁ ↔ suffixBallotValid s₀ r A k₂ f₂) := by
        intro A k₁ k₂ hk; subst hk; intro f₁ f₂ hf
        have heq : f₁ = f₂ := funext fun i => hf i
        rw [heq]
      have hq_iff : suffixBallotValid s₀ r (onesTotal r (extendWord r p)) (r + m - r)
          (suffWord (r + m) r (eW.symm (p, q))) ↔
          suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m q := by
        refine hcongr_suf (Nat.add_sub_cancel_left r m) _ _ fun j => ?_
        dsimp [suffWord, eW, joinWord]
        split_ifs <;> try omega
        congr 1; exact Fin.ext (Nat.add_sub_cancel_left r j.val)
      rw [hp_eq] at hv
      exact hv.trans (and_congr_right fun _ => hq_iff)
    have hsplit_pair : autoZMod (r + m) (ballotLiftInd s₀ (r + m)) d =
        ∑ p ∈ Finset.univ.filter (ballotValid s₀ r),
          ∑ q₁ ∈ Finset.univ.filter (suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m),
            ∑ q₂ ∈ Finset.univ.filter (suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m),
              if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) =
                  (3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p) * u then (1 : ℝ) else 0 := by
      rw [hauto_double, Finset.sum_filter]
      rw [Fintype.sum_equiv eW _ (fun pq₁ =>
        if ballotValid s₀ (r + m) (eW.symm pq₁) then
          ∑ pq₂ : (Fin r → Bool) × (Fin m → Bool),
            if ballotValid s₀ (r + m) (eW.symm pq₂) then
              if wordLift (r + m) (extendWord (r + m) (eW.symm pq₂)) -
                  wordLift (r + m) (extendWord (r + m) (eW.symm pq₁)) = d then (1 : ℝ) else 0
            else 0
        else 0) (fun w₁ => by
        simp only [eW.symm_apply_apply]
        split_ifs
        · rw [Finset.sum_filter]
          exact Fintype.sum_equiv eW _ _ (fun w₂ => by simp only [eW.symm_apply_apply])
        · rfl)]
      simp_rw [Fintype.sum_prod_type]
      have hcollapse_p2 : ∀ p₁ : Fin r → Bool, ∀ q₁ : Fin m → Bool,
          (∑ p₂ : Fin r → Bool, ∑ q₂ : Fin m → Bool,
            if ballotValid s₀ (r + m) (eW.symm (p₂, q₂)) then
              if wordLift (r + m) (extendWord (r + m) (eW.symm (p₂, q₂))) -
                  wordLift (r + m) (extendWord (r + m) (eW.symm (p₁, q₁))) = d then (1 : ℝ) else 0
            else 0) =
          ∑ q₂ : Fin m → Bool,
            if ballotValid s₀ r p₁ ∧ suffixBallotValid s₀ r (onesTotal r (extendWord r p₁)) m q₂ then
              if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) =
                  (3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p₁) * u then (1 : ℝ) else 0
            else 0 := by
        intro p₁ q₁
        rw [Finset.sum_eq_single p₁]
        · refine Finset.sum_congr rfl fun q₂ _ => ?_
          have hdiff_iff : (wordLift (r + m) (extendWord (r + m) (eW.symm (p₁, q₂))) -
              wordLift (r + m) (extendWord (r + m) (eW.symm (p₁, q₁))) = d) ↔
              wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) =
                (3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p₁) * u :=
            wordLift_join_diff_eq p₁ q₁ q₂ u
          simp only [hvalid_pq p₁ q₂, hdiff_iff]
        · intro p₂ _ hpne
          refine Finset.sum_eq_zero fun q₂ _ => ?_
          split_ifs with hv hdeq
          · have hshell : (wordLift (r + m) (extendWord (r + m) (eW.symm (p₂, q₂))) -
                wordLift (r + m) (extendWord (r + m) (eW.symm (p₁, q₁)))) ∈ valShell (r + m) r := by
              rw [hdeq]; exact hd_shell
            have hpref := ((diff_mem_valShell_iff hr _ _).mp hshell).1
            exfalso; apply hpne; ext i
            have hp1i : (eW.symm (p₁, q₁)) ⟨i.val, lt_trans i.isLt hr⟩ = p₁ i := by
              dsimp [eW, joinWord]; simp [i.isLt]
            have hp2i : (eW.symm (p₂, q₂)) ⟨i.val, lt_trans i.isLt hr⟩ = p₂ i := by
              dsimp [eW, joinWord]; simp [i.isLt]
            have hi := hpref i
            rw [hp1i, hp2i] at hi
            exact hi.symm
          · rfl
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ p₁) hmem
      have hsimp : (∑ p₁ : Fin r → Bool, ∑ q₁ : Fin m → Bool,
          if ballotValid s₀ (r + m) (eW.symm (p₁, q₁)) then
            ∑ p₂ : Fin r → Bool, ∑ q₂ : Fin m → Bool,
              if ballotValid s₀ (r + m) (eW.symm (p₂, q₂)) then
                if wordLift (r + m) (extendWord (r + m) (eW.symm (p₂, q₂))) -
                    wordLift (r + m) (extendWord (r + m) (eW.symm (p₁, q₁))) = d then (1 : ℝ) else 0
              else 0
          else 0) =
          ∑ p : Fin r → Bool, if ballotValid s₀ r p then
            ∑ q₁ ∈ Finset.univ.filter (suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m),
              ∑ q₂ ∈ Finset.univ.filter (suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m),
                if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) =
                    (3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p) * u then (1 : ℝ) else 0
          else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · simp only [hvalid_pq p, hcollapse_p2 p, hp, true_and]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          split_ifs with hq₁
          · rw [Finset.sum_filter]
          · rfl
        · refine Finset.sum_eq_zero fun q₁ _ => ?_
          simp only [hvalid_pq p q₁, hp, false_and, ↓reduceIte]
      rw [hsimp, Finset.sum_filter]
    rw [hsplit_pair]
    have hinner_cross : ∀ p ∈ Finset.univ.filter (ballotValid s₀ r),
        (∑ q₁ ∈ Finset.univ.filter (suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m),
          ∑ q₂ ∈ Finset.univ.filter (suffixBallotValid s₀ r (onesTotal r (extendWord r p)) m),
            if wordLift m (extendWord m q₂) - wordLift m (extendWord m q₁) =
                (3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p) * u then (1 : ℝ) else 0) =
        crossZMod m (branchSuffixInd s₀ r (onesTotal r (extendWord r p)) m false)
          (branchSuffixInd s₀ r (onesTotal r (extendWord r p)) m true)
          ((3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r p) * u) :=
      fun p _ => suffix_pair_eq_crossZMod hm _ (odd_dilation_mul_eq_odd hm _ u hu)
    rw [Finset.sum_congr rfl hinner_cross]
    have ha_lt : ∀ p ∈ Finset.univ.filter (ballotValid s₀ r),
        onesTotal r (extendWord r p) ∈ Finset.range (r + 1) := by
      intro p _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      calc onesTotal r (extendWord r p) ≤ (Finset.range r).card := Finset.card_filter_le _ _
        _ = r := Finset.card_range r
    rw [← Finset.sum_fiberwise_of_maps_to ha_lt]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst : ∑ i ∈ (Finset.univ.filter (ballotValid s₀ r)).filter
          (fun p => onesTotal r (extendWord r p) = a),
        crossZMod m (branchSuffixInd s₀ r (onesTotal r (extendWord r i)) m false)
          (branchSuffixInd s₀ r (onesTotal r (extendWord r i)) m true)
          ((3 : ZMod (2 ^ m)) ^ onesTotal r (extendWord r i) * u) =
      ∑ _i ∈ (Finset.univ.filter (ballotValid s₀ r)).filter
          (fun p => onesTotal r (extendWord r p) = a),
        crossZMod m (branchSuffixInd s₀ r a m false)
          (branchSuffixInd s₀ r a m true) ((3 : ZMod (2 ^ m)) ^ a * u) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1; rw [Finset.filter_filter]; rfl
  · have hsum_neg : ∑ v : ZMod (2 ^ (L - r)), crossZMod (L - r) f₀ f₁ v * χ v =
        - ∑ v : ZMod (2 ^ (L - r)), crossZMod (L - r) f₀ f₁ v * χ v := by
      calc ∑ v : ZMod (2 ^ (L - r)), crossZMod (L - r) f₀ f₁ v * χ v
          = ∑ v : ZMod (2 ^ (L - r)), crossZMod (L - r) f₀ f₁ (-v) * χ (-v) :=
              (Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl).symm
        _ = ∑ v : ZMod (2 ^ (L - r)), -(crossZMod (L - r) f₀ f₁ v * χ v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [crossZMod_neg_arg, hodd]; ring
        _ = - ∑ v : ZMod (2 ^ (L - r)), crossZMod (L - r) f₀ f₁ v * χ v := by
              rw [Finset.sum_neg_distrib]
    linarith

/-! ## 2. Principal Declaration 2: `2^(L-M)`-Coset Radial Annihilation & Pythagoras -/

/-- **Principal Declaration 2 (`coarse_filtered_radial_coset_annihilation_and_shell_pythagoras`):**
Annihilation of all low valuation shells `r < L - M` by any `2 ^ (L - M)`-coarse-filtered
kernel, exact radial/non-radial orthogonal decomposition of `⟨K, A⟩`, and shell Pythagoras. -/
theorem coarse_filtered_radial_coset_annihilation_and_shell_pythagoras (L M : ℕ) (hML : M ≤ L)
    (K A : ZMod (2 ^ L) → ℝ) (hK : IsCoarseFiltered L M K) :
    (∀ r < L - M, ∑ d ∈ valShell L r, K d = 0) ∧
    (∑ d : ZMod (2 ^ L), K d * A d =
      K 0 * A 0 +
        (∑ r ∈ Finset.Ico (L - M) L, shellMean L A r * ∑ d ∈ valShell L r, K d) +
        ∑ r ∈ Finset.range L, ∑ d ∈ valShell L r, K d * (A d - shellMean L A r)) ∧
    (∀ r < L, ∑ d ∈ valShell L r, (A d) ^ 2 =
      ((valShell L r).card : ℝ) * (shellMean L A r) ^ 2 +
        ∑ d ∈ valShell L r, (A d - shellMean L A r) ^ 2) := by
  have hlow_zero : ∀ r < L - M, ∑ d ∈ valShell L r, K d = 0 := by
    intro r hr
    let g : ZMod (2 ^ L) → ZMod (2 ^ (L - M)) :=
      fun s => ((s.val % 2 ^ (L - M) : ℕ) : ZMod (2 ^ (L - M)))
    have hfib : ∀ q : ZMod (2 ^ (L - M)),
        Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = q) =
          Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = q.val) := by
      intro q; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      have hlt : s.val % 2 ^ (L - M) < 2 ^ (L - M) := Nat.mod_lt _ (pow_pos (by decide) _)
      constructor
      · intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv; exact hv
      · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact h
    have hcompat : ∀ d ∈ valShell L r, ∀ s : ZMod (2 ^ L), g s = g d → s ∈ valShell L r := by
      intro d hd s hs
      have hlt_s : s.val % 2 ^ (L - M) < 2 ^ (L - M) := Nat.mod_lt _ (pow_pos (by decide) _)
      have hlt_d : d.val % 2 ^ (L - M) < 2 ^ (L - M) := Nat.mod_lt _ (pow_pos (by decide) _)
      have h1 : s.val % 2 ^ (L - M) = d.val % 2 ^ (L - M) := by
        have hv := congrArg ZMod.val hs
        dsimp [g] at hv
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_s, Nat.mod_eq_of_lt hlt_d] at hv
        exact hv
      have hdvd : 2 ^ (r + 1) ∣ 2 ^ (L - M) := Nat.pow_dvd_pow 2 hr
      have hs_mod : s.val % 2 ^ (r + 1) = d.val % 2 ^ (r + 1) := by
        rw [← Nat.mod_mod_of_dvd s.val hdvd, h1, Nat.mod_mod_of_dvd d.val hdvd]
      simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [hs_mod, hd]
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (f := K) (g := g)]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq_nonempty : ((valShell L r).filter (fun d => g d = q)).Nonempty
    · obtain ⟨d₀, hd₀⟩ := hq_nonempty
      obtain ⟨hd₀_mem, hd₀_q⟩ := Finset.mem_filter.mp hd₀
      have hset_eq : (valShell L r).filter (fun d => g d = q) =
          Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = q.val) := by
        rw [← hfib q]; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hs => ⟨hcompat d₀ hd₀_mem s (hs.trans hd₀_q.symm), hs⟩⟩
      rw [hset_eq]; exact hK q
    · rw [Finset.not_nonempty_iff_eq_empty.mp hq_nonempty, Finset.sum_empty]
  refine ⟨hlow_zero, ?_, fun r hr => ?_⟩
  · rw [valShell_partition_univ L (fun d => K d * A d)]
    have hshell_decomp : ∀ r : ℕ, (∑ d ∈ valShell L r, K d * A d) =
        shellMean L A r * (∑ d ∈ valShell L r, K d) +
          ∑ d ∈ valShell L r, K d * (A d - shellMean L A r) := by
      intro r; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hshell_decomp, Finset.sum_add_distrib]
    have hsplit_range : (∑ r ∈ Finset.range L, shellMean L A r * ∑ d ∈ valShell L r, K d) =
        ∑ r ∈ Finset.Ico (L - M) L, shellMean L A r * ∑ d ∈ valShell L r, K d := by
      have hpart_r : Finset.range L = Finset.range (L - M) ∪ Finset.Ico (L - M) L := by
        ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj_r : Disjoint (Finset.range (L - M)) (Finset.Ico (L - M) L) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hpart_r, Finset.sum_union hdisj_r]
      have hz : (∑ r ∈ Finset.range (L - M), shellMean L A r * ∑ d ∈ valShell L r, K d) = 0 := by
        refine Finset.sum_eq_zero fun r hrm => ?_
        rw [hlow_zero r (Finset.mem_range.mp hrm), mul_zero]
      rw [hz, zero_add]
    rw [hsplit_range]; ring
  · have hcard_ne : ((valShell L r).card : ℝ) ≠ 0 := by
      have hmem : ((2 ^ r : ℕ) : ZMod (2 ^ L)) ∈ valShell L r := by
        have hlt : 2 ^ r < 2 ^ L := Nat.pow_lt_pow_right (by decide) hr
        have hlt1 : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)
        simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt1]
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, hmem⟩).ne'
    have hsum_mean : ∑ d ∈ valShell L r, A d = ((valShell L r).card : ℝ) * shellMean L A r := by
      unfold shellMean; field_simp [hcard_ne]
    have hsum_sq : ∑ d ∈ valShell L r, (A d - shellMean L A r) ^ 2 =
        (∑ d ∈ valShell L r, (A d) ^ 2) - ((valShell L r).card : ℝ) * (shellMean L A r) ^ 2 := by
      have h1 : ∑ d ∈ valShell L r, (A d - shellMean L A r) ^ 2 =
          ∑ d ∈ valShell L r, ((A d) ^ 2 - 2 * shellMean L A r * A d + (shellMean L A r) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hsum_mean]
      ring
    linarith

/-! ## 3. Principal Declaration 3: `2^M`-Filtered Autocorrelation Energy Reduction -/

/-- **Principal Declaration 3 (`filtered_additive_energy_threshold_a_reduction`):**
Exact coarse-filtered autocorrelation orthogonality, Cauchy-Schwarz `2^M`-filtered variance
identity, Threshold A sub-Main discrepancy reduction, and `> 2^27` scale non-vacuity witness. -/
theorem filtered_additive_energy_threshold_a_reduction (L M : ℕ) (hML : M ≤ L)
    (K f : ZMod (2 ^ L) → ℝ) (hK : IsCoarseFiltered L M K) :
    (∑ d : ZMod (2 ^ L), K d * autoZMod L f d = ∑ d : ZMod (2 ^ L), K d * autoFilt L M f d) ∧
    ((∑ d : ZMod (2 ^ L), K d * autoZMod L f d) ^ 2 ≤
      (∑ d : ZMod (2 ^ L), (K d) ^ 2) * (∑ d : ZMod (2 ^ L), (autoFilt L M f d) ^ 2)) ∧
    (∑ d : ZMod (2 ^ L), (autoFilt L M f d) ^ 2 =
      addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M) ∧
    ((0 < mass L f ∧
      (∑ d : ZMod (2 ^ L), (K d) ^ 2 ≤ 8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) ∧
      (addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M <
        (mass L f) ^ 4 / (8 * (2 : ℝ) ^ (L + M)))) →
      |∑ d : ZMod (2 ^ L), K d * autoZMod L f d| < (mass L f) ^ 2 / (2 : ℝ) ^ L) ∧
    (∃ L₀ M₀ : ℕ, M₀ ≤ L₀ ∧ 2 ^ 27 < 2 ^ L₀ ∧ (valShell L₀ 0).card = 2 ^ (L₀ - 1)) := by
  let g : ZMod (2 ^ L) → ZMod (2 ^ (L - M)) :=
    fun s => ((s.val % 2 ^ (L - M) : ℕ) : ZMod (2 ^ (L - M)))
  have hfib_eq : ∀ r : ZMod (2 ^ (L - M)),
      Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = r) =
        Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val) := by
    intro r; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    have hlt : s.val % 2 ^ (L - M) < 2 ^ (L - M) := Nat.mod_lt _ (pow_pos (by decide) _)
    constructor
    · intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv; exact hv
    · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact h
  have horth : ∑ d : ZMod (2 ^ L), K d * autoZMod L f d =
      ∑ d : ZMod (2 ^ L), K d * autoFilt L M f d := by
    have hproj0 : ∑ d : ZMod (2 ^ L), K d * (projAuto L M f (g d) / (2 : ℝ) ^ M) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := g)]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hc : ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = r),
          K d * (projAuto L M f (g d) / (2 : ℝ) ^ M) =
          (projAuto L M f r / (2 : ℝ) ^ M) *
            ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = r), K d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.mp hd).2, mul_comm]
      rw [hc, hfib_eq r, hK r, mul_zero]
    have hsub : ∑ d : ZMod (2 ^ L), K d * autoFilt L M f d =
        (∑ d : ZMod (2 ^ L), K d * autoZMod L f d) -
          ∑ d : ZMod (2 ^ L), K d * (projAuto L M f (g d) / (2 : ℝ) ^ M) := by
      rw [show (∑ d : ZMod (2 ^ L), K d * autoFilt L M f d) =
          ∑ d : ZMod (2 ^ L), (K d * autoZMod L f d - K d * (projAuto L M f (g d) / (2 : ℝ) ^ M)) from
        Finset.sum_congr rfl fun d _ => by
          unfold autoFilt
          change K d * (autoZMod L f d - projAuto L M f (g d) / (2 : ℝ) ^ M) = _
          ring, Finset.sum_sub_distrib]
    rw [hsub, hproj0, sub_zero]
  have hCS : (∑ d : ZMod (2 ^ L), K d * autoZMod L f d) ^ 2 ≤
      (∑ d : ZMod (2 ^ L), (K d) ^ 2) * (∑ d : ZMod (2 ^ L), (autoFilt L M f d) ^ 2) := by
    rw [horth]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ K (autoFilt L M f)
  have hfilt_norm : ∑ d : ZMod (2 ^ L), (autoFilt L M f d) ^ 2 =
      addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M := by
    have hpart : ∑ d : ZMod (2 ^ L), (autoFilt L M f d) ^ 2 =
        ∑ r : ZMod (2 ^ (L - M)),
          ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
            (autoFilt L M f d) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := g)]
      refine Finset.sum_congr rfl fun r _ => by rw [hfib_eq r]
    have hinner : ∀ r : ZMod (2 ^ (L - M)),
        ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
          (autoFilt L M f d) ^ 2 =
        (∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
          (autoZMod L f d) ^ 2) - (projAuto L M f r) ^ 2 / (2 : ℝ) ^ M := by
      intro r
      set F := Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val)
      have hcard : (F.card : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast card_fiber_coarse hML r
      have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
      set μ : ℝ := projAuto L M f r / (2 : ℝ) ^ M
      have hcongr : ∑ d ∈ F, (autoFilt L M f d) ^ 2 =
          ∑ d ∈ F, ((autoZMod L f d) ^ 2 - 2 * μ * autoZMod L f d + μ ^ 2) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hgd : g d = r := by
          have hd' : d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = r) := by
            rw [hfib_eq r]; exact hd
          exact (Finset.mem_filter.mp hd').2
        unfold autoFilt
        change (autoZMod L f d - projAuto L M f (g d) / (2 : ℝ) ^ M) ^ 2 = _
        rw [hgd]; dsimp [μ]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard]
      change (∑ d ∈ F, (autoZMod L f d) ^ 2) - 2 * μ * projAuto L M f r + (2 : ℝ) ^ M * μ ^ 2 = _
      dsimp [μ]; field_simp [h2M_ne]; ring
    rw [hpart]
    simp_rw [hinner, Finset.sum_sub_distrib]
    have hsum_full : (∑ r : ZMod (2 ^ (L - M)),
        ∑ d ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
          (autoZMod L f d) ^ 2) = ∑ d : ZMod (2 ^ L), (autoZMod L f d) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := g)]
      refine Finset.sum_congr rfl fun r _ => by rw [hfib_eq r]
    rw [hsum_full, autoZMod_sq_sum_eq_addEnergy, ← Finset.sum_div, projAuto_sq_sum_eq_projAddEnergy L M]
  refine ⟨horth, hCS, hfilt_norm, ?_, 30, 10, by decide, by decide, ?_⟩
  · rintro ⟨hmass, hKnorm, hEnorm⟩
    have hE_nonneg : 0 ≤ ∑ d : ZMod (2 ^ L), (autoFilt L M f d) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hfilt_norm] at hCS hE_nonneg
    have hprod_lt : (∑ d : ZMod (2 ^ L), (K d) ^ 2) *
        (addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M) <
        ((mass L f) ^ 2 / (2 : ℝ) ^ L) ^ 2 := by
      have h1 : (∑ d : ZMod (2 ^ L), (K d) ^ 2) *
          (addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M) ≤
          (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) *
            (addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_right hKnorm hE_nonneg
      have h2 : (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) *
          (addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M) <
          (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) * ((mass L f) ^ 4 / (8 * (2 : ℝ) ^ (L + M))) :=
        mul_lt_mul_of_pos_left hEnorm (by positivity)
      have h3 : (8 * (2 : ℝ) ^ M / (2 : ℝ) ^ L) * ((mass L f) ^ 4 / (8 * (2 : ℝ) ^ (L + M))) =
          ((mass L f) ^ 2 / (2 : ℝ) ^ L) ^ 2 := by
        have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
        have h2L_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
        rw [pow_add]; field_simp [h2M_ne, h2L_ne]
      linarith
    have hsq_lt : (∑ d : ZMod (2 ^ L), K d * autoZMod L f d) ^ 2 <
        ((mass L f) ^ 2 / (2 : ℝ) ^ L) ^ 2 := lt_of_le_of_lt hCS hprod_lt
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt (by positivity))
  · let φ : Fin (2 ^ 29) → ZMod (2 ^ 30) := fun q => ((2 * q.val + 1 : ℕ) : ZMod (2 ^ 30))
    rw [← Finset.card_fin (2 ^ 29)]
    refine (Finset.card_bij (fun q _ => φ q) ?_ ?_ ?_).symm
    · intro q _
      have hlt : 2 * q.val + 1 < 2 ^ 30 := by omega
      simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro q₁ _ q₂ _ hq
      have hlt1 : 2 * q₁.val + 1 < 2 ^ 30 := by omega
      have hlt2 : 2 * q₂.val + 1 < 2 ^ 30 := by omega
      have hv := congrArg ZMod.val hq
      simp only [φ] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    · intro d hd
      simp only [valShell, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have hd_lt : d.val < 2 ^ 30 := ZMod.val_lt d
      refine ⟨⟨d.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective
      have heq : 2 * (d.val / 2) + 1 = d.val := by omega
      have hlt : 2 * (d.val / 2) + 1 < 2 ^ 30 := heq.symm ▸ hd_lt
      dsimp [φ]; rw [ZMod.val_natCast]; omega

end CollatzAnalytic.ValuationShellMultiplicativeConvolution

/- APAF Bioinformatics | ValuationShellMultiplicativeConvolution.lean | Approved | 2026-12-10 -/
