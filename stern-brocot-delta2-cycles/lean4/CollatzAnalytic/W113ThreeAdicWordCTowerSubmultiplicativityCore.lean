/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore

/-!
# Lossless Sub-Multiplicative `3`-Adic Tower Law for `wordC` (`Track 73C`, `#503`)

Proves an exact, constant-`1` sub-multiplicative `3`-adic additive-energy tower inequality under
Cartesian word concatenation `u' ++ u''`:

1. **Exact `wordC` Concatenation Formula (`0` Premises):**
   For `u' : Fin K' → Bool` and `u'' : Fin K'' → Bool` with `onesTotal K'' (extendWord K'' u'') = A''`,
   `wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u' u'')) = 3 ^ A'' * wordC K' u' + 2 ^ K' * wordC K'' u''`.
2. **Lossless Sub-Multiplicative `3`-Adic Energy (`0` Premises):**
   Every `mod 3^{A' + A''}` additive collision forces a `mod 3^{A''}` suffix collision (since
   `gcd(2^{K'}, 3^{A''}) = 1`), shifting the prefix to a congruent `mod 3^{A'}` problem controlled
   with constant `1` by `#502`'s shifted Cauchy-Schwarz bound:
   `E_+^{(3^{A' + A''})}(ν_{U' × U''}) ≤ E_+^{(3^{A'})}(ν_{U'}) * E_+^{(3^{A''})}(ν_{U''})`.
3. **Iterated `B`-Block Tower Bound (`0` Premises):**
   Induces sub-multiplicativity over arbitrary lists of fixed-ones Cartesian word blocks.
-/

namespace CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore

private instance instNeZeroThreePow23C (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-- Cartesian concatenation of `K'`-bit prefix slices `U'` and `K''`-bit suffix slices `U''`. -/
noncomputable def wordCProductSet {K' K'' : ℕ}
    (U' : Finset (Fin K' → Bool)) (U'' : Finset (Fin K'' → Bool)) :
    Finset (Fin (K' + K'') → Bool) :=
  (U' ×ˢ U'').image (fun p => concatWord K' K'' p.1 p.2)

lemma wordC_concatWord_eq {K' K'' A'' : ℕ}
    (u' : Fin K' → Bool) (u'' : Fin K'' → Bool)
    (hu'' : onesTotal K'' (extendWord K'' u'') = A'') :
    wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u' u'')) =
      3 ^ A'' * wordC K' (extendWord K' u') + 2 ^ K' * wordC K'' (extendWord K'' u'') := by
  let w := extendWord (K' + K'') (concatWord K' K'' u' u'')
  have happ := wordC_append K' K'' w
  have hpre : ∀ k < K', w k = extendWord K' u' k := fun k hk => by
    have hk_tot : k < K' + K'' := by omega
    simp [w, extendWord, hk_tot, hk, concatWord]
  have hsuf : ∀ k < K'', w (k + K') = extendWord K'' u'' k := fun k hk => by
    have hk_tot : k + K' < K' + K'' := by omega
    have hnot : ¬ (k + K' < K') := by omega
    simp only [w, extendWord, hk_tot, hk, ↓reduceDIte, hnot, concatWord]
    exact congrArg u'' (Fin.ext (by simp [Nat.add_sub_cancel]))
  have h1 : wordC K' w = wordC K' (extendWord K' u') := wordC_congr hpre
  have h2 : wordC K'' (fun j => w (j + K')) = wordC K'' (extendWord K'' u'') := wordC_congr hsuf
  have hA : onesTotal K'' (fun j => w (j + K')) = A'' := by
    rw [onesTotal_congr hsuf, hu'']
  change wordC (K' + K'') w = _
  rw [happ, h1, h2, hA]

lemma onesTotal_concatWord_eq {K' K'' A' A'' : ℕ}
    (u' : Fin K' → Bool) (u'' : Fin K'' → Bool)
    (hu' : onesTotal K' (extendWord K' u') = A')
    (hu'' : onesTotal K'' (extendWord K'' u'') = A'') :
    onesTotal (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u' u'')) = A' + A'' := by
  rw [onesTotal_extendWord_eq_finOnesPrefix,
    (finOnesPrefix_concatWord K' K'' u' u'').2 (K' + K'') (Nat.le_add_right K' K'') le_rfl,
    Nat.add_sub_cancel_left, ← onesTotal_extendWord_eq_finOnesPrefix K' u',
    ← onesTotal_extendWord_eq_finOnesPrefix K'' u'', hu', hu'']

/-- **Exact 2-Stage Congruence Factorization for `wordC` Concatenation (`0` Premises, `#503`):**
A `mod 3^{A' + A''}` additive collision of `concatWord uᵢ' uᵢ''` factors into a `mod 3^{A''}`
suffix collision `3^{A''} ∣ Δ''` together with a shifted `mod 3^{A'}` prefix collision
`Δ' ≡ -((2^K' : ℤ) * (Δ'' / 3^{A''})) (mod 3^{A'})`. -/
theorem wordC_append_three_adic_collision_factorization {K' K'' A' A'' : ℕ}
    (u₁' u₂' u₃' u₄' : Fin K' → Bool) (u₁'' u₂'' u₃'' u₄'' : Fin K'' → Bool)
    (h1'' : onesTotal K'' (extendWord K'' u₁'') = A'')
    (h2'' : onesTotal K'' (extendWord K'' u₂'') = A'')
    (h3'' : onesTotal K'' (extendWord K'' u₃'') = A'')
    (h4'' : onesTotal K'' (extendWord K'' u₄'') = A'')
    (hcoll : ((wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₁' u₁'')) : ℤ) +
        wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₂' u₂'')) -
        wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₃' u₃'')) -
        wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₄' u₄'')) : ZMod (3 ^ (A' + A''))) = 0) :
    let Δ' : ℤ := (wordC K' (extendWord K' u₁') : ℤ) + wordC K' (extendWord K' u₂') -
      wordC K' (extendWord K' u₃') - wordC K' (extendWord K' u₄')
    let Δ'' : ℤ := (wordC K'' (extendWord K'' u₁'') : ℤ) + wordC K'' (extendWord K'' u₂'') -
      wordC K'' (extendWord K'' u₃'') - wordC K'' (extendWord K'' u₄'')
    ((Δ'' : ℤ) : ZMod (3 ^ A'')) = 0 ∧
      ((Δ' : ℤ) : ZMod (3 ^ A')) =
        ((-((2 : ℤ) ^ K' * (Δ'' / (3 : ℤ) ^ A'')) : ℤ) : ZMod (3 ^ A')) := by
  intro Δ' Δ''
  set D : ℤ := (wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₁' u₁'')) : ℤ) +
    wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₂' u₂'')) -
    wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₃' u₃'')) -
    wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u₄' u₄''))
  have hD_eq : D = (3 : ℤ) ^ A'' * Δ' + (2 : ℤ) ^ K' * Δ'' := by
    dsimp [D, Δ', Δ'']
    have e1 := wordC_concatWord_eq u₁' u₁'' h1''
    have e2 := wordC_concatWord_eq u₂' u₂'' h2''
    have e3 := wordC_concatWord_eq u₃' u₃'' h3''
    have e4 := wordC_concatWord_eq u₄' u₄'' h4''
    push_cast [e1, e2, e3, e4]
    ring
  have hD0 : ((D : ℤ) : ZMod (3 ^ (A' + A''))) = 0 := by
    dsimp [D]; push_cast at hcoll ⊢; exact hcoll
  have hdvd_tot : ((3 : ℤ) ^ (A' + A'')) ∣ D :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd D (3 ^ (A' + A''))).mp hD0
  have h3_dvd : ((3 : ℤ) ^ A'') ∣ ((3 : ℤ) ^ (A' + A'')) := by
    refine ⟨(3 : ℤ) ^ A', ?_⟩
    rw [pow_add]; ring
  have hdvd_A''_D : ((3 : ℤ) ^ A'') ∣ D := h3_dvd.trans hdvd_tot
  have hdvd_2K_Delta'' : ((3 : ℤ) ^ A'') ∣ ((2 : ℤ) ^ K' * Δ'') := by
    have hsub : (2 : ℤ) ^ K' * Δ'' = D - (3 : ℤ) ^ A'' * Δ' := by linarith [hD_eq]
    rw [hsub]
    exact Int.dvd_sub hdvd_A''_D ⟨Δ', rfl⟩
  have hcop : IsCoprime ((3 : ℤ) ^ A'') ((2 : ℤ) ^ K') := by
    exact_mod_cast (Nat.Coprime.pow A'' K' (by decide : Nat.Coprime 3 2)).isCoprime
  have hdvd_Delta'' : ((3 : ℤ) ^ A'') ∣ Δ'' := hcop.dvd_of_dvd_mul_left hdvd_2K_Delta''
  have hmod'' : ((Δ'' : ℤ) : ZMod (3 ^ A'')) = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd Δ'' (3 ^ A'')).mpr hdvd_Delta''
  rcases hdvd_Delta'' with ⟨k'', hk''⟩
  have h3A''_pos : (0 : ℤ) < (3 : ℤ) ^ A'' := by positivity
  have hdiv_eq : Δ'' / (3 : ℤ) ^ A'' = k'' := by
    rw [hk'', mul_comm, Int.mul_ediv_cancel _ h3A''_pos.ne']
  have hD_fac : D = (3 : ℤ) ^ A'' * (Δ' + (2 : ℤ) ^ K' * k'') := by
    rw [hD_eq, hk'']; ring
  have htot_fac : (3 : ℤ) ^ (A' + A'') = (3 : ℤ) ^ A'' * (3 : ℤ) ^ A' := by
    rw [pow_add, mul_comm]
  have hdvd_A' : ((3 : ℤ) ^ A') ∣ (Δ' + (2 : ℤ) ^ K' * k'') := by
    rcases hdvd_tot with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : (3 : ℤ) ^ A'' * (Δ' + (2 : ℤ) ^ K' * k'') = (3 : ℤ) ^ A'' * ((3 : ℤ) ^ A' * m) := by
      calc (3 : ℤ) ^ A'' * (Δ' + (2 : ℤ) ^ K' * k'') = D := hD_fac.symm
        _ = (3 : ℤ) ^ (A' + A'') * m := hm
        _ = (3 : ℤ) ^ A'' * ((3 : ℤ) ^ A' * m) := by rw [htot_fac, mul_assoc]
    exact mul_left_cancel₀ h3A''_pos.ne' hm'
  have hmod' : ((Δ' : ℤ) : ZMod (3 ^ A')) =
      ((-((2 : ℤ) ^ K' * (Δ'' / (3 : ℤ) ^ A'')) : ℤ) : ZMod (3 ^ A')) := by
    rw [hdiv_eq]
    have hzero : ((Δ' + (2 : ℤ) ^ K' * k'' : ℤ) : ZMod (3 ^ A')) = 0 := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ A')).mpr hdvd_A'
    push_cast at hzero ⊢
    linear_combination hzero
  exact ⟨hmod'', hmod'⟩

/-- **Lossless Sub-Multiplicative `3`-Adic Tower Inequality (`0` Premises, `#503`):**
For any fixed-ones word slices `U'` (`onesTotal = A'`) and `U''` (`onesTotal = A''`),
`E_+^{(3^{A' + A''})}(ν_{U' × U''}) ≤ E_+^{(3^{A'})}(ν_{U'}) * E_+^{(3^{A''})}(ν_{U''})`. -/
theorem three_adic_wordC_additive_energy_submultiplicative {K' K'' A' A'' : ℕ}
    (U' : Finset (Fin K' → Bool)) (U'' : Finset (Fin K'' → Bool))
    (_hU' : ∀ u' ∈ U', onesTotal K' (extendWord K' u') = A')
    (hU'' : ∀ u'' ∈ U'', onesTotal K'' (extendWord K'' u'') = A'') :
    zmodAdditiveEnergyMod (3 ^ (A' + A''))
        (wordCThreeAdicMeasure (K' + K'') (A' + A'') (wordCProductSet U' U'')) ≤
      zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U') *
        zmodAdditiveEnergyMod (3 ^ A'') (wordCThreeAdicMeasure K'' A'' U'') := by
  let U := wordCProductSet U' U''
  by_cases hne : U'.Nonempty ∧ U''.Nonempty
  · have hUne : U.Nonempty := by
      rcases hne with ⟨⟨u', hu'⟩, ⟨u'', hu''⟩⟩
      exact ⟨concatWord K' K'' u' u'', Finset.mem_image.mpr ⟨(u', u''),
        Finset.mem_product.mpr ⟨hu', hu''⟩, rfl⟩⟩
    have hU_card : U.card = U'.card * U''.card := by
      dsimp [U, wordCProductSet]
      rw [Finset.card_image_of_injective _ (concatWord_injective K' K''), Finset.card_product]
    let f := fun x : Fin (K' + K'') → Bool =>
      (wordC (K' + K'') (extendWord (K' + K'') x) : ZMod (3 ^ (A' + A'')))
    let f' := fun x : Fin K' → Bool => (wordC K' (extendWord K' x) : ZMod (3 ^ A'))
    let f'' := fun x : Fin K'' → Bool => (wordC K'' (extendWord K'' x) : ZMod (3 ^ A''))
    let Q := (U ×ˢ U) ×ˢ (U ×ˢ U)
    let Q' := (U' ×ˢ U') ×ˢ (U' ×ˢ U')
    let Q'' := (U'' ×ˢ U'') ×ˢ (U'' ×ˢ U'')
    let coll : Finset _ := Q.filter (fun q => f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2 = 0)
    let coll'' : Finset _ := Q''.filter (fun q'' => f'' q''.1.1 + f'' q''.1.2 - f'' q''.2.1 - f'' q''.2.2 = 0)
    let shiftOf'' : ((Fin K'' → Bool) × (Fin K'' → Bool)) × ((Fin K'' → Bool) × (Fin K'' → Bool)) →
        ZMod (3 ^ A') := fun q'' =>
      let Δ'' : ℤ := (wordC K'' (extendWord K'' q''.1.1) : ℤ) + wordC K'' (extendWord K'' q''.1.2) -
        wordC K'' (extendWord K'' q''.2.1) - wordC K'' (extendWord K'' q''.2.2)
      ((-((2 : ℤ) ^ K' * (Δ'' / (3 : ℤ) ^ A'')) : ℤ) : ZMod (3 ^ A'))
    let coll'Of : _ → Finset _ := fun q'' =>
      Q'.filter (fun q' => f' q'.1.1 + f' q'.1.2 - f' q'.2.1 - f' q'.2.2 = shiftOf'' q'')
    let S_prod := coll''.sigma coll'Of
    let pack4 :
        (Σ q'' : ((Fin K'' → Bool) × (Fin K'' → Bool)) × ((Fin K'' → Bool) × (Fin K'' → Bool)),
          ((Fin K' → Bool) × (Fin K' → Bool)) × ((Fin K' → Bool) × (Fin K' → Bool))) →
        ((Fin (K' + K'') → Bool) × (Fin (K' + K'') → Bool)) ×
          ((Fin (K' + K'') → Bool) × (Fin (K' + K'') → Bool)) := fun s =>
      ((concatWord K' K'' s.2.1.1 s.1.1.1, concatWord K' K'' s.2.1.2 s.1.1.2),
       (concatWord K' K'' s.2.2.1 s.1.2.1, concatWord K' K'' s.2.2.2 s.1.2.2))
    have hcov_coll : ∀ q ∈ coll, ∃ s ∈ S_prod, pack4 s = q := fun q hq => by
      have hqm := Finset.mem_filter.mp hq
      have hqs := Finset.mem_product.mp hqm.1
      have hq1 := Finset.mem_product.mp hqs.1
      have hq2 := Finset.mem_product.mp hqs.2
      rcases Finset.mem_image.mp hq1.1 with ⟨⟨u1', u1''⟩, hp1, hu1⟩
      rcases Finset.mem_image.mp hq1.2 with ⟨⟨u2', u2''⟩, hp2, hu2⟩
      rcases Finset.mem_image.mp hq2.1 with ⟨⟨u3', u3''⟩, hp3, hu3⟩
      rcases Finset.mem_image.mp hq2.2 with ⟨⟨u4', u4''⟩, hp4, hu4⟩
      have hp1m := Finset.mem_product.mp hp1; have hp2m := Finset.mem_product.mp hp2
      have hp3m := Finset.mem_product.mp hp3; have hp4m := Finset.mem_product.mp hp4
      let q' := ((u1', u2'), (u3', u4'))
      let q'' := ((u1'', u2''), (u3'', u4''))
      have hcollZ : ((wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u1' u1'')) : ℤ) +
          wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u2' u2'')) -
          wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u3' u3'')) -
          wordC (K' + K'') (extendWord (K' + K'') (concatWord K' K'' u4' u4'')) :
          ZMod (3 ^ (A' + A''))) = 0 := by
        have h0 := hqm.2
        dsimp [f] at h0
        rw [← hu1, ← hu2, ← hu3, ← hu4] at h0
        push_cast at h0 ⊢; exact h0
      have hfac := wordC_append_three_adic_collision_factorization u1' u2' u3' u4' u1'' u2'' u3'' u4''
        (hU'' _ hp1m.2) (hU'' _ hp2m.2) (hU'' _ hp3m.2) (hU'' _ hp4m.2) hcollZ
      dsimp only at hfac
      have hq''_mem : q'' ∈ coll'' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hp1m.2, hp2m.2⟩, Finset.mem_product.mpr ⟨hp3m.2, hp4m.2⟩⟩, ?_⟩
        have h1 := hfac.1
        dsimp [f'', q'']
        push_cast at h1 ⊢
        exact h1
      have hq'_mem : q' ∈ coll'Of q'' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hp1m.1, hp2m.1⟩, Finset.mem_product.mpr ⟨hp3m.1, hp4m.1⟩⟩, ?_⟩
        have h2 := hfac.2
        dsimp [f', shiftOf'', q', q'']
        push_cast at h2 ⊢
        exact h2
      refine ⟨⟨q'', q'⟩, Finset.mem_sigma.mpr ⟨hq''_mem, hq'_mem⟩, ?_⟩
      exact Prod.ext (Prod.ext hu1 hu2) (Prod.ext hu3 hu4)
    have hcard_coll : coll.card ≤ S_prod.card := by
      have hsub_fin : coll ⊆ S_prod.image pack4 := fun q hq => by
        rcases hcov_coll q hq with ⟨s, hs, hsq⟩
        exact Finset.mem_image.mpr ⟨s, hs, hsq⟩
      exact (Finset.card_le_card hsub_fin).trans (Finset.card_image_le)
    have hE_tot_eq : zmodAdditiveEnergyMod (3 ^ (A' + A'')) (wordCThreeAdicMeasure (K' + K'') (A' + A'') U) =
        (coll.card : ℝ) / (U.card : ℝ) ^ 4 := by
      have hps := pushforward_shift_additive_energy_eq U hUne f 0
      have hν : (fun r => ((U.filter (fun u => f u = r)).card : ℝ) / (U.card : ℝ)) =
          wordCThreeAdicMeasure (K' + K'') (A' + A'') U := by
        ext r; simp [wordCThreeAdicMeasure, hUne, f]
      rw [hν] at hps
      simp only [sub_zero] at hps
      unfold zmodAdditiveEnergyMod; simpa only [sq] using hps.symm
    have hE''_eq : zmodAdditiveEnergyMod (3 ^ A'') (wordCThreeAdicMeasure K'' A'' U'') =
        (coll''.card : ℝ) / (U''.card : ℝ) ^ 4 := by
      have hps := pushforward_shift_additive_energy_eq U'' hne.2 f'' 0
      have hν : (fun r => ((U''.filter (fun u => f'' u = r)).card : ℝ) / (U''.card : ℝ)) =
          wordCThreeAdicMeasure K'' A'' U'' := by
        ext r; simp [wordCThreeAdicMeasure, hne.2, f'']
      rw [hν] at hps
      simp only [sub_zero] at hps
      unfold zmodAdditiveEnergyMod; simpa only [sq] using hps.symm
    have hU'_pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hne.1.card_pos
    have hU''_pos : (0 : ℝ) < (U''.card : ℝ) := Nat.cast_pos.mpr hne.2.card_pos
    have hE'_bound : ∀ q'' ∈ coll'', ((coll'Of q'').card : ℝ) ≤
        (U'.card : ℝ) ^ 4 * zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U') := fun q'' _ => by
      have hps := pushforward_shift_additive_energy_eq U' hne.1 f' (shiftOf'' q'')
      have hν : (fun r => ((U'.filter (fun u => f' u = r)).card : ℝ) / (U'.card : ℝ)) =
          wordCThreeAdicMeasure K' A' U' := by
        ext r; simp [wordCThreeAdicMeasure, hne.1, f']
      rw [hν] at hps
      have hsh := zmod_shifted_additive_energy_le_self (3 ^ A')
        (addGroupConv (wordCThreeAdicMeasure K' A' U') (wordCThreeAdicMeasure K' A' U')) (shiftOf'' q'')
      have hdiv : ((Q'.filter (fun q => f' q.1.1 + f' q.1.2 - f' q.2.1 - f' q.2.2 = shiftOf'' q'')).card : ℝ) /
          (U'.card : ℝ) ^ 4 ≤ zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U') := by
        simpa only [sq, zmodAdditiveEnergyMod] using hps.trans_le hsh
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (U'.card : ℝ) ^ 4)).mp hdiv |>.trans_eq (by ring)
    have hS_prod_card : (S_prod.card : ℝ) ≤ (coll''.card : ℝ) *
        ((U'.card : ℝ) ^ 4 * zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U')) := by
      have hNat : S_prod.card = ∑ q'' ∈ coll'', (coll'Of q'').card :=
        Finset.card_sigma (s := coll'') (t := coll'Of)
      have hR : (S_prod.card : ℝ) = ∑ q'' ∈ coll'', ((coll'Of q'').card : ℝ) := by exact_mod_cast hNat
      rw [hR]
      exact (Finset.sum_le_sum hE'_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hU4_eq : (U.card : ℝ) ^ 4 = (U'.card : ℝ) ^ 4 * (U''.card : ℝ) ^ 4 := by
      have hR : (U.card : ℝ) = (U'.card : ℝ) * (U''.card : ℝ) := by exact_mod_cast hU_card
      rw [hR]; ring
    calc zmodAdditiveEnergyMod (3 ^ (A' + A'')) (wordCThreeAdicMeasure (K' + K'') (A' + A'') U)
        = (coll.card : ℝ) / (U.card : ℝ) ^ 4 := hE_tot_eq
      _ ≤ (S_prod.card : ℝ) / (U.card : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_coll) (by positivity)
      _ ≤ ((coll''.card : ℝ) * ((U'.card : ℝ) ^ 4 *
              zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U'))) /
            ((U'.card : ℝ) ^ 4 * (U''.card : ℝ) ^ 4) := by
            rw [hU4_eq]; exact div_le_div_of_nonneg_right hS_prod_card (by positivity)
      _ = zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U') *
            ((coll''.card : ℝ) / (U''.card : ℝ) ^ 4) := by
            field_simp [hU'_pos.ne', hU''_pos.ne']
      _ = zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U') *
            zmodAdditiveEnergyMod (3 ^ A'') (wordCThreeAdicMeasure K'' A'' U'') := by rw [← hE''_eq]
  · have hemp : U = ∅ := by
      rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      dsimp [U, wordCProductSet]
      rcases hne with h | h <;> simp [h]
    have hν0 : wordCThreeAdicMeasure (K' + K'') (A' + A'') ∅ = 0 := by ext r; simp [wordCThreeAdicMeasure]
    have hlhs : zmodAdditiveEnergyMod (3 ^ (A' + A''))
        (wordCThreeAdicMeasure (K' + K'') (A' + A'') U) = 0 := by
      rw [hemp, hν0]; simp [zmodAdditiveEnergyMod, addGroupConv]
    rw [hlhs]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## 2. Iterated `B`-Block `3`-Adic Tower Sub-Multiplicativity (`0` Premises) -/

/-- Total word length of a list of fixed-ones slices. -/
def towerTotalLen : List (Σ K : ℕ, ℕ × Finset (Fin K → Bool)) → ℕ
  | [] => 0
  | b :: bs => b.1 + towerTotalLen bs

/-- Total `1`-count of a list of fixed-ones slices. -/
def towerTotalOnes : List (Σ K : ℕ, ℕ × Finset (Fin K → Bool)) → ℕ
  | [] => 0
  | b :: bs => b.2.1 + towerTotalOnes bs

/-- Iterated Cartesian concatenation set of a list of fixed-ones slices. -/
noncomputable def wordCTowerSet :
    ∀ (bs : List (Σ K : ℕ, ℕ × Finset (Fin K → Bool))), Finset (Fin (towerTotalLen bs) → Bool)
  | [] => {fun i => Fin.elim0 i}
  | b :: bs => wordCProductSet b.2.2 (wordCTowerSet bs)

private lemma wordCTowerSet_ones :
    ∀ (bs : List (Σ K : ℕ, ℕ × Finset (Fin K → Bool))),
      (∀ b ∈ bs, ∀ u ∈ b.2.2, onesTotal b.1 (extendWord b.1 u) = b.2.1) →
      ∀ u ∈ wordCTowerSet bs, onesTotal (towerTotalLen bs) (extendWord (towerTotalLen bs) u) = towerTotalOnes bs
  | [], _, u, _ => by
      unfold towerTotalLen towerTotalOnes onesTotal
      rw [Finset.range_zero]
      exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq Finset.card_empty)
  | b :: bs, hvalid, u, hu => by
      rcases Finset.mem_image.mp hu with ⟨⟨u', u''⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hu', hu''⟩
      have hb' := hvalid b (by simp) u' hu'
      have hbs'' := wordCTowerSet_ones bs (fun c hc => hvalid c (by simp [hc])) u'' hu''
      exact onesTotal_concatWord_eq u' u'' hb' hbs''

/-- **Iterated `B`-Block `3`-Adic Tower Inequality (`0` Premises, `#503`):**
Induces lossless `3`-adic energy sub-multiplicativity over arbitrary lists of Cartesian slices. -/
theorem three_adic_wordC_iterated_tower_energy_bound :
    ∀ (bs : List (Σ K : ℕ, ℕ × Finset (Fin K → Bool))),
      (∀ b ∈ bs, ∀ u ∈ b.2.2, onesTotal b.1 (extendWord b.1 u) = b.2.1) →
      zmodAdditiveEnergyMod (3 ^ towerTotalOnes bs)
          (wordCThreeAdicMeasure (towerTotalLen bs) (towerTotalOnes bs) (wordCTowerSet bs)) ≤
        (bs.map (fun b => zmodAdditiveEnergyMod (3 ^ b.2.1)
          (wordCThreeAdicMeasure b.1 b.2.1 b.2.2))).prod
  | [], _ => by
      have hsub : Subsingleton (ZMod (3 ^ 0)) := ⟨fun a b => by
        have ha : a.val = 0 := by have := ZMod.val_lt a; omega
        have hb : b.val = 0 := by have := ZMod.val_lt b; omega
        rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ha, hb]⟩
      have hν : wordCThreeAdicMeasure 0 0 ({fun i => Fin.elim0 i} : Finset (Fin 0 → Bool)) =
          fun _ => 1 := by
        ext r
        have hr0 : r = 0 := @Subsingleton.elim _ hsub r 0
        subst hr0
        simp [wordCThreeAdicMeasure, wordC]
      change zmodAdditiveEnergyMod (3 ^ 0)
        (wordCThreeAdicMeasure 0 0 ({fun i => Fin.elim0 i} : Finset (Fin 0 → Bool))) ≤ 1
      rw [hν]
      unfold zmodAdditiveEnergyMod addGroupConv
      rw [Fintype.sum_eq_single (0 : ZMod (3 ^ 0)) fun y hy =>
        (hy (@Subsingleton.elim _ hsub y 0)).elim]
      rw [Fintype.sum_eq_single (0 : ZMod (3 ^ 0)) fun y hy =>
        (hy (@Subsingleton.elim _ hsub y 0)).elim]
      norm_num
  | b :: bs, hvalid => by
      have hb' : ∀ u ∈ b.2.2, onesTotal b.1 (extendWord b.1 u) = b.2.1 :=
        fun u hu => hvalid b (by simp) u hu
      have hbs'' : ∀ u ∈ wordCTowerSet bs,
          onesTotal (towerTotalLen bs) (extendWord (towerTotalLen bs) u) = towerTotalOnes bs :=
        wordCTowerSet_ones bs (fun c hc => hvalid c (by simp [hc]))
      have hstep := three_adic_wordC_additive_energy_submultiplicative b.2.2 (wordCTowerSet bs) hb' hbs''
      have hih := three_adic_wordC_iterated_tower_energy_bound bs (fun c hc => hvalid c (by simp [hc]))
      have hb_nn : 0 ≤ zmodAdditiveEnergyMod (3 ^ b.2.1) (wordCThreeAdicMeasure b.1 b.2.1 b.2.2) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simpa [towerTotalLen, towerTotalOnes, wordCTowerSet, List.prod_cons] using
        hstep.trans (mul_le_mul_of_nonneg_left hih hb_nn)

/-- **Principal Declaration `#503` (`Track 73C`: Lossless Sub-Multiplicative `3`-Adic Tower Law):** -/
theorem w113_three_adic_wordC_tower_submultiplicativity :
    (∀ {K' K'' A' A'' : ℕ} (U' : Finset (Fin K' → Bool)) (U'' : Finset (Fin K'' → Bool)),
      (∀ u' ∈ U', onesTotal K' (extendWord K' u') = A') →
      (∀ u'' ∈ U'', onesTotal K'' (extendWord K'' u'') = A'') →
      zmodAdditiveEnergyMod (3 ^ (A' + A''))
          (wordCThreeAdicMeasure (K' + K'') (A' + A'') (wordCProductSet U' U'')) ≤
        zmodAdditiveEnergyMod (3 ^ A') (wordCThreeAdicMeasure K' A' U') *
          zmodAdditiveEnergyMod (3 ^ A'') (wordCThreeAdicMeasure K'' A'' U'')) ∧
    (∀ (bs : List (Σ K : ℕ, ℕ × Finset (Fin K → Bool))),
      (∀ b ∈ bs, ∀ u ∈ b.2.2, onesTotal b.1 (extendWord b.1 u) = b.2.1) →
      zmodAdditiveEnergyMod (3 ^ towerTotalOnes bs)
          (wordCThreeAdicMeasure (towerTotalLen bs) (towerTotalOnes bs) (wordCTowerSet bs)) ≤
        (bs.map (fun b => zmodAdditiveEnergyMod (3 ^ b.2.1)
          (wordCThreeAdicMeasure b.1 b.2.1 b.2.2))).prod) :=
  ⟨fun U' U'' h1 h2 => three_adic_wordC_additive_energy_submultiplicative U' U'' h1 h2,
   three_adic_wordC_iterated_tower_energy_bound⟩

end CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore

-- APAF Bioinformatics | W113ThreeAdicWordCTowerSubmultiplicativityCore.lean | Approved | 2026-12-17
