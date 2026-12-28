/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
import CollatzSynthesis.DoubleExpStationaryLp

/-!
# Unconditional `T0-prefix` Flattening Base (`SB #723` Base)

Pure-`Finset`/`ZMod`/`Real`/`Complex`, zero-`MeasureTheory` foundations for unconditional
`T0-prefix` (`unshifted` and `shifted`) flattening on `p = 3`, all `3 ∤ c`, `α = 1`
(`collatz_conjecture_closed = false`, `wall3_q1_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy hub imports):

1. **Exact Ramanujan mean-tail-symbol annihilation (`d ≥ 2`)** and explicit `p = 3, d = 2`
   zero-coupling deconvolution counterexample (`ramanujan_sum_prime_pow_eval`,
   `ramanujan_mean_tail_symbol_annihilation`, `p3_d2_ramanujan_zero_coupling_counterexample`).
2. **Non-negative `C₀`-free Minkowski-Jensen & shifted-carry pushforward bounds**
   (`pref_carry_minkowski_jensen_c0_free`, `shifted_carry_pushforward_wq_le`,
   `shifted_carry_restricted_renyi_bound`).
3. **Prefix and twisted density definitions and `c`-conjugacy** (`p3PrefDist`, `p3PrefDensity`,
   `p3TwistedDist`, `p3TwistedDensity`, `isUnit_intCast_zmod_three_pow`).
-/

namespace CollatzAnalytic.KrasikovT0PrefixFlatteningBase

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase

/-! ## 1. Exact Ramanujan Mean-Tail-Symbol Annihilation (`d ≥ 2`) -/

/-- Ramanujan sum `c_q(η) = ∑_{r ∈ (Z/qZ)ˣ} stdChar q (η * r)`. -/
def ramanujanSum (q : ℕ) [NeZero q] (η : ZMod q) : ℂ :=
  ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter (fun r => Nat.Coprime r.val q),
    stdChar q (η * r)

lemma ramanujan_coprime_prime_pow_iff {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    (r : ZMod (p ^ d)) :
    Nat.Coprime r.val (p ^ d) ↔ ¬ p ∣ r.val := by
  rw [Nat.coprime_pow_right_iff (by omega : 0 < d), Nat.coprime_comm]
  exact hp.coprime_iff_not_dvd

lemma zmod_coprime_filter_card (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (ZMod q)).filter (fun r => Nat.Coprime r.val q)).card =
      Nat.totient q := by
  rw [← ZMod.card_units_eq_totient q]
  refine Finset.card_bij
    (fun (r : ZMod q) (hr : r ∈ Finset.univ.filter (fun x : ZMod q => Nat.Coprime x.val q)) =>
      ((ZMod.isUnit_iff_coprime r.val q).mpr (Finset.mem_filter.mp hr).2 |> fun h =>
        (by rwa [ZMod.natCast_zmod_val] at h : IsUnit r)).unit) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ _ r₂ _ heq
    exact congrArg Units.val heq
  · intro u _
    have hc : Nat.Coprime (u : ZMod q).val q :=
      (ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    refine ⟨(u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, ?_⟩
    exact Units.ext rfl

private lemma ramanujan_stdChar_mul_prime_proj {p d : ℕ} (hd : 1 ≤ d)
    [NeZero (p ^ d)] [NeZero (p ^ (d - 1))] (η : ZMod (p ^ d)) (t : ZMod (p ^ (d - 1))) :
    stdChar (p ^ d) (η * ((p * t.val : ℕ) : ZMod (p ^ d))) =
      stdChar (p ^ (d - 1)) (ZMod.castHom (Nat.pow_dvd_pow p (by omega : d - 1 ≤ d))
        (ZMod (p ^ (d - 1))) η * t) := by
  unfold stdChar; congr 1
  have hpow : p ^ d = p ^ (d - 1) * p := by rw [← pow_succ, show d - 1 + 1 = d by omega]
  set φ : ZMod (p ^ d) →+* ZMod (p ^ (d - 1)) :=
    ZMod.castHom (Nat.pow_dvd_pow p (by omega : d - 1 ≤ d)) (ZMod (p ^ (d - 1)))
  have hval_φ : (φ η * t).val = (η.val * t.val) % p ^ (d - 1) := by
    have h1 : φ η = ((η.val : ℕ) : ZMod (p ^ (d - 1))) := by
      simpa [ZMod.natCast_zmod_val] using map_natCast φ η.val
    have h2 : φ η * t = ((η.val * t.val : ℕ) : ZMod (p ^ (d - 1))) := by
      rw [h1, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h2, ZMod.val_natCast]
  have hval_lhs : (η * ((p * t.val : ℕ) : ZMod (p ^ d))).val =
      ((η.val * t.val) % p ^ (d - 1)) * p := by
    have h1 : η * ((p * t.val : ℕ) : ZMod (p ^ d)) =
        (((η.val * t.val) * p : ℕ) : ZMod (p ^ d)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val η]
      push_cast; ring
    rw [h1, ZMod.val_natCast]
    have hmod_eq : (η.val * t.val * p) % p ^ d = (η.val * t.val * p) % (p ^ (d - 1) * p) :=
      congrArg ((η.val * t.val * p) % ·) hpow
    rw [hmod_eq, Nat.mul_mod_mul_right]
  have hden : ((p ^ d : ℕ) : ℂ) = ((p ^ (d - 1) : ℕ) : ℂ) * (p : ℂ) := by
    exact_mod_cast hpow
  rw [hval_lhs, hval_φ, hden]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; exact NeZero.ne (p ^ d) (by simp [h0, Nat.pos_iff_ne_zero.mp (by omega : 0 < d)]))
  push_cast; field_simp [hp_ne]

/-- **Exact prime-power Ramanujan sum evaluation.** -/
theorem ramanujan_sum_prime_pow_eval {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    [NeZero (p ^ d)] (η : ZMod (p ^ d)) :
    ramanujanSum (p ^ d) η =
      if p ^ d ∣ η.val then (Nat.totient (p ^ d) : ℂ)
      else if p ^ (d - 1) ∣ η.val then -((p ^ (d - 1) : ℕ) : ℂ)
      else 0 := by
  have : NeZero (p ^ (d - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpow : p ^ d = p ^ (d - 1) * p := by rw [← pow_succ, show d - 1 + 1 = d by omega]
  have htot : Nat.totient (p ^ d) = p ^ d - p ^ (d - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < d), Nat.mul_sub_left_distrib, mul_one, ← hpow]
  have hcompl :
      ramanujanSum (p ^ d) η =
        (∑ r : ZMod (p ^ d), stdChar (p ^ d) (η * r)) -
          ∑ r ∈ (Finset.univ : Finset (ZMod (p ^ d))).filter (fun r => p ∣ r.val),
            stdChar (p ^ d) (η * r) := by
    unfold ramanujanSum
    rw [Finset.filter_congr fun r _ => ramanujan_coprime_prime_pow_iff hp hd r]
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (p ^ d)))
      (fun r => p ∣ r.val) (fun r => stdChar (p ^ d) (η * r))
    exact eq_sub_of_add_eq' hsum
  let φ : ZMod (p ^ d) →+* ZMod (p ^ (d - 1)) :=
    ZMod.castHom (Nat.pow_dvd_pow p (by omega : d - 1 ≤ d)) (ZMod (p ^ (d - 1)))
  have hbij :
      (∑ r ∈ (Finset.univ : Finset (ZMod (p ^ d))).filter (fun r => p ∣ r.val),
        stdChar (p ^ d) (η * r)) =
      ∑ t : ZMod (p ^ (d - 1)), stdChar (p ^ (d - 1)) (φ η * t) := by
    symm
    refine Finset.sum_bij (fun t _ => ((p * t.val : ℕ) : ZMod (p ^ d))) ?_ ?_ ?_ ?_
    · intro t _
      have hlt : p * t.val < p ^ d := by
        rw [hpow, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t) hp.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact dvd_mul_right p t.val
    · intro t₁ _ t₂ _ heq
      have hlt1 : p * t₁.val < p ^ d := by
        rw [hpow, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t₁) hp.pos
      have hlt2 : p * t₂.val < p ^ d := by
        rw [hpow, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t₂) hp.pos
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      have htv : t₁.val = t₂.val := Nat.eq_of_mul_eq_mul_left hp.pos hv
      rw [← ZMod.natCast_zmod_val t₁, ← ZMod.natCast_zmod_val t₂, htv]
    · intro r hr
      have hdvd : p ∣ r.val := (Finset.mem_filter.mp hr).2
      have hq_lt : r.val / p < p ^ (d - 1) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact ZMod.val_lt r)
      refine ⟨((r.val / p : ℕ) : ZMod (p ^ (d - 1))), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    · intro t _; exact (ramanujan_stdChar_mul_prime_proj hd η t).symm
  rw [hcompl, hbij, sum_stdChar_mul (p ^ d) (Nat.one_le_pow _ _ hp.pos) η,
    sum_stdChar_mul (p ^ (d - 1)) (Nat.one_le_pow _ _ hp.pos) (φ η)]
  have hη0 : η = 0 ↔ p ^ d ∣ η.val :=
    ⟨fun h => by simp [h], fun h => by rw [← ZMod.natCast_zmod_val η]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h⟩
  have hφη0 : φ η = 0 ↔ p ^ (d - 1) ∣ η.val := by
    have h1 : φ η = ((η.val : ℕ) : ZMod (p ^ (d - 1))) := by
      simpa [ZMod.natCast_zmod_val] using map_natCast φ η.val
    rw [h1]; exact ZMod.natCast_eq_zero_iff η.val (p ^ (d - 1))
  by_cases hd0 : p ^ d ∣ η.val
  · have hd1 : p ^ (d - 1) ∣ η.val := (Nat.pow_dvd_pow p (by omega : d - 1 ≤ d)).trans hd0
    have h1 : (if η = 0 then ((p ^ d : ℕ) : ℂ) else 0) = ((p ^ d : ℕ) : ℂ) := ite_eq_left_iff.mpr fun h => absurd (hη0.mpr hd0) h
    have h2 : (if φ η = 0 then ((p ^ (d - 1) : ℕ) : ℂ) else 0) = ((p ^ (d - 1) : ℕ) : ℂ) := ite_eq_left_iff.mpr fun h => absurd (hφη0.mpr hd1) h
    have h3 : (if p ^ d ∣ η.val then (Nat.totient (p ^ d) : ℂ) else
        if p ^ (d - 1) ∣ η.val then -((p ^ (d - 1) : ℕ) : ℂ) else 0) = (Nat.totient (p ^ d) : ℂ) :=
      ite_eq_left_iff.mpr fun h => absurd hd0 h
    rw [h1, h2, h3, htot, Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega))]
  · by_cases hd1 : p ^ (d - 1) ∣ η.val
    · simp only [hd0, hd1, mt hη0.mp hd0, hφη0.mpr hd1, ↓reduceIte, zero_sub]
    · simp only [hd0, hd1, mt hη0.mp hd0, mt hφη0.mp hd1, ↓reduceIte, sub_zero]

private lemma odd_of_two_prim_root {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    [NeZero (p ^ d)] (hprim : orderOf (2 : ZMod (p ^ d)) = Nat.totient (p ^ d)) :
    p ≠ 2 := by
  intro hp2; subst hp2
  have hord0 : orderOf (2 : ZMod (2 ^ d)) = 0 :=
    orderOf_eq_zero_iff'.mpr fun n hn hpow => by
      have hc : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ d)) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow n 2 (by decide)), Nat.cast_pow, Nat.cast_one]
        simpa using sub_eq_zero.mpr hpow
      have hdiv : 2 ^ d ∣ 2 ^ n - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hc
      have h21 : 2 ∣ 1 := by
        have hsub : 2 ∣ 2 ^ n - (2 ^ n - 1) :=
          Nat.dvd_sub (dvd_pow_self 2 (by omega)) ((dvd_pow_self 2 (by omega)).trans hdiv)
        rwa [Nat.sub_sub_self (Nat.one_le_pow n 2 (by decide))] at hsub
      omega
  have hφ_pos : 0 < Nat.totient (2 ^ d) := Nat.totient_pos.mpr (pow_pos (by decide) d)
  omega

/-- **Exact Ramanujan mean-tail-symbol annihilation (`d ≥ 2`).** -/
theorem ramanujan_mean_tail_symbol_annihilation {p d : ℕ} (hp : Nat.Prime p) (hd : 2 ≤ d)
    [NeZero (p ^ d)] [NeZero (Nat.totient (p ^ d))]
    (hprim : orderOf (2 : ZMod (p ^ d)) = Nat.totient (p ^ d))
    (ν : ZMod (p ^ d) → ℝ)
    (hsupp : ∀ u : ZMod (p ^ d), ¬ Nat.Coprime u.val (p ^ d) → ν u = 0)
    (η : ZMod (p ^ d)) (hη : ¬ p ∣ η.val) :
    (∑ s : ZMod (Nat.totient (p ^ d)),
      ∑ u : ZMod (p ^ d),
        (ν u : ℂ) * stdChar (p ^ d) (η * ((2 : ZMod (p ^ d))⁻¹) ^ s.val * u)) /
      (Nat.totient (p ^ d) : ℂ) = 0 := by
  have hp_ne2 : p ≠ 2 := odd_of_two_prim_root hp (by omega) hprim
  have h2_cop : Nat.Coprime 2 (p ^ d) :=
    (Nat.coprime_pow_right_iff (by omega : 0 < d) 2 p).mpr
      ((hp.coprime_iff_not_dvd.mpr fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm)
  have h2_unit : IsUnit (2 : ZMod (p ^ d)) := (ZMod.isUnit_iff_coprime 2 (p ^ d)).mpr h2_cop
  have h2inv_unit : IsUnit ((2 : ZMod (p ^ d))⁻¹) := by
    refine ⟨⟨(2 : ZMod (p ^ d))⁻¹, 2, ZMod.inv_mul_of_unit 2 h2_unit, ZMod.mul_inv_of_unit 2 h2_unit⟩, rfl⟩
  have hord_inv : orderOf ((2 : ZMod (p ^ d))⁻¹) = Nat.totient (p ^ d) := by
    have heq : ((2 : ZMod (p ^ d))⁻¹) = (h2_unit.unit⁻¹ : (ZMod (p ^ d))ˣ) := by
      apply h2_unit.mul_left_cancel
      rw [ZMod.mul_inv_of_unit 2 h2_unit]; exact (Units.mul_inv h2_unit.unit).symm
    rw [heq, orderOf_units, orderOf_inv, ← orderOf_units, show (h2_unit.unit : ZMod (p ^ d)) = 2 from rfl, hprim]
  have hnot_pd1 : ¬ p ^ (d - 1) ∣ η.val := fun h => hη ((dvd_pow_self p (by omega : d - 1 ≠ 0)).trans h)
  have hnot_pd : ¬ p ^ d ∣ η.val := fun h => hη ((dvd_pow_self p (by omega : d ≠ 0)).trans h)
  rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod (p ^ d),
      (∑ s : ZMod (Nat.totient (p ^ d)),
        (ν u : ℂ) * stdChar (p ^ d) (η * ((2 : ZMod (p ^ d))⁻¹) ^ s.val * u)) =
      (ν u : ℂ) * ramanujanSum (p ^ d) η := fun u => by
    by_cases hu : Nat.Coprime u.val (p ^ d)
    · rw [← Finset.mul_sum]; congr 1
      have hu_unit : IsUnit u := by
        have := (ZMod.isUnit_iff_coprime u.val (p ^ d)).mpr hu; rwa [ZMod.natCast_zmod_val] at this
      let g : ZMod (Nat.totient (p ^ d)) → ZMod (p ^ d) := fun s => ((2 : ZMod (p ^ d))⁻¹) ^ s.val * u
      have hg_inj : Function.Injective g := fun s₁ s₂ heq => by
        have hpow_eq : ((2 : ZMod (p ^ d))⁻¹) ^ s₁.val = ((2 : ZMod (p ^ d))⁻¹) ^ s₂.val :=
          hu_unit.mul_right_cancel heq
        have hunit_eq : (h2inv_unit.unit) ^ s₁.val = (h2inv_unit.unit) ^ s₂.val :=
          Units.ext (by simpa using hpow_eq)
        have hmod := pow_eq_pow_iff_modEq.mp hunit_eq
        have hord_u : orderOf h2inv_unit.unit = Nat.totient (p ^ d) := by
          rw [← orderOf_units]; exact hord_inv
        rw [hord_u, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt s₁), Nat.mod_eq_of_lt (ZMod.val_lt s₂)] at hmod
        exact ZMod.val_injective _ hmod
      let S_tgt := (Finset.univ : Finset (ZMod (p ^ d))).filter (fun x => Nat.Coprime x.val (p ^ d))
      have hsub : Finset.univ.image g ⊆ S_tgt := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
        have hgu : IsUnit (g s) := (h2inv_unit.pow s.val).mul hu_unit
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ZMod.isUnit_iff_coprime (g s).val (p ^ d)).mp (by rwa [ZMod.natCast_zmod_val])⟩
      have hcard_eq : (Finset.univ.image g).card = S_tgt.card := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ZMod.card,
          zmod_coprime_filter_card (p ^ d)]
      have himg_eq : Finset.univ.image g = S_tgt := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      unfold ramanujanSum
      calc ∑ s : ZMod (Nat.totient (p ^ d)), stdChar (p ^ d) (η * ((2 : ZMod (p ^ d))⁻¹) ^ s.val * u)
          = ∑ s : ZMod (Nat.totient (p ^ d)), stdChar (p ^ d) (η * g s) :=
            Finset.sum_congr rfl fun s _ => by dsimp [g]; ring_nf
        _ = ∑ r ∈ Finset.univ.image g, stdChar (p ^ d) (η * r) :=
            (Finset.sum_image (f := fun r => stdChar (p ^ d) (η * r)) fun _ _ _ _ h => hg_inj h).symm
        _ = ∑ r ∈ S_tgt, stdChar (p ^ d) (η * r) := by rw [himg_eq]
    · rw [hsupp u hu]; simp
  simp_rw [hinner, ← Finset.sum_mul, ramanujan_sum_prime_pow_eval hp (by omega : 1 ≤ d) η,
    hnot_pd, hnot_pd1]; simp

/-- **Explicit `p = 3, d = 2, α = 1` zero-coupling counterexample to Route A deconvolution.** -/
theorem p3_d2_ramanujan_zero_coupling_counterexample :
    let κ : ZMod 9 → ℝ := fun c => (1 / 9 : ℝ) * (1 + Real.cos (2 * Real.pi * (c.val : ℝ) / 9))
    (∀ c : ZMod 9, 0 ≤ κ c) ∧ (∑ c : ZMod 9, κ c = 1) ∧ (1 / 9 : ℝ) < κ 0 ∧
    (∀ u : ZMod 9, (∑ r : ZMod 6, (κ (u - ((2 : ZMod 9)⁻¹) ^ r.val) : ℂ)) / 6 = 1 / 9) := by
  intro κ
  have hcos_eq : ∀ c : ZMod 9,
      ((Real.cos (2 * Real.pi * (c.val : ℝ) / 9) : ℝ) : ℂ) = (stdChar 9 c + stdChar 9 (-c)) / 2 := fun c => by
    have h1 : stdChar 9 c = Complex.exp (((2 * Real.pi * (c.val : ℝ) / 9 : ℝ) : ℂ) * Complex.I) := by
      unfold stdChar; congr 1; push_cast; ring
    have h2 : stdChar 9 (-c) = Complex.exp ((-((2 * Real.pi * (c.val : ℝ) / 9 : ℝ)) : ℂ) * Complex.I) := by
      have hm : stdChar 9 c * stdChar 9 (-c) = 1 := by rw [← stdChar_add]; simp
      have he : Complex.exp (((2 * Real.pi * (c.val : ℝ) / 9 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((-((2 * Real.pi * (c.val : ℝ) / 9 : ℝ)) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [h1] at hm; exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hm.trans he.symm)
    rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  have hκc : ∀ c : ZMod 9,
      (κ c : ℂ) = (1 / 9 : ℂ) + (1 / 18 : ℂ) * stdChar 9 c + (1 / 18 : ℂ) * stdChar 9 (-c) := fun c => by
    dsimp [κ]
    rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, hcos_eq c]
    push_cast; ring
  refine ⟨fun c => by dsimp [κ]; linarith [Real.neg_one_le_cos (2 * Real.pi * (c.val : ℝ) / 9)], ?_, ?_, ?_⟩
  · have hsum_c : (∑ c : ZMod 9, (κ c : ℂ)) = 1 := by
      have hs1 : ∑ c : ZMod 9, stdChar 9 c = 0 := by
        have h := sum_stdChar_mul 9 (by decide) 1; rw [ite_eq_right (by decide : (1 : ZMod 9) ≠ 0)] at h; simpa using h
      have hs2 : ∑ c : ZMod 9, stdChar 9 (-c) = 0 := by
        have h := sum_stdChar_mul 9 (by decide) (-1); rw [ite_eq_right (by decide : (-1 : ZMod 9) ≠ 0)] at h; simpa using h
      simp_rw [hκc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs1, hs2]; norm_num
    exact_mod_cast hsum_c
  · dsimp [κ]; simp
  · intro u
    have h2inv9 : (2 : ZMod 9)⁻¹ = 5 := by
      have hu2 : IsUnit (2 : ZMod 9) := (ZMod.isUnit_iff_coprime 2 9).mpr (by decide)
      apply hu2.mul_left_cancel
      rw [ZMod.mul_inv_of_unit 2 hu2]; decide
    have hram_zero : ∀ η : ZMod 9, ¬ 3 ∣ η.val →
        ∑ r : ZMod 6, stdChar 9 (η * ((2 : ZMod 9)⁻¹) ^ r.val) = 0 := fun η hη => by
      have hne2 : ¬ 9 ∣ η.val := fun h => hη ((by decide : 3 ∣ 9).trans h)
      have hsum_eq : ∑ r : ZMod 6, stdChar 9 (η * ((2 : ZMod 9)⁻¹) ^ r.val) = ramanujanSum 9 η := by
        rw [h2inv9]
        let g : ZMod 6 → ZMod 9 := fun r => (5 : ZMod 9) ^ r.val
        have hcop : (Finset.univ : Finset (ZMod 9)).filter (fun r => Nat.Coprime r.val 9) =
            Finset.univ.image g := by decide
        have hinj : Function.Injective g := by decide
        unfold ramanujanSum; rw [hcop, Finset.sum_image (f := fun r => stdChar 9 (η * r)) fun _ _ _ _ h => hinj h]
      rw [hsum_eq]
      have h : ramanujanSum 9 η = if 9 ∣ η.val then (Nat.totient 9 : ℂ) else if 3 ∣ η.val then -3 else 0 := by
        have h0 := ramanujan_sum_prime_pow_eval (p := 3) (d := 2) (by decide) (by decide) η
        change ramanujanSum 9 η = _ at h0; simpa using h0
      rw [h]; simp [hne2, hη]
    have h1 : ∑ r : ZMod 6, stdChar 9 (u - ((2 : ZMod 9)⁻¹) ^ r.val) = 0 := by
      have hf : ∀ r : ZMod 6, stdChar 9 (u - ((2 : ZMod 9)⁻¹) ^ r.val) =
          stdChar 9 u * stdChar 9 ((-1 : ZMod 9) * ((2 : ZMod 9)⁻¹) ^ r.val) := fun r => by
        rw [← stdChar_add]; congr 1; ring
      simp_rw [hf, ← Finset.mul_sum, hram_zero (-1) (by decide), mul_zero]
    have h2 : ∑ r : ZMod 6, stdChar 9 (-(u - ((2 : ZMod 9)⁻¹) ^ r.val)) = 0 := by
      have hf : ∀ r : ZMod 6, stdChar 9 (-(u - ((2 : ZMod 9)⁻¹) ^ r.val)) =
          stdChar 9 (-u) * stdChar 9 ((1 : ZMod 9) * ((2 : ZMod 9)⁻¹) ^ r.val) := fun r => by
        rw [← stdChar_add]; congr 1; ring
      simp_rw [hf, ← Finset.mul_sum, hram_zero 1 (by decide), mul_zero]
    simp_rw [hκc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]; norm_num

/-! ## 2. Non-Negative Minkowski-Jensen & Shifted-Carry Pushforward Bounds -/

lemma condRenyiZ_ge_one_of_nonneg {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} {q : ℝ} (hq : 1 ≤ q) (hμ : ∀ c, 0 ≤ μ c) (hsum : ∑ c : γ, μ c = 1) :
    1 ≤ condRenyiZ q μ := by
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hj := (convexOn_rpow hq).map_sum_le
    (t := Finset.univ) (w := fun _ : γ => (Fintype.card γ : ℝ)⁻¹) (p := μ)
    (fun _ _ => inv_nonneg.mpr hg.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hg.ne'])
    (fun c _ => Set.mem_Ici.mpr (hμ c))
  simp only [smul_eq_mul] at hj
  rw [show ∑ c : γ, (Fintype.card γ : ℝ)⁻¹ * μ c = (Fintype.card γ : ℝ)⁻¹ by
      rw [← Finset.mul_sum, hsum, mul_one],
    show ∑ c : γ, (Fintype.card γ : ℝ)⁻¹ * (μ c) ^ q =
      (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, (μ c) ^ q by rw [← Finset.mul_sum]] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hg.le q)
  have hl : (Fintype.card γ : ℝ) ^ q * ((Fintype.card γ : ℝ)⁻¹) ^ q = 1 := by
    rw [← Real.mul_rpow hg.le (inv_nonneg.mpr hg.le), mul_inv_cancel₀ hg.ne', Real.one_rpow]
  have hr : (Fintype.card γ : ℝ) ^ q * ((Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, (μ c) ^ q) = condRenyiZ q μ := by
    unfold condRenyiZ
    rw [← mul_assoc, show (Fintype.card γ : ℝ) ^ q * (Fintype.card γ : ℝ)⁻¹ =
      (Fintype.card γ : ℝ) ^ (q - 1) by rw [Real.rpow_sub hg, Real.rpow_one, div_eq_mul_inv]]
  linarith [hmul, hl, hr]

theorem condRenyiZ_rpow_inv_le_one_add_nonneg {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} {q : ℝ} (hq : 1 < q) (hμ : ∀ c, 0 ≤ μ c) :
    (condRenyiZ q μ) ^ (1 / q) ≤ 1 + (condDiffW q μ) ^ (1 / q) := by
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hmink := Real.Lp_add_le Finset.univ
    (fun _ : γ => (Fintype.card γ : ℝ)⁻¹) (fun c : γ => μ c - (Fintype.card γ : ℝ)⁻¹) hq.le
  rw [Finset.sum_congr rfl fun c _ => show |(Fintype.card γ : ℝ)⁻¹ + (μ c - (Fintype.card γ : ℝ)⁻¹)| ^ q =
      (μ c) ^ q by rw [add_sub_cancel, abs_of_nonneg (hμ c)],
    show (∑ _c : γ, |(Fintype.card γ : ℝ)⁻¹| ^ q) ^ (1 / q) = (Fintype.card γ : ℝ) ^ (-(q - 1) / q) by
      rw [abs_of_pos (inv_pos.mpr hg), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.inv_rpow hg.le, ← Real.rpow_neg hg.le,
        ← Real.rpow_one_add' hg.le (by linarith), ← Real.rpow_mul hg.le]; congr 1; ring] at hmink
  have hmul := mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg hg.le ((q - 1) / q))
  have hl : (Fintype.card γ : ℝ) ^ ((q - 1) / q) * (∑ c : γ, (μ c) ^ q) ^ (1 / q) =
      (condRenyiZ q μ) ^ (1 / q) := by
    unfold condRenyiZ
    rw [Real.mul_rpow (Real.rpow_nonneg hg.le _) (Finset.sum_nonneg fun c _ => Real.rpow_nonneg (hμ c) q),
      ← Real.rpow_mul hg.le]; congr 2; ring
  have h1 : (Fintype.card γ : ℝ) ^ ((q - 1) / q) * (Fintype.card γ : ℝ) ^ (-(q - 1) / q) = 1 := by
    rw [← Real.rpow_add hg, show (q - 1) / q + -(q - 1) / q = 0 by ring, Real.rpow_zero]
  have h2 : (Fintype.card γ : ℝ) ^ ((q - 1) / q) *
      (∑ c : γ, |μ c - (Fintype.card γ : ℝ)⁻¹| ^ q) ^ (1 / q) = (condDiffW q μ) ^ (1 / q) := by
    unfold condDiffW
    rw [Real.mul_rpow (Real.rpow_nonneg hg.le _) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q),
      ← Real.rpow_mul hg.le]; congr 2; ring
  linarith [hmul, hl, h1, h2]

lemma martingale_lq_diff_id_nonneg {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q : ℝ} (_hq : 0 < q) (hHb : ∀ x, 0 < Hb x) :
    (∑ x : κ, (Hb x) ^ q * condDiffW q (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ) =
      lpMean q (fun y => Hbd y - Hb y.1) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  unfold lpMean condDiffW rawCarry
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  have hinner : ∀ x : κ,
      (Hb x) ^ q * ((Fintype.card γ : ℝ) ^ (q - 1) *
        ∑ c : γ, |Hbd (x, c) / ((Fintype.card γ : ℝ) * Hb x) - (Fintype.card γ : ℝ)⁻¹| ^ q) =
      (∑ c : γ, |Hbd (x, c) - Hb x| ^ q) / (Fintype.card γ : ℝ) := fun x => by
    have hfac : ∀ c : γ,
        |Hbd (x, c) / ((Fintype.card γ : ℝ) * Hb x) - (Fintype.card γ : ℝ)⁻¹| ^ q =
          (|Hbd (x, c) - Hb x| ^ q) / ((Fintype.card γ : ℝ) * Hb x) ^ q := fun c => by
      have hden_pos : 0 < (Fintype.card γ : ℝ) * Hb x := mul_pos hg (hHb x)
      rw [show Hbd (x, c) / ((Fintype.card γ : ℝ) * Hb x) - (Fintype.card γ : ℝ)⁻¹ =
          (Hbd (x, c) - Hb x) / ((Fintype.card γ : ℝ) * Hb x) by field_simp [hg.ne', (hHb x).ne'],
        abs_div, abs_of_pos hden_pos, Real.div_rpow (abs_nonneg _) hden_pos.le]
    simp_rw [hfac, ← Finset.sum_div]
    rw [Real.mul_rpow hg.le (hHb x).le, Real.rpow_sub hg, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hg q).ne', (Real.rpow_pos_of_pos (hHb x) q).ne', hg.ne']
  simp_rw [hinner]; rw [← Finset.sum_div, div_div, mul_comm (Fintype.card γ : ℝ)]

/-- **Non-negative `C₀`-free Minkowski-Jensen bound (`0 < Hb`, `0 ≤ Hbd`).** -/
theorem pref_carry_minkowski_jensen_c0_free {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q : ℝ} (hq : 1 < q)
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 ≤ Hbd y)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) :
    nuExpect Hb (fun x => (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x)) ≤
      (q / ((q - 1) * Real.log (p : ℝ))) * lpNorm q (fun y => Hbd y - Hb y.1) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hW_nn : ∀ x : κ, 0 ≤ condDiffW q (rawCarry Hb Hbd x) := fun _ =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q)
  have hrc_nn : ∀ x c, 0 ≤ rawCarry Hb Hbd x c := fun x c =>
    div_nonneg (hHbd (x, c)) (mul_pos (by exact_mod_cast Fintype.card_pos (α := γ)) (hHb x)).le
  have hpt : ∀ x : κ, (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x) ≤
      (q / ((q - 1) * Real.log (p : ℝ))) * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := fun x => by
    have hZ_pos : 0 < condRenyiZ q (rawCarry Hb Hbd x) :=
      lt_of_lt_of_le zero_lt_one (condRenyiZ_ge_one_of_nonneg hq.le (hrc_nn x) (rawCarry_sum_eq_one hHb hmart x))
    have hlog_le : Real.log ((condRenyiZ q (rawCarry Hb Hbd x)) ^ (1 / q)) ≤
        (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZ_pos (1 / q)),
        condRenyiZ_rpow_inv_le_one_add_nonneg hq (hrc_nn x)]
    rw [Real.log_rpow hZ_pos] at hlog_le
    have hlogZ : Real.log (condRenyiZ q (rawCarry Hb Hbd x)) ≤
        q * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := by
      have := mul_le_mul_of_nonneg_left hlog_le hq_pos.le; field_simp [hq_pos.ne'] at this ⊢; linarith
    rw [show (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x) =
        Real.log (condRenyiZ q (rawCarry Hb Hbd x)) / ((q - 1) * Real.log (p : ℝ)) by
      unfold condGamma; field_simp [hd_pos.ne', hq1_pos.ne', hlogp.ne']]
    calc Real.log (condRenyiZ q (rawCarry Hb Hbd x)) / ((q - 1) * Real.log (p : ℝ))
        ≤ (q * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) / ((q - 1) * Real.log (p : ℝ)) :=
          div_le_div_of_nonneg_right hlogZ (mul_pos hq1_pos hlogp).le
      _ = (q / ((q - 1) * Real.log (p : ℝ))) * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := by ring
  have hjensen : nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) ≤
      lpNorm q (fun y => Hbd y - Hb y.1) := by
    have havg := (convexOn_rpow hq.le).map_sum_le
      (t := Finset.univ) (w := fun _ : κ => (Fintype.card κ : ℝ)⁻¹)
      (p := fun x : κ => Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q))
      (fun _ _ => inv_nonneg.mpr hk.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
      (fun x _ => Set.mem_Ici.mpr (mul_nonneg (hHb x).le (Real.rpow_nonneg (hW_nn x) _)))
    simp only [smul_eq_mul] at havg
    have hl : ∑ x : κ, (Fintype.card κ : ℝ)⁻¹ * (Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) =
        nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) := by
      unfold nuExpect; dsimp only; rw [← Finset.mul_sum, inv_mul_eq_div]
    have hr : ∑ x : κ, (Fintype.card κ : ℝ)⁻¹ * (Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) ^ q =
        lpMean q (fun y => Hbd y - Hb y.1) := by
      rw [← martingale_lq_diff_id_nonneg (Hbd := Hbd) hq_pos hHb, ← Finset.mul_sum, inv_mul_eq_div]
      refine congrArg (· / (Fintype.card κ : ℝ)) (Finset.sum_congr rfl fun x _ => ?_)
      rw [Real.mul_rpow (hHb x).le (Real.rpow_nonneg (hW_nn x) _),
        ← Real.rpow_mul (hW_nn x), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    rw [hl, hr] at havg
    have hnn : 0 ≤ nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) :=
      div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hHb x).le (Real.rpow_nonneg (hW_nn x) _)) hk.le
    calc nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q))
        = (nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hnn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ (lpMean q (fun y => Hbd y - Hb y.1)) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hnn q) havg (by positivity)
  calc nuExpect Hb (fun x => (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x))
      ≤ nuExpect Hb (fun x => (q / ((q - 1) * Real.log (p : ℝ))) *
          (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hHb x).le) hk.le
    _ = (q / ((q - 1) * Real.log (p : ℝ))) * nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) := by
        unfold nuExpect; rw [show ∑ x : κ, Hb x * (q / ((q - 1) * Real.log (p : ℝ)) *
            (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) =
          (q / ((q - 1) * Real.log (p : ℝ))) * ∑ x : κ, Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
    _ ≤ (q / ((q - 1) * Real.log (p : ℝ))) * lpNorm q (fun y => Hbd y - Hb y.1) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)

lemma isUnit_two_zmod_three_pow (k : ℕ) : IsUnit (2 : ZMod (3 ^ k)) := by
  by_cases hk : k = 0
  · subst hk; change IsUnit (2 : ZMod 1); exact isUnit_of_subsingleton _
  · exact (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr
      ((Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk) 2 3).mpr (by decide))

lemma isUnit_intCast_zmod_three_pow {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (k : ℕ) :
    IsUnit (c : ZMod (3 ^ k)) := by
  by_cases hk : k = 0
  · subst hk; change IsUnit (c : ZMod 1); exact isUnit_of_subsingleton _
  · have hcop : Nat.Coprime c.natAbs (3 ^ k) :=
      (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk) c.natAbs 3).mpr
        ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hc (Int.natCast_dvd.mpr h)).symm)
    have hnu : IsUnit ((c.natAbs : ℕ) : ZMod (3 ^ k)) := (ZMod.isUnit_iff_coprime c.natAbs (3 ^ k)).mpr hcop
    rcases Int.natAbs_eq c with h | h
    · rw [h, Int.cast_natCast]; exact hnu
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact hnu.neg

/-- **Shifted-carry pushforward `W_q` contraction (exact data-processing inequality).** -/
theorem shifted_carry_pushforward_wq_le (d : ℕ) [NeZero (3 ^ d)] [NeZero (Nat.totient (3 ^ d))]
    {q : ℝ} (hq : 1 ≤ q)
    (κ : ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d)) → ℝ)
    (a : ZMod (3 ^ d)) :
    let ν : ZMod (3 ^ d) → ℝ := fun v =>
      ∑ s : ZMod (Nat.totient (3 ^ d)), κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s)
    condDiffW q ν ≤ condDiffW q κ := by
  intro ν
  have hφ_pos : (0 : ℝ) < (Nat.totient (3 ^ d) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos (by decide : 0 < 3) d
  have h2_unit : IsUnit (2 : ZMod (3 ^ d)) := isUnit_two_zmod_three_pow d
  have hfib : ∀ v : ZMod (3 ^ d),
      |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q ≤
        (Nat.totient (3 ^ d) : ℝ) ^ (q - 1) *
          ∑ s : ZMod (Nat.totient (3 ^ d)),
            |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
              (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q := fun v => by
    have hdiff : ν v - ((3 ^ d : ℕ) : ℝ)⁻¹ =
        ∑ s : ZMod (Nat.totient (3 ^ d)),
          (κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹) := by
      dsimp only [ν]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [h3d_pos.ne', hφ_pos.ne']
    have hj := (convexOn_rpow hq).map_sum_le
      (t := Finset.univ)
      (w := fun _ : ZMod (Nat.totient (3 ^ d)) => (Nat.totient (3 ^ d) : ℝ)⁻¹)
      (p := fun s => |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
        (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹|)
      (fun _ _ => inv_nonneg.mpr hφ_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hφ_pos.ne'])
      (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
    simp only [smul_eq_mul] at hj
    have htri : |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q ≤
        (∑ s : ZMod (Nat.totient (3 ^ d)),
          |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) (by rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _) (by linarith)
    refine htri.trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hφ_pos.le q)
    have hl : (Nat.totient (3 ^ d) : ℝ) ^ q *
        ((Nat.totient (3 ^ d) : ℝ)⁻¹ * ∑ s : ZMod (Nat.totient (3 ^ d)),
          |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹|) ^ q =
        (∑ s : ZMod (Nat.totient (3 ^ d)),
          |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹|) ^ q := by
      rw [Real.mul_rpow (inv_nonneg.mpr hφ_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        ← mul_assoc, Real.inv_rpow hφ_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hφ_pos q).ne', one_mul]
    have hr : (Nat.totient (3 ^ d) : ℝ) ^ q *
        ((Nat.totient (3 ^ d) : ℝ)⁻¹ * ∑ s : ZMod (Nat.totient (3 ^ d)),
          |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q) =
        (Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ s : ZMod (Nat.totient (3 ^ d)),
          |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q := by
      rw [← mul_assoc, Real.rpow_sub hφ_pos, Real.rpow_one, div_eq_mul_inv]
    linarith [hmul, hl, hr]
  unfold condDiffW
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.mul_rpow h3d_pos.le hφ_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h3d_pos.le _)
  have hreidx : ∀ s : ZMod (Nat.totient (3 ^ d)),
      ∑ v : ZMod (3 ^ d), |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
          (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q =
      ∑ c : ZMod (3 ^ d), |κ (c, s) - (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q := fun s =>
    Fintype.sum_equiv
      { toFun := fun v => a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v
        invFun := fun c => (2 : ZMod (3 ^ d)) ^ s.val * (a - c)
        left_inv := fun v => by
          dsimp only
          rw [show a - (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v) =
            ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v by ring,
            ← mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit 2 h2_unit, one_pow, one_mul]
        right_inv := fun c => by
          dsimp only
          rw [← mul_assoc, ← mul_pow, ZMod.inv_mul_of_unit 2 h2_unit, one_pow, one_mul]; ring }
      _ _ (fun _ => rfl)
  calc ∑ v : ZMod (3 ^ d), |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q
      ≤ (Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ v : ZMod (3 ^ d), ∑ s : ZMod (Nat.totient (3 ^ d)),
          |κ (a - ((2 : ZMod (3 ^ d))⁻¹) ^ s.val * v, s) -
            (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => hfib v
    _ = (Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ s : ZMod (Nat.totient (3 ^ d)),
          ∑ c : ZMod (3 ^ d), |κ (c, s) - (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q := by
        rw [Finset.sum_comm]; simp_rw [hreidx]
    _ = (Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ p : ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d)),
          |κ p - (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q := by
        congr 1; rw [Finset.sum_comm]; exact (Fintype.sum_prod_type (fun p : ZMod (3 ^ d) × ZMod (Nat.totient (3 ^ d)) =>
          |κ p - (((3 ^ d : ℕ) : ℝ) * (Nat.totient (3 ^ d) : ℝ))⁻¹| ^ q)).symm

/-- **Restricted unit-fibre Rényi-`q` bound for shifted carries.** -/
theorem shifted_carry_restricted_renyi_bound (d : ℕ) (hd : 1 ≤ d) [NeZero (3 ^ d)]
    {q : ℝ} (hq : 1 < q) (ν : ZMod (3 ^ d) → ℝ) (hν_nn : ∀ v, 0 ≤ ν v) :
    let U : Finset (ZMod (3 ^ d)) := Finset.univ.filter (fun v => ¬ 3 ∣ v.val)
    let m : ℝ := ∑ v ∈ U, ν v
    let E : ℝ := if m = 0 then 0 else
      m * Real.log ((Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v / m) ^ q) /
        ((q - 1) * Real.log 3)
    E ≤ (2 * q / ((q - 1) * Real.log 3)) * (condDiffW q ν) ^ (1 / q) := by
  intro U m E
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos (by decide : 0 < 3) d
  have hW_nn : 0 ≤ condDiffW q ν :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q)
  by_cases hm0 : m = 0
  · dsimp [E]; simp only [hm0, ↓reduceIte]; positivity
  · have hm_pos : 0 < m := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hν_nn v) (Ne.symm hm0)
    have hU_card : U.card = Nat.totient (3 ^ d) := by
      have heq : U = (Finset.univ : Finset (ZMod (3 ^ d))).filter (fun v => Nat.Coprime v.val (3 ^ d)) :=
        Finset.filter_congr fun v _ => (ramanujan_coprime_prime_pow_iff (by decide) hd v).symm
      rw [heq]; exact zmod_coprime_filter_card (3 ^ d)
    have hφ_eq : (Nat.totient (3 ^ d) : ℝ) = (2 / 3 : ℝ) * ((3 ^ d : ℕ) : ℝ) := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < d)]
      have h3p : ((3 ^ d : ℕ) : ℝ) = 3 * ((3 ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← pow_succ', show d - 1 + 1 = d by omega] : 3 ^ d = 3 * 3 ^ (d - 1))
      rw [h3p]; push_cast; ring
    have hφ_pos : (0 : ℝ) < (Nat.totient (3 ^ d) : ℝ) := by linarith [mul_pos (by norm_num : (0 : ℝ) < 2 / 3) h3d_pos]
    have h23_le : (Nat.totient (3 ^ d) : ℝ) ^ ((q - 1) / q) *
        (∑ v ∈ U, |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q) ^ (1 / q) ≤ (condDiffW q ν) ^ (1 / q) := by
      have h1 : (Nat.totient (3 ^ d) : ℝ) ≤ ((3 ^ d : ℕ) : ℝ) := by linarith
      have h2 : ∑ v ∈ U, |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q ≤ ∑ v : ZMod (3 ^ d), |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q
      calc _ ≤ ((3 ^ d : ℕ) : ℝ) ^ ((q - 1) / q) *
              (∑ v : ZMod (3 ^ d), |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q) ^ (1 / q) :=
            mul_le_mul (Real.rpow_le_rpow hφ_pos.le h1 (by positivity))
              (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) h2 (by positivity))
              (by positivity) (by positivity)
        _ = (condDiffW q ν) ^ (1 / q) := by
            unfold condDiffW; rw [ZMod.card, Real.mul_rpow (Real.rpow_nonneg h3d_pos.le _)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q),
              ← Real.rpow_mul h3d_pos.le]; congr 2; ring
    have hmink := Real.Lp_add_le U
      (fun _ : ZMod (3 ^ d) => ((3 ^ d : ℕ) : ℝ)⁻¹)
      (fun v : ZMod (3 ^ d) => ν v - ((3 ^ d : ℕ) : ℝ)⁻¹) hq.le
    rw [Finset.sum_congr rfl fun v _ => show |((3 ^ d : ℕ) : ℝ)⁻¹ + (ν v - ((3 ^ d : ℕ) : ℝ)⁻¹)| ^ q =
        (ν v) ^ q by rw [add_sub_cancel, abs_of_nonneg (hν_nn v)],
      show (∑ _v ∈ U, |((3 ^ d : ℕ) : ℝ)⁻¹| ^ q) ^ (1 / q) =
          (Nat.totient (3 ^ d) : ℝ) ^ (1 / q) * ((3 ^ d : ℕ) : ℝ)⁻¹ by
        rw [abs_of_pos (inv_pos.mpr h3d_pos), Finset.sum_const, hU_card, nsmul_eq_mul,
          Real.mul_rpow hφ_pos.le (Real.rpow_nonneg (inv_nonneg.mpr h3d_pos.le) q),
          ← Real.rpow_mul (inv_nonneg.mpr h3d_pos.le), mul_one_div_cancel hq_pos.ne', Real.rpow_one]] at hmink
    have hmul_mink := mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg hφ_pos.le ((q - 1) / q))
    have hmid_eq : (Nat.totient (3 ^ d) : ℝ) ^ ((q - 1) / q) *
        ((Nat.totient (3 ^ d) : ℝ) ^ (1 / q) * ((3 ^ d : ℕ) : ℝ)⁻¹) = 2 / 3 := by
      rw [← mul_assoc, ← Real.rpow_add hφ_pos, show (q - 1) / q + 1 / q = 1 by field_simp [hq_pos.ne']; ring,
        Real.rpow_one, hφ_eq]; field_simp [h3d_pos.ne']
    have hnum_le : ((Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v) ^ q) ^ (1 / q) ≤
        2 / 3 + (condDiffW q ν) ^ (1 / q) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hφ_pos.le _) (Finset.sum_nonneg fun v _ => Real.rpow_nonneg (hν_nn v) q),
        ← Real.rpow_mul hφ_pos.le, show (q - 1) * (1 / q) = (q - 1) / q by ring]
      linarith [hmul_mink, hmid_eq, h23_le]
    have hconj : Real.HolderConjugate (q / (q - 1)) q :=
      Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hq1_pos]; linarith,
        by field_simp [hq_pos.ne', hq1_pos.ne']; ring⟩
    have hm_gap : 2 / 3 - m ≤ (condDiffW q ν) ^ (1 / q) := by
      have hdiff_m : 2 / 3 - m = ∑ v ∈ U, (((3 ^ d : ℕ) : ℝ)⁻¹ - ν v) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hU_card, nsmul_eq_mul, hφ_eq]
        dsimp only [m]; field_simp [h3d_pos.ne']
      have hhi := Real.inner_le_Lp_mul_Lq U
        (fun _ => (1 : ℝ)) (fun v => |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹|) hconj
      simp only [one_mul, abs_one, Real.one_rpow, Finset.sum_const, hU_card, nsmul_eq_mul, mul_one,
        one_div_div, abs_abs] at hhi
      calc 2 / 3 - m = ∑ v ∈ U, (((3 ^ d : ℕ) : ℝ)⁻¹ - ν v) := hdiff_m
        _ ≤ ∑ v ∈ U, |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| :=
            Finset.sum_le_sum fun v _ => by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ (Nat.totient (3 ^ d) : ℝ) ^ ((q - 1) / q) *
              (∑ v ∈ U, |ν v - ((3 ^ d : ℕ) : ℝ)⁻¹| ^ q) ^ (1 / q) := hhi
        _ ≤ (condDiffW q ν) ^ (1 / q) := h23_le
    set Z : ℝ := (Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v / m) ^ q
    have hZ_pos : 0 < Z := by
      have ⟨v0, hv0, hpos0⟩ : ∃ v ∈ U, 0 < ν v := by
        by_contra hall; push Not at hall
        exact hm0 (Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hν_nn v))
      exact mul_pos (Real.rpow_pos_of_pos hφ_pos _)
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hpos0 hm_pos) q)
          (Finset.single_le_sum (fun v _ => Real.rpow_nonneg (div_nonneg (hν_nn v) hm_pos.le) q) hv0))
    have hZ_rpow : Z ^ (1 / q) ≤ 1 + 2 * (condDiffW q ν) ^ (1 / q) / m := by
      have hrew : Z ^ (1 / q) =
          ((Nat.totient (3 ^ d) : ℝ) ^ (q - 1) * ∑ v ∈ U, (ν v) ^ q) ^ (1 / q) / m := by
        dsimp [Z]
        have hs : ∑ v ∈ U, (ν v / m) ^ q = (∑ v ∈ U, (ν v) ^ q) / m ^ q := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => Real.div_rpow (hν_nn v) hm_pos.le q
        rw [hs, mul_div_assoc', Real.div_rpow (mul_nonneg (Real.rpow_nonneg hφ_pos.le _)
          (Finset.sum_nonneg fun v _ => Real.rpow_nonneg (hν_nn v) q)) (Real.rpow_nonneg hm_pos.le q),
          ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      rw [hrew, show 1 + 2 * (condDiffW q ν) ^ (1 / q) / m = (m + 2 * (condDiffW q ν) ^ (1 / q)) / m by
        field_simp [hm_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith [hnum_le, hm_gap]) hm_pos.le
    have hlog_le : Real.log Z ≤ 2 * q * (condDiffW q ν) ^ (1 / q) / m := by
      have h1 : (1 / q) * Real.log Z ≤ 2 * (condDiffW q ν) ^ (1 / q) / m := by
        have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZ_pos (1 / q))
        rw [Real.log_rpow hZ_pos] at h0; linarith [h0, hZ_rpow]
      have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hl : q * ((1 / q) * Real.log Z) = Real.log Z := by field_simp [hq_pos.ne']
      rw [hl] at h2; exact h2.trans_eq (by ring)
    dsimp [E]; simp only [hm0, ↓reduceIte]
    have hmlog : m * Real.log Z ≤ 2 * q * (condDiffW q ν) ^ (1 / q) := by
      have := mul_le_mul_of_nonneg_left hlog_le hm_pos.le; field_simp [hm_pos.ne'] at this ⊢; linarith
    calc m * Real.log Z / ((q - 1) * Real.log 3)
        ≤ 2 * q * (condDiffW q ν) ^ (1 / q) / ((q - 1) * Real.log 3) :=
          div_le_div_of_nonneg_right hmlog (mul_pos hq1_pos hlog3).le
      _ = (2 * q / ((q - 1) * Real.log 3)) * (condDiffW q ν) ^ (1 / q) := by ring

/-! ## 3. Prefix & Twisted Density Definitions and `c`-Conjugacy -/

def p3PrefDist (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) : ℝ := syracIterDist b (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w)
def p3PrefDensity (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) : ℝ := (Nat.totient (3 ^ (b + d)) : ℝ) * p3PrefDist c b d w
def p3TwistedDist (c : ℤ) (b d : ℕ) (θ : ℝ) (w : ZMod (3 ^ (b + d))) : ℂ :=
  geomTupleExpect b (fun l =>
    if syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w then
      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)
    else 0)
def p3TwistedDensity (c : ℤ) (b d : ℕ) (θ : ℝ) (w : ZMod (3 ^ (b + d))) : ℂ :=
  (Nat.totient (3 ^ (b + d)) : ℂ) * p3TwistedDist c b d θ w
lemma p3PrefDist_nonneg (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) : 0 ≤ p3PrefDist c b d w := syracIterDist_nonneg b (b + d) _
lemma p3PrefDensity_nonneg (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) : 0 ≤ p3PrefDensity c b d w := mul_nonneg (Nat.cast_nonneg _) (p3PrefDist_nonneg c b d w)

lemma p3TwistedDist_zero (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) :
    p3TwistedDist c b d 0 w = (p3PrefDist c b d w : ℂ) := by
  unfold p3TwistedDist p3PrefDist syracIterDist
  rw [← geomTupleExpect_ofReal b 1 (by norm_num) _ (fun _ _ _ => by split_ifs <;> norm_num)]
  exact geomTupleExpect_congr_len b _ _ fun _ _ => by split_ifs <;> simp

lemma norm_p3TwistedDist_le_pref (c : ℤ) (b d : ℕ) (θ : ℝ) (w : ZMod (3 ^ (b + d))) :
    ‖p3TwistedDist c b d θ w‖ ≤ p3PrefDist c b d w := by
  refine (norm_geomTupleExpect_le_real b 1 (by norm_num) _
    (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq ?_
  exact geomRealTupleExpect_congr_len b _ _ fun _ _ _ => by
    split_ifs <;> simp only [norm_exp_twist, norm_zero]

lemma norm_p3TwistedDensity_le_pref (c : ℤ) (b d : ℕ) (θ : ℝ) (w : ZMod (3 ^ (b + d))) :
    ‖p3TwistedDensity c b d θ w‖ ≤ p3PrefDensity c b d w := by
  unfold p3TwistedDensity p3PrefDensity
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_p3TwistedDist_le_pref c b d θ w) (Nat.cast_nonneg _)

lemma totient_three_pow_eq_two_thirds (k : ℕ) (hk : 1 ≤ k) :
    (Nat.totient (3 ^ k) : ℝ) = (2 / 3 : ℝ) * (3 : ℝ) ^ k := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < k)]
  have h3p : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [h3p]; push_cast; ring

/-- Exact `c`-conjugacy invariance of `p3PrefDist` across all `3 ∤ c`. -/
lemma p3PrefDist_conj {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (w : ZMod (3 ^ (b + d))) :
    p3PrefDist c b d ((c : ZMod (3 ^ (b + d))) * w) = p3PrefDist 1 b d w := by
  have hunit := isUnit_intCast_zmod_three_pow hc (b + d)
  unfold p3PrefDist
  rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul, Int.cast_one]
  congr 1; simp

end

end CollatzAnalytic.KrasikovT0PrefixFlatteningBase

/- APAF Bioinformatics | KrasikovT0PrefixFlatteningBase.lean | Approved | 2026-12-28 -/
