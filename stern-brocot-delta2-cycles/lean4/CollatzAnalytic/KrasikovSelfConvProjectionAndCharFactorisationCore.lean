/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

/-!
# Self-Convolution Projection, Character Factorisation & Garsia Entropy (`SB #702` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hub imports; builds cleanly on `SB #702` Base/Measure, `SB #678` Base,
and `SB #694` Base):

1. Part A.2: `M`-independent mod-`p` additive self-convolution law, exact `p = 3` closed
   form `(2q, 1, q^2) / (1 + q)^2` summing to `1`, and `q = 1/2`, `q = 1/4` witnesses.
2. Part B.1: Exact multiplicative Fourier character factorisation
   `ν̂_{M+2}(χ) = ((1 - q) χ(2)⁻¹ / (1 - q χ(2)⁻¹)) · E[χ(1 + p X_{M+1})]`.
3. Part B.2: Fixed-point pole `x_* = (2 - p)⁻¹` and lower bounds at `2 x_*`, `x_*`, `x_*^2`.
4. Part B.3: Garsia geometric-step entropy identity and `s_sim(p, α)` bridge.
-/

namespace CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationCore

noncomputable section

open scoped BigOperators
open CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

/-! ## 2. Part A.2: `M`-Independent Mod-`p` Additive Self-Convolution & Exact `p = 3` Law -/

/-- **Exact `M`-Independent Mod-`p` Additive Self-Convolution:**
pushing `ν_{M+1} *_{add} ν_{M+1}` down to `ZMod p` equals `ν_1 *_{add} ν_1` for every `M`. -/
theorem syracuseNu_addConv_modP_indep {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) (h : ZMod (p ^ 1)) :
    addPushR (modProj p (M + 1) 1 (by omega)).toAddMonoidHom
      (addConvR (p ^ (M + 1)) (syracuseNu hp hp_odd M q) (syracuseNu hp hp_odd M q)) h =
    addConvR (p ^ 1) (syracuseNu hp hp_odd 0 q) (syracuseNu hp hp_odd 0 q) h := by
  rw [modProj_addConvR_comm]
  rw [show addPushR (modProj p (M + 1) 1 (by omega)).toAddMonoidHom (syracuseNu hp hp_odd M q) =
      syracuseNu hp hp_odd 0 q from funext (syracuseNu_proj_to_base hp hp_odd hq0 hq1 M)]

private lemma p3_inv_pow_val (k : ℕ) :
    ((twoUnit (p := 3) (by decide) (by decide) 1)⁻¹ ^ (k + 1) : (ZMod (3 ^ 1))ˣ).val =
      if Even k then (2 : ZMod (3 ^ 1)) else (1 : ZMod (3 ^ 1)) := by
  let u : (ZMod (3 ^ 1))ˣ := twoUnit (p := 3) (by decide) (by decide) 1
  have hmul22 : (u : ZMod (3 ^ 1)) * (u : ZMod (3 ^ 1)) = 1 := by
    rw [twoUnit_coe]; decide
  have hinv : u⁻¹ = u := (eq_inv_of_mul_eq_one_left (Units.ext hmul22)).symm
  have hpow2 : ∀ n : ℕ, (2 : ZMod (3 ^ 1)) ^ (n + 1) = if Even n then 2 else 1 := by
    intro n; induction n with
    | zero => simp [Even.zero]
    | succ n ih =>
      rw [pow_succ (2 : ZMod (3 ^ 1)) (n + 1), ih]
      by_cases hn : Even n
      · rw [ite_eq_left hn, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.mpr hn)]; decide
      · rw [ite_eq_right hn, ite_eq_left (by rw [Nat.even_add_one]; exact hn)]; decide
  change (u⁻¹ ^ (k + 1)).val = _
  rw [hinv, Units.val_pow_eq_pow_val, twoUnit_coe]
  exact hpow2 k

/-- Exact `p = 3` level-`1` Syracuse distribution: `(0, q/(1+q), 1/(1+q))` on `{0, 1, 2}`. -/
theorem syracuseNu_p3_level1 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    syracuseNu (p := 3) (by decide) (by decide) 0 q (0 : ZMod (3 ^ 1)) = 0 ∧
    syracuseNu (p := 3) (by decide) (by decide) 0 q (1 : ZMod (3 ^ 1)) = q / (1 + q) ∧
    syracuseNu (p := 3) (by decide) (by decide) 0 q (2 : ZMod (3 ^ 1)) = 1 / (1 + q) := by
  have hsum_even : ∑' m : ℕ, (1 - q) * q ^ (2 * m) = 1 / (1 + q) := by
    simp_rw [pow_mul]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) (by nlinarith)]
    field_simp [show 1 - q ≠ 0 by linarith, show 1 + q ≠ 0 by linarith,
      show 1 - q ^ 2 ≠ 0 by nlinarith]; ring
  have hsum_odd : ∑' m : ℕ, (1 - q) * q ^ (2 * m + 1) = q / (1 + q) := by
    rw [show (fun m : ℕ => (1 - q) * q ^ (2 * m + 1)) = fun m : ℕ => q * ((1 - q) * q ^ (2 * m)) by
      funext m; rw [pow_succ]; ring, tsum_mul_left, hsum_even]; ring
  have hsplit : ∀ r : ZMod (3 ^ 1),
      syracuseNu (p := 3) (by decide) (by decide) 0 q r =
        (if (2 : ZMod (3 ^ 1)) = r then 1 / (1 + q) else 0) +
        (if (1 : ZMod (3 ^ 1)) = r then q / (1 + q) else 0) := by
    intro r
    let f : ℕ → ℝ := fun k =>
      if ((twoUnit (p := 3) (by decide) (by decide) 1)⁻¹ ^ (k + 1) : (ZMod (3 ^ 1))ˣ).val = r
      then (1 - q) * q ^ k else 0
    have hs : Summable f := syracuseNuBase_summable (p := 3) (by decide) (by decide) hq0 hq1 r
    have he : Summable (fun m : ℕ => f (2 * m)) := hs.comp_injective fun _ _ h => by omega
    have ho : Summable (fun m : ℕ => f (2 * m + 1)) := hs.comp_injective fun _ _ h => by omega
    change ∑' k : ℕ, f k = _
    rw [← tsum_even_add_odd he ho]
    congr 1
    · have hfe : ∀ m : ℕ, f (2 * m) = if (2 : ZMod (3 ^ 1)) = r then (1 - q) * q ^ (2 * m) else 0 :=
        fun m => by
          dsimp only [f]
          have hv : ((twoUnit (p := 3) (by decide) (by decide) 1)⁻¹ ^ (2 * m + 1) : (ZMod (3 ^ 1))ˣ).val = 2 := by
            rw [p3_inv_pow_val (2 * m)]; exact ite_eq_left (even_two_mul m)
          rw [hv]
      rw [tsum_congr hfe]
      by_cases h2 : (2 : ZMod (3 ^ 1)) = r
      · rw [ite_eq_left h2]; simpa [h2] using hsum_even
      · rw [ite_eq_right h2]; simp [h2]
    · have hfo : ∀ m : ℕ, f (2 * m + 1) = if (1 : ZMod (3 ^ 1)) = r then (1 - q) * q ^ (2 * m + 1) else 0 :=
        fun m => by
          dsimp only [f]
          have hv : ((twoUnit (p := 3) (by decide) (by decide) 1)⁻¹ ^ (2 * m + 1 + 1) : (ZMod (3 ^ 1))ˣ).val = 1 := by
            rw [p3_inv_pow_val (2 * m + 1)]
            exact ite_eq_right (by rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul m))
          rw [hv]
      rw [tsum_congr hfo]
      by_cases h1 : (1 : ZMod (3 ^ 1)) = r
      · rw [ite_eq_left h1]; simpa [h1] using hsum_odd
      · rw [ite_eq_right h1]; simp [h1]
  exact ⟨by rw [hsplit 0]; simp [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide, show (1 : ZMod (3 ^ 1)) ≠ 0 by decide],
         by rw [hsplit 1]; simp [show (2 : ZMod (3 ^ 1)) ≠ 1 by decide],
         by rw [hsplit 2]; simp [show (1 : ZMod (3 ^ 1)) ≠ 2 by decide]⟩

/-- **Exact `p = 3` Mod-`3` Additive Self-Convolution Closed Form:**
`(ν_1 *_{add} ν_1)(0, 1, 2) = (2q, 1, q^2) / (1 + q)^2`, summing to `1`. -/
theorem syracuseNu_p3_addConv_mod3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    let ν1 := syracuseNu (p := 3) (by decide) (by decide) 0 q
    let c := addConvR (3 ^ 1) ν1 ν1
    c 0 = 2 * q / (1 + q) ^ 2 ∧ c 1 = 1 / (1 + q) ^ 2 ∧
    c 2 = q ^ 2 / (1 + q) ^ 2 ∧ c 0 + c 1 + c 2 = 1 := by
  intro ν1 c
  obtain ⟨h0, h1, h2⟩ := syracuseNu_p3_level1 hq0 hq1
  change ν1 0 = 0 at h0; change ν1 1 = q / (1 + q) at h1; change ν1 2 = 1 / (1 + q) at h2
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  have hsum3 : ∀ f : ZMod (3 ^ 1) → ℝ, ∑ x : ZMod (3 ^ 1), f x = f 0 + f 1 + f 2 := fun f => by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hd : 1 + q ≠ 0 := by linarith
  have hc0 : c 0 = 2 * q / (1 + q) ^ 2 := by
    change ∑ x : ZMod (3 ^ 1), ν1 x * ν1 (0 - x) = _
    rw [hsum3, show (0 : ZMod (3 ^ 1)) - 0 = 0 by decide, show (0 : ZMod (3 ^ 1)) - 1 = 2 by decide,
        show (0 : ZMod (3 ^ 1)) - 2 = 1 by decide, h0, h1, h2]; field_simp [hd]; ring
  have hc1 : c 1 = 1 / (1 + q) ^ 2 := by
    change ∑ x : ZMod (3 ^ 1), ν1 x * ν1 (1 - x) = _
    rw [hsum3, show (1 : ZMod (3 ^ 1)) - 0 = 1 by decide, show (1 : ZMod (3 ^ 1)) - 1 = 0 by decide,
        show (1 : ZMod (3 ^ 1)) - 2 = 2 by decide, h0, h1, h2]; field_simp [hd]; ring
  have hc2 : c 2 = q ^ 2 / (1 + q) ^ 2 := by
    change ∑ x : ZMod (3 ^ 1), ν1 x * ν1 (2 - x) = _
    rw [hsum3, show (2 : ZMod (3 ^ 1)) - 0 = 2 by decide, show (2 : ZMod (3 ^ 1)) - 1 = 1 by decide,
        show (2 : ZMod (3 ^ 1)) - 2 = 0 by decide, h0, h1, h2]; field_simp [hd]; ring
  exact ⟨hc0, hc1, hc2, by rw [hc0, hc1, hc2]; field_simp [hd]; ring⟩

/-- Exact `q = 1/2` (`(4/9, 4/9, 1/9)`) and `q = 1/4` (`(8/25, 16/25, 1/25)`) witnesses. -/
theorem syracuseNu_p3_addConv_mod3_witnesses :
    let cHalf := addConvR (3 ^ 1) (syracuseNu (p := 3) (by decide) (by decide) 0 (1 / 2))
      (syracuseNu (p := 3) (by decide) (by decide) 0 (1 / 2))
    let cQtr := addConvR (3 ^ 1) (syracuseNu (p := 3) (by decide) (by decide) 0 (1 / 4))
      (syracuseNu (p := 3) (by decide) (by decide) 0 (1 / 4))
    (cHalf 0 = 4 / 9 ∧ cHalf 1 = 4 / 9 ∧ cHalf 2 = 1 / 9) ∧
    (cQtr 0 = 8 / 25 ∧ cQtr 1 = 16 / 25 ∧ cQtr 2 = 1 / 25) := by
  obtain ⟨hh0, hh1, hh2, _⟩ := syracuseNu_p3_addConv_mod3 (q := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hq0, hq1, hq2, _⟩ := syracuseNu_p3_addConv_mod3 (q := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨⟨by rw [hh0]; norm_num, by rw [hh1]; norm_num, by rw [hh2]; norm_num⟩,
         ⟨by rw [hq0]; norm_num, by rw [hq1]; norm_num, by rw [hq2]; norm_num⟩⟩

/-! ## 3. Part B.1: Exact Multiplicative Fourier Character Factorisation -/

/-- **Exact Multiplicative Fourier Character Factorisation:**
`ν̂_{M+2}(χ) = ((1 - q) χ(2)⁻¹ / (1 - q χ(2)⁻¹)) · E[χ(1 + p X_{M+1})]` for every odd prime
`p ≥ 3`, `M : ℕ`, `0 < q < 1`, and character `χ : (ZMod (p^{M+2}))ˣ →* ℂ` with `‖χ(2)‖ = 1`. -/
theorem syracuseNu_char_factorisation {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) (χ : (ZMod (p ^ (M + 2)))ˣ →* ℂ)
    (hχ2 : ‖χ (twoUnit hp hp_odd (M + 2))‖ = 1) :
    ∑ z : (ZMod (p ^ (M + 2)))ˣ, (syracuseNuU hp hp_odd (M + 1) q z : ℂ) * χ z =
      (((1 - q : ℝ) : ℂ) * (χ (twoUnit hp hp_odd (M + 2)))⁻¹ /
        (1 - (q : ℂ) * (χ (twoUnit hp hp_odd (M + 2)))⁻¹)) *
      ∑ u : (ZMod (p ^ (M + 1)))ˣ,
        (syracuseNuU hp hp_odd M q u : ℂ) * χ (oneAddPMulUnit hp M u.val) := by
  let a : ℂ := (χ (twoUnit hp hp_odd (M + 2)))⁻¹
  have hqa_lt : ‖(q : ℂ) * a‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        show ‖a‖ = 1 by simp [a, hχ2], mul_one]; exact hq1
  let ν := syracuseNu hp hp_odd M q
  let termR : (ZMod (p ^ (M + 2)))ˣ → ℕ → ℝ := fun z k =>
    (1 - q) * q ^ k * ∑ u : ZMod (p ^ (M + 1)),
      if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u :
          (ZMod (p ^ (M + 2)))ˣ).val) = z.val then ν u else 0
  have hsum_C : ∀ z : (ZMod (p ^ (M + 2)))ˣ,
      Summable (fun k : ℕ => ((termR z k : ℝ) : ℂ) * χ z) := fun z =>
    (Complex.summable_ofReal.mpr (syracuseNuStep_summable hp hp_odd hq0.le hq1 M ν
      (syracuseNu_nonneg hp hp_odd hq0.le hq1 M)
      (syracuseNu_sum_eq_one hp hp_odd hq0.le hq1 M) z.val)).mul_right (χ z)
  have hlhs_expand : ∑ z : (ZMod (p ^ (M + 2)))ˣ, (syracuseNuU hp hp_odd (M + 1) q z : ℂ) * χ z =
      ∑' k : ℕ, ∑ z : (ZMod (p ^ (M + 2)))ˣ, ((termR z k : ℝ) : ℂ) * χ z := by
    simp_rw [show ∀ z : (ZMod (p ^ (M + 2)))ˣ,
        (syracuseNuU hp hp_odd (M + 1) q z : ℂ) * χ z =
          ∑' k : ℕ, ((termR z k : ℝ) : ℂ) * χ z from fun z => by
      change ((∑' k : ℕ, termR z k : ℝ) : ℂ) * χ z = _
      rw [Complex.ofReal_tsum, ← tsum_mul_right]]
    exact (Summable.tsum_finsetSum fun z _ => hsum_C z).symm
  rw [hlhs_expand]
  have hinner : ∀ k : ℕ,
      ∑ z : (ZMod (p ^ (M + 2)))ˣ, ((termR z k : ℝ) : ℂ) * χ z =
        (((1 - q : ℝ) : ℂ) * a * ((q : ℂ) * a) ^ k) *
        ∑ u : (ZMod (p ^ (M + 1)))ˣ,
          (syracuseNuU hp hp_odd M q u : ℂ) * χ (oneAddPMulUnit hp M u.val) := fun k => by
    let g : ZMod (p ^ (M + 1)) → (ZMod (p ^ (M + 2)))ˣ := fun u =>
      (twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u
    have hrew : ∀ z : (ZMod (p ^ (M + 2)))ˣ,
        ((termR z k : ℝ) : ℂ) * χ z =
          (((1 - q : ℝ) : ℂ) * (q : ℂ) ^ k) *
            ∑ u : ZMod (p ^ (M + 1)), if g u = z then (ν u : ℂ) * χ z else 0 := fun z => by
      change (((1 - q) * q ^ k * ∑ u : ZMod (p ^ (M + 1)),
        if (g u).val = z.val then ν u else 0 : ℝ) : ℂ) * χ z = _
      push_cast; rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq_iff : (g u).val = z.val ↔ g u = z :=
        ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
      by_cases hgu : g u = z
      · rw [ite_eq_left (heq_iff.mpr hgu), ite_eq_left hgu]
      · rw [ite_eq_right (mt heq_iff.mp hgu), ite_eq_right hgu, Complex.ofReal_zero, zero_mul]
    simp_rw [hrew, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hsum_u : ∑ u : ZMod (p ^ (M + 1)),
        ∑ z : (ZMod (p ^ (M + 2)))ˣ, (if g u = z then (ν u : ℂ) * χ z else 0) =
        ∑ u : ZMod (p ^ (M + 1)), a ^ (k + 1) * ((ν u : ℂ) * χ (oneAddPMulUnit hp M u)) :=
      Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_eq_single (g u)]
        · simp only [↓reduceIte, g, map_mul, map_pow, map_inv, a]; ring
        · intro z _ hne; exact ite_eq_right fun h => hne h.symm
        · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hsum_u, ← Finset.mul_sum]
    have hfilt : ∑ u : ZMod (p ^ (M + 1)), (ν u : ℂ) * χ (oneAddPMulUnit hp M u) =
        ∑ u : (ZMod (p ^ (M + 1)))ˣ,
          (syracuseNuU hp hp_odd M q u : ℂ) * χ (oneAddPMulUnit hp M u.val) := by
      calc ∑ u : ZMod (p ^ (M + 1)), (ν u : ℂ) * χ (oneAddPMulUnit hp M u)
          = ∑ u ∈ Finset.univ.filter (fun u : ZMod (p ^ (M + 1)) => IsUnit u),
              (ν u : ℂ) * χ (oneAddPMulUnit hp M u) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : IsUnit u <;>
              simp [hu, ν, syracuseNu_eq_zero_of_not_isUnit hp hp_odd hq0.le hq1 M]
        _ = ∑ u : (ZMod (p ^ (M + 1)))ˣ,
              (syracuseNuU hp hp_odd M q u : ℂ) * χ (oneAddPMulUnit hp M u.val) :=
            (Finset.sum_nbij (fun u : (ZMod (p ^ (M + 1)))ˣ => (u : ZMod (p ^ (M + 1))))
              (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
              (fun _ _ _ _ h => Units.ext h)
              (fun u hu => ⟨((Finset.mem_filter.mp hu).2).unit,
                Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
              (fun _ _ => rfl)).symm
    rw [hfilt, ← mul_assoc]; congr 1; rw [mul_pow, pow_succ]; ring
  simp_rw [hinner]
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_norm_lt_one hqa_lt, div_eq_mul_inv]

/-! ## 4. Part B.2: Fixed-Point Pole-Image Lower Bounds -/

private lemma coprime_sub_two_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    Nat.Coprime (p - 2) (p ^ k) :=
  (hp.coprime_iff_not_dvd.mpr fun hd =>
    hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((Nat.dvd_add_right hd).mp (by rw [Nat.sub_add_cancel hp.two_le])))).symm.pow_right k

/-- Canonical fixed-point pole `x_* = (2 - p)⁻¹ ∈ (ZMod (p ^ k))ˣ` for odd prime `p ≥ 3`. -/
def poleFixedPt {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) : (ZMod (p ^ k))ˣ :=
  (ZMod.unitOfCoprime (p - 2) (coprime_sub_two_prime_pow hp hp_odd k))⁻¹ * (-1)

/-- Exact fixed-point equation `2 * x_* = 1 + p * x_*` in `ZMod (p ^ k)`. -/
theorem poleFixedPt_spec {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    let x := poleFixedPt hp hp_odd k
    (2 - (p : ZMod (p ^ k))) * (x : ZMod (p ^ k)) = 1 ∧
    (2 : ZMod (p ^ k)) * (x : ZMod (p ^ k)) = 1 + (p : ZMod (p ^ k)) * (x : ZMod (p ^ k)) := by
  intro x
  let d := ZMod.unitOfCoprime (p - 2) (coprime_sub_two_prime_pow hp hp_odd k)
  have hd_coe : (d : ZMod (p ^ k)) = (p : ZMod (p ^ k)) - 2 := by
    change ((p - 2 : ℕ) : ZMod (p ^ k)) = _; rw [Nat.cast_sub hp.two_le, Nat.cast_ofNat]
  have h1 : (2 - (p : ZMod (p ^ k))) * (x : ZMod (p ^ k)) = 1 := by
    have hx_coe : (x : ZMod (p ^ k)) = -((d⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
      simp [x, poleFixedPt, d]
    rw [hx_coe, show (2 : ZMod (p ^ k)) - p = -(d : ZMod (p ^ k)) by rw [hd_coe]; ring,
        neg_mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact ⟨h1, by linear_combination h1⟩

/-- Exact self-convolution pole-image lower bounds at `2 x_*`, `x_*`, and `x_*^2`. -/
theorem pole_image_selfconv_lower_bounds {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ)
    (μ : ZMod (p ^ k) → ℝ) (hμ : ∀ z, 0 ≤ μ z)
    (ν : (ZMod (p ^ k))ˣ → ℝ) (hν : ∀ z, 0 ≤ ν z) :
    let x := poleFixedPt hp hp_odd k
    let halfX := (twoUnit hp hp_odd k)⁻¹ * x
    (μ x.val) ^ 2 ≤ addConvR (p ^ k) μ μ (2 * x.val) ∧
    (μ halfX.val) ^ 2 ≤ addConvR (p ^ k) μ μ x.val ∧
    (ν x) ^ 2 ≤ mulConvU (p ^ k) ν ν (x ^ 2) := by
  intro x halfX
  have hadd : ∀ a : ZMod (p ^ k), (μ a) ^ 2 ≤ addConvR (p ^ k) μ μ (2 * a) := fun a => by
    unfold addConvR; rw [sq]
    have hle := Finset.single_le_sum (f := fun y : ZMod (p ^ k) => μ y * μ (2 * a - y))
      (fun y _ => mul_nonneg (hμ y) (hμ _)) (Finset.mem_univ a)
    rwa [show 2 * a - a = a by ring] at hle
  have h2half : (2 : ZMod (p ^ k)) * halfX.val = x.val := by
    change ((twoUnit hp hp_odd k : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
      (((twoUnit hp hp_odd k)⁻¹ * x : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = _
    rw [← Units.val_mul, mul_inv_cancel_left]
  have hmul : (ν x) ^ 2 ≤ mulConvU (p ^ k) ν ν (x ^ 2) := by
    unfold mulConvU grpConv; rw [sq]
    have hle := Finset.single_le_sum (f := fun y : (ZMod (p ^ k))ˣ => ν y * ν (y⁻¹ * x ^ 2))
      (fun y _ => mul_nonneg (hν y) (hν _)) (Finset.mem_univ x)
    rwa [show x⁻¹ * x ^ 2 = x by rw [sq, inv_mul_cancel_left]] at hle
  exact ⟨hadd x.val, by simpa [h2half] using hadd halfX.val, hmul⟩

/-! ## 5. Part B.3: Exact Garsia Geometric-Step Entropy Identity -/

/-- **Exact Garsia Geometric-Step Entropy Identity:**
`∑'_{k=0}^∞ -(1 - q) q^k log((1 - q) q^k) = (-(1 - q) log(1 - q) - q log q) / (1 - q)`. -/
theorem garsia_geom_entropy_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => -((1 - q) * q ^ k) * Real.log ((1 - q) * q ^ k))
      ((-(1 - q) * Real.log (1 - q) - q * Real.log q) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (fun k : ℕ => -((1 - q) * q ^ k) * Real.log ((1 - q) * q ^ k)) =
      fun k : ℕ => (-(1 - q) * Real.log (1 - q)) * q ^ k +
        (-(1 - q) * Real.log q) * ((k : ℝ) * q ^ k) by
    funext k; rw [Real.log_mul h1q.ne' (pow_pos hq0 k).ne', Real.log_pow]; ring]
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hval : (-(1 - q) * Real.log (1 - q)) * (1 - q)⁻¹ +
      (-(1 - q) * Real.log q) * (q / (1 - q) ^ 2) =
      (-(1 - q) * Real.log (1 - q) - q * Real.log q) / (1 - q) := by
    field_simp [h1q.ne']; ring
  rw [← hval]
  exact ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left _).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left _)

/-- Equivalence with `geomInfEntropy α` at `q = 2 ^ (-α)` and `s_sim(p, α) = H(Geom(1 - q)) / log p`. -/
theorem garsia_geom_entropy_eq_alpha {p : ℕ} {α : ℝ} (hα : 0 < α) :
    let q := (2 : ℝ) ^ (-α)
    0 < q ∧ q < 1 ∧
    (-(1 - q) * Real.log (1 - q) - q * Real.log q) / (1 - q) =
      (q * (α * Real.log 2)) / (1 - q) - Real.log (1 - q) ∧
    (-(1 - q) * Real.log (1 - q) - q * Real.log q) / ((1 - q) * Real.log (p : ℝ)) =
      ((q * (α * Real.log 2)) / (1 - q) - Real.log (1 - q)) / Real.log (p : ℝ) := by
  intro q
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hlogq : Real.log q = -α * Real.log 2 := by
    change Real.log ((2 : ℝ) ^ (-α)) = _; rw [Real.log_rpow (by norm_num)]
  have hmain : (-(1 - q) * Real.log (1 - q) - q * Real.log q) / (1 - q) =
      (q * (α * Real.log 2)) / (1 - q) - Real.log (1 - q) := by
    rw [hlogq]; field_simp [h1q]; ring
  exact ⟨hq0, hq1, hmain, by rw [← hmain, div_div]⟩

/-! ## 6. Principal `SB #702` Bundle -/

/-- **`krasikov_self_conv_projection_and_char_factorisation_core` (`SB #702`):**
Unconditional, non-closing bundle of Wave L18's exact self-convolution projection,
Parseval/energy, extremal monotonicity, unit additive lower bound, `p = 3` closed form,
multiplicative Fourier character factorisation, fixed-point pole-image lower bounds, and
Garsia geometric-step entropy identity (`collatz_conjecture_closed = false`). -/
theorem krasikov_self_conv_projection_and_char_factorisation_core
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (M : ℕ) (χ : (ZMod (p ^ (M + 2)))ˣ →* ℂ)
    (hχ2 : ‖χ (twoUnit hp (ne_two_of_ge_three hp3) (M + 2))‖ = 1) :
    let νM := syracuseNu hp (ne_two_of_ge_three hp3) M q
    let νM1 := syracuseNu hp (ne_two_of_ge_three hp3) (M + 1) q
    let ν1 := syracuseNu hp (ne_two_of_ge_three hp3) 0 q
    let νM1U := syracuseNuU hp (ne_two_of_ge_three hp3) (M + 1) q
    let x := poleFixedPt hp (ne_two_of_ge_three hp3) (M + 2)
    let halfX := (twoUnit hp (ne_two_of_ge_three hp3) (M + 2))⁻¹ * x
    (∀ h : ZMod (p ^ (M + 1)),
      addPushR (modProj p (M + 2) (M + 1) (by omega)).toAddMonoidHom νM1 h = νM h) ∧
    (∀ h : ZMod (p ^ 1),
      addPushR (modProj p (M + 2) 1 (by omega)).toAddMonoidHom
        (addConvR (p ^ (M + 2)) νM1 νM1) h = addConvR (p ^ 1) ν1 ν1 h) ∧
    (let cHalf := addConvR (3 ^ 1) (syracuseNu (p := 3) (by decide) (by decide) 0 (1 / 2))
        (syracuseNu (p := 3) (by decide) (by decide) 0 (1 / 2));
      cHalf 0 = 4 / 9 ∧ cHalf 1 = 4 / 9 ∧ cHalf 2 = 1 / 9) ∧
    (∑ z : ZMod (p ^ (M + 2)), (addConvR (p ^ (M + 2)) νM1 νM1 z) ^ 2 =
      ∑ d : ZMod (p ^ (M + 2)), (addConvR (p ^ (M + 2)) νM1 (fun y => νM1 (-y)) d) ^ 2) ∧
    (∑ z : (ZMod (p ^ (M + 2)))ˣ, (mulConvU (p ^ (M + 2)) νM1U νM1U z) ^ 2 =
      ∑ d : (ZMod (p ^ (M + 2)))ˣ, (mulConvU (p ^ (M + 2)) νM1U (fun y => νM1U y⁻¹) d) ^ 2) ∧
    (Finset.univ.inf' Finset.univ_nonempty νM1U ≤
        Finset.univ.inf' Finset.univ_nonempty (mulConvU (p ^ (M + 2)) νM1U νM1U) ∧
      Finset.univ.sup' Finset.univ_nonempty (mulConvU (p ^ (M + 2)) νM1U νM1U) ≤
        Finset.univ.sup' Finset.univ_nonempty νM1U) ∧
    (∀ (m : ℝ) (s : ZMod (p ^ (M + 2))), 0 ≤ m →
      (∀ u ∈ unitGroupFinset p (M + 2), m ≤ νM1 u) →
      ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ (M + 1) * m ^ 2 ≤ addConvR (p ^ (M + 2)) νM1 νM1 s) ∧
    (∑ z : (ZMod (p ^ (M + 2)))ˣ, (νM1U z : ℂ) * χ z =
      (((1 - q : ℝ) : ℂ) * (χ (twoUnit hp (ne_two_of_ge_three hp3) (M + 2)))⁻¹ /
        (1 - (q : ℂ) * (χ (twoUnit hp (ne_two_of_ge_three hp3) (M + 2)))⁻¹)) *
      ∑ u : (ZMod (p ^ (M + 1)))ˣ,
        (syracuseNuU hp (ne_two_of_ge_three hp3) M q u : ℂ) * χ (oneAddPMulUnit hp M u.val)) ∧
    ((νM1 x.val) ^ 2 ≤ addConvR (p ^ (M + 2)) νM1 νM1 (2 * x.val) ∧
      (νM1 halfX.val) ^ 2 ≤ addConvR (p ^ (M + 2)) νM1 νM1 x.val ∧
      (νM1U x) ^ 2 ≤ mulConvU (p ^ (M + 2)) νM1U νM1U (x ^ 2)) ∧
    HasSum (fun k : ℕ => -((1 - q) * q ^ k) * Real.log ((1 - q) * q ^ k))
      ((-(1 - q) * Real.log (1 - q) - q * Real.log q) / (1 - q)) := by
  have hp_odd : p ≠ 2 := ne_two_of_ge_three hp3
  have hnn1 := syracuseNu_nonneg hp hp_odd hq0.le hq1 (M + 1)
  have hnnU : ∀ u : (ZMod (p ^ (M + 2)))ˣ, 0 ≤ syracuseNuU hp hp_odd (M + 1) q u :=
    fun u => hnn1 u.val
  have hsumU := syracuseNuU_sum_eq_one hp hp_odd hq0.le hq1 (M + 1)
  exact ⟨
    syracuseNu_projective hp hp_odd hq0.le hq1 M,
    syracuseNu_addConv_modP_indep hp hp_odd hq0.le hq1 (M + 1),
    syracuseNu_p3_addConv_mod3_witnesses.1,
    addConvR_self_energy_eq_autocorr _,
    mulConvU_self_energy_eq_autocorr _,
    mulConvU_extremal_monotonicity _ _ hnnU hsumU,
    fun m s hm hunit => addConvR_unit_lower_bound hp hp3 (by omega) hnn1 hm hunit s,
    syracuseNu_char_factorisation hp hp_odd hq0 hq1 M χ hχ2,
    pole_image_selfconv_lower_bounds hp hp_odd (M + 2) _ hnn1 _ hnnU,
    garsia_geom_entropy_hasSum hq0 hq1⟩

end

end CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationCore

-- APAF Bioinformatics | KrasikovSelfConvProjectionAndCharFactorisationCore.lean | Approved | 2026-12-27
