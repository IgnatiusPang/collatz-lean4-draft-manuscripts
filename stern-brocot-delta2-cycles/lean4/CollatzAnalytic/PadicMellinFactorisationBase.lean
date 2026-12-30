/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic

/-!
# Odd-Prime `p`-Adic Mellin Factorisation Base (`SB-733` File 1 of 4)

Unconditional, non-closing finite-ring Mellin factorisation foundations for all odd primes
`p ≥ 3`, all `p ∤ c`, and all `M = m + 1 ≥ 2` (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Reuses `SB #714` (`unitProj`, `unitProj_surjective`, `mulCharFT`, `mulChar_parseval`) and
`SB #731` (`cQDiag`, `cQDiag_two_eq`).
-/

namespace CollatzAnalytic.PadicMellinFactorisationBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase

/-! ## 1. Dirichlet Character Unit Properties, Primitivity, and Affine Embedding -/

/-- Norm of a complex Dirichlet character at a unit is `1`. -/
lemma norm_char_unit_eq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    ‖χ (u : ZMod N)‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp <| by
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
      Units.val_one, map_one, norm_one]

/-- Squared norm of a complex Dirichlet character at a unit is `1`. -/
lemma norm_char_unit_sq_eq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    ‖χ (u : ZMod N)‖ ^ 2 = 1 := by rw [norm_char_unit_eq_one, one_pow]

/-- Coercion of a unit inverse in `ZMod N`. -/
lemma zmod_units_inv_val {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = (u : ZMod N)⁻¹ := by
  rw [← mul_one ((u : ZMod N)⁻¹),
    show (1 : ZMod N) = (u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
    ← mul_assoc, ZMod.inv_mul_of_unit _ u.isUnit, one_mul]

/-- Complex conjugation of a Dirichlet character value at a unit equals evaluation at `u⁻¹`. -/
lemma star_char_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    star (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hn := norm_char_unit_eq_one χ u
  refine mul_left_cancel₀ (show χ (u : ZMod N) ≠ 0 by intro hz; rw [hz, norm_zero] at hn; norm_num at hn) ?_
  calc χ (u : ZMod N) * star (χ (u : ZMod N))
      = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    _ = χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

/-- Complex conjugate equals `χ⁻¹` at every unit. -/
lemma star_char_eq_inv_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    star (χ (u : ZMod N)) = χ⁻¹ (u : ZMod N) := by
  have hn := norm_char_unit_eq_one χ u
  refine mul_left_cancel₀ (show χ (u : ZMod N) ≠ 0 by intro hz; rw [hz, norm_zero] at hn; norm_num at hn) ?_
  calc χ (u : ZMod N) * star (χ (u : ZMod N))
      = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    _ = (χ * χ⁻¹) (u : ZMod N) := by rw [mul_inv_cancel]; simp
    _ = χ (u : ZMod N) * χ⁻¹ (u : ZMod N) := rfl

/-- Finset of primitive complex Dirichlet characters modulo `p ^ m`. -/
def primChars (p m : ℕ) [NeZero (p ^ m)] : Finset (DirichletCharacter ℂ (p ^ m)) :=
  Finset.univ.filter (fun χ => χ.IsPrimitive)

/-- Number of complex Dirichlet characters modulo `N` equals `N.totient`. -/
lemma card_dirichletCharacter_eq_totient (N : ℕ) [NeZero N] :
    Fintype.card (DirichletCharacter ℂ N) = N.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N

/-- A character mod `p ^ (m + 1)` (`m ≥ 1`) is primitive iff it does not factor through `p ^ m`. -/
lemma isPrimitive_pow_succ_iff_not_factorsThrough {p m : ℕ} (hp : p.Prime)
    [NeZero (p ^ (m + 1))] (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    χ.IsPrimitive ↔ ¬ χ.FactorsThrough (p ^ m) := by
  constructor
  · intro hprim hf
    have hle : χ.conductor ≤ p ^ m := Nat.sInf_le hf
    rw [DirichletCharacter.isPrimitive_def] at hprim
    exact absurd (hprim ▸ hle) (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)))
  · intro hnf
    rw [DirichletCharacter.isPrimitive_def]
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    by_contra hne
    have hj_lt : j < m + 1 := lt_of_le_of_ne hj_le (fun h => hne (by rw [hj_eq, h]))
    have hc_ft : χ.FactorsThrough (p ^ j) := by rw [← hj_eq]; exact χ.factorsThrough_conductor
    exact hnf (DirichletCharacter.FactorsThrough.mono χ hc_ft (pow_dvd_pow p (by omega : j ≤ m))
      (pow_dvd_pow p (Nat.le_succ m)))

/-- A character mod `p ^ (m + 1)` (`m ≥ 1`) is primitive iff it is nontrivial on `ker(unitProj)`. -/
lemma isPrimitive_pow_succ_iff_not_isCoarse {p m : ℕ} (hp : p.Prime)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    χ.IsPrimitive ↔ ¬ isCoarseChar p m 1 χ := by
  rw [isPrimitive_pow_succ_iff_not_factorsThrough hp,
    DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.le_succ m))]
  exact not_congr ⟨fun h k hk => by simpa [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom] using h hk,
    fun h k hk => by simpa [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom] using h k hk⟩

/-- Exact cardinality identity `φ(p ^ (m + 1)) = p * φ(p ^ m)` for prime `p` and `m ≥ 1`. -/
lemma totient_prime_pow_succ_eq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (p ^ (m + 1)).totient = p * (p ^ m).totient := by
  rw [Nat.totient_prime_pow hp (Nat.succ_pos m), Nat.totient_prime_pow hp (by omega : 0 < m),
    Nat.succ_sub_one, pow_split_succ hm]; ring

/-- Reusable bijection sum identity between characters mod `p ^ m` and `isCoarseChar p m 1`. -/
lemma sum_coarseChars_pow_succ {p m : ℕ} (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (F : DirichletCharacter ℂ (p ^ (m + 1)) → ℝ) :
    ∑ χ ∈ Finset.univ.filter (isCoarseChar p m 1), F χ =
      ∑ χ₀ : DirichletCharacter ℂ (p ^ m), F (DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ m)) χ₀) := by
  have hdvd : p ^ m ∣ p ^ (m + 1) := pow_dvd_pow p (Nat.le_succ m)
  symm; refine Finset.sum_nbij (DirichletCharacter.changeLevel hdvd)
    (fun χ₀ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd k]
      change χ₀ ((unitProj p m 1 k : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1; rw [hk, Units.val_one, map_one]⟩)
    (fun χ₁ _ χ₂ _ heq => by
      ext z; by_cases hz : IsUnit (z : ZMod (p ^ m))
      · obtain ⟨y, hy⟩ := unitProj_surjective (p := p) (b := m) (d := 1) hm hz.unit
        have h := DFunLike.congr_fun heq (y : ZMod (p ^ (m + 1)))
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ hdvd y,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ hdvd y] at h
        have hcast : (ZMod.cast (y : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) = z := by
          change ((unitProj p m 1 y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = z; rw [hy, IsUnit.unit_spec]
        rwa [hcast] at h
      · rw [MulChar.map_nonunit χ₁ hz, MulChar.map_nonunit χ₂ hz])
    (fun χ hχ => by
      obtain ⟨_, χ₀, hχ₀⟩ := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).mpr
        (fun k hk => by simpa [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom] using (Finset.mem_filter.mp hχ).2 k hk)
      exact ⟨χ₀, Finset.mem_univ _, hχ₀.symm⟩) (fun _ _ => rfl)

/-- Exact cardinality of `primChars p (m + 1)`: `(p - 1) * φ(p ^ m)`. -/
lemma card_primChars_pow_succ {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] :
    (primChars p (m + 1)).card = (p - 1) * (p ^ m).totient := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (DirichletCharacter ℂ (p ^ (m + 1))))) (p := fun χ => χ.IsPrimitive)
  have hneg : Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (m + 1)) => ¬ χ.IsPrimitive) = Finset.univ.filter (isCoarseChar p m 1) := by
    ext χ; simp [isPrimitive_pow_succ_iff_not_isCoarse hp]
  have hcoarse : (Finset.univ.filter (isCoarseChar p m 1)).card = (p ^ m).totient := by
    have h := sum_coarseChars_pow_succ (p := p) (m := m) hm (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_dirichletCharacter_eq_totient] at h; exact_mod_cast h
  rw [hneg, hcoarse, Finset.card_univ, card_dirichletCharacter_eq_totient, totient_prime_pow_succ_eq hp hm] at hsplit
  rw [show (primChars p (m + 1)).card = p * (p ^ m).totient - (p ^ m).totient from
    Nat.eq_sub_of_add_eq hsplit, Nat.sub_mul, one_mul]

/-- `(2 : ZMod (p ^ m))` as a unit for odd prime `p`. -/
def twoUnit (p m : ℕ) [NeZero (p ^ m)] (hp_odd : p % 2 = 1) : (ZMod (p ^ m))ˣ :=
  ZMod.unitOfCoprime 2 (by simpa only [pow_one] using coprime_two_pow_p_pow hp_odd 1 m)

/-- Multiplicative order of `2` modulo `p ^ m`. -/
def ordTwoModPow (p m : ℕ) [NeZero (p ^ m)] (hp_odd : p % 2 = 1) : ℕ :=
  orderOf (twoUnit p m hp_odd)

lemma ordTwoModPow_pos (p m : ℕ) [NeZero (p ^ m)] (hp_odd : p % 2 = 1) :
    0 < ordTwoModPow p m hp_odd := orderOf_pos _

/-- Casting an integer `c` with `p ∤ c` gives a unit modulo `p ^ m`. -/
lemma isUnit_intCast_prime_pow {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) :
    IsUnit (c : ZMod (p ^ m)) := by
  have hu : IsUnit (c.natAbs : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime _ _).mpr <|
    Nat.Coprime.pow_right m (hp.coprime_iff_not_dvd.mpr fun hd =>
      hc (Int.dvd_natAbs.mp (by exact_mod_cast hd))).symm
  rcases Int.natAbs_eq c with h | h
  · rw [h, Int.cast_natCast]; exact hu
  · rw [h, Int.cast_neg, Int.cast_natCast]; exact hu.neg

/-- For `p ∤ c`, `c + p * y` is always a unit modulo `p ^ (m + 1)`. -/
lemma isUnit_c_add_p_mul {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (y : ℕ) :
    IsUnit ((c + (p : ℤ) * (y : ℤ) : ℤ) : ZMod (p ^ (m + 1))) :=
  isUnit_intCast_prime_pow hp fun hd => hc (by simpa using dvd_sub hd (dvd_mul_right (p : ℤ) y))

/-- The affine unit embedding `y ↦ c + p * y : (ZMod (p ^ m))ˣ → (ZMod (p ^ (m + 1)))ˣ`. -/
def ecEmbed (p : ℕ) (c : ℤ) (m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (y : (ZMod (p ^ m))ˣ) : (ZMod (p ^ (m + 1)))ˣ :=
  (isUnit_c_add_p_mul (p := p) (m := m) (c := c) hp hc y.val.val).unit

lemma ecEmbed_val (p : ℕ) (c : ℤ) (m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (y : (ZMod (p ^ m))ˣ) :
    ((ecEmbed p c m hp hc y : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) =
      ((c + (p : ℤ) * (y.val.val : ℤ) : ℤ) : ZMod (p ^ (m + 1))) := IsUnit.unit_spec _

lemma ecEmbed_injective {p m : ℕ} {c : ℤ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) : Function.Injective (ecEmbed p c m hp hc) := by
  intro y₁ y₂ heq
  have hv := congrArg Units.val heq; rw [ecEmbed_val, ecEmbed_val] at hv
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (m + 1))).mp
    (by
      have hs : (((c + (p : ℤ) * y₁.val.val) - (c + (p : ℤ) * y₂.val.val) : ℤ) : ZMod (p ^ (m + 1))) =
          ((c + (p : ℤ) * y₁.val.val : ℤ) : ZMod (p ^ (m + 1))) -
          ((c + (p : ℤ) * y₂.val.val : ℤ) : ZMod (p ^ (m + 1))) := Int.cast_sub _ _
      rw [hs, hv, sub_self])
  have hsp : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
    rw [pow_split_succ (Nat.succ_pos m)]; push_cast; rfl
  have hd : ((p ^ m : ℕ) : ℤ) * q = (y₁.val.val : ℤ) - y₂.val.val :=
    mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by rw [hsp] at hq; linarith)
  have h1 : (y₁.val.val : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt y₁.val
  have h2 : (y₂.val.val : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt y₂.val
  have hq0 : q = 0 := by nlinarith
  have hnat : y₁.val.val = y₂.val.val := by
    have : (y₁.val.val : ℤ) = y₂.val.val := by rw [hq0, mul_zero] at hd; linarith
    exact_mod_cast this
  exact Units.ext (ZMod.val_injective (p ^ m) hnat)

/-! ## 2. Haar Inner Product, Complex Mellin Transform, and Parseval Bridge -/

/-- Normalised Haar inner product `⟨f, g⟩ = φ(N)⁻¹ ∑_{r ∈ (ZMod N)ˣ} f(r) conj(g(r))`. -/
def haarInner {N : ℕ} [NeZero N] (f g : (ZMod N)ˣ → ℂ) : ℂ :=
  ((N.totient : ℂ)⁻¹) * ∑ r : (ZMod N)ˣ, f r * star (g r)

/-- Normalised Haar squared norm `‖f‖² = φ(N)⁻¹ ∑_{r ∈ (ZMod N)ˣ} ‖f(r)‖²`. -/
def haarNormSq {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℂ) : ℝ :=
  (N.totient : ℝ)⁻¹ * ∑ r : (ZMod N)ˣ, ‖f r‖ ^ 2

lemma haarInner_self_eq_haarNormSq {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℂ) :
    haarInner f f = (haarNormSq f : ℂ) := by
  unfold haarInner haarNormSq; push_cast; congr 1
  exact Finset.sum_congr rfl fun r _ => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Normalised multiplicative Mellin transform `f̂(χ) = ⟨f, χ⟩`. -/
def mellinFT {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) : ℂ :=
  haarInner f (fun r => χ (r : ZMod N))

/-- Direct bridge to `SB #714` `mulCharFT`: `mellinFT P χ = φ(N)⁻¹ * mulCharFT P χ⁻¹`. -/
theorem mellinFT_ofReal_eq_mulCharFT {N : ℕ} [NeZero N] (P : (ZMod N)ˣ → ℝ)
    (χ : DirichletCharacter ℂ N) :
    mellinFT (fun r => (P r : ℂ)) χ = ((N.totient : ℂ)⁻¹) * mulCharFT P χ⁻¹ := by
  unfold mellinFT haarInner mulCharFT
  exact congrArg _ (Finset.sum_congr rfl fun r _ => by rw [star_char_eq_inv_char])

/-- Complex multiplicative Parseval identity on `(ZMod N)ˣ`. -/
theorem mellinFT_parseval_complex {N : ℕ} [NeZero N] (f g : (ZMod N)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ N, mellinFT f χ * star (mellinFT g χ) = haarInner f g := by
  have hφ_ne : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hst : star ((N.totient : ℂ)⁻¹) = (N.totient : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_natCast]
  calc ∑ χ : DirichletCharacter ℂ N, mellinFT f χ * star (mellinFT g χ)
      = ((N.totient : ℂ)⁻¹) ^ 2 * ∑ χ : DirichletCharacter ℂ N, ∑ x : (ZMod N)ˣ,
          ∑ y : (ZMod N)ˣ, (f x * star (g y)) * (χ (x : ZMod N)⁻¹ * χ (y : ZMod N)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
          unfold mellinFT haarInner; rw [star_mul', hst, star_sum]
          have h2 : (∑ x : (ZMod N)ˣ, f x * star (χ (x : ZMod N))) *
              (∑ y : (ZMod N)ˣ, star (g y * star (χ (y : ZMod N)))) =
              ∑ x : (ZMod N)ˣ, ∑ y : (ZMod N)ˣ,
                (f x * star (g y)) * (χ (x : ZMod N)⁻¹ * χ (y : ZMod N)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [star_mul', star_star, star_char_eq_inv, zmod_units_inv_val]; ring
          rw [← h2]; ring
    _ = ((N.totient : ℂ)⁻¹) ^ 2 * ∑ x : (ZMod N)ˣ, ∑ y : (ZMod N)ˣ,
          (f x * star (g y)) * (if (x : ZMod N) = (y : ZMod N) then (N.totient : ℂ) else 0) := by
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit (y : ZMod N)]
    _ = haarInner f g := by
          have hcoll : ∀ x : (ZMod N)ˣ,
              ∑ y : (ZMod N)ˣ, (f x * star (g y)) *
                (if (x : ZMod N) = (y : ZMod N) then (N.totient : ℂ) else 0) =
              f x * star (g x) * (N.totient : ℂ) := fun x => by
            rw [Finset.sum_eq_single x] <;> simp_all [Units.ext_iff, eq_comm]
          simp_rw [hcoll, ← Finset.sum_mul]; unfold haarInner; field_simp [hφ_ne]

/-- Real Parseval bridge reusing `SB #714` `mulChar_parseval`. -/
theorem mellinFT_parseval_real_via_sb714 {N : ℕ} [NeZero N] (P : (ZMod N)ˣ → ℝ) :
    ∑ χ : DirichletCharacter ℂ N, ‖mellinFT (fun r => (P r : ℂ)) χ‖ ^ 2 =
      haarNormSq (fun r => (P r : ℂ)) := by
  have hφ_pos : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  simp_rw [mellinFT_ofReal_eq_mulCharFT, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
    ← Finset.mul_sum]
  have hinv_eq : ∑ χ : DirichletCharacter ℂ N, ‖mulCharFT P χ⁻¹‖ ^ 2 =
      ∑ χ : DirichletCharacter ℂ N, ‖mulCharFT P χ‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ N))
      (fun χ => ‖mulCharFT P χ⁻¹‖ ^ 2) (fun χ => ‖mulCharFT P χ‖ ^ 2) (fun _ => rfl)
  rw [hinv_eq, mulChar_parseval P]
  unfold haarNormSq; simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [hφ_pos.ne']

/-- Orthonormality of complex Dirichlet characters under `haarInner`. -/
theorem char_haarInner_orthonormal {N : ℕ} [NeZero N] (ψ₁ ψ₂ : DirichletCharacter ℂ N) :
    haarInner (fun r : (ZMod N)ˣ => ψ₁ (r : ZMod N)) (fun r : (ZMod N)ˣ => ψ₂ (r : ZMod N)) =
      if ψ₁ = ψ₂ then 1 else 0 := by
  have hφ_ne : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  unfold haarInner
  by_cases h : ψ₁ = ψ₂
  · subst h; simp only [↓reduceIte]
    have hsum : ∑ r : (ZMod N)ˣ, ψ₁ (r : ZMod N) * star (ψ₁ (r : ZMod N)) = (N.totient : ℂ) := by
      calc _ = ∑ _r : (ZMod N)ˣ, (1 : ℂ) := Finset.sum_congr rfl fun r _ => by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                norm_char_unit_sq_eq_one]; norm_num
        _ = (N.totient : ℂ) := by simp [ZMod.card_units_eq_totient]
    rw [hsum, inv_mul_cancel₀ hφ_ne]
  · simp only [h, ↓reduceIte]
    have hne : ψ₁ * ψ₂⁻¹ ≠ 1 := fun heq => h (by calc ψ₁ = (ψ₁ * ψ₂⁻¹) * ψ₂ := by group
      _ = ψ₂ := by rw [heq, one_mul])
    have hfilt : ∑ r : (ZMod N)ˣ, ψ₁ (r : ZMod N) * star (ψ₂ (r : ZMod N)) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod N => IsUnit x), (ψ₁ * ψ₂⁻¹) x :=
      Finset.sum_bij (fun (r : (ZMod N)ˣ) _ => (r : ZMod N))
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isUnit⟩)
        (fun _ _ _ _ heq => Units.ext heq)
        (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
        (fun r _ => by rw [star_char_eq_inv_char]; rfl)
    rw [hfilt, Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
      MulChar.map_nonunit _ (by simpa using hx), MulChar.sum_eq_zero_of_ne_one hne, mul_zero]

/-! ## 3. Exact Haar Isometry `E_c` and Mellin Factorisation `K_p = M_w ∘ E_c` -/

/-- Lifting operator `E_c : L²((ZMod (p^m))ˣ) → L²((ZMod (p^(m+1)))ˣ)`. -/
def ecOp (p : ℕ) (c : ℤ) (m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (f : (ZMod (p ^ m))ˣ → ℂ) (x : (ZMod (p ^ (m + 1)))ˣ) : ℂ :=
  ∑ y : (ZMod (p ^ m))ˣ, if ecEmbed p c m hp hc y = x then (Real.sqrt p : ℂ) * f y else 0

lemma ecOp_apply_embed {p m : ℕ} {c : ℤ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (f : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) :
    ecOp p c m hp hc f (ecEmbed p c m hp hc y) = (Real.sqrt p : ℂ) * f y := by
  unfold ecOp; rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz; exact ite_eq_right fun h => hz (ecEmbed_injective hp hc h)
  · intro h; exact absurd (Finset.mem_univ y) h

lemma ecOp_eq_zero_of_not_mem {p m : ℕ} {c : ℤ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (f : (ZMod (p ^ m))ˣ → ℂ)
    {x : (ZMod (p ^ (m + 1)))ˣ} (hx : x ∉ Finset.univ.image (ecEmbed p c m hp hc)) :
    ecOp p c m hp hc f x = 0 :=
  Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, h⟩)

/-- **Exact Haar inner-product isometry of `E_c` (all primes `p`, `p ∤ c`, `m ≥ 1`).** -/
theorem ec_haar_inner_isometry {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (f g : (ZMod (p ^ m))ˣ → ℂ) :
    haarInner (ecOp p c m hp hc f) (ecOp p c m hp hc g) = haarInner f g := by
  have hsqrt : (Real.sqrt p : ℂ) * star (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
  have htot : ((p ^ (m + 1)).totient : ℂ) = (p : ℂ) * ((p ^ m).totient : ℂ) := by
    exact_mod_cast totient_prime_pow_succ_eq hp hm
  unfold haarInner
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ecEmbed p c m hp hc)))
      (fun x _ hx => by simp [ecOp_eq_zero_of_not_mem hp hc f hx]),
    Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h)]
  have hrew : ∑ y : (ZMod (p ^ m))ˣ,
      ecOp p c m hp hc f (ecEmbed p c m hp hc y) * star (ecOp p c m hp hc g (ecEmbed p c m hp hc y)) =
      (p : ℂ) * ∑ y : (ZMod (p ^ m))ˣ, f y * star (g y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [ecOp_apply_embed, ecOp_apply_embed, star_mul']
    linear_combination (f y * star (g y)) * hsqrt
  rw [hrew, htot]; field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℂ) ≠ 0)]

/-- Exact Haar norm isometry `‖E_c f‖² = ‖f‖²`. -/
theorem ec_haar_isometry {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (f : (ZMod (p ^ m))ˣ → ℂ) :
    haarNormSq (ecOp p c m hp hc f) = haarNormSq f :=
  Complex.ofReal_injective <| by
    rw [← haarInner_self_eq_haarNormSq, ← haarInner_self_eq_haarNormSq,
      ec_haar_inner_isometry hp hc hm]

/-- Explicit Mellin transform of `E_c f`. -/
theorem mellinFT_ecOp {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (f : (ZMod (p ^ m))ˣ → ℂ) (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    mellinFT (ecOp p c m hp hc f) χ =
      ((Real.sqrt p : ℂ) / ((p ^ (m + 1)).totient : ℂ)) *
        ∑ y : (ZMod (p ^ m))ˣ, f y * star (χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1)))) := by
  unfold mellinFT haarInner
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ecEmbed p c m hp hc)))
      (fun x _ hx => by simp [ecOp_eq_zero_of_not_mem hp hc f hx]),
    Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h), div_eq_mul_inv,
    show ((p ^ (m + 1)).totient : ℂ)⁻¹ *
      ∑ y : (ZMod (p ^ m))ˣ, ecOp p c m hp hc f (ecEmbed p c m hp hc y) *
        star (χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1)))) =
      ((p ^ (m + 1)).totient : ℂ)⁻¹ * ((Real.sqrt p : ℂ) *
      ∑ y : (ZMod (p ^ m))ˣ, f y * star (χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1))))) by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [ecOp_apply_embed]; ring]
  ring

/-- Multiplicative convolution operator `M_w` on `L²((ZMod (p ^ m))ˣ)`. -/
def mwOp (p m : ℕ) [NeZero (p ^ m)] (hp_odd : p % 2 = 1) (w : ℝ)
    (g : (ZMod (p ^ m))ˣ → ℂ) (r : (ZMod (p ^ m))ˣ) : ℂ :=
  let d := ordTwoModPow p m hp_odd
  (((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ) *
    ∑ n ∈ Finset.range d, ((w ^ n : ℝ) : ℂ) * g (twoUnit p m hp_odd ^ (n + 1) * r)

/-- Mellin eigenvalue `λ_w(χ) = √p (1 - w) χ(2) / (1 - w χ(2))`. -/
def mellinLam (p : ℕ) {N : ℕ} [NeZero N] (w : ℝ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ((Real.sqrt p * (1 - w) : ℝ) : ℂ) * χ (2 : ZMod N) / (1 - (w : ℂ) * χ (2 : ZMod N))

/-- Transfer operator `K_p = M_w ∘ E_c`. -/
def kpOp (p : ℕ) (c : ℤ) (m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    (f : (ZMod (p ^ m))ˣ → ℂ) : (ZMod (p ^ (m + 1)))ˣ → ℂ :=
  mwOp p (m + 1) hp_odd w (ecOp p c m hp hc f)

/-- **Mellin diagonalisation of `M_w`:** `mellinFT (M_w g) χ = λ_w(χ) * mellinFT g χ`. -/
theorem mellinFT_mwOp {p m : ℕ} [NeZero (p ^ m)] (hp_odd : p % 2 = 1)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (g : (ZMod (p ^ m))ˣ → ℂ) (χ : DirichletCharacter ℂ (p ^ m)) :
    mellinFT (mwOp p m hp_odd w g) χ = mellinLam p w χ * mellinFT g χ := by
  set d := ordTwoModPow p m hp_odd; set t := twoUnit p m hp_odd; set z := χ (2 : ZMod (p ^ m))
  have ht_val : (t : ZMod (p ^ m)) = (2 : ZMod (p ^ m)) := rfl
  have hz_pow : z ^ d = 1 := by
    change χ (2 : ZMod (p ^ m)) ^ orderOf t = 1
    rw [← ht_val, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  have h1wd_ne : (1 - (w : ℂ) ^ d) ≠ 0 := by
    exact_mod_cast (by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p m hp_odd).ne'] : 1 - w ^ d ≠ 0)
  have h1wz_ne : 1 - (w : ℂ) * z ≠ 0 := fun h => by
    have hn := congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le, norm_one] at hn
    have : ‖z‖ = 1 := by change ‖χ (2 : ZMod (p ^ m))‖ = 1; rw [← ht_val, norm_char_unit_eq_one]
    rw [this, mul_one] at hn; linarith
  have hgeom : ∑ n ∈ Finset.range d, ((w : ℂ) * z) ^ n = (1 - (w : ℂ) ^ d) / (1 - (w : ℂ) * z) :=
    eq_div_of_mul_eq h1wz_ne <| by
      have hs := geom_sum_mul ((w : ℂ) * z) d; rw [mul_pow, hz_pow, mul_one] at hs; linear_combination -hs
  have hinv_z : z * star z = 1 := by
    change χ (2 : ZMod (p ^ m)) * star (χ (2 : ZMod (p ^ m))) = 1
    rw [← ht_val, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_char_unit_sq_eq_one]; norm_num
  have hshift : ∀ n : ℕ, ∑ r : (ZMod (p ^ m))ˣ, g (t ^ (n + 1) * r) * star (χ (r : ZMod (p ^ m))) =
      z ^ (n + 1) * ∑ u : (ZMod (p ^ m))ˣ, g u * star (χ (u : ZMod (p ^ m))) := fun n => by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft (t ^ (n + 1))) _ _ fun r => ?_
    change g (t ^ (n + 1) * r) * star (χ (r : ZMod (p ^ m))) =
      z ^ (n + 1) * (g (t ^ (n + 1) * r) * star (χ ((t ^ (n + 1) * r : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))))
    rw [Units.val_mul, map_mul, star_mul', Units.val_pow_eq_pow_val, map_pow, ht_val, star_pow]
    have hpow : z ^ (n + 1) * star z ^ (n + 1) = 1 := by rw [← mul_pow, hinv_z, one_pow]
    linear_combination -(g (t ^ (n + 1) * r) * star (χ (r : ZMod (p ^ m)))) * hpow
  unfold mellinFT haarInner mwOp mellinLam
  have hswap : ∑ r : (ZMod (p ^ m))ˣ,
      ((((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ) *
        ∑ n ∈ Finset.range d, ((w ^ n : ℝ) : ℂ) * g (t ^ (n + 1) * r)) * star (χ (r : ZMod (p ^ m))) =
      (((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ) *
        (∑ n ∈ Finset.range d, ((w : ℂ) * z) ^ n) * z *
        ∑ u : (ZMod (p ^ m))ˣ, g u * star (χ (u : ZMod (p ^ m))) := by
    have h1 : ∑ r : (ZMod (p ^ m))ˣ,
        ((((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range d, ((w ^ n : ℝ) : ℂ) * g (t ^ (n + 1) * r)) * star (χ (r : ZMod (p ^ m))) =
        (((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range d, ((w ^ n : ℝ) : ℂ) *
            ∑ r : (ZMod (p ^ m))ˣ, g (t ^ (n + 1) * r) * star (χ (r : ZMod (p ^ m))) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h1]; simp_rw [hshift, pow_succ, mul_pow, Complex.ofReal_pow]
    rw [mul_assoc (((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ),
      mul_assoc (((Real.sqrt p * (1 - w) / (1 - w ^ d)) : ℝ) : ℂ)]
    congr 1; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap, hgeom]; push_cast; dsimp only [z]; field_simp [h1wd_ne, h1wz_ne]

/-- **Mellin factorisation `K_p = M_w ∘ E_c` in character space.** -/
theorem mellin_factorisation_kp_eq_mw_comp_ec {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (f : (ZMod (p ^ m))ˣ → ℂ) (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    mellinFT (kpOp p c m hp hp_odd hc w f) χ =
      mellinLam p w χ * mellinFT (ecOp p c m hp hc f) χ :=
  mellinFT_mwOp hp_odd hw0 hw1 (ecOp p c m hp hc f) χ

/-! ## 4. Non-Primitive Character Annihilation, Exact `E_prim[|λ_w|²]`, and Covariance Identity -/

/-- Subspace `V_m` of zero-mean functions on every `mod p^{m-1}` fibre (`m ≥ 2`) or total mean zero (`m = 1`). -/
def inVM (p m : ℕ) [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℂ) : Prop :=
  if h : 2 ≤ m then
    let _ : NeZero (p ^ (m - 1)) := ⟨by
      intro h0
      have hp0 : p = 0 := (pow_eq_zero_iff (by omega : m - 1 ≠ 0)).mp h0
      exact NeZero.ne (p ^ m) (by rw [hp0, zero_pow (by omega)])⟩
    ∀ y₀ : (ZMod (p ^ (m - 1)))ˣ,
      ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ =>
        (ZMod.cast (y : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = (y₀ : ZMod (p ^ (m - 1)))), f y = 0
  else ∑ y : (ZMod (p ^ m))ˣ, f y = 0

/-- **Exact non-primitive character annihilation on `V_m` for all `m ≥ 1` (`M = m + 1 ≥ 2`).** -/
theorem nonprim_ec_vanishing_on_v {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) {χ : DirichletCharacter ℂ (p ^ (m + 1))} (hnp : ¬ χ.IsPrimitive) :
    mellinFT (ecOp p c m hp hc f) χ = 0 := by
  have hcoarse : isCoarseChar p m 1 χ := by by_contra hnc; exact hnp ((isPrimitive_pow_succ_iff_not_isCoarse hp χ).mpr hnc)
  have hcongr_mod : ∀ u₁ u₂ : (ZMod (p ^ (m + 1)))ˣ,
      ((p ^ m : ℕ) : ℤ) ∣ ((u₁ : ZMod (p ^ (m + 1))).val : ℤ) - (u₂ : ZMod (p ^ (m + 1))).val →
      χ (u₁ : ZMod (p ^ (m + 1))) = χ (u₂ : ZMod (p ^ (m + 1))) := fun u₁ u₂ hd => by
    have hproj : unitProj p m 1 (u₁ * u₂⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]; apply Units.ext
      rw [unitProj_val_eq, unitProj_val_eq, addProj_apply_eq_natCast, addProj_apply_eq_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd).symm)
    calc χ (u₁ : ZMod (p ^ (m + 1))) = χ (((u₁ * u₂⁻¹) * u₂ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) := by group
      _ = χ ((u₁ * u₂⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) * χ (u₂ : ZMod (p ^ (m + 1))) := by rw [Units.val_mul, map_mul]
      _ = χ (u₂ : ZMod (p ^ (m + 1))) := by rw [hcoarse _ hproj, one_mul]
  have hec_mod : ∀ y : (ZMod (p ^ m))ˣ,
      ((p ^ m : ℕ) : ℤ) ∣ ((ecEmbed p c m hp hc y : ZMod (p ^ (m + 1))).val : ℤ) - (c + (p : ℤ) * y.val.val) :=
    fun y => (show ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ) by exact_mod_cast pow_dvd_pow p (Nat.le_succ m)).trans <|
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ecEmbed_val, sub_self])
  rw [mellinFT_ecOp hp hc f χ]
  suffices ∑ y : (ZMod (p ^ m))ˣ, f y * star (χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1)))) = 0 by rw [this, mul_zero]
  by_cases hm2 : 2 ≤ m
  · have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    have hf' : ∀ y₀ : (ZMod (p ^ (m - 1)))ˣ, ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ =>
        (ZMod.cast (y : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = (y₀ : ZMod (p ^ (m - 1)))), f y = 0 := by simpa [inVM, hm2] using hf
    let castU : (ZMod (p ^ m))ˣ → (ZMod (p ^ (m - 1)))ˣ := Units.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1)))).toMonoidHom
    rw [← Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_univ (castU y))]
    refine Finset.sum_eq_zero fun y₀ _ => ?_
    obtain ⟨y_rep, hy_rep⟩ := (ZMod.unitsMap_surjective (pow_dvd_pow p (Nat.sub_le m 1)) : Function.Surjective castU) y₀
    have hconst : ∀ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ => castU y = y₀),
        χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1))) = χ (ecEmbed p c m hp hc y_rep : ZMod (p ^ (m + 1))) := fun y hy => hcongr_mod _ _ <| by
      have hc0 : (y.val.val : ZMod (p ^ (m - 1))) = (y_rep.val.val : ZMod (p ^ (m - 1))) := by
        have h1 : (castU y : ZMod (p ^ (m - 1))) = (castU y_rep : ZMod (p ^ (m - 1))) := congrArg Units.val ((Finset.mem_filter.mp hy).2.trans hy_rep.symm)
        have h2 : (castU y : ZMod (p ^ (m - 1))) = (y.val.val : ZMod (p ^ (m - 1))) := by
          change ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1))) y.val = _; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        have h3 : (castU y_rep : ZMod (p ^ (m - 1))) = (y_rep.val.val : ZMod (p ^ (m - 1))) := by
          change ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1))) y_rep.val = _; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        rw [← h2, ← h3, h1]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y.val.val : ℤ) - y_rep.val.val) (p ^ (m - 1))).mp
        (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact hc0)
      obtain ⟨q1, hq1⟩ := hec_mod y; obtain ⟨q2, hq2⟩ := hec_mod y_rep
      have hsp : ((p ^ m : ℕ) : ℤ) = (p : ℤ) * ((p ^ (m - 1) : ℕ) : ℤ) := by rw [pow_split_succ hm]; push_cast; rfl
      exact ⟨q1 - q2 + q, by linear_combination hq1 - hq2 + (p : ℤ) * hq - q * hsp⟩
    calc _ = (∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ => castU y = y₀), f y) * star (χ (ecEmbed p c m hp hc y_rep : ZMod (p ^ (m + 1)))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y hy => by rw [hconst y hy]
      _ = 0 := by
          rw [show Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ => castU y = y₀) =
            Finset.univ.filter (fun y : (ZMod (p ^ m))ˣ => (ZMod.cast (y : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = (y₀ : ZMod (p ^ (m - 1)))) by
            ext y; simp [castU, Units.ext_iff, ZMod.castHom_apply], hf' y₀, zero_mul]
  · have hm1 : m = 1 := by omega
    subst hm1
    have hf' : ∑ y : (ZMod (p ^ 1))ˣ, f y = 0 := by simpa [inVM] using hf
    let cu : (ZMod (p ^ 2))ˣ := (isUnit_intCast_prime_pow (p := p) (m := 2) (c := c) hp hc).unit
    have hconst : ∀ y : (ZMod (p ^ 1))ˣ, χ (ecEmbed p c 1 hp hc y : ZMod (p ^ 2)) = χ (cu : ZMod (p ^ 2)) := fun y =>
      hcongr_mod _ _ <| by
        obtain ⟨q1, hq1⟩ := hec_mod y
        have hcu_val : ((cu : ZMod (p ^ 2)) : ZMod (p ^ 2)) = (c : ZMod (p ^ 2)) := IsUnit.unit_spec _
        obtain ⟨q2, hq2⟩ := (show ((p ^ 1 : ℕ) : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) by norm_cast; exact pow_dvd_pow p (by decide)).trans <|
          (ZMod.intCast_zmod_eq_zero_iff_dvd (((cu : ZMod (p ^ 2)).val : ℤ) - c) (p ^ 2)).mp
            (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hcu_val, sub_self])
        exact ⟨q1 - q2 + y.val.val, by simp only [pow_one] at hq1 hq2 ⊢; linarith⟩
    calc _ = (∑ y : (ZMod (p ^ 1))ˣ, f y) * star (χ (cu : ZMod (p ^ 2))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by rw [hconst y]
      _ = 0 := by rw [hf', zero_mul]

/-- The closed-form constant `C_2(p, w) = p (1 - w) / (1 + w)`. -/
def cTwoConst (p : ℕ) (w : ℝ) : ℝ := (p : ℝ) * (1 - w) / (1 + w)

/-- Bridge to `SB #731` `cQDiag_two_eq`: at `w = 2 ^ (-α)`, `cTwoConst p w = cQDiag p α 2`. -/
theorem cTwoConst_eq_cQDiag_two (p : ℕ) {α : ℝ} (hα : 0 < α) :
    cTwoConst p ((2 : ℝ) ^ (-α)) = cQDiag (p : ℝ) α 2 := by
  rw [cQDiag_two_eq hα]; unfold cTwoConst
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [h2pos.ne', (by linarith : (2 : ℝ) ^ α + 1 ≠ 0)]

/-- **Exact squared modulus expansion of `λ_w(χ)` via the finite geometric sum of length `d`.** -/
theorem norm_mellinLam_sq_eq_geom {p m : ℕ} [NeZero (p ^ m)] (hp_odd : p % 2 = 1)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (χ : DirichletCharacter ℂ (p ^ m)) :
    let d := ordTwoModPow p m hp_odd
    ((‖mellinLam p w χ‖ ^ 2 : ℝ) : ℂ) = (cTwoConst p w : ℂ) * ((1 + (w : ℂ) ^ d) / (1 - (w : ℂ) ^ d) +
        ((1 - (w : ℂ) ^ d)⁻¹) * ∑ k ∈ Finset.Ico 1 d, (w : ℂ) ^ k * (χ (2 : ZMod (p ^ m)) ^ k + star (χ (2 : ZMod (p ^ m))) ^ k)) := by
  intro d; set z := χ (2 : ZMod (p ^ m)); set t := twoUnit p m hp_odd
  have ht_val : (t : ZMod (p ^ m)) = (2 : ZMod (p ^ m)) := rfl
  have hz_norm : z * star z = 1 := by
    change χ (2 : ZMod (p ^ m)) * star (χ (2 : ZMod (p ^ m))) = 1
    rw [← ht_val, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char_unit_sq_eq_one]; norm_num
  have hz_pow : z ^ d = 1 := by
    change χ (2 : ZMod (p ^ m)) ^ orderOf t = 1
    rw [← ht_val, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  have h1wd_ne : (1 - (w : ℂ) ^ d) ≠ 0 := by exact_mod_cast (by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p m hp_odd).ne'] : 1 - w ^ d ≠ 0)
  have h1pw_ne : (1 + (w : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + w ≠ 0)
  have h1wz_ne : 1 - (w : ℂ) * z ≠ 0 := fun h => by
    have hn := congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le, norm_one] at hn
    rw [show ‖z‖ = 1 by change ‖χ (2 : ZMod (p ^ m))‖ = 1; rw [← ht_val, norm_char_unit_eq_one], mul_one] at hn; linarith
  have h1wsz_ne : 1 - (w : ℂ) * star z ≠ 0 := fun h => h1wz_ne <| by
    simpa [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal] using congrArg star h
  have hS1 : (1 - (w : ℂ) * z) * ∑ k ∈ Finset.range d, ((w : ℂ) * z) ^ k = 1 - (w : ℂ) ^ d := by
    have h := geom_sum_mul ((w : ℂ) * z) d; rw [mul_pow, hz_pow, mul_one] at h; linear_combination -h
  have hS2 : (1 - (w : ℂ) * star z) * ∑ k ∈ Finset.range d, ((w : ℂ) * star z) ^ k = 1 - (w : ℂ) ^ d := by
    have h := geom_sum_mul ((w : ℂ) * star z) d; rw [mul_pow, ← star_pow, hz_pow, star_one, mul_one] at h; linear_combination -h
  have hsum_split : (∑ k ∈ Finset.range d, ((w : ℂ) * z) ^ k) + (∑ k ∈ Finset.range d, ((w : ℂ) * star z) ^ k) =
      2 + ∑ k ∈ Finset.Ico 1 d, (w : ℂ) ^ k * (z ^ k + star z ^ k) := by
    rw [Finset.sum_range_eq_add_Ico _ (ordTwoModPow_pos p m hp_odd), Finset.sum_range_eq_add_Ico _ (ordTwoModPow_pos p m hp_odd), pow_zero, pow_zero]
    rw [show (1 + ∑ k ∈ Finset.Ico 1 d, ((w : ℂ) * z) ^ k) + (1 + ∑ k ∈ Finset.Ico 1 d, ((w : ℂ) * star z) ^ k) =
      2 + ((∑ k ∈ Finset.Ico 1 d, ((w : ℂ) * z) ^ k) + ∑ k ∈ Finset.Ico 1 d, ((w : ℂ) * star z) ^ k) by ring, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [mul_pow, mul_pow]; ring)
  have hpf : (1 - (w : ℂ) ^ 2) / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z)) =
      (1 - (w : ℂ) ^ d)⁻¹ * ((1 + (w : ℂ) ^ d) + ∑ k ∈ Finset.Ico 1 d, (w : ℂ) ^ k * (z ^ k + star z ^ k)) := by
    have h1 : (1 - (w : ℂ) * z)⁻¹ = (1 - (w : ℂ) ^ d)⁻¹ * ∑ k ∈ Finset.range d, ((w : ℂ) * z) ^ k :=
      (eq_inv_of_mul_eq_one_right (by field_simp [h1wd_ne]; exact hS1)).symm
    have h2 : (1 - (w : ℂ) * star z)⁻¹ = (1 - (w : ℂ) ^ d)⁻¹ * ∑ k ∈ Finset.range d, ((w : ℂ) * star z) ^ k :=
      (eq_inv_of_mul_eq_one_right (by field_simp [h1wd_ne]; exact hS2)).symm
    have hfrac : (1 - (w : ℂ) ^ 2) / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z)) =
        (1 - (w : ℂ) * z)⁻¹ + (1 - (w : ℂ) * star z)⁻¹ - 1 := by field_simp [h1wz_ne, h1wsz_ne]; linear_combination (w : ℂ) ^ 2 * hz_norm
    rw [hfrac, h1, h2, ← mul_add, hsum_split, show (1 - (w : ℂ) ^ d)⁻¹ * (2 + ∑ k ∈ Finset.Ico 1 d, (w : ℂ) ^ k * (z ^ k + star z ^ k)) - 1 =
      (1 - (w : ℂ) ^ d)⁻¹ * ((2 + ∑ k ∈ Finset.Ico 1 d, (w : ℂ) ^ k * (z ^ k + star z ^ k)) - (1 - (w : ℂ) ^ d)) by field_simp [h1wd_ne]]
    congr 1; ring
  have hlhs : ((‖mellinLam p w χ‖ ^ 2 : ℝ) : ℂ) = ((p : ℂ) * (1 - (w : ℂ)) ^ 2) / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z)) := by
    rw [show ((‖mellinLam p w χ‖ ^ 2 : ℝ) : ℂ) = mellinLam p w χ * star (mellinLam p w χ) by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    unfold mellinLam
    have hsqp : (((Real.sqrt p * (1 - w) : ℝ) : ℂ)) * (((Real.sqrt p * (1 - w) : ℝ) : ℂ)) = (p : ℂ) * (1 - (w : ℂ)) ^ 2 := by
      rw [← Complex.ofReal_mul, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; push_cast; rfl
    rw [star_div₀, star_mul', star_sub, star_one, star_mul', show star ((w : ℂ)) = (w : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
      show star (((Real.sqrt p * (1 - w) : ℝ) : ℂ)) = ((Real.sqrt p * (1 - w) : ℝ) : ℂ) by rw [Complex.star_def, Complex.conj_ofReal], div_mul_div_comm]
    calc (((Real.sqrt p * (1 - w) : ℝ) : ℂ) * z * (((Real.sqrt p * (1 - w) : ℝ) : ℂ) * star z)) / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z))
        = ((((Real.sqrt p * (1 - w) : ℝ) : ℂ)) * (((Real.sqrt p * (1 - w) : ℝ) : ℂ))) * (z * star z) / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z)) := by ring
      _ = _ := by rw [hsqp, hz_norm, mul_one]
  rw [hlhs]; unfold cTwoConst; push_cast
  calc (p : ℂ) * (1 - (w : ℂ)) ^ 2 / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z))
      = ((p : ℂ) * (1 - (w : ℂ)) / (1 + (w : ℂ))) * ((1 - (w : ℂ) ^ 2) / ((1 - (w : ℂ) * z) * (1 - (w : ℂ) * star z))) := by field_simp [h1pw_ne]; ring
    _ = _ := by rw [hpf]; field_simp [h1wd_ne, h1pw_ne]

/-- **Exact closed-form average of `|λ_w(χ)|²` over all characters mod `p ^ m`.** -/
theorem avg_all_mellinLam_sq_closed_form {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    let d := ordTwoModPow p m hp_odd
    ((p ^ m).totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ (p ^ m), ‖mellinLam p w χ‖ ^ 2 =
      cTwoConst p w * ((1 + w ^ d) / (1 - w ^ d)) := by
  intro d; set t := twoUnit p m hp_odd
  have hsum_zero : ∀ k ∈ Finset.Ico 1 d,
      ∑ χ : DirichletCharacter ℂ (p ^ m),
        (χ (2 : ZMod (p ^ m)) ^ k + star (χ (2 : ZMod (p ^ m))) ^ k) = 0 := fun k hk => by
    have hne : ((2 : ZMod (p ^ m)) ^ k) ≠ 1 := fun heq =>
      absurd (Nat.le_of_dvd (Finset.mem_Ico.mp hk).1
        (orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact heq))))
        (not_le_of_gt (Finset.mem_Ico.mp hk).2)
    have h1 : ∑ χ : DirichletCharacter ℂ (p ^ m), χ (2 : ZMod (p ^ m)) ^ k = 0 := by
      simp_rw [← map_pow]; exact DirichletCharacter.sum_characters_eq_zero ℂ hne
    rw [Finset.sum_add_distrib, h1, show ∑ χ : DirichletCharacter ℂ (p ^ m),
      star (χ (2 : ZMod (p ^ m))) ^ k = 0 by simpa [star_sum, star_pow] using congrArg star h1, add_zero]
  have hr : ∑ χ : DirichletCharacter ℂ (p ^ m), ‖mellinLam p w χ‖ ^ 2 =
      ((p ^ m).totient : ℝ) * (cTwoConst p w * ((1 + w ^ d) / (1 - w ^ d))) :=
    Complex.ofReal_injective <| by
      push_cast
      have hcongr : ∑ χ : DirichletCharacter ℂ (p ^ m), ((‖mellinLam p w χ‖ : ℂ) ^ 2) =
          ∑ χ : DirichletCharacter ℂ (p ^ m), (cTwoConst p w : ℂ) *
            ((1 + (w : ℂ) ^ d) / (1 - (w : ℂ) ^ d) +
              ((1 - (w : ℂ) ^ d)⁻¹) * ∑ k ∈ Finset.Ico 1 d, (w : ℂ) ^ k *
                (χ (2 : ZMod (p ^ m)) ^ k + star (χ (2 : ZMod (p ^ m))) ^ k)) :=
        Finset.sum_congr rfl fun χ _ => by
          simpa [Complex.ofReal_pow] using norm_mellinLam_sq_eq_geom hp_odd hw0 hw1 χ
      rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_dirichletCharacter_eq_totient, ← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.sum_eq_zero (fun k hk => by rw [← Finset.mul_sum, hsum_zero k hk, mul_zero]),
        mul_zero, add_zero]; ring
  have hφ_r : ((p ^ m).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos m)).ne'
  rw [hr]; field_simp [hφ_r]

/-- **Exact closed-form average of `|λ_w(χ)|²` over primitive characters mod `p ^ (m + 1)`.** -/
theorem prim_avg_mellinLam_sq_closed_form {p m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    let d₁ := ordTwoModPow p m hp_odd
    let d₂ := ordTwoModPow p (m + 1) hp_odd
    ((primChars p (m + 1)).card : ℝ)⁻¹ * ∑ χ ∈ primChars p (m + 1), ‖mellinLam p w χ‖ ^ 2 =
      cTwoConst p w *
        (((p : ℝ) * ((1 + w ^ d₂) / (1 - w ^ d₂)) - ((1 + w ^ d₁) / (1 - w ^ d₁))) / ((p : ℝ) - 1)) := by
  intro d₁ d₂
  have hφm_ne : ((p ^ m).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos m)).ne'
  have hφm1_ne : ((p ^ (m + 1)).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos (m + 1))).ne'
  have hS_all : ∑ χ : DirichletCharacter ℂ (p ^ (m + 1)), ‖mellinLam p w χ‖ ^ 2 =
      ((p ^ (m + 1)).totient : ℝ) * (cTwoConst p w * ((1 + w ^ d₂) / (1 - w ^ d₂))) := by
    have h := avg_all_mellinLam_sq_closed_form (p := p) (m := m + 1) hp hp_odd hw0 hw1
    dsimp only at h
    have h' := congrArg (fun x => ((p ^ (m + 1)).totient : ℝ) * x) h
    rw [mul_inv_cancel_left₀ hφm1_ne] at h'; exact h'
  have hS_prev : ∑ χ₀ : DirichletCharacter ℂ (p ^ m), ‖mellinLam p w χ₀‖ ^ 2 =
      ((p ^ m).totient : ℝ) * (cTwoConst p w * ((1 + w ^ d₁) / (1 - w ^ d₁))) := by
    have h := avg_all_mellinLam_sq_closed_form (p := p) (m := m) hp hp_odd hw0 hw1
    dsimp only at h
    have h' := congrArg (fun x => ((p ^ m).totient : ℝ) * x) h
    rw [mul_inv_cancel_left₀ hφm_ne] at h'; exact h'
  have hcoarse : ∑ χ ∈ Finset.univ.filter (isCoarseChar p m 1), ‖mellinLam p w χ‖ ^ 2 =
      ∑ χ₀ : DirichletCharacter ℂ (p ^ m), ‖mellinLam p w χ₀‖ ^ 2 := by
    rw [sum_coarseChars_pow_succ hm]
    refine Finset.sum_congr rfl fun χ₀ _ => ?_
    have h2 : DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ m)) χ₀ (2 : ZMod (p ^ (m + 1))) =
        χ₀ (2 : ZMod (p ^ m)) := by
      have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ (pow_dvd_pow p (Nat.le_succ m))
        (twoUnit p (m + 1) hp_odd)
      change DirichletCharacter.changeLevel (pow_dvd_pow p (Nat.le_succ m)) χ₀
        ((twoUnit p (m + 1) hp_odd : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = χ₀ (2 : ZMod (p ^ m))
      rw [this]; congr 1
      change (ZMod.cast ((2 : ℕ) : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) = ((2 : ℕ) : ZMod (p ^ m))
      rw [ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ m))]
    unfold mellinLam; rw [h2]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun χ : DirichletCharacter ℂ (p ^ (m + 1)) => χ.IsPrimitive) (fun χ => ‖mellinLam p w χ‖ ^ 2)
  rw [show Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (m + 1)) => ¬ χ.IsPrimitive) =
      Finset.univ.filter (isCoarseChar p m 1) by ext χ; simp [isPrimitive_pow_succ_iff_not_isCoarse hp],
    hcoarse, hS_prev, hS_all] at hsplit
  have hcard : ((primChars p (m + 1)).card : ℝ) = ((p : ℝ) - 1) * ((p ^ m).totient : ℝ) := by
    rw [card_primChars_pow_succ hp hm, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have htot : ((p ^ (m + 1)).totient : ℝ) = (p : ℝ) * ((p ^ m).totient : ℝ) := by
    exact_mod_cast totient_prime_pow_succ_eq hp hm
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt]
  have hprim : ∑ χ ∈ primChars p (m + 1), ‖mellinLam p w χ‖ ^ 2 =
      ((p ^ (m + 1)).totient : ℝ) * (cTwoConst p w * ((1 + w ^ d₂) / (1 - w ^ d₂))) -
        ((p ^ m).totient : ℝ) * (cTwoConst p w * ((1 + w ^ d₁) / (1 - w ^ d₁))) := by
    change ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (m + 1)) => χ.IsPrimitive), _ = _
    linarith
  rw [hprim, hcard, htot]; field_simp [hpm1_ne, hφm_ne]

/-- **Exact covariance identity on primitive characters mod `p ^ (m + 1)`.** -/
theorem mellin_covariance_identity {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (f : (ZMod (p ^ m))ˣ → ℂ)
    (hE_pos : 0 < ∑ χ ∈ primChars p (m + 1), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2) :
    let P := primChars p (m + 1)
    let E := ∑ χ ∈ P, ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2
    let pM := fun χ => ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / E
    let mu := (P.card : ℝ)⁻¹ * ∑ χ ∈ P, ‖mellinLam p w χ‖ ^ 2
    let cov := ∑ χ ∈ P, (‖mellinLam p w χ‖ ^ 2 - mu) * (pM χ - (P.card : ℝ)⁻¹)
    (∑ χ ∈ P, ‖mellinFT (kpOp p c m hp hp_odd hc w f) χ‖ ^ 2) / (cTwoConst p w * E) =
      1 + (mu / cTwoConst p w - 1) + cov / cTwoConst p w := by
  intro P E pM mu cov
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast (Finset.nonempty_of_ne_empty fun he => by simp [P, he] at hE_pos).card_pos
  have hc2_pos : 0 < cTwoConst p w :=
    div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have hsum_pM : ∑ χ ∈ P, pM χ = 1 := by dsimp [pM]; rw [← Finset.sum_div]; exact div_self hE_pos.ne'
  have hcov_eq : cov = (∑ χ ∈ P, ‖mellinLam p w χ‖ ^ 2 * pM χ) - mu := by
    dsimp [cov]
    calc _ = (∑ χ ∈ P, ‖mellinLam p w χ‖ ^ 2 * pM χ) - (P.card : ℝ)⁻¹ * (∑ χ ∈ P, ‖mellinLam p w χ‖ ^ 2) -
            mu * (∑ χ ∈ P, pM χ) + (P.card : ℝ) * (mu * (P.card : ℝ)⁻¹) := by
          simp_rw [show ∀ χ, (‖mellinLam p w χ‖ ^ 2 - mu) * (pM χ - (P.card : ℝ)⁻¹) =
            ‖mellinLam p w χ‖ ^ 2 * pM χ - (P.card : ℝ)⁻¹ * ‖mellinLam p w χ‖ ^ 2 -
              mu * pM χ + mu * (P.card : ℝ)⁻¹ from fun _ => by ring]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]; ring
      _ = _ := by rw [hsum_pM]; dsimp [mu]; field_simp [hP_pos.ne']; ring
  have hlhs : (∑ χ ∈ P, ‖mellinFT (kpOp p c m hp hp_odd hc w f) χ‖ ^ 2) / E =
      ∑ χ ∈ P, ‖mellinLam p w χ‖ ^ 2 * pM χ := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun χ _ => ?_
    rw [mellin_factorisation_kp_eq_mw_comp_ec hp hp_odd hc hw0 hw1 f χ, norm_mul, mul_pow]
    dsimp [pM]; ring
  rw [show (∑ χ ∈ P, ‖mellinFT (kpOp p c m hp hp_odd hc w f) χ‖ ^ 2) / (cTwoConst p w * E) =
    ((∑ χ ∈ P, ‖mellinFT (kpOp p c m hp hp_odd hc w f) χ‖ ^ 2) / E) / cTwoConst p w by
      field_simp [hc2_pos.ne', hE_pos.ne'], hlhs, hcov_eq]
  field_simp [hc2_pos.ne']; ring

end

end CollatzAnalytic.PadicMellinFactorisationBase

/- APAF Bioinformatics | PadicMellinFactorisationBase.lean | Approved | 2026-12-29 -/
