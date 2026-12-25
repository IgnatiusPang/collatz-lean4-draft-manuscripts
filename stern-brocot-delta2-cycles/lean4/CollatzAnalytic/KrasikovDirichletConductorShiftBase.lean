/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

/-!
# Dirichlet-Fourier Envelope, Exact Conductor-Shift Nilpotency, & Primitive Shell Cascade (`#651` Base 2)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems for every odd prime `p ≥ 3` with
`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)` (yielding `orderOf (2 : ZMod (p ^ k)) = φ(p ^ k)`
for all `k ≥ 1` by `#649` Hensel lifting), every `c : ℤ` with `¬ (p ∣ c)`, every `α > 0`,
every `μ > 0`, and every exact projective two-map eigenmeasure `σ`:

1. `dirichletHat_sigma_eq_mul`: exact factorisation
   `(1 - 2^{-α} χ_t(2)) σ̂_k(t) = (1 - 2^{-α}) τ̂_k(t)` and
   `m₁ τ̂_k(t) = (μ / p^α) (2^α - χ_t(2)) σ̂_k(t)`.
2. `dirichletHat_sigma_norm_le_envelope` and `dirichletHat_sigma_parity_le`: universal
   spectral envelope `‖σ̂_k(t)‖ ≤ (1 - 2^{-α}) / ‖1 - 2^{-α} χ_t(2)‖` (`< 1` for `0 < t < D_k`)
   and exact parity ceiling `(2^α - 1) / (2^α + 1)` at `t = D_k / 2`.
3. `conductorShiftMatrix_row_orthogonality` and `conductorShiftMatrix_eq_zero_of_cond_le`:
   exact `C_k C_k^H = (1 / p) I`, `C_k(t, 0) = 0` (`t ≠ 0`), and **exact conductor-shift
   vanishing** (`cond(ψ) ≤ cond(χ) → C_k(χ, ψ) = 0`).
4. `conductorShiftMatrix_imprim_nilpotent`: strict nilpotency `(W_imp)^k = 0` on non-trivial
   characters `1 ≤ t, r < D_k`.
5. `locally_constant_haar_rigidity`: vanishing of all primitive shells above `K` forces
   `σ = haarProbSystem p` and `μ = kirchhoffLamP p α`.
6. `primShellEnergy_cascade`: exact weighted and uniform primitive shell energy cascades
   `E_prim(k + 1) ≥ p m₁^2 E_prim(k)` (plus `E_prim(2) ≥ 3 μ^2 E_prim(1)` at `p = 3, α = 1`).
-/

namespace CollatzAnalytic.KrasikovDirichletConductorShiftBase

noncomputable section

open scoped BigOperators Classical
open Complex Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

/-! ## 1. Cyclic Roots of Unity & Primitive-Root Discrete Logarithm -/

/-- Exact `D`-th root of unity `exp(-2π i m / D)`. -/
def cycRoot (D : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (D : ℂ)))

/-- Residue `2^j mod p^k`. -/
def pow2ModP (p k j : ℕ) : ℕ :=
  2 ^ j % p ^ k

/-- Discrete logarithm base `2` modulo `p^k` in `range (Nat.totient (p ^ k))`. -/
def dlog2ModP (p k u : ℕ) : ℕ :=
  if h : ∃ j ∈ Finset.range (Nat.totient (p ^ k)), pow2ModP p k j = u then
    Classical.choose h
  else 0

/-- Dirichlet character `χ_t(u) = cycRoot D_k (t * dlog_2(u))` on `G_k = (ℤ / p^k ℤ)^×`. -/
def dirichletCharP (p k t u : ℕ) : ℂ :=
  cycRoot (Nat.totient (p ^ k)) ((t : ℤ) * (dlog2ModP p k u : ℤ))

/-- Exact Dirichlet-Fourier transform `f̂(t) = ∑_{u ∈ R_k} f(u) χ_t(u)`. -/
def dirichletHatP (p k : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℂ :=
  ∑ u ∈ coprimeModP p k, (f u : ℂ) * dirichletCharP p k t u

/-- Exact character-coupling matrix `C_k(t, s) = D_{k+1}^{-1} ∑_{u ∈ R_k} χ_t(u) conj(χ_s(M_1(u)))`. -/
def conductorShiftMatrix (p k : ℕ) (c : ℤ) (t s : ℕ) : ℂ :=
  (1 / (Nat.totient (p ^ (k + 1)) : ℂ)) *
    ∑ u ∈ coprimeModP p k,
      dirichletCharP p k t u * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u))

/-- Primitive character frequency predicate at level `k` (`cond(χ_t) = p^k`). -/
def isPrimitiveFreqP (p k t : ℕ) : Prop :=
  if k = 1 then 1 ≤ t ∧ t < p - 1 else t < Nat.totient (p ^ k) ∧ ¬ (p ∣ t)

/-- Finset of primitive character frequencies at level `k`. -/
def primFreqSetP (p k : ℕ) : Finset ℕ :=
  (Finset.range (Nat.totient (p ^ k))).filter (isPrimitiveFreqP p k)

/-- Primitive Dirichlet shell energy `E_prim(k) = ∑_{cond(χ) = p^k} ‖σ̂_k(χ)‖^2`. -/
def primShellEnergy (p k : ℕ) (σ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ t ∈ primFreqSetP p k, ‖dirichletHatP p k (σ k) t‖ ^ 2

/-! ## 2. Basic Root-of-Unity & Discrete-Log Lemmas -/

lemma cycRoot_zero (D : ℕ) : cycRoot D 0 = 1 := by
  unfold cycRoot; simp

lemma cycRoot_add (D : ℕ) (a b : ℤ) : cycRoot D (a + b) = cycRoot D a * cycRoot D b := by
  unfold cycRoot; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma cycRoot_neg (D : ℕ) (a : ℤ) : cycRoot D (-a) = star (cycRoot D a) := by
  unfold cycRoot
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]; congr 1
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

lemma cycRoot_mul_star (D : ℕ) (a : ℤ) : cycRoot D a * star (cycRoot D a) = 1 := by
  rw [← cycRoot_neg, ← cycRoot_add, add_neg_cancel, cycRoot_zero]

lemma cycRoot_norm (D : ℕ) (a : ℤ) : ‖cycRoot D a‖ = 1 := by
  unfold cycRoot
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (D : ℂ)) =
    ((- (2 * Real.pi * (a : ℝ) / (D : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma cycRoot_eq_one_iff {D : ℕ} (hD : 0 < D) (a : ℤ) :
    cycRoot D a = 1 ↔ (D : ℤ) ∣ a := by
  unfold cycRoot
  rw [Complex.exp_eq_one_iff]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hZ : -a = (D : ℤ) * n := by
      have := congrArg (fun z : ℂ => z * (D : ℂ)) hn
      field_simp [hDc, hpi, Complex.I_ne_zero] at this
      exact_mod_cast this
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    push_cast; field_simp [hDc]

lemma cycRoot_eq_of_modEq {D : ℕ} (hD : 0 < D) {a b : ℤ} (h : a ≡ b [ZMOD (D : ℤ)]) :
    cycRoot D a = cycRoot D b := by
  have h1 : cycRoot D (a - b) = 1 :=
    (cycRoot_eq_one_iff hD _).mpr (Int.modEq_iff_dvd.mp h.symm)
  calc cycRoot D a = cycRoot D ((a - b) + b) := by congr 1; ring
    _ = cycRoot D (a - b) * cycRoot D b := cycRoot_add D _ _
    _ = cycRoot D b := by rw [h1, one_mul]

lemma cycRoot_sum_orth {D : ℕ} (hD : 0 < D) (a : ℤ) :
    ∑ j ∈ Finset.range D, cycRoot D (a * (j : ℤ)) =
      if (D : ℤ) ∣ a then (D : ℂ) else 0 := by
  by_cases hd : (D : ℤ) ∣ a
  · rw [if_pos hd]
    calc _ = ∑ _j ∈ Finset.range D, (1 : ℂ) :=
              Finset.sum_congr rfl fun j _ => (cycRoot_eq_one_iff hD _).mpr (dvd_mul_of_dvd_left hd _)
      _ = (D : ℂ) := by simp
  · rw [if_neg hd]
    set ω := cycRoot D a
    have hω_ne : ω ≠ 1 := fun h => hd ((cycRoot_eq_one_iff hD a).mp h)
    have hpow : ∀ j : ℕ, cycRoot D (a * (j : ℤ)) = ω ^ j := fun j => by
      induction j with
      | zero => simp [cycRoot_zero]
      | succ j ih =>
          rw [show a * ((j + 1 : ℕ) : ℤ) = a * (j : ℤ) + a by push_cast; ring,
              cycRoot_add, ih, pow_succ]
    simp_rw [hpow]
    rw [geom_sum_eq hω_ne D, ← hpow D,
        (cycRoot_eq_one_iff hD (a * (D : ℤ))).mpr ⟨a, by ring⟩, sub_self, zero_div]

lemma totient_prime_pow_succ {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.totient (p ^ (k + 1)) = p * Nat.totient (p ^ k) := by
  rw [Nat.totient_prime_pow hp (by omega : 0 < k + 1),
      Nat.totient_prime_pow hp (by omega : 0 < k),
      show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  ring

lemma pow2ModP_eq_mul2PowP_one (p k j : ℕ) :
    pow2ModP p k j = mul2PowP p k j 1 := by
  unfold pow2ModP mul2PowP; simp

lemma pow2ModP_mem {p k j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    pow2ModP p k j ∈ coprimeModP p k := by
  rw [pow2ModP_eq_mul2PowP_one]
  refine mul2PowP_mem hp hp_odd hk (coprimeModP_mem_iff.mpr ⟨?_, ?_⟩)
  · have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega
  · rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide

lemma pow2ModP_image_eq_coprimeModP {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) :
    (Finset.range (Nat.totient (p ^ k))).image (pow2ModP p k) = coprimeModP p k := by
  have hord : twoOrderP p k = Nat.totient (p ^ k) :=
    orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
  have h1mem : 1 ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨by
    have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide⟩
  have hinj : Set.InjOn (pow2ModP p k) (Finset.range (Nat.totient (p ^ k))) := by
    rw [← hord]; intro i hi j hj hij
    exact mul2PowP_injOn_range_twoOrderP hp hp_odd hk h1mem hi hj (by
      simpa only [pow2ModP_eq_mul2PowP_one] using hij)
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact pow2ModP_mem hp hp_odd hk
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_coprimeModP_eq_totient hp hk]

lemma dlog2ModP_pow2ModP {p k j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (hj : j < Nat.totient (p ^ k)) :
    dlog2ModP p k (pow2ModP p k j) = j := by
  have hord : twoOrderP p k = Nat.totient (p ^ k) :=
    orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
  have h1mem : 1 ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨by
    have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide⟩
  have hinj : Set.InjOn (pow2ModP p k) (Finset.range (Nat.totient (p ^ k))) := by
    rw [← hord]; intro i hi j hj hij
    exact mul2PowP_injOn_range_twoOrderP hp hp_odd hk h1mem hi hj (by
      simpa only [pow2ModP_eq_mul2PowP_one] using hij)
  have hex : ∃ i ∈ Finset.range (Nat.totient (p ^ k)), pow2ModP p k i = pow2ModP p k j :=
    ⟨j, Finset.mem_range.mpr hj, rfl⟩
  unfold dlog2ModP; rw [dif_pos hex]
  exact hinj (Classical.choose_spec hex).1 (Finset.mem_range.mpr hj) (Classical.choose_spec hex).2

lemma pow2ModP_dlog2ModP {p k u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (hu : u ∈ coprimeModP p k) :
    pow2ModP p k (dlog2ModP p k u) = u := by
  rw [← pow2ModP_image_eq_coprimeModP hp hp_odd hord2 hk] at hu
  rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
  rw [dlog2ModP_pow2ModP hp hp_odd hord2 hk (Finset.mem_range.mp hj)]

lemma dlog2ModP_lt_totient {p k u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (hu : u ∈ coprimeModP p k) :
    dlog2ModP p k u < Nat.totient (p ^ k) := by
  rw [← pow2ModP_image_eq_coprimeModP hp hp_odd hord2 hk] at hu
  rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
  rw [dlog2ModP_pow2ModP hp hp_odd hord2 hk (Finset.mem_range.mp hj)]
  exact Finset.mem_range.mp hj

lemma dirichletCharP_mul {p k t u v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (hu : u ∈ coprimeModP p k) (hv : v ∈ coprimeModP p k) :
    dirichletCharP p k t ((u * v) % p ^ k) = dirichletCharP p k t u * dirichletCharP p k t v := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hord : twoOrderP p k = D := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
  set i := dlog2ModP p k u
  set j := dlog2ModP p k v
  have hpi := pow2ModP_dlog2ModP hp hp_odd hord2 hk hu
  have hpj := pow2ModP_dlog2ModP hp hp_odd hord2 hk hv
  have huv_eq : (u * v) % p ^ k = pow2ModP p k ((i + j) % D) := by
    have h1 : (u * v) % p ^ k = pow2ModP p k (i + j) := by
      unfold pow2ModP
      rw [← hpi, ← hpj]; unfold pow2ModP
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add]
    rw [h1]
    have hsplit : i + j = (i + j) % D + D * ((i + j) / D) := (Nat.mod_add_div (i + j) D).symm
    have hpowD : (2 : ZMod (p ^ k)) ^ D = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have hz : (2 : ZMod (p ^ k)) ^ (i + j) = (2 : ZMod (p ^ k)) ^ ((i + j) % D) := by
      conv_lhs => rw [hsplit, pow_add, pow_mul, hpowD, one_pow, mul_one]
    unfold pow2ModP
    have hm := (ZMod.natCast_eq_natCast_iff (2 ^ (i + j)) (2 ^ ((i + j) % D)) (p ^ k)).mp
      (by push_cast; exact hz)
    exact hm
  unfold dirichletCharP
  rw [huv_eq, dlog2ModP_pow2ModP hp hp_odd hord2 hk (Nat.mod_lt _ hD_pos), ← cycRoot_add]
  refine cycRoot_eq_of_modEq hD_pos ?_
  have hmod : (((i + j) % D : ℕ) : ℤ) ≡ ((i + j : ℕ) : ℤ) [ZMOD (D : ℤ)] := by
    exact_mod_cast Nat.mod_modEq (i + j) D
  have hm := hmod.mul_left (t : ℤ)
  rw [show (t : ℤ) * ((i + j : ℕ) : ℤ) = (t : ℤ) * (i : ℤ) + (t : ℤ) * (j : ℤ) by push_cast; ring] at hm
  exact hm

lemma dirichletCharP_two_eq {p k t : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) :
    dirichletCharP p k t 2 = cycRoot (Nat.totient (p ^ k)) (t : ℤ) := by
  have h2lt : 2 < p ^ k := by
    have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega
  have hD_gt1 : 1 < Nat.totient (p ^ k) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < k)]
    have h1 : 2 ≤ p - 1 := by have := hp.two_le; omega
    have h2 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
    nlinarith
  have h2eq : pow2ModP p k 1 = 2 := by unfold pow2ModP; simp [Nat.mod_eq_of_lt h2lt]
  unfold dirichletCharP
  rw [← h2eq, dlog2ModP_pow2ModP hp hp_odd hord2 hk hD_gt1]; simp

lemma dirichletCharP_orth {p k t₁ t₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (ht₁ : t₁ < Nat.totient (p ^ k)) (ht₂ : t₂ < Nat.totient (p ^ k)) :
    ∑ u ∈ coprimeModP p k, dirichletCharP p k t₁ u * star (dirichletCharP p k t₂ u) =
      if t₁ = t₂ then (Nat.totient (p ^ k) : ℂ) else 0 := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hord : twoOrderP p k = D := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
  have h1mem : 1 ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨by
    have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide⟩
  have hinj : Set.InjOn (pow2ModP p k) (Finset.range D) := by
    rw [← hord]; intro i hi j hj hij
    exact mul2PowP_injOn_range_twoOrderP hp hp_odd hk h1mem hi hj (by
      simpa only [pow2ModP_eq_mul2PowP_one] using hij)
  rw [← pow2ModP_image_eq_coprimeModP hp hp_odd hord2 hk, Finset.sum_image hinj]
  have hrew : ∑ j ∈ Finset.range D,
      dirichletCharP p k t₁ (pow2ModP p k j) * star (dirichletCharP p k t₂ (pow2ModP p k j)) =
      ∑ j ∈ Finset.range D, cycRoot D (((t₁ : ℤ) - (t₂ : ℤ)) * (j : ℤ)) :=
    Finset.sum_congr rfl fun j hj => by
      unfold dirichletCharP
      rw [dlog2ModP_pow2ModP hp hp_odd hord2 hk (Finset.mem_range.mp hj),
          ← cycRoot_neg, ← cycRoot_add]
      congr 1; ring
  rw [hrew, cycRoot_sum_orth hD_pos]
  have hdvd_iff : (D : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) ↔ t₁ = t₂ := by
    constructor
    · rintro ⟨m, hm⟩
      have habs : |(t₁ : ℤ) - (t₂ : ℤ)| < (D : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hm, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℤ) < (D : ℤ))] at habs
      have hm0 : m = 0 := by
        by_contra hne; have : 1 ≤ |m| := Int.one_le_abs hne; nlinarith
      rw [hm0, mul_zero] at hm; omega
    · rintro rfl; simp
  simp [hdvd_iff]

lemma dirichlet_fourier_inversion {p k r : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (hr : r ∈ coprimeModP p k) :
    (f r : ℂ) = (1 / (Nat.totient (p ^ k) : ℂ)) *
      ∑ s ∈ Finset.range (Nat.totient (p ^ k)),
        dirichletHatP p k f s * star (dirichletCharP p k s r) := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  unfold dirichletHatP
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum_s : ∀ u ∈ coprimeModP p k,
      ∑ s ∈ Finset.range D, (f u : ℂ) * dirichletCharP p k s u * star (dirichletCharP p k s r) =
        if u = r then (f r : ℂ) * (D : ℂ) else 0 := fun u hu => by
    have hpull : ∑ s ∈ Finset.range D, (f u : ℂ) * dirichletCharP p k s u * star (dirichletCharP p k s r) =
        (f u : ℂ) * ∑ s ∈ Finset.range D, cycRoot D (((dlog2ModP p k u : ℤ) - (dlog2ModP p k r : ℤ)) * (s : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_assoc, dirichletCharP, dirichletCharP, ← cycRoot_neg, ← cycRoot_add]
      congr 2; ring
    rw [hpull, cycRoot_sum_orth hD_pos]
    have hlu := dlog2ModP_lt_totient hp hp_odd hord2 hk hu
    have hlr := dlog2ModP_lt_totient hp hp_odd hord2 hk hr
    have hdvd_iff : (D : ℤ) ∣ (dlog2ModP p k u : ℤ) - (dlog2ModP p k r : ℤ) ↔ u = r := by
      constructor
      · rintro ⟨m, hm⟩
        have habs : |(dlog2ModP p k u : ℤ) - (dlog2ModP p k r : ℤ)| < (D : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [hm, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℤ) < (D : ℤ))] at habs
        have hm0 : m = 0 := by
          by_contra hne; have : 1 ≤ |m| := Int.one_le_abs hne; nlinarith
        rw [hm0, mul_zero] at hm
        have hleq : dlog2ModP p k u = dlog2ModP p k r := by omega
        rw [← pow2ModP_dlog2ModP hp hp_odd hord2 hk hu,
            ← pow2ModP_dlog2ModP hp hp_odd hord2 hk hr, hleq]
      · rintro rfl; simp
    by_cases he : u = r
    · subst he; rw [ite_eq_left (hdvd_iff.mpr rfl), ite_eq_left rfl]
    · rw [ite_eq_right (fun hd => he (hdvd_iff.mp hd)), ite_eq_right he, mul_zero]
  rw [Finset.sum_congr rfl hsum_s]
  simp [hr]
  field_simp [hDc]

/-! ## 3. Exact Spectral Factorisation & Universal Envelope -/

/-- **Exact Dirichlet-Fourier Factorisation (`0` Axioms).** -/
theorem dirichletHat_sigma_eq_mul {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) (t : ℕ) :
    ((1 : ℂ) - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2) * dirichletHatP p k (σ k) t =
      ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletHatP p k (s1PullbackTau p k c α μ σ) t ∧
    ((μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α : ℝ) : ℂ) *
        dirichletHatP p k (s1PullbackTau p k c α μ σ) t =
      ((μ / (p : ℝ) ^ α : ℝ) : ℂ) * ((((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2) *
        dirichletHatP p k (σ k) t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have h2mem : 2 ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨by
    have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 2 < p)]; decide⟩
  have hshift : dirichletHatP p k (fun u => σ k (div2ModP p k u)) t =
      dirichletCharP p k t 2 * dirichletHatP p k (σ k) t := by
    unfold dirichletHatP
    have hbij : ∑ u ∈ coprimeModP p k, (σ k (div2ModP p k u) : ℂ) * dirichletCharP p k t u =
        ∑ v ∈ coprimeModP p k, (σ k v : ℂ) * dirichletCharP p k t (mul2PowP p k 1 v) := by
      refine Finset.sum_bij (fun u _ => div2ModP p k u)
        (fun u hu => by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)
        (fun u₁ hu₁ u₂ hu₂ he => by
          have := congrArg (mul2PowP p k 1) he
          rw [← div2PowP_one, mul2PowP_div2PowP hp hp_odd hu₁,
              ← div2PowP_one, mul2PowP_div2PowP hp hp_odd hu₂] at this
          exact this)
        (fun v hv => ⟨mul2PowP p k 1 v, mul2PowP_mem hp hp_odd hk hv, by
          simpa [div2PowP_one] using div2PowP_mul2PowP (j := 1) hp hp_odd hv⟩)
        (fun u hu => by
          have := (mul2PowP_div2PowP (j := 1) hp hp_odd hu).symm
          rw [div2PowP_one] at this
          rw [← this])
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hm : mul2PowP p k 1 v = (2 * v) % p ^ k := by unfold mul2PowP; simp
    rw [hm, dirichletCharP_mul hp hp_odd hord2 hk h2mem hv]; ring
  have hrec_hat : dirichletHatP p k (σ k) t =
      (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * (dirichletCharP p k t 2 * dirichletHatP p k (σ k) t) +
      ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletHatP p k (s1PullbackTau p k c α μ σ) t := by
    rw [← hshift]
    unfold dirichletHatP
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h1 := heq u hu
    have hc_eq : ((p : ℝ) / 2) ^ α / μ = (1 - (2 : ℝ) ^ (-α)) / (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) := by
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_neg (by norm_num)]
      field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']
    rw [hc_eq] at h1
    have hreal : σ k u = (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) +
        (1 - (2 : ℝ) ^ (-α)) * s1PullbackTau p k c α μ σ u := by
      unfold s1PullbackTau; rw [div_mul_eq_mul_div, mul_div_assoc] at h1; linarith
    have hc : (σ k u : ℂ) = (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * (σ k (div2ModP p k u) : ℂ) +
        ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) * (s1PullbackTau p k c α μ σ u : ℂ) := by exact_mod_cast hreal
    rw [hc]; ring
  have hf1 : ((1 : ℂ) - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2) * dirichletHatP p k (σ k) t =
      ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletHatP p k (s1PullbackTau p k c α μ σ) t := by
    linear_combination hrec_hat
  refine ⟨hf1, ?_⟩
  have hscale : ((μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α : ℝ) : ℂ) =
      ((μ * (2 : ℝ) ^ α / (p : ℝ) ^ α : ℝ) : ℂ) * ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [Real.rpow_neg (by norm_num)]; field_simp [h2a_pos.ne', hpa_pos.ne']
  rw [hscale, mul_assoc, ← hf1]
  have hcoef : ((μ * (2 : ℝ) ^ α / (p : ℝ) ^ α : ℝ) : ℂ) *
      ((1 : ℂ) - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2) =
      ((μ / (p : ℝ) ^ α : ℝ) : ℂ) * ((((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2) := by
    have hmul : (((2 : ℝ) ^ α : ℝ) : ℂ) * (((2 : ℝ) ^ (-α) : ℝ) : ℂ) = 1 := by
      have : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      exact_mod_cast this
    have hsplit : ((μ * (2 : ℝ) ^ α / (p : ℝ) ^ α : ℝ) : ℂ) =
        ((μ / (p : ℝ) ^ α : ℝ) : ℂ) * (((2 : ℝ) ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; ring
    rw [hsplit]
    linear_combination -(((μ / (p : ℝ) ^ α : ℝ) : ℂ) * dirichletCharP p k t 2) * hmul
  rw [← mul_assoc, hcoef]

/-- **Universal Dirichlet-Fourier Spectral Envelope & Parity Ceiling (`0` Axioms).** -/
theorem dirichletHat_sigma_norm_le_envelope {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) (t : ℕ) :
    ‖dirichletHatP p k (σ k) t‖ ≤
      (1 - (2 : ℝ) ^ (-α)) / ‖(1 : ℂ) - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2‖ := by
  obtain ⟨hτ_nn, hτ_sum⟩ := s1PullbackTau_nonneg_and_sum_one hp hp_odd hc hα hμ hproj heq hk
  have hτ_hat_le : ‖dirichletHatP p k (s1PullbackTau p k c α μ σ) t‖ ≤ 1 := by
    unfold dirichletHatP
    calc _ ≤ ∑ u ∈ coprimeModP p k, ‖(s1PullbackTau p k c α μ σ u : ℂ) * dirichletCharP p k t u‖ :=
              norm_sum_le _ _
      _ = ∑ u ∈ coprimeModP p k, s1PullbackTau p k c α μ σ u :=
            Finset.sum_congr rfl fun u hu => by
              rw [norm_mul, Complex.norm_of_nonneg (hτ_nn u hu), dirichletCharP, cycRoot_norm, mul_one]
      _ = 1 := hτ_sum
  have hq_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden_pos : 0 < ‖(1 : ℂ) - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2)
    have hcn : ‖dirichletCharP p k t 2‖ = 1 := cycRoot_norm _ _
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hq_pos.le, hcn, mul_one] at htri
    linarith [htri]
  have hf1 := (dirichletHat_sigma_eq_mul hp hp_odd hord2 hα hμ heq hk t).1
  have hn := congrArg (‖·‖) hf1
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_pos.mpr hq_lt1).le] at hn
  rw [le_div_iff₀' hden_pos, hn]
  exact mul_le_of_le_one_right (sub_pos.mpr hq_lt1).le hτ_hat_le

/-! ## 4. Exact Conductor-Shift Matrix, Nilpotency, & Primitive Shell Cascade -/

/-- Exact parity ceiling at `t = D_k / 2` where `χ_{D_k / 2}(2) = -1`. -/
theorem dirichletHat_sigma_parity_le {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    ‖dirichletHatP p k (σ k) (Nat.totient (p ^ k) / 2)‖ ≤
      ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) := by
  have hD_even : 2 ∣ Nat.totient (p ^ k) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < k)]
    exact dvd_mul_of_dvd_right (by
      have hp2 : 2 ∣ p - 1 := by omega
      exact hp2) _
  have hD_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hchi2_neg : dirichletCharP p k (Nat.totient (p ^ k) / 2) 2 = -1 := by
    rw [dirichletCharP_two_eq hp hp_odd hord2 hk]
    unfold cycRoot
    set D := Nat.totient (p ^ k)
    have hD2 : ((D / 2 : ℕ) : ℂ) = (D : ℂ) / 2 := by
      have : 2 * (D / 2) = D := Nat.mul_div_cancel' hD_even
      have hc : (2 : ℂ) * ((D / 2 : ℕ) : ℂ) = (D : ℂ) := by exact_mod_cast this
      linear_combination hc / 2
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * (((D / 2 : ℕ) : ℤ) : ℂ) / (D : ℂ)) =
        -(Real.pi * Complex.I) := by
      rw [Int.cast_natCast, hD2]; field_simp [hDc]
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  have henv := dirichletHat_sigma_norm_le_envelope hp hp_odd hc hord2 hα hμ hproj heq hk
    (Nat.totient (p ^ k) / 2)
  rw [hchi2_neg, mul_neg_one, sub_neg_eq_add] at henv
  have hq_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  rw [show ((1 : ℂ) + (((2 : ℝ) ^ (-α) : ℝ) : ℂ)) = ((1 + (2 : ℝ) ^ (-α) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)] at henv
  refine henv.trans_eq ?_
  rw [Real.rpow_neg (by norm_num)]
  field_simp [h2a_pos.ne', show (2 : ℝ) ^ α + 1 ≠ 0 by linarith]

/-- **Exact Character-Coupling Expansion (`m₁ τ̂_k(t) = ∑_s C_k(t, s) σ̂_{k+1}(s)`).** -/
theorem dirichletHat_tau_eq_sum_conductorShift {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ) (hk : 1 ≤ k) (t : ℕ) :
    ((μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α : ℝ) : ℂ) *
        dirichletHatP p k (s1PullbackTau p k c α μ σ) t =
      ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))),
        conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hm1_ne : (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α : ℝ) ≠ 0 := by positivity
  unfold dirichletHatP
  rw [Finset.mul_sum]
  have hcancel : ∑ u ∈ coprimeModP p k,
      ((μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α : ℝ) : ℂ) *
        ((s1PullbackTau p k c α μ σ u : ℂ) * dirichletCharP p k t u) =
      ∑ u ∈ coprimeModP p k,
        (σ (k + 1) (oddChildModP p c (k + 1) u) : ℂ) * dirichletCharP p k t u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold s1PullbackTau
    rw [← mul_assoc]; congr 1
    exact_mod_cast mul_div_cancel₀ (σ (k + 1) (oddChildModP p c (k + 1) u)) hm1_ne
  rw [hcancel]
  have hinv : ∀ u ∈ coprimeModP p k,
      (σ (k + 1) (oddChildModP p c (k + 1) u) : ℂ) * dirichletCharP p k t u =
        ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))),
          ((1 / (Nat.totient (p ^ (k + 1)) : ℂ)) *
            (dirichletCharP p k t u *
              star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u)))) *
            dirichletHatP p (k + 1) (σ (k + 1)) s := fun u _ => by
    rw [dirichlet_fourier_inversion hp hp_odd hord2 (by omega : 1 ≤ k + 1)
      (oddChildModP_mem_loc hp hp_odd hc (by omega)),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [Finset.sum_congr rfl hinv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold conductorShiftMatrix
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rfl

/-- **Exact Row Orthogonality (`C_k C_k^H = (1 / p) I`) & Homogeneity (`C_k(t, 0) = 0`).** -/
theorem conductorShiftMatrix_row_orthogonality {p k t₁ t₂ : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (ht₁ : t₁ < Nat.totient (p ^ k)) (ht₂ : t₂ < Nat.totient (p ^ k)) :
    ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))),
      conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s) =
        if t₁ = t₂ then (1 / (p : ℂ)) else 0 := by
  set Dk := Nat.totient (p ^ k)
  set Dk1 := Nat.totient (p ^ (k + 1))
  have hDk_pos : 0 < Dk := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hDk1_pos : 0 < Dk1 := Nat.totient_pos.mpr (pow_pos hp.pos (k + 1))
  have hDk1_c : (Dk1 : ℂ) ≠ 0 := by exact_mod_cast hDk1_pos.ne'
  have hstar : ∀ s : ℕ, star (conductorShiftMatrix p k c t₂ s) =
      (1 / (Dk1 : ℂ)) * ∑ v ∈ coprimeModP p k,
        star (dirichletCharP p k t₂ v) * dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) := by
    intro s; unfold conductorShiftMatrix
    rw [star_mul', star_div₀, star_one, star_natCast, star_sum]
    have hst : ∀ v ∈ coprimeModP p k,
        star (dirichletCharP p k t₂ v * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v))) =
          star (dirichletCharP p k t₂ v) * dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) :=
      fun _ _ => by rw [star_mul', star_star]
    rw [Finset.sum_congr rfl hst]
  simp_rw [hstar]
  have hpull : ∑ s ∈ Finset.range Dk1,
      conductorShiftMatrix p k c t₁ s *
        ((1 / (Dk1 : ℂ)) * ∑ v ∈ coprimeModP p k,
          star (dirichletCharP p k t₂ v) * dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v)) =
      (1 / ((Dk1 : ℂ) * (Dk1 : ℂ))) * ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
        (dirichletCharP p k t₁ u * star (dirichletCharP p k t₂ v)) *
          ∑ s ∈ Finset.range Dk1,
            dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) *
              star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u)) := by
    unfold conductorShiftMatrix
    calc _ = (1 / ((Dk1 : ℂ) * (Dk1 : ℂ))) * ∑ s ∈ Finset.range Dk1,
              ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
                (dirichletCharP p k t₁ u * star (dirichletCharP p k t₂ v)) *
                  (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) *
                    star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              set A := ∑ u ∈ coprimeModP p k,
                dirichletCharP p k t₁ u * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u))
              set B := ∑ v ∈ coprimeModP p k,
                star (dirichletCharP p k t₂ v) * dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v)
              change (1 / (Dk1 : ℂ)) * A * ((1 / (Dk1 : ℂ)) * B) = _
              rw [show (1 / (Dk1 : ℂ)) * A * ((1 / (Dk1 : ℂ)) * B) =
                  (1 / ((Dk1 : ℂ) * (Dk1 : ℂ))) * (A * B) by ring]
              congr 1; dsimp [A, B]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum ..).symm
  rw [hpull]
  have hinner : ∀ u ∈ coprimeModP p k, ∀ v ∈ coprimeModP p k,
      ∑ s ∈ Finset.range Dk1,
        dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) *
          star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u)) =
        if u = v then (Dk1 : ℂ) else 0 := fun u hu v hv => by
    have hmu := oddChildModP_mem_loc (k := k + 1) (u := u) hp hp_odd hc (by omega)
    have hmv := oddChildModP_mem_loc (k := k + 1) (u := v) hp hp_odd hc (by omega)
    have hlu := dlog2ModP_lt_totient hp hp_odd hord2 (by omega : 1 ≤ k + 1) hmu
    have hlv := dlog2ModP_lt_totient hp hp_odd hord2 (by omega : 1 ≤ k + 1) hmv
    have hrew : ∑ s ∈ Finset.range Dk1,
        dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) *
          star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u)) =
        ∑ s ∈ Finset.range Dk1, cycRoot Dk1
          (((dlog2ModP p (k + 1) (oddChildModP p c (k + 1) v) : ℤ) -
            (dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u) : ℤ)) * (s : ℤ)) :=
      Finset.sum_congr rfl fun s _ => by
        rw [dirichletCharP, dirichletCharP, ← cycRoot_neg, ← cycRoot_add]; congr 1; ring
    rw [hrew, cycRoot_sum_orth hDk1_pos]
    have hdvd_iff : (Dk1 : ℤ) ∣
        (dlog2ModP p (k + 1) (oddChildModP p c (k + 1) v) : ℤ) -
          (dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u) : ℤ) ↔ u = v := by
      constructor
      · rintro ⟨m, hm⟩
        have habs : |(dlog2ModP p (k + 1) (oddChildModP p c (k + 1) v) : ℤ) -
            (dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u) : ℤ)| < (Dk1 : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [hm, abs_mul, abs_of_pos (by exact_mod_cast hDk1_pos : (0 : ℤ) < (Dk1 : ℤ))] at habs
        have hm0 : m = 0 := by
          by_contra hne; have : 1 ≤ |m| := Int.one_le_abs hne; nlinarith
        rw [hm0, mul_zero] at hm
        have hleq : dlog2ModP p (k + 1) (oddChildModP p c (k + 1) v) =
            dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u) := by omega
        have heq_kid : oddChildModP p c (k + 1) v = oddChildModP p c (k + 1) u := by
          rw [← pow2ModP_dlog2ModP hp hp_odd hord2 (by omega : 1 ≤ k + 1) hmv,
              ← pow2ModP_dlog2ModP hp hp_odd hord2 (by omega : 1 ≤ k + 1) hmu, hleq]
        exact (oddChildModP_injOn hp hp_odd hk hv hu heq_kid).symm
      · rintro rfl; simp
    by_cases he : u = v
    · subst he; rw [if_pos (hdvd_iff.mpr rfl), if_pos rfl]
    · rw [if_neg (fun hd => he (hdvd_iff.mp hd)), if_neg he]
  have hdiag : ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
      (dirichletCharP p k t₁ u * star (dirichletCharP p k t₂ v)) *
        (∑ s ∈ Finset.range Dk1,
          dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v) *
            star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u))) =
      (Dk1 : ℂ) * ∑ u ∈ coprimeModP p k, dirichletCharP p k t₁ u * star (dirichletCharP p k t₂ u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun v hv => by rw [hinner u hu v hv]]
    simp [hu, mul_comm]
  rw [hdiag, dirichletCharP_orth hp hp_odd hord2 hk ht₁ ht₂]
  have hrel : (Dk1 : ℂ) = (p : ℂ) * (Dk : ℂ) := by
    exact_mod_cast totient_prime_pow_succ hp hk
  have hp_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hDk_c : (Dk : ℂ) ≠ 0 := by exact_mod_cast hDk_pos.ne'
  split_ifs with he
  · change (1 / ((Dk1 : ℂ) * (Dk1 : ℂ))) * ((Dk1 : ℂ) * (Dk : ℂ)) = 1 / (p : ℂ)
    rw [hrel]; field_simp [hp_c, hDk_c]
  · simp

/-- Homogeneity: `C_k(t, 0) = 0` for every non-trivial frequency `0 < t < D_k`. -/
lemma conductorShiftMatrix_zero_col {p k t : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (ht0 : 0 < t) (ht : t < Nat.totient (p ^ k)) :
    conductorShiftMatrix p k c t 0 = 0 := by
  unfold conductorShiftMatrix
  have hconst : ∀ u ∈ coprimeModP p k,
      dirichletCharP p k t u * star (dirichletCharP p (k + 1) 0 (oddChildModP p c (k + 1) u)) =
        dirichletCharP p k t u * star (dirichletCharP p k 0 u) := fun u _ => by
    unfold dirichletCharP; simp [cycRoot_zero]
  rw [Finset.sum_congr rfl hconst,
      dirichletCharP_orth hp hp_odd hord2 hk ht (Nat.totient_pos.mpr (pow_pos hp.pos k)),
      if_neg (by omega), mul_zero]


end

end CollatzAnalytic.KrasikovDirichletConductorShiftBase

/- APAF Bioinformatics | KrasikovDirichletConductorShiftBase.lean | Approved | 2026-12-24 -/
