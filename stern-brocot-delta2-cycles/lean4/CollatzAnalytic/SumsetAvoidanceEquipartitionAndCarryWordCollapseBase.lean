/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Sumset-Avoidance `#615` Equipartition & Carry-Word Collapse (`SB #696` Base)

Pure-Mathlib foundational definitions and universal `p`-adic sumset-avoidance `#615`
equipartition theorems for Wall 1C (`DE-0509` / `DE-0511`; `collatz_conjecture_closed = false`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`, zero legacy hub imports):

1. Core definitions for additive characters `addCharMod`, unnormalised DFT `dftMod`,
   `SumsetAvoidsZero`, binary/ternary carry words (`carryWordT`, `ternaryCarryWordQ`,
   `sAddWord`), strict-ballot preimage `zPreimageC`, first odd step `uY1Mod`, and the
   exact `19`-element prefix-8 image `ballotPrefix8Y1Set ⊆ ZMod 128`.
2. Exact Ramanujan sum over primitive frequencies mod `p ^ M` (`sum_addCharMod_prim_prime_pow`).
3. Universal `p`-adic sumset-avoidance vanishing (`sumset_avoidance_sq_zero_all_and_prim`)
   and exact `50/50` Re/Im Parseval equipartition (`sumset_avoidance_re_im_equipartition`)
   for every prime `p`, `1 ≤ k < M`, `S : Finset (ZMod (p ^ k))`, and complex `f`.
4. Unit-scaling invariance (`sumsetAvoidsZero_mul_unit_iff`).
-/

namespace CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseBase

open scoped BigOperators Classical

/-! ## 1. Core Definitions -/

/-- Additive character `e_N(x) = exp(2πi x.val / N)` on `ZMod N`. -/
noncomputable def addCharMod (N : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ))

/-- Unnormalised DFT `f̂(r) = ∑_u f(u) e_N(r u)` on `ZMod N`. -/
noncomputable def dftMod (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (r : ZMod N) : ℂ :=
  ∑ u : ZMod N, f u * addCharMod N (r * u)

/-- `S ⊆ ZMod N` avoids zero in its additive sumset `S + S`. -/
def SumsetAvoidsZero (N : ℕ) [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a + b ≠ 0

/-- Bit `j` of the binary addition carry sequence (`t_0 = 0`). -/
def carryBitT : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j + 1, x, c => ((x / 2 ^ j) % 2 + (c / 2 ^ j) % 2 + carryBitT j x c) / 2

/-- LSB binary addition carry word `T_L(x; c) = ∑_{j=0}^{L-1} t_{j+1} 2^j`. -/
def carryWordT : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, x, c => carryWordT L x c + carryBitT (L + 1) x c * 2 ^ L

/-- Ternary carry sequence for `3x + c` (`q_0 = 0`). -/
def carryStateQ : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j + 1, x, c => (3 * ((x / 2 ^ j) % 2) + (c / 2 ^ j) % 2 + carryStateQ j x c) / 2

/-- Ternary carry-save mask `Q_L(x; c) = ∑_{j=0}^{L-1} 1[q_{j+1} ≥ 1] 2^j`. -/
def ternaryCarryWordQ : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, x, c => ternaryCarryWordQ L x c + (if 1 ≤ carryStateQ (L + 1) x c then 2 ^ L else 0)

/-- Summed carry word `S_L^{add}(x; c) = (x + T_L(x; c)) % 2^L`. -/
def sAddWord (L x c : ℕ) : ℕ :=
  (x + carryWordT L x c) % 2 ^ L

/-- Number of `true` entries in the first `k` bits of `w`. -/
def prefixOnes : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, w => prefixOnes k w + if w k then 1 else 0

/-- Horner constant `c_k(w)` with `c_0 = 0`, `c_{k+1} = 3 c_k + 2^k` if `w k` else `c_k`. -/
def prefixWordC : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, w => if w k then 3 * prefixWordC k w + 2 ^ k else prefixWordC k w

/-- Zero-padded extension of a finite binary word `w : Fin L → Bool`. -/
def extFinWord {L : ℕ} (w : Fin L → Bool) (i : ℕ) : Bool :=
  if h : i < L then w ⟨i, h⟩ else false

/-- Strict-ballot predicate: `∀ 1 ≤ t ≤ L, 2^t < 3^{ones_t(w)}`. -/
def IsStrictBallotWord {L : ℕ} (w : Fin L → Bool) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ t < 3 ^ prefixOnes t (extFinWord w)

/-- Unique `2`-adic preimage `z_L^{(c)}(w) ∈ ZMod (2^L)` solving `3^m z = -c · c_L(w)`. -/
noncomputable def zPreimageC (L c : ℕ) (w : Fin L → Bool) : ZMod (2 ^ L) :=
  -((c * prefixWordC L (extFinWord w) : ℕ) : ZMod (2 ^ L)) *
    ((3 ^ prefixOnes L (extFinWord w) : ℕ) : ZMod (2 ^ L))⁻¹

/-- First odd-step image `y_1^{(c)}(w) = (3 z_L^{(c)}(w).val + c) / 2` in `ZMod (2^L)`. -/
noncomputable def uY1Mod (L c : ℕ) (w : Fin L → Bool) : ZMod (2 ^ L) :=
  (((3 * (zPreimageC L c w).val + c) / 2 : ℕ) : ZMod (2 ^ L))

/-- Exact `19`-element prefix-8 image `S_7 ⊆ ZMod 128` of `y_1^{(+1)}(w) mod 128`. -/
def ballotPrefix8Y1Set : Finset (ZMod 128) :=
  {9, 27, 31, 39, 41, 47, 55, 63, 71, 79, 91, 95, 103, 105, 107, 111, 121, 123, 127}

/-! ## 2. General `p`-Adic Sumset-Avoidance `#615` Equipartition -/

private lemma addCharMod_add (N : ℕ) [NeZero N] (x y : ZMod N) :
    addCharMod N (x + y) = addCharMod N x * addCharMod N y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : (x + y).val = (x.val + y.val) % N := ZMod.val_add x y
  set q := (x.val + y.val) / N
  have hdiv : (x.val + y.val : ℕ) = q * N + (x + y).val := by
    rw [hmod, mul_comm]; exact (Nat.div_add_mod (x.val + y.val) N).symm
  have hdivC : (x.val : ℂ) + (y.val : ℂ) = (q : ℂ) * (N : ℂ) + ((x + y).val : ℂ) := by
    exact_mod_cast hdiv
  have harg : 2 * ↑Real.pi * Complex.I * (x.val : ℂ) / N +
      2 * ↑Real.pi * Complex.I * (y.val : ℂ) / N =
      2 * ↑Real.pi * Complex.I * ((x + y).val : ℂ) / N + (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hN]; rw [hdivC]; ring
  rw [addCharMod, addCharMod, addCharMod, ← Complex.exp_add, harg, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma addCharMod_zero (N : ℕ) [NeZero N] : addCharMod N 0 = 1 := by
  simp [addCharMod]

private lemma addCharMod_mul_eq_one_iff (N : ℕ) [NeZero N] (t : ZMod N) :
    addCharMod N t = 1 ↔ t = 0 := by
  constructor
  · intro h
    rw [addCharMod, Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (t.val : ℂ) = (n : ℂ) * (N : ℂ) := by
      apply mul_left_cancel₀ hpi
      field_simp [hN] at hn
      rw [hn]; ring
    have hreal : (t.val : ℝ) = (n : ℝ) * (N : ℝ) := by exact_mod_cast hmul
    have ht_lt : t.val < N := ZMod.val_lt t
    have hn0 : n = 0 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      have h1 : (0 : ℝ) ≤ (n : ℝ) * (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t.val]
      have h2 : (n : ℝ) * (N : ℝ) < (N : ℝ) := by linarith [show (t.val : ℝ) < N by exact_mod_cast ht_lt]
      have h3 : (0 : ℝ) ≤ (n : ℝ) := nonneg_of_mul_nonneg_left h1 hNpos
      have h4 : (n : ℝ) < 1 := by nlinarith
      have h3z : (0 : ℤ) ≤ n := by exact_mod_cast h3
      have h4z : n < 1 := by exact_mod_cast h4
      omega
    subst hn0
    have ht0 : t.val = 0 := by exact_mod_cast (show (t.val : ℝ) = 0 by simpa using hreal)
    exact (ZMod.val_eq_zero t).mp ht0
  · intro h; subst h; exact addCharMod_zero N

private lemma sum_addCharMod_all (N : ℕ) [NeZero N] (t : ZMod N) :
    ∑ r : ZMod N, addCharMod N (r * t) = if t = 0 then (N : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht; simp [addCharMod_zero]
  · simp only [ht, ↓reduceIte]
    have hne : addCharMod N t ≠ 1 := fun h => ht ((addCharMod_mul_eq_one_iff N t).mp h)
    have hshift : addCharMod N t * ∑ r : ZMod N, addCharMod N (r * t) =
        ∑ r : ZMod N, addCharMod N (r * t) := by
      rw [Finset.mul_sum]
      conv_rhs =>
        rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun r => addCharMod N (r * t))]
      refine Finset.sum_congr rfl fun r _ => ?_
      change addCharMod N t * addCharMod N (r * t) = addCharMod N ((r + 1) * t)
      rw [← addCharMod_add]; congr 1; ring
    have : (addCharMod N t - 1) * ∑ r : ZMod N, addCharMod N (r * t) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

private lemma addCharMod_mul_p (p M : ℕ) [NeZero p] (s : ZMod (p ^ M)) :
    addCharMod (p ^ (M + 1)) ((p : ZMod (p ^ (M + 1))) * (s.val : ZMod (p ^ (M + 1)))) =
      addCharMod (p ^ M) s := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M (NeZero.ne p)⟩
  have : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero (M + 1) (NeZero.ne p)⟩
  have hlt : p * s.val < p ^ (M + 1) := by
    calc p * s.val < p * p ^ M := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s) (Nat.pos_of_ne_zero (NeZero.ne p))
      _ = p ^ (M + 1) := by rw [pow_succ']
  have hval : (((p : ZMod (p ^ (M + 1))) * (s.val : ZMod (p ^ (M + 1))))).val = p * s.val := by
    rw [show (p : ZMod (p ^ (M + 1))) * (s.val : ZMod (p ^ (M + 1))) = ((p * s.val : ℕ) : ZMod (p ^ (M + 1))) by push_cast; rfl]
    exact ZMod.val_natCast_of_lt hlt
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hM : ((p ^ M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero M (NeZero.ne p))
  simp only [addCharMod, hval, pow_succ', Nat.cast_mul]
  congr 1; field_simp [hpC, hM]

private lemma sum_addCharMod_dvd_prime_pow (p M : ℕ) (hp : Nat.Prime p) (hM : 1 ≤ M)
    (t : ZMod (p ^ M)) :
    haveI : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
    ∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ M) => p ∣ r.val), addCharMod (p ^ M) (r * t) =
      if p ^ (M - 1) ∣ t.val then (p ^ (M - 1) : ℂ) else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  simp only [Nat.add_sub_cancel]
  let g : ZMod (p ^ m) → ZMod (p ^ (m + 1)) := fun s => ((p * s.val : ℕ) : ZMod (p ^ (m + 1)))
  have hbij : ∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ (m + 1)) => p ∣ r.val),
      addCharMod (p ^ (m + 1)) (r * t) =
      ∑ s : ZMod (p ^ m), addCharMod (p ^ (m + 1)) (g s * t) := by
    symm
    refine Finset.sum_nbij g ?_ ?_ ?_ ?_
    · intro s _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : p * s.val < p ^ (m + 1) := by
        calc p * s.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s) hp.pos
          _ = p ^ (m + 1) := by rw [pow_succ']
      change p ∣ (((p * s.val : ℕ) : ZMod (p ^ (m + 1)))).val
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right p s.val
    · intro s₁ _ s₂ _ heq
      have hlt₁ : p * s₁.val < p ^ (m + 1) := by
        calc p * s₁.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s₁) hp.pos
          _ = p ^ (m + 1) := by rw [pow_succ']
      have hlt₂ : p * s₂.val < p ^ (m + 1) := by
        calc p * s₂.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s₂) hp.pos
          _ = p ^ (m + 1) := by rw [pow_succ']
      have hv := congrArg ZMod.val heq
      change (((p * s₁.val : ℕ) : ZMod (p ^ (m + 1)))).val = (((p * s₂.val : ℕ) : ZMod (p ^ (m + 1)))).val at hv
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact ZMod.val_injective (p ^ m) (Nat.eq_of_mul_eq_mul_left hp.pos hv)
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨q, hq⟩
      have hq_lt : q < p ^ m := by
        have hlt := ZMod.val_lt r
        rw [hq, pow_succ'] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨(q : ZMod (p ^ m)), Finset.mem_univ _, ?_⟩
      change ((p * ((q : ZMod (p ^ m)).val) : ℕ) : ZMod (p ^ (m + 1))) = r
      rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
    · intro s _; rfl
  rw [hbij]
  have hterm : ∀ s : ZMod (p ^ m),
      addCharMod (p ^ (m + 1)) (g s * t) =
        addCharMod (p ^ m) (s * (t.val : ZMod (p ^ m))) := by
    intro s
    have h1 : g s * t = (p : ZMod (p ^ (m + 1))) * ((s * (t.val : ZMod (p ^ m))).val : ZMod (p ^ (m + 1))) := by
      change ((p * s.val : ℕ) : ZMod (p ^ (m + 1))) * t = _
      have hval_mul : (s * (t.val : ZMod (p ^ m))).val = (s.val * t.val) % p ^ m := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
      have hcast : ((p * (s.val * t.val) : ℕ) : ZMod (p ^ (m + 1))) =
          ((p * ((s.val * t.val) % p ^ m) : ℕ) : ZMod (p ^ (m + 1))) := by
        rw [ZMod.natCast_eq_natCast_iff]
        have haux : ∀ a : ℕ, p * a % (p * p ^ m) = p * (a % p ^ m) % (p * p ^ m) := fun a => by
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        have := haux (s.val * t.val)
        rwa [← pow_succ'] at this
      rw [hval_mul]
      calc ((p * s.val : ℕ) : ZMod (p ^ (m + 1))) * t
          = ((p * s.val : ℕ) : ZMod (p ^ (m + 1))) * ((t.val : ℕ) : ZMod (p ^ (m + 1))) := by rw [ZMod.natCast_zmod_val]
        _ = ((p * (s.val * t.val) : ℕ) : ZMod (p ^ (m + 1))) := by push_cast; ring
        _ = ((p * ((s.val * t.val) % p ^ m) : ℕ) : ZMod (p ^ (m + 1))) := hcast
        _ = (p : ZMod (p ^ (m + 1))) * (((s.val * t.val) % p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by push_cast; rfl
    rw [h1, addCharMod_mul_p]
  simp_rw [hterm, sum_addCharMod_all]
  have hiff : (t.val : ZMod (p ^ m)) = 0 ↔ p ^ m ∣ t.val := ZMod.natCast_eq_zero_iff t.val (p ^ m)
  by_cases hdiv : p ^ m ∣ t.val
  · simp only [hiff.mpr hdiv, hdiv, ↓reduceIte]; norm_cast
  · simp only [mt hiff.mp hdiv, hdiv, ↓reduceIte]

/-- Exact Ramanujan sum over primitive frequencies mod `p ^ M`. -/
theorem sum_addCharMod_prim_prime_pow (p M : ℕ) (hp : Nat.Prime p) (hM : 1 ≤ M)
    (t : ZMod (p ^ M)) :
    haveI : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
    ∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ M) => ¬ p ∣ r.val), addCharMod (p ^ M) (r * t) =
      (if t = 0 then (p ^ M : ℂ) else 0) -
        (if p ^ (M - 1) ∣ t.val then (p ^ (M - 1) : ℂ) else 0) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : ZMod (p ^ M) => p ∣ r.val) (fun r => addCharMod (p ^ M) (r * t))
  rw [sum_addCharMod_all, sum_addCharMod_dvd_prime_pow p M hp hM t] at hsplit
  rw [Nat.cast_pow] at hsplit
  linear_combination hsplit

private lemma sum_dft_sq_eq (N : ℕ) [NeZero N] (R : Finset (ZMod N)) (f : ZMod N → ℂ) :
    ∑ r ∈ R, (dftMod N f r) ^ 2 =
      ∑ u : ZMod N, ∑ v : ZMod N, f u * f v * ∑ r ∈ R, addCharMod N (r * (u + v)) := by
  calc ∑ r ∈ R, (dftMod N f r) ^ 2
      = ∑ r ∈ R, (∑ u : ZMod N, f u * addCharMod N (r * u)) *
          (∑ v : ZMod N, f v * addCharMod N (r * v)) := by
            refine Finset.sum_congr rfl fun r _ => by rw [sq, dftMod]
    _ = ∑ r ∈ R, ∑ u : ZMod N, ∑ v : ZMod N,
          f u * f v * addCharMod N (r * (u + v)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [mul_add, addCharMod_add]; ring
    _ = ∑ u : ZMod N, ∑ r ∈ R, ∑ v : ZMod N,
          f u * f v * addCharMod N (r * (u + v)) := Finset.sum_comm
    _ = ∑ u : ZMod N, ∑ v : ZMod N, ∑ r ∈ R,
          f u * f v * addCharMod N (r * (u + v)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : ZMod N, ∑ v : ZMod N,
          f u * f v * ∑ r ∈ R, addCharMod N (r * (u + v)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              (Finset.mul_sum R _ _).symm

/-- General `p`-adic sumset-avoidance vanishing of `∑ f̂(r)^2` on all, primitive,
and divisible frequencies simultaneously. -/
theorem sumset_avoidance_sq_zero_all_and_prim
    (p M k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkM : k < M)
    (S : Finset (ZMod (p ^ k)))
    (hAvoid : haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩; SumsetAvoidsZero (p ^ k) S)
    (f : ZMod (p ^ M) → ℂ)
    (hSupp : ∀ u : ZMod (p ^ M), f u ≠ 0 →
      ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) u ∈ S) :
    haveI : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
    (∑ r : ZMod (p ^ M), (dftMod (p ^ M) f r) ^ 2 = 0) ∧
    (∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ M) => ¬ p ∣ r.val),
      (dftMod (p ^ M) f r) ^ 2 = 0) ∧
    (∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ M) => p ∣ r.val),
      (dftMod (p ^ M) f r) ^ 2 = 0) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have hno_div : ∀ u v : ZMod (p ^ M), f u ≠ 0 → f v ≠ 0 → ¬ p ^ (M - 1) ∣ (u + v).val := by
    intro u v hu hv hdvd
    have hpk_dvd : p ^ k ∣ (u + v).val := (pow_dvd_pow p (by omega : k ≤ M - 1)).trans hdvd
    have hcast0 : ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) (u + v) = 0 := by
      rw [← ZMod.natCast_zmod_val (u + v), map_natCast]
      exact (ZMod.natCast_eq_zero_iff (u + v).val (p ^ k)).mpr hpk_dvd
    rw [map_add] at hcast0
    exact hAvoid _ (hSupp u hu) _ (hSupp v hv) hcast0
  have hno_zero : ∀ u v : ZMod (p ^ M), f u ≠ 0 → f v ≠ 0 → u + v ≠ 0 := by
    intro u v hu hv h0
    exact hno_div u v hu hv (by rw [h0, ZMod.val_zero]; exact dvd_zero _)
  have hAll : ∑ r : ZMod (p ^ M), (dftMod (p ^ M) f r) ^ 2 = 0 := by
    rw [sum_dft_sq_eq]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hu : f u = 0
    · simp [hu]
    · by_cases hv : f v = 0
      · simp [hv]
      · simp [sum_addCharMod_all, hno_zero u v hu hv]
  have hDvd : ∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ M) => p ∣ r.val),
      (dftMod (p ^ M) f r) ^ 2 = 0 := by
    rw [sum_dft_sq_eq]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hu : f u = 0
    · simp [hu]
    · by_cases hv : f v = 0
      · simp [hv]
      · simp [sum_addCharMod_dvd_prime_pow p M hp (by omega : 1 ≤ M), hno_div u v hu hv]
  have hPrim : ∑ r ∈ Finset.univ.filter (fun r : ZMod (p ^ M) => ¬ p ∣ r.val),
      (dftMod (p ^ M) f r) ^ 2 = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : ZMod (p ^ M) => p ∣ r.val) (fun r => (dftMod (p ^ M) f r) ^ 2)
    rw [hDvd, zero_add, hAll] at hsplit
    exact hsplit
  exact ⟨hAll, hPrim, hDvd⟩

private lemma re_im_equipartition_of_sum_sq_zero {α : Type*} (R : Finset α) (z : α → ℂ)
    (h : ∑ r ∈ R, (z r) ^ 2 = 0) :
    (∑ r ∈ R, (z r).re ^ 2 = ∑ r ∈ R, (z r).im ^ 2) ∧
    (∑ r ∈ R, (z r).re * (z r).im = 0) := by
  have hre : (∑ r ∈ R, (z r) ^ 2).re = 0 := by rw [h]; rfl
  have him : (∑ r ∈ R, (z r) ^ 2).im = 0 := by rw [h]; rfl
  have hsq_re : ∀ w : ℂ, (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := fun w => by
    simp [sq, Complex.mul_re]
  have hsq_im : ∀ w : ℂ, (w ^ 2).im = 2 * (w.re * w.im) := fun w => by
    simp [sq, Complex.mul_im]; ring
  simp only [Complex.re_sum, Complex.im_sum, hsq_re, hsq_im, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hre him
  constructor <;> linarith

/-- General `p`-adic sumset-avoidance Re/Im Parseval equipartition on primitive,
divisible, and all frequencies simultaneously. -/
theorem sumset_avoidance_re_im_equipartition
    (p M k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkM : k < M)
    (S : Finset (ZMod (p ^ k)))
    (hAvoid : haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩; SumsetAvoidsZero (p ^ k) S)
    (f : ZMod (p ^ M) → ℂ)
    (hSupp : ∀ u : ZMod (p ^ M), f u ≠ 0 →
      ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) u ∈ S) :
    haveI : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
    let Rprim := Finset.univ.filter (fun r : ZMod (p ^ M) => ¬ p ∣ r.val)
    let Rdvd := Finset.univ.filter (fun r : ZMod (p ^ M) => p ∣ r.val)
    (∑ r ∈ Rprim, (dftMod (p ^ M) f r).re ^ 2 = ∑ r ∈ Rprim, (dftMod (p ^ M) f r).im ^ 2) ∧
    (∑ r ∈ Rprim, (dftMod (p ^ M) f r).re * (dftMod (p ^ M) f r).im = 0) ∧
    (∑ r ∈ Rdvd, (dftMod (p ^ M) f r).re ^ 2 = ∑ r ∈ Rdvd, (dftMod (p ^ M) f r).im ^ 2) ∧
    (∑ r : ZMod (p ^ M), (dftMod (p ^ M) f r).re ^ 2 =
      ∑ r : ZMod (p ^ M), (dftMod (p ^ M) f r).im ^ 2) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  obtain ⟨hAll, hPrim, hDvd⟩ := sumset_avoidance_sq_zero_all_and_prim p M k hp hk hkM S hAvoid f hSupp
  have ePrim := re_im_equipartition_of_sum_sq_zero _ _ hPrim
  have eDvd := re_im_equipartition_of_sum_sq_zero _ _ hDvd
  have eAll := re_im_equipartition_of_sum_sq_zero _ _ hAll
  exact ⟨ePrim.1, ePrim.2, eDvd.1, eAll.1⟩

/-- Scaling by any unit in `ZMod N` preserves `SumsetAvoidsZero`. -/
theorem sumsetAvoidsZero_mul_unit_iff (N : ℕ) [NeZero N] (c : (ZMod N)ˣ)
    (S : Finset (ZMod N)) :
    SumsetAvoidsZero N (S.image fun x => (c : ZMod N) * x) ↔ SumsetAvoidsZero N S := by
  constructor
  · intro h a ha b hb h0
    refine h ((c : ZMod N) * a) (Finset.mem_image_of_mem _ ha)
      ((c : ZMod N) * b) (Finset.mem_image_of_mem _ hb) ?_
    rw [← mul_add, h0, mul_zero]
  · intro h a' ha' b' hb' h0
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rw [← mul_add] at h0
    have hab : a + b = 0 := by
      have := congrArg (fun x => (c⁻¹ : ZMod N) * x) h0
      simpa [← mul_assoc] using this
    exact h a ha b hb hab

end CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseBase

/- APAF Bioinformatics | SumsetAvoidanceEquipartitionAndCarryWordCollapseBase.lean | Approved | 2026-12-27 -/
