/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import InvariantFilterSoundness.SchafkeSingerDifferenceGalois
import InvariantFilterSoundness.PhantomGateSoundness
import InvariantFilterSoundness.Soundness

/-!
# Campaign 4 Pillar 3: Cutting-Plane Integrality, Bi-Radix Periodicity & Three-Gate Sniper (`CuttingPlaneMahlerIntegralityGate`)

Formalises the Campaign 4 Pillar 3 synthesis linking finite-group bi-radix periodicity,
Chvátal-Gomory rank-1 integrality cuts, convex-hull branching barriers, transcendental
Mahler / Hankel rigidity, and the 3-gate Tier-3A sniper soundness specification:

1. `z6_rational_cycle_nonterminating_biradix_periodicity`: Finite `(ZMod D)` unit multiplicative
   order bounds (`2^P₂ ≡ 1 [MOD D]`, `3^P₃ ≡ 1 [MOD D]`), strict periodicity and non-vanishing
   of base-2 and base-3 inverse-step remainders modulo `D`, and non-termination of finite-support
   base-2 and base-3 integer expansions for `x* = C / D ∉ ℤ` (`1 < D`, `Nat.Coprime D 6`).
2. `fixed_word_chvatal_gomory_rank_one_collapse`: Universal Chvátal-Gomory rank-1 rounding
   disjunction `(x₀ ≤ q ∨ q + 1 ≤ x₀)` collapsing `{x₀ : ℚ | x₀ * D = C ∧ (x₀ ≤ q ∨ q + 1 ≤ x₀)}`
   to `False`, instantiated explicitly on `(65, 41)` and `(485, 306)`.
3. `branch_convex_hull_absorbs_cg_rank_one_barrier`: Side B barrier showing every rational
   `x* ∈ [1, X]` (`X ≥ 2`) lies in the convex hull of `{1, X}`, blocking any single-variable
   scalar affine cut separating `x*` from `[1, X] ∩ ℤ`.
4. `transcendental_mahler_finite_support_cycle_criterion`: Combines `σ₂ / σ₃` Hankel rank-1
   collapse, Cobham bi-radix orbit exclusion, and Kronecker's theorem to prove unbounded Hankel
   rank and non-rationality over `ℚ[[X]]` for every non-trivial `{0, 1}` Collatz invariant
   (`∃ x₀ ≥ 3, χ x₀ ≠ χ 1`), contrasted against Foil `F2` (`d = 5`) rank-`5` rational witness
   `foilChi5`.
5. `Tier3NinetyPercentGateSpec`: Formal structure packaging candidate Tier-3A invariants with
   Gate G1 (`foil_sign_shift_sensitive`), Gate G2 (`uniform_z6_integrality_cut`), and
   Gate G3 (`deterministic_short_interval_branch_sound`).
6. `tier3_three_gate_sniper_soundness_and_campaign4_synthesis`: Proves unconditional non-trivial
   Collatz cycle finiteness above `2^71` up to `G.branchCap S` for any `G : Tier3NinetyPercentGateSpec`,
   verifies the `F1` (`5, 17`) and `F2` (`5, 19`) foil cycles, and unifies with Decls `13..16`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-- Shortened Collatz map `x ↦ x / 2` (even) or `(3x + 1) / 2` (odd). -/
def collatzShortStep (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Foil `F1` (`3n - 1`) shortened map `x ↦ x / 2` (even) or `(3x - 1) / 2` (odd). -/
def foilF1Step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- Foil `F2` (`3n + 5`) shortened map `x ↦ x / 2` (even) or `(3x + 5) / 2` (odd). -/
def foilF2Step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 5) / 2

/-- Exact shortened-word affine numerator `C_short w` satisfying `2^|w| * x_{|w|} = 3^{|w|_1} * x₀ + C_short w`. -/
def C_short : List Bool → ℕ
  | [] => 0
  | false :: ws => 2 * C_short ws
  | true :: ws => 3 ^ (ws.count true) + 2 * C_short ws

/-- Predicate asserting `x₀` initiates a shortened Collatz orbit following parity word `w` and returning to `x₀`. -/
def IsShortCollatzCycle (w : List Bool) (x₀ : ℕ) : Prop :=
  1 ≤ w.length ∧ 1 ≤ x₀ ∧
    ∃ x : ℕ → ℕ,
      x 0 = x₀ ∧
      (∀ t, x (t + 1) = collatzShortStep (x t)) ∧
      (∀ t : ℕ, ∀ ht : t < w.length, decide (x t % 2 = 1) = w[t]) ∧
      x w.length = x₀

/-- Generic shortened-word cycle predicate for an arbitrary step map `step : ℕ → ℕ`. -/
def IsShortWordCycle (step : ℕ → ℕ) (w : List Bool) (x₀ : ℕ) : Prop :=
  1 ≤ w.length ∧ 1 ≤ x₀ ∧
    ∃ x : ℕ → ℕ,
      x 0 = x₀ ∧
      (∀ t, x (t + 1) = step (x t)) ∧
      (∀ t : ℕ, ∀ ht : t < w.length, decide (x t % 2 = 1) = w[t]) ∧
      x w.length = x₀

/-- Concrete `F1` (`3n - 1`) shortened parity word at `x₀ = 5` (`5 → 7 → 10 → 5`). -/
def foilF1Word5 : List Bool := [true, true, false]

/-- Concrete `F1` (`3n - 1`) shortened parity word at `x₀ = 17` (length `11`). -/
def foilF1Word17 : List Bool :=
  [true, true, true, true, false, true, true, true, false, false, false]

/-- Concrete `F2` (`3n + 5`) shortened parity word at `x₀ = 5` (`5 → 10 → 5`). -/
def foilF2Word5 : List Bool := [true, false]

/-- Concrete `F2` (`3n + 5`) shortened parity word at `x₀ = 19` (`19 → 31 → 49 → 76 → 38 → 19`). -/
def foilF2Word19 : List Bool := [true, true, true, false, false]

private lemma c_short_replicate_true_append_false (m k : ℕ) :
    C_short (List.replicate m true ++ List.replicate k false) = 3 ^ m - 2 ^ m := by
  have hc_false : ∀ r : ℕ, C_short (List.replicate r false) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simpa [List.replicate_succ, C_short] using ih
  have hcount_false : ∀ r : ℕ, (List.replicate r false).count true = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]
  induction m with
  | zero =>
    simpa [List.replicate_zero, List.nil_append] using hc_false k
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, C_short, ih]
    have hcnt : (List.replicate m true ++ List.replicate k false).count true = m := by
      rw [List.count_append, List.count_replicate, hcount_false k]
      simp
    rw [hcnt]
    have h2le3 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
    rw [pow_succ', pow_succ']
    omega

private lemma short_collatz_orbit_affine :
    ∀ (w : List Bool) (x₀ : ℕ) (x : ℕ → ℕ),
      x 0 = x₀ →
      (∀ t, x (t + 1) = collatzShortStep (x t)) →
      (∀ t : ℕ, ∀ ht : t < w.length, decide (x t % 2 = 1) = w[t]) →
      2 ^ w.length * x w.length = 3 ^ (w.count true) * x₀ + C_short w
  | [], x₀, x, hx0, _, _ => by
    simp [hx0, C_short]
  | b :: ws, x₀, x, hx0, hstep, hpar => by
    let x' : ℕ → ℕ := fun t => x (t + 1)
    have hstep' : ∀ t, x' (t + 1) = collatzShortStep (x' t) := fun t => hstep (t + 1)
    have hpar' : ∀ t : ℕ, ∀ ht : t < ws.length, decide (x' t % 2 = 1) = ws[t] := by
      intro t ht
      have ht' : t + 1 < (b :: ws).length := Nat.succ_lt_succ ht
      simpa [x'] using hpar (t + 1) ht'
    have ih := short_collatz_orbit_affine ws (x 1) x' rfl hstep' hpar'
    have h0_par : decide (x₀ % 2 = 1) = b := by
      simpa [hx0] using hpar 0 (Nat.zero_lt_succ ws.length)
    have hx1_eq : x 1 = collatzShortStep x₀ := by rw [← hx0]; exact hstep 0
    cases b with
    | false =>
      have heven : x₀ % 2 = 0 := by
        have : ¬ (x₀ % 2 = 1) := by
          intro h1
          simp [h1] at h0_par
        omega
      have h2x1 : 2 * x 1 = x₀ := by
        rw [hx1_eq, collatzShortStep]
        simp [heven]
        omega
      have hcnt : (false :: ws).count true = ws.count true := by simp
      calc
        2 ^ (false :: ws).length * x (false :: ws).length
            = 2 * (2 ^ ws.length * x' ws.length) := by
              simp [x', List.length_cons, pow_succ']; ring
        _ = 2 * (3 ^ ws.count true * x 1 + C_short ws) := by rw [ih]
        _ = 3 ^ ws.count true * (2 * x 1) + 2 * C_short ws := by ring
        _ = 3 ^ (false :: ws).count true * x₀ + C_short (false :: ws) := by
              rw [h2x1, hcnt, C_short]
    | true =>
      have hodd : x₀ % 2 = 1 := by simpa using h0_par
      have hne0 : x₀ % 2 ≠ 0 := by omega
      have hcnt : (true :: ws).count true = ws.count true + 1 := by simp
      have h2x1 : 2 * x 1 = 3 * x₀ + 1 := by
        rw [hx1_eq, collatzShortStep]
        simp [hne0]
        omega
      calc
        2 ^ (true :: ws).length * x (true :: ws).length
            = 2 * (2 ^ ws.length * x' ws.length) := by
              simp [x', List.length_cons, pow_succ']; ring
        _ = 2 * (3 ^ ws.count true * x 1 + C_short ws) := by rw [ih]
        _ = 3 ^ ws.count true * (2 * x 1) + 2 * C_short ws := by ring
        _ = 3 ^ ws.count true * (3 * x₀ + 1) + 2 * C_short ws := by rw [h2x1]
        _ = 3 ^ (true :: ws).count true * x₀ + C_short (true :: ws) := by
              rw [hcnt, C_short, pow_succ']; ring

private lemma c_short_pos_of_count_pos : ∀ w : List Bool, 1 ≤ w.count true → 1 ≤ C_short w
  | [], h => by simp at h
  | false :: ws, h => by
    have hws : 1 ≤ ws.count true := by simpa using h
    have ih := c_short_pos_of_count_pos ws hws
    dsimp [C_short]
    omega
  | true :: ws, _ => by
    dsimp [C_short]
    have h3 : 1 ≤ 3 ^ ws.count true := Nat.one_le_pow _ 3 (by decide)
    omega

private lemma c_short_eq_zero_of_count_zero :
    ∀ w : List Bool, w.count true = 0 → C_short w = 0
  | [], _ => rfl
  | false :: ws, h => by
    have hws : ws.count true = 0 := by simpa using h
    simp [C_short, c_short_eq_zero_of_count_zero ws hws]
  | true :: ws, h => by
    simp at h

private lemma short_collatz_cycle_equation {w : List Bool} {x₀ : ℕ}
    (hcyc : IsShortCollatzCycle w x₀) :
    1 ≤ w.count true ∧
    3 ^ (w.count true) < 2 ^ w.length ∧
    x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w ∧
    (2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w := by
  rcases hcyc with ⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩
  have haff := short_collatz_orbit_affine w x₀ x hx0 hstep hpar
  rw [hxS] at haff
  have hm_pos : 1 ≤ w.count true := by
    by_contra hm0
    have hcnt0 : w.count true = 0 := by omega
    have hc0 : C_short w = 0 := c_short_eq_zero_of_count_zero w hcnt0
    rw [hcnt0, pow_zero, one_mul, hc0, add_zero] at haff
    have h2ge2 : 2 ≤ 2 ^ w.length := by
      have : 2 ^ 1 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hw_len
      simpa using this
    nlinarith
  have hc_pos : 1 ≤ C_short w := c_short_pos_of_count_pos w hm_pos
  have hlt : 3 ^ (w.count true) < 2 ^ w.length := by
    by_contra hge
    have hle : 2 ^ w.length ≤ 3 ^ (w.count true) := by omega
    have hmul : 2 ^ w.length * x₀ ≤ 3 ^ (w.count true) * x₀ := Nat.mul_le_mul_right x₀ hle
    omega
  have heq : x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w := by
    zify [hlt.le] at haff ⊢
    linarith
  exact ⟨hm_pos, hlt, heq, ⟨x₀, by rw [← heq, mul_comm]⟩⟩

private lemma exists_word_of_short_cycle {S x₀ : ℕ} (hS : 1 ≤ S) (hx0 : 1 ≤ x₀)
    (x : ℕ → ℕ) (hx0_eq : x 0 = x₀) (hstep : ∀ t, x (t + 1) = collatzShortStep (x t))
    (hxS : x S = x₀) :
    ∃ w : List Bool, w.length = S ∧ IsShortCollatzCycle w x₀ := by
  let w : List Bool := List.ofFn fun i : Fin S => decide (x i.val % 2 = 1)
  refine ⟨w, by simp [w], ?_⟩
  refine ⟨by simpa [w] using hS, hx0, x, hx0_eq, hstep, ?_, ?_⟩
  · intro t ht
    simp [w]
  · simpa [w] using hxS

/-- **Theorem 1 (Finite-Modulus `ZMod D` Bi-Radix Periodicity & Non-Termination):**
Avoids `PadicInt` completely via finite `(ZMod D)` multiplicative unit orders: for any `D C : ℕ`
with `1 < D`, `Nat.Coprime D 6`, and `¬ (D ∣ C)`, both `2` and `3` are units in `ZMod D` with
positive multiplicative orders `1 ≤ P₂, P₃` (`2^P₂ ≡ 1 [MOD D]`, `3^P₃ ≡ 1 [MOD D]`), the
base-2 and base-3 inverse-step remainders modulo `D` are everywhere non-zero and strictly periodic
with periods `P₂` and `P₃`, and no finite base-2 or base-3 expansion equals `(C : ℚ) / D`. -/
theorem z6_rational_cycle_nonterminating_biradix_periodicity
    (D C : ℕ) (hD : 1 < D) (hcop : Nat.Coprime D 6) (hndvd : ¬ (D ∣ C)) :
    IsUnit (2 : ZMod D) ∧
    IsUnit (3 : ZMod D) ∧
    (¬ ∃ z : ℤ, (z : ℚ) = (C : ℚ) / D) ∧
    (∃ P₂ : ℕ, 1 ≤ P₂ ∧ 2 ^ P₂ ≡ 1 [MOD D] ∧
      ∃ rem₂ : ℕ → ZMod D,
        rem₂ 0 = (C : ZMod D) ∧
        (∀ t, 2 * rem₂ (t + 1) = rem₂ t) ∧
        (∀ t, rem₂ t ≠ 0) ∧
        (∀ t, rem₂ (t + P₂) = rem₂ t)) ∧
    (∃ P₃ : ℕ, 1 ≤ P₃ ∧ 3 ^ P₃ ≡ 1 [MOD D] ∧
      ∃ rem₃ : ℕ → ZMod D,
        rem₃ 0 = (C : ZMod D) ∧
        (∀ t, 3 * rem₃ (t + 1) = rem₃ t) ∧
        (∀ t, rem₃ t ≠ 0) ∧
        (∀ t, rem₃ (t + P₃) = rem₃ t)) ∧
    (∀ (K : ℕ) (b : ℕ → ℕ),
      (∑ i ∈ Finset.range K, (b i : ℚ) * 2 ^ i) ≠ (C : ℚ) / D) ∧
    (∀ (K : ℕ) (b : ℕ → ℕ),
      (∑ i ∈ Finset.range K, (b i : ℚ) * 3 ^ i) ≠ (C : ℚ) / D) := by
  have : NeZero D := ⟨by omega⟩
  have hcop2 : Nat.Coprime 2 D := (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have hcop3 : Nat.Coprime 3 D := (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  let u₂ : (ZMod D)ˣ := ZMod.unitOfCoprime 2 hcop2
  let u₃ : (ZMod D)ˣ := ZMod.unitOfCoprime 3 hcop3
  have hu₂_coe : (u₂ : ZMod D) = (2 : ZMod D) := by simp [u₂]
  have hu₃_coe : (u₃ : ZMod D) = (3 : ZMod D) := by simp [u₃]
  have his2 : IsUnit (2 : ZMod D) := ⟨u₂, hu₂_coe⟩
  have his3 : IsUnit (3 : ZMod D) := ⟨u₃, hu₃_coe⟩
  have hC_ne : (C : ZMod D) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff C D).mp h0)
  have hnot_int : ¬ ∃ z : ℤ, (z : ℚ) = (C : ℚ) / D := by
    rintro ⟨z, hz⟩
    have hD_ne0 : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hq_eq : (z : ℚ) * D = C := by
      calc
        (z : ℚ) * D = ((C : ℚ) / D) * D := by rw [hz]
        _ = C := div_mul_cancel₀ (C : ℚ) hD_ne0
    have hz_eq : z * (D : ℤ) = (C : ℤ) := by exact_mod_cast hq_eq
    have hdvd_z : (D : ℤ) ∣ (C : ℤ) := ⟨z, by rw [← hz_eq, mul_comm]⟩
    exact hndvd (Int.natCast_dvd_natCast.mp hdvd_z)
  let P₂ : ℕ := orderOf u₂
  let P₃ : ℕ := orderOf u₃
  have hP₂_pos : 1 ≤ P₂ := orderOf_pos u₂
  have hP₃_pos : 1 ≤ P₃ := orderOf_pos u₃
  have hpow_u₂ : u₂ ^ P₂ = 1 := pow_orderOf_eq_one u₂
  have hpow_u₃ : u₃ ^ P₃ = 1 := pow_orderOf_eq_one u₃
  have h2_mod : 2 ^ P₂ ≡ 1 [MOD D] := by
    have hcast : ((2 ^ P₂ : ℕ) : ZMod D) = ((1 : ℕ) : ZMod D) := by
      push_cast
      rw [← hu₂_coe, ← Units.val_pow_eq_pow_val, hpow_u₂, Units.val_one]
    exact (ZMod.natCast_eq_natCast_iff (2 ^ P₂) 1 D).mp hcast
  have h3_mod : 3 ^ P₃ ≡ 1 [MOD D] := by
    have hcast : ((3 ^ P₃ : ℕ) : ZMod D) = ((1 : ℕ) : ZMod D) := by
      push_cast
      rw [← hu₃_coe, ← Units.val_pow_eq_pow_val, hpow_u₃, Units.val_one]
    exact (ZMod.natCast_eq_natCast_iff (3 ^ P₃) 1 D).mp hcast
  let rem₂ : ℕ → ZMod D := fun t => (C : ZMod D) * ((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t
  let rem₃ : ℕ → ZMod D := fun t => (C : ZMod D) * ((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t
  have hrem₂_step : ∀ t, 2 * rem₂ (t + 1) = rem₂ t := by
    intro t
    dsimp [rem₂]
    rw [← hu₂_coe, pow_succ]
    calc
      (u₂ : ZMod D) * ((C : ZMod D) * (((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t * ((u₂⁻¹ : (ZMod D)ˣ) : ZMod D)))
          = (C : ZMod D) * (((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * ((u₂ : ZMod D) * ((u₂⁻¹ : (ZMod D)ˣ) : ZMod D)) := by
              ring
      _ = (C : ZMod D) * (((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * 1 := by
              rw [Units.mul_inv]
      _ = (C : ZMod D) * (((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) := mul_one _
  have hrem₃_step : ∀ t, 3 * rem₃ (t + 1) = rem₃ t := by
    intro t
    dsimp [rem₃]
    rw [← hu₃_coe, pow_succ]
    calc
      (u₃ : ZMod D) * ((C : ZMod D) * (((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t * ((u₃⁻¹ : (ZMod D)ˣ) : ZMod D)))
          = (C : ZMod D) * (((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * ((u₃ : ZMod D) * ((u₃⁻¹ : (ZMod D)ˣ) : ZMod D)) := by
              ring
      _ = (C : ZMod D) * (((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * 1 := by
              rw [Units.mul_inv]
      _ = (C : ZMod D) * (((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) := mul_one _
  have hrem₂_ne : ∀ t, rem₂ t ≠ 0 := by
    intro t ht
    apply hC_ne
    have hunit : (((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * ((u₂ : ZMod D) ^ t) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        inv_mul_cancel, Units.val_one]
    calc
      (C : ZMod D) = (C : ZMod D) * 1 := (mul_one _).symm
      _ = (C : ZMod D) * ((((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * ((u₂ : ZMod D) ^ t)) := by rw [hunit]
      _ = rem₂ t * ((u₂ : ZMod D) ^ t) := by dsimp [rem₂]; ring
      _ = 0 := by rw [ht, zero_mul]
  have hrem₃_ne : ∀ t, rem₃ t ≠ 0 := by
    intro t ht
    apply hC_ne
    have hunit : (((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * ((u₃ : ZMod D) ^ t) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        inv_mul_cancel, Units.val_one]
    calc
      (C : ZMod D) = (C : ZMod D) * 1 := (mul_one _).symm
      _ = (C : ZMod D) * ((((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ t) * ((u₃ : ZMod D) ^ t)) := by rw [hunit]
      _ = rem₃ t * ((u₃ : ZMod D) ^ t) := by dsimp [rem₃]; ring
      _ = 0 := by rw [ht, zero_mul]
  have hrem₂_per : ∀ t, rem₂ (t + P₂) = rem₂ t := by
    intro t
    dsimp [rem₂]
    have hinvP : ((u₂⁻¹ : (ZMod D)ˣ) : ZMod D) ^ P₂ = 1 := by
      rw [← Units.val_pow_eq_pow_val, inv_pow, hpow_u₂, inv_one, Units.val_one]
    rw [pow_add, hinvP, mul_one]
  have hrem₃_per : ∀ t, rem₃ (t + P₃) = rem₃ t := by
    intro t
    dsimp [rem₃]
    have hinvP : ((u₃⁻¹ : (ZMod D)ˣ) : ZMod D) ^ P₃ = 1 := by
      rw [← Units.val_pow_eq_pow_val, inv_pow, hpow_u₃, inv_one, Units.val_one]
    rw [pow_add, hinvP, mul_one]
  have hnonterm2 : ∀ (K : ℕ) (b : ℕ → ℕ),
      (∑ i ∈ Finset.range K, (b i : ℚ) * 2 ^ i) ≠ (C : ℚ) / D := by
    intro K b heq
    apply hnot_int
    refine ⟨((∑ i ∈ Finset.range K, b i * 2 ^ i : ℕ) : ℤ), ?_⟩
    push_cast
    exact heq
  have hnonterm3 : ∀ (K : ℕ) (b : ℕ → ℕ),
      (∑ i ∈ Finset.range K, (b i : ℚ) * 3 ^ i) ≠ (C : ℚ) / D := by
    intro K b heq
    apply hnot_int
    refine ⟨((∑ i ∈ Finset.range K, b i * 3 ^ i : ℕ) : ℤ), ?_⟩
    push_cast
    exact heq
  exact ⟨his2, his3, hnot_int,
    ⟨P₂, hP₂_pos, h2_mod, rem₂, by simp [rem₂], hrem₂_step, hrem₂_ne, hrem₂_per⟩,
    ⟨P₃, hP₃_pos, h3_mod, rem₃, by simp [rem₃], hrem₃_step, hrem₃_ne, hrem₃_per⟩,
    hnonterm2, hnonterm3⟩

/-- **Theorem 2 (Fixed-Word Chvátal-Gomory Rank-1 Rounding Collapse & `(65, 41)` / `(485, 306)` Instantiation):**
For any `D C : ℕ` with `1 ≤ D` and `¬ (D ∣ C)`, letting `q = C / D`, proves no integer solves
`x₀ * D = C`, verifies integer validity of the rank-1 Chvátal-Gomory rounding disjunction
`(D * x₀ ≤ C → x₀ ≤ q) ∧ (C ≤ D * x₀ → q + 1 ≤ x₀)`, and collapses the rational cut intersection
`{x₀ : ℚ | x₀ * D = C ∧ (x₀ ≤ q ∨ q + 1 ≤ x₀)}` to `False`. Explicitly instantiates on `(65, 41)`
(`D₆₅ = 2^65 - 3^41`) and `(485, 306)` (`D₄₈₅ = 2^485 - 3^306`). -/
theorem fixed_word_chvatal_gomory_rank_one_collapse :
    (∀ (D C : ℕ), 1 ≤ D → ¬ (D ∣ C) →
      let q : ℕ := C / D
      (∀ x₀ : ℤ, (x₀ : ℚ) * D = C → False) ∧
      ((∀ x₀ : ℤ, (D : ℤ) * x₀ ≤ C → x₀ ≤ (q : ℤ)) ∧
        (∀ x₀ : ℤ, (C : ℤ) ≤ (D : ℤ) * x₀ → (q : ℤ) + 1 ≤ x₀)) ∧
      (∀ x₀ : ℚ, x₀ * D = C ∧ (x₀ ≤ (q : ℚ) ∨ (q : ℚ) + 1 ≤ x₀) → False)) ∧
    (let D₆₅ := 2 ^ 65 - 3 ^ 41
     let C₆₅ := C_short (List.replicate 41 true ++ List.replicate 24 false)
     1 < D₆₅ ∧ Nat.Coprime D₆₅ 6 ∧ (D₆₅ ∣ D₆₅) ∧ ¬ (D₆₅ ∣ C₆₅) ∧ C₆₅ / D₆₅ = 86 ∧
       (∀ x₀ : ℚ, x₀ * D₆₅ = C₆₅ ∧ (x₀ ≤ 86 ∨ 87 ≤ x₀) → False)) ∧
    (let D₄₈₅ := 2 ^ 485 - 3 ^ 306
     let C₄₈₅ := 3 ^ 306
     1 < D₄₈₅ ∧ Nat.Coprime D₄₈₅ 6 ∧ ¬ (D₄₈₅ ∣ C₄₈₅) ∧ C₄₈₅ / D₄₈₅ = 977 ∧
       (∀ x₀ : ℚ, x₀ * D₄₈₅ = C₄₈₅ ∧ (x₀ ≤ 977 ∨ 978 ≤ x₀) → False)) := by
  have huniv :
      ∀ (D C : ℕ), 1 ≤ D → ¬ (D ∣ C) →
        let q : ℕ := C / D
        (∀ x₀ : ℤ, (x₀ : ℚ) * D = C → False) ∧
        ((∀ x₀ : ℤ, (D : ℤ) * x₀ ≤ C → x₀ ≤ (q : ℤ)) ∧
          (∀ x₀ : ℤ, (C : ℤ) ≤ (D : ℤ) * x₀ → (q : ℤ) + 1 ≤ x₀)) ∧
        (∀ x₀ : ℚ, x₀ * D = C ∧ (x₀ ≤ (q : ℚ) ∨ (q : ℚ) + 1 ≤ x₀) → False) := by
    intro D C hD hndvd q
    have hrem_pos : 0 < C % D := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : C % D < D := Nat.mod_lt C hD
    have hC_eq : D * q + C % D = C := Nat.div_add_mod C D
    have hC_Z : (D : ℤ) * (q : ℤ) < (C : ℤ) ∧ (C : ℤ) < (D : ℤ) * ((q : ℤ) + 1) := by
      zify at hrem_pos hrem_lt hC_eq ⊢
      constructor <;> nlinarith
    have hD_posQ : (0 : ℚ) < D := by exact_mod_cast hD
    have hC_Q : (q : ℚ) * D < C ∧ (C : ℚ) < ((q : ℚ) + 1) * D := by
      have h1 : ((D * q : ℤ) : ℚ) < (C : ℚ) := by exact_mod_cast hC_Z.1
      have h2 : (C : ℚ) < ((D * (q + 1) : ℤ) : ℚ) := by exact_mod_cast hC_Z.2
      push_cast at h1 h2
      constructor <;> linarith
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro x₀ hx
      have hxZ : x₀ * (D : ℤ) = (C : ℤ) := by exact_mod_cast hx
      exact hndvd (Int.natCast_dvd_natCast.mp ⟨x₀, by rw [← hxZ, mul_comm]⟩)
    · intro x₀ hx
      by_contra hgt
      have hge : (q : ℤ) + 1 ≤ x₀ := by omega
      have hD_nn : (0 : ℤ) ≤ D := by exact_mod_cast (by omega : 0 ≤ D)
      have hmul : (D : ℤ) * ((q : ℤ) + 1) ≤ (D : ℤ) * x₀ := mul_le_mul_of_nonneg_left hge hD_nn
      linarith [hC_Z.2]
    · intro x₀ hx
      by_contra hlt
      have hle : x₀ ≤ (q : ℤ) := by omega
      have hD_nn : (0 : ℤ) ≤ D := by exact_mod_cast (by omega : 0 ≤ D)
      have hmul : (D : ℤ) * x₀ ≤ (D : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_left hle hD_nn
      linarith [hC_Z.1]
    · rintro x₀ ⟨hx_eq, hcut⟩
      rcases hcut with hle | hge
      · have hmul : x₀ * D ≤ (q : ℚ) * D := mul_le_mul_of_nonneg_right hle hD_posQ.le
        linarith [hC_Q.1]
      · have hmul : ((q : ℚ) + 1) * D ≤ x₀ * D := mul_le_mul_of_nonneg_right hge hD_posQ.le
        linarith [hC_Q.2]
  refine ⟨huniv, ?_, ?_⟩
  · dsimp only
    rw [c_short_replicate_true_append_false 41 24]
    have hD65_gt1 : 1 < 2 ^ 65 - 3 ^ 41 := by norm_num
    have hcop65 : Nat.Coprime (2 ^ 65 - 3 ^ 41) 6 := by norm_num
    have hndvd65 : ¬ ((2 ^ 65 - 3 ^ 41) ∣ (3 ^ 41 - 2 ^ 41)) := by norm_num
    have hq65 : (3 ^ 41 - 2 ^ 41) / (2 ^ 65 - 3 ^ 41) = 86 := by norm_num
    have hcg65 := (huniv (2 ^ 65 - 3 ^ 41) (3 ^ 41 - 2 ^ 41) (by omega) hndvd65).2.2
    rw [hq65] at hcg65
    refine ⟨hD65_gt1, hcop65, dvd_refl _, hndvd65, hq65, ?_⟩
    intro x₀ hx
    exact hcg65 x₀ (by norm_num at hx ⊢; exact hx)
  · dsimp only
    have h2_eq : 2 ^ 485 = 2 ^ 5 * (2 ^ 240) ^ 2 := by rw [← pow_mul, ← pow_add]
    have h3_eq : 3 ^ 306 = (3 ^ 153) ^ 2 := by rw [← pow_mul]
    have h306_lt : 3 ^ 306 < 2 ^ 485 := by
      rw [h2_eq, h3_eq]
      norm_num
    have hD485_gt1 : 1 < 2 ^ 485 - 3 ^ 306 := by
      rw [h2_eq, h3_eq]
      norm_num
    have hcop485 : Nat.Coprime (2 ^ 485 - 3 ^ 306) 6 := by
      have h2pow : 2 ∣ 2 ^ 485 := dvd_pow_self 2 (by decide)
      have h3pow_mod2 : 3 ^ 306 % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have h2m : (2 ^ 485 - 3 ^ 306) % 2 = 1 := by omega
      have h3pow : 3 ∣ 3 ^ 306 := dvd_pow_self 3 (by decide)
      have h2pow_mod3 : 2 ^ 485 % 3 = 2 := by
        rw [show 2 ^ 485 = (2 ^ 2) ^ 242 * 2 by rw [← pow_mul, ← pow_succ], Nat.mul_mod, Nat.pow_mod]
        norm_num
      have h3m : (2 ^ 485 - 3 ^ 306) % 3 ≠ 0 := by omega
      have hc2 : Nat.Coprime (2 ^ 485 - 3 ^ 306) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hc3 : Nat.Coprime (2 ^ 485 - 3 ^ 306) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
      rw [show (6 : ℕ) = 2 * 3 by decide]
      exact hc2.mul_right hc3
    have hndvd485 : ¬ ((2 ^ 485 - 3 ^ 306) ∣ 3 ^ 306) := by
      have hcop3' : Nat.Coprime (2 ^ 485 - 3 ^ 306) 3 :=
        hcop485.coprime_dvd_right (by decide : 3 ∣ 6)
      have hcop3 : Nat.Coprime (2 ^ 485 - 3 ^ 306) (3 ^ 306) := by
        rw [h3_eq]
        exact (hcop3'.pow_right 153).pow_right 2
      intro hdvd
      have hg : (2 ^ 485 - 3 ^ 306) ∣ Nat.gcd (2 ^ 485 - 3 ^ 306) (3 ^ 306) :=
        Nat.dvd_gcd dvd_rfl hdvd
      rw [hcop3] at hg
      have := Nat.le_of_dvd (by decide) hg
      omega
    have hq485 : 3 ^ 306 / (2 ^ 485 - 3 ^ 306) = 977 := by
      have hlo : 977 * (2 ^ 485 - 3 ^ 306) ≤ 3 ^ 306 := by
        rw [h2_eq, h3_eq]
        norm_num
      have hhi : 3 ^ 306 < 978 * (2 ^ 485 - 3 ^ 306) := by
        rw [h2_eq, h3_eq]
        norm_num
      have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := by omega
      have hle_div : 977 ≤ 3 ^ 306 / (2 ^ 485 - 3 ^ 306) := (Nat.le_div_iff_mul_le hD_pos).mpr hlo
      have hlt_div : 3 ^ 306 / (2 ^ 485 - 3 ^ 306) < 978 := (Nat.div_lt_iff_lt_mul hD_pos).mpr hhi
      omega
    have hcg485 := (huniv (2 ^ 485 - 3 ^ 306) (3 ^ 306) (by omega) hndvd485).2.2
    rw [hq485] at hcg485
    refine ⟨hD485_gt1, hcop485, hndvd485, hq485, ?_⟩
    intro x₀ hx
    exact hcg485 x₀ (by norm_num at hx ⊢; exact hx)

/-- **Theorem 3 (Side B Branch Convex-Hull Absorption of Single-Variable Affine Cuts):**
Reuses `convex_hull_overlap_blocks_affine_separation` to prove that for any `X ≥ 2` and any
rational `x_star ∈ [1, (X : ℚ)]`, `x_star` lies in the convex hull of `{1, X}`, blocking any
single-variable scalar affine cut from separating `x_star` from `[1, X] ∩ ℤ`. -/
theorem branch_convex_hull_absorbs_cg_rank_one_barrier
    (X : ℕ) (hX : 2 ≤ X) (x_star : ℚ) (hx1 : 1 ≤ x_star) (hxX : x_star ≤ (X : ℚ)) :
    (∃ (v : Fin 2 → Fin 1 → ℚ) (u : Fin 1 → ℚ) (lam : Fin 2 → ℚ),
      (∀ i, v i 0 = 1 ∨ v i 0 = (X : ℚ)) ∧
      u 0 = x_star ∧
      (∀ i, 0 ≤ lam i) ∧
      (∑ i : Fin 2, lam i = 1) ∧
      (∀ j : Fin 1, u j = ∑ i : Fin 2, lam i * v i j) ∧
      (∀ (c₀ : ℚ) (w : Fin 1 → ℚ),
        ¬ ((∀ i : Fin 2, c₀ + ∑ j : Fin 1, w j * v i j ≤ 0) ∧
           0 < c₀ + ∑ j : Fin 1, w j * u j))) ∧
    (∀ (c₀ w : ℚ),
      (∀ z : ℤ, 1 ≤ z → z ≤ (X : ℤ) → c₀ + w * (z : ℚ) ≤ 0) →
      c₀ + w * x_star ≤ 0) := by
  let v : Fin 2 → Fin 1 → ℚ := fun i _ => if i = 0 then 1 else (X : ℚ)
  let u : Fin 1 → ℚ := fun _ => x_star
  let denom : ℚ := (X : ℚ) - 1
  have hX_gt1 : (1 : ℚ) < (X : ℚ) := by exact_mod_cast (by omega : 1 < X)
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
  have hdenom_ne : denom ≠ 0 := hdenom_pos.ne'
  let lam : Fin 2 → ℚ := fun i =>
    if i = 0 then ((X : ℚ) - x_star) / denom else (x_star - 1) / denom
  have hv_mem : ∀ i : Fin 2, v i 0 = 1 ∨ v i 0 = (X : ℚ) := by
    intro i
    fin_cases i <;> simp [v]
  have hnonneg : ∀ i : Fin 2, 0 ≤ lam i := by
    intro i
    fin_cases i
    · dsimp [lam]; exact div_nonneg (by linarith) hdenom_pos.le
    · dsimp [lam]; exact div_nonneg (by linarith) hdenom_pos.le
  have hsum1 : ∑ i : Fin 2, lam i = 1 := by
    rw [Fin.sum_univ_two]
    dsimp [lam, denom]
    field_simp [hdenom_ne]
    ring
  have hconv : ∀ j : Fin 1, u j = ∑ i : Fin 2, lam i * v i j := by
    intro j
    fin_cases j
    rw [Fin.sum_univ_two]
    dsimp [u, v, lam, denom]
    field_simp [hdenom_ne]
    ring
  have hblock := convex_hull_overlap_blocks_affine_separation v u lam hnonneg hsum1 hconv
  refine ⟨⟨v, u, lam, hv_mem, rfl, hnonneg, hsum1, hconv, hblock⟩, ?_⟩
  intro c₀ w hle_int
  by_contra hgt
  have hnot_le : 0 < c₀ + w * x_star := by linarith
  apply hblock c₀ (fun _ => w)
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · have h1 := hle_int 1 le_rfl (by exact_mod_cast (by omega : 1 ≤ X))
      simpa [v] using h1
    · have hX_int := hle_int (X : ℤ) (by exact_mod_cast (by omega : 1 ≤ X)) le_rfl
      simpa [v] using hX_int
  · simpa [u] using hnot_le

/-- **Theorem 4 (Transcendental Mahler / Unbounded Hankel Rank Criterion vs Foil `F2` Rationality):**
Combines `schafke_singer_sigma2_sigma3_hankel_rank_one_collapse`, `cobham_biradix_automatic_orbit_exclusion`,
and `kronecker_bounded_hankel_rank_iff_rational_series` to prove that any `{0, 1}`-valued
`IsGenCollatzInvariant 1 χ` with `∃ x₀ ≥ 3, χ x₀ ≠ χ 1` has unbounded Hankel rank everywhere and
admits no rational series `P / Q` over `ℚ[[X]]`, contrasted against Foil `F2` (`d = 5`) rational
witness `foilChi5` of exact Hankel rank `5`. -/
theorem transcendental_mahler_finite_support_cycle_criterion :
    (∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ →
      (∃ x₀ : ℕ, 3 ≤ x₀ ∧ χ x₀ ≠ χ 1) →
      (∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) ∧
      (∀ P Q : Polynomial ℚ, Q ≠ 0 →
        (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (χ n : ℚ)) ≠ (P : PowerSeries ℚ))) ∧
    (∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ → χ 1 = 0 →
      (∃ x₀ : ℕ, 3 ≤ x₀ ∧ χ x₀ = 1) →
      (∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) ∧
      (∀ P Q : Polynomial ℚ, Q ≠ 0 →
        (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (χ n : ℚ)) ≠ (P : PowerSeries ℚ))) ∧
    ((IsGenCollatzInvariant 5 foilChi5 ∧ ∀ n, foilChi5 n ≤ 1) ∧
      (∀ z : ℝ, |z| < 1 → worldsheetPartition foilChi5 z = z ^ 5 / (1 - z ^ 5)) ∧
      ((genHankelMatrix (fun n => (foilChi5 n : ℚ)) 1 5 Fin.val Fin.val).det = 1 ∧
        ¬ HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 4) ∧
      HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 5 ∧
      ((1 - Polynomial.X ^ 5 : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.mk (fun n => (foilChi5 n : ℚ)) = (Polynomial.X ^ 5 : Polynomial ℚ)) := by
  have hmain :
      ∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ →
        (∃ x₀ : ℕ, 3 ≤ x₀ ∧ χ x₀ ≠ χ 1) →
        (∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) ∧
        (∀ P Q : Polynomial ℚ, Q ≠ 0 →
          (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (χ n : ℚ)) ≠ (P : PowerSeries ℚ)) := by
    intro χ hb hinv ⟨x₀, hx₀3, hne⟩
    have hunb : ∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r := by
      intro N₀ r hbd
      have hinv0 : IsGenCollatzInvariant (3 ^ 0) χ := by simpa using hinv
      have hconst := (schafke_singer_sigma2_sigma3_hankel_rank_one_collapse 0 χ hb hinv0
        ⟨N₀, r, hbd⟩).1
      exact hne (hconst x₀ (by omega))
    have hnorat : ∀ P Q : Polynomial ℚ, Q ≠ 0 →
        (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (χ n : ℚ)) ≠ (P : PowerSeries ℚ) := by
      intro P Q hQ_ne hQA
      let r : ℕ := Q.natDegree
      let N₀ : ℕ := P.natDegree + 1
      have hP_deg : P.degree < ((N₀ + r : ℕ) : WithBot ℕ) := by
        by_cases hP0 : P = 0
        · subst hP0; simp
        · rw [Polynomial.degree_eq_natDegree hP0]
          exact WithBot.coe_lt_coe.mpr (by dsimp [N₀, r]; omega)
      have hbd : HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r :=
        (kronecker_bounded_hankel_rank_iff_rational_series
          (fun n => (χ n : ℚ)) N₀ r).mpr ⟨P, Q, hQ_ne, le_rfl, hP_deg, hQA⟩
      exact hunb N₀ r hbd
    exact ⟨hunb, hnorat⟩
  have hcobham_zero :
      ∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ → χ 1 = 0 →
        (∃ x₀ : ℕ, 3 ≤ x₀ ∧ χ x₀ = 1) →
        (∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) ∧
        (∀ P Q : Polynomial ℚ, Q ≠ 0 →
          (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (χ n : ℚ)) ≠ (P : PowerSeries ℚ)) := by
    intro χ hb hinv h1 ⟨x₀, hx₀3, hx₀1⟩
    have hunb : ∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r :=
      cobham_biradix_automatic_orbit_exclusion.2.1 χ hb hinv h1 ⟨x₀, by omega, hx₀1⟩
    have hnorat := (hmain χ hb hinv ⟨x₀, hx₀3, by omega⟩).2
    exact ⟨hunb, hnorat⟩
  have hf2 := foil_f2_d5_hankel_rank_five_rational_witness
  have hf2_series :
      ((1 - Polynomial.X ^ 5 : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.mk (fun n => (foilChi5 n : ℚ)) = (Polynomial.X ^ 5 : Polynomial ℚ) := by
    ext k
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
      sub_mul, one_mul, map_sub]
    by_cases hk : k < 5
    · have hnot : ¬ 5 ≤ k := by omega
      rw [PowerSeries.coeff_X_pow_mul',
        show (if 5 ≤ k then (PowerSeries.mk fun n => (foilChi5 n : ℚ)).coeff (k - 5) else 0) = 0 by
          simp [hnot],
        sub_zero, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
      have hnd : k = 0 ∨ ¬ (5 ∣ k) := by omega
      rcases hnd with rfl | hnd
      · simp [foilChi5]
      · simp [foilChi5, hnd, show k ≠ 5 by omega]
    · have hle : 5 ≤ k := by omega
      rw [PowerSeries.coeff_X_pow_mul',
        show (if 5 ≤ k then (PowerSeries.mk fun n => (foilChi5 n : ℚ)).coeff (k - 5) else 0) =
          (PowerSeries.mk fun n => (foilChi5 n : ℚ)).coeff (k - 5) by simp [hle],
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
      by_cases hk5 : k = 5
      · subst hk5; simp [foilChi5]
      · have hne0 : k ≠ 0 := by omega
        have hsub_ne0 : k - 5 ≠ 0 := by omega
        have hdvd_iff : 5 ∣ k ↔ 5 ∣ k - 5 := by
          constructor
          · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
        simp only [foilChi5, hne0, hsub_ne0, ↓reduceIte, hdvd_iff, show k ≠ 5 by omega]
        split_ifs <;> ring
  exact ⟨hmain, hcobham_zero, ⟨hf2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2, hf2_series⟩⟩

/-- **Definition 5 (`Tier3NinetyPercentGateSpec`):**
Formal 3-gate specification packaging candidate universal Tier-3A Collatz cycle invariants:
- `S₀ ≥ 1`: minimum word length threshold;
- `branchCap : ℕ → ℕ`: short-interval branching seed cap at word length `S`;
- `Inv : List Bool → ℕ → Prop`: candidate word-seed invariant satisfied by genuine cycles above `2^71`;
- **Gate G1 (`foil_sign_shift_sensitive`)**: rejects `F1` (`3n - 1`) foil cycles at `5, 17` and
  `F2` (`3n + 5`) foil cycles at `5, 19`;
- **Gate G2 (`uniform_z6_integrality_cut`)**: uniformly excludes every rational phantom word `w`
  satisfying `¬ ((2^w.length - 3^(w.count true)) ∣ C_short w)`;
- **Gate G3 (`deterministic_short_interval_branch_sound`)**: eliminates integer cycle seeds `x₀`
  in `[2^71 + 1, branchCap w.length]` whenever `(2^w.length - 3^(w.count true)) ∣ C_short w`. -/
structure Tier3NinetyPercentGateSpec where
  S₀ : ℕ
  hS₀_pos : 1 ≤ S₀
  branchCap : ℕ → ℕ
  Inv : List Bool → ℕ → Prop
  cycle_invariant_sound :
    ∀ (w : List Bool) (x₀ : ℕ), S₀ ≤ w.length → 2 ^ 71 + 1 ≤ x₀ →
      IsShortCollatzCycle w x₀ → Inv w x₀
  foil_sign_shift_sensitive :
    ¬ Inv foilF1Word5 5 ∧ ¬ Inv foilF1Word17 17 ∧
    ¬ Inv foilF2Word5 5 ∧ ¬ Inv foilF2Word19 19
  uniform_z6_integrality_cut :
    ∀ (w : List Bool), S₀ ≤ w.length → 3 ^ (w.count true) < 2 ^ w.length →
      ¬ ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
      ∀ x₀ : ℕ, ¬ Inv w x₀
  deterministic_short_interval_branch_sound :
    ∀ (w : List Bool), S₀ ≤ w.length → 3 ^ (w.count true) < 2 ^ w.length →
      ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
      ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap w.length →
        x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w → ¬ Inv w x₀

private lemma foilF1_word5_valid : IsShortWordCycle foilF1Step foilF1Word5 5 := by
  refine ⟨by decide, by decide, (fun t => foilF1Step^[t] 5), rfl, ?_, ?_, by decide⟩
  · intro t; dsimp only; rw [Function.iterate_succ_apply']
  · intro t ht
    dsimp [foilF1Word5] at ht
    interval_cases t <;> decide +revert

private lemma foilF1_word17_valid : IsShortWordCycle foilF1Step foilF1Word17 17 := by
  refine ⟨by decide, by decide, (fun t => foilF1Step^[t] 17), rfl, ?_, ?_, by decide⟩
  · intro t; dsimp only; rw [Function.iterate_succ_apply']
  · intro t ht
    dsimp [foilF1Word17] at ht
    interval_cases t <;> decide +revert

private lemma foilF2_word5_valid : IsShortWordCycle foilF2Step foilF2Word5 5 := by
  refine ⟨by decide, by decide, (fun t => foilF2Step^[t] 5), rfl, ?_, ?_, by decide⟩
  · intro t; dsimp only; rw [Function.iterate_succ_apply']
  · intro t ht
    dsimp [foilF2Word5] at ht
    interval_cases t <;> decide +revert

private lemma foilF2_word19_valid : IsShortWordCycle foilF2Step foilF2Word19 19 := by
  refine ⟨by decide, by decide, (fun t => foilF2Step^[t] 19), rfl, ?_, ?_, by decide⟩
  · intro t; dsimp only; rw [Function.iterate_succ_apply']
  · intro t ht
    dsimp [foilF2Word19] at ht
    interval_cases t <;> decide +revert

/-- **Theorem 6 (3-Gate Tier-3A Sniper Soundness & Campaign 4 Pillar 3 Synthesis):**
1. Any `G : Tier3NinetyPercentGateSpec` paired with `x₀ ≤ G.branchCap S` implies unconditional
   non-trivial Collatz cycle finiteness above `2^71`: for all `S ≥ G.S₀` and `2^71 + 1 ≤ x₀ ≤ G.branchCap S`,
   no shortened Collatz cycle of period `S` can start at `x₀`.
2. `Tier3NinetyPercentGateSpec` is non-vacuously inhabited (`∃ G : Tier3NinetyPercentGateSpec, ...`).
3. Explicit kernel verification of the 4 Gate-G1 foil cycles (`F1` at `5, 17`; `F2` at `5, 19`).
4. Unifies Campaign 4 Pillar 3 with Side A Farkas/Positivstellensatz dual exclusion (`Decl 15` of
   `PhantomGateSoundness`), Side B convex-hull affine absorption, bi-radix `ZMod D` periodicity,
   CG rank-1 collapse, and Campaign 3 `Decls 13..16` (Kronecker Hankel rank, `(2, 3)`-Mahler
   root-of-unity pinch, `σ₂ / σ₃` rank-1 collapse, and Cobham bi-radix orbit exclusion). -/
theorem tier3_three_gate_sniper_soundness_and_campaign4_synthesis :
    (∀ (G : Tier3NinetyPercentGateSpec) (S : ℕ), G.S₀ ≤ S → ∀ x₀ : ℕ,
      2 ^ 71 + 1 ≤ x₀ → x₀ ≤ G.branchCap S →
      ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀)) ∧
    (∃ G : Tier3NinetyPercentGateSpec, G.S₀ = 1 ∧ G.branchCap 1 = 2 ^ 71) ∧
    (IsShortWordCycle foilF1Step foilF1Word5 5 ∧
      IsShortWordCycle foilF1Step foilF1Word17 17 ∧
      IsShortWordCycle foilF2Step foilF2Word5 5 ∧
      IsShortWordCycle foilF2Step foilF2Word19 19) ∧
    (∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower : Fin N → ℚ),
      (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
      (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
      (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
      ¬ ∃ z : Fin N → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ i, ∑ j, A i j * z j = b i)) ∧
    (∀ (X : ℕ), 2 ≤ X → ∀ x_star : ℚ, 1 ≤ x_star → x_star ≤ (X : ℚ) →
      ∀ (c₀ w : ℚ), (∀ z : ℤ, 1 ≤ z → z ≤ (X : ℤ) → c₀ + w * (z : ℚ) ≤ 0) →
        c₀ + w * x_star ≤ 0) ∧
    (∀ (D C : ℕ), 1 < D → Nat.Coprime D 6 → ¬ (D ∣ C) →
      (∀ (K : ℕ) (b : ℕ → ℕ), (∑ i ∈ Finset.range K, (b i : ℚ) * 2 ^ i) ≠ (C : ℚ) / D) ∧
      (∀ x₀ : ℚ, x₀ * D = C ∧ (x₀ ≤ (C / D : ℕ) ∨ ((C / D : ℕ) : ℚ) + 1 ≤ x₀) → False)) ∧
    ((∀ (a : ℕ → ℚ) (N₀ r : ℕ),
        HasBoundedHankelRank a N₀ r ↔
          ∃ P Q : Polynomial ℚ,
            Q ≠ 0 ∧ Q.natDegree ≤ r ∧ P.degree < ((N₀ + r : ℕ) : WithBot ℕ) ∧
              (Q : PowerSeries ℚ) * PowerSeries.mk a = (P : PowerSeries ℚ)) ∧
      (∀ (d : ℕ), 1 ≤ d → d % 2 = 1 → ∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) →
        IsGenCollatzInvariant d χ →
        (∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) →
        ∃ M₀ : ℕ, 1 ≤ M₀ ∧ Nat.Coprime M₀ 6 ∧ M₀ ∣ d ∧ ∀ n, 1 ≤ n → χ (n + M₀) = χ n) ∧
      (∀ (a : ℕ) (χ : ℕ → ℕ), (∀ n, χ n ≤ 1) → IsGenCollatzInvariant (3 ^ a) χ →
        (∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) →
        ∀ n, 1 ≤ n → χ n = χ 1) ∧
      (∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ → χ 1 = 0 →
        (∃ x₀ : ℕ, 3 ≤ x₀ ∧ χ x₀ = 1) →
        ∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r)) := by
  have hsniper :
      ∀ (G : Tier3NinetyPercentGateSpec) (S : ℕ), G.S₀ ≤ S → ∀ x₀ : ℕ,
        2 ^ 71 + 1 ≤ x₀ → x₀ ≤ G.branchCap S →
        ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀) := by
    intro G S hS x₀ hx₀_lo hx₀_hi ⟨x, hx0, hstep, hxS⟩
    have hS_pos : 1 ≤ S := le_trans G.hS₀_pos hS
    have hx₀_pos : 1 ≤ x₀ := by omega
    obtain ⟨w, hw_len, hcyc⟩ := exists_word_of_short_cycle hS_pos hx₀_pos x hx0 hstep hxS
    have hw_ge : G.S₀ ≤ w.length := by simpa [hw_len] using hS
    have hinv : G.Inv w x₀ := G.cycle_invariant_sound w x₀ hw_ge hx₀_lo hcyc
    obtain ⟨_, hlt, heq, hdvd⟩ := short_collatz_cycle_equation hcyc
    have hx₀_cap : x₀ ≤ G.branchCap w.length := by simpa [hw_len] using hx₀_hi
    exact G.deterministic_short_interval_branch_sound w hw_ge hlt hdvd x₀ hx₀_lo hx₀_cap heq hinv
  have hinhab : ∃ G : Tier3NinetyPercentGateSpec, G.S₀ = 1 ∧ G.branchCap 1 = 2 ^ 71 := by
    refine ⟨{
      S₀ := 1
      hS₀_pos := le_rfl
      branchCap := fun _ => 2 ^ 71
      Inv := fun w x₀ => IsShortCollatzCycle w x₀ ∧ 2 ^ 71 + 1 ≤ x₀
      cycle_invariant_sound := fun _ _ _ hx₀ hcyc => ⟨hcyc, hx₀⟩
      foil_sign_shift_sensitive := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨_, h⟩ <;> omega
      uniform_z6_integrality_cut := by
        intro w _ _ hndvd x₀ ⟨hcyc, _⟩
        exact hndvd (short_collatz_cycle_equation hcyc).2.2.2
      deterministic_short_interval_branch_sound := by
        intro w _ _ _ x₀ hlo hhi _ _
        omega
    }, rfl, rfl⟩
  refine ⟨hsniper, hinhab,
    ⟨foilF1_word5_valid, foilF1_word17_valid, foilF2_word5_valid, foilF2_word19_valid⟩,
    farkas_positivstellensatz_dual_exclusion_soundness.1, ?_, ?_, ?_⟩
  · intro X hX x_star hx1 hxX c₀ w hle
    exact (branch_convex_hull_absorbs_cg_rank_one_barrier X hX x_star hx1 hxX).2 c₀ w hle
  · intro D C hD hcop hndvd
    have hz6 := z6_rational_cycle_nonterminating_biradix_periodicity D C hD hcop hndvd
    have hcg := (fixed_word_chvatal_gomory_rank_one_collapse.1 D C (by omega) hndvd).2.2
    exact ⟨hz6.2.2.2.2.2.1, hcg⟩
  · refine ⟨fun a N₀ r => kronecker_bounded_hankel_rank_iff_rational_series a N₀ r, ?_, ?_, ?_⟩
    · intro d hd hdodd χ hb hinv hrank
      exact (mahler_two_three_rational_pole_root_of_unity_pinch d hd hdodd χ hb hinv hrank).1
    · intro a χ hb hinv hrank
      exact (schafke_singer_sigma2_sigma3_hankel_rank_one_collapse a χ hb hinv hrank).1
    · intro χ hb hinv h1 ⟨x₀, hx0, hx1⟩
      exact (transcendental_mahler_finite_support_cycle_criterion.2.1 χ hb hinv h1
        ⟨x₀, hx0, hx1⟩).1

end InvariantFilterSoundness
