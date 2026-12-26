/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

/-!
# General-Base Disjoint Forests, Spines, Pillai Locks, & `(p, b)` Kirchhoff Operators

Pure-Mathlib module with **zero** internal Collatz imports (imports only `Mathlib.*` and
`ProjectiveDigitErasureAlgebraBase`):

Extracted base module (`GeneralBaseSingleExpOpBase.lean`) preserving namespace
`CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase`:

1. **Abstract deterministic-map backward forests & coalescent basins:**
   `pairwiseDisjoint_reachesSet_iff_antichain` and `tailCoalescent_equivalence`.
2. **Arbitrary-base constant-valuation rational-centre & two-block Pillai laws:**
   `const_val_rational_centre_identity`, `const_val_rational_centre_dvd`, and
   `two_block_pillai_dual_divisibility_lock`.
3. **General-base `(p, b)` Kirchhoff operator (`Nat.Prime p`, `2 ≤ b`, `Nat.Coprime b p`):**
   Instantiates `ProjectiveDigitErasureAlgebraBase` on `CoprimeTower p r`, proving exact
   eigenvalue `λ_{p, b}^{(A)}(s) = p^(s - 1) * (1 - b^(-s * A)) / (b^s - 1)`, exact dead-coset
   support cardinality `ord_p(b)` with base-flip witnesses (`p = 7`: `3` vs `6`; `p = 11`:
   `10` vs `5`), and the Kakutani corner threshold `s_sing(p, b) = log(p / (p - 1)) / log b`.
-/

namespace CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

open scoped BigOperators
open CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

/-! ## 1. Abstract Backward Forest Antichains & Coalescent Basins -/

/-- `x` reaches `w` under forward iteration of a deterministic map `T`. -/
def reaches {α : Type*} (T : α → α) (w x : α) : Prop :=
  ∃ k : ℕ, (T^[k]) x = w

/-- Backward preimage tree rooted at `w`. -/
def reachesSet {α : Type*} (T : α → α) (w : α) : Set α :=
  {x : α | reaches T w x}

/-- Distinct backward trees are pairwise disjoint iff their roots form a `reaches`-antichain. -/
theorem pairwiseDisjoint_reachesSet_iff_antichain {α : Type*} {T : α → α} {W : Set α} :
    W.PairwiseDisjoint (reachesSet T) ↔
      ∀ u ∈ W, ∀ v ∈ W, reaches T v u → u = v := by
  constructor
  · intro hdisj u hu v hv ⟨k, hk⟩
    by_contra hne
    have hmem_u : u ∈ reachesSet T u := ⟨0, rfl⟩
    have hmem_v : u ∈ reachesSet T v := ⟨k, hk⟩
    have hd := hdisj hu hv hne
    exact Set.disjoint_left.mp hd hmem_u hmem_v
  · intro hanti u hu v hv hne
    change Disjoint (reachesSet T u) (reachesSet T v)
    rw [Set.disjoint_left]
    intro x ⟨j, hj⟩ ⟨k, hk⟩
    by_cases hjk : j ≤ k
    · have hvu : reaches T v u :=
        ⟨k - j, by rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk, hk]⟩
      exact hne (hanti u hu v hv hvu)
    · have huv : reaches T u v :=
        ⟨j - k, by rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hj]⟩
      exact hne (hanti v hv u hu huv).symm

/-- Tail-coalescence equivalence relation of a deterministic dynamical system `T`. -/
def tailCoalescent {α : Type*} (T : α → α) (x y : α) : Prop :=
  ∃ j k : ℕ, (T^[j]) x = (T^[k]) y

theorem tailCoalescent_equivalence {α : Type*} (T : α → α) :
    Equivalence (tailCoalescent T) where
  refl := fun _ => ⟨0, 0, rfl⟩
  symm := fun ⟨j, k, h⟩ => ⟨k, j, h.symm⟩
  trans := fun ⟨j1, k1, h1⟩ ⟨j2, k2, h2⟩ =>
    ⟨j2 + j1, k2 + k1, by
      rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply,
        add_comm j2 k1, Function.iterate_add_apply, h2, ← Function.iterate_add_apply,
        add_comm k1 k2]⟩

theorem tailCoalescent_basins_pairwiseDisjoint {α : Type*} (T : α → α) :
    ∀ x y : α, ¬ tailCoalescent T x y →
      Disjoint {z : α | tailCoalescent T x z} {z : α | tailCoalescent T y z} := by
  intro x y hnot
  rw [Set.disjoint_left]
  intro z hxz hyz
  have heq := tailCoalescent_equivalence T
  exact hnot (heq.trans hxz (heq.symm hyz))

/-! ## 2. Arbitrary-Base Constant-Valuation Rational-Centre & Pillai Locks -/

/-- Exact integer rational-centre invariant for `L` constant-valuation steps `m * x_k + c = b_v * x_{k+1}`. -/
theorem const_val_rational_centre_identity (m b_v c : ℤ) (x : ℕ → ℤ) :
    ∀ L : ℕ, (∀ k < L, m * x k + c = b_v * x (k + 1)) →
      b_v ^ L * ((m - b_v) * x L + c) = m ^ L * ((m - b_v) * x 0 + c)
  | 0, _ => by simp
  | L + 1, hstep => by
      have ih := const_val_rational_centre_identity m b_v c x L (fun k hk => hstep k (by omega))
      have hlast := hstep L (Nat.lt_succ_self L)
      have h1 : b_v * ((m - b_v) * x (L + 1) + c) = m * ((m - b_v) * x L + c) := by
        calc b_v * ((m - b_v) * x (L + 1) + c)
            = (m - b_v) * (b_v * x (L + 1)) + b_v * c := by ring
          _ = (m - b_v) * (m * x L + c) + b_v * c := by rw [hlast]
          _ = m * ((m - b_v) * x L + c) := by ring
      calc b_v ^ (L + 1) * ((m - b_v) * x (L + 1) + c)
          = b_v ^ L * (b_v * ((m - b_v) * x (L + 1) + c)) := by rw [pow_succ]; ring
        _ = b_v ^ L * (m * ((m - b_v) * x L + c)) := by rw [h1]
        _ = m * (b_v ^ L * ((m - b_v) * x L + c)) := by ring
        _ = m * (m ^ L * ((m - b_v) * x 0 + c)) := by rw [ih]
        _ = m ^ (L + 1) * ((m - b_v) * x 0 + c) := by rw [pow_succ]; ring

/-- Coprime divisibility forced by a length-`L` constant-valuation spine. -/
theorem const_val_rational_centre_dvd {m b_v c : ℤ} (hcop : IsCoprime b_v m) (x : ℕ → ℤ)
    (L : ℕ) (hstep : ∀ k < L, m * x k + c = b_v * x (k + 1)) :
    b_v ^ L ∣ ((m - b_v) * x 0 + c) := by
  have hid := const_val_rational_centre_identity m b_v c x L hstep
  have hdvd : b_v ^ L ∣ m ^ L * ((m - b_v) * x 0 + c) :=
    ⟨(m - b_v) * x L + c, hid.symm⟩
  exact (hcop.pow (m := L) (n := L)).dvd_of_dvd_mul_left hdvd

/-- Arbitrary-base two-block `(m, b₁, b₂)` Pillai dual divisibility lock. -/
theorem two_block_pillai_dual_divisibility_lock {m b₁ b₂ c x₀ : ℤ} {L M : ℕ}
    (hcop₁ : IsCoprime b₁ m) (hcop₂ : IsCoprime m b₂)
    (hplus : (b₁ ^ L * b₂ ^ M - m ^ (L + M)) * ((m - b₁) * x₀ + c) =
      c * (b₂ - b₁) * b₁ ^ L * (b₂ ^ M - m ^ M))
    (hminus : (b₁ ^ L * b₂ ^ M - m ^ (L + M)) * ((b₂ - m) * x₀ - c) =
      c * (b₂ - b₁) * m ^ M * (m ^ L - b₁ ^ L)) :
    b₁ ^ L ∣ ((m - b₁) * x₀ + c) ∧ m ^ M ∣ ((b₂ - m) * x₀ - c) := by
  have hd1 : b₁ ^ L ∣ m ^ (L + M) * ((m - b₁) * x₀ + c) := by
    refine ⟨b₂ ^ M * ((m - b₁) * x₀ + c) - c * (b₂ - b₁) * (b₂ ^ M - m ^ M), ?_⟩
    linarith [hplus]
  have hd1' : b₁ ^ L ∣ ((m - b₁) * x₀ + c) :=
    (hcop₁.pow (m := L) (n := L + M)).dvd_of_dvd_mul_left hd1
  have hd2 : m ^ M ∣ b₁ ^ L * b₂ ^ M * ((b₂ - m) * x₀ - c) := by
    refine ⟨m ^ L * ((b₂ - m) * x₀ - c) + c * (b₂ - b₁) * (m ^ L - b₁ ^ L), ?_⟩
    rw [pow_add] at hminus; linarith [hminus]
  have hcm : IsCoprime (m ^ M) (b₁ ^ L * b₂ ^ M) :=
    (hcop₁.symm.pow (m := M) (n := L)).mul_right (hcop₂.pow (m := M) (n := M))
  exact ⟨hd1', hcm.dvd_of_dvd_mul_left hd2⟩

/-! ## 3. General-Base `(p, b)` Kirchhoff Operator via `ProjectiveDigitErasureAlgebraBase` -/

/-- Coprime residue tower `(ℤ / p^(r + 1) ℤ)^×`. -/
abbrev CoprimeTower (p r : ℕ) : Type :=
  {x : Fin (p ^ (r + 1)) // x.val % p ≠ 0}

instance instNonemptyCoprimeTower (p r : ℕ) [Fact (Nat.Prime p)] :
    Nonempty (CoprimeTower p r) := by
  have hp : Nat.Prime p := Fact.out
  refine ⟨⟨⟨1, Nat.one_lt_pow (Nat.succ_ne_zero r) hp.one_lt⟩, ?_⟩⟩
  rw [Nat.mod_eq_of_lt hp.one_lt]; decide

/-- Canonical projection `(ℤ / p^(r + 2) ℤ)^× → (ℤ / p^(r + 1) ℤ)^×`. -/
def coprimeTowerProj (p : ℕ) (r : ℕ) (x : CoprimeTower p (r + 1)) : CoprimeTower p r :=
  ⟨⟨x.1.val % p ^ (r + 1), Nat.mod_lt _ (by
      have hp : 0 < p := by
        by_contra h0; push Not at h0
        have : p = 0 := by omega
        subst this; have := x.1.isLt; simp at this
      exact pow_pos hp _)⟩, by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero r))]
    exact x.2⟩

lemma coprimeTower_fiber_card {p : ℕ} (hp : Nat.Prime p) (r : ℕ) (y : CoprimeTower p r) :
    (Finset.univ.filter (fun x : CoprimeTower p (r + 1) => coprimeTowerProj p r x = y)).card = p := by
  have hQ : 0 < p ^ (r + 1) := pow_pos hp.pos _
  let lift : Fin p → CoprimeTower p (r + 1) := fun j =>
    ⟨⟨y.1.val + j.val * p ^ (r + 1), by
        have h1 : y.1.val < p ^ (r + 1) := y.1.isLt
        have h2 : j.val + 1 ≤ p := j.isLt
        have hp_pow : p ^ (r + 1 + 1) = p ^ (r + 1) * p := Nat.pow_succ p (r + 1)
        nlinarith⟩, by
      have hdvd : p ∣ p ^ (r + 1) := dvd_pow_self p (Nat.succ_ne_zero r)
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, mul_zero, Nat.zero_mod,
        add_zero, Nat.mod_mod]
      exact y.2⟩
  have hbij : Finset.univ.filter (fun x : CoprimeTower p (r + 1) => coprimeTowerProj p r x = y) =
      Finset.univ.image lift := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hmod : x.1.val % p ^ (r + 1) = y.1.val :=
        congrArg (fun z => z.1.val) hx
      have hlt : x.1.val / p ^ (r + 1) < p := by
        rw [Nat.div_lt_iff_lt_mul hQ]
        have hxlt : x.1.val < p ^ (r + 1 + 1) := x.1.isLt
        have hp_pow : p ^ (r + 1 + 1) = p * p ^ (r + 1) := by rw [Nat.pow_succ, mul_comm]
        omega
      refine ⟨⟨x.1.val / p ^ (r + 1), hlt⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext
      dsimp only [lift]
      rw [← hmod, mul_comm, Nat.mod_add_div]
    · rintro ⟨j, rfl⟩
      apply Subtype.ext; apply Fin.ext
      dsimp only [coprimeTowerProj, lift]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.1.isLt]
  have hinj : Function.Injective lift := by
    intro j1 j2 h
    have hv := congrArg (fun z => z.1.val) h
    dsimp only [lift] at hv
    have : j1.val = j2.val := Nat.eq_of_mul_eq_mul_right hQ (by omega)
    exact Fin.ext this
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_fin]

lemma card_coprimeTower (p : ℕ) (hp : Nat.Prime p) (r : ℕ) :
    Fintype.card (CoprimeTower p r) = (p - 1) * p ^ r := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  induction r with
  | zero =>
      simp only [pow_zero, mul_one]
      have heq : (Finset.univ.filter (fun x : Fin p => x.val % p ≠ 0)).card = p - 1 := by
        have : Finset.univ.filter (fun x : Fin p => x.val % p ≠ 0) =
            Finset.univ.erase ⟨0, hp.pos⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, Fin.ext_iff, Nat.mod_eq_of_lt x.isLt]
          exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hcard_eq : Fintype.card (CoprimeTower p 0) =
          (Finset.univ.filter (fun x : Fin p => x.val % p ≠ 0)).card := by
        rw [Fintype.card_subtype]
        refine Finset.card_bij
          (fun x _ => ⟨x.val, by simpa [pow_one] using x.isLt⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          (fun x1 _ x2 _ h => Fin.ext (by
            have : x1.val = x2.val := congrArg (fun z : Fin p => z.val) h
            exact this))
          (fun z hz => ⟨⟨z.val, by simpa [pow_one] using z.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
      rw [hcard_eq, heq]
  | succ r ih =>
      have hc := card_tower_succ (coprimeTowerProj p) p (coprimeTower_fiber_card hp) r
      rw [hc, ih, pow_succ]; ring

/-- Helper constructing a `CoprimeTower p r` element from `n : ℤ` when coprime to `p`. -/
def mkCoprimeTower (p : ℕ) (hp : Nat.Prime p) (r : ℕ) (n : ℤ)
    (hnd : ((n.emod ((p : ℤ) ^ (r + 1))).toNat) % p ≠ 0) : CoprimeTower p r :=
  ⟨⟨(n.emod ((p : ℤ) ^ (r + 1))).toNat, by
      have hQ : (0 : ℤ) < (p : ℤ) ^ (r + 1) := pow_pos (by exact_mod_cast hp.pos) _
      have hlt : n % (p : ℤ) ^ (r + 1) < (p : ℤ) ^ (r + 1) := Int.emod_lt_of_pos n hQ
      have hnn : 0 ≤ n % (p : ℤ) ^ (r + 1) := Int.emod_nonneg n hQ.ne'
      change (n % (p : ℤ) ^ (r + 1)).toNat < p ^ (r + 1)
      exact (Int.toNat_lt hnn).mpr (by simpa [Int.natCast_pow] using hlt)⟩, hnd⟩

/-- Single-exponent general-base `(p, b)` backward operator `S_{p, b, r, a}^{(c)}`. -/
noncomputable def genBaseSingleExpOp (p : ℕ) (hp : Nat.Prime p) (b : ℕ) (c : ℤ) (a : ℕ)
    (r : ℕ) (f : CoprimeTower p r → ℝ) (y : CoprimeTower p r) : ℝ :=
  let Q : ℤ := (p : ℤ) ^ (r + 1)
  (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
    let num : ℤ := (b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * Q) - c
    if h : num % (p : ℤ) = 0 ∧ ((num / (p : ℤ)).emod Q).toNat % p ≠ 0 then
      f (mkCoprimeTower p hp r (num / (p : ℤ)) h.2)
    else 0

private lemma emod_toNat_mod_p (p : ℕ) (hp : Nat.Prime p) (r : ℕ) (z : ℤ) :
    ((z.emod ((p : ℤ) ^ (r + 1))).toNat) % p = (z.emod (p : ℤ)).toNat := by
  have hQ : (0 : ℤ) < (p : ℤ) ^ (r + 1) := pow_pos (by exact_mod_cast hp.pos) _
  have hdvd : (p : ℤ) ∣ (p : ℤ) ^ (r + 1) := dvd_pow_self (p : ℤ) (Nat.succ_ne_zero r)
  have hnn : 0 ≤ z % (p : ℤ) ^ (r + 1) := Int.emod_nonneg z hQ.ne'
  have hnn2 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by exact_mod_cast hp.pos.ne')
  have h1 : (((z % (p : ℤ) ^ (r + 1)).toNat % p : ℕ) : ℤ) = z % (p : ℤ) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn, Int.emod_emod_of_dvd z hdvd]
  change ((z % (p : ℤ) ^ (r + 1)).toNat) % p = (z % (p : ℤ)).toNat
  omega

private lemma num_mod_p_eq (p b a r : ℕ) (c : ℤ) (y : CoprimeTower p r) (j : ℕ) :
    ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c) % (p : ℤ) =
      ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) := by
  have heq : (b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c =
      ((b : ℤ) ^ a * (y.1.val : ℤ) - c) + ((b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ r) * (p : ℤ) := by
    rw [pow_succ (p : ℤ) r]; ring
  rw [heq, Int.add_mul_emod_self_right]

private lemma sum_perm_mod_p_range {p b a : ℕ} (hp : Nat.Prime p) (hbp : Nat.Coprime b p)
    (q0 : ℤ) (g : Fin p → ℝ) :
    ∑ j ∈ Finset.range p, g ⟨((q0 + (b : ℤ) ^ a * (j : ℤ)).emod (p : ℤ)).toNat, by
        have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have hlt : (q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
        have hnn : 0 ≤ (q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
        change ((q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ)).toNat < p
        omega⟩ =
      ∑ x : Fin p, g x := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let φ : Fin p → Fin p := fun j =>
    ⟨((q0 + (b : ℤ) ^ a * (j.val : ℤ)).emod (p : ℤ)).toNat, by
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hlt : (q0 + (b : ℤ) ^ a * (j.val : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
      have hnn : 0 ≤ (q0 + (b : ℤ) ^ a * (j.val : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
      change ((q0 + (b : ℤ) ^ a * (j.val : ℤ)) % (p : ℤ)).toNat < p
      omega⟩
  have hinj : Function.Injective φ := by
    intro j1 j2 h
    have hv : ((q0 + (b : ℤ) ^ a * (j1.val : ℤ)) % (p : ℤ)).toNat =
        ((q0 + (b : ℤ) ^ a * (j2.val : ℤ)) % (p : ℤ)).toNat := congrArg Fin.val h
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have h1 : 0 ≤ (q0 + (b : ℤ) ^ a * (j1.val : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
    have h2 : 0 ≤ (q0 + (b : ℤ) ^ a * (j2.val : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
    have hm : (q0 + (b : ℤ) ^ a * (j1.val : ℤ)) % (p : ℤ) =
        (q0 + (b : ℤ) ^ a * (j2.val : ℤ)) % (p : ℤ) := by omega
    have hz : ((b : ZMod p) ^ a) * (j1.val : ZMod p) = ((b : ZMod p) ^ a) * (j2.val : ZMod p) := by
      have hz' : ((q0 + (b : ℤ) ^ a * (j1.val : ℤ) : ℤ) : ZMod p) =
          ((q0 + (b : ℤ) ^ a * (j2.val : ℤ) : ℤ) : ZMod p) := by
        rw [← ZMod.intCast_mod _ p, ← ZMod.intCast_mod (q0 + (b : ℤ) ^ a * (j2.val : ℤ)) p, hm]
      push_cast at hz'; exact add_left_cancel hz'
    have hu : IsUnit ((b : ZMod p) ^ a) := ((ZMod.isUnit_iff_coprime b p).mpr hbp).pow a
    have hjz : (j1.val : ZMod p) = (j2.val : ZMod p) := hu.mul_left_cancel hz
    exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt j1.isLt, Nat.mod_eq_of_lt j2.isLt] using congrArg ZMod.val hjz)
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hinj
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective φ hbij) g

lemma genBaseSingleExpOp_succ_eq_fibreAvg {p b : ℕ} (hp : Nat.Prime p)
    (hbp : Nat.Coprime b p) (c : ℤ) (a r : ℕ)
    (f : CoprimeTower p (r + 1) → ℝ) (y : CoprimeTower p (r + 1)) :
    let num0 : ℤ := (b : ℤ) ^ a * (y.1.val : ℤ) - c
    genBaseSingleExpOp p hp b c a (r + 1) f y =
      if h : num0 % (p : ℤ) = 0 ∧ (((num0 / (p : ℤ)).emod ((p : ℤ) ^ (r + 1))).toNat) % p ≠ 0 then
        fibreAvg (coprimeTowerProj p) p r f (mkCoprimeTower p hp r (num0 / (p : ℤ)) h.2)
      else 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hQ : (0 : ℤ) < (p : ℤ) ^ (r + 2) := pow_pos hpZ _
  have hQr : (0 : ℤ) < (p : ℤ) ^ (r + 1) := pow_pos hpZ _
  intro num0
  by_cases hdiv : num0 % (p : ℤ) = 0
  · set q0 : ℤ := num0 / (p : ℤ)
    have hnum_div : ∀ j : ℕ,
        ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 2)) - c) / (p : ℤ) =
          q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1) := fun j => by
      have heq : (b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 2)) - c =
          (p : ℤ) * (q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1)) := by
        have hq : (p : ℤ) * q0 = num0 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv)
        dsimp only [num0] at hq
        rw [pow_succ (p : ℤ) (r + 1)]; linarith
      rw [heq, Int.mul_ediv_cancel_left _ hpZ.ne']
    by_cases hnd0 : ((q0.emod ((p : ℤ) ^ (r + 1))).toNat) % p ≠ 0
    · rw [dif_pos ⟨hdiv, hnd0⟩]
      have hnd_p : (q0.emod (p : ℤ)).toNat ≠ 0 := by
        rw [← emod_toNat_mod_p p hp r]; exact hnd0
      have hcond : ∀ j : ℕ,
          ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 2)) - c) % (p : ℤ) = 0 ∧
          ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 2)) - c) / (p : ℤ)).emod
            ((p : ℤ) ^ (r + 2))).toNat % p ≠ 0 := fun j => by
        refine ⟨by rw [num_mod_p_eq p b a (r + 1) c y j]; exact hdiv, ?_⟩
        rw [hnum_div j, emod_toNat_mod_p p hp (r + 1)]
        obtain ⟨t, ht⟩ := dvd_pow_self (p : ℤ) (Nat.succ_ne_zero r)
        change ((q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ)).toNat ≠ 0
        rw [show q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1) =
            q0 + ((b : ℤ) ^ a * (j : ℤ) * t) * (p : ℤ) by rw [ht]; ring,
          Int.add_mul_emod_self_right]
        exact hnd_p
      let x0 : CoprimeTower p r := mkCoprimeTower p hp r q0 hnd0
      unfold genBaseSingleExpOp fibreAvg; dsimp only
      congr 1
      refine (Finset.sum_congr rfl fun j _ => dif_pos (hcond j)).trans ?_
      refine Finset.sum_bij (fun j _ =>
          mkCoprimeTower p hp (r + 1) (q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1))
            (by rw [← hnum_div j]; exact (hcond j).2))
        (fun j _ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply Subtype.ext; apply Fin.ext
          dsimp only [coprimeTowerProj, mkCoprimeTower, x0]
          set z0 : ℤ := q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1)
          have hnn : 0 ≤ z0 % (p : ℤ) ^ (r + 2) := Int.emod_nonneg z0 hQ.ne'
          have hdvd : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (r + 2) := pow_dvd_pow _ (by omega)
          have hz : (((z0 % (p : ℤ) ^ (r + 2)).toNat % p ^ (r + 1) : ℕ) : ℤ) =
              q0 % (p : ℤ) ^ (r + 1) := by
            rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg hnn,
              Int.emod_emod_of_dvd _ hdvd]
            dsimp only [z0]
            exact Int.add_mul_emod_self_right q0 ((b : ℤ) ^ a * (j : ℤ)) ((p : ℤ) ^ (r + 1))
          change (z0 % (p : ℤ) ^ (r + 2)).toNat % p ^ (r + 1) = (q0 % (p : ℤ) ^ (r + 1)).toNat
          have hnnq : 0 ≤ q0 % (p : ℤ) ^ (r + 1) := Int.emod_nonneg _ hQr.ne'
          exact Int.natCast_inj.mp (by rw [hz, Int.toNat_of_nonneg hnnq]))
        (fun j1 hj1 j2 hj2 heq => by
          have hv := congrArg (fun z => z.1.val) heq
          dsimp only [mkCoprimeTower] at hv
          have hv' : ((q0 + (b : ℤ) ^ a * (j1 : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2)).toNat =
              ((q0 + (b : ℤ) ^ a * (j2 : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2)).toNat := hv
          have h1 : 0 ≤ (q0 + (b : ℤ) ^ a * (j1 : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2) :=
            Int.emod_nonneg _ hQ.ne'
          have h2 : 0 ≤ (q0 + (b : ℤ) ^ a * (j2 : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2) :=
            Int.emod_nonneg _ hQ.ne'
          have hm : (q0 + (b : ℤ) ^ a * (j1 : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2) =
              (q0 + (b : ℤ) ^ a * (j2 : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2) := by
            have := congrArg (fun n : ℕ => (n : ℤ)) hv'
            rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
          have hdvd_diff : (p : ℤ) ^ (r + 2) ∣
              ((p : ℤ) ^ (r + 1) * ((b : ℤ) ^ a * ((j1 : ℤ) - (j2 : ℤ)))) := by
            have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm
            rw [show (q0 + (b : ℤ) ^ a * (j1 : ℤ) * (p : ℤ) ^ (r + 1)) -
                (q0 + (b : ℤ) ^ a * (j2 : ℤ) * (p : ℤ) ^ (r + 1)) =
                (p : ℤ) ^ (r + 1) * ((b : ℤ) ^ a * ((j1 : ℤ) - (j2 : ℤ))) by ring] at this
            exact Int.dvd_of_emod_eq_zero this
          rw [pow_succ (p : ℤ) (r + 1)] at hdvd_diff
          have hdvd_p : (p : ℤ) ∣ (b : ℤ) ^ a * ((j1 : ℤ) - (j2 : ℤ)) :=
            (mul_dvd_mul_iff_left hQr.ne').mp hdvd_diff
          have hcop_ba : IsCoprime (p : ℤ) ((b : ℤ) ^ a) :=
            (Nat.isCoprime_iff_coprime.mpr hbp.symm).pow_right
          have hd_sub : (p : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) := hcop_ba.dvd_of_dvd_mul_left hdvd_p
          have hlt1 : (j1 : ℤ) < (p : ℤ) := by exact_mod_cast Finset.mem_range.mp hj1
          have hlt2 : (j2 : ℤ) < (p : ℤ) := by exact_mod_cast Finset.mem_range.mp hj2
          obtain ⟨k, hk⟩ := hd_sub
          have hk0 : k = 0 := by nlinarith
          subst hk0; omega)
        (fun z hz => by
          have hmod_z : z.1.val % p ^ (r + 1) = (q0 % (p : ℤ) ^ (r + 1)).toNat :=
            congrArg (fun w => w.1.val) (Finset.mem_filter.mp hz).2
          have hdiff_d : (p : ℤ) ^ (r + 1) ∣ ((z.1.val : ℤ) - q0) := by
            have hnn : 0 ≤ q0 % (p : ℤ) ^ (r + 1) := Int.emod_nonneg q0 hQr.ne'
            have : (z.1.val : ℤ) % (p : ℤ) ^ (r + 1) = q0 % (p : ℤ) ^ (r + 1) := by
              have hcast := congrArg (fun n : ℕ => (n : ℤ)) hmod_z
              rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg hnn] at hcast
              exact hcast
            exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp this)
          obtain ⟨t, ht⟩ := hdiff_d
          have hba_unit : IsUnit ((b : ZMod p) ^ a) := ((ZMod.isUnit_iff_coprime b p).mpr hbp).pow a
          let jZ : ZMod p := ((b : ZMod p) ^ a)⁻¹ * (t : ZMod p)
          refine ⟨jZ.val, Finset.mem_range.mpr (ZMod.val_lt jZ), ?_⟩
          apply Subtype.ext; apply Fin.ext; dsimp only [mkCoprimeTower]
          have hj_eq : ((b : ZMod p) ^ a) * (jZ.val : ZMod p) = (t : ZMod p) := by
            rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
            rw [← mul_assoc, ZMod.mul_inv_of_unit _ hba_unit, one_mul]
          have hp_dvd : (p : ℤ) ∣ ((b : ℤ) ^ a * (jZ.val : ℤ) - t) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; rw [hj_eq, sub_self])
          have hQ_dvd : (p : ℤ) ^ (r + 2) ∣
              ((q0 + (b : ℤ) ^ a * (jZ.val : ℤ) * (p : ℤ) ^ (r + 1)) - (z.1.val : ℤ)) := by
            rw [show (q0 + (b : ℤ) ^ a * (jZ.val : ℤ) * (p : ℤ) ^ (r + 1)) - (z.1.val : ℤ) =
                (p : ℤ) ^ (r + 1) * ((b : ℤ) ^ a * (jZ.val : ℤ) - t) by linarith [ht],
              pow_succ (p : ℤ) (r + 1)]
            exact mul_dvd_mul_left _ hp_dvd
          have hm_eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hQ_dvd)
          have hz_lt : (z.1.val : ℤ) < (p : ℤ) ^ (r + 2) := by exact_mod_cast z.1.isLt
          change ((q0 + (b : ℤ) ^ a * (jZ.val : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ) ^ (r + 2)).toNat = z.1.val
          rw [hm_eq, Int.emod_eq_of_lt (by omega) hz_lt]; exact Int.toNat_natCast z.1.val)
        (fun j _ => by congr 1; apply Subtype.ext; apply Fin.ext; dsimp only [mkCoprimeTower]; rw [hnum_div j])
    · have hnd_p : ¬ (q0.emod (p : ℤ)).toNat ≠ 0 := by
        rw [← emod_toNat_mod_p p hp r]; exact hnd0
      rw [dif_neg (fun h => hnd0 h.2)]
      unfold genBaseSingleExpOp; dsimp only
      rw [Finset.sum_eq_zero fun j _ => by
        have hbad : ¬ ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 2)) - c) / (p : ℤ)).emod
            ((p : ℤ) ^ (r + 2))).toNat % p ≠ 0 := by
          rw [hnum_div j, emod_toNat_mod_p p hp (r + 1)]
          obtain ⟨t, ht⟩ := dvd_pow_self (p : ℤ) (Nat.succ_ne_zero r)
          change ¬ ((q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1)) % (p : ℤ)).toNat ≠ 0
          rw [show q0 + (b : ℤ) ^ a * (j : ℤ) * (p : ℤ) ^ (r + 1) =
              q0 + ((b : ℤ) ^ a * (j : ℤ) * t) * (p : ℤ) by rw [ht]; ring,
            Int.add_mul_emod_self_right]
          exact hnd_p
        exact dif_neg (fun h => hbad h.2), mul_zero]
  · rw [dif_neg (fun h => hdiv h.1)]
    unfold genBaseSingleExpOp; dsimp only
    rw [Finset.sum_eq_zero fun j _ =>
      dif_neg (fun h => hdiv (by rw [← num_mod_p_eq p b a (r + 1) c y j]; exact h.1)), mul_zero]

lemma genBaseSingleExpOp_zero_eval_of_mod_zero {p b : ℕ} (hp : Nat.Prime p)
    (hbp : Nat.Coprime b p) (c : ℤ) (a : ℕ) (g : CoprimeTower p 0 → ℝ) (y : CoprimeTower p 0)
    (hdiv : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) = 0) :
    genBaseSingleExpOp p hp b c a 0 g y = (1 / (p : ℝ)) * ∑ x : CoprimeTower p 0, g x := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set q0 : ℤ := ((b : ℤ) ^ a * (y.1.val : ℤ) - c) / (p : ℤ)
  have hnum_div : ∀ j : ℕ,
      ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ 1) - c) / (p : ℤ) =
        q0 + (b : ℤ) ^ a * (j : ℤ) := fun j => by
    have hq : (p : ℤ) * q0 = (b : ℤ) ^ a * (y.1.val : ℤ) - c :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv)
    have heq : (b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ 1) - c =
        (p : ℤ) * (q0 + (b : ℤ) ^ a * (j : ℤ)) := by
      rw [pow_one (p : ℤ)]; linarith
    rw [heq, Int.mul_ediv_cancel_left _ hpZ.ne']
  unfold genBaseSingleExpOp; dsimp only; congr 1
  let gExt : Fin p → ℝ := fun x =>
    if hx : x.val % p ≠ 0 then g ⟨⟨x.val, by simpa [pow_one] using x.isLt⟩, hx⟩ else 0
  have hterm : ∀ j ∈ Finset.range p,
      (if h : ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) % (p : ℤ) = 0 ∧
          ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) / (p : ℤ)).emod
            ((p : ℤ) ^ (0 + 1))).toNat % p ≠ 0 then
        g (mkCoprimeTower p hp 0 (((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) / (p : ℤ)) h.2)
      else 0) = gExt ⟨((q0 + (b : ℤ) ^ a * (j : ℤ)).emod (p : ℤ)).toNat, by
        have hlt : (q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
        have hnn : 0 ≤ (q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
        change ((q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ)).toNat < p; omega⟩ := by
    intro j _
    have hm1 : ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) % (p : ℤ) = 0 := by
      rw [num_mod_p_eq p b a 0 c y j]; exact hdiv
    have hq1 : ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) / (p : ℤ) =
        q0 + (b : ℤ) ^ a * (j : ℤ) := by
      change ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ 1) - c) / (p : ℤ) = _
      exact hnum_div j
    have hlt_j : ((q0 + (b : ℤ) ^ a * (j : ℤ)).emod (p : ℤ)).toNat < p := by
      have hlt : (q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
      have hnn : 0 ≤ (q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
      change ((q0 + (b : ℤ) ^ a * (j : ℤ)) % (p : ℤ)).toNat < p; omega
    have hmod_id : ((q0 + (b : ℤ) ^ a * (j : ℤ)).emod ((p : ℤ) ^ (0 + 1))).toNat % p =
        ((q0 + (b : ℤ) ^ a * (j : ℤ)).emod (p : ℤ)).toNat % p := by
      rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one, Nat.mod_eq_of_lt hlt_j]
    dsimp only [gExt]
    by_cases hnz : ((q0 + (b : ℤ) ^ a * (j : ℤ)).emod (p : ℤ)).toNat % p ≠ 0
    · have hcond : ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) % (p : ℤ) = 0 ∧
          ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) / (p : ℤ)).emod
            ((p : ℤ) ^ (0 + 1))).toNat % p ≠ 0 := by
        refine ⟨hm1, ?_⟩; rw [hq1, hmod_id]; exact hnz
      rw [dif_pos hcond, dif_pos hnz]
      congr 1; apply Subtype.ext; apply Fin.ext
      dsimp only [mkCoprimeTower]; rw [hq1, show (0 : ℕ) + 1 = 1 from rfl, pow_one]
    · have hnot : ¬ (((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) % (p : ℤ) = 0 ∧
          ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (0 + 1)) - c) / (p : ℤ)).emod
            ((p : ℤ) ^ (0 + 1))).toNat % p ≠ 0) := fun h => by
        apply hnz; rw [← hmod_id, ← hq1]; exact h.2
      rw [dif_neg hnot, dif_neg hnz]
  refine ((Finset.sum_congr rfl hterm).trans (sum_perm_mod_p_range hp hbp q0 gExt)).trans ?_
  have hfilt : ∑ x : Fin p, gExt x =
      ∑ x ∈ Finset.univ.filter (fun z : Fin p => z.val % p ≠ 0), gExt x := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [gExt]; split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_bij (fun x hx => ⟨⟨x.val, by simpa using x.isLt⟩, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun z => z.1.val) h))
    (fun z _ => ⟨⟨z.1.val, by simpa using z.1.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
    (fun x hx => by simp [gExt, (Finset.mem_filter.mp hx).2])

lemma genBaseSingleExpOp_zero_one_of_mod_zero {p b : ℕ} (hp : Nat.Prime p)
    (hbp : Nat.Coprime b p) (c : ℤ) (a : ℕ) (y : CoprimeTower p 0)
    (hdiv : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) = 0) :
    genBaseSingleExpOp p hp b c a 0 (fun _ => 1) y = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
  rw [genBaseSingleExpOp_zero_eval_of_mod_zero hp hbp c a (fun _ => 1) y hdiv,
    Finset.sum_const, Finset.card_univ, card_coprimeTower p hp 0]
  simp only [pow_zero, mul_one, nsmul_eq_mul]
  ring

lemma genBaseSingleExpOp_zero_of_mod_ne {p b : ℕ} (hp : Nat.Prime p)
    (c : ℤ) (a : ℕ) (g : CoprimeTower p 0 → ℝ) (y : CoprimeTower p 0)
    (hnd : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) ≠ 0) :
    genBaseSingleExpOp p hp b c a 0 g y = 0 := by
  unfold genBaseSingleExpOp; dsimp only
  rw [Finset.sum_eq_zero fun j _ =>
    dif_neg (fun h => hnd (by rw [← num_mod_p_eq p b a 0 c y j]; exact h.1)), mul_zero]


end CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

/- APAF Bioinformatics | GeneralBaseSingleExpOpBase.lean | Approved | 2026-12-26 -/
