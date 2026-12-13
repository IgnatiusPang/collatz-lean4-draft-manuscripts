/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.SyracuseKLRegularity
import PostTaoBridge.TwistedPrefixGoodInjectivity

/-!
# Track A6 (Module 1A): `3`-Adic Coset Entropy Calculus, `pairCap3`, & Finite Concavity

Provides the foundational `ZMod (3^s)` entropy and fair-pair capacity toolkit:
1. `tritLift3` and `zmod3PowSuccEquiv` (`ZMod (3^k) × Fin 3 ≃ ZMod (3^(k+1))`), plus
   `marginal3_trans` and `marginal3_succ_tritLift3`.
2. `cosetEntropy3`, `cosetWindowGain3`, `pairCap3Coset`, `pairCap3`, projective invariance
   `pairCap3_projective`, and exact `three_adic_pair_cap_attainment`.
3. Zero-jitter invariance `cosetEntropy3_translate` / `condEntropy3_translate_mul_unit`,
   `log_sum_ineq_finset`, and finite simplex concavity `condEntropy3_concave_finset`.
-/

namespace PostTaoBridge.ThreeAdicEntropyCalculusBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedPrefixGoodInjectivity

noncomputable section

private lemma base_neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-! ## 1. `3`-Adic Fibre Equivalence & `marginal3` Transitivity -/

/-- Canonical top-trit lift `(u, t) ↦ u + 3^k * t` in `ZMod (3^(k+1))`. -/
def tritLift3 (k : ℕ) (u : ZMod (3 ^ k)) (t : Fin 3) : ZMod (3 ^ (k + 1)) :=
  ((u.val + 3 ^ k * t.val : ℕ) : ZMod (3 ^ (k + 1)))

lemma tritLift3_val (k : ℕ) (u : ZMod (3 ^ k)) (t : Fin 3) :
    (tritLift3 k u t).val = u.val + 3 ^ k * t.val := by
  have := base_neZero_three_pow k
  have := base_neZero_three_pow (k + 1)
  unfold tritLift3
  apply ZMod.val_natCast_of_lt
  have hu : u.val < 3 ^ k := ZMod.val_lt u
  have ht : t.val < 3 := t.isLt
  rw [pow_succ']
  nlinarith

theorem projMod3Pow_tritLift3 (k : ℕ) (u : ZMod (3 ^ k)) (t : Fin 3) :
    projMod3Pow (k + 1) k (Nat.le_succ k) (tritLift3 k u t) = u := by
  unfold projMod3Pow tritLift3
  rw [map_natCast]
  push_cast
  have h3k : (3 : ZMod (3 ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ k)
  rw [h3k, zero_mul, add_zero, ZMod.natCast_zmod_val]

/-- Explicit `ZMod (3^k) × Fin 3 ≃ ZMod (3^(k+1))` equivalence via `tritLift3`. -/
def zmod3PowSuccEquiv (k : ℕ) : ZMod (3 ^ k) × Fin 3 ≃ ZMod (3 ^ (k + 1)) where
  toFun p := tritLift3 k p.1 p.2
  invFun w :=
    (projMod3Pow (k + 1) k (Nat.le_succ k) w,
      ⟨w.val / 3 ^ k, by
        have := base_neZero_three_pow (k + 1)
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact ZMod.val_lt w)⟩)
  left_inv p := by
    have := base_neZero_three_pow k
    rcases p with ⟨u, t⟩
    have hv := tritLift3_val k u t
    have hdiv : (u.val + 3 ^ k * t.val) / 3 ^ k = t.val := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (ZMod.val_lt u), zero_add]
    ext
    · exact projMod3Pow_tritLift3 k u t
    · dsimp only; rw [hv, hdiv]
  right_inv w := by
    have := base_neZero_three_pow k
    have := base_neZero_three_pow (k + 1)
    let φ := projMod3Pow (k + 1) k (Nat.le_succ k)
    have hphi_eq : φ w = ((w.val % 3 ^ k : ℕ) : ZMod (3 ^ k)) := by
      have hw_nat : w = (w.val : ZMod (3 ^ (k + 1))) := (ZMod.natCast_zmod_val w).symm
      conv_lhs => rw [hw_nat]
      unfold φ projMod3Pow
      rw [map_natCast]
      exact (ZMod.natCast_mod w.val (3 ^ k)).symm
    have hphi_val : (φ w).val = w.val % 3 ^ k := by
      rw [hphi_eq]; exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    apply ZMod.val_injective
    dsimp only [φ]
    rw [tritLift3_val, hphi_val, Nat.mod_add_div]

theorem sum_zmod_succ_eq_tritLift3 {β : Type*} [AddCommMonoid β] (k : ℕ)
    (g : ZMod (3 ^ (k + 1)) → β) :
    ∑ w : ZMod (3 ^ (k + 1)), g w =
      ∑ u : ZMod (3 ^ k), (g (tritLift3 k u 0) + g (tritLift3 k u 1) + g (tritLift3 k u 2)) := by
  have h1 : ∑ w : ZMod (3 ^ (k + 1)), g w =
      ∑ p : ZMod (3 ^ k) × Fin 3, g (zmod3PowSuccEquiv k p) := by
    symm; exact Fintype.sum_equiv (zmod3PowSuccEquiv k) _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_three]
  rfl

theorem projMod3Pow_comp {s b a : ℕ} (hab : a ≤ b) (hbs : b ≤ s) (x : ZMod (3 ^ s)) :
    projMod3Pow b a hab (projMod3Pow s b hbs x) = projMod3Pow s a (hab.trans hbs) x := by
  unfold projMod3Pow
  have hmul : 3 ^ a ∣ 3 ^ b := Nat.pow_dvd_pow 3 hab
  have hmul2 : 3 ^ b ∣ 3 ^ s := Nat.pow_dvd_pow 3 hbs
  exact RingHom.congr_fun (ZMod.castHom_comp hmul hmul2) x

theorem marginal3_trans {s b a : ℕ} (hab : a ≤ b) (hbs : b ≤ s) (ν : ZMod (3 ^ s) → ℝ) :
    marginal3 b a hab (marginal3 s b hbs ν) = marginal3 s a (hab.trans hbs) ν := by
  ext y
  unfold marginal3
  change (∑ z : ZMod (3 ^ b), if projMod3Pow b a hab z = y then
      ∑ x : ZMod (3 ^ s), if projMod3Pow s b hbs x = z then ν x else 0 else 0) =
    ∑ x : ZMod (3 ^ s), if projMod3Pow s a (hab.trans hbs) x = y then ν x else 0
  have h1 : ∀ z : ZMod (3 ^ b),
      (if projMod3Pow b a hab z = y then
        ∑ x : ZMod (3 ^ s), if projMod3Pow s b hbs x = z then ν x else 0 else 0) =
      ∑ x : ZMod (3 ^ s),
        if projMod3Pow s b hbs x = z ∧ projMod3Pow b a hab z = y then ν x else 0 := fun z => by
    by_cases hz : projMod3Pow b a hab z = y
    · simp only [hz, ↓reduceIte, and_true]
    · simp only [hz, ↓reduceIte, and_false, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ z : ZMod (3 ^ b),
      (if projMod3Pow s b hbs x = z ∧ projMod3Pow b a hab z = y then ν x else 0) =
      if z = projMod3Pow s b hbs x then
        (if projMod3Pow b a hab (projMod3Pow s b hbs x) = y then ν x else 0) else 0 := fun z => by
    by_cases hz : z = projMod3Pow s b hbs x
    · subst hz; simp
    · have hne : projMod3Pow s b hbs x ≠ z := fun h => hz h.symm
      simp [hz, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (projMod3Pow s b hbs x)]
  simp [projMod3Pow_comp]

theorem marginal3_succ_tritLift3 (k : ℕ) (p : ZMod (3 ^ (k + 1)) → ℝ) (u : ZMod (3 ^ k)) :
    marginal3 (k + 1) k (Nat.le_succ k) p u =
      p (tritLift3 k u 0) + p (tritLift3 k u 1) + p (tritLift3 k u 2) := by
  unfold marginal3
  rw [sum_zmod_succ_eq_tritLift3 k]
  simp_rw [show ∀ w : ZMod (3 ^ (k + 1)),
    ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w =
      projMod3Pow (k + 1) k (Nat.le_succ k) w from fun _ => rfl, projMod3Pow_tritLift3]
  have hterm : ∀ v : ZMod (3 ^ k),
      ((if v = u then p (tritLift3 k v 0) else 0) +
       (if v = u then p (tritLift3 k v 1) else 0) +
       (if v = u then p (tritLift3 k v 2) else 0)) =
      if v = u then p (tritLift3 k v 0) + p (tritLift3 k v 1) + p (tritLift3 k v 2) else 0 :=
    fun v => by by_cases hv : v = u <;> simp [hv]
  simp_rw [hterm]; simp

/-! ## 2. `cosetEntropy3`, `cosetWindowGain3`, & Closed-Form `pairCap3` -/

/-- Coset Shannon entropy of `ν : ZMod (3^s) → ℝ` at scale `3^(-ℓ)`. -/
def cosetEntropy3 (s ℓ : ℕ) (hℓ : ℓ ≤ s) (ν : ZMod (3 ^ s) → ℝ) : ℝ :=
  finEntropy (marginal3 s ℓ hℓ ν)

/-- Entropy gain of `ν : ZMod (3^s) → ℝ` between scales `3^(-a)` and `3^(-b)`. -/
def cosetWindowGain3 (s a b : ℕ) (hab : a ≤ b) (hbs : b ≤ s) (ν : ZMod (3 ^ s) → ℝ) : ℝ :=
  cosetEntropy3 s b hbs ν - cosetEntropy3 s a (hab.trans hbs) ν

/-- Closed-form fair-pair capacity on a `3`-trit fibre. -/
def pairCap3Coset (a₀ a₁ a₂ : ℝ) : ℝ :=
  min (a₀ + a₁ + a₂) (2 * ((a₀ + a₁ + a₂) - max a₀ (max a₁ a₂)))

/-- Ultrametric `3`-adic level-`ℓ` fair-pair capacity `c_ℓ(ν)` on `ZMod (3^s)`. -/
def pairCap3 (s ℓ : ℕ) (hℓ : ℓ + 1 ≤ s) (ν : ZMod (3 ^ s) → ℝ) : ℝ :=
  ∑ u : ZMod (3 ^ ℓ),
    pairCap3Coset
      (marginal3 s (ℓ + 1) hℓ ν (tritLift3 ℓ u 0))
      (marginal3 s (ℓ + 1) hℓ ν (tritLift3 ℓ u 1))
      (marginal3 s (ℓ + 1) hℓ ν (tritLift3 ℓ u 2))

theorem pairCap3Coset_nonneg {a₀ a₁ a₂ : ℝ} (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) :
    0 ≤ pairCap3Coset a₀ a₁ a₂ := by
  unfold pairCap3Coset
  refine le_min (by linarith) ?_
  have hm : max a₀ (max a₁ a₂) ≤ a₀ + a₁ + a₂ :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

theorem pairCap3_nonneg {s ℓ : ℕ} (hℓ : ℓ + 1 ≤ s) (ν : ZMod (3 ^ s) → ℝ)
    (hnn : ∀ x, 0 ≤ ν x) : 0 ≤ pairCap3 s ℓ hℓ ν := by
  unfold pairCap3
  refine Finset.sum_nonneg fun u _ => pairCap3Coset_nonneg ?_ ?_ ?_ <;>
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hnn x; exact le_rfl]

theorem pairCap3_projective {s k ℓ : ℕ} (hℓk : ℓ + 1 ≤ k) (hks : k ≤ s)
    (ν : ZMod (3 ^ s) → ℝ) :
    pairCap3 s ℓ (hℓk.trans hks) ν = pairCap3 k ℓ hℓk (marginal3 s k hks ν) := by
  unfold pairCap3
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [marginal3_trans hℓk hks ν]

theorem sub_max_le_two_thirds_pairCap3Coset {a₀ a₁ a₂ : ℝ}
    (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) :
    (a₀ + a₁ + a₂) - max a₀ (max a₁ a₂) ≤ (2 / 3 : ℝ) * pairCap3Coset a₀ a₁ a₂ := by
  set tot := a₀ + a₁ + a₂
  set mx := max a₀ (max a₁ a₂)
  have hle_tot : tot ≤ 3 * mx := by
    have ha0 : a₀ ≤ mx := le_max_left _ _
    have ha1 : a₁ ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
    have ha2 : a₂ ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hdiff_nn : 0 ≤ tot - mx := by
    have : mx ≤ tot := max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hcap_eq : pairCap3Coset a₀ a₁ a₂ = min tot (2 * (tot - mx)) := rfl
  rw [hcap_eq]
  rcases min_cases tot (2 * (tot - mx)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; linarith
  · rw [hmin]; linarith

/-- Explicit fair-pair decomposition attaining `pairCap3Coset` on a `3`-tuple. -/
theorem three_adic_pair_cap_attainment {a₀ a₁ a₂ : ℝ}
    (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) :
    ∃ w01 w02 w12 r0 r1 r2 : ℝ,
      0 ≤ w01 ∧ 0 ≤ w02 ∧ 0 ≤ w12 ∧ 0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ r2 ∧
      a₀ = (w01 + w02) / 2 + r0 ∧
      a₁ = (w01 + w12) / 2 + r1 ∧
      a₂ = (w02 + w12) / 2 + r2 ∧
      w01 + w02 + w12 = pairCap3Coset a₀ a₁ a₂ := by
  set mx := max a₀ (max a₁ a₂)
  unfold pairCap3Coset
  by_cases hdom : a₀ + a₁ + a₂ ≤ 2 * mx
  · have hm_eq : min (a₀ + a₁ + a₂) (2 * ((a₀ + a₁ + a₂) - mx)) =
        2 * ((a₀ + a₁ + a₂) - mx) := min_eq_right (by linarith)
    rw [hm_eq]
    rcases max_cases a₀ (max a₁ a₂) with ⟨hmx0, ha0⟩ | ⟨hmx12, ha12⟩
    · refine ⟨2 * a₁, 2 * a₂, 0, a₀ - a₁ - a₂, 0, 0,
        by linarith, by linarith, le_rfl, ?_, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
      · linarith
      · ring
      · ring
      · ring
      · dsimp [mx]; rw [hmx0]; ring
    · rcases max_cases a₁ a₂ with ⟨hmx1, _⟩ | ⟨hmx2, _⟩
      · refine ⟨2 * a₀, 0, 2 * a₂, 0, a₁ - a₀ - a₂, 0,
          by linarith, le_rfl, by linarith, le_rfl, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
        · linarith
        · ring
        · ring
        · ring
        · dsimp [mx]; rw [hmx12, hmx1]; ring
      · refine ⟨0, 2 * a₀, 2 * a₁, 0, 0, a₂ - a₀ - a₁,
          le_rfl, by linarith, by linarith, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
        · linarith
        · ring
        · ring
        · ring
        · dsimp [mx]; rw [hmx12, hmx2]; ring
  · have hm_eq : min (a₀ + a₁ + a₂) (2 * ((a₀ + a₁ + a₂) - mx)) = a₀ + a₁ + a₂ :=
      min_eq_left (by linarith)
    rw [hm_eq]
    have ha0 : a₀ ≤ mx := le_max_left _ _
    have ha1 : a₁ ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
    have ha2 : a₂ ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨a₀ + a₁ - a₂, a₀ + a₂ - a₁, a₁ + a₂ - a₀, 0, 0, 0,
      by linarith, by linarith, by linarith, le_rfl, le_rfl, le_rfl,
      by ring, by ring, by ring, by ring⟩

/-! ## 3. Zero-Jitter Invariance, Log-Sum Inequality, & Finite Concavity -/

theorem finEntropy_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → ℝ) : finEntropy (fun a => p (e a)) = finEntropy p := by
  unfold finEntropy
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem cosetEntropy3_translate (s ℓ : ℕ) (hℓ : ℓ ≤ s) (ν : ZMod (3 ^ s) → ℝ)
    (b : ZMod (3 ^ s)) :
    cosetEntropy3 s ℓ hℓ (fun x => ν (x + b)) = cosetEntropy3 s ℓ hℓ ν := by
  unfold cosetEntropy3
  let φ : ZMod (3 ^ s) →+* ZMod (3 ^ ℓ) := projMod3Pow s ℓ hℓ
  let bℓ := φ b
  have hmarg : marginal3 s ℓ hℓ (fun x => ν (x + b)) =
      fun u => marginal3 s ℓ hℓ ν (u + bℓ) := by
    ext u
    unfold marginal3
    change (∑ x : ZMod (3 ^ s), if φ x = u then ν (x + b) else 0) =
      ∑ y : ZMod (3 ^ s), if φ y = u + bℓ then ν y else 0
    rw [← Fintype.sum_equiv (Equiv.addRight b)
      (fun x => if φ x = u then ν (x + b) else 0)
      (fun y => if φ y = u + bℓ then ν y else 0)]
    intro x
    have hmap : φ (x + b) = φ x + bℓ := map_add φ x b
    change (if φ x = u then ν (x + b) else 0) = if φ (x + b) = u + bℓ then ν (x + b) else 0
    rw [hmap]
    by_cases hx : φ x = u
    · simp only [hx, ↓reduceIte]
    · have hx2 : φ x + bℓ ≠ u + bℓ := fun h => hx (add_right_cancel h)
      simp only [hx, hx2, ↓reduceIte]
  rw [hmarg]
  exact finEntropy_comp_equiv (Equiv.addRight bℓ) (marginal3 s ℓ hℓ ν)

private lemma projMod3Pow_isUnit {s ℓ : ℕ} (hℓ : ℓ ≤ s) {c : ZMod (3 ^ s)} (hc : IsUnit c) :
    IsUnit (projMod3Pow s ℓ hℓ c) :=
  hc.map (projMod3Pow s ℓ hℓ)

private lemma zmod_mul_shift_inv {s : ℕ} (u : (ZMod (3 ^ s))ˣ)
    (x b : ZMod (3 ^ s)) :
    (u : ZMod (3 ^ s)) * (x + (↑(u⁻¹) : ZMod (3 ^ s)) * b) = (u : ZMod (3 ^ s)) * x + b := by
  rw [mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem condEntropy3_translate_mul_unit (s ℓ : ℕ) (hℓ : ℓ ≤ s) (ν : ZMod (3 ^ s) → ℝ)
    (b c : ZMod (3 ^ s)) (hc : IsUnit c) :
    condEntropy3 s ℓ hℓ (fun x => ν (c * x + b)) = condEntropy3 s ℓ hℓ ν := by
  obtain ⟨u_c, rfl⟩ := hc
  let off : ZMod (3 ^ s) := (↑(u_c⁻¹) : ZMod (3 ^ s)) * b
  have hrew : (fun x : ZMod (3 ^ s) => ν ((u_c : ZMod (3 ^ s)) * x + b)) =
      fun x => (fun z => ν ((u_c : ZMod (3 ^ s)) * z)) (x + off) := funext fun x => by
    dsimp [off]; rw [zmod_mul_shift_inv u_c x b]
  have ht1 : cosetEntropy3 s s le_rfl (fun x => ν ((u_c : ZMod (3 ^ s)) * x + b)) =
      cosetEntropy3 s s le_rfl (fun x => ν ((u_c : ZMod (3 ^ s)) * x)) := by
    have htr := cosetEntropy3_translate s s le_rfl (fun z => ν ((u_c : ZMod (3 ^ s)) * z)) off
    rwa [← hrew] at htr
  have ht2 : cosetEntropy3 s ℓ hℓ (fun x => ν ((u_c : ZMod (3 ^ s)) * x + b)) =
      cosetEntropy3 s ℓ hℓ (fun x => ν ((u_c : ZMod (3 ^ s)) * x)) := by
    have htr := cosetEntropy3_translate s ℓ hℓ (fun z => ν ((u_c : ZMod (3 ^ s)) * z)) off
    rwa [← hrew] at htr
  have hu_marg : ∀ (k : ℕ) (hk : k ≤ s),
      marginal3 s k hk (fun x => ν ((u_c : ZMod (3 ^ s)) * x)) =
        fun u => marginal3 s k hk ν (projMod3Pow s k hk (u_c : ZMod (3 ^ s)) * u) := by
    intro k hk
    ext u
    unfold marginal3
    let φ := projMod3Pow s k hk
    let e : ZMod (3 ^ s) ≃ ZMod (3 ^ s) := Units.mulLeft u_c
    change (∑ x : ZMod (3 ^ s), if φ x = u then ν ((u_c : ZMod (3 ^ s)) * x) else 0) =
      ∑ y : ZMod (3 ^ s), if φ y = φ (u_c : ZMod (3 ^ s)) * u then ν y else 0
    rw [← Fintype.sum_equiv e
      (fun x => if φ x = u then ν ((u_c : ZMod (3 ^ s)) * x) else 0)
      (fun y => if φ y = φ (u_c : ZMod (3 ^ s)) * u then ν y else 0)]
    intro x
    have hex : e x = (u_c : ZMod (3 ^ s)) * x := rfl
    have hmap : φ ((u_c : ZMod (3 ^ s)) * x) = φ (u_c : ZMod (3 ^ s)) * φ x :=
      map_mul φ (u_c : ZMod (3 ^ s)) x
    change (if φ x = u then ν ((u_c : ZMod (3 ^ s)) * x) else 0) =
      if φ (e x) = φ (u_c : ZMod (3 ^ s)) * u then ν (e x) else 0
    rw [hex, hmap]
    by_cases hx : φ x = u
    · simp only [hx, ↓reduceIte]
    · have hcu : IsUnit (φ (u_c : ZMod (3 ^ s))) := projMod3Pow_isUnit hk u_c.isUnit
      have hx2 : φ (u_c : ZMod (3 ^ s)) * φ x ≠ φ (u_c : ZMod (3 ^ s)) * u :=
        fun h => hx (hcu.mul_left_cancel h)
      simp only [hx, hx2, ↓reduceIte]
  have hmc : ∀ (k : ℕ) (hk : k ≤ s),
      cosetEntropy3 s k hk (fun x => ν ((u_c : ZMod (3 ^ s)) * x)) = cosetEntropy3 s k hk ν := by
    intro k hk
    unfold cosetEntropy3
    rw [hu_marg k hk]
    exact finEntropy_comp_equiv (Units.mulLeft (Units.map (projMod3Pow s k hk).toMonoidHom u_c)) _
  have hcond_eq : ∀ g : ZMod (3 ^ s) → ℝ,
      condEntropy3 s ℓ hℓ g = cosetEntropy3 s s le_rfl g - cosetEntropy3 s ℓ hℓ g := by
    intro g
    have hself : marginal3 s s le_rfl g = g := by
      ext x; unfold marginal3
      simp_rw [show ∀ y : ZMod (3 ^ s),
          ZMod.castHom (Nat.pow_dvd_pow 3 (le_refl s)) (ZMod (3 ^ s)) y = y from
          fun y => by conv_lhs => rw [← ZMod.natCast_zmod_val y]; simp,
        eq_comm]
      simp
    unfold condEntropy3 cosetEntropy3
    rw [hself]
  rw [hcond_eq, ht1, ht2, hmc s le_rfl, hmc ℓ hℓ, ← hcond_eq]

/-- Finite log-sum inequality (`∑ a_i log(a_i/b_i) ≥ (∑ a_i) log((∑ a_i)/(∑ b_i))`). -/
theorem log_sum_ineq_finset {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (habs : ∀ i ∈ I, b i = 0 → a i = 0) :
    (if ∑ i ∈ I, a i = 0 then (0 : ℝ) else
      (∑ i ∈ I, a i) * Real.log ((∑ i ∈ I, a i) / (∑ i ∈ I, b i))) ≤
    ∑ i ∈ I, (if a i = 0 then (0 : ℝ) else a i * Real.log (a i / b i)) := by
  set A := ∑ i ∈ I, a i
  set B := ∑ i ∈ I, b i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  have hB_nn : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hA0 : A = 0
  · simp only [hA0, ↓reduceIte]
    have ha0 : ∀ i ∈ I, a i = 0 := fun i hi =>
      le_antisymm ((Finset.single_le_sum ha hi).trans_eq hA0) (ha i hi)
    exact (Finset.sum_eq_zero fun i hi => by simp only [ha0 i hi, ↓reduceIte]).symm.le
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hB_pos : 0 < B := by
      by_contra hB_le
      have hB0 : B = 0 := le_antisymm (le_of_not_gt hB_le) hB_nn
      have hb0 : ∀ i ∈ I, b i = 0 := fun i hi =>
        le_antisymm ((Finset.single_le_sum hb hi).trans_eq hB0) (hb i hi)
      exact hA0 (Finset.sum_eq_zero fun i hi => habs i hi (hb0 i hi))
    simp only [hA0, ↓reduceIte]
    have hpt : ∀ i ∈ I,
        a i - (A / B) * b i ≤
          (if a i = 0 then (0 : ℝ) else a i * Real.log (a i / b i)) -
            a i * Real.log (A / B) := by
      intro i hi
      by_cases hai0 : a i = 0
      · simp only [hai0, ↓reduceIte, zero_sub, zero_mul, sub_zero]
        have : 0 ≤ (A / B) * b i := mul_nonneg (by positivity) (hb i hi)
        linarith
      · simp only [hai0, ↓reduceIte]
        have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai0)
        have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) fun h0 => hai0 (habs i hi h0.symm)
        have hlog := Real.log_le_sub_one_of_pos (show 0 < (A * b i) / (B * a i) by positivity)
        have hmul := mul_le_mul_of_nonneg_left hlog hai_pos.le
        have hrew : Real.log ((A * b i) / (B * a i)) = Real.log (A / B) - Real.log (a i / b i) := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul hA_pos.ne' hbi_pos.ne',
            Real.log_mul hB_pos.ne' hai_pos.ne', Real.log_div hA_pos.ne' hB_pos.ne',
            Real.log_div hai_pos.ne' hbi_pos.ne']
          ring
        rw [hrew] at hmul
        have hrhs : a i * ((A * b i) / (B * a i) - 1) = (A / B) * b i - a i := by
          field_simp [hai_pos.ne', hB_pos.ne']
        linarith
    have hsum := Finset.sum_le_sum hpt
    have hlhs : ∑ i ∈ I, (a i - (A / B) * b i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; change A - (A / B) * B = 0
      rw [div_mul_cancel₀ _ hB_pos.ne', sub_self]
    rw [hlhs, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    change 0 ≤ (∑ i ∈ I, if a i = 0 then (0 : ℝ) else a i * Real.log (a i / b i)) -
      A * Real.log (A / B) at hsum
    linarith

private lemma single_le_marginal3_succ (m : ℕ) (p : ZMod (3 ^ (m + 1)) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (x : ZMod (3 ^ (m + 1))) :
    p x ≤ marginal3 (m + 1) m (Nat.le_succ m) p (projMod3Pow (m + 1) m (Nat.le_succ m) x) := by
  unfold marginal3 projMod3Pow
  have h1 := Finset.single_le_sum
    (f := fun y : ZMod (3 ^ (m + 1)) =>
      if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m)) y =
          ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m)) x
        then p y else 0)
    (fun y _ => by split_ifs <;> [exact hp y; exact le_rfl])
    (Finset.mem_univ x)
  simpa using h1

private lemma condEntropy3_succ_eq_neg_div_sum (m : ℕ) (p : ZMod (3 ^ (m + 1)) → ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) :
    condEntropy3 (m + 1) m (Nat.le_succ m) p =
      -∑ x : ZMod (3 ^ (m + 1)),
        if p x = 0 then (0 : ℝ) else
          p x * Real.log (p x / marginal3 (m + 1) m (Nat.le_succ m) p
            (projMod3Pow (m + 1) m (Nat.le_succ m) x)) := by
  unfold condEntropy3 finEntropy
  have hm_eq : ∑ u : ZMod (3 ^ m),
      (if marginal3 (m + 1) m (Nat.le_succ m) p u = 0 then (0 : ℝ) else
        marginal3 (m + 1) m (Nat.le_succ m) p u *
          Real.log (marginal3 (m + 1) m (Nat.le_succ m) p u)) =
      ∑ x : ZMod (3 ^ (m + 1)),
        if p x = 0 then (0 : ℝ) else
          p x * Real.log (marginal3 (m + 1) m (Nat.le_succ m) p
            (projMod3Pow (m + 1) m (Nat.le_succ m) x)) := by
    rw [sum_zmod_succ_eq_tritLift3 m]
    refine Finset.sum_congr rfl fun u _ => ?_
    set q := marginal3 (m + 1) m (Nat.le_succ m) p u
    have hq_eq : q = p (tritLift3 m u 0) + p (tritLift3 m u 1) + p (tritLift3 m u 2) :=
      marginal3_succ_tritLift3 m p u
    simp_rw [projMod3Pow_tritLift3]
    by_cases hq0 : q = 0
    · have hp0 : p (tritLift3 m u 0) = 0 := by
        linarith [hp_nn (tritLift3 m u 0), hp_nn (tritLift3 m u 1), hp_nn (tritLift3 m u 2)]
      have hp1 : p (tritLift3 m u 1) = 0 := by
        linarith [hp_nn (tritLift3 m u 0), hp_nn (tritLift3 m u 1), hp_nn (tritLift3 m u 2)]
      have hp2 : p (tritLift3 m u 2) = 0 := by
        linarith [hp_nn (tritLift3 m u 0), hp_nn (tritLift3 m u 1), hp_nn (tritLift3 m u 2)]
      simp [hq0, hp0, hp1, hp2]
    · simp only [hq0, ↓reduceIte]
      have ht : ∀ t : Fin 3, (if p (tritLift3 m u t) = 0 then (0 : ℝ) else
          p (tritLift3 m u t) * Real.log q) = p (tritLift3 m u t) * Real.log q := fun t => by
        by_cases h0 : p (tritLift3 m u t) = 0 <;> simp [h0]
      change q * Real.log q = _
      rw [ht 0, ht 1, ht 2, hq_eq]; ring
  have hsub : (∑ x : ZMod (3 ^ (m + 1)), if p x = 0 then (0 : ℝ) else p x * Real.log (p x)) -
      (∑ x : ZMod (3 ^ (m + 1)), if p x = 0 then (0 : ℝ) else
        p x * Real.log (marginal3 (m + 1) m (Nat.le_succ m) p
          (projMod3Pow (m + 1) m (Nat.le_succ m) x))) =
      ∑ x : ZMod (3 ^ (m + 1)), if p x = 0 then (0 : ℝ) else
        p x * Real.log (p x / marginal3 (m + 1) m (Nat.le_succ m) p
          (projMod3Pow (m + 1) m (Nat.le_succ m) x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx0 : p x = 0
    · simp [hx0]
    · have hx_pos : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm hx0)
      have hm_pos : 0 < marginal3 (m + 1) m (Nat.le_succ m) p
          (projMod3Pow (m + 1) m (Nat.le_succ m) x) :=
        lt_of_lt_of_le hx_pos (single_le_marginal3_succ m p hp_nn x)
      simp only [hx0, ↓reduceIte]
      rw [Real.log_div hx_pos.ne' hm_pos.ne']
      ring
  linarith [hm_eq, hsub]

/-- Finite concavity of `condEntropy3 (m + 1) m` under simplex mixtures. -/
theorem condEntropy3_concave_finset {ι : Type*} (m : ℕ) (I : Finset ι)
    (w : ι → ℝ) (μ : ι → ZMod (3 ^ (m + 1)) → ℝ)
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (_hw_sum : ∑ i ∈ I, w i = 1)
    (hμ_nn : ∀ i ∈ I, ∀ x, 0 ≤ μ i x) (_hμ_sum : ∀ i ∈ I, ∑ x, μ i x = 1) :
    ∑ i ∈ I, w i * condEntropy3 (m + 1) m (Nat.le_succ m) (μ i) ≤
      condEntropy3 (m + 1) m (Nat.le_succ m) (fun x => ∑ i ∈ I, w i * μ i x) := by
  set p := fun x : ZMod (3 ^ (m + 1)) => ∑ i ∈ I, w i * μ i x
  have hp_nn : ∀ x, 0 ≤ p x := fun x =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hμ_nn i hi x)
  rw [condEntropy3_succ_eq_neg_div_sum m p hp_nn]
  have hterm_conv : ∀ i ∈ I, w i * condEntropy3 (m + 1) m (Nat.le_succ m) (μ i) =
      -∑ x : ZMod (3 ^ (m + 1)),
        if w i * μ i x = 0 then (0 : ℝ) else
          (w i * μ i x) * Real.log ((w i * μ i x) /
            (w i * marginal3 (m + 1) m (Nat.le_succ m) (μ i)
              (projMod3Pow (m + 1) m (Nat.le_succ m) x))) := by
    intro i hi
    rw [condEntropy3_succ_eq_neg_div_sum m (μ i) (hμ_nn i hi), mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · by_cases hμ0 : μ i x = 0
      · simp [hμ0]
      · have hm0 : w i * μ i x ≠ 0 := mul_ne_zero hwi hμ0
        simp only [hμ0, hm0, ↓reduceIte]
        rw [mul_div_mul_left _ _ hwi]
        ring
  calc ∑ i ∈ I, w i * condEntropy3 (m + 1) m (Nat.le_succ m) (μ i)
      = -∑ x : ZMod (3 ^ (m + 1)), ∑ i ∈ I,
          if w i * μ i x = 0 then (0 : ℝ) else
            (w i * μ i x) * Real.log ((w i * μ i x) /
              (w i * marginal3 (m + 1) m (Nat.le_succ m) (μ i)
                (projMod3Pow (m + 1) m (Nat.le_succ m) x))) := by
        rw [Finset.sum_congr rfl hterm_conv, Finset.sum_neg_distrib, Finset.sum_comm]
    _ ≤ -∑ x : ZMod (3 ^ (m + 1)),
          if p x = 0 then (0 : ℝ) else
            p x * Real.log (p x / marginal3 (m + 1) m (Nat.le_succ m) p
              (projMod3Pow (m + 1) m (Nat.le_succ m) x)) := by
        rw [neg_le_neg_iff]
        refine Finset.sum_le_sum fun x _ => ?_
        have hmarg_p : marginal3 (m + 1) m (Nat.le_succ m) p
            (projMod3Pow (m + 1) m (Nat.le_succ m) x) =
            ∑ i ∈ I, w i * marginal3 (m + 1) m (Nat.le_succ m) (μ i)
              (projMod3Pow (m + 1) m (Nat.le_succ m) x) := by
          unfold marginal3; dsimp only [p]
          have hsw : ∀ y : ZMod (3 ^ (m + 1)),
              (if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m)) y =
                  projMod3Pow (m + 1) m (Nat.le_succ m) x then ∑ i ∈ I, w i * μ i y else 0) =
              ∑ i ∈ I, if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m)) y =
                  projMod3Pow (m + 1) m (Nat.le_succ m) x then w i * μ i y else 0 := fun y => by
            split_ifs <;> simp
          simp_rw [hsw]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        rw [hmarg_p]
        refine log_sum_ineq_finset I
          (fun i => w i * μ i x)
          (fun i => w i * marginal3 (m + 1) m (Nat.le_succ m) (μ i)
            (projMod3Pow (m + 1) m (Nat.le_succ m) x))
          (fun i hi => mul_nonneg (hw_nn i hi) (hμ_nn i hi x))
          (fun i hi => mul_nonneg (hw_nn i hi) (Finset.sum_nonneg fun y _ => by
            split_ifs <;> [exact hμ_nn i hi y; exact le_rfl]))
          (fun i hi h0 => by
            have hle : w i * μ i x ≤ w i * marginal3 (m + 1) m (Nat.le_succ m) (μ i)
                (projMod3Pow (m + 1) m (Nat.le_succ m) x) :=
              mul_le_mul_of_nonneg_left (single_le_marginal3_succ m (μ i) (hμ_nn i hi) x) (hw_nn i hi)
            linarith [mul_nonneg (hw_nn i hi) (hμ_nn i hi x)])

end
end PostTaoBridge.ThreeAdicEntropyCalculusBase

/- APAF Bioinformatics | ThreeAdicEntropyCalculusBase.lean | Approved | 2026-12-13 -/
