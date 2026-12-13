/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

/-!
# Triadic `(1 Dead : 2 Live)` Syracuse Spine Bijection & `2^G` Multi-Generation Subtrees

Formalises Track 36B on top of `SyracuseSpineKirchhoffAndAffineSteinerCore`:

1. **`syracuseSpineBranch_triadic_mod3_bijection`:**
   For every odd `u ≥ 1` (`u % 3 ≠ 0`) and every `m : ℕ`, the consecutive triple
   `r ↦ syracuseSpineBranch u (3 * m + r.1) % 3` is a `Fin 3 → Fin 3` bijection hitting
   `{0, 1, 2}`: the unique `0 (mod 3)` twig collapses to `≤ Nat.log 2 X + 1` (`0` density),
   while the other two twigs (`1 mod 3` and `2 mod 3`) remain odd and coprime to `3`.
2. **`live_syracuseSpineBranch_nonperiodic_and_multigen_tree`:**
   Non-periodicity transfers to every `syracuseSpineBranch u j`, so iterating the computable
   live child selectors `triadicLiveChild b` across depth `G` produces `2^G` odd,
   coprime-to-`3`, non-periodic leaves `multigenSyracuseNode u (List.ofFn f)` whose
   `ReachesSeed` subtrees are pairwise disjoint inside `ReachesSeed u`, yielding
   `∑ f : (Fin G → Bool), seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X ≤
     seedReachCount (ReachesSeed u) X`.
-/

namespace CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

/-! ## 1. Mod-`9` Triadic `{0, 1, 2}` Bijection on `syracuseSpineBranch` -/

private lemma triad_two_pow_six_mul_mod9 : ∀ m : ℕ, (2 ^ (6 * m)) % 9 = 1
  | 0 => by decide
  | m + 1 => by
      have ih := triad_two_pow_six_mul_mod9 m
      have h6 : 2 ^ 6 % 9 = 1 := by decide
      rw [show 6 * (m + 1) = 6 * m + 6 by omega, pow_add, Nat.mul_mod, ih, h6]

private lemma triad_branch_eq_shifted {u m r : ℕ} (_hu3 : u % 3 ≠ 0) :
    let q := 2 ^ (6 * m) * u
    syracuseSpineBranch u (3 * m + r) =
      if u % 3 = 1 then (2 ^ (2 * r + 2) * q - 1) / 3
      else (2 ^ (2 * r + 1) * q - 1) / 3 := by
  intro q
  unfold syracuseSpineBranch
  by_cases hu1 : u % 3 = 1
  · simp only [hu1, ↓reduceIte]
    congr 1
    dsimp [q]
    rw [show 2 * (3 * m + r) + 2 = (2 * r + 2) + 6 * m by omega, pow_add]
    ring_nf
  · simp only [hu1, ↓reduceIte]
    congr 1
    dsimp [q]
    rw [show 2 * (3 * m + r) + 1 = (2 * r + 1) + 6 * m by omega, pow_add]
    ring_nf

private lemma triad_fin3_bijective_of_ne {g : Fin 3 → Fin 3}
    (h01 : g 0 ≠ g 1) (h02 : g 0 ≠ g 2) (h12 : g 1 ≠ g 2) :
    Function.Bijective g := by
  have hinj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, rfl⟩

private lemma triad_fin3_unique_of_bijective {g : Fin 3 → Fin 3} (hb : Function.Bijective g)
    (y : Fin 3) : ∃! r : Fin 3, g r = y := by
  rcases hb.2 y with ⟨r, hr⟩
  exact ⟨r, hr, fun r' hr' => hb.1 (hr'.trans hr.symm)⟩

/-- **Mod-`9` Triadic `(1 Dead : 2 Live)` Syracuse Spine Bijection (`Track 36B`):**
For every odd `u ≥ 1` (`u % 3 ≠ 0`) and `m : ℕ`, `r ↦ syracuseSpineBranch u (3 * m + r.1) % 3`
maps `Fin 3 → Fin 3` bijectively, isolating one pure-dyadic `3 ∣ w` zero-density twig and two
live `3 ∤ w` twigs. -/
theorem syracuseSpineBranch_triadic_mod3_bijection {u : ℕ} (hu : 1 ≤ u) (hodd : u % 2 = 1)
    (hu3 : u % 3 ≠ 0) (m : ℕ) :
    let g : Fin 3 → Fin 3 := fun r => ⟨syracuseSpineBranch u (3 * m + r.1) % 3, Nat.mod_lt _ (by decide)⟩
    Function.Bijective g ∧
    (∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 0) ∧
    (∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 1) ∧
    (∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 2) ∧
    (∀ r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = 0 →
      (∀ X : ℕ, seedReachCount (ReachesSeed (syracuseSpineBranch u (3 * m + r.1))) X ≤ Nat.log 2 X + 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (seedReachCount (ReachesSeed (syracuseSpineBranch u (3 * m + r.1))) X : ℝ) ≤ ε * (X : ℝ))) := by
  intro g
  let q := 2 ^ (6 * m) * u
  have h6m : (2 ^ (6 * m)) % 9 = 1 := triad_two_pow_six_mul_mod9 m
  have hq_mod9 : q % 9 = u % 9 := by
    dsimp [q]; rw [Nat.mul_mod, h6m, Nat.one_mul, Nat.mod_mod]
  have hq_ge : 1 ≤ q := Nat.mul_pos (pow_pos (by decide) _) hu
  have hdisj_mod : g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 1 ≠ g 2 := by
    by_cases hu1 : u % 3 = 1
    · have hq9 : q % 9 = 1 ∨ q % 9 = 4 ∨ q % 9 = 7 := by omega
      have hg0 : syracuseSpineBranch u (3 * m + 0) = (4 * q - 1) / 3 := by
        simpa [hu1, q] using triad_branch_eq_shifted (u := u) (m := m) (r := 0) hu3
      have hg1 : syracuseSpineBranch u (3 * m + 1) = (16 * q - 1) / 3 := by
        simpa [hu1, q] using triad_branch_eq_shifted (u := u) (m := m) (r := 1) hu3
      have hg2 : syracuseSpineBranch u (3 * m + 2) = (64 * q - 1) / 3 := by
        simpa [hu1, q] using triad_branch_eq_shifted (u := u) (m := m) (r := 2) hu3
      have hm0 : syracuseSpineBranch u (3 * m + 0) % 3 ≠ syracuseSpineBranch u (3 * m + 1) % 3 := by
        rw [hg0, hg1]; rcases hq9 with h | h | h <;> omega
      have hm1 : syracuseSpineBranch u (3 * m + 0) % 3 ≠ syracuseSpineBranch u (3 * m + 2) % 3 := by
        rw [hg0, hg2]; rcases hq9 with h | h | h <;> omega
      have hm2 : syracuseSpineBranch u (3 * m + 1) % 3 ≠ syracuseSpineBranch u (3 * m + 2) % 3 := by
        rw [hg1, hg2]; rcases hq9 with h | h | h <;> omega
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
        exact absurd (congrArg Fin.val heq) (by dsimp [g]; first | exact hm0 | exact hm1 | exact hm2)
    · have hu2 : u % 3 = 2 := by omega
      have hq9 : q % 9 = 2 ∨ q % 9 = 5 ∨ q % 9 = 8 := by omega
      have hg0 : syracuseSpineBranch u (3 * m + 0) = (2 * q - 1) / 3 := by
        simpa [hu1, q] using triad_branch_eq_shifted (u := u) (m := m) (r := 0) hu3
      have hg1 : syracuseSpineBranch u (3 * m + 1) = (8 * q - 1) / 3 := by
        simpa [hu1, q] using triad_branch_eq_shifted (u := u) (m := m) (r := 1) hu3
      have hg2 : syracuseSpineBranch u (3 * m + 2) = (32 * q - 1) / 3 := by
        simpa [hu1, q] using triad_branch_eq_shifted (u := u) (m := m) (r := 2) hu3
      have hm0 : syracuseSpineBranch u (3 * m + 0) % 3 ≠ syracuseSpineBranch u (3 * m + 1) % 3 := by
        rw [hg0, hg1]; rcases hq9 with h | h | h <;> omega
      have hm1 : syracuseSpineBranch u (3 * m + 0) % 3 ≠ syracuseSpineBranch u (3 * m + 2) % 3 := by
        rw [hg0, hg2]; rcases hq9 with h | h | h <;> omega
      have hm2 : syracuseSpineBranch u (3 * m + 1) % 3 ≠ syracuseSpineBranch u (3 * m + 2) % 3 := by
        rw [hg1, hg2]; rcases hq9 with h | h | h <;> omega
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
        exact absurd (congrArg Fin.val heq) (by dsimp [g]; first | exact hm0 | exact hm1 | exact hm2)
  have hbij : Function.Bijective g := triad_fin3_bijective_of_ne hdisj_mod.1 hdisj_mod.2.1 hdisj_mod.2.2
  have huq_ge1 : ∀ r : Fin 3, 1 ≤ syracuseSpineBranch u (3 * m + r.1) := fun r => by
    unfold syracuseSpineBranch
    by_cases hu1 : u % 3 = 1
    · simp only [hu1, ↓reduceIte]
      have hpow : 4 ≤ 2 ^ (2 * (3 * m + r.1) + 2) := by
        have h1 : 2 ^ 2 ≤ 2 ^ (2 * (3 * m + r.1) + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact le_trans (by decide : 4 ≤ 2 ^ 2) h1
      have hprod : 4 ≤ 2 ^ (2 * (3 * m + r.1) + 2) * u := Nat.mul_le_mul hpow hu
      omega
    · simp only [hu1, ↓reduceIte]
      have hu2 : 2 ≤ u := by omega
      have hpow : 2 ≤ 2 ^ (2 * (3 * m + r.1) + 1) := by
        have h1 : 2 ^ 1 ≤ 2 ^ (2 * (3 * m + r.1) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact le_trans (by decide : 2 ≤ 2 ^ 1) h1
      have hprod : 4 ≤ 2 ^ (2 * (3 * m + r.1) + 1) * u := Nat.mul_le_mul hpow hu2
      omega
  have huniq : ∀ y : Fin 3, ∃! r : Fin 3, syracuseSpineBranch u (3 * m + r.1) % 3 = y.1 := fun y => by
    rcases triad_fin3_unique_of_bijective hbij y with ⟨r, hr, hru⟩
    refine ⟨r, congrArg Fin.val hr, fun r' hr' => hru r' (Fin.ext (by
      simpa [g] using hr'))⟩
  refine ⟨hbij, huniq 0, huniq 1, huniq 2, fun r hr0 => ?_⟩
  have hdy := (div3_nonperiodic_reachesSeed_pure_dyadic (huq_ge1 r) hr0).2
  exact hdy

/-! ## 2. Live Child Selectors, Non-Periodicity Transfer, & `2^G` Subtree Decomposition -/

/-- Selects the unique index `r ∈ {0, 1, 2}` whose `syracuseSpineBranch u r` lies in
`1 (mod 3)` (for `b = false`) or `2 (mod 3)` (for `b = true`). -/
def triadicLiveIdx (b : Bool) (u : ℕ) : Fin 3 :=
  let target := if b then 2 else 1
  if syracuseSpineBranch u 0 % 3 = target then ⟨0, by decide⟩
  else if syracuseSpineBranch u 1 % 3 = target then ⟨1, by decide⟩
  else ⟨2, by decide⟩

/-- The `b`-th live (`3 ∤ w`) odd Syracuse parent of `u` along the first triple (`m = 0`). -/
def triadicLiveChild (b : Bool) (u : ℕ) : ℕ :=
  syracuseSpineBranch u (triadicLiveIdx b u).1

/-- Generation-`G` odd, coprime-to-`3` spine node addressed by live path `bs : List Bool`. -/
def multigenSyracuseNode (u : ℕ) : List Bool → ℕ
  | [] => u
  | b :: bs => multigenSyracuseNode (triadicLiveChild b u) bs

private lemma triad_iterShortcut_succ_step (t x : ℕ) :
    iterShortcut (t + 1) x = shortcutStep (iterShortcut t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [iterShortcut, ih (shortcutStep x)]; rfl

private lemma triad_iterShortcut_zero_eq_zero : ∀ t : ℕ, iterShortcut t 0 = 0
  | 0 => rfl
  | t + 1 => by
      have h0 : shortcutStep 0 = 0 := by unfold shortcutStep; simp
      rw [iterShortcut, h0]; exact triad_iterShortcut_zero_eq_zero t

/-- Non-periodicity transfers unconditionally from `u` to every parent `syracuseSpineBranch u j`. -/
theorem syracuseSpineBranch_nonperiodic {u : ℕ} (hu : 1 ≤ u) (hodd : u % 2 = 1) (hu3 : u % 3 ≠ 0)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) (j : ℕ) :
    ∀ t : ℕ, 1 ≤ t → iterShortcut t (syracuseSpineBranch u j) ≠ syracuseSpineBranch u j := by
  have hprops := (odd_coprime3_syracuse_spine_kirchhoff_split hu hodd hu3 hnp (j + 1)).1 j
  let k := if u % 3 = 1 then 2 * j + 1 else 2 * j
  have hstep_w : shortcutStep (syracuseSpineBranch u j) = 2 ^ k * u := by
    have hkeq : (if u % 3 = 1 then 2 ^ (2 * j + 1) * u else 2 ^ (2 * j) * u) = 2 ^ k * u := by
      by_cases h : u % 3 = 1 <;> simp [k, h]
    exact hprops.2.2.trans hkeq
  intro t ht heq
  have h1 : iterShortcut (t + 1) (syracuseSpineBranch u j) = shortcutStep (iterShortcut t (syracuseSpineBranch u j)) :=
    triad_iterShortcut_succ_step t _
  have h2 : iterShortcut (t + 1) (syracuseSpineBranch u j) = iterShortcut t (shortcutStep (syracuseSpineBranch u j)) := by
    rw [← Nat.add_comm 1 t, iterShortcut_add 1 t]
    rfl
  have hcycle : iterShortcut t (2 ^ k * u) = 2 ^ k * u := by
    rw [← hstep_w, ← h2, h1, heq, hstep_w]
  exact syr_nonperiodic_two_pow_mul hu hnp k t ht hcycle

private lemma triad_liveChild_props {u : ℕ} (hu : 1 ≤ u) (hodd : u % 2 = 1) (hu3 : u % 3 ≠ 0)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) (b : Bool) :
    1 ≤ triadicLiveChild b u ∧
    triadicLiveChild b u % 2 = 1 ∧
    triadicLiveChild b u % 3 = (if b then 2 else 1) ∧
    (triadicLiveChild b u % 3 ≠ 0) ∧
    (∀ t : ℕ, 1 ≤ t → iterShortcut t (triadicLiveChild b u) ≠ triadicLiveChild b u) ∧
    (∀ n : ℕ, ReachesSeed (triadicLiveChild b u) n → ReachesSeed u n) := by
  let target := if b then 2 else 1
  have hbij := syracuseSpineBranch_triadic_mod3_bijection hu hodd hu3 0
  have hex : ∃ r : Fin 3, syracuseSpineBranch u r.1 % 3 = target := by
    cases hb : b
    · rcases hbij.2.2.1.exists with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      simpa [target, hb, Nat.mul_zero, Nat.zero_add] using hr
    · rcases hbij.2.2.2.1.exists with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      simpa [target, hb, Nat.mul_zero, Nat.zero_add] using hr
  have hmod : triadicLiveChild b u % 3 = target := by
    rcases hex with ⟨r, hr⟩
    have hr_cases : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by omega
    unfold triadicLiveChild triadicLiveIdx
    cases hb : b <;> dsimp only [target] at hr ⊢ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · split_ifs with h0 h1
      · exact h0
      · exact h1
      · rcases hr_cases with h | h | h
        · exact absurd (h ▸ hr) h0
        · exact absurd (h ▸ hr) h1
        · change syracuseSpineBranch u 2 % 3 = 1; rw [h] at hr; exact hr
    · split_ifs with h0 h1
      · exact h0
      · exact h1
      · rcases hr_cases with h | h | h
        · exact absurd (h ▸ hr) h0
        · exact absurd (h ▸ hr) h1
        · change syracuseSpineBranch u 2 % 3 = 2; rw [h] at hr; exact hr
  have hne0 : triadicLiveChild b u % 3 ≠ 0 := by
    rw [hmod]; cases b <;> decide
  let j := (triadicLiveIdx b u).1
  have hj_lt : j < 3 := (triadicLiveIdx b u).2
  have hsp := odd_coprime3_syracuse_spine_kirchhoff_split hu hodd hu3 hnp 3
  have hprops := hsp.1 j
  have hreach_u : ∀ n : ℕ, ReachesSeed (triadicLiveChild b u) n → ReachesSeed u n := fun n hn => by
    have hn_ge : 1 ≤ n := by
      by_contra hn0
      have hnz : n = 0 := by omega
      subst hnz
      obtain ⟨t, ht⟩ := hn
      rw [triad_iterShortcut_zero_eq_zero] at ht
      have h1 : 1 ≤ syracuseSpineBranch u j := hprops.1
      change 1 ≤ syracuseSpineBranch u j at h1
      change 0 = syracuseSpineBranch u j at ht
      omega
    exact (hsp.2.1 n hn_ge).mpr (Or.inr (Or.inl ⟨j, hj_lt, hn⟩))
  refine ⟨hprops.1, hprops.2.1, hmod, hne0, syracuseSpineBranch_nonperiodic hu hodd hu3 hnp j, hreach_u⟩

private lemma triad_sum_fin_succ_bool {G : ℕ} (F : (Fin (G + 1) → Bool) → ℕ) :
    (∑ f : (Fin (G + 1) → Bool), F f) =
      (∑ f' : (Fin G → Bool), F (Fin.cons false f')) +
      (∑ f' : (Fin G → Bool), F (Fin.cons true f')) := by
  let e : Bool × (Fin G → Bool) ≃ (Fin (G + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, fun i => f i.succ)
      left_inv := fun ⟨b, f'⟩ => by ext <;> simp
      right_inv := fun f => by
        ext i; refine Fin.cases (by simp) (fun j => by simp) i }
  rw [← Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, add_comm]

/-- **`2^G` Pairwise-Disjoint Multi-Generation Live Syracuse Subtrees (`Track 36B`):**
For any non-periodic odd `u ≥ 1` (`u % 3 ≠ 0`) and generation depth `G : ℕ`, the `2^G` nodes
`multigenSyracuseNode u (List.ofFn f)` are pairwise distinct, odd, coprime to `3`, non-periodic,
have pairwise disjoint `ReachesSeed` trees contained in `ReachesSeed u`, and satisfy
`∑ f : (Fin G → Bool), seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X ≤
  seedReachCount (ReachesSeed u) X`. -/
theorem live_syracuseSpineBranch_nonperiodic_and_multigen_tree :
    ∀ (G u : ℕ), 1 ≤ u → u % 2 = 1 → u % 3 ≠ 0 → (∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) →
      (∀ j : ℕ, ∀ t : ℕ, 1 ≤ t → iterShortcut t (syracuseSpineBranch u j) ≠ syracuseSpineBranch u j) ∧
      (∀ f : Fin G → Bool,
        let v := multigenSyracuseNode u (List.ofFn f)
        1 ≤ v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ t : ℕ, 1 ≤ t → iterShortcut t v ≠ v) ∧
          (∀ n : ℕ, ReachesSeed v n → ReachesSeed u n)) ∧
      (∀ f₁ f₂ : Fin G → Bool, f₁ ≠ f₂ → ∀ n : ℕ,
        ¬ (ReachesSeed (multigenSyracuseNode u (List.ofFn f₁)) n ∧
           ReachesSeed (multigenSyracuseNode u (List.ofFn f₂)) n)) ∧
      Function.Injective (fun f : Fin G → Bool => multigenSyracuseNode u (List.ofFn f)) ∧
      (∀ X : ℕ,
        ∑ f : (Fin G → Bool), seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X ≤
          seedReachCount (ReachesSeed u) X)
  | 0, u, hu, hodd, hu3, hnp => by
      refine ⟨syracuseSpineBranch_nonperiodic hu hodd hu3 hnp, ?_, ?_, ?_, ?_⟩
      · intro f
        have hnil : List.ofFn f = [] := List.eq_nil_of_length_eq_zero (by simp)
        rw [hnil]; dsimp [multigenSyracuseNode]
        exact ⟨hu, hodd, hu3, hnp, fun _ h => h⟩
      · intro f₁ f₂ hne
        exact absurd (Subsingleton.elim f₁ f₂) hne
      · intro f₁ f₂ _; exact Subsingleton.elim f₁ f₂
      · intro X
        have huniq : ∀ f : Fin 0 → Bool,
            multigenSyracuseNode u (List.ofFn f) = u := fun f => by
          have hnil : List.ofFn f = [] := List.eq_nil_of_length_eq_zero (by simp)
          simp [multigenSyracuseNode]
        rw [Finset.sum_congr rfl (fun f _ => by rw [huniq f]), Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
  | G + 1, u, hu, hodd, hu3, hnp => by
      have hpF := triad_liveChild_props hu hodd hu3 hnp false
      have hpT := triad_liveChild_props hu hodd hu3 hnp true
      have ihF := live_syracuseSpineBranch_nonperiodic_and_multigen_tree G (triadicLiveChild false u)
        hpF.1 hpF.2.1 hpF.2.2.2.1 hpF.2.2.2.2.1
      have ihT := live_syracuseSpineBranch_nonperiodic_and_multigen_tree G (triadicLiveChild true u)
        hpT.1 hpT.2.1 hpT.2.2.2.1 hpT.2.2.2.2.1
      have hnode_eq : ∀ (b : Bool) (f' : Fin G → Bool),
          multigenSyracuseNode u (List.ofFn (Fin.cons b f')) =
            multigenSyracuseNode (triadicLiveChild b u) (List.ofFn f') := by
        intro b f'
        rw [List.ofFn_succ, Fin.cons_zero]
        rfl
      have hnode_split : ∀ (f : Fin (G + 1) → Bool),
          multigenSyracuseNode u (List.ofFn f) =
            multigenSyracuseNode (triadicLiveChild (f 0) u) (List.ofFn (fun i => f i.succ)) := by
        intro f
        rw [List.ofFn_succ]
        rfl
      have hprops_all : ∀ f : Fin (G + 1) → Bool,
          let v := multigenSyracuseNode u (List.ofFn f)
          1 ≤ v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ t : ℕ, 1 ≤ t → iterShortcut t v ≠ v) ∧
            (∀ n : ℕ, ReachesSeed v n → ReachesSeed u n) := by
        intro f
        rw [hnode_split f]
        cases hb : f 0
        · rcases ihF.2.1 (fun i => f i.succ) with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, h4, fun n hn => hpF.2.2.2.2.2 n (h5 n hn)⟩
        · rcases ihT.2.1 (fun i => f i.succ) with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, h4, fun n hn => hpT.2.2.2.2.2 n (h5 n hn)⟩
      have hsp3 := odd_coprime3_syracuse_spine_kirchhoff_split hu hodd hu3 hnp 3
      have hidx_ne : triadicLiveIdx false u ≠ triadicLiveIdx true u := by
        intro heq
        have hch : triadicLiveChild false u = triadicLiveChild true u := by
          unfold triadicLiveChild; rw [heq]
        have h1 := hpF.2.2.1; have h2 := hpT.2.2.1
        rw [hch] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        omega
      have hdisj : ∀ f₁ f₂ : Fin (G + 1) → Bool, f₁ ≠ f₂ → ∀ n : ℕ,
          ¬ (ReachesSeed (multigenSyracuseNode u (List.ofFn f₁)) n ∧
             ReachesSeed (multigenSyracuseNode u (List.ofFn f₂)) n) := by
        intro f₁ f₂ hne n ⟨hn1, hn2⟩
        rw [hnode_split f₁] at hn1; rw [hnode_split f₂] at hn2
        by_cases h0 : f₁ 0 = f₂ 0
        · have htl : (fun i : Fin G => f₁ i.succ) ≠ (fun i : Fin G => f₂ i.succ) := by
            intro hfun
            apply hne
            ext i
            refine Fin.cases h0 (fun j => congrFun hfun j) i
          cases hb : f₁ 0
          · have hb2 : f₂ 0 = false := h0.symm.trans hb
            rw [hb] at hn1; rw [hb2] at hn2
            exact ihF.2.2.1 _ _ htl n ⟨hn1, hn2⟩
          · have hb2 : f₂ 0 = true := h0.symm.trans hb
            rw [hb] at hn1; rw [hb2] at hn2
            exact ihT.2.2.1 _ _ htl n ⟨hn1, hn2⟩
        · have hreach1 : ReachesSeed (triadicLiveChild (f₁ 0) u) n := by
            cases hb : f₁ 0 <;> rw [hb] at hn1
            · exact ihF.2.1 _ |>.2.2.2.2 n hn1
            · exact ihT.2.1 _ |>.2.2.2.2 n hn1
          have hreach2 : ReachesSeed (triadicLiveChild (f₂ 0) u) n := by
            cases hb : f₂ 0 <;> rw [hb] at hn2
            · exact ihF.2.1 _ |>.2.2.2.2 n hn2
            · exact ihT.2.1 _ |>.2.2.2.2 n hn2
          have hj_ne : (triadicLiveIdx (f₁ 0) u).1 ≠ (triadicLiveIdx (f₂ 0) u).1 := by
            cases hb1 : f₁ 0 <;> cases hb2 : f₂ 0
            · exact absurd (hb1.trans hb2.symm) h0
            · exact Fin.val_ne_of_ne hidx_ne
            · exact Fin.val_ne_of_ne hidx_ne.symm
            · exact absurd (hb1.trans hb2.symm) h0
          exact hsp3.2.2.1 (triadicLiveIdx (f₁ 0) u).1 (triadicLiveIdx (f₁ 0) u).2
            (triadicLiveIdx (f₂ 0) u).1 (triadicLiveIdx (f₂ 0) u).2 hj_ne n ⟨hreach1, hreach2⟩
      have hinj : Function.Injective (fun f : Fin (G + 1) → Bool => multigenSyracuseNode u (List.ofFn f)) := by
        intro f₁ f₂ heq
        by_contra hne
        have hr1 : ReachesSeed (multigenSyracuseNode u (List.ofFn f₁)) (multigenSyracuseNode u (List.ofFn f₁)) :=
          ⟨0, rfl⟩
        have hr2 : ReachesSeed (multigenSyracuseNode u (List.ofFn f₂)) (multigenSyracuseNode u (List.ofFn f₁)) :=
          ⟨0, by rw [iterShortcut]; exact heq⟩
        exact hdisj f₁ f₂ hne _ ⟨hr1, hr2⟩
      have hcnt : ∀ X : ℕ,
          ∑ f : (Fin (G + 1) → Bool), seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X ≤
            seedReachCount (ReachesSeed u) X := by
        intro X
        rw [triad_sum_fin_succ_bool]
        have hcongrF : ∑ f' : (Fin G → Bool),
              seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn (Fin.cons false f')))) X =
            ∑ f' : (Fin G → Bool),
              seedReachCount (ReachesSeed (multigenSyracuseNode (triadicLiveChild false u) (List.ofFn f'))) X :=
          Finset.sum_congr rfl fun f' _ => by rw [hnode_eq false f']
        have hcongrT : ∑ f' : (Fin G → Bool),
              seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn (Fin.cons true f')))) X =
            ∑ f' : (Fin G → Bool),
              seedReachCount (ReachesSeed (multigenSyracuseNode (triadicLiveChild true u) (List.ofFn f'))) X :=
          Finset.sum_congr rfl fun f' _ => by rw [hnode_eq true f']
        have hsumF : ∑ f' : (Fin G → Bool),
              seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn (Fin.cons false f')))) X ≤
            seedReachCount (ReachesSeed (triadicLiveChild false u)) X := by
          rw [hcongrF]; exact ihF.2.2.2.2 X
        have hsumT : ∑ f' : (Fin G → Bool),
              seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn (Fin.cons true f')))) X ≤
            seedReachCount (ReachesSeed (triadicLiveChild true u)) X := by
          rw [hcongrT]; exact ihT.2.2.2.2 X
        let jF := (triadicLiveIdx false u).1
        let jT := (triadicLiveIdx true u).1
        have hjFT : jF ≠ jT := Fin.val_ne_of_ne hidx_ne
        have htwo_sum : seedReachCount (ReachesSeed (syracuseSpineBranch u jF)) X +
            seedReachCount (ReachesSeed (syracuseSpineBranch u jT)) X ≤
            ∑ j ∈ Finset.range 3, seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X := by
          have hmemF : jF ∈ Finset.range 3 := Finset.mem_range.mpr (triadicLiveIdx false u).2
          have hmemT : jT ∈ (Finset.range 3).erase jF := Finset.mem_erase.mpr ⟨hjFT.symm, Finset.mem_range.mpr (triadicLiveIdx true u).2⟩
          have hs1 := Finset.add_sum_erase (Finset.range 3)
            (fun j => seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X) hmemF
          have hs2 := Finset.single_le_sum (f := fun j => seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X)
            (fun _ _ => Nat.zero_le _) hmemT
          omega
        have hk := hsp3.2.2.2.2 X
        change _ ≤ seedReachCount (ReachesSeed (syracuseSpineBranch u jF)) X at hsumF
        change _ ≤ seedReachCount (ReachesSeed (syracuseSpineBranch u jT)) X at hsumT
        omega
      exact ⟨syracuseSpineBranch_nonperiodic hu hodd hu3 hnp, hprops_all, hdisj, hinj, hcnt⟩

end CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore

-- APAF Bioinformatics | TriadicSyracuseSpineAndMultigenTreeCore.lean | Approved | 2026-12-12
