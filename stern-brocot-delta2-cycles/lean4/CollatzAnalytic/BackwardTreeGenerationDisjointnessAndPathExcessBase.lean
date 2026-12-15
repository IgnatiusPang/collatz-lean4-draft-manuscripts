/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore

/-!
# Backward-Tree Generation Disjointness & `+1`-Excess Path Majorisation (`Track 58B` Base)

Constructs exact finite backward-tree generation paths `path : List ℕ` (ordered from leaf to root `w`)
and establishes their unconditional arithmetic invariants:

1. **`isValidSyrPreimageExp` & `syrPreimageChild`:**
   Defines valid Syracuse preimage steps `c = (2^a * p - 1) / 3` (`3 ∤ c`, odd, `≥ 5` when `p ≥ 5`),
   proving `syrStepNat c = p`, `padicValNat 2 (3 * c + 1) = a`, `ReachesSeed w c`, and the strict
   `+1`-excess harmonic shrink `(3 / 2^a) * (1 / p) < 1 / c`.
2. **`validGenPath`, `genNode`, & `genWeight`:**
   Defines generation paths over `List ℕ` (`[] ↦ w`, `a :: rest ↦ syrPreimageChild (genNode w rest) a`)
   with strictly positive weight `genWeight path = ∏ (3 / 2^a)`.
3. **`genNode_injective_same_length`, `genNode_injective_all_depths`, & `genWeight_div_root_le_inv_node`:**
   Proves path injectivity at fixed depth unconditionally and across all depths under non-periodicity
   of `w`, together with `(genWeight path) / w ≤ 1 / genNode w path`.
-/

namespace CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore

/-! ## 1. Single-Step Syracuse Preimage Exponent & Node Properties -/

/-- Predicate asserting `a ≥ 1` produces a valid coprime-to-`3` odd Syracuse preimage of `p`. -/
def isValidSyrPreimageExp (p a : ℕ) : Prop :=
  1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0

instance (p a : ℕ) : Decidable (isValidSyrPreimageExp p a) :=
  inferInstanceAs (Decidable (1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0))

/-- Syracuse odd preimage child `(2^a * p - 1) / 3` of `p` at 2-adic step `a`. -/
def syrPreimageChild (p a : ℕ) : ℕ :=
  (2 ^ a * p - 1) / 3

/-- Exact arithmetic, Syracuse-step inverse, and `+1`-excess harmonic contraction for `syrPreimageChild`. -/
lemma syrPreimageChild_props {p a : ℕ} (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (_hp3 : p % 3 ≠ 0)
    (hval : isValidSyrPreimageExp p a) :
    let c := syrPreimageChild p a
    5 ≤ c ∧ c % 2 = 1 ∧ c % 3 ≠ 0 ∧
    3 * c + 1 = 2 ^ a * p ∧
    syrStepNat c = p ∧
    padicValNat 2 (3 * c + 1) = a ∧
    ((3 : ℝ) / (2 : ℝ) ^ a) / (p : ℝ) < 1 / (c : ℝ) := by
  intro c
  rcases hval with ⟨ha1, hmod3, hc3⟩
  have h2a_ge2 : 2 ≤ 2 ^ a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
    omega
  have h2a_even : 2 ^ a % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have hmul_ge10 : 10 ≤ 2 ^ a * p := by nlinarith only [h2a_ge2, hp5]
  have h3c_eq : 3 * c + 1 = 2 ^ a * p := by
    dsimp [c, syrPreimageChild]
    omega
  have hc_ge3 : 3 ≤ c := by omega
  have hc_odd : c % 2 = 1 := by
    have h2p_even : (2 ^ a * p) % 2 = 0 := by rw [Nat.mul_mod, h2a_even, zero_mul, Nat.zero_mod]
    omega
  have hc_ge5 : 5 ≤ c := by
    have hc_cop3 : c % 3 ≠ 0 := by simpa [c, syrPreimageChild] using hc3
    omega
  obtain ⟨hsyr, hval2⟩ := ssr_preimage_eq (by omega) (by omega) hp_odd h3c_eq
  have hharm : ((3 : ℝ) / (2 : ℝ) ^ a) / (p : ℝ) < 1 / (c : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hlt_R : 3 * (c : ℝ) < (2 : ℝ) ^ a * (p : ℝ) := by
      have : 3 * c < 2 ^ a * p := by omega
      exact_mod_cast this
    rw [div_div, div_lt_div_iff₀ (mul_pos h2a_pos hp_pos) hc_pos]
    linarith only [hlt_R]
  exact ⟨hc_ge5, hc_odd, hc3, h3c_eq, hsyr, hval2, hharm⟩

lemma reachesSeed_syrPreimageChild {w p a : ℕ} (hw_odd : w % 2 = 1) (hp5 : 5 ≤ p)
    (hp_odd : p % 2 = 1) (hp3 : p % 3 ≠ 0) (hval : isValidSyrPreimageExp p a)
    (hreach : ReachesSeed w p) :
    ReachesSeed w (syrPreimageChild p a) := by
  have hprops := syrPreimageChild_props hp5 hp_odd hp3 hval
  set c := syrPreimageChild p a
  have ha1 : 1 ≤ a := hval.1
  have hc_odd : c % 2 = 1 := hprops.2.1
  have h3c_eq : 3 * c + 1 = 2 ^ a * p := hprops.2.2.2.1
  have hshort : shortcutStep c = 2 ^ (a - 1) * p := by
    unfold shortcutStep
    have hne : c % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hpow : 2 * (2 ^ (a - 1) * p) = 3 * c + 1 := by
      calc 2 * (2 ^ (a - 1) * p) = (2 * 2 ^ (a - 1)) * p := by ring
        _ = 2 ^ a * p := by rw [← pow_succ', Nat.sub_add_cancel ha1]
        _ = 3 * c + 1 := h3c_eq.symm
    omega
  have hpow_reach : ReachesSeed w (2 ^ (a - 1) * p) :=
    (odd_target_reachesSeed_two_pow_iff.1 hw_odd (a - 1) p).mpr hreach
  rcases hpow_reach with ⟨t, ht⟩
  exact ⟨t + 1, by simpa [iterShortcut, hshort] using ht⟩

/-! ## 2. Backward-Tree Generation Paths `validGenPath`, `genNode`, & `genWeight` -/

/-- Endpoint reached from root `w` along leaf-to-root generation exponent path `path`. -/
def genNode (w : ℕ) : List ℕ → ℕ
  | [] => w
  | a :: rest => syrPreimageChild (genNode w rest) a

/-- Inductive validity of a backward-tree generation path from seed `w`. -/
def validGenPath (w : ℕ) : List ℕ → Prop
  | [] => True
  | a :: rest => validGenPath w rest ∧ isValidSyrPreimageExp (genNode w rest) a

instance (w : ℕ) (path : List ℕ) : Decidable (validGenPath w path) := by
  induction path with
  | nil => exact inferInstanceAs (Decidable True)
  | cons a rest ih => exact @instDecidableAnd _ _ ih (inferInstanceAs (Decidable (isValidSyrPreimageExp (genNode w rest) a)))

/-- Positive Markov-duality path weight `∏_{a ∈ path} (3 / 2^a)`. -/
noncomputable def genWeight : List ℕ → ℝ
  | [] => 1
  | a :: rest => ((3 : ℝ) / (2 : ℝ) ^ a) * genWeight rest

lemma genWeight_pos (path : List ℕ) : 0 < genWeight path := by
  induction path with
  | nil => norm_num [genWeight]
  | cons a rest ih => unfold genWeight; positivity

lemma genWeight_append (p₁ p₂ : List ℕ) :
    genWeight (p₁ ++ p₂) = genWeight p₁ * genWeight p₂ := by
  induction p₁ with
  | nil => simp [genWeight]
  | cons a rest ih => simp only [List.cons_append, genWeight, ih]; ring

lemma genNode_append (w : ℕ) (p₁ p₂ : List ℕ) :
    genNode w (p₁ ++ p₂) = genNode (genNode w p₂) p₁ := by
  induction p₁ with
  | nil => simp [genNode]
  | cons a rest ih => simp only [List.cons_append, genNode, ih]

lemma validGenPath_append_iff (w : ℕ) (p₁ p₂ : List ℕ) :
    validGenPath w (p₁ ++ p₂) ↔ validGenPath w p₂ ∧ validGenPath (genNode w p₂) p₁ := by
  induction p₁ with
  | nil => simp [validGenPath]
  | cons a rest ih =>
      simp only [List.cons_append, validGenPath, genNode_append, ih]
      tauto

/-- Structural node invariants along any `validGenPath w path` for `5 ≤ w`, odd `w`, `3 ∤ w`. -/
theorem genNode_props {w : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (path : List ℕ) (hval : validGenPath w path) :
    5 ≤ genNode w path ∧ (genNode w path) % 2 = 1 ∧ (genNode w path) % 3 ≠ 0 ∧
    ReachesSeed w (genNode w path) ∧
    (syrStepNat^[path.length]) (genNode w path) = w := by
  induction path with
  | nil =>
      refine ⟨hw5, hw_odd, hw3, reachesSeed_self w, rfl⟩
  | cons a rest ih =>
      rcases hval with ⟨hrest, ha⟩
      rcases ih hrest with ⟨h5, hodd, hcop3, hreach, hiter⟩
      have hprops := syrPreimageChild_props h5 hodd hcop3 ha
      refine ⟨hprops.1, hprops.2.1, hprops.2.2.1,
        reachesSeed_syrPreimageChild hw_odd h5 hodd hcop3 ha hreach, ?_⟩
      simpa [genNode, Function.iterate_succ_apply, hprops.2.2.2.2.1] using hiter

/-! ## 3. Path Injectivity (Same-Depth & All-Depths) and `+1`-Excess Harmonic Bound -/

/-- Unconditional generation-`d` injectivity: distinct valid paths of equal length yield distinct nodes. -/
theorem genNode_injective_same_length {w : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    {p₁ p₂ : List ℕ} (hv1 : validGenPath w p₁) (hv2 : validGenPath w p₂)
    (hlen : p₁.length = p₂.length) (heq : genNode w p₁ = genNode w p₂) :
    p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
      cases p₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a₁ r₁ ih =>
      cases p₂ with
      | nil => simp at hlen
      | cons a₂ r₂ =>
          rcases hv1 with ⟨hr1, ha1⟩
          rcases hv2 with ⟨hr2, ha2⟩
          have hp1 := genNode_props hw5 hw_odd hw3 r₁ hr1
          have hp2 := genNode_props hw5 hw_odd hw3 r₂ hr2
          have hc1 := syrPreimageChild_props hp1.1 hp1.2.1 hp1.2.2.1 ha1
          have hc2 := syrPreimageChild_props hp2.1 hp2.2.1 hp2.2.2.1 ha2
          have hnode_eq : syrPreimageChild (genNode w r₁) a₁ = syrPreimageChild (genNode w r₂) a₂ := heq
          have hr_eq : genNode w r₁ = genNode w r₂ := by
            have := congrArg syrStepNat hnode_eq
            simpa [hc1.2.2.2.2.1, hc2.2.2.2.2.1] using this
          have ha_eq : a₁ = a₂ := by
            have := congrArg (fun n => padicValNat 2 (3 * n + 1)) hnode_eq
            simpa [hc1.2.2.2.2.2.1, hc2.2.2.2.2.2.1] using this
          rw [ha_eq, ih hr1 hr2 (by simpa using hlen) hr_eq]

private lemma btg_syrStepNat_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n = 3 * n + 1 ∧
    1 ≤ syrStepNat n ∧ syrStepNat n % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hdvd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
  have hmul : 2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n = 3 * n + 1 :=
    Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ syrStepNat n := by
    by_contra h0
    have hz : syrStepNat n = 0 := by omega
    rw [hz, mul_zero] at hmul; omega
  have hodd : syrStepNat n % 2 = 1 := by
    by_contra hev
    have hd2 : 2 ∣ syrStepNat n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hd2 with ⟨q, hq⟩
    have hsucc : 2 ^ (padicValNat 2 (3 * n + 1) + 1) ∣ 3 * n + 1 := ⟨q, by
      calc 3 * n + 1 = 2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n := hmul.symm
        _ = 2 ^ padicValNat 2 (3 * n + 1) * (2 * q) := by rw [hq]
        _ = 2 ^ (padicValNat 2 (3 * n + 1) + 1) * q := by rw [pow_succ]; ring⟩
    have hle : padicValNat 2 (3 * n + 1) + 1 ≤ padicValNat 2 (3 * n + 1) := by
      rw [Nat.padicValNat_def] at hsucc ⊢; exact (multiplicity_dvd_iff_le hne).mp hsucc
    omega
  exact ⟨hmul, hpos, hodd⟩

private lemma syrStepNat_eq_iterShortcut_single {z : ℕ} (hz1 : 1 ≤ z) (hz_odd : z % 2 = 1) :
    let a := padicValNat 2 (3 * z + 1)
    1 ≤ a ∧ syrStepNat z = iterShortcut a z := by
  obtain ⟨h2a, _hp1, _hp_odd⟩ := btg_syrStepNat_spec hz1
  set a := padicValNat 2 (3 * z + 1)
  have ha1 : 1 ≤ a := by
    by_contra h0
    have hz0 : a = 0 := by omega
    rw [hz0, pow_zero, one_mul] at h2a
    omega
  have h1 : shortcutStep z = 2 ^ (a - 1) * syrStepNat z := by
    unfold shortcutStep
    have hne : z % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hm2 : 2 * (2 ^ (a - 1) * syrStepNat z) = 3 * z + 1 := by
      calc 2 * (2 ^ (a - 1) * syrStepNat z) = (2 * 2 ^ (a - 1)) * syrStepNat z := by ring
        _ = 2 ^ a * syrStepNat z := by rw [← pow_succ', Nat.sub_add_cancel ha1]
        _ = 3 * z + 1 := h2a
    omega
  have hiter_two : ∀ e y : ℕ, iterShortcut e (2 ^ e * y) = y := by
    intro e
    induction e with
    | zero => intro y; simp [iterShortcut]
    | succ k ihk =>
        intro y
        rw [pow_succ', mul_assoc, iterShortcut]
        have hs : shortcutStep (2 * (2 ^ k * y)) = 2 ^ k * y := by
          unfold shortcutStep; simp
        rw [hs, ihk]
  have hs_iter : iterShortcut a z = syrStepNat z := by
    rw [show a = 1 + (a - 1) by omega, iterShortcut_add]
    have h1_eq : iterShortcut 1 z = shortcutStep z := rfl
    rw [h1_eq, h1, hiter_two]
  exact ⟨ha1, hs_iter.symm⟩

private lemma iterSyrStep_eq_iterShortcut {w : ℕ} (hw1 : 1 ≤ w) (hw_odd : w % 2 = 1) :
    ∀ t : ℕ, 1 ≤ t → ∃ S : ℕ, t ≤ S ∧ (syrStepNat^[t]) w = iterShortcut S w := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨ha1, hstep⟩ := syrStepNat_eq_iterShortcut_single hw1 hw_odd
        exact ⟨padicValNat 2 (3 * w + 1), ha1, by simpa using hstep⟩
      · obtain ⟨S, hS_ge, hS_eq⟩ := ih (by omega)
        have hodd_m : ∀ k : ℕ, 1 ≤ (syrStepNat^[k]) w ∧ ((syrStepNat^[k]) w) % 2 = 1 := by
          intro k
          induction k with
          | zero => exact ⟨hw1, hw_odd⟩
          | succ j ihj =>
              obtain ⟨_, hp1, hp_odd⟩ := btg_syrStepNat_spec ihj.1
              simpa [Function.iterate_succ_apply'] using ⟨hp1, hp_odd⟩
        set z := (syrStepNat^[m]) w
        obtain ⟨ha1, hstep_z⟩ := syrStepNat_eq_iterShortcut_single (hodd_m m).1 (hodd_m m).2
        refine ⟨S + padicValNat 2 (3 * z + 1), by dsimp [z] at ha1 ⊢; omega, ?_⟩
        rw [Function.iterate_succ_apply']
        change syrStepNat z = iterShortcut (S + padicValNat 2 (3 * z + 1)) w
        rw [hstep_z, iterShortcut_add]
        dsimp [z]
        rw [← show syrStepNat^[m] w = iterShortcut S w from hS_eq]

/-- **All-Depths Generation Injectivity under Non-Periodicity:**
When `w` is non-periodic under `iterShortcut`, distinct `validGenPath w` paths have distinct nodes
even across different path lengths `p₁.length ≠ p₂.length`. -/
theorem genNode_injective_all_depths {w : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w)
    {p₁ p₂ : List ℕ} (hv1 : validGenPath w p₁) (hv2 : validGenPath w p₂)
    (heq : genNode w p₁ = genNode w p₂) :
    p₁ = p₂ := by
  have hsyr_np : ∀ t : ℕ, 1 ≤ t → (syrStepNat^[t]) w ≠ w := by
    intro t ht hcyc
    obtain ⟨S, hSt, hSeq⟩ := iterSyrStep_eq_iterShortcut (by omega) hw_odd t ht
    exact hnp S (by omega) (hSeq.symm.trans hcyc)
  induction p₁ generalizing p₂ with
  | nil =>
      cases p₂ with
      | nil => rfl
      | cons a₂ r₂ =>
          have hp2 := genNode_props hw5 hw_odd hw3 (a₂ :: r₂) hv2
          have hcyc : (syrStepNat^[(a₂ :: r₂).length]) w = w := by
            have := hp2.2.2.2.2
            rwa [← heq] at this
          exact False.elim (hsyr_np _ (by simp) hcyc)
  | cons a₁ r₁ ih =>
      cases p₂ with
      | nil =>
          have hp1 := genNode_props hw5 hw_odd hw3 (a₁ :: r₁) hv1
          have hcyc : (syrStepNat^[(a₁ :: r₁).length]) w = w := by
            have := hp1.2.2.2.2
            rwa [heq] at this
          exact False.elim (hsyr_np _ (by simp) hcyc)
      | cons a₂ r₂ =>
          rcases hv1 with ⟨hr1, ha1⟩
          rcases hv2 with ⟨hr2, ha2⟩
          have hp1 := genNode_props hw5 hw_odd hw3 r₁ hr1
          have hp2 := genNode_props hw5 hw_odd hw3 r₂ hr2
          have hc1 := syrPreimageChild_props hp1.1 hp1.2.1 hp1.2.2.1 ha1
          have hc2 := syrPreimageChild_props hp2.1 hp2.2.1 hp2.2.2.1 ha2
          have hnode_eq : syrPreimageChild (genNode w r₁) a₁ = syrPreimageChild (genNode w r₂) a₂ := heq
          have hr_eq : genNode w r₁ = genNode w r₂ := by
            have := congrArg syrStepNat hnode_eq
            simpa [hc1.2.2.2.2.1, hc2.2.2.2.2.1] using this
          have ha_eq : a₁ = a₂ := by
            have := congrArg (fun n => padicValNat 2 (3 * n + 1)) hnode_eq
            simpa [hc1.2.2.2.2.2.1, hc2.2.2.2.2.2.1] using this
          rw [ha_eq, ih hr1 hr2 hr_eq]

/-- **`+1`-Excess Harmonic Majorisation (`Track 58B`):**
For every valid path from `w ≥ 5` (`w` odd, `3 ∤ w`), `genWeight path / w ≤ 1 / genNode w path`,
with strict inequality whenever `path ≠ []`. -/
theorem genWeight_div_root_le_inv_node {w : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (path : List ℕ) (hval : validGenPath w path) :
    genWeight path / (w : ℝ) ≤ 1 / (genNode w path : ℝ) ∧
    (path ≠ [] → genWeight path / (w : ℝ) < 1 / (genNode w path : ℝ)) := by
  induction path with
  | nil => simp [genWeight, genNode]
  | cons a rest ih =>
      rcases hval with ⟨hrest, ha⟩
      have hp_rest := genNode_props hw5 hw_odd hw3 rest hrest
      have hc := syrPreimageChild_props hp_rest.1 hp_rest.2.1 hp_rest.2.2.1 ha
      have hprev := (ih hrest).1
      have hmul : ((3 : ℝ) / (2 : ℝ) ^ a) * (genWeight rest / (w : ℝ)) ≤
          ((3 : ℝ) / (2 : ℝ) ^ a) * (1 / (genNode w rest : ℝ)) :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
      have hstrict : genWeight (a :: rest) / (w : ℝ) < 1 / (genNode w (a :: rest) : ℝ) := by
        calc genWeight (a :: rest) / (w : ℝ)
            = ((3 : ℝ) / (2 : ℝ) ^ a) * (genWeight rest / (w : ℝ)) := by rw [genWeight]; ring
          _ ≤ ((3 : ℝ) / (2 : ℝ) ^ a) * (1 / (genNode w rest : ℝ)) := hmul
          _ = ((3 : ℝ) / (2 : ℝ) ^ a) / (genNode w rest : ℝ) := by ring
          _ < 1 / (genNode w (a :: rest) : ℝ) := hc.2.2.2.2.2.2
      exact ⟨hstrict.le, fun _ => hstrict⟩

end CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase

-- APAF Bioinformatics | BackwardTreeGenerationDisjointnessAndPathExcessBase.lean | Approved | 2026-12-15