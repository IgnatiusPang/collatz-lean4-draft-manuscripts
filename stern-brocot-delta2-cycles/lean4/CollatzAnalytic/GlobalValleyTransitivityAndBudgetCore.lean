/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore

/-!
# Canonical First-Return Valley Transitivity & Global `3`-Adic Valley Budget (`Track 44C-I`)

Foundational first-half module for Track 44C on top of
`MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore`:

1. **`gvbc_nextV_transitive_and_distinct`:**
   Proves that every valley-to-valley coupling witness `(h, d, u, nextV)` on a scale-matched
   primitive affine `3x + c` cycle coincides with the canonical first-return valley map, hence
   `nextV` acts transitively as a single `r`-cycle on `V = cycleValleys hm a` with pairwise
   distinct iterates along `< V.card`.
2. **`global_three_adic_valley_budget_and_crash_law`:**
   Derives the exact `3`-adic drop budget `∑ d v = P - m`, parity budget
   `V.card + (V.filter (3 ∣ u ·)).card ≤ P - m`, LTE weighted sum `≤ P - m`, uniform logarithmic
   crash bound `min (v₃(u (nextV v))) (h v + v₃(u v)) ≤ Nat.log 3 (P - m) + 1`, and `c = 1 → P < 2 * m`.
3. **`gvbc_all_t_le_sq_vmax`:**
   Proves that every cycle element `x t` (including non-valley rising peaks) obeys
   `x t + 1 ≤ (x v_max + 1)^2` for the maximum valley value `x v_max`.
-/

namespace CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore

/-! ## 1. Canonical First-Return Valley Map, Uniqueness, & Cycle Transitivity -/

private def gvbcStep {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩

private def gvbcPrev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma gvbc_step_prev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    gvbcStep hm (gvbcPrev hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + m - 1) % m + 1) % m = t.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.1 + m - 1 + 1 = t.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma gvbc_prev_step {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    gvbcPrev hm (gvbcStep hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + 1) % m + m - 1) % m = t.1
  have h1 : 1 ≤ (t.1 + 1) % m + m := by omega
  rw [show (t.1 + 1) % m + m - 1 = (t.1 + 1) % m + (m - 1) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.1 + 1 + (m - 1) = t.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma gvbc_step_iter_val {m : ℕ} (hm : 1 ≤ m) :
    ∀ s : ℕ, ∀ t : Fin m, ((gvbcStep hm)^[s] t).1 = (t.1 + s) % m
  | 0, t => by simp [Nat.mod_eq_of_lt t.2]
  | s + 1, t => by
      rw [Function.iterate_succ_apply']
      change (((gvbcStep hm)^[s] t).1 + 1) % m = (t.1 + (s + 1)) % m
      rw [gvbc_step_iter_val hm s t, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma gvbc_step_sub {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : Fin m) :
    ∃ s : ℕ, s < m ∧ (gvbcStep hm)^[s] t₁ = t₂ := by
  refine ⟨(t₂.1 + m - t₁.1) % m, Nat.mod_lt _ hm, Fin.ext ?_⟩
  rw [gvbc_step_iter_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have ht1 : t₁.1 < m := t₁.2
  have ht2 : t₂.1 < m := t₂.2
  rw [show t₁.1 + (t₂.1 + m - t₁.1) = t₂.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht2]

private lemma gvbc_prev_iter_step_iter {m : ℕ} (hm : 1 ≤ m) :
    ∀ s : ℕ, ∀ t : Fin m, (gvbcPrev hm)^[s] ((gvbcStep hm)^[s] t) = t
  | 0, t => rfl
  | s + 1, t => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', gvbc_prev_step]
      exact gvbc_prev_iter_step_iter hm s t

private lemma gvbc_step_iter_prev_iter {m : ℕ} (hm : 1 ≤ m) :
    ∀ s : ℕ, ∀ t : Fin m, (gvbcStep hm)^[s] ((gvbcPrev hm)^[s] t) = t
  | 0, t => rfl
  | s + 1, t => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', gvbc_step_prev]
      exact gvbc_step_iter_prev_iter hm s t

private lemma gvbc_exists_peak_ahead {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hne : (cycleValleys hm a).Nonempty) (v : Fin m) :
    ∃ j : ℕ, 2 ≤ a ((gvbcStep hm)^[j] v) := by
  rcases hne with ⟨v₀, hv₀⟩
  rcases gvbc_step_sub hm v (gvbcPrev hm v₀) with ⟨s, _, hs⟩
  have hge2 : 2 ≤ a (gvbcPrev hm v₀) := (Finset.mem_filter.mp hv₀).2
  exact ⟨s, by rw [hs]; exact hge2⟩

private noncomputable def gvbcNextK {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hne : (cycleValleys hm a).Nonempty) (v : Fin m) : ℕ :=
  Nat.find (gvbc_exists_peak_ahead hm a hne v)

private noncomputable def gvbcNextV {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hne : (cycleValleys hm a).Nonempty) (v : Fin m) : Fin m :=
  (gvbcStep hm)^[gvbcNextK hm a hne v + 1] v

private lemma gvbc_nextV_mem {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hne : (cycleValleys hm a).Nonempty) (v : Fin m) :
    gvbcNextV hm a hne v ∈ cycleValleys hm a := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change 2 ≤ a (gvbcPrev hm ((gvbcStep hm)^[gvbcNextK hm a hne v + 1] v))
  rw [Function.iterate_succ_apply', gvbc_prev_step]
  exact Nat.find_spec (gvbc_exists_peak_ahead hm a hne v)

private lemma gvbc_nextV_reach {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hne : (cycleValleys hm a).Nonempty) :
    ∀ v₀ ∈ cycleValleys hm a, ∀ w ∈ cycleValleys hm a, ∃ k : ℕ, (gvbcNextV hm a hne)^[k] v₀ = w := by
  intro v₀ hv₀ w hw
  rcases gvbc_step_sub hm v₀ w with ⟨s, _, hs⟩
  have hind : ∀ s : ℕ, ∀ v ∈ cycleValleys hm a, (gvbcStep hm)^[s] v = w →
      ∃ k : ℕ, (gvbcNextV hm a hne)^[k] v = w := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro v _ heq
      cases s with
      | zero => exact ⟨0, by simpa using heq⟩
      | succ s' =>
          have hge_k : gvbcNextK hm a hne v ≤ s' := by
            by_contra hlt
            have hs_lt : s' < gvbcNextK hm a hne v := Nat.lt_of_not_ge hlt
            have hnot2 : ¬ 2 ≤ a ((gvbcStep hm)^[s'] v) :=
              Nat.find_min (gvbc_exists_peak_ahead hm a hne v) hs_lt
            have hprev_eq : gvbcPrev hm w = (gvbcStep hm)^[s'] v := by
              rw [← heq, Function.iterate_succ_apply', gvbc_prev_step]
            have hw2 : 2 ≤ a (gvbcPrev hm w) := (Finset.mem_filter.mp hw).2
            rw [hprev_eq] at hw2
            exact hnot2 hw2
          have hrem : s' + 1 - (gvbcNextK hm a hne v + 1) < s' + 1 := by omega
          have heq_next : (gvbcStep hm)^[s' + 1 - (gvbcNextK hm a hne v + 1)]
              (gvbcNextV hm a hne v) = w := by
            dsimp [gvbcNextV]
            rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply (gvbcStep hm),
              Nat.succ_eq_add_one,
              show s' + 1 - (gvbcNextK hm a hne v + 1) + gvbcNextK hm a hne v + 1 = s' + 1 by omega]
            exact heq
          rcases ih (s' + 1 - (gvbcNextK hm a hne v + 1)) hrem (gvbcNextV hm a hne v)
            (gvbc_nextV_mem hm a hne v) heq_next with ⟨t, ht⟩
          exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
  exact hind s v₀ hv₀ hs

lemma gvbc_two_pow_mul_odd_eq {a₁ a₂ u₁ u₂ : ℕ}
    (hu1 : u₁ % 2 = 1) (hu2 : u₂ % 2 = 1) (heq : 2 ^ a₁ * u₁ = 2 ^ a₂ * u₂) :
    a₁ = a₂ ∧ u₁ = u₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exfalso
    have heq' : 2 ^ a₁ * u₁ = 2 ^ a₁ * (2 ^ (a₂ - a₁) * u₂) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a₁) heq'
    have h2 : 2 ∣ 2 ^ (a₂ - a₁) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    rw [hq, mul_assoc] at hmul; omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a₁) heq⟩
  · exfalso
    have heq' : 2 ^ a₂ * (2 ^ (a₁ - a₂) * u₁) = 2 ^ a₂ * u₂ := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a₂) heq'
    have h2 : 2 ∣ 2 ^ (a₁ - a₂) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    rw [hq, mul_assoc] at hmul; omega

private lemma gvbc_canonical_coupling_eq_nextV {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    (h d u : Fin m → ℕ) (nextV : Fin m → Fin m)
    (hne : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) :
    ∀ v ∈ cycleValleys hp.2.2.2.1 a, nextV v = gvbcNextV hp.2.2.2.1 a hne v := by
  rcases hp with ⟨hc, hcodd, _, hm, hInj, hprops, hstep⟩
  intro v hv
  let k := gvbcNextK hm a hne v
  let peak := (gvbcStep hm)^[k] v
  let v' := gvbcNextV hm a hne v
  have hones : ∀ j < k, a ⟨(v.1 + j) % m, Nat.mod_lt _ hm⟩ = 1 := fun j hj => by
    have hnot2 : ¬ 2 ≤ a ((gvbcStep hm)^[j] v) :=
      Nat.find_min (gvbc_exists_peak_ahead hm a hne v) hj
    have h1 := (hprops ((gvbcStep hm)^[j] v)).1
    have heq_f : (⟨(v.1 + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = (gvbcStep hm)^[j] v :=
      Fin.ext (gvbc_step_iter_val hm j v).symm
    rw [heq_f]; omega
  have hrise := (rising_run_two_adic_valley_divisibility hm x a hstep v k hones).1
  have hpeak_eq : (⟨(v.1 + k) % m, Nat.mod_lt _ hm⟩ : Fin m) = peak :=
    Fin.ext (gvbc_step_iter_val hm k v).symm
  rw [hpeak_eq] at hrise
  have hpeak_ge2 : 2 ≤ a peak := Nat.find_spec (gvbc_exists_peak_ahead hm a hne v)
  have hstep_peak := hstep peak
  have hv'_eq : (⟨(peak.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = v' :=
    (Function.iterate_succ_apply' (gvbcStep hm) k v).symm
  rw [hv'_eq] at hstep_peak
  have h4div : 4 ∣ 3 * x peak + c := by
    rw [← hstep_peak]
    exact dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 hpeak_ge2) (x v')
  have hxpeak_odd : x peak % 2 = 1 := (hprops peak).2.1
  have hmod4 : (x peak + c) % 4 = 2 := by rcases h4div with ⟨q, hq⟩; omega
  let q_pk := (x peak + c) / 2
  have hqpk_odd : q_pk % 2 = 1 := by omega
  have hpk_eq : x peak + c = 2 * q_pk := by omega
  have hpow_mul : 2 ^ (k + 1) * q_pk = 3 ^ k * (x v + c) := by
    calc 2 ^ (k + 1) * q_pk = 2 ^ k * (2 * q_pk) := by rw [pow_succ]; ring
      _ = 2 ^ k * (x peak + c) := by rw [hpk_eq]
      _ = 3 ^ k * (x v + c) := hrise
  have hcop : Nat.Coprime (2 ^ (k + 1)) (3 ^ k) := (by decide : Nat.Coprime 2 3).pow (k + 1) k
  rcases hcop.dvd_of_dvd_mul_left ⟨q_pk, hpow_mul.symm⟩ with ⟨u₀, hu₀⟩
  have hqpk_eq : q_pk = 3 ^ k * u₀ := by
    have hmul : 2 ^ (k + 1) * q_pk = 2 ^ (k + 1) * (3 ^ k * u₀) := by
      rw [hpow_mul, hu₀]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hmul
  have hu₀_odd : u₀ % 2 = 1 := by
    rw [hqpk_eq] at hqpk_odd
    have h3odd : (3 ^ k) % 2 = 1 := by simpa using Nat.pow_mod 3 k 2
    rw [Nat.mul_mod, h3odd] at hqpk_odd; omega
  have ha1 : 1 ≤ a peak := by omega
  have hstep_c : 2 * (2 ^ (a peak - 1) * x v' + c) = 2 * (3 ^ (k + 1) * u₀) := calc
    2 * (2 ^ (a peak - 1) * x v' + c) = 2 ^ a peak * x v' + 2 * c := by
        rw [mul_add, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
    _ = (3 * x peak + c) + 2 * c := by rw [hstep_peak]
    _ = 3 * (x peak + c) := by ring
    _ = 3 * (2 * (3 ^ k * u₀)) := by rw [hpk_eq, hqpk_eq]
    _ = 2 * (3 ^ (k + 1) * u₀) := by rw [pow_succ']; ring
  have hstep_u0 : 2 ^ (a peak - 1) * x v' + c = 3 ^ (k + 1) * u₀ := by omega
  have hsv := hcoup v hv
  obtain ⟨hh_eq, hu_eq⟩ :=
    gvbc_two_pow_mul_odd_eq hsv.2.2.2.1 hu₀_odd (hsv.2.2.2.2.1.symm.trans hu₀)
  have hstep_v : 2 ^ d v * x (nextV v) + c = 3 ^ (k + 1) * u₀ := by
    rw [← hh_eq, ← hu_eq]; exact hsv.2.2.2.2.2
  have heq_rhs : 2 ^ d v * x (nextV v) = 2 ^ (a peak - 1) * x v' := by omega
  have hx_eq := (gvbc_two_pow_mul_odd_eq (hprops (nextV v)).2.1 (hprops v').2.1 heq_rhs).2
  exact hInj hx_eq

private lemma gvbc_orbit_short_reach {α : Type*} (V : Finset α) (f : α → α)
    (hmaps : Set.MapsTo f (V : Set α) (V : Set α)) (v₀ : α) (hv₀ : v₀ ∈ V)
    (hreach : ∀ w ∈ V, ∃ k : ℕ, f^[k] v₀ = w) :
    ∀ w ∈ V, ∃ k : ℕ, k < V.card ∧ f^[k] v₀ = w := by
  intro w hw
  let k := Nat.find (hreach w hw)
  have hk_eq : f^[k] v₀ = w := Nat.find_spec (hreach w hw)
  have hf_mem : ∀ t : ℕ, f^[t] v₀ ∈ V := fun t => by
    induction t with
    | zero => exact hv₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  have hk_lt : k < V.card := by
    by_contra hge
    have hlt_card : V.card < (Finset.range (k + 1)).card := by rw [Finset.card_range]; omega
    obtain ⟨i, hi, j, hj, hij, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card (fun t _ => hf_mem t)
    rw [Finset.mem_range] at hi hj
    obtain ⟨i', j', hij_lt, hj_le, heq'⟩ : ∃ i' j', i' < j' ∧ j' ≤ k ∧ f^[i'] v₀ = f^[j'] v₀ := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, hlt, by omega, heq⟩
      · exact ⟨j, i, hgt, by omega, heq.symm⟩
    have hshort : f^[k - (j' - i')] v₀ = w := by
      have hdecomp : k = (k - j') + j' := by omega
      rw [show k - (j' - i') = (k - j') + i' by omega, Function.iterate_add_apply, heq',
        ← Function.iterate_add_apply, ← hdecomp]
      exact hk_eq
    exact Nat.find_min (hreach w hw) (by omega : k - (j' - i') < k) hshort
  exact ⟨k, hk_lt, hk_eq⟩

/-- **Transitivity & Pairwise-Distinct Orbit Law for `nextV` (`Track 44C`):** -/
theorem gvbc_nextV_transitive_and_distinct {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (_hgt : ∀ t : Fin m, c < x t)
    (h d u : Fin m → ℕ) (nextV : Fin m → Fin m)
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m))
      (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hne : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) :
    let V := cycleValleys hp.2.2.2.1 a
    (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ k : ℕ, k < V.card ∧ nextV^[k] v₁ = v₂) ∧
    (∀ v₀ ∈ V, Set.InjOn (fun k => nextV^[k] v₀) (Finset.range V.card)) ∧
    (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ < V.card ∧ nextV^[ℓ] v₁ = v₂) := by
  intro V
  have hcan := gvbc_canonical_coupling_eq_nextV x a hp h d u nextV hne hcoup
  have hiter_eq : ∀ v₀ ∈ V, ∀ t : ℕ, nextV^[t] v₀ = (gvbcNextV hp.2.2.2.1 a hne)^[t] v₀ := by
    intro v₀ hv₀ t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hcan _ (by
          clear ih
          induction t with
          | zero => exact hv₀
          | succ s _ => rw [Function.iterate_succ_apply']; exact gvbc_nextV_mem _ _ _ _)
  have hreach_all : ∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ k : ℕ, k < V.card ∧ nextV^[k] v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂
    have hreach : ∀ w ∈ V, ∃ k : ℕ, nextV^[k] v₁ = w := fun w hw => by
      obtain ⟨k, hk⟩ := gvbc_nextV_reach hp.2.2.2.1 a hne v₁ hv₁ w hw
      exact ⟨k, (hiter_eq v₁ hv₁ k).trans hk⟩
    exact gvbc_orbit_short_reach V nextV hbij.1 v₁ hv₁ hreach v₂ hv₂
  have hinj : ∀ v₀ ∈ V, Set.InjOn (fun k => nextV^[k] v₀) (Finset.range V.card) := by
    intro v₀ hv₀
    have hmem : ∀ t : ℕ, nextV^[t] v₀ ∈ V := fun t => by
      induction t with
      | zero => exact hv₀
      | succ s ih => rw [Function.iterate_succ_apply']; exact hbij.1 ih
    have himg : (Finset.range V.card).image (fun k => nextV^[k] v₀) = V := by
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, _, rfl⟩; exact hmem k
      · intro hw
        rcases hreach_all v₀ hv₀ w hw with ⟨k, hk, heq⟩
        exact ⟨k, Finset.mem_range.mpr hk, heq⟩
    have hcard_eq : ((Finset.range V.card).image (fun k => nextV^[k] v₀)).card =
        (Finset.range V.card).card := by rw [himg, Finset.card_range]
    exact Finset.card_image_iff.mp hcard_eq
  refine ⟨hreach_all, hinj, fun v₁ hv₁ v₂ hv₂ hne12 => ?_⟩
  rcases hreach_all v₁ hv₁ v₂ hv₂ with ⟨ℓ, hℓ_lt, hℓ_eq⟩
  refine ⟨ℓ, ?_, hℓ_lt, hℓ_eq⟩
  by_contra h0
  have hℓ0 : ℓ = 0 := by omega
  subst hℓ0
  exact hne12 (by simpa using hℓ_eq)

/-- **Cycle-Wide Quadratic Valley Envelope (`Track 44C`):**
Every cycle element `x t` (including peaks) obeys `x t + 1 ≤ (x v_max + 1)^2` for the
maximum valley value `x v_max`. -/
lemma gvbc_all_t_le_sq_vmax {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t)
    (v_max : Fin m) (hvmax_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v ≤ x v_max)
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty) :
    ∀ t : Fin m, x t + 1 ≤ (x v_max + 1) ^ 2 := by
  rcases hp with ⟨_, _, _, hm, _, hprops, hstep⟩
  let V := cycleValleys hm a
  intro t
  have hback : ∃ j : ℕ, (gvbcPrev hm)^[j] t ∈ V := by
    rcases hneV with ⟨v₀, hv₀⟩
    rcases gvbc_step_sub hm v₀ t with ⟨s, _, hs⟩
    refine ⟨s, ?_⟩
    rw [← hs, gvbc_prev_iter_step_iter]; exact hv₀
  let j := Nat.find hback
  let v := (gvbcPrev hm)^[j] t
  have hv_mem : v ∈ V := Nat.find_spec hback
  have ht_eq : (gvbcStep hm)^[j] v = t := gvbc_step_iter_prev_iter hm j t
  have hones : ∀ i < j, a ⟨(v.1 + i) % m, Nat.mod_lt _ hm⟩ = 1 := fun i hi => by
    have hstep_i : (gvbcStep hm)^[i + 1] v = (gvbcPrev hm)^[j - (i + 1)] t := by
      dsimp [v]
      conv_lhs => rhs; rw [show j = (i + 1) + (j - (i + 1)) by omega, Function.iterate_add_apply]
      exact gvbc_step_iter_prev_iter hm (i + 1) _
    have hnotV : (gvbcStep hm)^[i + 1] v ∉ V := by
      rw [hstep_i]; exact Nat.find_min hback (by omega)
    have hprev_lt : ¬ 2 ≤ a (gvbcPrev hm ((gvbcStep hm)^[i + 1] v)) := by
      intro hge2
      exact hnotV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2⟩)
    rw [Function.iterate_succ_apply', gvbc_prev_step] at hprev_lt
    have heq_f : (⟨(v.1 + i) % m, Nat.mod_lt _ hm⟩ : Fin m) = (gvbcStep hm)^[i] v :=
      Fin.ext (gvbc_step_iter_val hm i v).symm
    have h1 := (hprops ((gvbcStep hm)^[i] v)).1
    rw [heq_f]; omega
  have hrise := rising_run_two_adic_valley_divisibility hm x a hstep v j hones
  have h2j_le : 2 ^ j ≤ x v + 1 := Nat.le_of_dvd (by omega) hrise.2
  have h3j_le : 3 ^ j ≤ 2 ^ (2 * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) j
  have hstep_eq : 2 ^ j * (x t + 1) = 3 ^ j * (x v + 1) := by
    have h1 : (⟨(v.1 + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t := by
      rw [show (⟨(v.1 + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = (gvbcStep hm)^[j] v from
        Fin.ext (gvbc_step_iter_val hm j v).symm, ht_eq]
    rw [← h1]; exact hrise.1
  have hmul_le : 2 ^ j * (x t + 1) ≤ 2 ^ j * (2 ^ j * (x v + 1)) := by
    rw [hstep_eq, ← mul_assoc, ← pow_add, show j + j = 2 * j by omega]
    exact Nat.mul_le_mul_right (x v + 1) h3j_le
  have hxt_le : x t + 1 ≤ 2 ^ j * (x v + 1) := Nat.le_of_mul_le_mul_left hmul_le (pow_pos (by decide) j)
  have hv_sq : (x v + 1) ^ 2 ≤ (x v_max + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (hvmax_le v hv_mem) 1) 2
  calc x t + 1 ≤ 2 ^ j * (x v + 1) := hxt_le
    _ ≤ (x v + 1) * (x v + 1) := Nat.mul_le_mul_right _ h2j_le
    _ = (x v + 1) ^ 2 := by ring
    _ ≤ (x v_max + 1) ^ 2 := hv_sq

/-! ## 2. Global `3`-Adic Valley Budget, Weighted LTE Sum, `P < 2 * m`, & `v₃` Crash Law -/

private lemma gvbc_two_pow_sub_one_dvd3_iff : ∀ d : ℕ, 3 ∣ 2 ^ d - 1 ↔ 2 ∣ d := by
  intro d
  have hmod3 : ∀ k : ℕ, (k % 2 = 0 → 2 ^ k % 3 = 1) ∧ (k % 2 = 1 → 2 ^ k % 3 = 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        constructor <;> intro hk <;> rw [pow_succ, Nat.mul_mod]
        · have := ih.2 (by omega); omega
        · have := ih.1 (by omega); omega
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  constructor
  · intro hd3
    by_contra hodd
    have h2 : 2 ^ d % 3 = 2 := (hmod3 d).2 (by omega)
    omega
  · rintro ⟨k, rfl⟩
    have h2 : 2 ^ (2 * k) % 3 = 1 := (hmod3 (2 * k)).1 (by omega)
    omega

private lemma gvbc_lte_drop_bound {c d hv hnv u_v u_nv : ℕ}
    (hc3 : c % 3 ≠ 0) (hhv : 1 ≤ hv) (hd1 : 1 ≤ d) (hunv1 : 1 ≤ u_nv)
    (hvv : 2 ^ (d + hnv) * u_nv = 3 ^ hv * u_v + c * (2 ^ d - 1)) :
    (3 ∣ u_nv ↔ 2 ∣ d) ∧
    (3 ∣ u_nv → 2 * 3 ^ (min (padicValNat 3 u_nv) (hv + padicValNat 3 u_v) - 1) ∣ d) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcop23 : Nat.Coprime 3 (2 ^ (d + hnv)) := (by decide : Nat.Coprime 3 2).pow_right _
  have hhv0 : hv ≠ 0 := by omega
  have hiff : 3 ∣ u_nv ↔ 2 ∣ d := by
    have hdiv_iff : 3 ∣ u_nv ↔ 3 ∣ c * (2 ^ d - 1) := by
      constructor
      · intro hu3
        have h3L : 3 ∣ 2 ^ (d + hnv) * u_nv := dvd_mul_of_dvd_right hu3 _
        have h3T : 3 ∣ 3 ^ hv * u_v := dvd_mul_of_dvd_left (dvd_pow_self 3 hhv0) _
        rw [hvv] at h3L
        exact (Nat.dvd_add_right h3T).mp h3L
      · intro hc2
        have h3T : 3 ∣ 3 ^ hv * u_v := dvd_mul_of_dvd_left (dvd_pow_self 3 hhv0) _
        have h3R : 3 ∣ 2 ^ (d + hnv) * u_nv := by rw [hvv]; exact dvd_add h3T hc2
        exact hcop23.dvd_of_dvd_mul_left h3R
    have hcopc : Nat.Coprime 3 c := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
    rw [hdiv_iff, hcopc.dvd_mul_left, gvbc_two_pow_sub_one_dvd3_iff]
  refine ⟨hiff, fun hu3 => ?_⟩
  have hdev : 2 ∣ d := hiff.mp hu3
  let e := min (padicValNat 3 u_nv) (hv + padicValNat 3 u_v)
  have hvnv_pos : 1 ≤ padicValNat 3 u_nv := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (by omega)).mp (by simpa using hu3)
  have he1 : 1 ≤ e := le_min hvnv_pos (by omega)
  have hdvd_unv : 3 ^ e ∣ u_nv := by
    have hpow : 3 ^ e ∣ 3 ^ padicValNat 3 u_nv := Nat.pow_dvd_pow 3 (min_le_left _ _)
    exact hpow.trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 u_nv)
  have hdvd_uv : 3 ^ padicValNat 3 u_v ∣ u_v := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 u_v
  have hdvd_term : 3 ^ e ∣ 3 ^ hv * u_v := by
    have hpow : 3 ^ e ∣ 3 ^ (hv + padicValNat 3 u_v) := Nat.pow_dvd_pow 3 (min_le_right _ _)
    rw [pow_add] at hpow
    exact hpow.trans (Nat.mul_dvd_mul_left _ hdvd_uv)
  have hdvd_c2 : 3 ^ e ∣ c * (2 ^ d - 1) := by
    have hL : 3 ^ e ∣ 2 ^ (d + hnv) * u_nv := dvd_mul_of_dvd_right hdvd_unv _
    rw [hvv] at hL
    exact (Nat.dvd_add_right hdvd_term).mp hL
  have hcop3c : Nat.Coprime (3 ^ e) c :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)).pow_left e
  have hdvd_mers : 3 ^ e ∣ 2 ^ d - 1 := hcop3c.dvd_of_dvd_mul_left hdvd_c2
  have h2d1_ne : 2 ^ d - 1 ≠ 0 := by
    have h2 : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd1)
    omega
  have he_le_val : e ≤ padicValNat 3 (2 ^ d - 1) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le h2d1_ne).mp hdvd_mers
  have hlte := padicValNat_three_two_pow_sub_one_even hd1 hdev
  have he1_le : e - 1 ≤ padicValNat 3 d := by omega
  have hdvd_3d : 3 ^ (e - 1) ∣ d :=
    (Nat.pow_dvd_pow 3 he1_le).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 d)
  have hcop2_3 : Nat.Coprime 2 (3 ^ (e - 1)) := (by decide : Nat.Coprime 2 3).pow_right _
  exact hcop2_3.mul_dvd_of_dvd_of_dvd hdev hdvd_3d

private lemma gvbc_finset_prod_lt_prod_nat {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℕ) (hpos : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hlt a (Finset.mem_insert_self a t)
      have hfa_pos := hpos a (Finset.mem_insert_self a t)
      by_cases ht : t.Nonempty
      · have ih' := ih ht (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
          (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
        have hgt_prod : 0 < ∏ i ∈ t, g i :=
          Finset.prod_pos fun i hi => lt_trans (hpos i (Finset.mem_insert_of_mem hi))
            (hlt i (Finset.mem_insert_of_mem hi))
        nlinarith only [hfa, ih', hfa_pos, hgt_prod]
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
        simpa using hfa

/-- **Global `3`-Adic Valley Budget, Weighted LTE Sum, `P < 2 * m`, & `v₃` Crash Law (`Track 44C`):** -/
theorem global_three_adic_valley_budget_and_crash_law {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) (hc3 : c % 3 ≠ 0) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∑ v ∈ V, h v = m) ∧
      (∑ v ∈ V, d v = P - m) ∧
      (V.card + (V.filter (fun v => 3 ∣ u v)).card ≤ P - m) ∧
      (∑ v ∈ V, (if 3 ∣ u (nextV v) then
        2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) else 1) ≤ P - m) ∧
      (∀ v ∈ V, 3 ∣ u (nextV v) →
        min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) ≤ Nat.log 3 (P - m) + 1) ∧
      (c = 1 → P < 2 * m) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) := by
  intro hm V P
  rcases exact_valley_to_valley_coupling_and_dual_harmonic_pinch x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_coupl, _, _, _⟩
  have hsum_d : ∑ v ∈ V, d v = P - m := by
    have hsplit : ∑ v ∈ V, (h v + d v) = (∑ v ∈ V, h v) + ∑ v ∈ V, d v := Finset.sum_add_distrib
    have hh_eq : ∑ v ∈ V, h v = m := hsum_h
    have hhd_eq : ∑ v ∈ V, (h v + d v) = P := hsum_hd
    rw [hhd_eq, hh_eq] at hsplit
    omega
  have hlte_pt : ∀ v ∈ V,
      (3 ∣ u (nextV v) ↔ 2 ∣ d v) ∧
      (3 ∣ u (nextV v) →
        2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ∣ d v) := fun v hv => by
    have hs := hv_coupl v hv
    have hsn := hv_coupl (nextV v) (hbij.1 hv)
    exact gvbc_lte_drop_bound hc3 hs.1 hs.2.1 hsn.2.2.1 hs.2.2.2.2.2.2.2.2.1
  have hwt_pt : ∀ v ∈ V,
      (if 3 ∣ u (nextV v) then
        2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) else 1) ≤ d v := fun v hv => by
    have hs := hv_coupl v hv
    by_cases hu3 : 3 ∣ u (nextV v)
    · simp only [hu3, ↓reduceIte]
      exact Nat.le_of_dvd hs.2.1 ((hlte_pt v hv).2 hu3)
    · simp only [hu3, ↓reduceIte]
      exact hs.2.1
  have hlte_sum : ∑ v ∈ V, (if 3 ∣ u (nextV v) then
      2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) else 1) ≤ P - m := by
    calc ∑ v ∈ V, _ ≤ ∑ v ∈ V, d v := Finset.sum_le_sum fun v hv => hwt_pt v hv
      _ = P - m := hsum_d
  have hpar_pt : ∀ v ∈ V, 1 + (if 3 ∣ u (nextV v) then 1 else 0) ≤ d v := fun v hv => by
    have hs := hv_coupl v hv
    by_cases hu3 : 3 ∣ u (nextV v)
    · simp only [hu3, ↓reduceIte]
      rcases (hlte_pt v hv).1.mp hu3 with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      omega
    · simp only [hu3, ↓reduceIte]; omega
  have hfilter_eq : (V.filter (fun v => 3 ∣ u (nextV v))).card = (V.filter (fun v => 3 ∣ u v)).card := by
    have himg : (V.filter (fun v => 3 ∣ u (nextV v))).image nextV = V.filter (fun v => 3 ∣ u v) := by
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hbij.1 hv.1, hv.2⟩
      · intro hw
        rw [Finset.mem_filter] at hw
        rcases hbij.2.2 hw.1 with ⟨v, hv, rfl⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hw.2⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn (hbij.2.1.mono (Finset.filter_subset _ V))).symm
  have hpar_sum : V.card + (V.filter (fun v => 3 ∣ u v)).card ≤ P - m := by
    have hsum1 : ∑ v ∈ V, (1 + (if 3 ∣ u (nextV v) then 1 else 0)) =
        V.card + (V.filter (fun v => 3 ∣ u (nextV v))).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id]
    calc V.card + (V.filter (fun v => 3 ∣ u v)).card
        = V.card + (V.filter (fun v => 3 ∣ u (nextV v))).card := by rw [hfilter_eq]
      _ = ∑ v ∈ V, (1 + (if 3 ∣ u (nextV v) then 1 else 0)) := hsum1.symm
      _ ≤ ∑ v ∈ V, d v := Finset.sum_le_sum fun v hv => hpar_pt v hv
      _ = P - m := hsum_d
  have hcrash : ∀ v ∈ V, 3 ∣ u (nextV v) →
      min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) ≤ Nat.log 3 (P - m) + 1 := fun v hv hu3 => by
    let e := min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v))
    have hwt_le : 2 * 3 ^ (e - 1) ≤ P - m := by
      have hterm := hwt_pt v hv
      simp only [hu3, ↓reduceIte] at hterm
      exact hterm.trans (by
        have hs := Finset.single_le_sum (f := fun w => d w) (fun _ _ => Nat.zero_le _) hv
        omega)
    have hp1 : 1 ≤ 3 ^ (e - 1) := Nat.one_le_pow _ 3 (by decide)
    have h3_le : 3 ^ (e - 1) ≤ P - m := by omega
    have hle_log : e - 1 ≤ Nat.log 3 (P - m) := Nat.le_log_of_pow_le (by decide : 1 < 3) h3_le
    omega
  have hc1_P : c = 1 → P < 2 * m := fun hc1 => by
    subst hc1
    rcases hp with ⟨_, _, _, hm1, _, _, hstep⟩
    have hlt_pt : ∀ t : Fin m, 2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩ < 4 * x t := fun t => by
      rw [hstep t]; have hx := hgt t; omega
    have hprod_pos : ∀ t ∈ (Finset.univ : Finset (Fin m)),
        0 < 2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩ := fun t _ =>
      Nat.mul_pos (pow_pos (by decide) _) (by have := hgt ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩; omega)
    have hprod_lt := gvbc_finset_prod_lt_prod_nat Finset.univ
      ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ _ _ hprod_pos (fun t _ => hlt_pt t)
    have hperm : ∏ t : Fin m, x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩ = ∏ t : Fin m, x t :=
      Fintype.prod_equiv ⟨gvbcStep hm1, gvbcPrev hm1, gvbc_prev_step hm1, gvbc_step_prev hm1⟩ _ _
        (fun _ => rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hperm] at hprod_lt
    have h2P_lt : (∏ t : Fin m, 2 ^ a t) < ∏ _t : Fin m, (4 : ℕ) :=
      Nat.lt_of_mul_lt_mul_right hprod_lt
    have h2P_eq : ∏ t : Fin m, 2 ^ a t = 2 ^ P := by
      dsimp [P]; rw [Finset.prod_pow_eq_pow_sum]
    have h4m_eq : ∏ _t : Fin m, (4 : ℕ) = 2 ^ (2 * m) := by
      rw [Finset.prod_const, Finset.card_fin, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h2P_eq, h4m_eq] at h2P_lt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2P_lt
  refine ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_d, hpar_sum, hlte_sum, hcrash, hc1_P, fun v hv => ?_⟩
  have hs := hv_coupl v hv
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩

end CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore

/- APAF Bioinformatics | GlobalValleyTransitivityAndBudgetCore.lean | Approved | 2026-12-13 -/
