/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
import CollatzAnalytic.ValleyMonotonicitySlopeEquivalenceAndF2InversionCore

/-!
# Cyclic Valley Transitivity & `c = 1` Multi-Valley Structure Base (`Campaign 50`, Track 50C)

Breaks out the cyclic `nextV`-orbit transitivity and `c = 1` multi-valley structural base
under `< 450` lines on top of `ExactDualRValleyIdentityAndMersenneExtinctionCore`,
`ExactRValleyProductIdentityAndOneCircuitFinitenessCore`, and
`ValleyMonotonicitySlopeEquivalenceAndF2InversionCore`:

1. **`valley_nextV_cyclic_transitive`:**
   Proves purely from the `2`-adic valley factorisation + oddness + cycle injectivity that
   `nextV` acts transitively as a single periodic orbit on `V = cycleValleys hm a`.
2. **`c1_multi_valley_threshold_and_structure`:**
   Establishes `2 ≤ V.card`, `v_min ∈ V`, `2 ≤ h v_min`, `x v_min % 4 = 3`, and
   `x v_min ≤ C₉ * V.card * P ^ 9` for all primitive scale-matched `c = 1` cycles with
   `M₀ ≤ m` or `∀ t, X_inv ≤ x t`.
-/

namespace CollatzAnalytic.CyclicValleyTransitivityAndCarryProductBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyMonotonicitySlopeEquivalenceAndF2InversionCore

/-! ## 1. Cyclic Transitivity of `nextV` & `c = 1` Multi-Valley Structure -/

private def vShift {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j : ℕ) : Fin m :=
  ⟨(t.1 + j) % m, Nat.mod_lt _ hm⟩

private def vPrev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma vShift_zero {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : vShift hm t 0 = t := by
  apply Fin.ext; simp [vShift, Nat.mod_eq_of_lt t.isLt]

private lemma vShift_add {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j₁ j₂ : ℕ) :
    vShift hm (vShift hm t j₁) j₂ = vShift hm t (j₁ + j₂) := by
  apply Fin.ext; change ((t.1 + j₁) % m + j₂) % m = (t.1 + (j₁ + j₂)) % m
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma vPrev_vShift_succ {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j : ℕ) :
    vPrev hm (vShift hm t (j + 1)) = vShift hm t j := by
  apply Fin.ext
  have ht : t.1 < m := t.isLt
  change ((t.1 + (j + 1)) % m + m - 1) % m = (t.1 + j) % m
  rw [show (t.1 + (j + 1)) % m + m - 1 = (t.1 + (j + 1)) % m + (m - 1) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.1 + (j + 1) + (m - 1) = t.1 + j + m by omega,
    Nat.add_mod_right]

private lemma vShift_sub {m : ℕ} (hm : 1 ≤ m) (v₁ v₂ : Fin m) :
    ∃ s : ℕ, s < m ∧ vShift hm v₁ s = v₂ := by
  refine ⟨(v₂.1 + m - v₁.1) % m, Nat.mod_lt _ hm, Fin.ext ?_⟩
  change (v₁.1 + (v₂.1 + m - v₁.1) % m) % m = v₂.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hv1 : v₁.1 < m := v₁.2
  have hv2 : v₂.1 < m := v₂.2
  rw [show v₁.1 + (v₂.1 + m - v₁.1) = v₂.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv2]

private lemma valley_step_vShift_eq {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hv_spec : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧
      2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
      2 ^ d v * (x (nextV v) + c) = 3 ^ h v * u v + c * (2 ^ d v - 1)) :
    ∀ v ∈ cycleValleys hp.2.2.2.1 a,
      nextV v = vShift hp.2.2.2.1 v (h v) ∧
      (∀ j < h v - 1, a (vShift hp.2.2.2.1 v j) = 1) := by
  rcases hp with ⟨_, hcodd, _, hm, hxinj, hprops, hstep⟩
  intro v hv
  rcases hv_spec v hv with ⟨hh1, hd1, _, _, hx_eq, hnext_eq, _⟩
  have h1a : ∀ t : Fin m, 1 ≤ a t := fun t => (hprops t).1
  have hxodd : ∀ t : Fin m, x t % 2 = 1 := fun t => (hprops t).2.1
  have hrun_eq : ∀ j : ℕ, (∀ s < j, a (vShift hm v s) = 1) →
      2 ^ j * (x (vShift hm v j) + c) = 3 ^ j * (x v + c) := by
    intro j hones
    induction j with
    | zero => simp [vShift_zero]
    | succ s ih =>
        have ihs := ih fun r hr => hones r (Nat.lt_succ_of_lt hr)
        have ha1 : a (vShift hm v s) = 1 := hones s (Nat.lt_succ_self s)
        have hst := hstep (vShift hm v s)
        have hnxt : (⟨((vShift hm v s).1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = vShift hm v (s + 1) := by
          rw [← vShift_add]; rfl
        rw [ha1, pow_one, hnxt] at hst
        calc 2 ^ (s + 1) * (x (vShift hm v (s + 1)) + c)
            = 2 ^ s * (2 * x (vShift hm v (s + 1)) + 2 * c) := by rw [pow_succ']; ring
          _ = 2 ^ s * (3 * (x (vShift hm v s) + c)) := by rw [hst]; ring
          _ = 3 * (2 ^ s * (x (vShift hm v s) + c)) := by ring
          _ = 3 * (3 ^ s * (x v + c)) := by rw [ihs]
          _ = 3 ^ (s + 1) * (x v + c) := by rw [pow_succ']; ring
  have hones : ∀ j < h v - 1, a (vShift hm v j) = 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj_lt
      have hprev_ones : ∀ s < j, a (vShift hm v s) = 1 := fun s hs => ih s hs (hs.trans hj_lt)
      have hrun := hrun_eq j hprev_ones
      by_contra ha_ne1
      have ha_ge2 : 2 ≤ a (vShift hm v j) := by have := h1a (vShift hm v j); omega
      have hst := hstep (vShift hm v j)
      have h4dvd : 4 ∣ 3 * x (vShift hm v j) + c := by
        rw [← hst]
        have h4a : 4 ∣ 2 ^ a (vShift hm v j) := by
          rw [show a (vShift hm v j) = (a (vShift hm v j) - 2) + 2 by omega, pow_add]
          exact ⟨2 ^ (a (vShift hm v j) - 2), by norm_num; ring⟩
        exact dvd_mul_of_dvd_left h4a _
      have hxjo := hxodd (vShift hm v j)
      have hmod4_2 : (x (vShift hm v j) + c) % 4 = 2 := by
        have h4m : (3 * x (vShift hm v j) + c) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4dvd
        omega
      have h4_eq : 2 ^ j * (x (vShift hm v j) + c) = 2 ^ j * (3 ^ j * 2 ^ (h v - j) * u v) := by
        calc 2 ^ j * (x (vShift hm v j) + c) = 3 ^ j * (x v + c) := hrun
          _ = 3 ^ j * (2 ^ h v * u v) := by rw [hx_eq]
          _ = 2 ^ j * (3 ^ j * 2 ^ (h v - j) * u v) := by
              have hsp : 2 ^ h v = 2 ^ j * 2 ^ (h v - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              rw [hsp]; ring
      have hxc := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) j) h4_eq
      have h2hdvd : 4 ∣ 2 ^ (h v - j) := by
        rw [show h v - j = (h v - j - 2) + 2 by omega, pow_add]
        exact ⟨2 ^ (h v - j - 2), by norm_num; ring⟩
      have h4xc : 4 ∣ x (vShift hm v j) + c := by
        rw [hxc]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2hdvd _) _
      have := Nat.dvd_iff_mod_eq_zero.mp h4xc
      omega
  have hrun_peak := hrun_eq (h v - 1) hones
  have hpeak_val : x (vShift hm v (h v - 1)) + c = 2 * 3 ^ (h v - 1) * u v := by
    have h4_eq : 2 ^ (h v - 1) * (x (vShift hm v (h v - 1)) + c) =
        2 ^ (h v - 1) * (2 * 3 ^ (h v - 1) * u v) := by
      calc 2 ^ (h v - 1) * (x (vShift hm v (h v - 1)) + c) = 3 ^ (h v - 1) * (x v + c) := hrun_peak
        _ = 3 ^ (h v - 1) * (2 ^ h v * u v) := by rw [hx_eq]
        _ = 2 ^ (h v - 1) * (2 * 3 ^ (h v - 1) * u v) := by
            have h2p : 2 ^ h v = 2 ^ (h v - 1) * 2 := by rw [← pow_succ, show h v - 1 + 1 = h v by omega]
            rw [h2p]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) h4_eq
  have hstep_pk := hstep (vShift hm v (h v - 1))
  have hnxt_pk : (⟨((vShift hm v (h v - 1)).1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = vShift hm v (h v) := by
    change vShift hm (vShift hm v (h v - 1)) 1 = vShift hm v (h v)
    rw [vShift_add, show h v - 1 + 1 = h v by omega]
  rw [hnxt_pk] at hstep_pk
  have h2_eq : 2 ^ a (vShift hm v (h v - 1)) * x (vShift hm v (h v)) = 2 ^ (d v + 1) * x (nextV v) := by
    calc 2 ^ a (vShift hm v (h v - 1)) * x (vShift hm v (h v))
        = 3 * (x (vShift hm v (h v - 1)) + c) - 2 * c := by omega
      _ = 3 * (2 * 3 ^ (h v - 1) * u v) - 2 * c := by rw [hpeak_val]
      _ = 2 * (3 ^ h v * u v - c) := by
          have h3p : 3 ^ h v = 3 * 3 ^ (h v - 1) := by rw [← pow_succ', show h v - 1 + 1 = h v by omega]
          have hmul3 : 3 * (2 * 3 ^ (h v - 1) * u v) = 2 * (3 ^ h v * u v) := by rw [h3p]; ring
          have h3ge : c ≤ 3 ^ h v * u v := by rw [← hnext_eq]; omega
          rw [hmul3]; omega
      _ = 2 * (2 ^ d v * x (nextV v)) := by rw [← hnext_eq]; omega
      _ = 2 ^ (d v + 1) * x (nextV v) := by rw [pow_succ']; ring
  have hcop1 : Nat.Coprime (2 ^ a (vShift hm v (h v - 1))) (x (nextV v)) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hxodd (nextV v))))
  have hcop2 : Nat.Coprime (2 ^ (d v + 1)) (x (vShift hm v (h v))) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hxodd (vShift hm v (h v)))))
  have hdvd1 : 2 ^ a (vShift hm v (h v - 1)) ∣ 2 ^ (d v + 1) :=
    hcop1.dvd_of_dvd_mul_right ⟨x (vShift hm v (h v)), h2_eq.symm⟩
  have hdvd2 : 2 ^ (d v + 1) ∣ 2 ^ a (vShift hm v (h v - 1)) :=
    hcop2.dvd_of_dvd_mul_right ⟨x (nextV v), h2_eq⟩
  have hpow_le1 : a (vShift hm v (h v - 1)) ≤ d v + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd1
  have hpow_le2 : d v + 1 ≤ a (vShift hm v (h v - 1)) :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd2
  have ha_eq : a (vShift hm v (h v - 1)) = d v + 1 := le_antisymm hpow_le1 hpow_le2
  rw [ha_eq] at h2_eq
  have hx_eq_next : x (vShift hm v (h v)) = x (nextV v) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) h2_eq
  exact ⟨hxinj hx_eq_next.symm, hones⟩

/-- **Single-Orbit Cyclic Transitivity of `nextV` on `cycleValleys` (`Track 50C`):**
On any scale-matched primitive affine cycle, the valley transition map `nextV` visits every valley
in a single periodic orbit of length `V.card`. -/
lemma valley_nextV_cyclic_transitive {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (_hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m))
      (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hv_spec : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧
      2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
      2 ^ d v * (x (nextV v) + c) = 3 ^ h v * u v + c * (2 ^ d v - 1)) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂ := by
  intro hm V v₁ hv₁ v₂ hv₂
  have hv_shift := valley_step_vShift_eq x a hp hv_spec
  have hreach_shift : ∀ s : ℕ, ∀ w ∈ V, vShift hm w s ∈ V → ∃ k : ℕ, (nextV^[k]) w = vShift hm w s := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro w hw hws
      by_cases hs0 : s = 0
      · subst hs0; exact ⟨0, by simp [vShift_zero]⟩
      · rcases hv_shift w hw with ⟨hnxt, hones⟩
        have hh1 : 1 ≤ h w := (hv_spec w hw).1
        have hlt_h : h w ≤ s := by
          by_contra hlt
          push Not at hlt
          have ha1 : a (vShift hm w (s - 1)) = 1 := hones (s - 1) (by omega)
          have hprev_mem : 2 ≤ a (vPrev hm (vShift hm w s)) := (Finset.mem_filter.mp hws).2
          have hpeq : vPrev hm (vShift hm w s) = vShift hm w (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega]
            rw [vPrev_vShift_succ]
          rw [hpeq, ha1] at hprev_mem
          omega
        have hnxt_mem : nextV w ∈ V := hbij.mapsTo hw
        have hshift_eq : vShift hm (nextV w) (s - h w) = vShift hm w s := by
          rw [hnxt, vShift_add, Nat.add_sub_cancel' hlt_h]
        have hmem' : vShift hm (nextV w) (s - h w) ∈ V := by rw [hshift_eq]; exact hws
        obtain ⟨k', hk'⟩ := ih (s - h w) (by omega) (nextV w) hnxt_mem hmem'
        refine ⟨k' + 1, ?_⟩
        rw [Function.iterate_succ_apply, hk', hshift_eq]
  rcases vShift_sub hm v₁ v₂ with ⟨s, _, hs⟩
  have hex : ∃ k : ℕ, (nextV^[k]) v₁ = v₂ := by
    obtain ⟨k, hk⟩ := hreach_shift s v₁ hv₁ (hs ▸ hv₂)
    exact ⟨k, hk.trans hs⟩
  let k_min := Nat.find hex
  have hk_min : (nextV^[k_min]) v₁ = v₂ := Nat.find_spec hex
  have hmem_iter : ∀ n : ℕ, (nextV^[n]) v₁ ∈ V := fun n => by
    induction n with
    | zero => exact hv₁
    | succ r ihr => rw [Function.iterate_succ_apply']; exact hbij.mapsTo ihr
  by_cases hlt : k_min < V.card
  · exact ⟨k_min, hlt, hk_min⟩
  · exfalso
    have hcard_lt : V.card < (Finset.range (V.card + 1)).card := by simp
    have hnot_inj : ¬ Set.InjOn (fun i => (nextV^[i]) v₁) (Finset.range (V.card + 1) : Set ℕ) := by
      intro hinj
      have himg : ((Finset.range (V.card + 1)).image fun i => (nextV^[i]) v₁) ⊆ V := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact hmem_iter i
      have := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj] at this
      omega
    unfold Set.InjOn at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i₁, hi₁, i₂, hi₂, heq, hne⟩
    have hlt_ord : ∃ a b : ℕ, a < b ∧ b ≤ V.card ∧ (nextV^[a]) v₁ = (nextV^[b]) v₁ := by
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact ⟨i₁, i₂, hlt', Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂), heq⟩
      · exact ⟨i₂, i₁, hgt', Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁), heq.symm⟩
    rcases hlt_ord with ⟨a₀, b₀, hab, _, heq₀⟩
    have hcancel : ∀ r : ℕ, ∀ u₁ u₂ : Fin m, u₁ ∈ V → u₂ ∈ V →
        (nextV^[r]) u₁ = (nextV^[r]) u₂ → u₁ = u₂ := by
      intro r
      induction r with
      | zero => intro u₁ u₂ _ _ h; simpa using h
      | succ r ih =>
          intro u₁ u₂ hu₁ hu₂ h
          have h1 : (nextV^[r]) (nextV u₁) = (nextV^[r]) (nextV u₂) := by
            simpa only [Function.iterate_succ_apply] using h
          exact hbij.injOn hu₁ hu₂ (ih _ _ (hbij.mapsTo hu₁) (hbij.mapsTo hu₂) h1)
    have heq_a0 : (nextV^[a₀]) v₁ = (nextV^[a₀]) ((nextV^[b₀ - a₀]) v₁) := by
      rw [heq₀, ← Function.iterate_add_apply, show a₀ + (b₀ - a₀) = b₀ by omega]
    have hper : (nextV^[b₀ - a₀]) v₁ = v₁ :=
      (hcancel a₀ v₁ ((nextV^[b₀ - a₀]) v₁) hv₁ (hmem_iter _) heq_a0).symm
    have hk_smaller : (nextV^[k_min - (b₀ - a₀)]) v₁ = v₂ := by
      calc (nextV^[k_min - (b₀ - a₀)]) v₁
          = (nextV^[k_min - (b₀ - a₀)]) ((nextV^[b₀ - a₀]) v₁) := by rw [hper]
        _ = (nextV^[k_min]) v₁ := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        _ = v₂ := hk_min
    have hlt_k : k_min - (b₀ - a₀) < k_min := by omega
    exact Nat.find_min hex hlt_k hk_smaller

/-- **Multi-Valley Necessity & Structural Summary on `c = 1` Primitive Cycles (`Track 50C`):**
There exists an explicit `M₀` such that every primitive `c = 1` scale-matched cycle (`∀ t, 1 < x t`)
with `M₀ ≤ m` (or `∀ t, X_inv ≤ x t`) has `2 ≤ V.card`, `v_min ∈ V`, `2 ≤ h v_min`,
`x v_min % 4 = 3`, and `x v_min ≤ C₉ * V.card * P ^ 9`. -/
lemma c1_multi_valley_threshold_and_structure :
    ∃ (M₀ X_inv : ℕ) (C₉ : ℝ), 4 ≤ M₀ ∧ 1 ≤ X_inv ∧ 0 < C₉ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) → (M₀ ≤ m ∨ ∀ t : Fin m, X_inv ≤ x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m, ∃ v_min ∈ V,
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
          (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂) ∧
          2 ≤ V.card ∧
          (∀ t : Fin m, x v_min ≤ x t) ∧
          2 ≤ h v_min ∧ x v_min % 4 = 3 ∧
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧
            2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v ∧
            2 ^ d v * (x (nextV v) + 1) = 3 ^ h v * u v + (2 ^ d v - 1)) ∧
          (x v_min : ℝ) ≤ C₉ * ((V.card : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9) := by
  obtain ⟨M₀, hM0⟩ := collatz_one_circuit_effective_finiteness_and_f2_contrast.1
  obtain ⟨X_inv, C₉, hX1, hC9_pos, _, hmono⟩ := c1_valley_monotonicity_iff_two_three_slope_and_wu_jump
  obtain ⟨_, _, hkap⟩ := primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit
  obtain ⟨C_wu, _, hCwu_pos, hwu⟩ := linear_form_two_log_kappa9_unconditional
  let Cmax : ℝ := max C₉ C_wu
  refine ⟨max M₀ 4, X_inv, Cmax, le_max_right _ _, hX1, lt_of_lt_of_le hC9_pos (le_max_left _ _),
    fun {m} x a hp hgt hcond => ?_⟩
  intro hm V
  rcases primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp hgt with
    ⟨h, d, u, nextV, hbij, _, _, hv_spec, _, _, _, _⟩
  have hcyc := valley_nextV_cyclic_transitive x a hp hgt hbij hv_spec
  have hdrift := ((affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a le_rfl
    (fun t => ⟨by have := hgt t; omega, (hp.2.2.2.2.2.1 t).1⟩)
    (fun t => hp.2.2.2.2.2.2 t)).2.1 hgt)
  have hne : V.Nonempty := by
    have : ∃ t : Fin m, 2 ≤ a t := by
      by_contra hnone; push Not at hnone
      have hm_lt_P := hdrift.2.2.1
      have hP_le : ∑ t : Fin m, a t ≤ m := calc
        ∑ t : Fin m, a t ≤ ∑ _t : Fin m, 1 := Finset.sum_le_sum fun t _ => by have := hnone t; omega
        _ = m := by simp
      omega
    rcases this with ⟨tp, htp⟩
    exact ⟨⟨(tp.1 + 1) % m, Nat.mod_lt _ hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hprev : ((tp.1 + 1) % m + m - 1) % m = tp.1 := by
        rw [show (tp.1 + 1) % m + m - 1 = (tp.1 + 1) % m + (m - 1) by omega, Nat.add_mod,
          Nat.mod_mod, ← Nat.add_mod, show tp.1 + 1 + (m - 1) = tp.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt tp.2]
      rw [show (⟨((tp.1 + 1) % m + m - 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = tp from Fin.ext hprev]
      exact htp⟩⟩
  rcases Finset.exists_min_image Finset.univ x (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) with
    ⟨v_min, _, hv_min_all⟩
  have hv_min_mem : v_min ∈ V := by
    dsimp only [V]
    rw [cycleValleys, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    let vp : Fin m := ⟨(v_min.1 + m - 1) % m, Nat.mod_lt _ hm⟩
    have hstep_vp := hp.2.2.2.2.2.2 vp
    have hnxt_vp : (⟨(vp.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = v_min := by
      apply Fin.ext; dsimp [vp]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show v_min.1 + m - 1 + 1 = v_min.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt v_min.2]
    rw [hnxt_vp] at hstep_vp
    by_contra hlt2
    change ¬ (2 ≤ a vp) at hlt2
    have ha1 : a vp = 1 := by have := (hp.2.2.2.2.2.1 vp).1; omega
    rw [ha1, pow_one] at hstep_vp
    have hle := hv_min_all vp (Finset.mem_univ vp)
    have hx_gt1 := hgt vp
    omega
  have h2V : 2 ≤ V.card := by
    have hV_ne1 : V.card ≠ 1 := by
      intro h1
      rcases hcond with hm_ge | hX_ge
      · have hmlt := hM0 m hm x a hp hgt h1
        have hleM := le_trans (le_max_left M₀ 4) hm_ge
        omega
      · obtain ⟨_, _, _, nextV', _, _, _, _, hne1, hne2, _, _⟩ := hmono x a hp hX_ge
        obtain ⟨v1, hv1⟩ := hne1
        obtain ⟨v2, hv2⟩ := hne2
        rw [Finset.mem_filter] at hv1 hv2
        obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp h1
        have he1 : v1 = c0 := Finset.mem_singleton.mp (hc0 ▸ hv1.1)
        have he2 : v2 = c0 := Finset.mem_singleton.mp (hc0 ▸ hv2.1)
        have hlt1 : x v1 < x (nextV' v1) := hv1.2
        have hlt2 : x (nextV' v2) < x v2 := hv2.2
        rw [he1] at hlt1; rw [he2] at hlt2
        omega
    have hV1 : 1 ≤ V.card := Finset.card_pos.mpr hne
    omega
  have hh_vmin : 2 ≤ h v_min := by
    rcases hv_spec v_min hv_min_mem with ⟨_, hd1, hu1, _, hx_eq, hnext_eq, _⟩
    have h2p_eq : 2 ^ (h v_min + d v_min) * x (nextV v_min) + 2 ^ h v_min = 3 ^ h v_min * (x v_min + 1) := by
      calc 2 ^ (h v_min + d v_min) * x (nextV v_min) + 2 ^ h v_min
          = 2 ^ h v_min * (2 ^ d v_min * x (nextV v_min) + 1) := by rw [pow_add]; ring
        _ = 2 ^ h v_min * (3 ^ h v_min * u v_min) := by rw [hnext_eq]
        _ = 3 ^ h v_min * (2 ^ h v_min * u v_min) := by ring
        _ = 3 ^ h v_min * (x v_min + 1) := by rw [hx_eq]
    by_contra hlt2
    have hhv1 : h v_min = 1 := by omega
    rw [hhv1, pow_one, pow_one] at h2p_eq
    have h4_ge : 4 ≤ 2 ^ (1 + d v_min) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have hx_gt1 := hgt v_min
    have hle_nx : x v_min ≤ x (nextV v_min) := hv_min_all _ (Finset.mem_univ _)
    have hmul4 : 4 * x v_min ≤ 2 ^ (1 + d v_min) * x (nextV v_min) := Nat.mul_le_mul h4_ge hle_nx
    omega
  have hx_mod4 : x v_min % 4 = 3 := by
    rcases hv_spec v_min hv_min_mem with ⟨_, _, _, _, hx_eq, _, _⟩
    have h4dvd : 4 ∣ 2 ^ h v_min := by
      rw [show h v_min = (h v_min - 2) + 2 by omega, pow_add]
      exact ⟨2 ^ (h v_min - 2), by norm_num; ring⟩
    have h4_sum : 4 ∣ x v_min + 1 := by rw [hx_eq]; exact dvd_mul_of_dvd_left h4dvd _
    omega
  have hkap_v := hkap x a (x v_min) hp hgt ⟨v_min, rfl⟩ fun t => hv_min_all t (Finset.mem_univ t)
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 0 < x v_min)
  have hxb : (x v_min : ℝ) ≤ Cmax * ((V.card : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9) := by
    set P := ∑ t : Fin m, a t
    have hmP : m ≤ P := hdrift.2.2.1.le
    have hP1 : 1 ≤ P := le_trans hm hmP
    have hδ_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ m < (2 : ℝ) ^ P := by exact_mod_cast hdrift.1
      have hln := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hln; linarith only [hln]
    have hwu_bd : 1 ≤ ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C_wu * (P : ℝ) ^ 9) := by
      have h := hwu P m hP1 hmP
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_pos hδ_pos] at h
      exact h
    have hsum_le : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ (V.card : ℝ) / (x v_min : ℝ) := by
      calc ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)
          ≤ ∑ _v ∈ V, (1 : ℝ) / (x v_min : ℝ) := Finset.sum_le_sum fun v _ =>
            div_le_div_of_nonneg_left zero_le_one hxmin_pos
              (by exact_mod_cast hv_min_all v (Finset.mem_univ v))
        _ = (V.card : ℝ) * ((1 : ℝ) / (x v_min : ℝ)) := by simp
        _ = (V.card : ℝ) / (x v_min : ℝ) := by ring
    have hδ_lt_V : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < (V.card : ℝ) / (x v_min : ℝ) :=
      lt_of_lt_of_le (by simpa only [Nat.cast_one] using hkap_v.2.2.2.1) hsum_le
    have h1_lt : 1 < ((V.card : ℝ) / (x v_min : ℝ)) * (C_wu * (P : ℝ) ^ 9) :=
      lt_of_le_of_lt hwu_bd (mul_lt_mul_of_pos_right hδ_lt_V (by positivity))
    have hmul_wu : (x v_min : ℝ) ≤ C_wu * ((V.card : ℝ) * (P : ℝ) ^ 9) := by
      have h2 := (lt_div_iff₀ hxmin_pos).mp (by
        calc (1 : ℝ) < ((V.card : ℝ) * (C_wu * (P : ℝ) ^ 9)) / (x v_min : ℝ) := by
              linarith only [h1_lt, show ((V.card : ℝ) / (x v_min : ℝ)) * (C_wu * (P : ℝ) ^ 9) =
                ((V.card : ℝ) * (C_wu * (P : ℝ) ^ 9)) / (x v_min : ℝ) by ring])
      linarith only [h2, show (V.card : ℝ) * (C_wu * (P : ℝ) ^ 9) = C_wu * ((V.card : ℝ) * (P : ℝ) ^ 9) by ring]
    exact hmul_wu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact ⟨h, d, u, nextV, v_min, hv_min_mem, hbij, hcyc, h2V, fun t => hv_min_all t (Finset.mem_univ t),
    hh_vmin, hx_mod4, fun v hv => by simpa only [Nat.one_mul] using hv_spec v hv, hxb⟩

end CollatzAnalytic.CyclicValleyTransitivityAndCarryProductBase

-- APAF Bioinformatics | CyclicValleyTransitivityAndCarryProductBase.lean | Approved | 2026-12-13
