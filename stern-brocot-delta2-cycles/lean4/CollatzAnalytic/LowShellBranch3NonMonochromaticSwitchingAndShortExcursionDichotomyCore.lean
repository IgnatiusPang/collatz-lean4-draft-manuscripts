/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore

/-!
# Branch-3 Non-Monochromatic Switching & Short/Long Excursion Dichotomy (`Track 78D`, `#524`)

Lifts `#520`'s monochromatic forced exit (`r ≤ 1 + Nat.log 2 X₀ / L_*`) and `#516`'s large-valley
fibre cap (`(|S| - 1) * max(2^L, 3^K) < X₀`) to arbitrary non-monochromatic excursion sequences inside
a dyadic shell `[X₀, 2 * X₀)`:

1. **Non-Monochromatic Excursion Switching Floor (`0` Premises):**
   `non_monochromatic_excursion_switching_floor`: if every contiguous monochromatic run of affine
   types has length `≤ R_max` (`1 ≤ R_max`), then any sequence of `E_shell` excursions incurs at
   least `N_switch` type switches with `E_shell ≤ (N_switch + 1) * R_max`.
2. **Short-Excursion Constant-Ratio Band Cap (`0` Premises):**
   `short_excursion_peak_band_cap`: every step `j < L₀` along a short excursion (`x < 2 * X₀`)
   remains inside `[0, 2 ^ (L₀ + 1) * X₀)`.
3. **Principal Declaration `#524` (`branch3_short_excursion_band_or_distinct_type_dichotomy`):**
   For any length threshold `L₀ ≥ 1`, either at least `E_shell / 2` excursions are short (`L_e < L₀`,
   trapped in the constant-ratio band `< 2 ^ (L₀ + 1) * X₀`), OR the set of distinct long affine
   return types `T_long` obeys `E_shell ≤ 2 * T_long.card * (1 + X₀ / 2 ^ L₀)`.
-/

namespace CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore
open CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore

/-! ## 1. Non-Monochromatic Excursion Switching Floor (`0` Premises) -/

/-- Strong-induction bound: if every contiguous constant-type run in `[0, E_shell)` has length
`≤ R_max` (`1 ≤ R_max`), then `E_shell ≤ (N_switch + 1) * R_max`. -/
theorem non_monochromatic_excursion_switching_floor :
    ∀ (E_shell R_max : ℕ) (typ : ℕ → ℕ × ℕ × ℕ), 1 ≤ R_max →
      (∀ j r : ℕ, j + r ≤ E_shell → (∀ t < r, typ (j + t) = typ j) → r ≤ R_max) →
      let switches := (Finset.range (E_shell - 1)).filter (fun i => typ i ≠ typ (i + 1))
      E_shell ≤ (switches.card + 1) * R_max := by
  intro E_shell
  induction E_shell using Nat.strong_induction_on with
  | ind n ih =>
    intro R_max typ hR hrun switches
    by_cases hsw_empty : switches = ∅
    · have hall_eq : ∀ t < n, typ t = typ 0 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ k ihk =>
            have hk_lt : k < n - 1 := by omega
            have hnot : ¬ (typ k ≠ typ (k + 1)) := by
              intro hne
              have hmem : k ∈ switches :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hne⟩
              rw [hsw_empty] at hmem
              exact Finset.notMem_empty k hmem
            rw [← not_not.mp hnot]
            exact ihk (by omega)
      have hn_le : n ≤ R_max := hrun 0 n (by omega) fun t ht => by
        simpa using hall_eq t ht
      rw [hsw_empty, Finset.card_empty, zero_add, one_mul]
      exact hn_le
    · have hsw_ne : switches.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsw_empty
      let i₀ := switches.min' hsw_ne
      have hi0_mem : i₀ ∈ switches := Finset.min'_mem switches hsw_ne
      have hi0_lt : i₀ < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1
      have hpref_eq : ∀ t < i₀ + 1, typ t = typ 0 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ k ihk =>
            have hk_lt_i0 : k < i₀ := by omega
            have hnot_mem : k ∉ switches := fun hmem =>
              not_lt_of_ge (Finset.min'_le switches k hmem) hk_lt_i0
            have hnot : ¬ (typ k ≠ typ (k + 1)) := fun hne =>
              hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
            rw [← not_not.mp hnot]
            exact ihk (by omega)
      have hpref_le : i₀ + 1 ≤ R_max :=
        hrun 0 (i₀ + 1) (by omega) fun t ht => by simpa using hpref_eq t ht
      let m := n - (i₀ + 1)
      have hm_lt : m < n := by omega
      let typ' : ℕ → ℕ × ℕ × ℕ := fun t => typ (i₀ + 1 + t)
      have hrun' : ∀ j r : ℕ, j + r ≤ m → (∀ t < r, typ' (j + t) = typ' j) → r ≤ R_max := by
        intro j r hjr hall
        refine hrun (i₀ + 1 + j) r (by omega) fun t ht => ?_
        simpa [typ', add_assoc] using hall t ht
      have hih := ih m hm_lt R_max typ' hR hrun'
      let switches' := (Finset.range (m - 1)).filter (fun i => typ' i ≠ typ' (i + 1))
      have hmaps_shift : switches'.image (fun i => i₀ + 1 + i) ⊆ switches.erase i₀ := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        have hif := Finset.mem_filter.mp hi
        have hi_lt : i < m - 1 := Finset.mem_range.mp hif.1
        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_range.mpr (by omega)
        · simpa [typ', add_assoc] using hif.2
      have hcard_sw : switches'.card + 1 ≤ switches.card := by
        have h1 : switches'.card ≤ (switches.erase i₀).card := by
          calc switches'.card = (switches'.image (fun i => i₀ + 1 + i)).card :=
                (Finset.card_image_of_injective switches' fun a b hab => by omega).symm
            _ ≤ (switches.erase i₀).card := Finset.card_le_card hmaps_shift
        rw [Finset.card_erase_of_mem hi0_mem] at h1
        have hpos : 1 ≤ switches.card := hsw_ne.card_pos
        omega
      have hm_le : m ≤ (switches'.card + 1) * R_max := hih
      calc n = (i₀ + 1) + m := by omega
        _ ≤ R_max + (switches'.card + 1) * R_max := Nat.add_le_add hpref_le hm_le
        _ = (switches'.card + 2) * R_max := by ring
        _ ≤ (switches.card + 1) * R_max := Nat.mul_le_mul_right R_max (by omega)

/-! ## 2. Short-Excursion Constant-Band Cap & Branch-3 Dichotomy (`0` Premises, `#524`) -/

private lemma shortcutStep_le_two_mul (y : ℕ) : shortcutStep y ≤ 2 * y := by
  unfold shortcutStep
  split_ifs <;> omega

/-- Every short excursion (`j < L₀`) starting below `2 * X₀` stays strictly below `2 ^ (L₀ + 1) * X₀`. -/
theorem short_excursion_peak_band_cap {x X₀ L₀ j : ℕ} (hx : x < 2 * X₀) (hj : j < L₀) :
    iterShortcut j x < 2 ^ (L₀ + 1) * X₀ := by
  have hpow : ∀ k z : ℕ, iterShortcut k z ≤ 2 ^ k * z := by
    intro k
    induction k with
    | zero => intro z; simp [iterShortcut]
    | succ k ih =>
        intro z
        have h1 := ih (shortcutStep z)
        have h2 := shortcutStep_le_two_mul z
        change iterShortcut k (shortcutStep z) ≤ 2 ^ (k + 1) * z
        calc iterShortcut k (shortcutStep z) ≤ 2 ^ k * shortcutStep z := h1
          _ ≤ 2 ^ k * (2 * z) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ (k + 1) * z := by rw [pow_succ]; ring
  have h1 : iterShortcut j x ≤ 2 ^ j * x := hpow j x
  have h2j_lt : 2 ^ j ≤ 2 ^ (L₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2L : 2 ^ (L₀ - 1) * (2 * X₀) = 2 ^ L₀ * X₀ := by
    have hL1 : 1 ≤ L₀ := by omega
    calc 2 ^ (L₀ - 1) * (2 * X₀) = (2 ^ (L₀ - 1) * 2) * X₀ := by ring
      _ = 2 ^ ((L₀ - 1) + 1) * X₀ := by rw [← pow_succ]
      _ = 2 ^ L₀ * X₀ := by rw [Nat.sub_add_cancel hL1]
  have hposX : 0 < X₀ := by omega
  have h2L_lt : 2 ^ L₀ * X₀ < 2 ^ (L₀ + 1) * X₀ := by
    have hpow_lt : 2 ^ L₀ < 2 ^ (L₀ + 1) := by
      rw [pow_succ]; have : 0 < 2 ^ L₀ := pow_pos (by decide) L₀; omega
    exact Nat.mul_lt_mul_of_pos_right hpow_lt hposX
  calc iterShortcut j x ≤ 2 ^ j * x := h1
    _ < 2 ^ j * (2 * X₀) := Nat.mul_lt_mul_of_pos_left hx (pow_pos (by decide) j)
    _ ≤ 2 ^ (L₀ - 1) * (2 * X₀) := Nat.mul_le_mul_right _ h2j_lt
    _ = 2 ^ L₀ * X₀ := h2L
    _ < 2 ^ (L₀ + 1) * X₀ := h2L_lt

/-- **Principal Declaration `#524` (`Track 78D`: Branch-3 Switching & Short/Long Dichotomy):**
1. Non-monochromatic excursion switching floor `E_shell ≤ (N_switch + 1) * R_max`.
2. Short-excursion constant-band cap `iterShortcut j x < 2 ^ (L₀ + 1) * X₀`.
3. For any length cutoff `L₀ ≥ 1` inside `[X₀, 2 * X₀)` where distinct long excursions (`L_e ≥ L₀`)
   sharing an affine return type `(L_*, K_*, C)` enter distinct points of `[X₀, 2 * X₀)` obeying
   `2 ^ L_* * f(x) = 3 ^ K_* * x + C`, either at least `E_shell / 2` excursions are short (`< L₀`,
   staying below `2 ^ (L₀ + 1) * X₀`), OR `E_shell ≤ 2 * T_long.card * (1 + X₀ / 2 ^ L₀)`. -/
theorem branch3_short_excursion_band_or_distinct_type_dichotomy :
    (∀ (E_shell R_max : ℕ) (typ : ℕ → ℕ × ℕ × ℕ), 1 ≤ R_max →
      (∀ j r : ℕ, j + r ≤ E_shell → (∀ t < r, typ (j + t) = typ j) → r ≤ R_max) →
      let switches := (Finset.range (E_shell - 1)).filter (fun i => typ i ≠ typ (i + 1))
      E_shell ≤ (switches.card + 1) * R_max) ∧
    (∀ {x X₀ L₀ j : ℕ}, x < 2 * X₀ → j < L₀ → iterShortcut j x < 2 ^ (L₀ + 1) * X₀) ∧
    (∀ {E_shell X₀ L₀ : ℕ}, 1 ≤ X₀ → 1 ≤ L₀ →
      ∀ (L K C x_start : Fin E_shell → ℕ),
      (∀ e, X₀ ≤ x_start e ∧ x_start e < 2 * X₀) →
      (∀ t : ℕ × ℕ × ℕ,
        let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
        Set.InjOn x_start (S_t : Set (Fin E_shell)) ∧
        ∃ f : ℕ → ℕ, (∀ e ∈ S_t, X₀ ≤ f (x_start e) ∧ f (x_start e) < 2 * X₀) ∧
          (∀ e ∈ S_t, 2 ^ t.1 * f (x_start e) = 3 ^ t.2.1 * x_start e + t.2.2)) →
      let E_short := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L e < L₀)
      let E_long := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L₀ ≤ L e)
      let T_long := E_long.image (fun e => (L e, K e, C e))
      (E_shell ≤ 2 * E_short.card ∧
        ∀ e ∈ E_short, ∀ j < L e, iterShortcut j (x_start e) < 2 ^ (L₀ + 1) * X₀) ∨
      E_shell ≤ 2 * T_long.card * (1 + X₀ / 2 ^ L₀)) := by
  refine ⟨non_monochromatic_excursion_switching_floor, fun hx hj => short_excursion_peak_band_cap hx hj, ?_⟩
  intro E_shell X₀ L₀ hX₀ hL₀ L K C x_start hx_bd hfib E_short E_long T_long
  have hpart : (Finset.univ : Finset (Fin E_shell)) = E_short ∪ E_long := by
    ext e; simp only [Finset.mem_univ, Finset.mem_union, E_short, E_long, Finset.mem_filter, true_and]
    exact ⟨fun _ => Nat.lt_or_ge (L e) L₀, fun _ => trivial⟩
  have hsum_card : E_shell ≤ E_short.card + E_long.card := by
    calc E_shell = (Finset.univ : Finset (Fin E_shell)).card := by simp
      _ = (E_short ∪ E_long).card := by rw [hpart]
      _ ≤ E_short.card + E_long.card := Finset.card_union_le E_short E_long
  by_cases hshort : E_shell ≤ 2 * E_short.card
  · left
    refine ⟨hshort, fun e he j hj => ?_⟩
    have heL : L e < L₀ := (Finset.mem_filter.mp he).2
    exact short_excursion_peak_band_cap (hx_bd e).2 (hj.trans heL)
  · right
    have hlong : E_shell ≤ 2 * E_long.card := by omega
    have hcov_long : E_long ⊆ T_long.biUnion (fun t =>
        (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)) := by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨(L e, K e, C e),
        Finset.mem_image.mpr ⟨e, he, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hfib_cap : ∀ t ∈ T_long,
        ((Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)).card ≤
          1 + X₀ / 2 ^ L₀ := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨e₀, he0, hte0⟩
      have hL_t : L₀ ≤ t.1 := by
        have h1 : L₀ ≤ L e₀ := (Finset.mem_filter.mp he0).2
        have h2 : L e₀ = t.1 := congrArg Prod.fst hte0
        omega
      let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
      obtain ⟨hinj, f, hf_bd, hf_step⟩ := hfib t
      let F_t := S_t.image x_start
      have hcard_eq : S_t.card = F_t.card := (Finset.card_image_of_injOn hinj).symm
      have hFb : ∀ x ∈ F_t, X₀ ≤ x ∧ x < 2 * X₀ := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact hx_bd e
      have hfFb : ∀ x ∈ F_t, X₀ ≤ f x ∧ f x < 2 * X₀ := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hf_bd e he
      have hfF_step : ∀ x ∈ F_t, 2 ^ t.1 * f x = 3 ^ t.2.1 * x + t.2.2 := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hf_step e he
      have hcap516 := monochromatic_large_valley_max_lattice_fibre_cap hX₀ F_t hFb f hfFb hfF_step
      have h2_le : 2 ^ L₀ ≤ max (2 ^ t.1) (3 ^ t.2.1) :=
        (Nat.pow_le_pow_right (by decide) hL_t).trans (le_max_left _ _)
      have hmul_le : (S_t.card - 1) * 2 ^ L₀ < X₀ := by
        calc (S_t.card - 1) * 2 ^ L₀ = (F_t.card - 1) * 2 ^ L₀ := by rw [hcard_eq]
          _ ≤ (F_t.card - 1) * max (2 ^ t.1) (3 ^ t.2.1) := Nat.mul_le_mul_left _ h2_le
          _ < X₀ := hcap516
      have h2pos : 0 < 2 ^ L₀ := pow_pos (by decide) L₀
      change S_t.card ≤ 1 + X₀ / 2 ^ L₀
      by_cases hS0 : S_t.card = 0
      · rw [hS0]; exact Nat.zero_le _
      · have hdiv : S_t.card - 1 ≤ X₀ / 2 ^ L₀ := (Nat.le_div_iff_mul_le h2pos).mpr hmul_le.le
        omega
    have hE_long_le : E_long.card ≤ T_long.card * (1 + X₀ / 2 ^ L₀) := by
      calc E_long.card ≤ (T_long.biUnion (fun t =>
            (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t))).card :=
            Finset.card_le_card hcov_long
        _ ≤ ∑ t ∈ T_long, ((Finset.univ : Finset (Fin E_shell)).filter
              (fun e => (L e, K e, C e) = t)).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ T_long, (1 + X₀ / 2 ^ L₀) := Finset.sum_le_sum hfib_cap
        _ = T_long.card * (1 + X₀ / 2 ^ L₀) := by rw [Finset.sum_const, smul_eq_mul]
    calc E_shell ≤ 2 * E_long.card := hlong
      _ ≤ 2 * (T_long.card * (1 + X₀ / 2 ^ L₀)) := Nat.mul_le_mul_left 2 hE_long_le
      _ = 2 * T_long.card * (1 + X₀ / 2 ^ L₀) := by ring

end CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore

-- APAF Bioinformatics | LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore.lean | Approved | 2026-12-17
