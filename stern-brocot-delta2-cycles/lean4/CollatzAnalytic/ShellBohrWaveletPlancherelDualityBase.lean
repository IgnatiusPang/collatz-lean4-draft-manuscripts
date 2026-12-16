/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
import CollatzAnalytic.OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore

/-!
# `2`-Adic Shell-Wavelet-Plancherel Duality & Unit-Twist Shell Bijection Base (`#454` Part 1)

Proves the foundational term-by-term Fourier duality between `#448`'s `twoAdicFreqShell`
and `#449`'s `bohrWaveletImbalance` (`0` premises), odd-unit shell invariance for twisted block
densities `unitTwistPush γ g`, and exact shell cardinalities `|S_{M-1}| = 1` and `|S_0| = 2^{M-1}`.
-/

namespace CollatzAnalytic.ShellBohrWaveletPlancherelDualityBase

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore

/-- Shell `L^2` Plancherel energy `∑_{ξ ∈ twoAdicFreqShell M v} ‖zmodFT (2^M) f ξ‖^2`. -/
noncomputable def shellPlancherelEnergy (M : ℕ) (f : ZMod (2 ^ M) → ℝ) (v : ℕ) : ℝ :=
  ∑ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) f ξ‖ ^ 2

/-- Shell `L^4` Fourier norm `∑_{ξ ∈ twoAdicFreqShell M v} ‖zmodFT (2^M) f ξ‖^4`. -/
noncomputable def shellFourierL4 (M : ℕ) (f : ZMod (2 ^ M) → ℝ) (v : ℕ) : ℝ :=
  ∑ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) f ξ‖ ^ 4

/-- Subgroup `{ξ ∈ ZMod (2^M) | 2^(M - k) ∣ ξ.val}` dual to coarsening modulo `2^k`. -/
def coarseFreqSubgroup (M k : ℕ) : Finset (ZMod (2 ^ M)) :=
  Finset.univ.filter (fun ξ => 2 ^ (M - k) ∣ ξ.val)

/-- Coarse folding `f_k(y) = ∑_{x % 2^k = y} f(x)` from `ZMod (2^M)` down to `ZMod (2^k)`. -/
noncomputable def coarseFold (M k : ℕ) (f : ZMod (2 ^ M) → ℝ) (y : ZMod (2 ^ k)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ M) => x.val % 2 ^ k = y.val), f x

lemma padicValNat_two_iff_dvd_not_succ {n v : ℕ} (hn : 0 < n) :
    padicValNat 2 n = v ↔ (2 ^ v ∣ n ∧ ¬ 2 ^ (v + 1) ∣ n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : n ≠ 0 := hn.ne'
  rw [Nat.padicValNat_def]
  constructor
  · intro h
    subst h
    exact ⟨pow_multiplicity_dvd 2 n, fun hd => by
      have hm := (multiplicity_dvd_iff_le hne).mp hd
      omega⟩
  · rintro ⟨h1, h2⟩
    have hle : multiplicity 2 n ≥ v := (multiplicity_dvd_iff_le hne).mp h1
    have hlt : ¬ multiplicity 2 n ≥ v + 1 := fun hm => h2 ((multiplicity_dvd_iff_le hne).mpr hm)
    omega

private lemma coarseFreqSubgroup_sdiff_eq_shell {M m : ℕ} (hm : m < M) :
    coarseFreqSubgroup M m ⊆ coarseFreqSubgroup M (m + 1) ∧
    coarseFreqSubgroup M (m + 1) \ coarseFreqSubgroup M m = twoAdicFreqShell M (M - 1 - m) := by
  refine ⟨?_, ?_⟩
  · intro ξ hξ
    simp only [coarseFreqSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
    exact (pow_dvd_pow 2 (by omega : M - (m + 1) ≤ M - m)).trans hξ
  · ext ξ
    simp only [Finset.mem_sdiff, coarseFreqSubgroup, twoAdicFreqShell, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hm1 : M - (m + 1) = M - 1 - m := by omega
    have hsucc : M - m = (M - 1 - m) + 1 := by omega
    rw [hm1, hsucc]
    constructor
    · rintro ⟨hd1, hnd2⟩
      have hne0 : ξ ≠ 0 := by
        intro h0; subst h0
        simp only [ZMod.val_zero, dvd_zero] at hnd2
        exact hnd2 trivial
      have hpos : 0 < ξ.val := by
        by_contra h0
        have hz : ξ.val = 0 := by omega
        exact hne0 (ZMod.val_injective (2 ^ M) (by simpa using hz))
      exact ⟨hne0, (padicValNat_two_iff_dvd_not_succ hpos).mpr ⟨hd1, hnd2⟩⟩
    · rintro ⟨hne0, hv⟩
      have hpos : 0 < ξ.val := by
        by_contra h0
        have hz : ξ.val = 0 := by omega
        exact hne0 (ZMod.val_injective (2 ^ M) (by simpa using hz))
      exact (padicValNat_two_iff_dvd_not_succ hpos).mp hv

private lemma stdChar_two_pow_coarse {M k : ℕ} (hkM : k ≤ M)
    (η : ZMod (2 ^ k)) (x : ZMod (2 ^ M)) :
    stdChar (2 ^ M) (((2 ^ (M - k) * η.val : ℕ) : ZMod (2 ^ M)) * x) =
      stdChar (2 ^ k) (η * (x.val : ZMod (2 ^ k))) := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  unfold stdChar
  have hvalL : (((2 ^ (M - k) * η.val : ℕ) : ZMod (2 ^ M)) * x).val =
      2 ^ (M - k) * ((η.val * x.val) % 2 ^ k) := by
    let xv := x.val
    have hx_eq : x = (xv : ZMod (2 ^ M)) := (ZMod.natCast_zmod_val x).symm
    have hmul_val : (((2 ^ (M - k) * η.val : ℕ) : ZMod (2 ^ M)) * x).val =
        (2 ^ (M - k) * (η.val * xv)) % 2 ^ M := by
      conv_lhs => rhs; rw [hx_eq]
      rw [← Nat.cast_mul, ZMod.val_natCast, mul_assoc]
    have hM_eq : 2 ^ M = 2 ^ (M - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hnat : (2 ^ (M - k) * (η.val * xv)) % 2 ^ M =
        2 ^ (M - k) * ((η.val * xv) % 2 ^ k) := by
      rw [hM_eq, Nat.mul_mod_mul_left]
    exact hmul_val.trans hnat
  have hvalR : (η * (x.val : ZMod (2 ^ k))).val = (η.val * x.val) % 2 ^ k := by
    conv_lhs => rw [← ZMod.natCast_zmod_val η, ← Nat.cast_mul, ZMod.val_natCast]
  rw [hvalL, hvalR]
  have hpowC : (2 : ℂ) ^ M = (2 : ℂ) ^ (M - k) * (2 : ℂ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hne1 : (2 : ℂ) ^ (M - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  congr 1
  push_cast
  rw [hpowC]
  field_simp [hne1, hne2]

private lemma zmodFT_coarse_eval {M k : ℕ} (hkM : k ≤ M)
    (f : ZMod (2 ^ M) → ℝ) (η : ZMod (2 ^ k)) :
    zmodFT (2 ^ M) f ((2 ^ (M - k) * η.val : ℕ) : ZMod (2 ^ M)) =
      zmodFT (2 ^ k) (coarseFold M k f) η := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  unfold zmodFT coarseFold
  have hstd : ∀ x : ZMod (2 ^ M),
      (f x : ℂ) * stdChar (2 ^ M) (((2 ^ (M - k) * η.val : ℕ) : ZMod (2 ^ M)) * x) =
        (f x : ℂ) * stdChar (2 ^ k) (η * (x.val : ZMod (2 ^ k))) := fun x => by
    rw [stdChar_two_pow_coarse hkM η x]
  simp_rw [hstd]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod (2 ^ M) => (x.val : ZMod (2 ^ k)))
    (t := (Finset.univ : Finset (ZMod (2 ^ k)))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hfilt : Finset.univ.filter (fun x : ZMod (2 ^ M) => (x.val : ZMod (2 ^ k)) = y) =
      Finset.univ.filter (fun x : ZMod (2 ^ M) => x.val % 2 ^ k = y.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; have hv := congr_arg ZMod.val hx; rwa [ZMod.val_natCast] at hv
    · intro hx; apply ZMod.val_injective; rwa [ZMod.val_natCast]
  rw [hfilt, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : (x.val : ZMod (2 ^ k)) = y := by
    rw [← hfilt] at hx; exact (Finset.mem_filter.mp hx).2
  rw [hx']

private lemma coarseFreqSubgroup_parseval {M k : ℕ} (hkM : k ≤ M)
    (f : ZMod (2 ^ M) → ℝ) :
    (1 / (2 : ℝ) ^ M) * ∑ ξ ∈ coarseFreqSubgroup M k, ‖zmodFT (2 ^ M) f ξ‖ ^ 2 =
      (1 / (2 : ℝ) ^ (M - k)) * ∑ y : ZMod (2 ^ k), coarseFold M k f y ^ 2 := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hbij :
      ∑ ξ ∈ coarseFreqSubgroup M k, ‖zmodFT (2 ^ M) f ξ‖ ^ 2 =
        ∑ η : ZMod (2 ^ k), ‖zmodFT (2 ^ k) (coarseFold M k f) η‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun η _ => ((2 ^ (M - k) * η.val : ℕ) : ZMod (2 ^ M)))
      ?_ ?_ ?_ (fun η _ => by rw [zmodFT_coarse_eval hkM])
    · intro η _
      simp only [coarseFreqSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 2 ^ (M - k) * η.val < 2 ^ M := by
        calc 2 ^ (M - k) * η.val < 2 ^ (M - k) * 2 ^ k :=
              Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η) (by positivity)
          _ = 2 ^ M := by rw [← pow_add]; congr 1; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right _ _
    · intro η₁ _ η₂ _ heq
      have hlt1 : 2 ^ (M - k) * η₁.val < 2 ^ M := by
        calc 2 ^ (M - k) * η₁.val < 2 ^ (M - k) * 2 ^ k :=
              Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η₁) (by positivity)
          _ = 2 ^ M := by rw [← pow_add]; congr 1; omega
      have hlt2 : 2 ^ (M - k) * η₂.val < 2 ^ M := by
        calc 2 ^ (M - k) * η₂.val < 2 ^ (M - k) * 2 ^ k :=
              Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η₂) (by positivity)
          _ = 2 ^ M := by rw [← pow_add]; congr 1; omega
      have hv := congr_arg ZMod.val heq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
      have hveq : η₁.val = η₂.val := Nat.eq_of_mul_eq_mul_left (by positivity) hv
      exact ZMod.val_injective (2 ^ k) hveq
    · intro ξ hξ
      have hdiv : 2 ^ (M - k) ∣ ξ.val := (Finset.mem_filter.mp hξ).2
      rcases hdiv with ⟨q, hq⟩
      have hpow_eq : 2 ^ (M - k) * 2 ^ k = 2 ^ M := by rw [← pow_add]; congr 1; omega
      have hq_lt : q < 2 ^ k := by
        have hlt : 2 ^ (M - k) * q < 2 ^ (M - k) * 2 ^ k := by
          calc 2 ^ (M - k) * q = ξ.val := hq.symm
            _ < 2 ^ M := ZMod.val_lt ξ
            _ = 2 ^ (M - k) * 2 ^ k := hpow_eq.symm
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨(q : ZMod (2 ^ k)), Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective
      have hq_val : (q : ZMod (2 ^ k)).val = q := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      rw [ZMod.val_natCast, hq_val, ← hq, Nat.mod_eq_of_lt (ZMod.val_lt ξ)]
  have hpk := parseval_zmodFT (2 ^ k) (Nat.one_le_pow k 2 (by decide)) (coarseFold M k f)
  rw [hbij, hpk]
  have hpowR : ((2 : ℝ) ^ M) = (2 : ℝ) ^ (M - k) * ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ M = 2 ^ (M - k) * 2 ^ k by rw [← pow_add]; congr 1; omega)
  have hne1 : (2 : ℝ) ^ (M - k) ≠ 0 := by positivity
  have hne2 : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [hpowR]
  field_simp [hne1, hne2]

private lemma coarseFold_bohrCellCount {K M k : ℕ} (hkM : k ≤ M)
    (U : Finset (Fin K → Bool)) (y : ZMod (2 ^ k)) :
    coarseFold M k (fun x : ZMod (2 ^ M) => bohrCellCount K U M x.val) y =
      bohrCellCount K U k y.val := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  unfold coarseFold bohrCellCount
  have h2k_dvd : 2 ^ k ∣ 2 ^ M := pow_dvd_pow 2 hkM
  have hmod_map : ∀ u ∈ U,
      ((wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)).val % 2 ^ k = y.val ↔
        wordShortcutOut K (extendWord K u) % 2 ^ k = y.val) := fun u _ => by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2k_dvd]
  have hfib :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ M) => x.val % 2 ^ k = y.val),
          ({u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ M = x.val}.card : ℝ) =
        ((Finset.univ.filter (fun x : ZMod (2 ^ M) => x.val % 2 ^ k = y.val)).biUnion
          (fun x => {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ M = x.val})).card := by
    norm_cast
    symm
    refine Finset.card_biUnion (fun x₁ _ x₂ _ hne => ?_)
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter] at hu1 hu2
    exact hne (ZMod.val_injective (2 ^ M) (hu1.2.symm.trans hu2.2))
  rw [hfib]
  congr 2
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxmod, huU, hux⟩
    exact ⟨huU, (hmod_map u huU).mp (by simpa [ZMod.val_natCast, hux] using hxmod)⟩
  · rintro ⟨huU, humod⟩
    let x : ZMod (2 ^ M) := (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M))
    have hux : wordShortcutOut K (extendWord K u) % 2 ^ M = x.val := by
      dsimp [x]; rw [ZMod.val_natCast]
    exact ⟨x, (hmod_map u huU).mpr humod, huU, hux⟩

private lemma bohr_zmod_sum_eq_range_sum {K k : ℕ} (U : Finset (Fin K → Bool)) :
    ∑ y : ZMod (2 ^ k), bohrCellCount K U k y.val ^ 2 =
      ∑ r ∈ Finset.range (2 ^ k), bohrCellCount K U k r ^ 2 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  refine Finset.sum_bij (fun y _ => y.val) (fun y _ => Finset.mem_range.mpr (ZMod.val_lt y))
    (fun y₁ _ y₂ _ h => ZMod.val_injective (2 ^ k) h)
    (fun r hr => ⟨(r : ZMod (2 ^ k)), Finset.mem_univ _, by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩)
    (fun _ _ => rfl)

/-- **Exact Shell-Wavelet-Plancherel Duality & Odd-Unit Shell Bijection (`0` Premises):**
1. For all `1 ≤ M`, `m < M`, `K`, and `U`:
   `(1 / 2^M) * shellPlancherelEnergy M (fun x => bohrCellCount K U M x.val) (M - 1 - m) =
      bohrWaveletImbalance K U m / 2^{M - m}`.
2. For all `1 ≤ M`, `γ : (ZMod (2^M))ˣ`, and `v < M`, `ξ ↦ γ * ξ` maps `twoAdicFreqShell M v`
   bijectively onto itself, preserving `shellPlancherelEnergy` and `shellFourierL4` of `unitTwistPush γ g`. -/
theorem shell_plancherel_eq_bohrWaveletImbalance_and_unit_bijection :
    (∀ (M m K : ℕ) (U : Finset (Fin K → Bool)), 1 ≤ M → m < M →
      (1 / (2 : ℝ) ^ M) *
          shellPlancherelEnergy M (fun x : ZMod (2 ^ M) => bohrCellCount K U M x.val) (M - 1 - m) =
        bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m)) ∧
    (∀ (M : ℕ) (hM : 1 ≤ M) (γ : (ZMod (2 ^ M))ˣ) (v : ℕ), v < M →
      (∀ ξ ∈ twoAdicFreqShell M v, (γ : ZMod (2 ^ M)) * ξ ∈ twoAdicFreqShell M v) ∧
      (∀ g : ZMod (2 ^ M) → ℝ,
        shellPlancherelEnergy M (unitTwistPush γ g) v = shellPlancherelEnergy M g v ∧
        shellFourierL4 M (unitTwistPush γ g) v = shellFourierL4 M g v)) := by
  refine ⟨?_, ?_⟩
  · intro M m K U hM hm
    let f : ZMod (2 ^ M) → ℝ := fun x => bohrCellCount K U M x.val
    obtain ⟨hsub, hsdiff⟩ := coarseFreqSubgroup_sdiff_eq_shell hm
    have hsplit :
        ∑ ξ ∈ twoAdicFreqShell M (M - 1 - m), ‖zmodFT (2 ^ M) f ξ‖ ^ 2 =
          (∑ ξ ∈ coarseFreqSubgroup M (m + 1), ‖zmodFT (2 ^ M) f ξ‖ ^ 2) -
            ∑ ξ ∈ coarseFreqSubgroup M m, ‖zmodFT (2 ^ M) f ξ‖ ^ 2 := by
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    have hp1 := coarseFreqSubgroup_parseval (by omega : m + 1 ≤ M) f
    have hp0 := coarseFreqSubgroup_parseval (by omega : m ≤ M) f
    have hc1 : ∀ y : ZMod (2 ^ (m + 1)), coarseFold M (m + 1) f y = bohrCellCount K U (m + 1) y.val :=
      fun y => coarseFold_bohrCellCount (by omega) U y
    have hc0 : ∀ y : ZMod (2 ^ m), coarseFold M m f y = bohrCellCount K U m y.val :=
      fun y => coarseFold_bohrCellCount (by omega) U y
    have hs1 : ∑ y : ZMod (2 ^ (m + 1)), coarseFold M (m + 1) f y ^ 2 =
        ∑ q ∈ Finset.range (2 ^ (m + 1)), bohrCellCount K U (m + 1) q ^ 2 := by
      simp_rw [hc1]; exact bohr_zmod_sum_eq_range_sum U
    have hs0 : ∑ y : ZMod (2 ^ m), coarseFold M m f y ^ 2 =
        ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2 := by
      simp_rw [hc0]; exact bohr_zmod_sum_eq_range_sum U
    have hsplit_pair :
        ∑ q ∈ Finset.range (2 ^ (m + 1)), bohrCellCount K U (m + 1) q ^ 2 =
          ∑ r ∈ Finset.range (2 ^ m),
            (bohrCellCount K U (m + 1) r ^ 2 + bohrCellCount K U (m + 1) (r + 2 ^ m) ^ 2) := by
      rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ]; ring, Finset.sum_range_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_comm (2 ^ m) r]
    have hpar : ∀ r ∈ Finset.range (2 ^ m),
        bohrCellCount K U m r = bohrCellCount K U (m + 1) r + bohrCellCount K U (m + 1) (r + 2 ^ m) := by
      intro r hr
      have hr_lt : r < 2 ^ m := Finset.mem_range.mp hr
      unfold bohrCellCount
      norm_cast
      have hU_eq :
          {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ m = r} =
            {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r} ∪
            {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r + 2 ^ m} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_union]
        set v := wordShortcutOut K (extendWord K u)
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
        have hmod_step : v % 2 ^ m = (v % 2 ^ (m + 1)) % 2 ^ m := by
          rw [Nat.mod_mod_of_dvd _ ⟨2, hpow⟩]
        have hmod_lt : v % 2 ^ (m + 1) < 2 ^ m + 2 ^ m := by
          calc v % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt v (by positivity)
            _ = 2 ^ m + 2 ^ m := by rw [hpow]; ring
        constructor
        · rintro ⟨hu, hmod⟩
          rw [hmod_step] at hmod
          by_cases hlt : v % 2 ^ (m + 1) < 2 ^ m
          · left; refine ⟨hu, ?_⟩
            rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
          · right; refine ⟨hu, ?_⟩
            have heq : (v % 2 ^ (m + 1) - 2 ^ m) % 2 ^ m = r := by
              have hsub : v % 2 ^ (m + 1) = (v % 2 ^ (m + 1) - 2 ^ m) + 2 ^ m := by omega
              conv_lhs at hmod => rw [hsub, Nat.add_mod_right]
              exact hmod
            rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rintro (⟨hu, h1⟩ | ⟨hu, h2⟩)
          · exact ⟨hu, by rw [hmod_step, h1, Nat.mod_eq_of_lt hr_lt]⟩
          · exact ⟨hu, by rw [hmod_step, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]⟩
      have hdisj : Disjoint
          {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r}
          {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r + 2 ^ m} := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter] at hu1 hu2
        have h2p : 0 < 2 ^ m := by positivity
        omega
      rw [hU_eq, Finset.card_union_of_disjoint hdisj]
    have hpol :
        2 * ∑ q ∈ Finset.range (2 ^ (m + 1)), bohrCellCount K U (m + 1) q ^ 2 -
            ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2 =
          bohrWaveletImbalance K U m := by
      rw [hsplit_pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
      unfold bohrWaveletImbalance
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hpar r hr]; ring
    have hpow : (2 : ℝ) ^ (M - m) = 2 * (2 : ℝ) ^ (M - (m + 1)) := by
      rw [show M - m = (M - (m + 1)) + 1 by omega, pow_succ']
    have hden : (2 : ℝ) ^ (M - (m + 1)) ≠ 0 := by positivity
    calc (1 / (2 : ℝ) ^ M) * shellPlancherelEnergy M f (M - 1 - m)
        = (1 / (2 : ℝ) ^ M) * ∑ ξ ∈ coarseFreqSubgroup M (m + 1), ‖zmodFT (2 ^ M) f ξ‖ ^ 2 -
            (1 / (2 : ℝ) ^ M) * ∑ ξ ∈ coarseFreqSubgroup M m, ‖zmodFT (2 ^ M) f ξ‖ ^ 2 := by
          unfold shellPlancherelEnergy; rw [hsplit]; ring
      _ = (1 / (2 : ℝ) ^ (M - (m + 1))) *
              ∑ q ∈ Finset.range (2 ^ (m + 1)), bohrCellCount K U (m + 1) q ^ 2 -
            (1 / (2 : ℝ) ^ (M - m)) *
              ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2 := by
          rw [hp1, hp0, hs1, hs0]
      _ = (2 * ∑ q ∈ Finset.range (2 ^ (m + 1)), bohrCellCount K U (m + 1) q ^ 2 -
              ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2) /
            (2 * (2 : ℝ) ^ (M - (m + 1))) := by
          rw [hpow]; field_simp [hden]
      _ = bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m) := by rw [hpol, hpow]
  · intro M hM γ v hv
    have : NeZero (2 ^ M) := ⟨by positivity⟩
    have hunit_odd : ∀ u : (ZMod (2 ^ M))ˣ, (u : ZMod (2 ^ M)).val % 2 = 1 := fun u => by
      have hmul : (u : ZMod (2 ^ M)) * ((u⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) = 1 := by simp
      have hv1 := congr_arg ZMod.val hmul
      conv_lhs at hv1 =>
        rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ M)),
            ← ZMod.natCast_zmod_val ((u⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)),
            ← Nat.cast_mul, ZMod.val_natCast]
      have h1M : 1 < 2 ^ M := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
      haveI : Fact (1 < 2 ^ M) := ⟨h1M⟩
      have hval1 : (1 : ZMod (2 ^ M)).val = 1 := ZMod.val_one (2 ^ M)
      rw [hval1] at hv1
      have hdvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      have hmod2 := Nat.mod_mod_of_dvd (((u : ZMod (2 ^ M)).val *
        ((u⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)).val)) hdvd
      rw [hv1] at hmod2
      rw [Nat.mul_mod] at hmod2
      rcases Nat.mod_two_eq_zero_or_one (u : ZMod (2 ^ M)).val with h0 | h1
      · simp [h0] at hmod2
      · exact h1
    have hmap : ∀ u : (ZMod (2 ^ M))ˣ, ∀ ξ ∈ twoAdicFreqShell M v,
        (u : ZMod (2 ^ M)) * ξ ∈ twoAdicFreqShell M v := by
      intro u ξ hξ
      simp only [twoAdicFreqShell, Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
      rcases hξ with ⟨hne, hval⟩
      have hne' : (u : ZMod (2 ^ M)) * ξ ≠ 0 := by
        intro h0
        have h0' := congr_arg (fun z => ((u⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * z) h0
        simp only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h0'
        exact hne h0'
      have hpos : 0 < ξ.val := by
        by_contra h0
        have hz : ξ.val = 0 := by omega
        exact hne (ZMod.val_injective (2 ^ M) (by simpa using hz))
      have hpos' : 0 < ((u : ZMod (2 ^ M)) * ξ).val := by
        by_contra h0
        have hz : ((u : ZMod (2 ^ M)) * ξ).val = 0 := by omega
        exact hne' (ZMod.val_injective (2 ^ M) (by simpa using hz))
      obtain ⟨hdv, hndv⟩ := (padicValNat_two_iff_dvd_not_succ hpos).mp hval
      have hmul_val : ((u : ZMod (2 ^ M)) * ξ).val =
          ((u : ZMod (2 ^ M)).val * ξ.val) % 2 ^ M := by
        conv_lhs =>
          rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ M)), ← ZMod.natCast_zmod_val ξ,
              ← Nat.cast_mul, ZMod.val_natCast]
      have hdvd_v : 2 ^ v ∣ ((u : ZMod (2 ^ M)) * ξ).val := by
        rw [hmul_val]
        exact (Nat.dvd_mod_iff (pow_dvd_pow 2 hv.le)).mpr (dvd_mul_of_dvd_right hdv _)
      have hndvd_v1 : ¬ 2 ^ (v + 1) ∣ ((u : ZMod (2 ^ M)) * ξ).val := by
        intro hbad
        rw [hmul_val] at hbad
        have hprod : 2 ^ (v + 1) ∣ (u : ZMod (2 ^ M)).val * ξ.val :=
          (Nat.dvd_mod_iff (pow_dvd_pow 2 (by omega : v + 1 ≤ M))).mp hbad
        have hcop : Nat.Coprime (2 ^ (v + 1)) (u : ZMod (2 ^ M)).val :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by have := hunit_odd u; omega)
            |>.pow_left (v + 1)
        exact hndv (hcop.dvd_of_dvd_mul_left hprod)
      exact ⟨hne', (padicValNat_two_iff_dvd_not_succ hpos').mpr ⟨hdvd_v, hndvd_v1⟩⟩
    refine ⟨hmap γ, fun g => ?_⟩
    have hbij : ∀ (F : ZMod (2 ^ M) → ℝ),
        ∑ ξ ∈ twoAdicFreqShell M v, F ((γ : ZMod (2 ^ M)) * ξ) =
          ∑ η ∈ twoAdicFreqShell M v, F η := by
      intro F
      refine Finset.sum_bij (fun ξ _ => (γ : ZMod (2 ^ M)) * ξ)
        (fun ξ hξ => hmap γ ξ hξ)
        (fun ξ₁ _ ξ₂ _ h => by
          have h' := congr_arg (fun z => ((γ⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * z) h
          simpa [← mul_assoc] using h')
        (fun η hη => ⟨((γ⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * η, hmap γ⁻¹ η hη, by
          simp [← mul_assoc]⟩)
        (fun _ _ => rfl)
    refine ⟨?_, ?_⟩
    · unfold shellPlancherelEnergy
      have hrw : ∀ ξ : ZMod (2 ^ M),
          ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2 =
            ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 2 := fun ξ => by
        rw [(zmodFT_unitTwistPush γ g ξ).2]
      simp_rw [hrw]
      exact hbij (fun η => ‖zmodFT (2 ^ M) g η‖ ^ 2)
    · unfold shellFourierL4
      have hrw : ∀ ξ : ZMod (2 ^ M),
          ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 4 =
            ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 4 := fun ξ => by
        rw [(zmodFT_unitTwistPush γ g ξ).2]
      simp_rw [hrw]
      exact hbij (fun η => ‖zmodFT (2 ^ M) g η‖ ^ 4)

/-- Exact cardinalities `|twoAdicFreqShell M (M - 1)| = 1` and `|twoAdicFreqShell M 0| = 2^{M - 1}`. -/
theorem twoAdicFreqShell_top_and_bottom_card (M : ℕ) (hM : 1 ≤ M) :
    (twoAdicFreqShell M (M - 1)).card = 1 ∧ (twoAdicFreqShell M 0).card = 2 ^ (M - 1) := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  refine ⟨?_, ?_⟩
  · have heq : twoAdicFreqShell M (M - 1) = {((2 ^ (M - 1) : ℕ) : ZMod (2 ^ M))} := by
      ext ξ
      simp only [twoAdicFreqShell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, hv⟩
        have hpos : 0 < ξ.val := by
          by_contra h0
          exact hne (ZMod.val_injective (2 ^ M) (by simpa using (by omega : ξ.val = 0)))
        obtain ⟨hdv, _⟩ := (padicValNat_two_iff_dvd_not_succ hpos).mp hv
        rcases hdv with ⟨q, hq⟩
        have hlt := ZMod.val_lt ξ
        have hpow : 2 ^ M = 2 ^ (M - 1) * 2 := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
        rw [hq, hpow] at hlt
        have hq1 : q = 1 := by
          have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
          have hq0 : 0 < q := by
            by_contra hz
            have : q = 0 := by omega
            subst this; omega
          omega
        subst hq1
        apply ZMod.val_injective
        have hlt1 : 2 ^ (M - 1) < 2 ^ M := Nat.pow_lt_pow_right (by decide) (by omega)
        rw [hq, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
      · intro hξ; subst hξ
        have hlt1 : 2 ^ (M - 1) < 2 ^ M := Nat.pow_lt_pow_right (by decide) (by omega)
        have hval : ((2 ^ (M - 1) : ℕ) : ZMod (2 ^ M)).val = 2 ^ (M - 1) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
        have hpos : 0 < 2 ^ (M - 1) := by positivity
        refine ⟨fun hz => by have := congr_arg ZMod.val hz; rw [hval, ZMod.val_zero] at this; omega, ?_⟩
        rw [hval]
        exact (padicValNat_two_iff_dvd_not_succ hpos).mpr ⟨dvd_rfl, fun hd => by
          have hle := Nat.le_of_dvd hpos hd
          have h2_1 : 2 ^ ((M - 1) + 1) ≤ 2 ^ (M - 1) := hle
          rw [pow_succ] at h2_1
          omega⟩
    rw [heq, Finset.card_singleton]
  · have heq : twoAdicFreqShell M 0 =
        (Finset.range (2 ^ (M - 1))).image (fun j => ((2 * j + 1 : ℕ) : ZMod (2 ^ M))) := by
      ext ξ
      simp only [twoAdicFreqShell, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hne, hv⟩
        have hpos : 0 < ξ.val := by
          by_contra h0
          exact hne (ZMod.val_injective (2 ^ M) (by simpa using (by omega : ξ.val = 0)))
        obtain ⟨_, hnd2⟩ := (padicValNat_two_iff_dvd_not_succ hpos).mp hv
        have hodd : ξ.val % 2 = 1 := by
          have hnd : ¬ 2 ∣ ξ.val := by simpa [pow_one] using hnd2
          omega
        have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
        have hlt : ξ.val < 2 * 2 ^ (M - 1) := lt_of_lt_of_eq (ZMod.val_lt ξ) hpow
        refine ⟨ξ.val / 2, by omega, ?_⟩
        apply ZMod.val_injective
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · rintro ⟨j, hj, rfl⟩
        have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
        have hlt : 2 * j + 1 < 2 ^ M := by omega
        have hval : ((2 * j + 1 : ℕ) : ZMod (2 ^ M)).val = 2 * j + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨fun hz => by have := congr_arg ZMod.val hz; rw [hval, ZMod.val_zero] at this; omega, ?_⟩
        rw [hval]
        exact (padicValNat_two_iff_dvd_not_succ (by omega)).mpr
          ⟨by simp, fun hd => by rw [pow_one] at hd; omega⟩
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_range]
    · intro j₁ hj₁ j₂ hj₂ hij
      have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      have h1 : 2 * j₁ + 1 < 2 ^ M := by
        rw [hpow]; have := Finset.mem_coe.mp hj₁; rw [Finset.mem_range] at this; omega
      have h2 : 2 * j₂ + 1 < 2 ^ M := by
        rw [hpow]; have := Finset.mem_coe.mp hj₂; rw [Finset.mem_range] at this; omega
      have hv := congr_arg ZMod.val hij
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
      omega

end CollatzAnalytic.ShellBohrWaveletPlancherelDualityBase

-- APAF Bioinformatics | ShellBohrWaveletPlancherelDualityBase.lean | Approved | 2026-12-16
