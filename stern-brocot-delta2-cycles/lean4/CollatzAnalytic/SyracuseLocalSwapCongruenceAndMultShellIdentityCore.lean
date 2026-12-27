/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Multiplicity-Shell Identity, `v_0` Step Law & `SB #691` Principal Bundle (`SB #691` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib + `SB #691` Base, zero legacy
`#613`/`#614`/`#689` hub imports) core module completing `SB #691`:
1. Exact random-residue shell mean (`mean_shell_count_eq`), exact `H_M(u)` multiplicity-shell
   factorisation (`shell_density_factorisation`), tilted free-energy bound
   (`tilted_free_energy_le_zero_and_eq_iff`), and exact `α_binom(p)` / `α_KP(p)` bridge
   (`sStar_eq_iff_alpha_kp`).
2. Universal non-Wieferich `v_0` entry-band step law (`v0_nonwieferich_first_step_dead_and_ge_two_ord`)
   and certified `p = 3, 5` reconvergence and `v_0` contrast witnesses.
3. Principal declaration `syracuse_local_swap_congruence_and_mult_shell_identity_core`.
-/

namespace CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase

/-! ## 3. Exact Multiplicity-Shell Mean, Tilted Free Energy & `γ_binom` Bridge -/

/-- Positive-integer compositions of `S` into `M` parts (`1 ≤ v k`, `∑ v k = S`). -/
def posWordComp (M S : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M => Finset.Icc 1 S).filter fun v => ∑ k, v k = S

private lemma mem_posWordComp_iff {M S : ℕ} {v : Fin M → ℕ} :
    v ∈ posWordComp M S ↔ (∀ k : Fin M, 1 ≤ v k) ∧ ∑ k : Fin M, v k = S := by
  simp only [posWordComp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hb, hs⟩ => ⟨fun k => (hb k).1, hs⟩, fun ⟨h1, hs⟩ => ⟨fun k => ⟨h1 k, ?_⟩, hs⟩⟩
  have hle : v k ≤ ∑ t : Fin M, v t :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega

/-- Exact stars-and-bars cardinality `(posWordComp M S).card = Nat.choose (S - 1) (M - 1)`. -/
theorem posWordComp_card {M S : ℕ} (hM : 1 ≤ M) (hMS : M ≤ S) :
    (posWordComp M S).card = Nat.choose (S - 1) (M - 1) := by
  induction S generalizing M with
  | zero => omega
  | succ S ih =>
      by_cases hM1 : M = 1
      · subst hM1
        have heq : posWordComp 1 (S + 1) = {fun _ => S + 1} := by
          ext v; simp only [mem_posWordComp_iff, Finset.mem_singleton, Fin.sum_univ_one]
          exact ⟨fun ⟨_, hs⟩ => funext fun i => by simpa [Fin.eq_zero i] using hs,
            fun h => by subst h; exact ⟨fun _ => by omega, rfl⟩⟩
        rw [heq, Finset.card_singleton]; simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ M)
        have hM_eq : M = m + 2 := by omega
        subst hM_eq
        have hstep : posWordComp (m + 2) (S + 1) =
            (posWordComp (m + 1) S).image (Fin.cons 1) ∪
            (posWordComp (m + 2) S).image (fun w => Function.update w 0 (w 0 + 1)) := by
          ext v; simp only [Finset.mem_union, Finset.mem_image, mem_posWordComp_iff]
          constructor
          · rintro ⟨h1, hs⟩
            have hsum : v 0 + ∑ i : Fin (m + 1), v i.succ = S + 1 := by rwa [Fin.sum_univ_succ] at hs
            by_cases hv0 : v 0 = 1
            · left
              refine ⟨Fin.tail v, ⟨fun i => h1 i.succ, by
                simpa [Fin.tail] using (show ∑ i : Fin (m + 1), v i.succ = S by omega)⟩,
                funext fun j => by cases j using Fin.cases with
                  | zero => simp [hv0] | succ i => simp [Fin.tail]⟩
            · right
              have hv0_ge : 2 ≤ v 0 := by have := h1 0; omega
              refine ⟨Function.update v 0 (v 0 - 1), ⟨fun i => by
                by_cases hi : i = 0
                · subst hi; simp; omega
                · simp [Function.update_of_ne hi, h1 i], ?_⟩, funext fun j => by
                by_cases hj : j = 0
                · subst hj; simp; omega
                · simp [Function.update_of_ne hj]⟩
              rw [Fin.sum_univ_succ]; simp only [Function.update_self]
              have htail : ∑ i : Fin (m + 1), Function.update v 0 (v 0 - 1) i.succ =
                  ∑ i : Fin (m + 1), v i.succ :=
                Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
              rw [htail]; omega
          · rintro (⟨w, ⟨hw1, hws⟩, rfl⟩ | ⟨w, ⟨hw1, hws⟩, rfl⟩)
            · exact ⟨fun i => by cases i using Fin.cases with | zero => simp | succ j => simp [hw1 j],
                by rw [Fin.sum_univ_succ]; simp [hws]; omega⟩
            · refine ⟨fun i => by
                by_cases hi : i = 0
                · subst hi; simp
                · simp [Function.update_of_ne hi, hw1 i], ?_⟩
              rw [Fin.sum_univ_succ]; simp only [Function.update_self]
              have htail : ∑ i : Fin (m + 1), Function.update w 0 (w 0 + 1) i.succ =
                  ∑ i : Fin (m + 1), w i.succ :=
                Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
              rw [htail]; rw [Fin.sum_univ_succ] at hws; omega
        have hdisj : Disjoint ((posWordComp (m + 1) S).image (Fin.cons 1))
            ((posWordComp (m + 2) S).image (fun w => Function.update w 0 (w 0 + 1))) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨w₂, hw₂, heq⟩
          have h0 := congrFun heq 0; simp only [Fin.cons_zero, Function.update_self] at h0
          have hw₂0 := (mem_posWordComp_iff.mp hw₂).1 0; omega
        have hinj1 : Set.InjOn (Fin.cons (α := fun _ => ℕ) 1) (posWordComp (m + 1) S : Set (Fin (m + 1) → ℕ)) :=
          fun _ _ _ _ heq => funext fun i => by simpa using congrFun heq i.succ
        have hinj2 : Set.InjOn (fun w : Fin (m + 2) → ℕ => Function.update w 0 (w 0 + 1))
            (posWordComp (m + 2) S : Set _) := fun _ _ _ _ heq => funext fun i => by
          by_cases hi : i = 0
          · subst hi; have h0 := congrFun heq 0; simp only [Function.update_self] at h0; omega
          · simpa [Function.update_of_ne hi] using congrFun heq i
        rw [hstep, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
        have h1 : (posWordComp (m + 1) S).card = Nat.choose (S - 1) m := by
          simpa using ih (M := m + 1) (by omega) (by omega)
        have h2 : (posWordComp (m + 2) S).card = Nat.choose (S - 1) (m + 1) := by
          by_cases hlt : S < m + 2
          · have hem : posWordComp (m + 2) S = ∅ := by
              ext v; simp only [mem_posWordComp_iff, Finset.notMem_empty, iff_false]
              rintro ⟨hv1, hvs⟩
              have hge : m + 2 ≤ ∑ k : Fin (m + 2), v k :=
                calc m + 2 = ∑ _k : Fin (m + 2), 1 := by simp
                  _ ≤ ∑ k : Fin (m + 2), v k := Finset.sum_le_sum fun k _ => hv1 k
              omega
            rw [hem, Finset.card_empty]; exact (Nat.choose_eq_zero_of_lt (by omega)).symm
          · simpa using ih (M := m + 2) (by omega) (by omega)
        rw [h1, h2, show m + 2 - 1 = m + 1 by omega, show S + 1 - 1 = (S - 1) + 1 by omega]
        exact (Nat.choose_succ_succ (S - 1) m).symm

/-- Shell multiplicity `N_M(u, S)` counting positive `S`-sum words mapping to `u ∈ ZMod (p^M)`. -/
def shellCount (p M S : ℕ) (u : ZMod (p ^ M)) : ℕ :=
  ((posWordComp M S).filter fun v => syrResidueMod p M v = u).card

/-- Unit group `(ℤ / p^M ℤ)ˣ` as a `Finset` in `ZMod (p ^ M)`. -/
def unitsModPPow (p M : ℕ) [NeZero (p ^ M)] : Finset (ZMod (p ^ M)) :=
  Finset.univ.filter fun u => IsUnit u

lemma syrResidueMod_isUnit {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (v : Fin M → ℕ) : IsUnit (syrResidueMod p M v) := by
  have hlast_eq : (backSyrConst p v : ZMod p) = (2 : ZMod p) ^ (tailSum v ⟨0, by omega⟩) := by
    unfold backSyrConst; push_cast
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hne
      have hk0 : k.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [zero_pow hk0]
    · simp
  have hcop_const : Nat.Coprime (backSyrConst p v) (p ^ M) := by
    refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm.pow_right M
    have h0 : (backSyrConst p v : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    rw [hlast_eq] at h0
    have : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) = 0 := eq_zero_of_pow_eq_zero h0
    have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd2; have := hp.two_le; omega
  have hu_c : IsUnit (backSyrConst p v : ZMod (p ^ M)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop_const
  have hcop2 : Nat.Coprime 2 (p ^ M) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega).pow_right M
  have hu_inv : IsUnit (((2 : ZMod (p ^ M)) ^ (wordSum v))⁻¹) := by
    have h2u : IsUnit ((2 : ZMod (p ^ M)) ^ (wordSum v)) :=
      ((ZMod.isUnit_iff_coprime 2 (p ^ M)).mpr hcop2).pow (wordSum v)
    exact isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ M)) ^ (wordSum v), ZMod.inv_mul_of_unit _ h2u⟩
  exact hu_c.mul hu_inv

/-- **Exact random-residue shell mean:** `E_u[N_M(u, S)] = choose (S - 1) (M - 1) / ((p - 1) p^{M - 1})`. -/
theorem mean_shell_count_eq {p M S : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hM : 1 ≤ M) (hMS : M ≤ S) :
    (∑ u ∈ unitsModPPow p M, (shellCount p M S u : ℝ)) / ((unitsModPPow p M).card : ℝ) =
      (Nat.choose (S - 1) (M - 1) : ℝ) / (((p - 1) * p ^ (M - 1) : ℕ) : ℝ) := by
  have hsum_nat : ∑ u ∈ unitsModPPow p M, shellCount p M S u = Nat.choose (S - 1) (M - 1) := by
    unfold shellCount
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_eq_self.mpr fun v _ => by
        unfold unitsModPPow
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, syrResidueMod_isUnit hp hp_odd hM v⟩]
    exact posWordComp_card hM hMS
  have hcard : (unitsModPPow p M).card = (p - 1) * p ^ (M - 1) := by
    have hbi : (unitsModPPow p M).card = Nat.totient (p ^ M) := by
      unfold unitsModPPow
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        have hu' : IsUnit u := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt u), ?_⟩
        exact ((ZMod.isUnit_iff_coprime u.val (p ^ M)).mp (by simpa using hu')).symm
      · intro u₁ _ u₂ _ h; exact ZMod.val_injective (p ^ M) h
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hlt, hcop⟩
        refine ⟨(k : ZMod (p ^ M)), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime k (p ^ M)).mpr hcop.symm⟩, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)
    rw [hbi, Nat.totient_prime_pow hp (by omega : 0 < M), mul_comm]
  rw [← Nat.cast_sum, hsum_nat, hcard]

/-- Exact algebraic shell-density factorisation relating `H_M(u)` to `mult_M(u; α)`. -/
theorem shell_density_factorisation {p M S₀ J : ℕ} {α : ℝ} (hp : p.Prime) (hM : 1 ≤ M)
    (u : ZMod (p ^ M)) :
    (((p - 1) * p ^ (M - 1) : ℕ) : ℝ) *
        ∑ j ∈ Finset.range J, (shellCount p M (S₀ + j) u : ℝ) *
          ((1 - (2 : ℝ) ^ (-α)) ^ M * (2 : ℝ) ^ (-α * ((S₀ + j : ℕ) - (M : ℝ)))) =
      (((p : ℝ) - 1) / (p : ℝ)) * ((p : ℝ) * ((2 : ℝ) ^ α - 1)) ^ M * (2 : ℝ) ^ (-α * (S₀ : ℝ)) *
        ∑ j ∈ Finset.range J, (shellCount p M (S₀ + j) u : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ)) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hphi : (((p - 1) * p ^ (M - 1) : ℕ) : ℝ) = (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ M := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_pow,
      show (p : ℝ) ^ M = (p : ℝ) * (p : ℝ) ^ (M - 1) by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']]
    field_simp [hp_ne]
  have h1q : 1 - (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α) := by
    rw [sub_mul, ← Real.rpow_add h2_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hphi, mul_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpowM : ((2 : ℝ) ^ (-α)) ^ M = (2 : ℝ) ^ (-α * (M : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) M, ← Real.rpow_mul h2_pos.le]
  have hterm : (2 : ℝ) ^ (-α * (M : ℝ)) * (2 : ℝ) ^ (-α * ((S₀ + j : ℕ) - (M : ℝ))) =
      (2 : ℝ) ^ (-α * (S₀ : ℝ)) * (2 : ℝ) ^ (-α * (j : ℝ)) := by
    rw [← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos]
    congr 1; push_cast; ring
  rw [h1q, mul_pow, hpowM]
  calc (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ M *
          ((shellCount p M (S₀ + j) u : ℝ) *
            (((2 : ℝ) ^ α - 1) ^ M * (2 : ℝ) ^ (-α * (M : ℝ)) *
              (2 : ℝ) ^ (-α * ((S₀ + j : ℕ) - (M : ℝ)))))
      = (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ M * ((2 : ℝ) ^ α - 1) ^ M *
          (shellCount p M (S₀ + j) u : ℝ) *
          ((2 : ℝ) ^ (-α * (M : ℝ)) * (2 : ℝ) ^ (-α * ((S₀ + j : ℕ) - (M : ℝ)))) := by ring
    _ = (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ M * ((2 : ℝ) ^ α - 1) ^ M *
          (shellCount p M (S₀ + j) u : ℝ) *
          ((2 : ℝ) ^ (-α * (S₀ : ℝ)) * (2 : ℝ) ^ (-α * (j : ℝ))) := by rw [hterm]
    _ = _ := by ring

/-- Binary-entropy covering function `h_bin(s) = s log s - (s - 1) log (s - 1)`. -/
def binomEnt (s : ℝ) : ℝ := s * Real.log s - (s - 1) * Real.log (s - 1)

/-- Tilted shell free energy `T(s, α) = h_bin(s) - α s log 2 + log (2^α - 1)`. -/
def tiltedFreeEnergy (s α : ℝ) : ℝ :=
  binomEnt s - α * s * Real.log 2 + Real.log ((2 : ℝ) ^ α - 1)

/-- Tilted saddle point `s_*(α) = 2^α / (2^α - 1)`. -/
def sStar (α : ℝ) : ℝ := (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)

/-- **Tilted shell free-energy inequality:** for all `s > 1` and `α > 0`, `T(s, α) ≤ 0`, with
unique maximum `0` at `s = sStar α = 2^α / (2^α - 1)`. -/
theorem tilted_free_energy_le_zero_and_eq_iff {s α : ℝ} (hs : 1 < s) (hα : 0 < α) :
    tiltedFreeEnergy s α ≤ 0 ∧ (tiltedFreeEnergy s α = 0 ↔ s = sStar α) := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have h2α_gt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2α1_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr h2α_gt
  have h2α_pos : 0 < (2 : ℝ) ^ α := by linarith
  let p₁ : ℝ := 1 / s
  let p₂ : ℝ := (s - 1) / s
  let q₁ : ℝ := ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α
  let q₂ : ℝ := 1 / (2 : ℝ) ^ α
  have hp₁ : 0 < p₁ := div_pos one_pos hs_pos
  have hp₂ : 0 < p₂ := div_pos hs1_pos hs_pos
  have hq₁ : 0 < q₁ := div_pos h2α1_pos h2α_pos
  have hq₂ : 0 < q₂ := div_pos one_pos h2α_pos
  have hT_eq : tiltedFreeEnergy s α =
      s * (p₁ * Real.log (q₁ / p₁) + p₂ * Real.log (q₂ / p₂)) := by
    have hlog2α : Real.log ((2 : ℝ) ^ α) = α * Real.log 2 := Real.log_rpow (by norm_num) α
    rw [Real.log_div hq₁.ne' hp₁.ne', Real.log_div hq₂.ne' hp₂.ne']
    dsimp [p₁, p₂, q₁, q₂, tiltedFreeEnergy, binomEnt]
    rw [Real.log_div h2α1_pos.ne' h2α_pos.ne', Real.log_div one_pos.ne' hs_pos.ne',
      Real.log_div one_pos.ne' h2α_pos.ne', Real.log_div hs1_pos.ne' hs_pos.ne',
      Real.log_one, hlog2α]
    field_simp [hs_pos.ne']
    ring
  have h1 : Real.log (q₁ / p₁) ≤ q₁ / p₁ - 1 := Real.log_le_sub_one_of_pos (div_pos hq₁ hp₁)
  have h2 : Real.log (q₂ / p₂) ≤ q₂ / p₂ - 1 := Real.log_le_sub_one_of_pos (div_pos hq₂ hp₂)
  have hsum_zero : p₁ * (q₁ / p₁ - 1) + p₂ * (q₂ / p₂ - 1) = 0 := by
    dsimp [p₁, p₂, q₁, q₂]; field_simp [hs_pos.ne', h2α_pos.ne']; ring
  have hle : tiltedFreeEnergy s α ≤ 0 := by
    rw [hT_eq]
    refine mul_nonpos_of_nonneg_of_nonpos hs_pos.le ?_
    nlinarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [hT_eq, mul_eq_zero] at heq
    have hsum_eq : p₁ * Real.log (q₁ / p₁) + p₂ * Real.log (q₂ / p₂) = 0 :=
      heq.resolve_left hs_pos.ne'
    have hlog1_eq : Real.log (q₁ / p₁) = q₁ / p₁ - 1 := by nlinarith
    have hq1_eq : q₁ / p₁ = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (div_pos hq₁ hp₁) hne]
    have hqp : q₁ = p₁ := by rwa [div_eq_one_iff_eq hp₁.ne'] at hq1_eq
    dsimp [p₁, q₁, sStar] at hqp ⊢
    field_simp [hs_pos.ne', h2α_pos.ne', h2α1_pos.ne'] at hqp ⊢
    linarith
  · intro hs_eq
    subst hs_eq
    have hq1p1 : q₁ / p₁ = 1 := by
      dsimp [p₁, q₁, sStar]; field_simp [h2α_pos.ne', h2α1_pos.ne']
    have hq2p2 : q₂ / p₂ = 1 := by
      dsimp [p₂, q₂, sStar]; field_simp [h2α_pos.ne', h2α1_pos.ne']; ring
    rw [hT_eq, hq1p1, hq2p2, Real.log_one]; ring

/-- **Exact `α_binom(p)` / `α_KP(p)` bridge:** `s_*(α) = γ ↔ α = log(γ / (γ - 1)) / log 2`,
with `T(γ, α) = 0` at `α_0` and `T(γ, α) < 0` for all `α > α_0` whenever `binomEnt γ = log p`. -/
theorem sStar_eq_iff_alpha_kp {p : ℕ} {γ α : ℝ} (hγ : 1 < γ) (hα : 0 < α)
    (hroot : binomEnt γ = Real.log (p : ℝ)) :
    (sStar α = γ ↔ α = Real.log (γ / (γ - 1)) / Real.log 2) ∧
    (α = Real.log (γ / (γ - 1)) / Real.log 2 →
      Real.log (p : ℝ) - α * γ * Real.log 2 + Real.log ((2 : ℝ) ^ α - 1) = 0) ∧
    (Real.log (γ / (γ - 1)) / Real.log 2 < α → tiltedFreeEnergy γ α < 0) := by
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hiff : sStar α = γ ↔ α = Real.log (γ / (γ - 1)) / Real.log 2 := by
    have h2α_gt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    have h2α1_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr h2α_gt
    have heq_pow : sStar α = γ ↔ (2 : ℝ) ^ α = γ / (γ - 1) := by
      unfold sStar; field_simp [h2α1_pos.ne', hγ1_pos.ne']
      constructor <;> intro h <;> linarith
    rw [heq_pow]
    constructor
    · intro hp
      have hl := congrArg Real.log hp
      rw [Real.log_rpow (by norm_num)] at hl
      rw [eq_div_iff hlog2_pos.ne']; linarith
    · intro ha
      have hl : α * Real.log 2 = Real.log (γ / (γ - 1)) := by
        rw [ha]; field_simp [hlog2_pos.ne']
      have he := congrArg Real.exp hl
      rw [Real.exp_log (div_pos hγ_pos hγ1_pos), ← Real.log_rpow (by norm_num),
        Real.exp_log (Real.rpow_pos_of_pos (by norm_num) α)] at he
      exact he
  refine ⟨hiff, fun ha => ?_, fun hgt => ?_⟩
  · have hss : sStar α = γ := hiff.mpr ha
    have h0 := (tilted_free_energy_le_zero_and_eq_iff hγ hα).2.mpr hss.symm
    unfold tiltedFreeEnergy at h0
    rwa [hroot] at h0
  · have ⟨hle, heq_iff⟩ := tilted_free_energy_le_zero_and_eq_iff hγ hα
    refine lt_of_le_of_ne hle fun heq => ?_
    have hα_eq := hiff.mp (heq_iff.mp heq).symm
    linarith

/-! ## 4. Universal `v_0` Entry-Band Step Identity & Certified `p = 3, 5` Witnesses -/

/-- **Universal non-Wieferich `v_0` entry-band step law:** if `2^o * u ≡ 1 (mod p^2)` where
`o = orderOf (2 : ZMod p)`, then `v_0 = o` lands on `0 (mod p)` (dead), and every `v_0 ≥ 1`
giving a valid `p`-coprime continuation satisfies `o ∣ v_0 ∧ 2 * o ≤ v_0`. -/
theorem v0_nonwieferich_first_step_dead_and_ge_two_ord {p : ℕ} (hp : p.Prime) (_hp_odd : p % 2 = 1)
    {u : ℤ} (hu : (2 : ℤ) ^ (orderOf (2 : ZMod p)) * u ≡ 1 [ZMOD (p : ℤ) ^ 2]) :
    let o := orderOf (2 : ZMod p)
    ((p : ℤ) ∣ ((2 : ℤ) ^ o * u - 1) ∧
      ((2 : ℤ) ^ o * u - 1) / (p : ℤ) ≡ 0 [ZMOD (p : ℤ)]) ∧
    (∀ v₀ : ℕ, 1 ≤ v₀ →
      (p : ℤ) ∣ ((2 : ℤ) ^ v₀ * u - 1) →
      ¬ ((p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ v₀ * u - 1)) →
      o ∣ v₀ ∧ 2 * o ≤ v₀) := by
  intro o
  have hd2 : (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ o * u - 1) := by
    rcases Int.modEq_iff_dvd.mp hu.symm with ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  have hd1 : (p : ℤ) ∣ ((2 : ℤ) ^ o * u - 1) := dvd_trans (dvd_pow_self (p : ℤ) (by decide)) hd2
  have hdead : ((2 : ℤ) ^ o * u - 1) / (p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
    rcases hd2 with ⟨t, ht⟩
    rw [ht, show (p : ℤ) ^ 2 * t = (p : ℤ) * ((p : ℤ) * t) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero), Int.modEq_iff_dvd]
    exact ⟨-t, by ring⟩
  refine ⟨⟨hd1, hdead⟩, fun v₀ hv₀ hdiv1 hndiv2 => ?_⟩
  have hu_modp : (2 : ℤ) ^ o * u ≡ 1 [ZMOD (p : ℤ)] :=
    hu.of_dvd (dvd_pow_self (p : ℤ) (by decide))
  have hv_modp : (2 : ℤ) ^ v₀ * u ≡ 1 [ZMOD (p : ℤ)] := by
    rcases hdiv1 with ⟨t, ht⟩
    exact Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩
  have ho_eq : (2 : ZMod p) ^ o = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have hu_z : (u : ZMod p) = 1 := by
    have h1 : ((2 : ZMod p) ^ o) * (u : ZMod p) = 1 := by
      have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hu_modp
      push_cast at hz; exact hz
    rwa [ho_eq, one_mul] at h1
  have hv_z : (2 : ZMod p) ^ v₀ = 1 := by
    have h1 : (2 : ZMod p) ^ v₀ * (u : ZMod p) = 1 := by
      have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hv_modp
      push_cast at hz; exact hz
    rwa [hu_z, mul_one] at h1
  have hdvd : o ∣ v₀ := orderOf_dvd_of_pow_eq_one hv_z
  have hne : v₀ ≠ o := fun heq => hndiv2 (heq ▸ hd2)
  rcases hdvd with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl <;> omega
  exact ⟨⟨k, hk⟩, by rw [hk]; nlinarith⟩

/-- **Certified `p = 3, M = 11, u = 87316` reconvergence:** `(4, 1, 1) ↔ (2, 2, 3)` at `n_4 = 1846`. -/
theorem p3_M11_u87316_411_223_reconvergence_cert :
    87316 % 9 = 7 ∧
    wordSum ![4, 1, 1] = 6 ∧ wordSum ![2, 2, 3] = 7 ∧
    hamDist ![4, 1, 1] ![2, 2, 3] = 3 ∧
    backSyrConst 3 ![4, 1, 1] = 19 ∧ backSyrConst 3 ![2, 2, 3] = 65 ∧
    (64 : ℤ) * 1846 - 46 = 54 * 3 ^ 7 ∧
    backSyrRun 3 [4, 1, 1] 1846 = 4375 ∧ backSyrRun 3 [2, 2, 3] 1846 = 8749 ∧
    backSyrRun 3 [4, 1, 1] 1846 ≡ 1 [ZMOD 81] ∧
    backSyrRun 3 [2, 2, 3] 1846 ≡ 1 [ZMOD 81] := by
  decide

/-- **Certified `p = 5, M = 7, u = 64511` reconvergence:** `(5, 5, 1, 6) ↔ (13, 2, 1, 1)` at
`n_2 = 1463` (same `S = 17`, Hamming distance `3`, reconverging onto `3 mod 5`). -/
theorem p5_M7_u64511_5516_13211_reconvergence_cert :
    64511 % 25 = 11 ∧
    wordSum ![5, 5, 1, 6] = 17 ∧ wordSum ![13, 2, 1, 1] = 17 ∧
    hamDist ![5, 5, 1, 6] ![13, 2, 1, 1] = 3 ∧
    (backSyrConst 5 ![13, 2, 1, 1] : ℤ) - (backSyrConst 5 ![5, 5, 1, 6] : ℤ) = -2 * 5 ^ 5 ∧
    backSyrRun 5 [5, 5, 1, 6] 1463 = 306803 ∧
    backSyrRun 5 [13, 2, 1, 1] 1463 = 306813 ∧
    backSyrRun 5 [5, 5, 1, 6] 1463 ≡ 3 [ZMOD 5] ∧
    backSyrRun 5 [13, 2, 1, 1] 1463 ≡ 3 [ZMOD 5] := by
  decide

/-- **Certified `p = 3, 5` `v_0` entry-band & `(2, 2) ↔ (4, 1)` `r = 1..4` contrast witnesses.** -/
theorem p3_p5_v0_and_swap_contrast_cert :
    (441610 % 9 = 7 ∧ (4 * 7 - 1) / 3 % 3 = 0 ∧ (16 * 7 - 1) / 3 % 3 = 1 ∧ (64 * 7 - 1) / 3 % 3 = 2) ∧
    (298886 % 25 = 11 ∧ (16 * 11 - 1) / 5 % 5 = 0 ∧ (256 * 11 - 1) / 5 % 5 = 3) ∧
    ((8 * 10 + 1) % 27 = 0 ∧ (8 * 10 + 1) % 81 = 0 ∧ (8 * 91 + 1) % 243 = 0 ∧ (8 * 91 + 1) % 729 = 0) := by
  decide

/-! ## 5. Principal Declaration (`SB #691`) -/

/-- **Principal Declaration (`SB #691`: `syracuse_local_swap_congruence_and_mult_shell_identity_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) bundle of:
1. Universal local-swap linear congruence `(2^{S'} - 2^S) n ≡ C' - C (mod p^{L + r})` and exact
   `p = 3` `(2, 2) ↔ (4, 1)` iff `8 n + 1 ≡ 0 (mod 3^{r + 2})`,
2. Exact Hamming-2 `S`-preserving swap criterion `ord_{p^{M - i}}(2) ∣ d`, `h2_s0 = 0` emptiness
   for `d < ord_{p^{M - i}}(2)` (and `S < ord_{p^{M - i}}(2)`), and `p = 3, 5` sharpness witnesses,
3. Exact random-residue shell mean `choose (S - 1) (M - 1) / ((p - 1) p^{M - 1})`, exact `H_M(u)`
   multiplicity factorisation, tilted free-energy bound `T(s, α) ≤ 0` with unique maximum at
   `sStar α = 2^α / (2^α - 1)`, and exact `α_binom(p)` / `α_KP(p)` bridge,
4. Universal non-Wieferich `v_0` entry-band step law (`v_0 = o` dead; `o ∣ v_0 ∧ 2 o ≤ v_0`)
   and certified `p = 3, 5` reconvergence and `v_0` contrast witnesses. -/
theorem syracuse_local_swap_congruence_and_mult_shell_identity_core :
    (∀ {p L r : ℕ}, p.Prime → p % 2 = 1 → 2 ≤ L → ∀ {n nL nL' : ℤ} {v v' : Fin L → ℕ},
      (p : ℤ) ^ L * nL = (2 : ℤ) ^ (wordSum v) * n - (backSyrConst p v : ℤ) →
      (p : ℤ) ^ L * nL' = (2 : ℤ) ^ (wordSum v') * n - (backSyrConst p v' : ℤ) →
      (nL' ≡ nL [ZMOD (p : ℤ) ^ r] ↔
        ((2 : ℤ) ^ (wordSum v') - (2 : ℤ) ^ (wordSum v)) * n ≡
          (backSyrConst p v' : ℤ) - (backSyrConst p v : ℤ) [ZMOD (p : ℤ) ^ (L + r)])) ∧
    (∀ {r : ℕ} {n nL nL' : ℤ}, 9 * nL = 16 * n - 7 → 9 * nL' = 32 * n - 5 →
      (nL' ≡ nL [ZMOD (3 : ℤ) ^ r] ↔ 8 * n + 1 ≡ 0 [ZMOD (3 : ℤ) ^ (r + 2)])) ∧
    (∀ {p M : ℕ}, p.Prime → p % 2 = 1 → ∀ {v v' : Fin M → ℕ} {i j : Fin M} {d : ℕ},
      i < j → v i = v' i + d → v' j = v j + d →
      (∀ k : Fin M, k ≠ i → k ≠ j → v k = v' k) →
      (syrResidueMod p M v = syrResidueMod p M v' ↔
        orderOf (2 : ZMod (p ^ (M - i.val))) ∣ d)) ∧
    (∀ {p M : ℕ}, p.Prime → p % 2 = 1 → ∀ {v v' : Fin M → ℕ} {i j : Fin M} {d : ℕ},
      i < j → 0 < d → wordSum v < orderOf (2 : ZMod (p ^ (M - i.val))) →
      v i = v' i + d → v' j = v j + d →
      (∀ k : Fin M, k ≠ i → k ≠ j → v k = v' k) →
      syrResidueMod p M v ≠ syrResidueMod p M v') ∧
    ((hamDist ![1, 7] ![7, 1] = 2 ∧ wordSum ![1, 7] = wordSum ![7, 1] ∧
        syrResidueMod 3 2 ![1, 7] = syrResidueMod 3 2 ![7, 1]) ∧
      (hamDist ![1, 21] ![21, 1] = 2 ∧ wordSum ![1, 21] = wordSum ![21, 1] ∧
        syrResidueMod 5 2 ![1, 21] = syrResidueMod 5 2 ![21, 1])) ∧
    (∀ {p M S : ℕ} [NeZero (p ^ M)], p.Prime → p % 2 = 1 → 1 ≤ M → M ≤ S →
      (∑ u ∈ unitsModPPow p M, (shellCount p M S u : ℝ)) / ((unitsModPPow p M).card : ℝ) =
        (Nat.choose (S - 1) (M - 1) : ℝ) / (((p - 1) * p ^ (M - 1) : ℕ) : ℝ)) ∧
    (∀ {s α : ℝ}, 1 < s → 0 < α →
      tiltedFreeEnergy s α ≤ 0 ∧ (tiltedFreeEnergy s α = 0 ↔ s = sStar α)) ∧
    (∀ {p : ℕ} {γ α : ℝ}, 1 < γ → 0 < α → binomEnt γ = Real.log (p : ℝ) →
      (sStar α = γ ↔ α = Real.log (γ / (γ - 1)) / Real.log 2) ∧
      (Real.log (γ / (γ - 1)) / Real.log 2 < α → tiltedFreeEnergy γ α < 0)) ∧
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 → ∀ {u : ℤ},
      (2 : ℤ) ^ (orderOf (2 : ZMod p)) * u ≡ 1 [ZMOD (p : ℤ) ^ 2] →
      ((p : ℤ) ∣ ((2 : ℤ) ^ (orderOf (2 : ZMod p)) * u - 1) ∧
        ((2 : ℤ) ^ (orderOf (2 : ZMod p)) * u - 1) / (p : ℤ) ≡ 0 [ZMOD (p : ℤ)]) ∧
      (∀ v₀ : ℕ, 1 ≤ v₀ →
        (p : ℤ) ∣ ((2 : ℤ) ^ v₀ * u - 1) →
        ¬ ((p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ v₀ * u - 1)) →
        orderOf (2 : ZMod p) ∣ v₀ ∧ 2 * orderOf (2 : ZMod p) ≤ v₀)) ∧
    (87316 % 9 = 7 ∧ (64 : ℤ) * 1846 - 46 = 54 * 3 ^ 7 ∧
      backSyrRun 3 [4, 1, 1] 1846 ≡ 1 [ZMOD 81] ∧
      backSyrRun 3 [2, 2, 3] 1846 ≡ 1 [ZMOD 81]) ∧
    (64511 % 25 = 11 ∧ wordSum ![5, 5, 1, 6] = 17 ∧ wordSum ![13, 2, 1, 1] = 17 ∧
      (backSyrConst 5 ![13, 2, 1, 1] : ℤ) - (backSyrConst 5 ![5, 5, 1, 6] : ℤ) = -2 * 5 ^ 5 ∧
      backSyrRun 5 [5, 5, 1, 6] 1463 ≡ 3 [ZMOD 5] ∧
      backSyrRun 5 [13, 2, 1, 1] 1463 ≡ 3 [ZMOD 5]) :=
  ⟨fun hp ho hL _ _ _ _ _ hv hv' => syracuse_local_word_swap_congruence hp ho hL hv hv',
   fun h22 h41 => p3_swap_22_41_iff h22 h41,
   fun hp ho _ _ _ _ _ hij hi hj hother => syrResidueMod_hamming2_eq_iff hp ho hij hi hj hother,
   fun hp ho _ _ _ _ _ hij hd hsum hi hj hother =>
     hamming2_s_preserving_swap_empty_of_sum_lt_ord hp ho hij hd hsum hi hj hother,
   hamming2_s_preserving_swap_sharpness_p3_p5,
   fun hp ho hM hMS => mean_shell_count_eq hp ho hM hMS,
   fun hs hα => tilted_free_energy_le_zero_and_eq_iff hs hα,
   fun hγ hα hroot => let h := sStar_eq_iff_alpha_kp hγ hα hroot; ⟨h.1, h.2.2⟩,
   fun hp ho _ hu => v0_nonwieferich_first_step_dead_and_ge_two_ord hp ho hu,
   let h := p3_M11_u87316_411_223_reconvergence_cert; ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩,
   let h := p5_M7_u64511_5516_13211_reconvergence_cert; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

end

end CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore

-- APAF Bioinformatics | SyracuseLocalSwapCongruenceAndMultShellIdentityCore.lean | Approved | 2026-12-27
