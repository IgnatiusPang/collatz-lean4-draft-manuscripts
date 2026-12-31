/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalCharactersBase
import CollatzAnalytic.SyracuseUniversalMinEntropyAndObstructionsBase
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.KrasikovTelescopingLiftBase
import CollatzAnalytic.P5TwinFullUnitReachabilityBase
import Mathlib.Tactic

/-!
# Universal Artin-Primitive Full-Unit Reachability Base (`SB #759`, File 4)

Unconditional zero-axiom formalisation for every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`), contrasted with explicit dead-coset and
Wieferich obstructions:
1. Normalised one-step transition kernel `pStepKernel p m₀ c α r u`.
2. Universal doubling-orbit surjectivity `mul2PowP_surjective_on_unitsP` modulo `p ^ k`
   via `order_two_mod_p_pow` (`SB #758`).
3. Exact linear kernel expansion `klCycleSum_norm_eq_sum_pStepKernel`, strict one-step
   full-unit reachability `p_one_step_full_unit_reachability`, exclusion of proper nonempty
   backward-trapped subshifts `p_no_proper_backward_trapped_subshift`, and strict positivity
   `p_minSyracuseDensity_pos_all`.
4. Exact recovery `p_reachability_recovers_p5` (`pStepKernel 5 = p5StepKernel`).
5. Explicit dead-coset reachability obstructions and vanishing kernels at `p = 7`
   (`k = 1`, misses `3`), `p = 17` (`k = 1`, misses `3`), and Wieferich `p = 1093`
   (`k = 2`, misses `1094`) (`dead_coset_reachability_obstructions_p7_p17_p1093`).

Attribution: credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler` for the
prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Universal One-Step Transition Kernel -/

/-- Exact one-step normalised transition kernel `K_{p, m₀, c}(α; r, u)`. -/
def pStepKernel (p m₀ : ℕ) (c : ℤ) (α : ℝ) (r u : ℕ) : ℝ :=
  klCycleSum p c (m₀ + 1) α (fun v => if v = u then 1 else 0) r / kirchhoffLamP p α

private lemma univR_dualCP_indicator_eq {p : ℕ} {c : ℤ} {k u s : ℕ}
    (hu : u ∈ coprimeModP p (k - 1)) :
    dualCP p c k (fun v => if v = u then 1 else 0) s =
      if oddChildModP p c k u = s then 1 else 0 := by
  unfold dualCP
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv; simp [hv]
  · intro hnot; exact absurd hu hnot

private lemma univR_two_mul_oddChildModP_mod_p {p k u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    (2 * oddChildModP p 1 k u) % p = 1 := by
  have hcast := oddChildModP_cast_eq 1 hp u (k := k)
  set P : ℤ := ((p ^ k : ℕ) : ℤ) with hP_def
  set inv2 : ℤ := (((p ^ k + 1) / 2 : ℕ) : ℤ) with hinv_def
  have h2inv : 2 * inv2 = P + 1 := by
    rw [hP_def, hinv_def]; exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have hdiv : (p : ℤ) ∣ P := by
    rw [hP_def]; exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have hmodP : (2 * (oddChildModP p 1 k u : ℤ)) % (p : ℤ) = 1 := by
    have h1 : (oddChildModP p 1 k u : ℤ) ≡ (((p : ℕ) : ℤ) * (u : ℤ) + 1) * inv2 [ZMOD P] := by
      rw [hcast]; exact Int.emod_emod _ P
    have h2 : 2 * (oddChildModP p 1 k u : ℤ) ≡
        (((p : ℕ) : ℤ) * (u : ℤ) + 1) * (2 * inv2) [ZMOD P] := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1.mul_left 2
    have h3 : 2 * (oddChildModP p 1 k u : ℤ) ≡ (p : ℤ) * (u : ℤ) + 1 [ZMOD (p : ℤ)] := by
      have h2' := h2.of_dvd hdiv
      rw [h2inv] at h2'
      refine h2'.trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-(((p : ℕ) : ℤ) * (u : ℤ) + 1) * ((p ^ (k - 1) : ℕ) : ℤ), by
        have hP : P = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
          rw [hP_def]
          exact_mod_cast (by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'] :
            p ^ k = p * p ^ (k - 1))
        push_cast [hP]; ring⟩
    have h4 : 2 * (oddChildModP p 1 k u : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
      h3.trans (Int.modEq_iff_dvd.mpr ⟨-(u : ℤ), by ring⟩)
    have h5 : (2 * (oddChildModP p 1 k u : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := h4
    have h1m : (1 : ℤ) % (p : ℤ) = 1 :=
      Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)
    rw [h1m] at h5; exact h5
  exact_mod_cast hmodP

private lemma univR_pStepKernel_zero_of_not_hit {p m₀ r u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (α : ℝ)
    (hmiss : ∀ j : ℕ, (2 ^ (j + 1) * r) % p ≠ 1) :
    pStepKernel p m₀ 1 α r u = 0 := by
  unfold pStepKernel klCycleSum
  suffices hsum :
      ∑ j ∈ Finset.range (Nat.totient (p ^ (m₀ + 1))),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p 1 (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP p (m₀ + 1) j r) = 0 by
    dsimp only; rw [hsum]; simp
  refine Finset.sum_eq_zero fun j _ => ?_
  have hzero : dualCP p 1 (m₀ + 1) (fun v => if v = u then 1 else 0)
      (mul2PowP p (m₀ + 1) j r) = 0 := by
    unfold dualCP
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with heq
    · have h1 := univR_two_mul_oddChildModP_mod_p (p := p) (k := m₀ + 1) (u := v) hp hp_odd (by omega)
      rw [heq] at h1
      have h2 : (2 * mul2PowP p (m₀ + 1) j r) % p = (2 ^ (j + 1) * r) % p := by
        unfold mul2PowP
        have hd : p ∣ p ^ (m₀ + 1) := dvd_pow_self p (by omega)
        calc (2 * (2 ^ j * r % p ^ (m₀ + 1))) % p
            = (2 * (2 ^ j * r)) % p := by
                rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.mul_mod]
          _ = (2 ^ (j + 1) * r) % p := by rw [pow_succ', mul_assoc]
      rw [h2] at h1
      exact absurd h1 (hmiss j)
    · rfl
  rw [hzero, mul_zero]

/-! ## Section 2: Universal Doubling-Orbit Surjectivity -/

/-- For every Artin-primitive odd prime `p` and every `k ≥ 1`, the doubling orbit
`{2^j * r mod p^k : j < φ(p^k)}` visits every unit modulo `p^k`. -/
theorem mul2PowP_surjective_on_unitsP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ k : ℕ, 1 ≤ k → ∀ r ∈ coprimeModP p k, ∀ s ∈ coprimeModP p k,
      ∃ j < Nat.totient (p ^ k), mul2PowP p k j r = s := by
  intro k hk r hr s hs
  set D := Nat.totient (p ^ k)
  have hD_eq : D = (p - 1) * p ^ (k - 1) := by
    dsimp only [D]
    rw [Nat.totient_prime_pow hp (by omega : 0 < k)]; ring
  have hr_cop : Nat.Coprime r (p ^ k) :=
    Nat.Coprime.pow_right k
      ((hp.coprime_iff_not_dvd.mpr fun hd =>
        (coprimeModP_mem_iff.mp hr).2 (Nat.mod_eq_zero_of_dvd hd)).symm)
  have hr_unit : IsUnit (r : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime r (p ^ k)).mpr hr_cop
  have h2_unit : IsUnit (2 : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (coprime_two_pow_p hp_odd)
  have hinj : Set.InjOn (fun j : ℕ => mul2PowP p k j r) (Finset.range D) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hlt1 : j₁ < D := Finset.mem_range.mp hj₁
    have hlt2 : j₂ < D := Finset.mem_range.mp hj₂
    have hcong : ∀ a b : ℕ, a ≤ b → b < D → mul2PowP p k a r = mul2PowP p k b r → a = b := by
      intro a b hab hbD hmeq
      have hz : ((mul2PowP p k a r : ℕ) : ZMod (p ^ k)) =
          ((mul2PowP p k b r : ℕ) : ZMod (p ^ k)) := by rw [hmeq]
      have hz' : (2 : ZMod (p ^ k)) ^ a * (r : ZMod (p ^ k)) =
          (2 : ZMod (p ^ k)) ^ b * (r : ZMod (p ^ k)) := by
        simpa [mul2PowP, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] using hz
      have hpow_eq : (2 : ZMod (p ^ k)) ^ a = (2 : ZMod (p ^ k)) ^ b :=
        hr_unit.mul_right_cancel hz'
      have hsplit : (2 : ZMod (p ^ k)) ^ a * (2 : ZMod (p ^ k)) ^ (b - a) =
          (2 : ZMod (p ^ k)) ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hpow_eq]
      have hpow1 : (2 : ZMod (p ^ k)) ^ (b - a) = 1 :=
        (h2_unit.pow a).mul_left_cancel hsplit
      have hmod1 : 2 ^ (b - a) ≡ 1 [MOD p ^ k] := by
        rw [← ZMod.natCast_eq_natCast_iff]; simpa [Nat.cast_pow] using hpow1
      have hdvd : D ∣ b - a := hD_eq ▸ (order_two_mod_p_pow hp hp_odd hord k hk (b - a)).mp hmod1
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total j₁ j₂ with h | h
    · exact hcong j₁ j₂ h hlt2 heq
    · exact (hcong j₂ j₁ h hlt1 heq.symm).symm
  have hsub : (Finset.range D).image (fun j : ℕ => mul2PowP p k j r) ⊆ coprimeModP p k := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact mul2PowP_mem hp hp_odd hr
  have hcard : ((Finset.range D).image (fun j : ℕ => mul2PowP p k j r)).card =
      (coprimeModP p k).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_coprimeModP_eq_totient hp hk]
  have himg_eq : (Finset.range D).image (fun j : ℕ => mul2PowP p k j r) = coprimeModP p k :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  rcases Finset.mem_image.mp (himg_eq ▸ hs) with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_range.mp hj, hjeq⟩

/-! ## Section 3: Kernel Expansion, Full Reachability, & Strict Positivity -/

/-- Exact linear expansion of the normalised `klCycleSum` in terms of `pStepKernel`. -/
theorem klCycleSum_norm_eq_sum_pStepKernel {p : ℕ} (_hp : p.Prime) :
    ∀ m₀ ≥ 1, ∀ c : ℤ, ∀ α > 0, ∀ f : ℕ → ℝ, ∀ r : ℕ,
      klCycleSum p c (m₀ + 1) α f r / kirchhoffLamP p α =
        ∑ u ∈ coprimeModP p m₀, pStepKernel p m₀ c α r u * f u := by
  intro m₀ _hm₀ c α _hα f r
  unfold pStepKernel klCycleSum
  set D := Nat.totient (p ^ (m₀ + 1))
  have hsub : m₀ + 1 - 1 = m₀ := Nat.add_sub_cancel m₀ 1
  have hdual_exp : ∀ s : ℕ,
      dualCP p c (m₀ + 1) f s =
        ∑ u ∈ coprimeModP p m₀,
          dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) s * f u := by
    intro s
    calc dualCP p c (m₀ + 1) f s
        = ∑ u ∈ coprimeModP p m₀, if oddChildModP p c (m₀ + 1) u = s then f u else 0 := by
            unfold dualCP; rw [hsub]
      _ = ∑ u ∈ coprimeModP p m₀,
            dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) s * f u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' : u ∈ coprimeModP p (m₀ + 1 - 1) := hsub.symm ▸ hu
            rw [univR_dualCP_indicator_eq hu']
            split_ifs <;> ring
  have hsum_swap :
      (∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (m₀ + 1) f (mul2PowP p (m₀ + 1) j r)) =
      ∑ u ∈ coprimeModP p m₀,
        (∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP p (m₀ + 1) j r)) *
          f u := by
    have hstep : ∀ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (m₀ + 1) f (mul2PowP p (m₀ + 1) j r) =
        ∑ u ∈ coprimeModP p m₀,
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP p (m₀ + 1) j r)) *
          f u := fun j _ => by
      rw [hdual_exp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  dsimp only
  rw [hsum_swap, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- Strict one-step full-unit reachability for every Artin-primitive odd prime `p`,
every `c` with `p ∤ c`, every `m₀ ≥ 1`, and every `α > 0`. -/
theorem p_one_step_full_unit_reachability {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α > 0,
      ∀ r ∈ coprimeModP p (m₀ + 1), ∀ u ∈ coprimeModP p m₀,
        0 < pStepKernel p m₀ c α r u := by
  intro m₀ hm₀ c hc α hα r hr u hu
  have hlam_pos : 0 < kirchhoffLamP p α := kirchhoffLamP_pos hp hα
  set D := Nat.totient (p ^ (m₀ + 1))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos (m₀ + 1))
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  set s := oddChildModP p c (m₀ + 1) u
  have hs_mem : s ∈ coprimeModP p (m₀ + 1) :=
    oddChildModP_mem hp hp_odd hc (by omega)
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ :=
    mul2PowP_surjective_on_unitsP hp hp_odd hord (m₀ + 1) (by omega) r hr s hs_mem
  have hu' : u ∈ coprimeModP p (m₀ + 1 - 1) := by simpa only [Nat.add_sub_cancel] using hu
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hterm_nn : ∀ j ∈ Finset.range D,
      0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP p (m₀ + 1) j r) :=
    fun j _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by positivity) _)) (dualCP_nonneg (fun v _ => by split_ifs <;> norm_num) _)
  have hterm_pos :
      0 < (2 : ℝ) ^ (-((j₀ : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP p (m₀ + 1) j₀ r) := by
    rw [hj₀_eq, univR_dualCP_indicator_eq hu']
    simp only [s, ↓reduceIte, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by positivity) _)
  have hsum_pos :
      0 < ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP p (m₀ + 1) j r) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hj₀_lt))
  unfold pStepKernel klCycleSum
  exact div_pos (mul_pos (inv_pos.mpr hden_pos) hsum_pos) hlam_pos

/-- Exclusion of every proper nonempty backward-trapped unit subshift for every
Artin-primitive odd prime `p` and `p ∤ c`. -/
theorem p_no_proper_backward_trapped_subshift {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α > 0,
      ∀ S ⊆ coprimeModP p m₀, S.Nonempty → S ≠ coprimeModP p m₀ →
        ∀ r ∈ coprimeModP p (m₀ + 1), ∃ u ∈ coprimeModP p m₀ \ S,
          0 < pStepKernel p m₀ c α r u := by
  intro m₀ hm₀ c hc α hα S hS_sub _hS_ne hS_neq r hr
  have hdiff_ne : (coprimeModP p m₀ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS_neq (Finset.Subset.antisymm hS_sub hsub)
  obtain ⟨u, hu⟩ := hdiff_ne
  exact ⟨u, hu, p_one_step_full_unit_reachability hp hp_odd hord m₀ hm₀ c hc α hα r hr u
    (Finset.mem_sdiff.mp hu).1⟩

private lemma univR_normalizedSyracuseDensity_pos_all {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (α : ℝ) (hα : 0 < α) (M : ℕ) :
    ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p c α M r := by
  induction M with
  | zero =>
      intro _ _
      simp [normalizedSyracuseDensity, klLiftIter]
  | succ M ih =>
      intro r hr
      have hlam_pos : 0 < kirchhoffLamP p α := kirchhoffLamP_pos hp hα
      have hstep : normalizedSyracuseDensity p c α (M + 1) r =
          klCycleSum p c (1 + M + 1) α (normalizedSyracuseDensity p c α M) r /
            kirchhoffLamP p α := by
        unfold normalizedSyracuseDensity
        have heq_f : (fun u => klLiftIter p c α 1 (fun _ => 1) M u / (kirchhoffLamP p α) ^ M) =
            fun u => ((kirchhoffLamP p α) ^ M)⁻¹ * klLiftIter p c α 1 (fun _ => 1) M u := by
          funext u; ring
        rw [heq_f, klCycleSum_const_mul]
        change klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (fun _ => 1) M) r /
            (kirchhoffLamP p α) ^ (M + 1) =
          (((kirchhoffLamP p α) ^ M)⁻¹ *
            klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (fun _ => 1) M) r) /
            kirchhoffLamP p α
        rw [pow_succ]; field_simp [hlam_pos.ne']
      rw [hstep, klCycleSum_norm_eq_sum_pStepKernel hp (1 + M) (by omega) c α hα]
      refine Finset.sum_pos (fun u hu => ?_) (coprimeModP_nonempty hp (by omega))
      exact mul_pos
        (p_one_step_full_unit_reachability hp hp_odd hord (1 + M) (by omega) c hc α hα r hr u hu)
        (ih u hu)

/-- Strict positivity of `minSyracuseDensity p c α M` for every Artin-primitive odd prime `p`,
every `c` with `p ∤ c`, every `α > 0`, and every `M : ℕ`. -/
theorem p_minSyracuseDensity_pos_all {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity p c α M := by
  intro c hc α hα M
  rw [minSyracuseDensity_eq_inf' hp, Finset.lt_inf'_iff]
  exact univR_normalizedSyracuseDensity_pos_all hp hp_odd hord c hc α hα M

/-! ## Section 4: Recovery of `p = 5` and Dead-Coset / Wieferich Obstructions -/

/-- Exact recovery of `p5StepKernel` (`SB #754`) from the universal `pStepKernel`. -/
theorem p_reachability_recovers_p5 : pStepKernel 5 = p5StepKernel := rfl

private lemma univR_two_pow_mod_seven_mem (j : ℕ) :
    2 ^ j % 7 ∈ ({1, 2, 4} : Finset ℕ) := by
  induction j with
  | zero => decide
  | succ j ih =>
      rw [pow_succ', Nat.mul_mod]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rcases ih with h | h | h <;> simp [h]

private lemma univR_two_pow_mod_seventeen_mem (j : ℕ) :
    2 ^ j % 17 ∈ ({1, 2, 4, 8, 16, 15, 13, 9} : Finset ℕ) := by
  induction j with
  | zero => decide
  | succ j ih =>
      rw [pow_succ', Nat.mul_mod]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rcases ih with h | h | h | h | h | h | h | h <;> simp [h]

private lemma univR_two_pow_mul_three_mod_seventeen_mem (j : ℕ) :
    (2 ^ j * 3) % 17 ∈ ({3, 6, 12, 7, 14, 11, 5, 10} : Finset ℕ) := by
  have hm := univR_two_pow_mod_seventeen_mem j
  rw [Nat.mul_mod]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  rcases hm with h | h | h | h | h | h | h | h <;> simp [h]

/-- Explicit dead-coset reachability obstructions at `p = 7` (`k = 1`, misses `3`),
`p = 17` (`k = 1`, misses `3`), and Wieferich `p = 1093` (`k = 2`, misses `1094`), together
with exact vanishing of `pStepKernel` from `r = 3` at `p = 7` and `p = 17`. -/
theorem dead_coset_reachability_obstructions_p7_p17_p1093 :
    (1 ∈ coprimeModP 7 1 ∧ 3 ∈ coprimeModP 7 1 ∧
      (∀ j : ℕ, mul2PowP 7 1 j 1 ≠ 3) ∧
      (∀ α > 0, ∀ u ∈ coprimeModP 7 1, pStepKernel 7 1 1 α 3 u = 0)) ∧
    (1 ∈ coprimeModP 17 1 ∧ 3 ∈ coprimeModP 17 1 ∧
      (∀ j : ℕ, mul2PowP 17 1 j 1 ≠ 3) ∧
      (∀ α > 0, ∀ u ∈ coprimeModP 17 1, pStepKernel 17 1 1 α 3 u = 0)) ∧
    (1 ∈ coprimeModP 1093 2 ∧ 1094 ∈ coprimeModP 1093 2 ∧
      (∀ j : ℕ, mul2PowP 1093 2 j 1 ≠ 1094)) := by
  refine ⟨⟨coprimeModP_mem_iff.mpr (by decide), coprimeModP_mem_iff.mpr (by decide), ?_, ?_⟩,
    ⟨coprimeModP_mem_iff.mpr (by decide), coprimeModP_mem_iff.mpr (by decide), ?_, ?_⟩,
    ⟨coprimeModP_mem_iff.mpr (by decide), coprimeModP_mem_iff.mpr (by decide), ?_⟩⟩
  · intro j h
    have hm := univR_two_pow_mod_seven_mem j
    have heq : 2 ^ j % 7 = 3 := by simpa [mul2PowP] using h
    rw [heq] at hm; simp at hm
  · intro α _ u _
    refine univR_pStepKernel_zero_of_not_hit (by decide) (by decide) α fun j h => ?_
    have hm := non_primitive_root_obstructions_p7_p17.1.2.2.2.2 (j + 1)
    rw [h] at hm; simp at hm
  · intro j h
    have hm := univR_two_pow_mod_seventeen_mem j
    have heq : 2 ^ j % 17 = 3 := by simpa [mul2PowP] using h
    rw [heq] at hm; simp at hm
  · intro α _ u _
    refine univR_pStepKernel_zero_of_not_hit (by decide) (by decide) α fun j h => ?_
    have hm := univR_two_pow_mul_three_mod_seventeen_mem (j + 1)
    rw [h] at hm; simp at hm
  · intro j h
    have hmod_sq : 2 ^ j % (1093 ^ 2) = 1094 := by simpa [mul2PowP] using h
    have hmod_p : 2 ^ j % 1093 = 1 := by
      calc 2 ^ j % 1093 = (2 ^ j % (1093 ^ 2)) % 1093 :=
            (Nat.mod_mod_of_dvd (2 ^ j) (dvd_pow_self 1093 (by decide : 2 ≠ 0))).symm
        _ = 1094 % 1093 := by rw [hmod_sq]
        _ = 1 := by norm_num
    have hpow_p : (2 : ZMod 1093) ^ j = 1 := by
      rw [show (2 : ZMod 1093) ^ j = ((2 ^ j : ℕ) : ZMod 1093) by norm_cast]
      have : Fact (1 < 1093) := ⟨by norm_num⟩
      exact ZMod.val_injective 1093 (by rw [ZMod.val_natCast, ZMod.val_one, hmod_p])
    have hw := wieferich_prime_1093_obstruction
    have hdvd : 364 ∣ j := hw.2.2.2.1 ▸ orderOf_dvd_of_pow_eq_one hpow_p
    obtain ⟨q, rfl⟩ := hdvd
    have hpow_sq : 2 ^ (364 * q) % (1093 ^ 2) = 1 := by
      rw [pow_mul, Nat.pow_mod, hw.2.2.1, one_pow]; norm_num
    omega

end

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseUniversalReachabilityBase.lean | Approved | 2026-12-31
-/
