/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.TwinRootElementaryBoundsBase

/-!
# Full-Unit Reachability for the `p = 5` Twin Syracuse Operator (`SB #754`, Pillar 1 Base)

Establishes unconditionally (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports):

1. **Elementary LTE induction for `2 mod 5^k` (`two_pow_five_pow_lte`,
   `orderOf_two_zmod_five_pow`):** `v_5(2^(4 * 5^k) - 1) = k + 1` for all `k : ℕ`, hence
   `orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) = ordTwoModPow 5 k` for all `k ≥ 1`.
2. **Full-unit doubling-orbit surjectivity (`mul2PowP_five_surjective_on_units`):** for every
   `k ≥ 1`, the doubling orbit `{2^j * r mod 5^k : j < φ(5^k)}` visits every unit modulo `5^k`.
3. **One-step normalised kernel (`p5StepKernel`):** exact linear expansion
   `klCycleSum_norm_eq_sum_p5StepKernel`, strict one-step positivity
   `p5_one_step_full_unit_reachability`, exclusion of proper backward-trapped unit subshifts
   `p5_no_proper_backward_trapped_subshift`, strict positivity of `minSyracuseDensity 5 c α M`
   for all `c` with `5 ∤ c`, `α > 0`, and `M : ℕ`, and the critical twin-root non-subinvariance
   theorem `p5_twin_kirchhoff_lam_eq_one_and_not_tmin`.
4. **Explicit non-vacuity witnesses** at `m₀ = 1`, `c = 1`, `α = twinRootS 5`.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.TwinRootElementaryBoundsBase

/-! ## 1. Elementary Lifting-the-Exponent Induction for `2 mod 5^k` -/

private lemma five_pow_lte_int :
    ∀ k : ℕ, ∃ q : ℤ, (2 : ℤ) ^ (4 * 5 ^ k) - 1 = (5 : ℤ) ^ (k + 1) * q ∧ ¬ ((5 : ℤ) ∣ q)
  | 0 => ⟨3, by norm_num, by decide⟩
  | k + 1 => by
      obtain ⟨q, hq_eq, hq_ndvd⟩ := five_pow_lte_int k
      set t : ℤ := (5 : ℤ) ^ (k + 1) * q
      have hbase : (2 : ℤ) ^ (4 * 5 ^ k) = 1 + t := by linarith
      have hexp : 4 * 5 ^ (k + 1) = (4 * 5 ^ k) * 5 := by rw [pow_succ]; ring
      set r : ℤ :=
        2 * (5 : ℤ) ^ k * q ^ 2 +
        2 * (5 : ℤ) ^ (2 * k + 1) * q ^ 3 +
        (5 : ℤ) ^ (3 * k + 2) * q ^ 4 +
        (5 : ℤ) ^ (4 * k + 2) * q ^ 5
      have hval : (2 : ℤ) ^ (4 * 5 ^ (k + 1)) - 1 = (5 : ℤ) ^ (k + 2) * (q + 5 * r) := by
        rw [hexp, pow_mul, hbase]
        have ht_expand : (1 + t) ^ 5 - 1 =
            5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 + t ^ 5 := by ring
        rw [ht_expand]
        dsimp only [t, r]
        ring
      refine ⟨q + 5 * r, hval, ?_⟩
      intro hdvd
      exact hq_ndvd (by simpa using dvd_sub hdvd (dvd_mul_right (5 : ℤ) r))

/-- Elementary zero-heavy-import LTE valuation for `2^(4 * 5^k) - 1` modulo powers of `5`. -/
theorem two_pow_five_pow_lte :
    ∀ k : ℕ, 5 ^ (k + 1) ∣ 2 ^ (4 * 5 ^ k) - 1 ∧ ¬ (5 ^ (k + 2) ∣ 2 ^ (4 * 5 ^ k) - 1) := by
  intro k
  obtain ⟨q, hq_eq, hq_ndvd⟩ := five_pow_lte_int k
  have hge1 : 1 ≤ 2 ^ (4 * 5 ^ k) := Nat.one_le_pow _ _ (by decide)
  have hcast : ((2 ^ (4 * 5 ^ k) - 1 : ℕ) : ℤ) = (5 : ℤ) ^ (k + 1) * q := by
    rw [Int.ofNat_sub hge1]; push_cast; exact hq_eq
  constructor
  · have hdvdZ : ((5 ^ (k + 1) : ℕ) : ℤ) ∣ ((2 ^ (4 * 5 ^ k) - 1 : ℕ) : ℤ) := by
      rw [hcast]; push_cast; exact dvd_mul_right _ _
    exact_mod_cast hdvdZ
  · intro hdvdN
    have hdvdZ : ((5 ^ (k + 2) : ℕ) : ℤ) ∣ ((2 ^ (4 * 5 ^ k) - 1 : ℕ) : ℤ) := by
      exact_mod_cast hdvdN
    rw [hcast] at hdvdZ
    rcases hdvdZ with ⟨s, hs⟩
    have hpow_ne : (5 : ℤ) ^ (k + 1) ≠ 0 := by positivity
    have hq_div : q = 5 * s := mul_left_cancel₀ hpow_ne (by
      calc (5 : ℤ) ^ (k + 1) * q
          = ((5 ^ (k + 2) : ℕ) : ℤ) * s := hs
        _ = (5 : ℤ) ^ (k + 1) * (5 * s) := by push_cast; rw [pow_succ]; ring)
    exact hq_ndvd ⟨s, hq_div⟩

private lemma five_pow_mod_four : ∀ m : ℕ, 5 ^ m % 4 = 1
  | 0 => rfl
  | m + 1 => by rw [pow_succ, Nat.mul_mod, five_pow_mod_four m]

private lemma two_pow_half_not_one_mod_five (m : ℕ) :
    ¬ (5 ∣ 2 ^ (2 * 5 ^ m) - 1) := by
  have h5 : 5 ^ m = 4 * (5 ^ m / 4) + 1 := by
    have hdiv := Nat.div_add_mod (5 ^ m) 4
    rw [five_pow_mod_four m] at hdiv
    omega
  have hmod : 2 ^ (2 * 5 ^ m) % 5 = 4 := by
    have heq : 2 * 5 ^ m = 4 * (2 * (5 ^ m / 4)) + 2 := by omega
    rw [heq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hge1 : 1 ≤ 2 ^ (2 * 5 ^ m) := Nat.one_le_pow _ _ (by decide)
  intro hdvd
  have h1 : 2 ^ (2 * 5 ^ m) % 5 = 1 := by
    have hm := Nat.mod_eq_zero_of_dvd hdvd
    omega
  omega

private lemma orderOf_two_zmod_five_pow_succ (m : ℕ) :
    orderOf (2 : ZMod (5 ^ (m + 1))) = 4 * 5 ^ m := by
  set d := orderOf (2 : ZMod (5 ^ (m + 1)))
  have hpow_one : (2 : ZMod (5 ^ (m + 1))) ^ (4 * 5 ^ m) = 1 := by
    have hge1 : 1 ≤ 2 ^ (4 * 5 ^ m) := Nat.one_le_pow _ _ (by decide)
    obtain ⟨t, ht⟩ := (two_pow_five_pow_lte m).1
    have hnat : 2 ^ (4 * 5 ^ m) = 5 ^ (m + 1) * t + 1 := by omega
    have hcast : ((2 ^ (4 * 5 ^ m) : ℕ) : ZMod (5 ^ (m + 1))) =
        ((5 ^ (m + 1) * t + 1 : ℕ) : ZMod (5 ^ (m + 1))) := by rw [hnat]
    simpa [Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self] using hcast
  have hd_dvd : d ∣ 4 * 5 ^ m := orderOf_dvd_of_pow_eq_one hpow_one
  have hnot_half : ¬ (d ∣ 2 * 5 ^ m) := by
    intro hdvd
    have h1 : (2 : ZMod (5 ^ (m + 1))) ^ (2 * 5 ^ m) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hge1 : 1 ≤ 2 ^ (2 * 5 ^ m) := Nat.one_le_pow _ _ (by decide)
    have hsub : ((2 ^ (2 * 5 ^ m) - 1 : ℕ) : ZMod (5 ^ (m + 1))) = 0 := by
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1, sub_self]
    have hdvd_pow : 5 ^ (m + 1) ∣ 2 ^ (2 * 5 ^ m) - 1 :=
      (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hdvd5 : 5 ∣ 2 ^ (2 * 5 ^ m) - 1 := (dvd_pow_self 5 (Nat.succ_ne_zero m)).trans hdvd_pow
    exact two_pow_half_not_one_mod_five m hdvd5
  have hnot_fifth : 1 ≤ m → ¬ (d ∣ 4 * 5 ^ (m - 1)) := by
    intro hm hdvd
    have h1 : (2 : ZMod (5 ^ (m + 1))) ^ (4 * 5 ^ (m - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hge1 : 1 ≤ 2 ^ (4 * 5 ^ (m - 1)) := Nat.one_le_pow _ _ (by decide)
    have hsub : ((2 ^ (4 * 5 ^ (m - 1)) - 1 : ℕ) : ZMod (5 ^ (m + 1))) = 0 := by
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1, sub_self]
    have hdvd_pow : 5 ^ (m + 1) ∣ 2 ^ (4 * 5 ^ (m - 1)) - 1 :=
      (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hnot := (two_pow_five_pow_lte (m - 1)).2
    have hidx : m - 1 + 2 = m + 1 := by omega
    rw [hidx] at hnot
    exact hnot hdvd_pow
  obtain ⟨q, hq⟩ := hd_dvd
  have hq_eq1 : q = 1 := by
    by_contra hne
    obtain ⟨r, hr_prime, hr_dvd_q⟩ := Nat.exists_prime_and_dvd hne
    have hr_dvd_rhs : r ∣ 4 * 5 ^ m := dvd_trans hr_dvd_q ⟨d, by linarith⟩
    rcases hr_prime.dvd_mul.mp hr_dvd_rhs with h4 | h5m
    · have hr2 : r = 2 := by
        have h2sq : r ∣ 2 ^ 2 := by simpa using h4
        have h2 : r ∣ 2 := hr_prime.dvd_of_dvd_pow h2sq
        exact (Nat.le_of_dvd (by decide) h2).antisymm hr_prime.two_le
      subst hr2
      obtain ⟨q', hq'⟩ := hr_dvd_q
      have hmul : 2 * (d * q') = 2 * (2 * 5 ^ m) := by
        calc 2 * (d * q') = d * (2 * q') := by ring
          _ = d * q := by rw [hq']
          _ = 4 * 5 ^ m := hq.symm
          _ = 2 * (2 * 5 ^ m) := by ring
      have hdq' : d * q' = 2 * 5 ^ m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
      exact hnot_half ⟨q', hdq'.symm⟩
    · have hr5 : r = 5 := by
        have h5 : r ∣ 5 := hr_prime.dvd_of_dvd_pow h5m
        exact (Nat.le_of_dvd (by decide) h5).antisymm
          (by have := (Nat.prime_dvd_prime_iff_eq hr_prime (by decide : Nat.Prime 5)).mp h5; omega)
      subst hr5
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        norm_num at h5m
      obtain ⟨q', hq'⟩ := hr_dvd_q
      have hmul : 5 * (d * q') = 5 * (4 * 5 ^ (m - 1)) := by
        calc 5 * (d * q') = d * (5 * q') := by ring
          _ = d * q := by rw [hq']
          _ = 4 * 5 ^ m := hq.symm
          _ = 5 * (4 * 5 ^ (m - 1)) := by
              rw [show 5 ^ m = 5 * 5 ^ (m - 1) by
                conv_lhs => rw [show m = (m - 1) + 1 by omega]
                rw [pow_succ']]
              ring
      have hdq' : d * q' = 4 * 5 ^ (m - 1) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hmul
      exact hnot_fifth hm1 ⟨q', hdq'.symm⟩
  rw [hq_eq1, mul_one] at hq
  exact hq.symm

/-- Exact multiplicative order of `2` modulo `5^k` (`k ≥ 1`) for both `ZMod (5^k)` and
`ordTwoModPow 5 k`. -/
theorem orderOf_two_zmod_five_pow :
    ∀ k : ℕ, 1 ≤ k →
      let _ : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) ∧
      ordTwoModPow 5 k (by decide) = 4 * 5 ^ (k - 1) := by
  intro k hk
  let _ : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hord : orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    simpa only [Nat.add_sub_cancel] using orderOf_two_zmod_five_pow_succ (k - 1)
  have hunit : ordTwoModPow 5 k (by decide) = orderOf (2 : ZMod (5 ^ k)) := by
    unfold ordTwoModPow
    exact (orderOf_injective (Units.coeHom (ZMod (5 ^ k))) Units.val_injective
      (twoUnit 5 k (by decide))).symm
  exact ⟨hord, hunit.trans hord⟩

/-! ## 2. Full-Unit Doubling-Orbit Surjectivity Modulo `5^k` -/

/-- For every `k ≥ 1`, the doubling orbit `{2^j * r mod 5^k : j < φ(5^k)}` hits every unit
modulo `5^k`. -/
theorem mul2PowP_five_surjective_on_units :
    ∀ k : ℕ, 1 ≤ k → ∀ r ∈ coprimeModP 5 k, ∀ s ∈ coprimeModP 5 k,
      ∃ j < Nat.totient (5 ^ k), mul2PowP 5 k j r = s := by
  intro k hk r hr s hs
  set D := Nat.totient (5 ^ k)
  have hD_eq : D = 4 * 5 ^ (k - 1) := by
    dsimp only [D]
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 0 < k)]
    ring
  have hord : orderOf (2 : ZMod (5 ^ k)) = D :=
    (orderOf_two_zmod_five_pow k hk).1.trans hD_eq.symm
  have hr_unit : IsUnit (r : ZMod (5 ^ k)) := by
    refine (ZMod.isUnit_iff_coprime r (5 ^ k)).mpr ?_
    exact Nat.Coprime.pow_right k (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd =>
      (coprimeModP_mem_iff.mp hr).2 (Nat.mod_eq_zero_of_dvd hd)).symm)
  have h2_unit : IsUnit (2 : ZMod (5 ^ k)) := by
    refine (ZMod.isUnit_iff_coprime 2 (5 ^ k)).mpr ?_
    exact coprime_two_pow_p (by decide : 5 % 2 = 1)
  have hinj : Set.InjOn (fun j : ℕ => mul2PowP 5 k j r) (Finset.range D) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hlt1 : j₁ < D := Finset.mem_range.mp hj₁
    have hlt2 : j₂ < D := Finset.mem_range.mp hj₂
    have hcong : ∀ a b : ℕ, a ≤ b → b < D → mul2PowP 5 k a r = mul2PowP 5 k b r → a = b := by
      intro a b hab hbD hmeq
      have hz : ((mul2PowP 5 k a r : ℕ) : ZMod (5 ^ k)) =
          ((mul2PowP 5 k b r : ℕ) : ZMod (5 ^ k)) := by rw [hmeq]
      have hz' : (2 : ZMod (5 ^ k)) ^ a * (r : ZMod (5 ^ k)) =
          (2 : ZMod (5 ^ k)) ^ b * (r : ZMod (5 ^ k)) := by
        simpa [mul2PowP, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] using hz
      have hpow_eq : (2 : ZMod (5 ^ k)) ^ a = (2 : ZMod (5 ^ k)) ^ b :=
        hr_unit.mul_right_cancel hz'
      have hsplit : (2 : ZMod (5 ^ k)) ^ a * (2 : ZMod (5 ^ k)) ^ (b - a) =
          (2 : ZMod (5 ^ k)) ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hpow_eq]
      have hpow1 : (2 : ZMod (5 ^ k)) ^ (b - a) = 1 :=
        (h2_unit.pow a).mul_left_cancel hsplit
      have hdvd : D ∣ b - a := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total j₁ j₂ with h | h
    · exact hcong j₁ j₂ h hlt2 heq
    · exact (hcong j₂ j₁ h hlt1 heq.symm).symm
  have hsub : (Finset.range D).image (fun j : ℕ => mul2PowP 5 k j r) ⊆ coprimeModP 5 k := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact mul2PowP_mem (by decide) (by decide) hr
  have hcard : ((Finset.range D).image (fun j : ℕ => mul2PowP 5 k j r)).card =
      (coprimeModP 5 k).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range,
      card_coprimeModP_eq_totient (by decide) hk]
  have himg_eq : (Finset.range D).image (fun j : ℕ => mul2PowP 5 k j r) = coprimeModP 5 k :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hs_mem : s ∈ (Finset.range D).image (fun j : ℕ => mul2PowP 5 k j r) := himg_eq ▸ hs
  rcases Finset.mem_image.mp hs_mem with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_range.mp hj, hjeq⟩

/-! ## 3. Exact One-Step Normalised Kernel, Full Reachability, & Critical Non-Subinvariance -/

/-- Exact one-step normalised transition kernel `K_{m₀, c}(α; r, u)` for `p = 5`. -/
def p5StepKernel (m₀ : ℕ) (c : ℤ) (α : ℝ) (r u : ℕ) : ℝ :=
  klCycleSum 5 c (m₀ + 1) α (fun v => if v = u then 1 else 0) r / kirchhoffLamP 5 α

private lemma dualCP_indicator_eq {p : ℕ} {c : ℤ} {k u s : ℕ}
    (hu : u ∈ coprimeModP p (k - 1)) :
    dualCP p c k (fun v => if v = u then 1 else 0) s =
      if oddChildModP p c k u = s then 1 else 0 := by
  unfold dualCP
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv; simp [hv]
  · intro hnot; exact absurd hu hnot

/-- Exact linear expansion of the normalised `klCycleSum` in terms of `p5StepKernel`. -/
theorem klCycleSum_norm_eq_sum_p5StepKernel :
    ∀ m₀ ≥ 1, ∀ c : ℤ, ∀ α > 0, ∀ f : ℕ → ℝ, ∀ r : ℕ,
      klCycleSum 5 c (m₀ + 1) α f r / kirchhoffLamP 5 α =
        ∑ u ∈ coprimeModP 5 m₀, p5StepKernel m₀ c α r u * f u := by
  intro m₀ _hm₀ c α _hα f r
  unfold p5StepKernel klCycleSum
  set D := Nat.totient (5 ^ (m₀ + 1))
  have hsub : m₀ + 1 - 1 = m₀ := Nat.add_sub_cancel m₀ 1
  have hdual_exp : ∀ s : ℕ,
      dualCP 5 c (m₀ + 1) f s =
        ∑ u ∈ coprimeModP 5 m₀,
          dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) s * f u := by
    intro s
    calc dualCP 5 c (m₀ + 1) f s
        = ∑ u ∈ coprimeModP 5 m₀, if oddChildModP 5 c (m₀ + 1) u = s then f u else 0 := by
            unfold dualCP; rw [hsub]
      _ = ∑ u ∈ coprimeModP 5 m₀,
            dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) s * f u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' : u ∈ coprimeModP 5 (m₀ + 1 - 1) := hsub.symm ▸ hu
            rw [dualCP_indicator_eq hu']
            split_ifs <;> ring
  have hsum_swap :
      (∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
          dualCP 5 c (m₀ + 1) f (mul2PowP 5 (m₀ + 1) j r)) =
      ∑ u ∈ coprimeModP 5 m₀,
        (∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
            dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP 5 (m₀ + 1) j r)) *
          f u := by
    have hstep : ∀ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
          dualCP 5 c (m₀ + 1) f (mul2PowP 5 (m₀ + 1) j r) =
        ∑ u ∈ coprimeModP 5 m₀,
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
            dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP 5 (m₀ + 1) j r)) *
          f u := fun j _ => by
      rw [hdual_exp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  have h5r : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  dsimp only
  rw [h5r, hsum_swap, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- Strict one-step full-unit reachability for `p = 5`, every `c` with `5 ∤ c`, every `m₀ ≥ 1`,
and every `α > 0`. -/
theorem p5_one_step_full_unit_reachability :
    ∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0,
      ∀ r ∈ coprimeModP 5 (m₀ + 1), ∀ u ∈ coprimeModP 5 m₀,
        0 < p5StepKernel m₀ c α r u := by
  intro m₀ hm₀ c hc α hα r hr u hu
  have hlam_pos : 0 < kirchhoffLamP 5 α := kirchhoffLamP_pos (by decide) hα
  set D := Nat.totient (5 ^ (m₀ + 1))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide : 0 < 5) (m₀ + 1))
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  set s := oddChildModP 5 c (m₀ + 1) u
  have hs_mem : s ∈ coprimeModP 5 (m₀ + 1) :=
    oddChildModP_mem (by decide) (by decide) hc (by omega)
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ :=
    mul2PowP_five_surjective_on_units (m₀ + 1) (by omega) r hr s hs_mem
  have hu' : u ∈ coprimeModP 5 (m₀ + 1 - 1) := by simpa only [Nat.add_sub_cancel] using hu
  have hterm_nn : ∀ j ∈ Finset.range D,
      0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
        dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP 5 (m₀ + 1) j r) := by
    intro j _
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _)) (dualCP_nonneg (fun v _ => by split_ifs <;> norm_num) _)
  have hterm_pos :
      0 < (2 : ℝ) ^ (-((j₀ : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
        dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP 5 (m₀ + 1) j₀ r) := by
    rw [hj₀_eq, dualCP_indicator_eq hu']
    simp only [s, ↓reduceIte, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hsum_pos :
      0 < ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
          dualCP 5 c (m₀ + 1) (fun v => if v = u then 1 else 0) (mul2PowP 5 (m₀ + 1) j r) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hj₀_lt))
  unfold p5StepKernel klCycleSum
  have h5r : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  rw [h5r]
  exact div_pos (mul_pos (inv_pos.mpr hden_pos) hsum_pos) hlam_pos

/-- Exclusion of every proper nonempty backward-trapped unit subshift for `p = 5`, `5 ∤ c`. -/
theorem p5_no_proper_backward_trapped_subshift :
    ∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0,
      ∀ S ⊆ coprimeModP 5 m₀, S.Nonempty → S ≠ coprimeModP 5 m₀ →
        ∀ r ∈ coprimeModP 5 (m₀ + 1), ∃ u ∈ coprimeModP 5 m₀ \ S,
          0 < p5StepKernel m₀ c α r u := by
  intro m₀ hm₀ c hc α hα S hS_sub _hS_ne hS_neq r hr
  have hdiff_ne : (coprimeModP 5 m₀ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS_neq (Finset.Subset.antisymm hS_sub hsub)
  obtain ⟨u, hu⟩ := hdiff_ne
  exact ⟨u, hu, p5_one_step_full_unit_reachability m₀ hm₀ c hc α hα r hr u
    (Finset.mem_sdiff.mp hu).1⟩

private lemma p5_normalizedSyracuseDensity_pos_all :
    ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ,
      ∀ r ∈ coprimeModP 5 (1 + M), 0 < normalizedSyracuseDensity 5 c α M r := by
  intro c hc α hα M
  induction M with
  | zero =>
      intro _ _
      simp [normalizedSyracuseDensity, klLiftIter]
  | succ M ih =>
      intro r hr
      have hlam_pos : 0 < kirchhoffLamP 5 α := kirchhoffLamP_pos (by decide) hα
      have hstep : normalizedSyracuseDensity 5 c α (M + 1) r =
          klCycleSum 5 c (1 + M + 1) α (normalizedSyracuseDensity 5 c α M) r /
            kirchhoffLamP 5 α := by
        unfold normalizedSyracuseDensity
        have heq_f : (fun u => klLiftIter 5 c α 1 (fun _ => 1) M u / (kirchhoffLamP 5 α) ^ M) =
            fun u => ((kirchhoffLamP 5 α) ^ M)⁻¹ * klLiftIter 5 c α 1 (fun _ => 1) M u := by
          funext u; ring
        rw [heq_f, klCycleSum_const_mul]
        change klCycleSum 5 c (1 + M + 1) α (klLiftIter 5 c α 1 (fun _ => 1) M) r /
            (kirchhoffLamP 5 α) ^ (M + 1) =
          (((kirchhoffLamP 5 α) ^ M)⁻¹ *
            klCycleSum 5 c (1 + M + 1) α (klLiftIter 5 c α 1 (fun _ => 1) M) r) /
            kirchhoffLamP 5 α
        rw [pow_succ]
        field_simp [hlam_pos.ne']
      rw [hstep, klCycleSum_norm_eq_sum_p5StepKernel (1 + M) (by omega) c α hα]
      refine Finset.sum_pos (fun u hu => ?_) (coprimeModP_nonempty (by decide) (by omega))
      exact mul_pos (p5_one_step_full_unit_reachability (1 + M) (by omega) c hc α hα r hr u hu)
        (ih u hu)

/-- Strict positivity of `minSyracuseDensity 5 c α M` for every `c` with `5 ∤ c`, `α > 0`,
and `M : ℕ`. -/
theorem p5_minSyracuseDensity_pos_all :
    ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 5 c α M := by
  intro c hc α hα M
  rw [minSyracuseDensity_eq_inf' (by decide : Nat.Prime 5), Finset.lt_inf'_iff]
  exact p5_normalizedSyracuseDensity_pos_all c hc α hα M

/-- At the critical twin root `s_*(5)`, `λ_5(s_*(5)) = 1`, so `TMinSubinvariant 5 c k (twinRootS 5)`
fails universally for every `c` with `5 ∤ c` and every `k ≥ 2`. -/
theorem p5_twin_kirchhoff_lam_eq_one_and_not_tmin :
    kirchhoffLamP 5 (twinRootS 5) = 1 ∧
      (∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ k ≥ 2, ¬ TMinSubinvariant 5 c k (twinRootS 5)) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hden_pos : 0 < (2 : ℝ) ^ twinRootS 5 - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs.1)
  have hlam_eq : kirchhoffLamP 5 (twinRootS 5) = 1 := by
    unfold kirchhoffLamP
    have hnum : (5 : ℝ) ^ (twinRootS 5 - 1) = (2 : ℝ) ^ twinRootS 5 - 1 := by
      simpa using hs.2.2.1.symm
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, hnum, div_self hden_pos.ne']
  refine ⟨hlam_eq, fun c hc k hk => ?_⟩
  exact (not_tmin_subinvariant_of_kirchhoff_lam_le_one (p := 5) (by decide) (by decide) hc hk
    hs.1 hlam_eq.le).1

/-! ## 4. Explicit Non-Vacuity Witnesses (`m₀ = 1`, `c = 1`, `α = twinRootS 5`) -/

/-- Explicit non-vacuity witness instantiating Pillar 1 at `m₀ = 1`, `c = 1`, `α = twinRootS 5`. -/
theorem p5_reachability_nonvacuity_witness :
    let _ : NeZero (5 ^ 2) := ⟨pow_ne_zero 2 (by decide)⟩
    orderOf (2 : ZMod (5 ^ 2)) = 20 ∧
    ordTwoModPow 5 2 (by decide) = 20 ∧
    0 < p5StepKernel 1 1 (twinRootS 5) 1 1 ∧
    (∃ u ∈ coprimeModP 5 1 \ ({1} : Finset ℕ), 0 < p5StepKernel 1 1 (twinRootS 5) 1 u) ∧
    0 < minSyracuseDensity 5 1 (twinRootS 5) 1 := by
  let _ : NeZero (5 ^ 2) := ⟨pow_ne_zero 2 (by decide)⟩
  have hord := orderOf_two_zmod_five_pow 2 (by decide)
  have hs0 : 0 < twinRootS 5 := (twinRoot_spec (p := 5) (by decide)).1
  have hr_mem : 1 ∈ coprimeModP 5 2 := coprimeModP_mem_iff.mpr (by decide)
  have hu_mem : 1 ∈ coprimeModP 5 1 := coprimeModP_mem_iff.mpr (by decide)
  have hsub : ({1} : Finset ℕ) ⊆ coprimeModP 5 1 :=
    Finset.singleton_subset_iff.mpr hu_mem
  have hneq : ({1} : Finset ℕ) ≠ coprimeModP 5 1 := by
    intro heq
    have h2 : 2 ∈ coprimeModP 5 1 := coprimeModP_mem_iff.mpr (by decide)
    rw [← heq] at h2
    simp at h2
  refine ⟨by simpa using hord.1, by simpa using hord.2,
    p5_one_step_full_unit_reachability 1 le_rfl 1 (by decide) (twinRootS 5) hs0 1 hr_mem 1 hu_mem,
    p5_no_proper_backward_trapped_subshift 1 le_rfl 1 (by decide) (twinRootS 5) hs0
      {1} hsub (Finset.singleton_nonempty 1) hneq 1 hr_mem,
    p5_minSyracuseDensity_pos_all 1 (by decide) (twinRootS 5) hs0 1⟩

end

end CollatzAnalytic

/- APAF Bioinformatics | P5TwinFullUnitReachabilityBase.lean | Approved | 2026-12-31 -/
