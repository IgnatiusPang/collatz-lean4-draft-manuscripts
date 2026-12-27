/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore

/-!
# Relative-Fibre Ratio Monotonicity & General-`p` `mod p^2` Prefix Tax (`SB #690` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
structural foundations across odd primes `p ≥ 3` and `α > 0`:
1. Active-coset helpers, `statSyracuseDensity` support off `activeTwoCoset`, and positivity
   when `orderOf (2 : ZMod (p^2)) = p * (p - 1)`.
2. Relative-fibre ratio `H_m(u) / H_{m - d}(u mod p^{m - d + 1})`, exact finite-period
   convex-combination identity, and monotonicity `r_d(m) ≤ r_d(m + 1)`, `R_d(m + 1) ≤ R_d(m)`.
3. Exact covering set `bCoverSet p M S`, general-`p` `mod p^2` prefix-tax `k₁ ≥ 2 ord_p(2)`,
   `p = 3` (`7 mod 9`, `5 mod 9`, `25 mod 27` double tax) & `p = 5` (`11 mod 25`) instantiations,
   dead-class hole reduction, and `REQ-06` `mod 9` consecutive-level disjointness.
-/

namespace CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase

/-! ## 1. Active-Coset Helpers & `statSyracuseDensity` Support / Positivity -/

lemma not_dvd_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ ((p : ℤ) ∣ (1 : ℤ)) :=
  fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)

lemma mul2PowP_mod_dvd_pub {p m k : ℕ} (hmk : m ≤ k) (j r : ℕ) :
    mul2PowP p k j r % p ^ m = mul2PowP p m j (r % p ^ m) := by
  unfold mul2PowP; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hmk), Nat.mul_mod_mod]

lemma oddChildModP_inj_on_range {p k r₁ r₂ : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hr₁ : r₁ < p ^ (k - 1)) (hr₂ : r₂ < p ^ (k - 1))
    (heq : oddChildModP p c k r₁ = oddChildModP p c k r₂) : r₁ = r₂ := by
  have h1 := two_mul_oddChildModP_modEq_bm (p := p) (k := k) (u := r₁) (c := c) hp hp_odd
  have h2 := two_mul_oddChildModP_modEq_bm (p := p) (k := k) (u := r₂) (c := c) hp hp_odd
  rw [heq] at h1
  rcases Int.modEq_iff_dvd.mp (h1.symm.trans h2) with ⟨q, hq⟩
  have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ'] : p ^ k = p * p ^ (k - 1))
  rw [hpk] at hq
  have hsub : (r₂ : ℤ) - (r₁ : ℤ) = ((p ^ (k - 1) : ℕ) : ℤ) * q :=
    mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (by linarith)
  have hnat : r₁ % p ^ (k - 1) = r₂ % p ^ (k - 1) :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, hsub⟩)
  rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hnat

lemma activeTwoCoset_nonempty {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    (activeTwoCoset p 1 k).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨?_, ?_⟩, 0,
    Finset.mem_range.mpr (orderOf_two_mod_p_pos hp hp_odd), by simp⟩⟩
  · have := Nat.pow_le_pow_right hp.pos hk; rw [pow_one] at this; have := hp.two_le; omega
  · have := hp.two_le; rw [Nat.mod_eq_of_lt (by omega : 1 < p)]; decide

lemma mem_activeTwoCoset_mod_iff {p m k r : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (_hmk : m ≤ k)
    (hr : r ∈ coprimeModP p k) :
    r ∈ activeTwoCoset p 1 k ↔ r % p ^ m ∈ activeTwoCoset p 1 m := by
  have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
  have hr_mod : r % p ^ m ∈ coprimeModP p m := coprimeModP_mem_iff.mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos m), by
      rw [Nat.mod_mod_of_dvd r hdvd]; exact (coprimeModP_mem_iff.mp hr).2⟩
  have hmodp : ((r % p ^ m : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
    exact_mod_cast (Nat.mod_modEq r (p ^ m)).of_dvd hdvd
  simp only [activeTwoCoset, Finset.mem_filter, hr, hr_mod, true_and]
  exact exists_congr fun j => and_congr_right fun _ =>
    ⟨fun h => hmodp.trans h, fun h => hmodp.symm.trans h⟩

lemma activeTwoCoset_eq_coprimeModP_of_prim {p k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    activeTwoCoset p 1 k = coprimeModP p k := by
  have : Fact p.Prime := ⟨hp⟩
  ext r; simp only [activeTwoCoset, Finset.mem_filter, and_iff_left_iff_imp]
  intro hr
  have hrp : r % p ≠ 0 := by
    have := (coprimeModP_mem_iff.mp hr).2
    simpa [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : k ≠ 0))] using this
  have hrz_ne : (r : ZMod p) ≠ 0 := fun h =>
    hrp (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff r p).mp h))
  have h2z_ne : (2 : ZMod p) ≠ 0 := fun h => by
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd (by
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
    omega
  let S : Finset (ZMod p) := (Finset.range (p - 1)).image (fun j => (2 : ZMod p) ^ j)
  have hinj : Set.InjOn (fun j => (2 : ZMod p) ^ j) (Finset.range (p - 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < orderOf (2 : ZMod p) := by rw [hprim]; exact Finset.mem_range.mp hi
    have hj' : j < orderOf (2 : ZMod p) := by rw [hprim]; exact Finset.mem_range.mp hj
    have hstep : ∀ a b : ℕ, a < b → b < orderOf (2 : ZMod p) →
        (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → False := fun a b hab hb heq' => by
      have hpow : (2 : ZMod p) ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a h2z_ne) <| by
        rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one]; exact heq'.symm
      exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)) (by omega)
    by_contra hne
    exact (Nat.lt_or_gt_of_ne hne).elim (fun h => hstep i j h hj' heq)
      (fun h => hstep j i h hi' heq.symm)
  have hS_eq : S = Finset.univ.erase (0 : ZMod p) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨pow_ne_zero j h2z_ne, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p,
          Finset.card_image_of_injOn hinj, Finset.card_range]
  rcases Finset.mem_image.mp (hS_eq ▸ Finset.mem_erase.mpr ⟨hrz_ne, Finset.mem_univ _⟩) with ⟨j, hj, hjeq⟩
  refine ⟨j, by rw [hprim]; exact hj, (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_⟩
  push_cast; simpa using hjeq.symm

lemma statSyracuseDensity_eq_zero_off_active {p m r : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + m)) (hdead : r ∉ activeTwoCoset p 1 (1 + m)) :
    statSyracuseDensity p 1 α m r = 0 := by
  have hc1 := not_dvd_one_of_prime hp
  cases m with
  | zero =>
      have hm := statSyracuseDensity_martingale (p := p) (M := 0) (u := r) (c := 1) (α := α)
        hp hp_odd hc1 hα hr
      rw [← hm, Finset.sum_eq_zero fun s hs => ?_, mul_zero]
      have himg := liftFiber_eq_image hp (B := 1) le_rfl (by simpa using hr)
      rw [himg] at hs; rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
      have hmem : r + j * p ∈ coprimeModP p 2 := by
        have := lift_mem_coprimeModP hp (k := 2) (by decide) (by simpa using hr) (Finset.mem_range.mp hj)
        simpa [pow_one] using this
      rw [pow_one]
      refine statSyracuseDensity_eq_zero_of_not_mem_activeTwoCoset hp hp_odd hc1 hα hmem fun ha => hdead ?_
      have hmod := (mem_activeTwoCoset_mod_iff hp le_rfl (by decide : 1 ≤ 2) hmem).mp ha
      have heq : (r + j * p) % p ^ 1 = r := by
        rw [pow_one, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by simpa [pow_one] using (coprimeModP_mem_iff.mp hr).1)]
      rw [heq] at hmod; exact hmod
  | succ m => exact statSyracuseDensity_eq_zero_of_not_mem_activeTwoCoset hp hp_odd hc1 hα hr hdead

lemma statSeedModP_pos_of_orderOf_eq {p u : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hu : u ∈ coprimeModP p 1) :
    0 < statSeedModP p 1 α u := by
  have hc1 := not_dvd_one_of_prime hp
  have hord2 := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord 2 (by decide)
  have hlam := kirchhoffLamP_pos hp hα
  unfold statSeedModP
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  refine mul_pos (by positivity) (Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.mpr hp.pos⟩)
  have hmem : u + j * p ∈ coprimeModP p 2 := by
    have := lift_mem_coprimeModP hp (k := 2) (by decide) (by simpa using hu) (Finset.mem_range.mp hj)
    simpa [pow_one] using this
  unfold normalizedSyracuseDensity; refine div_pos ?_ (pow_pos hlam 1)
  change 0 < klCycleSum p 1 2 α (fun _ => 1) (u + j * p)
  rw [klCycleSum_eq_sum_klMatrixCoeff]
  exact Finset.sum_pos (fun v hv => by
    rw [mul_one]
    exact klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1 (by decide) hα hord2 hmem hv)
    (coprimeModP_nonempty hp le_rfl)

lemma statSyracuseDensity_pos_of_orderOf_eq {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ m : ℕ, ∀ r ∈ coprimeModP p (1 + m), 0 < statSyracuseDensity p 1 α m r := by
  have hc1 := not_dvd_one_of_prime hp
  have hlam := kirchhoffLamP_pos hp hα
  intro m; induction m with
  | zero => intro r hr; rw [statSyracuseDensity_zero]; exact statSeedModP_pos_of_orderOf_eq hp hp_odd hα hord (by simpa using hr)
  | succ m ih =>
      intro r hr
      have hord_k := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord (1 + m + 1) (by omega)
      rw [statSyracuseDensity_succ, klCycleSum_eq_sum_klMatrixCoeff]
      refine div_pos (Finset.sum_pos (fun v hv => mul_pos ?_ (ih v (by simpa using hv)))
        (coprimeModP_nonempty hp (by omega))) hlam
      exact klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1 (by omega) hα hord_k hr hv

/-! ## 2. Relative-Fibre Ratio, Convex-Combination Identity & Monotonicity (`Theorem 1`) -/

/-- Relative-fibre ratio `H_m(u) / H_{m - d}(u mod p^{m - d + 1})` (`H_m = statSyracuseDensity`). -/
def relFibreRatio (p : ℕ) (α : ℝ) (d m u : ℕ) : ℝ :=
  statSyracuseDensity p 1 α m u / statSyracuseDensity p 1 α (m - d) (u % p ^ (1 + (m - d)))

/-- Minimum relative-fibre ratio `r_d(m)` over `activeTwoCoset p 1 (1 + m)`. -/
def relFibreMin (p : ℕ) (α : ℝ) (d m : ℕ) : ℝ :=
  if h : (activeTwoCoset p 1 (1 + m)).Nonempty then
    (activeTwoCoset p 1 (1 + m)).inf' h (relFibreRatio p α d m)
  else 0

/-- Maximum relative-fibre ratio `R_d(m)` over `activeTwoCoset p 1 (1 + m)`. -/
def relFibreMax (p : ℕ) (α : ℝ) (d m : ℕ) : ℝ :=
  if h : (activeTwoCoset p 1 (1 + m)).Nonempty then
    (activeTwoCoset p 1 (1 + m)).sup' h (relFibreRatio p α d m)
  else 0

lemma relFibreMin_eq_inf' {p d m : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    relFibreMin p α d m =
      (activeTwoCoset p 1 (1 + m)).inf' (activeTwoCoset_nonempty hp hp_odd (by omega))
        (relFibreRatio p α d m) := dite_eq_left (activeTwoCoset_nonempty hp hp_odd (by omega))

lemma relFibreMax_eq_sup' {p d m : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    relFibreMax p α d m =
      (activeTwoCoset p 1 (1 + m)).sup' (activeTwoCoset_nonempty hp hp_odd (by omega))
        (relFibreRatio p α d m) := dite_eq_left (activeTwoCoset_nonempty hp hp_odd (by omega))

lemma relFibreMin_le_ratio {p d m u : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hu : u ∈ activeTwoCoset p 1 (1 + m)) :
    relFibreMin p α d m ≤ relFibreRatio p α d m u := by
  rw [relFibreMin_eq_inf' hp hp_odd]; exact Finset.inf'_le _ hu

lemma ratio_le_relFibreMax {p d m u : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hu : u ∈ activeTwoCoset p 1 (1 + m)) :
    relFibreRatio p α d m u ≤ relFibreMax p α d m := by
  rw [relFibreMax_eq_sup' hp hp_odd]; exact Finset.le_sup' _ hu

lemma dualCP_lift_compat_pub {p : ℕ} {c : ℤ} {m k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ m) (hmk : m + 1 < k) (f : ℕ → ℝ)
    {s : ℕ} (hs : s ∈ coprimeModP p k) :
    dualCP p c k (fun r => f (r % p ^ m)) s =
      dualCP p c (m + 1) f (s % p ^ (m + 1)) := by
  have hmod_child : ∀ r : ℕ, oddChildModP p c k r % p ^ (m + 1) = oddChildModP p c (m + 1) (r % p ^ m) := by
    intro r
    have h1 := (two_mul_oddChildModP_modEq_bm (p := p) (k := k) (u := r) (c := c) hp hp_odd).of_dvd
      (show ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) by exact_mod_cast Nat.pow_dvd_pow p hmk.le)
    have h2 := two_mul_oddChildModP_modEq_bm (p := p) (k := m + 1) (u := r % p ^ m) (c := c) hp hp_odd
    have hpr : (p : ℤ) * (r : ℤ) + c ≡ (p : ℤ) * ((r % p ^ m : ℕ) : ℤ) + c [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
      have hd : (r : ℤ) = ((r % p ^ m : ℕ) : ℤ) + ((p ^ m : ℕ) : ℤ) * ((r / p ^ m : ℕ) : ℤ) := by
        exact_mod_cast (by linarith [Nat.div_add_mod r (p ^ m)] : r = r % p ^ m + p ^ m * (r / p ^ m))
      have hpZ : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_succ' p m
      exact Int.modEq_iff_dvd.mpr ⟨-((r / p ^ m : ℕ) : ℤ), by rw [hd, hpZ]; ring⟩
    rcases Int.modEq_iff_dvd.mp ((h1.trans hpr).trans h2.symm) with ⟨q, hq⟩
    have hcop2 : IsCoprime ((p ^ (m + 1) : ℕ) : ℤ) (2 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (coprime_two_pow_p hp_odd).symm
    have hnat : oddChildModP p c k r % p ^ (m + 1) = oddChildModP p c (m + 1) (r % p ^ m) % p ^ (m + 1) :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop2.dvd_of_dvd_mul_left ⟨q, by linarith⟩))
    have hlt : oddChildModP p c (m + 1) (r % p ^ m) < p ^ (m + 1) := by
      have hpos : (0 : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (m + 1)
      have hcm := oddChildModP_cast_eq c hp (r % p ^ m) (k := m + 1)
      exact_mod_cast (hcm.symm ▸ Int.emod_lt_of_pos _ hpos)
    rwa [Nat.mod_eq_of_lt hlt] at hnat
  have hsh_iff : s ∈ oddChildLevel2Shell p c (k - 1) ↔ s % p ^ (m + 1) ∈ oddChildLevel2Shell p c m := by
    have hs_m : s % p ^ (m + 1) ∈ coprimeModP p (m + 1) := coprimeModP_mem_iff.mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
        rw [Nat.mod_mod_of_dvd s (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hs).2⟩
    rw [two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd (by rwa [show k - 1 + 1 = k by omega]),
        two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd hs_m]
    have hmod2 : ((s % p ^ (m + 1) : ℕ) : ℤ) ≡ (s : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      exact_mod_cast (Nat.mod_modEq s (p ^ (m + 1))).of_dvd (Nat.pow_dvd_pow p (by omega : 2 ≤ m + 1))
    have hmod1 : ((s % p ^ (m + 1) : ℕ) : ℤ) ≡ (s : ℤ) [ZMOD (p : ℤ)] :=
      hmod2.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))
    exact and_congr ⟨fun h => (hmod1.mul_left 2).trans h, fun h => (hmod1.symm.mul_left 2).trans h⟩
      (not_congr ⟨fun h => (hmod2.mul_left 2).trans h, fun h => (hmod2.symm.mul_left 2).trans h⟩)
  by_cases hsh : s ∈ oddChildLevel2Shell p c (k - 1)
  · have hsh_m := hsh_iff.mp hsh
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc (by omega : 1 ≤ k - 1)).1] at hsh
    rcases Finset.mem_image.mp hsh with ⟨r₀, hr₀, heq⟩
    have hEq_k : k - 1 + 1 = k := by omega
    rw [hEq_k] at heq
    have hm_eq := hmod_child r₀; rw [heq] at hm_eq
    have hr₀_m : r₀ % p ^ m ∈ coprimeModP p m := coprimeModP_mem_iff.mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos m), by
        rw [Nat.mod_mod_of_dvd r₀ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr₀).2⟩
    unfold dualCP; rw [show m + 1 - 1 = m by omega]
    rw [Finset.sum_eq_single r₀ (fun r hr hne => by
          split_ifs with h
          · exact absurd (oddChildModP_inj_on_range hp hp_odd (by omega)
              (coprimeModP_mem_iff.mp hr).1 (coprimeModP_mem_iff.mp hr₀).1 (h.trans heq.symm)) hne
          · rfl) (fun hn => absurd hr₀ hn), ite_eq_left heq,
        Finset.sum_eq_single (r₀ % p ^ m) (fun r hr hne => by
          split_ifs with h
          · exact absurd (oddChildModP_inj_on_range hp hp_odd (by omega)
              (by simpa using (coprimeModP_mem_iff.mp hr).1) (by simpa using (coprimeModP_mem_iff.mp hr₀_m).1)
              (h.trans hm_eq)) hne
          · rfl) (fun hn => absurd hr₀_m hn), ite_eq_left hm_eq.symm]
  · have hsh_m : s % p ^ (m + 1) ∉ oddChildLevel2Shell p c m := fun h => hsh (hsh_iff.mpr h)
    have hz : ∀ j f' t, 2 ≤ j → t ∉ oddChildLevel2Shell p c (j - 1) → dualCP p c j f' t = 0 := by
      intro j f' t hj ht; unfold dualCP; refine Finset.sum_eq_zero fun r hr => ?_
      split_ifs with h
      · exact absurd (by
          rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc (by omega : 1 ≤ j - 1)).1]
          exact Finset.mem_image.mpr ⟨r, hr, by simpa [show j - 1 + 1 = j by omega] using h⟩) ht
      · rfl
    rw [hz k _ s (by omega) hsh, hz (m + 1) f _ (by omega) (by simpa using hsh_m)]

/-- Exact finite-period convex-combination identity for `H_{m + 1}(u) / H_{m + 1 - d}(u₀)`
(valid for every odd prime `p ≥ 3`, `α > 0`, `1 ≤ d ≤ m`, and active `u`). -/
theorem relFibreRatio_convex_comb {p d m u : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hd : 1 ≤ d) (hdm : d ≤ m)
    (hu : u ∈ coprimeModP p (1 + (m + 1)))
    (hden : 0 < statSyracuseDensity p 1 α (m + 1 - d) (u % p ^ (1 + (m + 1 - d))))
    (hpos₀ : ∀ v ∈ activeTwoCoset p 1 (1 + (m - d)),
      0 < statSyracuseDensity p 1 α (m - d) v) :
    let m₀ := m - d; let K := 1 + m + 1; let K₀ := 1 + m₀ + 1
    let Φ := Nat.totient (p ^ K); let u₀ := u % p ^ K₀
    let wt : ℕ → ℝ := fun j =>
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ *
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
        dualCP p 1 K₀ (statSyracuseDensity p 1 α m₀) (mul2PowP p K₀ j u₀) /
        statSyracuseDensity p 1 α (m₀ + 1) u₀
    let ratioJ : ℕ → ℝ := fun j =>
      ∑ r ∈ coprimeModP p (1 + m),
        if oddChildModP p 1 K r = mul2PowP p K j u then relFibreRatio p α d m r else 0
    (∀ j ∈ Finset.range Φ, 0 ≤ wt j) ∧
    (∑ j ∈ Finset.range Φ, wt j = 1) ∧
    relFibreRatio p α d (m + 1) u = ∑ j ∈ Finset.range Φ, wt j * ratioJ j := by
  have hc1 := not_dvd_one_of_prime hp
  set m₀ := m - d; set K := 1 + m + 1; set K₀ := 1 + m₀ + 1
  set Φ := Nat.totient (p ^ K); set u₀ := u % p ^ K₀
  have hm_eq : m + 1 - d = m₀ + 1 := by omega
  have hden' : 0 < statSyracuseDensity p 1 α (m₀ + 1) u₀ := by
    rw [hm_eq, show 1 + (m₀ + 1) = K₀ by omega] at hden; exact hden
  have h1q_pos : 0 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := mul_pos (Nat.cast_pos.mpr hp.pos)
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)])
  have hΦ_pos : 0 < Φ := Nat.totient_pos.mpr (pow_pos hp.pos K)
  have hinv_pos : 0 < (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ := inv_pos.mpr <| by
    have hΦr : (0 : ℝ) < (Φ : ℝ) := by exact_mod_cast hΦ_pos
    have hneg : -((Φ : ℕ) : ℝ) * α < 0 := by nlinarith
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg]
  have hsum_eq : ∀ f : ℕ → ℝ, klCycleSum p 1 K α f u / kirchhoffLamP p α =
      ∑ j ∈ Finset.range Φ, (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
        (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
        dualCP p 1 K f (mul2PowP p K j u) := fun f => by
    have hlam := half_p_rpow_div_kirchhoffLamP hp hα
    unfold klCycleSum; rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ *
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p 1 K f (mul2PowP p K j u) /
            kirchhoffLamP p α)
        = (((p : ℝ) / 2) ^ α / kirchhoffLamP p α) * (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ *
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * dualCP p 1 K f (mul2PowP p K j u) := by ring
      _ = _ := by rw [hlam]
  have hcompat_j : ∀ j : ℕ,
      dualCP p 1 K (fun r => statSyracuseDensity p 1 α m₀ (r % p ^ (1 + m₀))) (mul2PowP p K j u) =
        dualCP p 1 K₀ (statSyracuseDensity p 1 α m₀) (mul2PowP p K₀ j u₀) := fun j => by
    rw [dualCP_lift_compat_pub hp hp_odd hc1 (m := 1 + m₀) (k := K) (by omega) (by omega) _
      (mul2PowP_mem hp hp_odd hu), mul2PowP_mod_dvd_pub (by omega : K₀ ≤ K) j u]
  refine ⟨fun j _ => div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1q_pos.le hinv_pos.le)
    (Real.rpow_nonneg (by norm_num) _)) (by
      unfold dualCP; rw [show K₀ - 1 = 1 + m₀ by omega]
      exact Finset.sum_nonneg fun r hr => by split_ifs; exact statSyracuseDensity_nonneg_on hp hα hr; exact le_rfl))
    hden'.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have hrew : ∑ j ∈ Finset.range Φ,
        (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ *
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
          dualCP p 1 K₀ (statSyracuseDensity p 1 α m₀) (mul2PowP p K₀ j u₀) =
        ∑ j ∈ Finset.range Φ,
        (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-((Φ : ℕ) : ℝ) * α))⁻¹ *
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
          dualCP p 1 K (fun r => statSyracuseDensity p 1 α m₀ (r % p ^ (1 + m₀))) (mul2PowP p K j u) :=
      Finset.sum_congr rfl fun j _ => congrArg _ (hcompat_j j).symm
    have hl := klCycleSum_lift_compat (p := p) (c := 1) (m := 1 + m₀) (k := K) hp hp_odd hc1
      (by omega) (by omega) hα (statSyracuseDensity p 1 α m₀) (r := u) hu
    rw [show 1 + m₀ + 1 = K₀ by omega] at hl
    rw [hrew, ← hsum_eq, hl, ← show statSyracuseDensity p 1 α (m₀ + 1) u₀ =
        klCycleSum p 1 K₀ α (statSyracuseDensity p 1 α m₀) u₀ / kirchhoffLamP p α by
          rw [statSyracuseDensity_succ, show 1 + m₀ + 1 = K₀ by omega], div_self hden'.ne']
  · unfold relFibreRatio; rw [hm_eq, show 1 + (m₀ + 1) = K₀ by omega]
    change statSyracuseDensity p 1 α (m + 1) u / statSyracuseDensity p 1 α (m₀ + 1) u₀ = _
    rw [statSyracuseDensity_succ, hsum_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    set s := mul2PowP p K j u
    have hterm : dualCP p 1 K (statSyracuseDensity p 1 α m) s =
        dualCP p 1 K (fun r => statSyracuseDensity p 1 α m₀ (r % p ^ (1 + m₀))) s *
          ∑ r ∈ coprimeModP p (1 + m), if oddChildModP p 1 K r = s then relFibreRatio p α d m r else 0 := by
      by_cases hex : ∃ r ∈ coprimeModP p (1 + m), oddChildModP p 1 K r = s
      · rcases hex with ⟨rstar, hrstar, heq⟩
        have huniq : ∀ r ∈ coprimeModP p (1 + m), oddChildModP p 1 K r = s → r = rstar := fun r hr hre =>
          oddChildModP_inj_on_range hp hp_odd (by omega) (coprimeModP_mem_iff.mp hr).1
            (coprimeModP_mem_iff.mp hrstar).1 (hre.trans heq.symm)
        have hdl : ∀ f : ℕ → ℝ, dualCP p 1 K f s = f rstar := fun f => by
          unfold dualCP; rw [show K - 1 = 1 + m by omega, Finset.sum_eq_single rstar
            (fun r hr hne => by split_ifs with h; exact absurd (huniq r hr h) hne; rfl)
            (fun hn => absurd hrstar hn), ite_eq_left heq]
        rw [hdl, hdl, Finset.sum_eq_single rstar
          (fun r hr hne => by split_ifs with h; exact absurd (huniq r hr h) hne; rfl)
          (fun hn => absurd hrstar hn), ite_eq_left heq]
        unfold relFibreRatio; rw [show 1 + (m - d) = 1 + m₀ by omega]
        by_cases ha : rstar % p ^ (1 + m₀) ∈ activeTwoCoset p 1 (1 + m₀)
        · exact (mul_div_cancel₀ _ (hpos₀ _ ha).ne').symm
        · have hrstar_dead : rstar ∉ activeTwoCoset p 1 (1 + m) := fun h =>
            ha ((mem_activeTwoCoset_mod_iff hp (by omega) (by omega) hrstar).mp h)
          have hmod_mem : rstar % p ^ (1 + m₀) ∈ coprimeModP p (1 + m₀) := coprimeModP_mem_iff.mpr
            ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
              rw [Nat.mod_mod_of_dvd rstar (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hrstar).2⟩
          rw [statSyracuseDensity_eq_zero_off_active hp hp_odd hα hrstar hrstar_dead,
              statSyracuseDensity_eq_zero_off_active hp hp_odd hα hmod_mem ha, zero_mul]
      · push Not at hex
        have h0 : ∀ f : ℕ → ℝ, dualCP p 1 K f s = 0 := fun f => by
          unfold dualCP; rw [show K - 1 = 1 + m by omega]
          exact Finset.sum_eq_zero fun r hr => by simp [hex r hr]
        simp [h0]
    rw [hterm, hcompat_j j]
    dsimp only [K, K₀, Φ, u₀, m₀, s]
    unfold relFibreRatio
    ring

/-- **Theorem 1a (`relFibreMin_mono_and_max_anti`):**
Exact monotonicity `r_d(m) ≤ r_d(m + 1)` and antitonicity `R_d(m + 1) ≤ R_d(m)` for all
odd primes `p ≥ 3`, `α > 0`, `1 ≤ d`, and `d ≤ m` (including all `m ≥ d + 1`). -/
theorem relFibreMin_mono_and_max_anti {p d m : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hd : 1 ≤ d) (hdm : d ≤ m)
    (hpos₀ : ∀ v ∈ activeTwoCoset p 1 (1 + (m - d)), 0 < statSyracuseDensity p 1 α (m - d) v)
    (hpos : ∀ v ∈ activeTwoCoset p 1 (1 + (m + 1 - d)), 0 < statSyracuseDensity p 1 α (m + 1 - d) v) :
    relFibreMin p α d m ≤ relFibreMin p α d (m + 1) ∧
    relFibreMax p α d (m + 1) ≤ relFibreMax p α d m := by
  have hc1 := not_dvd_one_of_prime hp
  set m₀ := m - d; set K := 1 + m + 1; set K₀ := 1 + m₀ + 1
  have hm_eq : m + 1 - d = m₀ + 1 := by omega
  have hpw : ∀ (side : Bool) r, r ∈ coprimeModP p (1 + m) →
      if side then relFibreMin p α d m * statSyracuseDensity p 1 α m₀ (r % p ^ (1 + m₀)) ≤
          statSyracuseDensity p 1 α m r
      else statSyracuseDensity p 1 α m r ≤
          relFibreMax p α d m * statSyracuseDensity p 1 α m₀ (r % p ^ (1 + m₀)) := by
    intro side r hr
    by_cases ha : r ∈ activeTwoCoset p 1 (1 + m)
    · have hgt := hpos₀ _ ((mem_activeTwoCoset_mod_iff hp (by omega) (by omega) hr).mp ha)
      cases side
      · have hle := ratio_le_relFibreMax (α := α) (d := d) hp hp_odd ha
        unfold relFibreRatio at hle; rw [show 1 + (m - d) = 1 + m₀ by omega] at hle
        exact (div_le_iff₀ hgt).mp hle
      · have hle := relFibreMin_le_ratio (α := α) (d := d) hp hp_odd ha
        unfold relFibreRatio at hle; rw [show 1 + (m - d) = 1 + m₀ by omega] at hle
        exact (le_div_iff₀ hgt).mp hle
    · have hd0 : r % p ^ (1 + m₀) ∉ activeTwoCoset p 1 (1 + m₀) := fun h =>
        ha ((mem_activeTwoCoset_mod_iff hp (by omega) (by omega) hr).mpr h)
      have hr0 : r % p ^ (1 + m₀) ∈ coprimeModP p (1 + m₀) := coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
          rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩
      cases side <;> simp [statSyracuseDensity_eq_zero_off_active hp hp_odd hα hr ha,
        statSyracuseDensity_eq_zero_off_active hp hp_odd hα hr0 hd0]
  have hlam_pos := kirchhoffLamP_pos hp hα
  constructor
  · rw [relFibreMin_eq_inf' hp hp_odd (m := m + 1)]
    refine Finset.le_inf' _ _ fun u hu => ?_
    have huc := (Finset.mem_filter.mp hu).1
    have hden := hpos _ ((mem_activeTwoCoset_mod_iff hp (by omega) (by omega) huc).mp hu)
    unfold relFibreRatio; refine (le_div_iff₀ hden).mpr ?_
    have h1 := klCycleSum_mono hp hα (k := K) (c := 1) (fun r hr => hpw true r (by simpa [K] using hr)) u
    have hl := klCycleSum_lift_compat (p := p) (c := 1) (m := 1 + m₀) (k := K) hp hp_odd hc1
      (by omega) (by omega) hα (statSyracuseDensity p 1 α m₀) (r := u) huc
    rw [klCycleSum_const_mul, hl] at h1
    rw [hm_eq, show 1 + (m₀ + 1) = K₀ by omega, statSyracuseDensity_succ, statSyracuseDensity_succ,
        show 1 + m₀ + 1 = K₀ by omega, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hlam_pos.le
  · rw [relFibreMax_eq_sup' hp hp_odd (m := m + 1)]
    refine Finset.sup'_le _ _ fun u hu => ?_
    have huc := (Finset.mem_filter.mp hu).1
    have hden := hpos _ ((mem_activeTwoCoset_mod_iff hp (by omega) (by omega) huc).mp hu)
    unfold relFibreRatio; refine (div_le_iff₀ hden).mpr ?_
    have h1 := klCycleSum_mono hp hα (k := K) (c := 1) (fun r hr => hpw false r (by simpa [K] using hr)) u
    have hl := klCycleSum_lift_compat (p := p) (c := 1) (m := 1 + m₀) (k := K) hp hp_odd hc1
      (by omega) (by omega) hα (statSyracuseDensity p 1 α m₀) (r := u) huc
    rw [klCycleSum_const_mul, hl] at h1
    rw [hm_eq, show 1 + (m₀ + 1) = K₀ by omega, statSyracuseDensity_succ, statSyracuseDensity_succ,
        show 1 + m₀ + 1 = K₀ by omega, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hlam_pos.le

/-! ## 3. General-`p` `mod p^2` Prefix-Tax, Hole Reduction & `REQ-06` Disjointness (`Theorem 2`) -/

/-- Exact covering set `B_M(S)` matching `req06_engine.rs` and `SB #681`'s `cumXSlice`. -/
def bCoverSet (p : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | 1, S => if 1 ≤ S then {1} else ∅
  | _ + 2, 0 => ∅
  | M + 2, S + 1 =>
      bCoverSet p (M + 2) S ∪ (bCoverSet p (M + 1) S).image (fun w' => (2 ^ S + p * w') % p ^ (M + 2))

lemma bCoverSet_mono (p : ℕ) : ∀ (M : ℕ) {S₁ S₂ : ℕ}, S₁ ≤ S₂ →
    bCoverSet p M S₁ ⊆ bCoverSet p M S₂
  | 0, _, _, _ => by simp [bCoverSet]
  | 1, S₁, S₂, h => by
      simp only [bCoverSet]; split_ifs <;> first | exact Finset.Subset.rfl | omega | exact Finset.empty_subset _
  | _ + 2, _, _, h => by induction h with | refl => exact Finset.Subset.rfl | step _ ih => exact ih.trans Finset.subset_union_left

lemma bCoverSet_mem_coprime {p M S w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hw : w ∈ bCoverSet p M S) : w % p ≠ 0 := by
  induction M generalizing S w with
  | zero => simp [bCoverSet] at hw
  | succ M _ =>
      cases M with
      | zero =>
          simp only [Nat.zero_add, bCoverSet] at hw; split_ifs at hw
          · simp only [Finset.mem_singleton] at hw; subst hw; rw [Nat.mod_eq_of_lt hp.one_lt]; exact one_ne_zero
          · exact absurd hw (Finset.notMem_empty _)
      | succ M =>
          induction S generalizing w with
          | zero => simp [bCoverSet] at hw
          | succ S ihS =>
              simp only [bCoverSet, Finset.mem_union, Finset.mem_image] at hw
              rcases hw with hprev | ⟨_, _, rfl⟩
              · exact ihS hprev
              · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.add_mul_mod_self_left]
                intro hz
                have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz))
                have := hp.two_le; omega

/-- **Theorem 2.1 (General-`p` `mod p^2` prefix-tax lemma):** `k₁ ≥ 2 * orderOf (2 : ZMod p)`. -/
theorem modP2_prefix_tax_ge_two_mul_ord {p M S k₁ w w' : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hk₁ : 1 ≤ k₁) (hkS : k₁ ≤ S) (hdS : orderOf (2 : ZMod p) ≤ S)
    (hw_mod : (w : ℤ) ≡ (2 : ℤ) ^ (S - orderOf (2 : ZMod p)) [ZMOD ((p ^ 2 : ℕ) : ℤ)])
    (hrep : (w : ℤ) ≡ (2 : ℤ) ^ (S - k₁) + (p : ℤ) * (w' : ℤ) [ZMOD ((p ^ M : ℕ) : ℤ)])
    (hw' : w' ∈ bCoverSet p (M - 1) (S - k₁)) :
    2 * orderOf (2 : ZMod p) ≤ k₁ := by
  set d₁ := orderOf (2 : ZMod p)
  have hcop2 : ∀ n : ℕ, IsCoprime (p : ℤ) ((2 : ℤ) ^ n) := fun n =>
    Int.isCoprime_iff_nat_coprime.mpr ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h; omega).symm.pow_right n)
  have hmod_p : (2 : ℤ) ^ (S - k₁) ≡ (2 : ℤ) ^ (S - d₁) [ZMOD (p : ℤ)] := by
    have h1 := hw_mod.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0) : (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ))
    have h2 : (w : ℤ) ≡ (2 : ℤ) ^ (S - k₁) [ZMOD (p : ℤ)] :=
      (hrep.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : M ≠ 0) : (p : ℤ) ∣ ((p ^ M : ℕ) : ℤ))).trans
        (Int.modEq_iff_dvd.mpr ⟨-(w' : ℤ), by ring⟩)
    exact h2.symm.trans h1
  by_contra hlt; push Not at hlt
  by_cases hlt_d : k₁ < d₁
  · have heq : S - k₁ = (S - d₁) + (d₁ - k₁) := by omega
    rw [heq, pow_add] at hmod_p; rcases Int.modEq_iff_dvd.mp hmod_p with ⟨q, hq⟩
    have hd : (p : ℤ) ∣ ((2 : ℤ) ^ (d₁ - k₁) - 1) := (hcop2 (S - d₁)).dvd_of_dvd_mul_left ⟨-q, by linarith⟩
    have hord_le := orderOf_le_of_two_pow_modEq_one (p := p) (k := d₁ - k₁) (by omega)
      (Int.modEq_iff_dvd.mpr ⟨-(Classical.choose hd), by linarith [Classical.choose_spec hd]⟩)
    omega
  · by_cases heq_d : k₁ = d₁
    · subst heq_d
      rcases Int.modEq_iff_dvd.mp (hw_mod.symm.trans (hrep.of_dvd (by exact_mod_cast Nat.pow_dvd_pow p hM))) with ⟨q, hq⟩
      have hp_dvd : (p : ℤ) ∣ (w' : ℤ) :=
        ⟨q, mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (by push_cast at hq; linarith)⟩
      exact bCoverSet_mem_coprime hp hp_odd hw' (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hp_dvd))
    · have heq : S - d₁ = (S - k₁) + (k₁ - d₁) := by omega
      rw [heq, pow_add] at hmod_p; rcases Int.modEq_iff_dvd.mp hmod_p.symm with ⟨q, hq⟩
      have hd : (p : ℤ) ∣ ((2 : ℤ) ^ (k₁ - d₁) - 1) := (hcop2 (S - k₁)).dvd_of_dvd_mul_left ⟨-q, by linarith⟩
      have hord_le := orderOf_le_of_two_pow_modEq_one (p := p) (k := k₁ - d₁) (by omega)
        (Int.modEq_iff_dvd.mpr ⟨-(Classical.choose hd), by linarith [Classical.choose_spec hd]⟩)
      omega

/-- **Theorem 2.1 instantiations:** `p = 3` (`7 mod 9`, `5 mod 9`) and `p = 5` (`11 mod 25`). -/
theorem modP2_prefix_tax_p3_p5_instantiations :
    (∀ (M S k₁ w w' : ℕ), 2 ≤ M → 1 ≤ k₁ → k₁ ≤ S → 2 ≤ S →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - 2) [ZMOD 9] →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - k₁) + 3 * (w' : ℤ) [ZMOD ((3 ^ M : ℕ) : ℤ)] →
      w' ∈ bCoverSet 3 (M - 1) (S - k₁) → 4 ≤ k₁) ∧
    (∀ (M S k₁ w w' : ℕ), 2 ≤ M → 1 ≤ k₁ → k₁ ≤ S → 1 ≤ S →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - 1) [ZMOD 9] →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - k₁) + 3 * (w' : ℤ) [ZMOD ((3 ^ M : ℕ) : ℤ)] →
      w' ∈ bCoverSet 3 (M - 1) (S - k₁) → 3 ≤ k₁) ∧
    (∀ (M S k₁ w w' : ℕ), 2 ≤ M → 1 ≤ k₁ → k₁ ≤ S → 4 ≤ S →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - 4) [ZMOD 25] →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - k₁) + 5 * (w' : ℤ) [ZMOD ((5 ^ M : ℕ) : ℤ)] →
      w' ∈ bCoverSet 5 (M - 1) (S - k₁) → 8 ≤ k₁) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hord3 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hord5 : orderOf (2 : ZMod 5) = 4 := by
    have hd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 5) ^ 4 = 1)
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos := orderOf_two_mod_p_pos hp5 (by decide)
    have hcases : orderOf (2 : ZMod 5) = 1 ∨ orderOf (2 : ZMod 5) = 2 ∨ orderOf (2 : ZMod 5) = 4 := by
      interval_cases h : orderOf (2 : ZMod 5) <;> simp_all
    rcases hcases with h | h | h
    · have hp1 := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hp1; exact absurd hp1 (by decide)
    · have hp2 := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hp2; exact absurd hp2 (by decide)
    · exact h
  refine ⟨fun M S k₁ w w' hM hk₁ hkS h2S hw hr hw' => by
      have := modP2_prefix_tax_ge_two_mul_ord hp3 (by decide) hM hk₁ hkS (by omega)
        (by simpa [hord3] using hw) hr hw'; omega,
    fun M S k₁ w w' hM hk₁ hkS h1S hw hr hw' => by
      by_contra hlt; push Not at hlt
      rcases (show k₁ = 1 ∨ k₁ = 2 by omega) with rfl | rfl
      · rcases Int.modEq_iff_dvd.mp (hw.symm.trans (hr.of_dvd (by exact_mod_cast Nat.pow_dvd_pow 3 hM))) with ⟨q, hq⟩
        have h3d : (3 : ℤ) ∣ (w' : ℤ) := ⟨q, by linarith⟩
        exact bCoverSet_mem_coprime hp3 (by decide) hw' (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp h3d))
      · have h1 : (w : ℤ) ≡ (2 : ℤ) ^ (S - 1) [ZMOD 3] := hw.of_dvd (by decide)
        have h2 : (w : ℤ) ≡ (2 : ℤ) ^ (S - 2) [ZMOD 3] :=
          (hr.of_dvd (by exact_mod_cast dvd_pow_self 3 (by omega : M ≠ 0))).trans
            (Int.modEq_iff_dvd.mpr ⟨-(w' : ℤ), by ring⟩)
        have h3 := h2.symm.trans h1; rw [show S - 1 = (S - 2) + 1 by omega, pow_succ] at h3
        rcases Int.modEq_iff_dvd.mp h3 with ⟨q, hq⟩
        have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ (S - 2)) :=
          Int.isCoprime_iff_nat_coprime.mpr ((by decide : Nat.Coprime 3 2).pow_right _)
        have hd3 : (3 : ℤ) ∣ (2 : ℤ) ^ (S - 2) := ⟨q, by linarith⟩
        have h1 : (3 : ℤ) ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hd3)
        omega,
    fun M S k₁ w w' hM hk₁ hkS h4S hw hr hw' => by
      have := modP2_prefix_tax_ge_two_mul_ord hp5 (by decide) hM hk₁ hkS (by omega)
        (by simpa [hord5] using hw) hr hw'; omega⟩

/-- **Theorem 2.2 (Exact dead-class hole reduction):** -/
theorem modP2_dead_class_hole_reduction {p M S w w' : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M) (hS : 2 * orderOf (2 : ZMod p) ≤ S)
    (hhole : w % p ^ M ∉ bCoverSet p M S)
    (hlift : (2 ^ (S - 2 * orderOf (2 : ZMod p)) + p * w') % p ^ M = w % p ^ M) :
    w' ∉ bCoverSet p (M - 1) (S - 2 * orderOf (2 : ZMod p)) := by
  intro hw'; set d₁ := orderOf (2 : ZMod p); set T := S - 2 * d₁
  have hT_le : T + 1 ≤ S := by have := orderOf_two_mod_p_pos hp hp_odd; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [show 2 + m - 1 = m + 1 by omega] at hw'
  have hmem : (2 ^ T + p * w') % p ^ (m + 2) ∈ bCoverSet p (m + 2) (T + 1) := by
    simp only [bCoverSet, Finset.mem_union, Finset.mem_image]; right; exact ⟨w', hw', rfl⟩
  have hsub := bCoverSet_mono p (m + 2) hT_le hmem
  rw [show 2 + m = m + 2 by omega] at hhole hlift; rw [hlift] at hsub; exact hhole hsub

/-- **Theorem 2.3 (`p = 3` `mod 27` double prefix-tax):** -/
theorem mod27_double_prefix_tax_p3 {M S w w' : ℕ}
    (hM : 3 ≤ M) (hS : 4 ≤ S)
    (hw : (w : ℤ) ≡ 25 * (2 : ℤ) ^ S [ZMOD 27])
    (hrep : (w : ℤ) ≡ (2 : ℤ) ^ (S - 4) + 3 * (w' : ℤ) [ZMOD ((3 ^ M : ℕ) : ℤ)]) :
    (w' : ℤ) ≡ 7 * (2 : ℤ) ^ (S - 4) [ZMOD 9] := by
  have h2 := hw.symm.trans (hrep.of_dvd (by exact_mod_cast Nat.pow_dvd_pow 3 hM))
  rw [show (2 : ℤ) ^ S = 16 * (2 : ℤ) ^ (S - 4) by
    rw [show S = (S - 4) + 4 by omega, pow_add]; norm_num; ring] at h2
  rcases Int.modEq_iff_dvd.mp h2 with ⟨q, hq⟩
  exact Int.modEq_iff_dvd.mpr ⟨-(q + 14 * (2 : ℤ) ^ (S - 4)), by linarith⟩

theorem mod27_double_prefix_tax_k2_ge_four_p3 {M S k₂ w w' w'' : ℕ}
    (hM : 3 ≤ M) (hS : 6 ≤ S) (hk₂ : 1 ≤ k₂) (hk₂S : k₂ ≤ S - 4)
    (hw : (w : ℤ) ≡ 25 * (2 : ℤ) ^ S [ZMOD 27])
    (hrep1 : (w : ℤ) ≡ (2 : ℤ) ^ (S - 4) + 3 * (w' : ℤ) [ZMOD ((3 ^ M : ℕ) : ℤ)])
    (hrep2 : (w' : ℤ) ≡ (2 : ℤ) ^ (S - 4 - k₂) + 3 * (w'' : ℤ) [ZMOD ((3 ^ (M - 1) : ℕ) : ℤ)])
    (hw'' : w'' ∈ bCoverSet 3 (M - 2) (S - 4 - k₂)) :
    4 ≤ k₂ ∧ 8 ≤ 4 + k₂ := by
  have hmod' := mod27_double_prefix_tax_p3 hM (by omega) hw hrep1
  have hw'_mod : (w' : ℤ) ≡ (2 : ℤ) ^ (S - 4 - 2) [ZMOD 9] := hmod'.trans <| by
    rw [show (2 : ℤ) ^ (S - 4) = 4 * (2 : ℤ) ^ (S - 4 - 2) by
      rw [show S - 4 = (S - 4 - 2) + 2 by omega, pow_add]; norm_num; ring]
    exact Int.modEq_iff_dvd.mpr ⟨-3 * (2 : ℤ) ^ (S - 4 - 2), by ring⟩
  have h4 := modP2_prefix_tax_p3_p5_instantiations.1 (M - 1) (S - 4) k₂ w' w''
    (by omega) hk₂ hk₂S (by omega) hw'_mod (by simpa [show M - 1 - 1 = M - 2 by omega] using hrep2)
    (by simpa [show M - 1 - 1 = M - 2 by omega] using hw'')
  exact ⟨h4, by omega⟩

/-- **Theorem 2.4 (`REQ-06` `mod 9` consecutive-level disjointness):** -/
theorem req06_mod9_consecutive_levels_disjoint {M δ w : ℕ} (hM : 2 ≤ M) :
    ¬ ((w : ℤ) ≡ (2 : ℤ) ^ (2 * M + δ - 2) [ZMOD 9] ∧
       (w : ℤ) ≡ (2 : ℤ) ^ (2 * (M - 1) + δ - 2) [ZMOD 9]) := by
  rintro ⟨h1, h2⟩; set t := 2 * (M - 1) + δ - 2
  have h3 := h2.symm.trans h1; rw [show 2 * M + δ - 2 = t + 2 by omega, pow_add] at h3
  rcases Int.modEq_iff_dvd.mp h3 with ⟨q, hq⟩
  have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ t) :=
    Int.isCoprime_iff_nat_coprime.mpr ((by decide : Nat.Coprime 3 2).pow_right t)
  have hd3 : (3 : ℤ) ∣ (2 : ℤ) ^ t := ⟨q, by linarith⟩
  have h1 : (3 : ℤ) ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hd3)
  omega

end

end CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase

/- APAF Bioinformatics | KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase.lean | Approved | 2026-12-27 -/
