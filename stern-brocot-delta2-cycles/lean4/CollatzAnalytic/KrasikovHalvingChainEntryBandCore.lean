/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovHalvingChainEntryBandBase
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# Halving-Chain Entry-Band Confinement & `SB #676` Reduction (`SB #680` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
structural suite completing `SB #680` atop `KrasikovHalvingChainEntryBandBase` and
`KrasikovSubexpMinToQ1Bridge` (`SB #676`):

1. **Global minimum confinement to `entryBand p c (1 + M + 1)` (`c mod p`, `1 mod p` for `c = 1`):**
   - On `activeTwoCoset p c (1 + M + 1)` for EVERY odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, `M : ℕ`:
     `min_{activeTwoCoset} H_{M+1} = min_{entryBand} H_{M+1} = 2^{-(d - 1) α} min_{exitBand} H_{M+1}`
     where `d = orderOf (2 : ZMod p)`.
   - On ALL of `coprimeModP p (1 + M + 1)` whenever `orderOf (2 : ZMod p) = p - 1` (primitive root
     mod `p`, instantiated unconditionally for `p = 3` and `p = 5`), plus: whenever `H_{M+1} > 0`
     everywhere, every global minimiser satisfies `r_min ≡ c (mod p)`.
   - Sharp two-sided non-Wieferich `oddChildLevel2Shell` sandwich:
     `2^{-(2d - 1) α} min_{shell} H_{M+1} ≤ min_{entryBand} H_{M+1} ≤ 2^{-(d - 1) α} min_{shell} H_{M+1}`.
2. **Sharpness & non-vacuity witnesses:**
   - Explicit `p = 7, c = 1` dead-coset witness (`orderOf (2 : ZMod 7) = 3 < 6`, `H_{M+1}(3) = 0`).
   - Certified `p = 3, c = 1, α = 1, M = 0` exact verification matching `SB #679`:
     `min_{coprimeModP 3 2} H_1 = 4/21` at `r_min = 7 ≡ 1 mod 3`,
     `min_{exitBand 3 1 2} H_1 = 8/21` at `s = 5`, `min_{shell} H_1 = 32/21` at `s = 2`,
     and `2^{-3} * (32/21) = 4/21` (tight lower sandwich equality).
3. **Abstract `k_max(M)` band-excursion lower bounds & direct `SB #676` (`SubexpMin ⇒ Q1`) reduction:**
   - Any subexponential lower bound on `entryBand p 1 (1 + M + 1)` (or `exitBand p 1 (1 + M + 1)`,
     or `oddChildLevel2Shell p 1 (1 + M)` for non-Wieferich primitive-root primes such as `p = 3, 5`)
     implies `feketeKrasikovFloor p α = 1`.
   - Any subexponential lower bound on a general band `B_M` reachable within `k_max(M) = o(M)`
     off-shell doubling or halving steps implies `feketeKrasikovFloor p α = 1`.
   - `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovHalvingChainEntryBandCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase

/-! ## 1. Minimum Confinement to `entryBand` & Exact `exitBand` / `shell` Relations -/

/-- Exact `entryBand` vs `exitBand` minimum identity for ALL odd primes `p ≥ 3`, `p ∤ c`. -/
theorem entryBand_inf'_eq_rpow_mul_exitBand_inf' {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
        (statSyracuseDensity p c α (M + 1)) =
      (2 : ℝ) ^ (-((orderOf (2 : ZMod p) - 1 : ℕ) : ℝ) * α) *
        (exitBand p c (1 + M + 1)).inf' (exitBand_nonempty hp hp_odd hc (by omega))
          (statSyracuseDensity p c α (M + 1)) := by
  set d := orderOf (2 : ZMod p)
  set f := statSyracuseDensity p c α (M + 1)
  set w : ℝ := (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) * α)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  have hbij := (entryBand_image_mul2PowP_eq_exitBand (p := p) (k := 1 + M + 1) (c := c)
    hp hp_odd (by omega)).1
  apply le_antisymm
  · rw [← div_le_iff₀' hw_pos]
    refine Finset.le_inf' _ _ fun s hs => ?_
    rw [← hbij] at hs
    rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
    rw [div_le_iff₀' hw_pos, ← statSyracuseDensity_entry_eq_exit hp hp_odd hc hα hu]
    exact Finset.inf'_le f hu
  · refine Finset.le_inf' _ _ fun u hu => ?_
    change w * (exitBand p c (1 + M + 1)).inf' _ f ≤ statSyracuseDensity p c α (M + 1) u
    rw [statSyracuseDensity_entry_eq_exit hp hp_odd hc hα hu]
    have hmem : mul2PowP p (1 + M + 1) (d - 1) u ∈ exitBand p c (1 + M + 1) := by
      rw [← hbij]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hmem) hw_pos.le

/-- Every element of `activeTwoCoset p c (1 + M + 1)` descends by `j < ord_p(2)` off-shell
halvings to an element of `entryBand p c (1 + M + 1)` with exact scaling `H(r) = 2^{j α} H(u)`. -/
theorem activeTwoCoset_descend_to_entryBand {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ activeTwoCoset p c (1 + M + 1)) :
    ∃ j : ℕ, j < orderOf (2 : ZMod p) ∧
      div2PowP p (1 + M + 1) j r ∈ entryBand p c (1 + M + 1) ∧
      statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) j r) =
        (2 : ℝ) ^ (-(j : ℝ) * α) * statSyracuseDensity p c α (M + 1) r := by
  rcases Finset.mem_filter.mp hr with ⟨hr_mem, j, hj_mem, hj_mod⟩
  have hj_lt : j < orderOf (2 : ZMod p) := Finset.mem_range.mp hj_mem
  set u := div2PowP p (1 + M + 1) j r
  have hu_mem : u ∈ coprimeModP p (1 + M + 1) := div2PowP_mem hp hp_odd (by omega) hr_mem
  have hu_entry : u ∈ entryBand p c (1 + M + 1) := by
    refine Finset.mem_filter.mpr ⟨hu_mem, ?_⟩
    have h1 := div2PowP_modEq_mul_two_p (j := j) hp hp_odd (by omega) hr_mem
    have h2 : (2 : ℤ) ^ j * (u : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)] := h1.trans hj_mod
    have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ j) := by
      have hp_odd_cop : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
          have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).symm
      exact Int.isCoprime_iff_nat_coprime.mpr (hp_odd_cop.pow_right j)
    rcases Int.modEq_iff_dvd.mp h2 with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩)
  have hscale : statSyracuseDensity p c α (M + 1) u =
      (2 : ℝ) ^ (-(j : ℝ) * α) * statSyracuseDensity p c α (M + 1) r := by
    have heq := statSyracuseDensity_off_shell_mul2PowP_eq (k := j) hp hp_odd hc hα hu_mem
      (fun i hi => entryBand_mul2PowP_not_mem_shell hp hp_odd hc hu_entry (by omega))
    rw [mul2PowP_div2PowP hp hp_odd hr_mem] at heq
    exact heq
  exact ⟨j, hj_lt, hu_entry, hscale⟩

/-- **Minimum confinement on `activeTwoCoset p c (1 + M + 1)`** (all odd primes `p ≥ 3`, `p ∤ c`). -/
theorem activeTwoCoset_inf'_eq_entryBand_inf' {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    (activeTwoCoset p c (1 + M + 1)).inf' (activeTwoCoset_nonempty hp hp_odd hc (by omega))
        (statSyracuseDensity p c α (M + 1)) =
      (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
        (statSyracuseDensity p c α (M + 1)) := by
  set f := statSyracuseDensity p c α (M + 1)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun u hu =>
      Finset.inf'_le f (entryBand_subset_activeTwoCoset hp hp_odd hu)
  · refine Finset.le_inf' _ _ fun r hr => ?_
    obtain ⟨j, _, hu_entry, hscale⟩ := activeTwoCoset_descend_to_entryBand hp hp_odd hc hα hr
    have hle1 : (2 : ℝ) ^ (-(j : ℝ) * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    have hf_nn : 0 ≤ f r := statSyracuseDensity_nonneg_on hp hα (Finset.mem_filter.mp hr).1
    have h1 : f (div2PowP p (1 + M + 1) j r) ≤ f r := by
      change statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) j r) ≤
        statSyracuseDensity p c α (M + 1) r
      rw [hscale]; exact mul_le_of_le_one_left hf_nn hle1
    exact (Finset.inf'_le f hu_entry).trans h1

/-- **Primitive-root full-space identity:** when `orderOf (2 : ZMod p) = p - 1`,
`activeTwoCoset p c k = coprimeModP p k`. -/
theorem activeTwoCoset_eq_coprimeModP_of_primRoot {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (_hk : 1 ≤ k)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    activeTwoCoset p c k = coprimeModP p k := by
  ext r
  simp only [activeTwoCoset, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.1, fun hr => ⟨hr, ?_⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne0_r : (r : ZMod p) ≠ 0 := fun hz =>
    (coprimeModP_mem_iff.mp hr).2
      (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff r p).mp hz))
  have hne0_c : (c : ZMod p) ≠ 0 := fun hz =>
    hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hz)
  set x : (ZMod p)ˣ := Units.mk0 ((r : ZMod p) * (c : ZMod p)⁻¹) (mul_ne_zero hne0_r (inv_ne_zero hne0_c))
  set u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
  have hord_u2 : orderOf u2 = p - 1 := by
    have hmap : orderOf (u2 : ZMod p) = orderOf u2 := orderOf_units
    rw [← hmap]; exact hprim
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have htop : Subgroup.zpowers u2 = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, hord_u2, Nat.card_eq_fintype_card, hcard])
  have hx_mem : x ∈ Subgroup.zpowers u2 := by rw [htop]; trivial
  have hfin : x ∈ Submonoid.powers u2 := mem_powers_iff_mem_zpowers.mpr hx_mem
  rcases hfin with ⟨m, hm⟩
  refine ⟨m % (p - 1), by rw [hprim]; exact Nat.mod_lt m (by have := hp.two_le; omega), ?_⟩
  have hpow : u2 ^ (m % (p - 1)) = x := by
    have := pow_mod_orderOf u2 m
    rw [hord_u2] at this
    exact this.trans hm
  have hval : (2 : ZMod p) ^ (m % (p - 1)) = (r : ZMod p) * (c : ZMod p)⁻¹ := by
    have := congrArg Units.val hpow
    simpa [u2, x] using this
  have hmul : (2 : ZMod p) ^ (m % (p - 1)) * (c : ZMod p) = (r : ZMod p) := by
    rw [hval, mul_assoc, inv_mul_cancel₀ hne0_c, mul_one]
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by push_cast; exact hmul.symm)

/-- **Global minimum confinement for primitive-root odd primes (`p = 3, 5, ...`):**
1. `min_{coprimeModP} H_{M+1} = min_{entryBand} H_{M+1} = 2^{-(p - 2) α} * min_{exitBand} H_{M+1}`.
2. Whenever `H_{M+1} > 0` everywhere, every global minimiser satisfies `r_min ≡ c (mod p)`. -/
theorem primRoot_global_min_confined_to_entryBand {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    (coprimeModP p (1 + M + 1)).inf' (coprimeModP_nonempty hp (by omega))
        (statSyracuseDensity p c α (M + 1)) =
      (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
        (statSyracuseDensity p c α (M + 1)) ∧
    (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
        (statSyracuseDensity p c α (M + 1)) =
      (2 : ℝ) ^ (-((p - 2 : ℕ) : ℝ) * α) *
        (exitBand p c (1 + M + 1)).inf' (exitBand_nonempty hp hp_odd hc (by omega))
          (statSyracuseDensity p c α (M + 1)) ∧
    ((∀ r ∈ coprimeModP p (1 + M + 1), 0 < statSyracuseDensity p c α (M + 1) r) →
      ∀ r_min ∈ coprimeModP p (1 + M + 1),
        (∀ r ∈ coprimeModP p (1 + M + 1),
          statSyracuseDensity p c α (M + 1) r_min ≤ statSyracuseDensity p c α (M + 1) r) →
        r_min ∈ entryBand p c (1 + M + 1)) := by
  have heq_set := activeTwoCoset_eq_coprimeModP_of_primRoot hp hp_odd hc (k := 1 + M + 1) (by omega) hprim
  have h1 : (coprimeModP p (1 + M + 1)).inf' (coprimeModP_nonempty hp (by omega))
        (statSyracuseDensity p c α (M + 1)) =
      (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
        (statSyracuseDensity p c α (M + 1)) := by
    have := activeTwoCoset_inf'_eq_entryBand_inf' (M := M) (c := c) (α := α) hp hp_odd hc hα
    simpa [heq_set] using this
  have h2 := entryBand_inf'_eq_rpow_mul_exitBand_inf' (M := M) (c := c) (α := α) hp hp_odd hc hα
  rw [hprim, show p - 1 - 1 = p - 2 by omega] at h2
  refine ⟨h1, h2, fun hpos r_min hr_min hmin => ?_⟩
  have hact : r_min ∈ activeTwoCoset p c (1 + M + 1) := by rwa [heq_set]
  obtain ⟨j, _, hu_entry, hscale⟩ := activeTwoCoset_descend_to_entryBand hp hp_odd hc hα hact
  by_cases hj0 : j = 0
  · subst hj0
    rwa [div2PowP_zero hp hr_min] at hu_entry
  · exfalso
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hlt1 : (2 : ℝ) ^ (-(j : ℝ) * α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
    have hlt : statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) j r_min) <
        statSyracuseDensity p c α (M + 1) r_min := by
      rw [hscale]
      nlinarith [hpos r_min hr_min]
    linarith [hmin (div2PowP p (1 + M + 1) j r_min) (Finset.mem_filter.mp hu_entry).1]

/-- **Sharp two-sided non-Wieferich `oddChildLevel2Shell` sandwich:**
For every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, and `2^d ≢ 1 (mod p^2)` (`d = ord_p(2)`),
`2^{-(2d - 1) α} min_{shell} H_{M+1} ≤ min_{entryBand} H_{M+1} ≤ 2^{-(d - 1) α} min_{shell} H_{M+1}`. -/
theorem nonWieferich_entryBand_shell_sandwich {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (hshell_ne : (oddChildLevel2Shell p c (1 + M)).Nonempty) :
    let d := orderOf (2 : ZMod p)
    let f := statSyracuseDensity p c α (M + 1)
    (2 : ℝ) ^ (-((2 * d - 1 : ℕ) : ℝ) * α) *
        (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f ≤
      (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega)) f ∧
    (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega)) f ≤
      (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) * α) *
        (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f := by
  intro d f
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  rw [entryBand_inf'_eq_rpow_mul_exitBand_inf' hp hp_odd hc hα]
  constructor
  · have hexit_lb : (2 : ℝ) ^ (-(d : ℝ) * α) * (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f ≤
        (exitBand p c (1 + M + 1)).inf' (exitBand_nonempty hp hp_odd hc (by omega)) f := by
      refine Finset.le_inf' _ _ fun s hs => ?_
      by_cases hmem : s ∈ oddChildLevel2Shell p c (1 + M)
      · have hle1 : (2 : ℝ) ^ (-(d : ℝ) * α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
        have hfs_nn : 0 ≤ f s := statSyracuseDensity_nonneg_on hp hα (Finset.mem_filter.mp hs).1
        have hinf_le : (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f ≤ f s :=
          Finset.inf'_le f hmem
        have hinf_nn : 0 ≤ (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f :=
          (Finset.le_inf'_iff _ _).mpr fun r hr =>
            statSyracuseDensity_nonneg_on hp hα (Finset.mem_filter.mp hr).1
        exact (mul_le_of_le_one_left hinf_nn hle1).trans hinf_le
      · obtain ⟨hin, heq⟩ := exitBand_nonWieferich_jump_to_shell hp hp_odd hc hα hnw hs hmem
        change f s = (2 : ℝ) ^ (-(d : ℝ) * α) * f (mul2PowP p (1 + M + 1) d s) at heq
        rw [heq]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hin) (Real.rpow_nonneg (by norm_num) _)
    calc (2 : ℝ) ^ (-((2 * d - 1 : ℕ) : ℝ) * α) * (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f
        = (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) * α) *
            ((2 : ℝ) ^ (-(d : ℝ) * α) * (oddChildLevel2Shell p c (1 + M)).inf' hshell_ne f) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2
          rw [show (2 * d - 1 : ℕ) = (d - 1) + d by omega]; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) * α) *
            (exitBand p c (1 + M + 1)).inf' (exitBand_nonempty hp hp_odd hc (by omega)) f :=
          mul_le_mul_of_nonneg_left hexit_lb (Real.rpow_nonneg (by norm_num) _)
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    refine Finset.le_inf' _ _ fun r hr =>
      Finset.inf'_le f (shell_subset_exitBand hp hp_odd hc hr)

/-! ## 2. Certified `p = 3`, `p = 5`, and Dead-Coset `p = 7` Instantiations & Witnesses -/

lemma orderOf_two_mod_three : orderOf (2 : ZMod 3) = 2 := by
  have hd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one (by decide)
  have hpos : 0 < orderOf (2 : ZMod 3) := orderOf_two_mod_p_pos (by decide) (by decide)
  have hne1 : orderOf (2 : ZMod 3) ≠ 1 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 3); rw [h, pow_one] at this; exact absurd this (by decide)
  have hle := Nat.le_of_dvd (by decide) hd
  omega

lemma orderOf_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  have hd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide)
  have hpos : 0 < orderOf (2 : ZMod 5) := orderOf_two_mod_p_pos (by decide) (by decide)
  have hne1 : orderOf (2 : ZMod 5) ≠ 1 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 5); rw [h, pow_one] at this; exact absurd this (by decide)
  have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; exact absurd this (by decide)
  have hle := Nat.le_of_dvd (by decide) hd
  interval_cases orderOf (2 : ZMod 5) <;> first | rfl | omega

lemma orderOf_two_mod_seven : orderOf (2 : ZMod 7) = 3 := by
  have hd : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_of_pow_eq_one (by decide)
  have hpos : 0 < orderOf (2 : ZMod 7) := orderOf_two_mod_p_pos (by decide) (by decide)
  have hne1 : orderOf (2 : ZMod 7) ≠ 1 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 7); rw [h, pow_one] at this; exact absurd this (by decide)
  have hle := Nat.le_of_dvd (by decide) hd
  interval_cases orderOf (2 : ZMod 7) <;> first | rfl | omega

/-- Unconditional `p = 3` and `p = 5` primitive-root global minimum confinement. -/
theorem p3_p5_global_min_confined_to_entryBand {M : ℕ} {c : ℤ} {α : ℝ} (hα : 0 < α) :
    (∀ hc : ¬ ((3 : ℤ) ∣ c),
      (coprimeModP 3 (1 + M + 1)).inf' (coprimeModP_nonempty (by decide) (by omega))
          (statSyracuseDensity 3 c α (M + 1)) =
        (entryBand 3 c (1 + M + 1)).inf' (entryBand_nonempty (by decide) hc (by omega))
          (statSyracuseDensity 3 c α (M + 1))) ∧
    (∀ hc : ¬ ((5 : ℤ) ∣ c),
      (coprimeModP 5 (1 + M + 1)).inf' (coprimeModP_nonempty (by decide) (by omega))
          (statSyracuseDensity 5 c α (M + 1)) =
        (entryBand 5 c (1 + M + 1)).inf' (entryBand_nonempty (by decide) hc (by omega))
          (statSyracuseDensity 5 c α (M + 1))) :=
  ⟨fun hc => (primRoot_global_min_confined_to_entryBand (by decide) (by decide) hc hα
      orderOf_two_mod_three).1,
   fun hc => (primRoot_global_min_confined_to_entryBand (by decide) (by decide) hc hα
      orderOf_two_mod_five).1⟩

/-- **Explicit `p = 7, c = 1` dead-coset witness (`ord_7(2) = 3 < 6`):**
`3 ∈ coprimeModP 7 (1 + M + 1)` lies outside `activeTwoCoset 7 1 (1 + M + 1)`, and
`statSyracuseDensity 7 1 α (M + 1) 3 = 0` for every `α > 0` and `M : ℕ`. -/
theorem p7_dead_coset_entryBand_sharpness {M : ℕ} {α : ℝ} (hα : 0 < α) :
    orderOf (2 : ZMod 7) = 3 ∧
    3 ∈ coprimeModP 7 (1 + M + 1) ∧
    3 ∉ activeTwoCoset 7 1 (1 + M + 1) ∧
    statSyracuseDensity 7 1 α (M + 1) 3 = 0 := by
  have h3_mem : 3 ∈ coprimeModP 7 (1 + M + 1) := coprimeModP_mem_iff.mpr ⟨by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 1 ≤ 1 + M + 1)
    rw [pow_one] at hpow; omega, by decide⟩
  have h3_dead : 3 ∉ activeTwoCoset 7 1 (1 + M + 1) := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, j, hj, hj_mod⟩
    rw [orderOf_two_mod_seven] at hj
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by have := Finset.mem_range.mp hj; omega
    rcases hj_cases with rfl | rfl | rfl <;> norm_num [Int.ModEq] at hj_mod
  exact ⟨orderOf_two_mod_seven, h3_mem, h3_dead,
    statSyracuseDensity_eq_zero_of_not_mem_activeTwoCoset (by decide) (by decide) (by decide) hα
      h3_mem h3_dead⟩

/-- **Exact `p = 3, c = 1, α = 1, M = 0` (`mod 9`) verification matching `SB #679`:**
Global minimum is `4/21` at `r_min = 7 ∈ entryBand 3 1 2`; `exitBand` minimum is `8/21` at `s = 5`;
`oddChildLevel2Shell` minimum is `32/21` at `s = 2`, achieving tight equality `2^{-3} * 32/21 = 4/21`. -/
theorem p3_alpha1_m0_entryBand_exact_witness :
    let f := statSyracuseDensity 3 1 1 1
    (coprimeModP 3 2).inf' (coprimeModP_nonempty (by decide) (by decide)) f = (4 / 21 : ℝ) ∧
    (entryBand 3 1 2).inf' (entryBand_nonempty (by decide) (by decide) (by decide)) f = (4 / 21 : ℝ) ∧
    (exitBand 3 1 2).inf' (exitBand_nonempty (by decide) (by decide) (by decide) (by decide)) f = (8 / 21 : ℝ) ∧
    (oddChildLevel2Shell 3 1 1).inf' (by
      exact ⟨2, by simp [oddChildLevel2Shell, coprimeModP, halfCMod]⟩) f = (32 / 21 : ℝ) ∧
    (7 ∈ entryBand 3 1 2 ∧ f 7 = (4 / 21 : ℝ)) := by
  intro f
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hwt : ∀ r ∈ coprimeModP 3 2, f r =
      if r = 1 then 16 / 21 else if r = 2 then 32 / 21
      else if r = 4 then 22 / 21 else if r = 5 then 8 / 21
      else if r = 7 then 4 / 21 else 44 / 21 := fun r hr => by
    change statSyracuseDensity 3 1 1 1 r = _
    rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 hr,
        kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec 2 (by decide) r,
        towerEigVec_succ_eq (k := 1) le_rfl r]
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, towerRHS,
      towerEigVec, towerBaseV1,
      CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase.modThreeFibreAvg]
    have hs : r ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
      simpa [show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide] using hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h7_in : 7 ∈ entryBand 3 1 2 := by
    refine Finset.mem_filter.mpr ⟨by decide, by norm_num [Int.ModEq]⟩
  have h5_in : 5 ∈ exitBand 3 1 2 := by
    refine Finset.mem_filter.mpr ⟨by decide, by norm_num [Int.ModEq]⟩
  have h2_in : 2 ∈ oddChildLevel2Shell 3 1 1 := by
    simp [oddChildLevel2Shell, coprimeModP, halfCMod]
  have hmin_all : (coprimeModP 3 2).inf' (coprimeModP_nonempty (by decide) (by decide)) f = 4 / 21 := by
    apply le_antisymm
    · exact (Finset.inf'_le f (by decide : 7 ∈ coprimeModP 3 2)).trans (by rw [hwt 7 (by decide)]; norm_num)
    · refine Finset.le_inf' _ _ fun r hr => ?_
      rw [hwt r hr]
      have hs : r ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
        simpa [show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide] using hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hmin_entry : (entryBand 3 1 2).inf' (entryBand_nonempty (by decide) (by decide) (by decide)) f = 4 / 21 := by
    rw [← (p3_p5_global_min_confined_to_entryBand (M := 0) (c := 1) (α := 1) one_pos).1 hc1]
    exact hmin_all
  have hmin_exit : (exitBand 3 1 2).inf' (exitBand_nonempty (by decide) (by decide) (by decide) (by decide)) f = 8 / 21 := by
    have heq := entryBand_inf'_eq_rpow_mul_exitBand_inf' (p := 3) (M := 0) (c := 1) (α := 1)
      (by decide) (by decide) hc1 one_pos
    rw [orderOf_two_mod_three, hmin_entry] at heq
    norm_num [Real.rpow_neg_one] at heq
    linarith
  have hmin_shell : (oddChildLevel2Shell 3 1 1).inf' ⟨2, h2_in⟩ f = 32 / 21 := by
    apply le_antisymm
    · exact (Finset.inf'_le f h2_in).trans (by rw [hwt 2 (by decide)]; norm_num)
    · refine Finset.le_inf' _ _ fun r hr => ?_
      have hr2 : r ∈ coprimeModP 3 2 := (Finset.mem_filter.mp hr).1
      rw [hwt r hr2]
      have hset : oddChildLevel2Shell 3 1 1 = {2, 8} := by
        ext x; simp [oddChildLevel2Shell, coprimeModP, halfCMod]; omega
      rw [hset] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num
  exact ⟨hmin_all, hmin_entry, hmin_exit, hmin_shell, h7_in, by rw [hwt 7 (by decide)]; norm_num⟩

/-! ## 3. Abstract `k_max(M)` Band-Excursion Lower Bounds & Direct `SB #676` Reduction -/

/-- **Abstract `k_max` band-excursion lower bound (doubling to band `B`):**
If every residue reaches `B` within `k_max` off-shell doubling steps, then
`2^{-α * k_max} * min_{v ∈ B} H_{M+1}(v) ≤ H_{M+1}(r)` for every `r ∈ coprimeModP p (1 + M + 1)`. -/
theorem band_excursion_mul2_lower_bound {p M k_max : ℕ} {c : ℤ} {α : ℝ}
    {B : Finset ℕ} (hB_ne : B.Nonempty)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hreach : ∀ r ∈ coprimeModP p (1 + M + 1), ∃ k : ℕ, k ≤ k_max ∧
      mul2PowP p (1 + M + 1) k r ∈ B ∧
      (∀ j : ℕ, j < k → mul2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)))
    {r : ℕ} (hr : r ∈ coprimeModP p (1 + M + 1)) :
    (2 : ℝ) ^ (-(k_max : ℝ) * α) * B.inf' hB_ne (statSyracuseDensity p c α (M + 1)) ≤
      statSyracuseDensity p c α (M + 1) r := by
  obtain ⟨k, hk_le, hk_mem, hk_off⟩ := hreach r hr
  rw [statSyracuseDensity_off_shell_mul2PowP_eq hp hp_odd hc hα hr hk_off]
  have hpow : (2 : ℝ) ^ (-(k_max : ℝ) * α) ≤ (2 : ℝ) ^ (-(k : ℝ) * α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hk_le)) hα.le)
  have hinf_le : B.inf' hB_ne (statSyracuseDensity p c α (M + 1)) ≤
      statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) k r) :=
    Finset.inf'_le _ hk_mem
  have hfv_nn : 0 ≤ statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) k r) :=
    statSyracuseDensity_nonneg_on hp hα (mul2PowP_mem hp hp_odd (by omega) hr)
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (-(k_max : ℝ) * α) := Real.rpow_nonneg (by norm_num) _
  exact (mul_le_mul_of_nonneg_left hinf_le hpow_nn).trans
    (mul_le_mul_of_nonneg_right hpow hfv_nn)

/-- **Abstract `k_max` band-excursion lower bound (halving to band `B`):**
If every residue reaches `B` within `k_max` off-shell halving steps, then
`min_{v ∈ B} H_{M+1}(v) ≤ H_{M+1}(r)` (and a fortiori `2^{-α * k_max} * min_{v ∈ B} H_{M+1}(v) ≤ H_{M+1}(r)`). -/
theorem band_excursion_div2_lower_bound {p M k_max : ℕ} {c : ℤ} {α : ℝ}
    {B : Finset ℕ} (hB_ne : B.Nonempty)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hreach : ∀ r ∈ coprimeModP p (1 + M + 1), ∃ k : ℕ, k ≤ k_max ∧
      div2PowP p (1 + M + 1) k r ∈ B ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        div2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)))
    {r : ℕ} (hr : r ∈ coprimeModP p (1 + M + 1)) :
    B.inf' hB_ne (statSyracuseDensity p c α (M + 1)) ≤
      statSyracuseDensity p c α (M + 1) r := by
  obtain ⟨k, _, hk_mem, hk_off⟩ := hreach r hr
  have hsc := statSyracuseDensity_off_shell_div2PowP_eq hp hp_odd hc hα hr hk_off
  have hle1 : (2 : ℝ) ^ (-(k : ℝ) * α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hfr_nn : 0 ≤ statSyracuseDensity p c α (M + 1) r :=
    statSyracuseDensity_nonneg_on hp hα hr
  exact (Finset.inf'_le _ hk_mem).trans (by rw [hsc]; exact mul_le_of_le_one_left hfr_nn hle1)

private lemma shift_subexp_one_div_tendsto_one {g : ℕ → ℝ}
    (hg_pos : ∀ᶠ M : ℕ in atTop, 0 < g M)
    (hg_lim : Tendsto (fun M : ℕ => (g M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => ((if n = 0 then (1 : ℝ) else g (n - 1))) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds 1) := by
  have hshift : Tendsto (fun M : ℕ => (g M) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
    have hrat : Tendsto (fun M : ℕ => (M : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun M : ℕ => (1 : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at h1
      refine h1.congr fun M => ?_
      have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    have hlog_eq : Tendsto (fun M : ℕ => Real.log ((g M) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ))))
        atTop (nhds 0) := by
      have hlog_g : Tendsto (fun M : ℕ => Real.log ((g M) ^ ((1 : ℝ) / (M : ℝ)))) atTop (nhds 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hg_lim
        rw [Real.log_one] at h
        exact h
      have hmul := hrat.mul hlog_g
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hg_pos] with M hM hpos
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Real.log_rpow hpos, Real.log_rpow hpos]
      field_simp [hM_ne]
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_eq
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [hg_pos] with M hpos
    exact Real.exp_log (Real.rpow_pos_of_pos hpos _)
  have hcomp : Tendsto (fun n : ℕ => (g (n - 1)) ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) := by
    have h := hshift.comp (tendsto_sub_atTop_nat 1)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]
    rw [Nat.sub_add_cancel hn]
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ite_eq_right (by omega : n ≠ 0)]

/-- **Direct `SB #676` reduction from `entryBand` (`{u ≡ 1 mod p}`) for primitive-root primes:**
A subexponential lower bound on `entryBand p 1 (1 + M + 1)` implies `feketeKrasikovFloor p α = 1`. -/
theorem entryBand_subexp_implies_fekete_floor_one {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ u ∈ entryBand p 1 (1 + M + 1),
      f M ≤ statSyracuseDensity p 1 α (M + 1) u) :
    feketeKrasikovFloor p α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  let F : ℕ → ℝ := fun n => if n = 0 then 1 else f (n - 1)
  have hF_pos : ∀ᶠ n : ℕ in atTop, 0 < F n := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually hf_pos] with n hn hpos
    dsimp [F]; rwa [ite_eq_right (by omega : n ≠ 0)]
  have hF_lim : Tendsto (fun n : ℕ => (F n) ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) :=
    shift_subexp_one_div_tendsto_one hf_pos hf_lim
  have hF_le : ∀ᶠ n : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + n),
      F n ≤ statSyracuseDensity p 1 α n r := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually hf_le] with n hn hle r hr
    dsimp [F]; rw [ite_eq_right (by omega : n ≠ 0)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hconf := (primRoot_global_min_confined_to_entryBand (M := m) (c := 1) (α := α)
      hp hp_odd hc1 hα hprim).1
    have h1 : f m ≤ (entryBand p 1 (1 + m + 1)).inf' (entryBand_nonempty hp hc1 (by omega))
        (statSyracuseDensity p 1 α (m + 1)) := Finset.le_inf' _ _ hle
    exact (h1.trans hconf.symm.le).trans (Finset.inf'_le _ hr)
  exact eventually_subexp_min_stat_implies_fekete_floor_one hp hp_odd hα hF_pos hF_lim hF_le

/-- **Direct `SB #676` reduction from `exitBand` (`{2s ≡ 1 mod p}`) for primitive-root primes.** -/
theorem exitBand_subexp_implies_fekete_floor_one {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ s ∈ exitBand p 1 (1 + M + 1),
      f M ≤ statSyracuseDensity p 1 α (M + 1) s) :
    feketeKrasikovFloor p α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  set c0 : ℝ := (2 : ℝ) ^ (-((orderOf (2 : ZMod p) - 1 : ℕ) : ℝ) * α)
  have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos (by norm_num) _
  have hmul_lim : Tendsto (fun M : ℕ => (c0 * f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have h := (const_rpow_one_div_tendsto_one hc0_pos).mul hf_lim
    rw [one_mul] at h
    refine h.congr' (hf_pos.mono fun M hpos => (Real.mul_rpow hc0_pos.le hpos.le).symm)
  refine entryBand_subexp_implies_fekete_floor_one hp hp_odd hα hprim
    (hf_pos.mono fun _ h => mul_pos hc0_pos h) hmul_lim ?_
  filter_upwards [hf_le] with M hle u hu
  rw [statSyracuseDensity_entry_eq_exit hp hp_odd hc1 hα hu]
  have hbij := (entryBand_image_mul2PowP_eq_exitBand (p := p) (k := 1 + M + 1) (c := 1)
    hp hp_odd (by omega)).1
  have hs : mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p) - 1) u ∈ exitBand p 1 (1 + M + 1) := by
    rw [← hbij]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  exact mul_le_mul_of_nonneg_left (hle _ hs) hc0_pos.le

/-- **Direct `SB #676` reduction from `oddChildLevel2Shell` for non-Wieferich primitive-root primes**
(instantiated unconditionally for `p = 3` and `p = 5`). -/
theorem shell_subexp_implies_fekete_floor_one_of_nonWieferich {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ s ∈ oddChildLevel2Shell p 1 (1 + M),
      f M ≤ statSyracuseDensity p 1 α (M + 1) s) :
    feketeKrasikovFloor p α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  set d := orderOf (2 : ZMod p)
  set c1 : ℝ := (2 : ℝ) ^ (-((2 * d - 1 : ℕ) : ℝ) * α)
  have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos (by norm_num) _
  have hmul_lim : Tendsto (fun M : ℕ => (c1 * f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have h := (const_rpow_one_div_tendsto_one hc1_pos).mul hf_lim
    rw [one_mul] at h
    refine h.congr' (hf_pos.mono fun M hpos => (Real.mul_rpow hc1_pos.le hpos.le).symm)
  refine entryBand_subexp_implies_fekete_floor_one hp hp_odd hα hprim
    (hf_pos.mono fun _ h => mul_pos hc1_pos h) hmul_lim ?_
  filter_upwards [hf_le] with M hle u hu
  have hsh_ne : (oddChildLevel2Shell p 1 (1 + M)).Nonempty := by
    have hcard := (oddChildModP_image_eq_level2_shell (p := p) (k := 1 + M) (c := 1)
      hp hp_odd hc1 (by omega)).2
    exact Finset.card_pos.mp (by rw [hcard]; exact Nat.totient_pos.mpr (pow_pos hp.pos _))
  have hsand := (nonWieferich_entryBand_shell_sandwich (M := M) (c := 1) (α := α)
    hp hp_odd hc1 hα hnw hsh_ne).1
  exact ((mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ hle) hc1_pos.le).trans hsand).trans
    (Finset.inf'_le _ hu)

/-- **Direct `SB #676` reduction from a general band `B_M` with `k_max(M) = o(M)`.** -/
theorem band_excursion_subexp_implies_fekete_floor_one {p : ℕ} {α : ℝ}
    {B : ℕ → Finset ℕ} {k_max : ℕ → ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hB_ne : ∀ M : ℕ, (B M).Nonempty)
    (hk_sub : Tendsto (fun M : ℕ => (k_max M : ℝ) / (M : ℝ)) atTop (nhds 0))
    (hreach : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M + 1), ∃ k : ℕ, k ≤ k_max M ∧
      mul2PowP p (1 + M + 1) k r ∈ B M ∧
      (∀ j : ℕ, j < k → mul2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p 1 (1 + M)))
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ v ∈ B M, f M ≤ statSyracuseDensity p 1 α (M + 1) v) :
    feketeKrasikovFloor p α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  let g : ℕ → ℝ := fun M => (2 : ℝ) ^ (-(k_max M : ℝ) * α) * f M
  have hg_pos : ∀ᶠ M : ℕ in atTop, 0 < g M :=
    hf_pos.mono fun _ h => mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h
  have h2_lim : Tendsto (fun M : ℕ => ((2 : ℝ) ^ (-(k_max M : ℝ) * α)) ^ ((1 : ℝ) / (M : ℝ)))
      atTop (nhds 1) := by
    have hlog_arg : Tendsto (fun M : ℕ => -((k_max M : ℝ) / (M : ℝ)) * α * Real.log 2)
        atTop (nhds 0) := by
      simpa using ((hk_sub.neg.mul_const α).mul_const (Real.log 2))
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_arg
    rw [Real.exp_zero] at hexp
    refine hexp.congr fun M => ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hg_lim : Tendsto (fun M : ℕ => (g M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have hmul := h2_lim.mul hf_lim
    rw [one_mul] at hmul
    refine hmul.congr' (hf_pos.mono fun M hpos => ?_)
    exact (Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hpos.le).symm
  let F : ℕ → ℝ := fun n => if n = 0 then 1 else g (n - 1)
  have hF_pos : ∀ᶠ n : ℕ in atTop, 0 < F n := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually hg_pos] with n hn hpos
    dsimp [F]; rwa [ite_eq_right (by omega : n ≠ 0)]
  have hF_lim : Tendsto (fun n : ℕ => (F n) ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) :=
    shift_subexp_one_div_tendsto_one hg_pos hg_lim
  have hF_le : ∀ᶠ n : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + n),
      F n ≤ statSyracuseDensity p 1 α n r := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually hreach,
      (tendsto_sub_atTop_nat 1).eventually hf_le] with n hn hrch hle r hr
    dsimp [F]; rw [ite_eq_right (by omega : n ≠ 0)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlb := band_excursion_mul2_lower_bound (hB_ne m) hp hp_odd hc1 hα hrch hr
    have hinf : f m ≤ (B m).inf' (hB_ne m) (statSyracuseDensity p 1 α (m + 1)) :=
      Finset.le_inf' _ _ hle
    exact (mul_le_mul_of_nonneg_left hinf (Real.rpow_nonneg (by norm_num) _)).trans hlb
  exact eventually_subexp_min_stat_implies_fekete_floor_one hp hp_odd hα hF_pos hF_lim hF_le

/-- **Certified `p = 3` and `p = 5` instantiations of the `SB #676` shell/entry-band reduction.** -/
theorem p3_p5_entryBand_or_shell_subexp_implies_fekete_floor_one {α : ℝ} {f : ℕ → ℝ} (hα : 0 < α)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1)) :
    ((∀ᶠ M : ℕ in atTop, ∀ s ∈ oddChildLevel2Shell 3 1 (1 + M),
        f M ≤ statSyracuseDensity 3 1 α (M + 1) s) →
      feketeKrasikovFloor 3 α = 1) ∧
    ((∀ᶠ M : ℕ in atTop, ∀ s ∈ oddChildLevel2Shell 5 1 (1 + M),
        f M ≤ statSyracuseDensity 5 1 α (M + 1) s) →
      feketeKrasikovFloor 5 α = 1) :=
  ⟨fun hle => shell_subexp_implies_fekete_floor_one_of_nonWieferich (by decide) (by decide) hα
      orderOf_two_mod_three (by rw [orderOf_two_mod_three]; norm_num [Int.ModEq]) hf_pos hf_lim hle,
   fun hle => shell_subexp_implies_fekete_floor_one_of_nonWieferich (by decide) (by decide) hα
      orderOf_two_mod_five (by rw [orderOf_two_mod_five]; norm_num [Int.ModEq]) hf_pos hf_lim hle⟩

/-! ## 4. Principal Declaration (`SB #680`) -/

/-- **Principal Declaration (`SB #680`: `krasikov_halving_chain_entry_band_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) halving-chain entry-band
confinement, universal off-shell `2`-power scaling and conditional-entropy invariance, exact
`entryBand ↔ exitBand` bijection and non-Wieferich shell sandwich, `p = 7` dead-coset sharpness,
and direct reduction into `SB #676` (`KrasikovSubexpMinToQ1Bridge`). -/
theorem krasikov_halving_chain_entry_band_core :
    (∀ {p M k r : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      r ∈ coprimeModP p (1 + M + 1) →
      (∀ j : ℕ, j < k → mul2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)) →
      statSyracuseDensity p c α (M + 1) r =
        (2 : ℝ) ^ (-(k : ℝ) * α) *
          statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) k r)) ∧
    (∀ {p M k u : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 1 ≤ M →
      u ∈ coprimeModP p (1 + M) →
      (∀ j : ℕ, j < k → mul2PowP p (1 + M) j u ∉ oddChildLevel2Shell p c M) →
      0 < statSyracuseDensity p c α M u →
      missingDigitEntropy p c α M u =
        missingDigitEntropy p c α M (mul2PowP p (1 + M) k u)) ∧
    (∀ {p M : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)),
      0 < α → orderOf (2 : ZMod p) = p - 1 →
      (coprimeModP p (1 + M + 1)).inf' (coprimeModP_nonempty hp (by omega))
          (statSyracuseDensity p c α (M + 1)) =
        (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
          (statSyracuseDensity p c α (M + 1)) ∧
      (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega))
          (statSyracuseDensity p c α (M + 1)) =
        (2 : ℝ) ^ (-((p - 2 : ℕ) : ℝ) * α) *
          (exitBand p c (1 + M + 1)).inf' (exitBand_nonempty hp hp_odd hc (by omega))
            (statSyracuseDensity p c α (M + 1))) ∧
    (∀ {M : ℕ} {α : ℝ}, 0 < α →
      orderOf (2 : ZMod 7) = 3 ∧
      3 ∈ coprimeModP 7 (1 + M + 1) ∧
      3 ∉ activeTwoCoset 7 1 (1 + M + 1) ∧
      statSyracuseDensity 7 1 α (M + 1) 3 = 0) ∧
    (∀ {p : ℕ} {α : ℝ} {f : ℕ → ℝ}, p.Prime → p % 2 = 1 → 0 < α →
      orderOf (2 : ZMod p) = p - 1 →
      (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      (∀ᶠ M : ℕ in atTop, ∀ u ∈ entryBand p 1 (1 + M + 1),
        f M ≤ statSyracuseDensity p 1 α (M + 1) u) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {p : ℕ} {α : ℝ} {B : ℕ → Finset ℕ} {k_max : ℕ → ℕ} {f : ℕ → ℝ},
      p.Prime → p % 2 = 1 → 0 < α → (∀ M : ℕ, (B M).Nonempty) →
      Tendsto (fun M : ℕ => (k_max M : ℝ) / (M : ℝ)) atTop (nhds 0) →
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M + 1), ∃ k : ℕ, k ≤ k_max M ∧
        mul2PowP p (1 + M + 1) k r ∈ B M ∧
        (∀ j : ℕ, j < k → mul2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p 1 (1 + M))) →
      (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      (∀ᶠ M : ℕ in atTop, ∀ v ∈ B M, f M ≤ statSyracuseDensity p 1 α (M + 1) v) →
      feketeKrasikovFloor p α = 1) :=
  ⟨fun hp ho hc hα hr hoff => statSyracuseDensity_off_shell_mul2PowP_eq hp ho hc hα hr hoff,
   fun hp ho hc hα hM hu hoff hpos => missingDigitEntropy_off_shell_mul2PowP_eq hp ho hc hα hM hu hoff hpos,
   fun hp ho hc hα hprim =>
     let h := primRoot_global_min_confined_to_entryBand hp ho hc hα hprim
     ⟨h.1, h.2.1⟩,
   fun hα => p7_dead_coset_entryBand_sharpness hα,
   fun hp ho hα hprim hfp hfl hfle => entryBand_subexp_implies_fekete_floor_one hp ho hα hprim hfp hfl hfle,
   fun hp ho hα hB hk hrch hfp hfl hfle =>
     band_excursion_subexp_implies_fekete_floor_one hp ho hα hB hk hrch hfp hfl hfle⟩

end

end CollatzAnalytic.KrasikovHalvingChainEntryBandCore

-- APAF Bioinformatics | KrasikovHalvingChainEntryBandCore.lean | Approved | 2026-12-26
