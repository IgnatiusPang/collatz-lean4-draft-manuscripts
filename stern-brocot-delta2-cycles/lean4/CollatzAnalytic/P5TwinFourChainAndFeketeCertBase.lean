/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.P5TwinHalvingOrbitNonShieldingBase
import CollatzAnalytic.P5TwinFullUnitReachabilityBase
import CollatzAnalytic.P5TwinFeketeBinaryAndHolderEscapeBase
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.TwinRootElementaryBoundsBase

/-!
# Mod-25 Four-Chain Partition, Pure-Kernel Fekete Certificates, & Threshold Separation (`SB #755`)

Unconditional, zero-axiom formalisation (zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` / `maxRecDepth` overrides; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hubs, zero `KrasikovBellmanMartingaleQuotientBase` or
`KrasikovMultistepTreeDoublingAndWarmGibbsBase`):

1. **Mod-25 four-chain disjoint partition** (`p5_mod25_four_chain_disjoint_partition`):
   partitions all 20 units in `coprimeModP 5 2` into Chain 11 `[11, 22, 19, 13, 1, 2, 4, 8]`,
   Chain 6 `[6, 12, 24, 23]`, Chain 16 `[16, 7, 14, 3]`, and Chain 21 `[21, 17, 9, 18]`
   (16 non-hit pre-hit classes and 4 hit classes `{3, 8, 18, 23}`).
2. **Exact four-chain halving multipliers** (`p5_four_chain_exact_scaling`):
   `2^(3 * α)` on chains 6, 16, 21 and `2^(6 * α)` / `2^(7 * α)` on chain 11 for all
   `M ≥ 2`, `α > 0`, reusing `P5TwinHalvingOrbitNonShieldingBase`.
3. **Lightweight one-step Fekete lower bound** (`feketeKrasikovFloor_ge_one_step_rmin_light`):
   proved directly from `KrasikovFeketeSupermultBase` (`klLiftIter_mono_on`, `klLiftIter_const_mul`,
   `klLiftIter_lift_compat`) with zero heavy transitive imports.
4. **Exact mod-25 relative-ratio collapse** (`p5_mod25_relative_ratio_ge_R0`):
   all 20 mod-25 ratios `hStatIter 5 1 α 1 w / h1Stat 5 α (w % 5)` collapse into the five
   polynomials `P_0, P_2, P_3, P_4, P_5` in `z = 2^(-α)`, with `P_i(z) - P_0(z) ≥ 0` on `(0, 1)`.
5. **Pure-kernel `p5_twin` certificates** (`p5_twin_z_star_bracket`,
   `p5_twin_fekete_ge_316_div_1000`, `p5_twin_alpha_max_lt_seven_fourths`):
   `6368/10000 < twinWeightW 5 < 6370/10000`, `316/1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)`
   (and `3/10` corollary), and `1 - log_5(feketeKrasikovFloor 5 (twinRootS 5)) < 7/4 < 2`.
6. **Three-threshold separation & super-`L^2` divergence** (`p5_three_threshold_separation`,
   `p5_c2_lt_one_iff`, `p5_c2_twin_gt_one`).
7. **Four-regime & `p = 7` dead-coset separation** (`p5_four_regime_and_p7_separation`):
   unfrozen `p5_twin` (`α_max < 7/4 < 2`) vs frozen `p5_a1` (`2206/13981 < 1/5`, `α_max > 2`)
   and frozen `p3_a2` (`4/91 < 1/9`, `α_max > 2`), plus `feketeKrasikovFloor 7 (twinRootS 5) = 0`.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.TwinRootElementaryBoundsBase

/-! ## 1. Mod-25 Four-Chain Disjoint Partition & Exact Halving-Chain Scaling -/

/-- Mod-25 Chain 11 (7 pre-hit classes followed by hit `8`). -/
def p5Chain11 : List ℕ := [11, 22, 19, 13, 1, 2, 4, 8]

/-- Mod-25 Chain 6 (3 pre-hit classes followed by hit `23`). -/
def p5Chain6 : List ℕ := [6, 12, 24, 23]

/-- Mod-25 Chain 16 (3 pre-hit classes followed by hit `3`). -/
def p5Chain16 : List ℕ := [16, 7, 14, 3]

/-- Mod-25 Chain 21 (3 pre-hit classes followed by hit `18`). -/
def p5Chain21 : List ℕ := [21, 17, 9, 18]

/-- Exact disjoint partition of all 20 units in `coprimeModP 5 2` into the four mod-25
doubling chains covering all 16 non-hit pre-hit classes and all 4 hit classes `{3, 8, 18, 23}`. -/
theorem p5_mod25_four_chain_disjoint_partition :
    let s11 := p5Chain11.toFinset
    let s6 := p5Chain6.toFinset
    let s16 := p5Chain16.toFinset
    let s21 := p5Chain21.toFinset
    let pre := (p5Chain11.dropLast ++ p5Chain6.dropLast ++
      p5Chain16.dropLast ++ p5Chain21.dropLast).toFinset
    let hits : Finset ℕ := {8, 23, 3, 18}
    p5Chain11.Nodup ∧ p5Chain6.Nodup ∧ p5Chain16.Nodup ∧ p5Chain21.Nodup ∧
    s11.card = 8 ∧ s6.card = 4 ∧ s16.card = 4 ∧ s21.card = 4 ∧
    Disjoint s11 s6 ∧ Disjoint s11 s16 ∧ Disjoint s11 s21 ∧
    Disjoint s6 s16 ∧ Disjoint s6 s21 ∧ Disjoint s16 s21 ∧
    s11 ∪ s6 ∪ s16 ∪ s21 = coprimeModP 5 2 ∧
    (coprimeModP 5 2).card = 20 ∧
    pre.card = 16 ∧ hits = p5Mod25HitSet ∧ Disjoint pre hits ∧ pre ∪ hits = coprimeModP 5 2 ∧
    (∀ i (hi : i + 1 < p5Chain11.length), (2 * p5Chain11[i]) % 25 = p5Chain11[i + 1]) ∧
    (∀ i (hi : i + 1 < p5Chain6.length), (2 * p5Chain6[i]) % 25 = p5Chain6[i + 1]) ∧
    (∀ i (hi : i + 1 < p5Chain16.length), (2 * p5Chain16[i]) % 25 = p5Chain16[i + 1]) ∧
    (∀ i (hi : i + 1 < p5Chain21.length), (2 * p5Chain21[i]) % 25 = p5Chain21[i + 1]) := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    fun i hi => by
      have hi' : i < 7 := by simp [p5Chain11] at hi; omega
      interval_cases i <;> norm_num [p5Chain11],
    fun i hi => by
      have hi' : i < 3 := by simp [p5Chain6] at hi; omega
      interval_cases i <;> norm_num [p5Chain6],
    fun i hi => by
      have hi' : i < 3 := by simp [p5Chain16] at hi; omega
      interval_cases i <;> norm_num [p5Chain16],
    fun i hi => by
      have hi' : i < 3 := by simp [p5Chain21] at hi; omega
      interval_cases i <;> norm_num [p5Chain21]⟩

private lemma klCycleSum_five_mul2PowP_of_zero {k : ℕ} {α : ℝ}
    (hα : 0 < α) (f : ℕ → ℝ) {r : ℕ} (hr : r ∈ coprimeModP 5 k) :
    ∀ n : ℕ, (∀ j < n, dualCP 5 1 k f (mul2PowP 5 k j r) = 0) →
      klCycleSum 5 1 k α f (mul2PowP 5 k n r) =
        (2 : ℝ) ^ ((n : ℝ) * α) * klCycleSum 5 1 k α f r
  | 0, _ => by simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  | n + 1, hz => by
      have ih := klCycleSum_five_mul2PowP_of_zero hα f hr n (fun j hj => hz j (by omega))
      have hsn : mul2PowP 5 k n r ∈ coprimeModP 5 k := mul2PowP_mem (by decide) (by decide) hr
      have hrec := klCycleSum_exact_recurrence (p := 5) (c := 1) (by decide) (by decide) hα f hsn
      rw [hz n (by omega), mul_zero, add_zero] at hrec
      have hmul := congrArg ((2 : ℝ) ^ α * ·) hrec
      have hcanc : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      rw [← mul_assoc, hcanc, one_mul] at hmul
      have hnext : mul2ModP 5 k (mul2PowP 5 k n r) = mul2PowP 5 k (n + 1) r := by
        unfold mul2ModP mul2PowP; rw [Nat.mul_mod_mod, pow_succ', mul_assoc]
      rw [hnext, ih, ← mul_assoc] at hmul
      have hpow : (2 : ℝ) ^ α * (2 : ℝ) ^ ((n : ℝ) * α) = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      exact hmul.symm.trans (by rw [hpow])

private lemma p5_chain_mod25_step {k j r : ℕ} (hk : 2 ≤ k) :
    mul2PowP 5 k j r % 25 = (2 ^ j * (r % 25)) % 25 := by
  unfold mul2PowP
  have hd : (25 : ℕ) ∣ 5 ^ k := by
    have h := Nat.pow_dvd_pow 5 hk; norm_num at h; exact h
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mul_mod_mod]

/-- Exact halving-chain multipliers for all `M ≥ 2`, `α > 0`, and any `f : ℕ → ℝ`:
`2^(3 * α)` on chains `6, 16, 21`, and `2^(6 * α)` / `2^(7 * α)` on chain `11`
(reusing `halving_orbit_six_step_exact_identity` from `P5TwinHalvingOrbitNonShieldingBase`). -/
theorem p5_four_chain_exact_scaling :
    ∀ M : ℕ, 2 ≤ M → ∀ α : ℝ, 0 < α → ∀ (f : ℕ → ℝ) (r : ℕ), r ∈ coprimeModP 5 M →
      (r % 25 = 6 →
        klCycleSum 5 1 M α f (mul2PowP 5 M 3 r) = (2 : ℝ) ^ (3 * α) * klCycleSum 5 1 M α f r ∧
        mul2PowP 5 M 3 r % 25 = 23) ∧
      (r % 25 = 16 →
        klCycleSum 5 1 M α f (mul2PowP 5 M 3 r) = (2 : ℝ) ^ (3 * α) * klCycleSum 5 1 M α f r ∧
        mul2PowP 5 M 3 r % 25 = 3) ∧
      (r % 25 = 21 →
        klCycleSum 5 1 M α f (mul2PowP 5 M 3 r) = (2 : ℝ) ^ (3 * α) * klCycleSum 5 1 M α f r ∧
        mul2PowP 5 M 3 r % 25 = 18) ∧
      (r % 25 = 11 →
        klCycleSum 5 1 M α f (mul2PowP 5 M 6 r) = (2 : ℝ) ^ (6 * α) * klCycleSum 5 1 M α f r ∧
        klCycleSum 5 1 M α f (mul2PowP 5 M 7 r) = (2 : ℝ) ^ (7 * α) * klCycleSum 5 1 M α f r ∧
        mul2PowP 5 M 6 r % 25 = 4 ∧ mul2PowP 5 M 7 r % 25 = 8) := by
  intro M hM α hα f r hr
  have h3_aux : ∀ e : ℕ, (e = 6 ∨ e = 16 ∨ e = 21) → r % 25 = e →
      klCycleSum 5 1 M α f (mul2PowP 5 M 3 r) = (2 : ℝ) ^ (3 * α) * klCycleSum 5 1 M α f r := by
    intro e he hre
    have hz : ∀ j < 3, dualCP 5 1 M f (mul2PowP 5 M j r) = 0 := fun j hj => by
      refine dualCP_five_eq_zero_of_not_hit M hM f _ ?_
      rw [p5_chain_mod25_step hM, hre]
      rcases he with rfl | rfl | rfl <;> interval_cases j <;> decide
    have h := klCycleSum_five_mul2PowP_of_zero hα f hr 3 hz
    norm_num at h; exact h
  refine ⟨fun h6 => ⟨h3_aux 6 (Or.inl rfl) h6, by rw [p5_chain_mod25_step hM, h6]; decide⟩,
    fun h16 => ⟨h3_aux 16 (Or.inr (Or.inl rfl)) h16, by rw [p5_chain_mod25_step hM, h16]; decide⟩,
    fun h21 => ⟨h3_aux 21 (Or.inr (Or.inr rfl)) h21, by rw [p5_chain_mod25_step hM, h21]; decide⟩,
    fun h11 => ?_⟩
  have h := halving_orbit_six_step_exact_identity M hM α hα f r hr h11
  exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1, by rw [p5_chain_mod25_step hM, h11]; decide⟩

/-! ## 2. Lightweight One-Step Fekete Lower Bound (`KrasikovFeketeSupermultBase` Only) -/

/-- Lightweight standalone Fekete lower bound directly from `KrasikovFeketeSupermultBase`:
for any odd prime `p ≥ 3`, `α > 0`, and `c_lo > 0`, if `h1Stat p α` is strictly positive on
`coprimeModP p 1` and `c_lo * hStatIter p 1 α 0 (w % p) ≤ hStatIter p 1 α 1 w` for all
`w ∈ coprimeModP p 2`, then `c_lo ≤ feketeKrasikovFloor p α`. -/
theorem feketeKrasikovFloor_ge_one_step_rmin_light
    {p : ℕ} {α c_lo : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc_lo : 0 < c_lo)
    (hh1_pos : ∀ u ∈ coprimeModP p 1, 0 < h1Stat p α u)
    (hstep : ∀ w ∈ coprimeModP p 2, c_lo * hStatIter p 1 α 0 (w % p) ≤ hStatIter p 1 α 1 w) :
    c_lo ≤ feketeKrasikovFloor p α := by
  have hlam_pos : 0 < kirchhoffLamP p α := kirchhoffLamP_pos hp hα
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => by
    have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) hd; omega
  have hstep1 : ∀ w ∈ coprimeModP p 2,
      (c_lo * kirchhoffLamP p α) * h1Stat p α (w % p) ≤ klCycleSum p 1 2 α (h1Stat p α) w := fun w hw => by
    have h : c_lo * h1Stat p α (w % p) ≤ klCycleSum p 1 2 α (h1Stat p α) w / kirchhoffLamP p α := by
      simpa [hStatIter, klLiftIter] using hstep w hw
    linarith [(le_div_iff₀ hlam_pos).mp h]
  have hshift : ∀ n s, klLiftIter p 1 α 2 (klCycleSum p 1 2 α (h1Stat p α)) n s =
      klLiftIter p 1 α 1 (h1Stat p α) (n + 1) s := fun n => by
    induction n with
    | zero => intro _; simp [klLiftIter]
    | succ n ihn =>
        intro s
        change klCycleSum p 1 (2 + n + 1) α _ s = klCycleSum p 1 (1 + (n + 1) + 1) α _ s
        rw [show 2 + n + 1 = 1 + (n + 1) + 1 by omega]
        exact klCycleSum_congr_on (fun u _ => ihn u) s
  have hind : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      c_lo ^ M * h1Stat p α (r % p) ≤ hStatIter p 1 α M r := by
    intro M hM; induction M with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => intro r hr; simpa [hStatIter, klLiftIter] using hstep r hr
      | succ m' =>
        intro r hr
        have hr' : r ∈ coprimeModP p (2 + (m' + 1)) := by
          simpa [show 2 + (m' + 1) = 1 + (m' + 1 + 1) by omega] using hr
        have hmono := klLiftIter_mono_on (p := p) (c := 1) (k₀ := 2) hp hα
          (f := fun w => (c_lo * kirchhoffLamP p α) * h1Stat p α (w % p))
          (g := fun w => klCycleSum p 1 2 α (h1Stat p α) w) hstep1 (m' + 1) r hr'
        rw [klLiftIter_const_mul] at hmono
        have hcompat := klLiftIter_lift_compat (p := p) (c := 1) hp hp_odd hc1 hα
          (k₀ := 1) (k₁ := 2) le_rfl (by decide) (h1Stat p α) (m' + 1) hr'
        rw [show p ^ 1 = p by simp] at hcompat
        rw [hcompat, hshift (m' + 1) r] at hmono
        have hd := div_le_div_of_nonneg_right hmono (pow_nonneg hlam_pos.le (m' + 1 + 1))
        have hL : (c_lo * kirchhoffLamP p α) * klLiftIter p 1 α 1 (h1Stat p α) (m' + 1)
            (r % p ^ (1 + (m' + 1))) / (kirchhoffLamP p α) ^ (m' + 1 + 1) =
            c_lo * hStatIter p 1 α (m' + 1) (r % p ^ (1 + (m' + 1))) := by
          unfold hStatIter; rw [pow_succ]; field_simp [hlam_pos.ne']
        rw [hL] at hd
        have hrmod_mem : r % p ^ (1 + (m' + 1)) ∈ coprimeModP p (1 + (m' + 1)) := by
          rw [coprimeModP_mem_iff] at hr ⊢
          exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
            rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2⟩
        have hcomb := (mul_le_mul_of_nonneg_left (ih (by omega) _ hrmod_mem) hc_lo.le).trans hd
        rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega)),
          show c_lo * (c_lo ^ (m' + 1) * h1Stat p α (r % p)) =
            c_lo ^ (m' + 1 + 1) * h1Stat p α (r % p) by rw [pow_succ']; ring] at hcomb
        exact hcomb
  have hne1 := coprimeModP_nonempty hp (le_rfl : 1 ≤ 1)
  set a_lo := (coprimeModP p 1).inf' hne1 (h1Stat p α)
  set a_hi := (coprimeModP p 1).sup' hne1 (h1Stat p α)
  have ha_lo_pos : 0 < a_lo := (Finset.lt_inf'_iff _).mpr hh1_pos
  have ha_hi_pos : 0 < a_hi := lt_of_lt_of_le ha_lo_pos
    (by obtain ⟨u, hu⟩ := hne1; exact (Finset.inf'_le _ hu).trans (Finset.le_sup' _ hu))
  have hrat_pos : 0 < a_lo / a_hi := div_pos ha_lo_pos ha_hi_pos
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := ⟨1, by
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)⟩
  have hbound_M : ∀ M : ℕ, 1 ≤ M →
      (a_lo / a_hi) ^ ((1 : ℝ) / (M : ℝ)) * c_lo ≤ feketeKrasikovFloor p α := fun M hM => by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hmin_ge : (a_lo / a_hi) * c_lo ^ M ≤ minSyracuseDensity p 1 α M := by
      rw [minSyracuseDensity_eq_inf' hp]
      refine Finset.le_inf' _ _ fun r hr => ?_
      have hrmod1 : r % p ∈ coprimeModP p 1 := by
        rw [coprimeModP_mem_iff] at hr ⊢
        exact ⟨by simpa using Nat.mod_lt r hp.pos, by simpa [Nat.mod_mod] using hr.2⟩
      have h1 : a_lo * c_lo ^ M ≤ hStatIter p 1 α M r := by
        linarith [hind M hM r hr,
          mul_le_mul_of_nonneg_left (Finset.inf'_le (h1Stat p α) hrmod1) (pow_nonneg hc_lo.le M)]
      have h2 : hStatIter p 1 α M r ≤ a_hi * normalizedSyracuseDensity p 1 α M r := by
        have hhi := klLiftIter_mono_on (p := p) (c := 1) (k₀ := 1) hp hα
          (f := h1Stat p α) (g := fun _ => a_hi * 1)
          (fun u hu => by simpa only [mul_one] using Finset.le_sup' (h1Stat p α) hu) M r hr
        rw [klLiftIter_const_mul] at hhi; unfold hStatIter normalizedSyracuseDensity
        linarith [div_le_div_of_nonneg_right hhi (pow_nonneg hlam_pos.le M),
          show a_hi * klLiftIter p 1 α 1 (fun _ => 1) M r / (kirchhoffLamP p α) ^ M =
            a_hi * (klLiftIter p 1 α 1 (fun _ => 1) M r / (kirchhoffLamP p α) ^ M) by ring]
      rw [show (a_lo / a_hi) * c_lo ^ M = (a_lo * c_lo ^ M) / a_hi by ring, div_le_iff₀ ha_hi_pos]
      linarith
    have hrp := Real.rpow_le_rpow (by positivity) hmin_ge (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    rw [Real.mul_rpow hrat_pos.le (pow_nonneg hc_lo.le M), ← Real.rpow_natCast c_lo M,
      ← Real.rpow_mul hc_lo.le, mul_one_div_cancel hM_pos.ne', Real.rpow_one] at hrp
    exact hrp.trans (le_ciSup hbdd ⟨M, hM⟩)
  have hlhs_t : Tendsto (fun M : ℕ => (a_lo / a_hi) ^ ((1 : ℝ) / (M : ℝ)) * c_lo) atTop (nhds c_lo) := by
    have hc := (Real.continuousAt_const_rpow hrat_pos.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at hc; simpa using hc.mul_const c_lo
  exact le_of_tendsto_of_tendsto hlhs_t tendsto_const_nhds ((eventually_ge_atTop (1 : ℕ)).mono hbound_M)

/-! ## 3. Exact Mod-25 Relative-Ratio Collapse (`P_0, P_2, P_3, P_4, P_5`) -/

/-- Exact mod-25 minimal relative-fibre ratio `R_0(z) = 5(1 - z)(z^4 + z^11 + z^13 + z^18)/(1 - z^20)`. -/
def p5R0 (z : ℝ) : ℝ :=
  5 * (1 - z) * (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) / (1 - z ^ 20)

private lemma h1Stat_five_eq_z {α : ℝ} (hα : 0 < α) :
    let z : ℝ := (2 : ℝ) ^ (-α)
    let c₀ : ℝ := ((1 - (2 : ℝ) ^ (-(4 : ℝ) * α)) * kirchhoffLamP 5 α)⁻¹ * ((5 : ℝ) / 2) ^ α
    0 < c₀ ∧
    h1Stat 5 α 1 = c₀ * z ^ 3 ∧
    h1Stat 5 α 2 = c₀ * z ^ 2 ∧
    h1Stat 5 α 3 = c₀ * 1 ∧
    h1Stat 5 α 4 = c₀ * z := by
  intro z c₀
  have hden_pos : 0 < (1 - (2 : ℝ) ^ (-(4 : ℝ) * α)) * kirchhoffLamP 5 α := mul_pos
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -(4 : ℝ) * α < 0)])
    (kirchhoffLamP_pos (by decide) hα)
  have hc0_pos : 0 < c₀ := mul_pos (inv_pos.mpr hden_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  have hz_pow : ∀ n : ℕ, (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) = z ^ n := fun n => by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  refine ⟨hc0_pos, ?_, ?_, ?_, ?_⟩
  · unfold h1Stat; dsimp only [c₀]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
    rw [show (-(3 * α) : ℝ) = -((3 : ℕ) : ℝ) * α by norm_num, hz_pow 3]; ring
  · unfold h1Stat; dsimp only [c₀]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
    rw [show (-(2 * α) : ℝ) = -((2 : ℕ) : ℝ) * α by norm_num, hz_pow 2]; ring
  · unfold h1Stat; dsimp only [c₀]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
  · unfold h1Stat; dsimp only [c₀]
    norm_num [Finset.sum_range_succ, Finset.range_zero]
    rw [show (-α : ℝ) = -((1 : ℕ) : ℝ) * α by norm_num, hz_pow 1]; ring

private lemma p5_mod25_ratio_eq_poly {α : ℝ} (hα : 0 < α) {w : ℕ} (hw : w ∈ coprimeModP 5 2) :
    let z : ℝ := (2 : ℝ) ^ (-α)
    let P0 : ℝ := z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18
    let P2 : ℝ := z ^ 3 + z ^ 5 + z ^ 10 + z ^ 16
    let P3 : ℝ := z ^ 2 + z ^ 8 + z ^ 15 + z ^ 17
    let P4 : ℝ := z + z ^ 6 + z ^ 12 + z ^ 19
    let P5 : ℝ := 1 + z ^ 7 + z ^ 9 + z ^ 14
    let pref : ℝ := 5 * (1 - z) / (1 - z ^ 20)
    hStatIter 5 1 α 1 w / h1Stat 5 α (w % 5) = pref *
      if w ∈ ({11, 13, 19, 22} : Finset ℕ) then P0
      else if w ∈ ({3, 7, 14, 16} : Finset ℕ) then P2
      else if w ∈ ({9, 17, 18, 21} : Finset ℕ) then P3
      else if w ∈ ({6, 12, 23, 24} : Finset ℕ) then P4
      else P5 := by
  intro z P0 P2 P3 P4 P5 pref
  obtain ⟨hc0_pos, hh1, hh2, hh3, hh4⟩ := h1Stat_five_eq_z hα
  set c₀ : ℝ := ((1 - (2 : ℝ) ^ (-(4 : ℝ) * α)) * kirchhoffLamP 5 α)⁻¹ * ((5 : ℝ) / 2) ^ α
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz_lt1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1z20_pos : 0 < 1 - z ^ 20 := by linarith [pow_lt_one₀ hz_pos.le hz_lt1 (by decide : 20 ≠ 0)]
  have hz_pow : ∀ n : ℕ, (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) = z ^ n := fun n => by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hpref_eq : ((1 - (2 : ℝ) ^ (-(20 : ℝ) * α))⁻¹ * ((5 : ℝ) / 2) ^ α) / kirchhoffLamP 5 α = pref := by
    dsimp only [pref]
    rw [show (-(20 : ℝ) * α) = -((20 : ℕ) : ℝ) * α by norm_num, hz_pow 20]
    unfold kirchhoffLamP
    have h5a : (0 : ℝ) < (5 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    have h2a : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num,
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 5), Real.rpow_one]
    have hz_inv : z = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) α
    rw [hz_inv]
    field_simp [h5a.ne', h2a.ne', (sub_pos.mpr h2gt1).ne', h1z20_pos.ne']
  have hcop1 : coprimeModP 5 1 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hdual_val : ∀ s : ℕ,
      dualCP 5 1 2 (h1Stat 5 α) s =
        ((1 - (2 : ℝ) ^ (-(4 : ℝ) * α)) * kirchhoffLamP 5 α)⁻¹ * ((5 : ℝ) / 2) ^ α *
          (if s = 3 then z ^ 3 else if s = 18 then z ^ 2 else if s = 8 then 1
           else if s = 23 then z else 0) := fun s => by
    unfold dualCP
    rw [show (2 - 1 : ℕ) = 1 by decide, hcop1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [show oddChildModP 5 1 2 1 = 3 by decide, show oddChildModP 5 1 2 2 = 18 by decide,
      show oddChildModP 5 1 2 3 = 8 by decide, show oddChildModP 5 1 2 4 = 23 by decide,
      hh1, hh2, hh3, hh4]
    split_ifs <;> first | omega | ring
  have htot : Nat.totient (5 ^ 2) = 20 := by decide
  have hratio_raw : hStatIter 5 1 α 1 w / h1Stat 5 α (w % 5) =
      pref * ((∑ j ∈ Finset.range 20, z ^ j *
        (let s := mul2PowP 5 2 j w
         if s = 3 then z ^ 3 else if s = 18 then z ^ 2 else if s = 8 then 1
         else if s = 23 then z else 0)) /
        (if w % 5 = 1 then z ^ 3 else if w % 5 = 2 then z ^ 2 else if w % 5 = 3 then 1
         else z)) := by
    have hstat : hStatIter 5 1 α 1 w =
        c₀ * pref * ∑ j ∈ Finset.range 20, z ^ j *
          (let s := mul2PowP 5 2 j w
           if s = 3 then z ^ 3 else if s = 18 then z ^ 2 else if s = 8 then 1
           else if s = 23 then z else 0) := by
      have h1 : hStatIter 5 1 α 1 w = klCycleSum 5 1 2 α (h1Stat 5 α) w / kirchhoffLamP 5 α := by
        simp [hStatIter, klLiftIter]
      rw [h1]; unfold klCycleSum; dsimp only
      rw [htot, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num,
        show (-((20 : ℕ) : ℝ) * α) = -(20 : ℝ) * α by norm_num]
      simp_rw [hdual_val, hz_pow]
      have hpull : (∑ j ∈ Finset.range 20, z ^ j * ((5 : ℝ) / 2) ^ α *
            (c₀ * (if mul2PowP 5 2 j w = 3 then z ^ 3
               else if mul2PowP 5 2 j w = 18 then z ^ 2
               else if mul2PowP 5 2 j w = 8 then 1
               else if mul2PowP 5 2 j w = 23 then z else 0))) =
          ((5 : ℝ) / 2) ^ α * c₀ * ∑ j ∈ Finset.range 20, z ^ j *
            (if mul2PowP 5 2 j w = 3 then z ^ 3
             else if mul2PowP 5 2 j w = 18 then z ^ 2
             else if mul2PowP 5 2 j w = 8 then 1
             else if mul2PowP 5 2 j w = 23 then z else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, ← hpref_eq]; ring
    have hw_mod : w % 5 = 1 ∨ w % 5 = 2 ∨ w % 5 = 3 ∨ w % 5 = 4 := by
      have := (coprimeModP_mem_iff.mp hw).2; omega
    have hh_w : h1Stat 5 α (w % 5) = c₀ *
        (if w % 5 = 1 then z ^ 3 else if w % 5 = 2 then z ^ 2 else if w % 5 = 3 then 1 else z) := by
      rcases hw_mod with h | h | h | h <;> rw [h]
      · simpa using hh1
      · simpa using hh2
      · simpa using hh3
      · simpa using hh4
    rw [hstat, hh_w]; field_simp [hc0_pos.ne']
  rw [hratio_raw]; congr 1
  have hw_cases : w ∈ ({1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24} : Finset ℕ) := by
    rwa [← (by decide : coprimeModP 5 2 = {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24})]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_cases
  rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Finset.mem_insert, Finset.mem_singleton, mul2PowP, P0, P2, P3, P4, P5]
    norm_num; field_simp [hz_pos.ne']

/-- Exact algebraic collapse of all 20 mod-25 relative ratios into `P_0, P_2, P_3, P_4, P_5`,
with manifest positivity `P_i(z) - P_0(z) ≥ 0` on `(0, 1)`, proving `p5R0 (2^(-α))` is a
universal lower bound for all `α > 0` and `w ∈ coprimeModP 5 2`. -/
theorem p5_mod25_relative_ratio_ge_R0 {α : ℝ} (hα : 0 < α) {w : ℕ} (hw : w ∈ coprimeModP 5 2) :
    p5R0 ((2 : ℝ) ^ (-α)) ≤ hStatIter 5 1 α 1 w / h1Stat 5 α (w % 5) := by
  rw [p5_mod25_ratio_eq_poly hα hw]
  set z : ℝ := (2 : ℝ) ^ (-α)
  have hz0 : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1z20 : 0 < 1 - z ^ 20 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 20 ≠ 0)]
  have hpref_nn : 0 ≤ 5 * (1 - z) / (1 - z ^ 20) := div_nonneg (by linarith) h1z20.le
  rw [show p5R0 z = 5 * (1 - z) / (1 - z ^ 20) * (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) by
    unfold p5R0; ring]
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  have hd2 : 0 ≤ (z ^ 3 + z ^ 5 + z ^ 10 + z ^ 16) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) := by
    have heq : (z ^ 3 + z ^ 5 + z ^ 10 + z ^ 16) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) =
        z ^ 3 * (1 - z) + z ^ 5 * (1 - z ^ 6) + z ^ 10 * (1 - z ^ 3) + z ^ 16 * (1 - z ^ 2) := by ring
    rw [heq]
    have h6 : z ^ 6 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have h3 : z ^ 3 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have h2 : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by positivity) (by linarith))) (mul_nonneg (by positivity) (by linarith)))
      (mul_nonneg (by positivity) (by linarith))
  have hd3 : 0 ≤ (z ^ 2 + z ^ 8 + z ^ 15 + z ^ 17) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) := by
    have heq : (z ^ 2 + z ^ 8 + z ^ 15 + z ^ 17) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) =
        z ^ 2 * (1 - z ^ 2) * (1 - z ^ 11) + z ^ 8 * (1 - z ^ 3) + z ^ 17 * (1 - z) := by ring
    rw [heq]
    have h2 : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have h11 : z ^ 11 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have h3 : z ^ 3 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      (mul_nonneg (by positivity) (by linarith))) (mul_nonneg (by positivity) (by linarith))
  have hd4 : 0 ≤ (z + z ^ 6 + z ^ 12 + z ^ 19) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) := by
    have heq : (z + z ^ 6 + z ^ 12 + z ^ 19) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) =
        z * (1 - z ^ 3) + z ^ 6 * (1 - z ^ 5) + z ^ 12 * (1 - z) * (1 - z ^ 6) := by ring
    rw [heq]
    have h3 : z ^ 3 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have h5 : z ^ 5 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    have h6 : z ^ 6 ≤ 1 := pow_le_one₀ hz0.le hz1.le
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by positivity) (by linarith)))
      (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hd5 : 0 ≤ (1 + z ^ 7 + z ^ 9 + z ^ 14) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) := by
    have heq : (1 + z ^ 7 + z ^ 9 + z ^ 14) - (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) =
        (1 + z ^ 7 + z ^ 9 + z ^ 14) * (1 - z ^ 4) := by ring
    rw [heq]
    exact mul_nonneg (by positivity) (by linarith [pow_le_one₀ hz0.le hz1.le (n := 4)])
  split_ifs <;> linarith

/-! ## 4. Pure-Kernel `p5_twin` Brackets, Fekete Floor, & `α_max < 7/4 < 2` -/

/-- Pure-kernel rational bracket for `z_*(5) = twinWeightW 5`, derived directly from SB #754's
`p5_twin_root_and_six_step_multiplier_bracket` (`1498/100 < 2^(6 * s_*(5)) < 1499/100`). -/
theorem p5_twin_z_star_bracket :
    (6368 / 10000 : ℝ) < twinWeightW 5 ∧ twinWeightW 5 < (6370 / 10000 : ℝ) := by
  have hb := p5_twin_root_and_six_step_multiplier_bracket
  have hw_pos : 0 < twinWeightW 5 := by linarith [(twinRoot_spec (p := 5) (by decide)).2.2.2.2.1]
  have hw6 : (twinWeightW 5) ^ 6 = ((2 : ℝ) ^ (6 * twinRootS 5))⁻¹ := by
    unfold twinWeightW
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hlo6 : ((6368 / 10000 : ℝ)) ^ 6 < (twinWeightW 5) ^ 6 := by
    rw [hw6]
    have hinv : (1499 / 100 : ℝ)⁻¹ < ((2 : ℝ) ^ (6 * twinRootS 5))⁻¹ :=
      inv_strictAnti₀ (by linarith [hb.2.2.1]) hb.2.2.2
    exact lt_trans (by norm_num : ((6368 / 10000 : ℝ)) ^ 6 < (1499 / 100 : ℝ)⁻¹) hinv
  have hhi6 : (twinWeightW 5) ^ 6 < ((6370 / 10000 : ℝ)) ^ 6 := by
    rw [hw6]
    have hinv : ((2 : ℝ) ^ (6 * twinRootS 5))⁻¹ < (1498 / 100 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1498 / 100) hb.2.2.1
    exact lt_trans hinv (by norm_num : (1498 / 100 : ℝ)⁻¹ < ((6370 / 10000 : ℝ)) ^ 6)
  exact ⟨(pow_lt_pow_iff_left₀ (by norm_num) hw_pos.le (by decide : 6 ≠ 0)).mp hlo6,
    (pow_lt_pow_iff_left₀ hw_pos.le (by norm_num) (by decide : 6 ≠ 0)).mp hhi6⟩

/-- Pure-kernel `p5_twin` Fekete lower bound: `316/1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)`
(and clean corollary `3/10 ≤ feketeKrasikovFloor 5 (twinRootS 5)`). -/
theorem p5_twin_fekete_ge_316_div_1000 :
    (316 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
    (3 / 10 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hzb := p5_twin_z_star_bracket
  set z : ℝ := twinWeightW 5
  have hz_eq : (2 : ℝ) ^ (-twinRootS 5) = z := rfl
  have hz_pos : 0 < z := by linarith [hzb.1]
  have hz_lt1 : z < 1 := by linarith [hzb.2]
  have hR0_ge : (316 / 1000 : ℝ) ≤ p5R0 z := by
    unfold p5R0
    have hnum_lo : (6368 / 10000 : ℝ) ^ 4 + (6368 / 10000 : ℝ) ^ 11 +
        (6368 / 10000 : ℝ) ^ 13 + (6368 / 10000 : ℝ) ^ 18 ≤
        z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18 := by
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6368 / 10000) hzb.1.le 4
      have h11 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6368 / 10000) hzb.1.le 11
      have h13 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6368 / 10000) hzb.1.le 13
      have h18 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6368 / 10000) hzb.1.le 18
      linarith
    have h1mz_lo : (1 - 6370 / 10000 : ℝ) ≤ 1 - z := by linarith [hzb.2]
    have hden_pos : 0 < 1 - z ^ 20 := by linarith [pow_lt_one₀ hz_pos.le hz_lt1 (by decide : 20 ≠ 0)]
    have hden_hi : 1 - z ^ 20 ≤ 1 - (6368 / 10000 : ℝ) ^ 20 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6368 / 10000) hzb.1.le 20]
    have hden_hi_pos : 0 < 1 - (6368 / 10000 : ℝ) ^ 20 := by norm_num
    have hnum_rat : (316 / 1000 : ℝ) * (1 - (6368 / 10000 : ℝ) ^ 20) ≤
        5 * (1 - 6370 / 10000 : ℝ) *
          ((6368 / 10000 : ℝ) ^ 4 + (6368 / 10000 : ℝ) ^ 11 +
           (6368 / 10000 : ℝ) ^ 13 + (6368 / 10000 : ℝ) ^ 18) := by norm_num
    rw [le_div_iff₀ hden_pos]
    calc (316 / 1000 : ℝ) * (1 - z ^ 20)
        ≤ (316 / 1000 : ℝ) * (1 - (6368 / 10000 : ℝ) ^ 20) := by nlinarith
      _ ≤ 5 * (1 - 6370 / 10000 : ℝ) *
            ((6368 / 10000 : ℝ) ^ 4 + (6368 / 10000 : ℝ) ^ 11 +
             (6368 / 10000 : ℝ) ^ 13 + (6368 / 10000 : ℝ) ^ 18) := hnum_rat
      _ ≤ 5 * (1 - z) * (z ^ 4 + z ^ 11 + z ^ 13 + z ^ 18) := by
          refine mul_le_mul (by linarith) hnum_lo (by norm_num) (by linarith)
  have hh1_pos : ∀ u ∈ coprimeModP 5 1, 0 < h1Stat 5 (twinRootS 5) u := by
    obtain ⟨hc0_pos, hh1, hh2, hh3, hh4⟩ := h1Stat_five_eq_z hs.1
    intro u hu
    have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by
      have := coprimeModP_mem_iff.mp hu; norm_num at this; omega
    rcases hu_cases with rfl | rfl | rfl | rfl
    · rw [hh1]; positivity
    · rw [hh2]; positivity
    · rw [hh3]; positivity
    · rw [hh4]; positivity
  have hge316 : (316 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) :=
    feketeKrasikovFloor_ge_one_step_rmin_light (by decide) (by decide) hs.1 (by norm_num) hh1_pos
      fun w hw => by
        have hw1 : w % 5 ∈ coprimeModP 5 1 := by
          rw [coprimeModP_mem_iff] at hw ⊢
          exact ⟨by simpa using Nat.mod_lt w (by decide : 0 < 5), by simpa [Nat.mod_mod] using hw.2⟩
        have hpos_w := hh1_pos (w % 5) hw1
        have hrat := hR0_ge.trans (p5_mod25_relative_ratio_ge_R0 hs.1 hw)
        simpa [hStatIter, klLiftIter] using (le_div_iff₀ hpos_w).mp hrat
  exact ⟨hge316, le_trans (by norm_num) hge316⟩

/-- Exact pure-kernel upper bound on `α_max(ν_{5, s_*(5)})`:
`1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < 7 / 4 < 2`
(from `(3 / 10)^4 = 81 / 10000 > 1 / 125 = 5^(-3)`). -/
theorem p5_twin_alpha_max_lt_seven_fourths :
    1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (7 / 4 : ℝ) ∧
    1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < 2 := by
  have hge : (3 / 10 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) := p5_twin_fekete_ge_316_div_1000.2
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlt_pow : (1 / 125 : ℝ) < (3 / 10 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog_ineq : -3 * Real.log 5 < 4 * Real.log (3 / 10 : ℝ) := by
    have h := Real.log_lt_log (by norm_num) hlt_pow
    rw [Real.log_pow, show (1 / 125 : ℝ) = ((5 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num,
      Real.log_inv, Real.log_pow] at h
    push_cast at h; linarith
  have hlog_mono : Real.log (3 / 10 : ℝ) ≤ Real.log (feketeKrasikovFloor 5 (twinRootS 5)) :=
    Real.log_le_log (by norm_num) hge
  have hfrac : -(3 / 4 : ℝ) < Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 := by
    rw [lt_div_iff₀ hlog5_pos]; linarith
  exact ⟨by linarith, by linarith⟩

/-! ## 5. Three-Threshold Separation & Super-`L^2` Divergence -/

/-- Exact three-threshold separation for `p = 5`:
`log_2(5/4) < log_2(3/2) < twinRootS 5 < 1`, plus exact suffix-contraction equivalence
`5 * (1 - 2^(-α)) < 1 ↔ α < log_2(5/4)`. -/
theorem p5_three_threshold_separation :
    Real.log (5 / 4) / Real.log 2 < Real.log (3 / 2) / Real.log 2 ∧
    Real.log (3 / 2) / Real.log 2 < twinRootS 5 ∧
    twinRootS 5 < 1 ∧
    (∀ α : ℝ, 0 < α →
      (5 * (1 - (2 : ℝ) ^ (-α)) < 1 ↔ α < Real.log (5 / 4) / Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (5 / 4) / Real.log 2 < Real.log (3 / 2) / Real.log 2 :=
    div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hl2
  have h2 : Real.log (3 / 2) / Real.log 2 < twinRootS 5 := by
    rw [div_lt_iff₀ hl2]
    have h6 : ((3 / 2 : ℝ)) ^ 6 < (2 : ℝ) ^ (6 * twinRootS 5) :=
      lt_trans (by norm_num : ((3 / 2 : ℝ)) ^ 6 < 1498 / 100)
        p5_twin_root_and_six_step_multiplier_bracket.2.2.1
    have hlog := Real.log_lt_log (by positivity) h6
    rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    push_cast at hlog; linarith
  have h3 : twinRootS 5 < 1 := (twinRoot_spec (p := 5) (by decide)).2.1
  refine ⟨h1, h2, h3, fun α _ => ?_⟩
  have h2a : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hneg : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
  constructor <;> intro h
  · rw [hneg] at h
    have hlt : (2 : ℝ) ^ α < 5 / 4 := by
      have h' : 4 / 5 < ((2 : ℝ) ^ α)⁻¹ := by linarith
      have := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 4 / 5) h2a).mp h'
      norm_num at this; exact this
    have hlog := Real.log_lt_log h2a hlt
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    exact (lt_div_iff₀ hl2).mpr (by linarith)
  · have hlog : α * Real.log 2 < Real.log (5 / 4) := (lt_div_iff₀ hl2).mp h
    have hlt : (2 : ℝ) ^ α < 5 / 4 := by
      rw [← Real.log_lt_log_iff h2a (by norm_num : (0 : ℝ) < 5 / 4),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact hlog
    rw [hneg]
    have hinv : (4 / 5 : ℝ) < ((2 : ℝ) ^ α)⁻¹ := by
      simpa using inv_strictAnti₀ h2a hlt
    linarith

/-- Exact mean-square Parseval contraction equivalence for `p = 5`:
`cTwoConst 5 (2^(-α)) < 1 ↔ α < log_2(3/2)`. -/
theorem p5_c2_lt_one_iff {α : ℝ} (hα : 0 < α) :
    cTwoConst 5 ((2 : ℝ) ^ (-α)) < 1 ↔ α < Real.log (3 / 2) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2a : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hneg : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
  have hden : 0 < 1 + (2 : ℝ) ^ (-α) := by positivity
  unfold cTwoConst
  rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, div_lt_one hden, hneg]
  have _ := hα
  constructor <;> intro h
  · have hlt : (2 : ℝ) ^ α < 3 / 2 := by
      have h' : 2 / 3 < ((2 : ℝ) ^ α)⁻¹ := by linarith
      have := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 3) h2a).mp h'
      norm_num at this; exact this
    have hlog := Real.log_lt_log h2a hlt
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    exact (lt_div_iff₀ hl2).mpr (by linarith)
  · have hlog : α * Real.log 2 < Real.log (3 / 2) := (lt_div_iff₀ hl2).mp h
    have hlt : (2 : ℝ) ^ α < 3 / 2 := by
      rw [← Real.log_lt_log_iff h2a (by norm_num : (0 : ℝ) < 3 / 2),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact hlog
    have hinv : (2 / 3 : ℝ) < ((2 : ℝ) ^ α)⁻¹ := by
      simpa using inv_strictAnti₀ h2a hlt
    linarith

/-- Super-`L^2` divergence at the `p = 5` twin root: `1 < cTwoConst 5 (twinWeightW 5)`. -/
theorem p5_c2_twin_gt_one : 1 < cTwoConst 5 (twinWeightW 5) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hnot : ¬ (cTwoConst 5 ((2 : ℝ) ^ (-twinRootS 5)) < 1) := fun hlt =>
    not_lt_of_gt p5_three_threshold_separation.2.1 ((p5_c2_lt_one_iff hs.1).mp hlt)
  have hne : cTwoConst 5 ((2 : ℝ) ^ (-twinRootS 5)) ≠ 1 := by
    have hz : (2 : ℝ) ^ (-twinRootS 5) < 6370 / 10000 := p5_twin_z_star_bracket.2
    unfold cTwoConst
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num]
    have hden : 0 < 1 + (2 : ℝ) ^ (-twinRootS 5) := by positivity
    intro heq
    rw [div_eq_one_iff_eq hden.ne'] at heq
    linarith
  exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)

/-! ## 6. Four-Regime Wall 3 Separation & `p = 7` Dead-Coset Separation -/

/-- Exact separation across the `α_max = 2` boundary and `p = 7` dead coset:
1. Unfrozen `p5_twin` (`p = 5, α = s_*(5)`): `316/1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)`
   and `α_max < 7/4 < 2`;
2. Frozen `p5_a1` (`p = 5, α = 1`): exact mod-25 ratio at `w = 11` is `2206/13981 < 1/5`,
   giving `2 < 1 - log_5(2206/13981)`;
3. Frozen `p3_a2` (`p = 3, α = 2`): exact mod-9 ratio at `w = 5` is `4/91 < 1/9`,
   giving `2 < 1 - log_3(4/91)`;
4. Dead coset `p = 7` (`α = s_*(5)`): `minSyracuseDensity 7 1 (twinRootS 5) 1 = 0` and
   `feketeKrasikovFloor 7 (twinRootS 5) = 0` (reusing `p7_dead_coset_fekete_zero`). -/
theorem p5_four_regime_and_p7_separation :
    ((316 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
      1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (7 / 4 : ℝ) ∧
      1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < 2) ∧
    (hStatIter 5 1 1 1 11 / h1Stat 5 1 (11 % 5) = (2206 / 13981 : ℝ) ∧
      (2206 / 13981 : ℝ) < 1 / 5 ∧
      2 < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5) ∧
    (hStatIter 3 1 2 1 5 / h1Stat 3 2 (5 % 3) = (4 / 91 : ℝ) ∧
      (4 / 91 : ℝ) < 1 / 9 ∧
      2 < 1 - Real.log (4 / 91 : ℝ) / Real.log 3) ∧
    (minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  -- Frozen p5_a1 at w = 11 (z = 1/2)
  have hp5_a1_eq : hStatIter 5 1 1 1 11 / h1Stat 5 1 (11 % 5) = (2206 / 13981 : ℝ) := by
    have hmem11 : 11 ∈ coprimeModP 5 2 := by decide
    have h := p5_mod25_ratio_eq_poly (α := 1) one_pos hmem11
    rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num] at h
    norm_num at h
    exact h
  have hp5_a1_log : 2 < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5 := by
    have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlt : Real.log (2206 / 13981 : ℝ) < -Real.log 5 := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (by norm_num) (by norm_num : (2206 / 13981 : ℝ) < 5⁻¹)
    rw [show (2 : ℝ) < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5 ↔
      Real.log (2206 / 13981 : ℝ) / Real.log 5 < -1 by constructor <;> intro h <;> linarith,
      div_lt_iff₀ hl5]
    linarith
  -- Frozen p3_a2 at w = 5 (z = 1/4)
  have hp3_a2_eq : hStatIter 3 1 2 1 5 / h1Stat 3 2 (5 % 3) = (4 / 91 : ℝ) := by
    have hlam3_val : kirchhoffLamP 3 2 = 1 := by unfold kirchhoffLamP; norm_num
    have hh1_1 : h1Stat 3 2 1 = (16 / 15 : ℝ) * (1 / 4) * (9 / 4) := by
      unfold h1Stat; rw [hlam3_val]; norm_num [Finset.sum_range_succ, Finset.range_zero]
    have hh1_2 : h1Stat 3 2 2 = (16 / 15 : ℝ) * (9 / 4) := by
      unfold h1Stat; rw [hlam3_val]; norm_num [Finset.sum_range_succ, Finset.range_zero]
    have hcop31 : coprimeModP 3 1 = ({1, 2} : Finset ℕ) := by decide
    have hdual3 : ∀ s : ℕ, dualCP 3 1 2 (h1Stat 3 2) s =
        (if s = 2 then h1Stat 3 2 1 else 0) + (if s = 8 then h1Stat 3 2 2 else 0) := fun s => by
      unfold dualCP
      rw [show (2 - 1 : ℕ) = 1 by decide, hcop31, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide]
      simp [eq_comm]
    have hstat5 : hStatIter 3 1 2 1 5 = (4 / 91 : ℝ) * h1Stat 3 2 2 := by
      have h1 : hStatIter 3 1 2 1 5 = klCycleSum 3 1 2 2 (h1Stat 3 2) 5 / kirchhoffLamP 3 2 := by
        simp [hStatIter, klLiftIter]
      rw [h1, hlam3_val, div_one]; unfold klCycleSum; dsimp only
      rw [show Nat.totient (3 ^ 2) = 6 by decide]
      simp_rw [hdual3, mul2PowP]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      rw [hh1_1, hh1_2]; norm_num
    rw [show 5 % 3 = 2 by decide, hstat5]
    have hh2_ne : h1Stat 3 2 2 ≠ 0 := by rw [hh1_2]; norm_num
    field_simp [hh2_ne]
  have hp3_a2_log : 2 < 1 - Real.log (4 / 91 : ℝ) / Real.log 3 := by
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlt : Real.log (4 / 91 : ℝ) < -Real.log 3 := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (by norm_num) (by norm_num : (4 / 91 : ℝ) < 3⁻¹)
    rw [show (2 : ℝ) < 1 - Real.log (4 / 91 : ℝ) / Real.log 3 ↔
      Real.log (4 / 91 : ℝ) / Real.log 3 < -1 by constructor <;> intro h <;> linarith,
      div_lt_iff₀ hl3]
    linarith
  exact ⟨⟨p5_twin_fekete_ge_316_div_1000.1,
      p5_twin_alpha_max_lt_seven_fourths.1, p5_twin_alpha_max_lt_seven_fourths.2⟩,
    ⟨hp5_a1_eq, by norm_num, hp5_a1_log⟩,
    ⟨hp3_a2_eq, by norm_num, hp3_a2_log⟩,
    p7_dead_coset_fekete_zero hs.1⟩

end

end CollatzAnalytic

/- APAF Bioinformatics | P5TwinFourChainAndFeketeCertBase.lean | Approved | 2026-12-31 -/
