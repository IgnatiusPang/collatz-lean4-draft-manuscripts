/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
import CollatzAnalytic.KrasikovStationaryMartingaleBase

/-!
# Power-Mean & Spike-Capped Fekete Escape, Concrete `p = 3` Martingale, & `3`-Adic Anti-Starvation (`#641`)

Unconditional `0`-axiom upgrades on top of `#638` (`KrasikovFeketeSpectralCollapseCore` and
`KrasikovStationaryMartingaleBase`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **`spike_capped_subsolution_fekete_escape` & `ReachesSeed` bridge:**
   Any positive test function `g > 0` on `R_{1 + B}` (such as `min (h_B u) C`) satisfying
   `γ * g (r % p^(1 + B)) ≤ klLiftIter p c α (1 + B) g B r / λ_p(α)^B` on `R_{1 + 2B}` forces
   `γ ^ (1 / B) ≤ feketeKrasikovFloor p α`, yielding `|ReachesSeed(w) ∩ [1, X]| ≥ (c_k / w^α) X^α`
   whenever `1 < γ ^ (1 / B) * λ_3(α)`.
2. **`power_mean_jensen_q_escape_lower_bound`:**
   For every `θ ∈ (0, 1]`, `c_B ≤ E_{Q_B}[h_B^θ]` implies `c_B ^ (1 / (θ * B)) ≤ feketeKrasikovFloor p α`.
3. **`concrete_p3_stationary_martingale_conservation`:**
   Explicit closed-form level-`1` eigenweight `p3StatSeed c α` discharging
   `hStatIter_cylinder_avg_of_base` unconditionally for all `M ≥ 0`, `3 ∤ c`, and `α > 0`.
4. **`feketeKrasikovFloor_lowerSemicontinuous` & `three_adic_sibling_anti_starvation`:**
   Lower semicontinuity of `α ↦ feketeKrasikovFloor p α` on `(0, ∞)`, and exact `p = 3` sibling
   identity `v_{a + 2}(r) = 4 * v_a(r) + c` escaping `7 * c mod 9 → 2 * c mod 9`.
-/

namespace CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovRealDualReachBridgeBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.SeedInvariantBackwardTree

private lemma lift_exists_coprime_loc {p k m r₀ : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hr₀ : r₀ ∈ coprimeModP p k) :
    ∃ r ∈ coprimeModP p m, r % p ^ k = r₀ := by
  rw [coprimeModP_mem_iff] at hr₀
  refine ⟨r₀, coprimeModP_mem_iff.mpr
    ⟨hr₀.1.trans_le (Nat.pow_le_pow_right hp.pos hkm), hr₀.2⟩, Nat.mod_eq_of_lt hr₀.1⟩

/-! ## 1. Spike-Capped Sub-Solution Escape & Power-Mean Jensen (`θ ∈ (0, 1]`) -/

private lemma klLiftIter_add_loc {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ} (f : ℕ → ℝ) (a b : ℕ) :
    ∀ s : ℕ, klLiftIter p c α (k₀ + a) (klLiftIter p c α k₀ f a) b s =
      klLiftIter p c α k₀ f (a + b) s := by
  induction b with
  | zero => intro _; simp [klLiftIter]
  | succ b ih =>
      intro s
      change klCycleSum p c (k₀ + a + b + 1) α
          (klLiftIter p c α (k₀ + a) (klLiftIter p c α k₀ f a) b) s =
        klCycleSum p c (k₀ + (a + b) + 1) α (klLiftIter p c α k₀ f (a + b)) s
      rw [show k₀ + a + b + 1 = k₀ + (a + b) + 1 by omega]
      exact klCycleSum_congr_on (fun u _ => ih u) s

/-- **Spike-Capped Sub-Solution Fekete Escape (`0` Axioms):**
Any positive `g` on `coprimeModP p (1 + B)` satisfying
`γ * g (r % p^(1 + B)) ≤ klLiftIter p c α (1 + B) g B r / (kirchhoffLamP p α) ^ B`
forces `γ ^ (1 / B) ≤ feketeKrasikovFloor p α`. -/
theorem spike_capped_subsolution_fekete_escape {p : ℕ} {c : ℤ} {α : ℝ} {B : ℕ} {γ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hγ : 0 < γ)
    (g : ℕ → ℝ) (hg_pos : ∀ u ∈ coprimeModP p (1 + B), 0 < g u)
    (hsub : ∀ r ∈ coprimeModP p (1 + 2 * B),
      γ * g (r % p ^ (1 + B)) ≤
        klLiftIter p c α (1 + B) g B r / (kirchhoffLamP p α) ^ B) :
    γ ^ ((1 : ℝ) / (B : ℝ)) ≤ feketeKrasikovFloor p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hneB : (coprimeModP p (1 + B)).Nonempty := coprimeModP_nonempty hp (by omega)
  set m_g : ℝ := (coprimeModP p (1 + B)).inf' hneB g
  set M_g : ℝ := (coprimeModP p (1 + B)).sup' hneB g
  have hm_pos : 0 < m_g := by
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hneB g
    dsimp [m_g]; rw [heq]; exact hg_pos u hu
  have hM_pos : 0 < M_g := by
    obtain ⟨u, hu⟩ := hneB
    exact (hg_pos u hu).trans_le (Finset.le_sup' g hu)
  have hiter_g : ∀ (n : ℕ), ∀ r ∈ coprimeModP p (1 + (n + 1) * B),
      γ ^ n * g (r % p ^ (1 + B)) ≤
        klLiftIter p c α (1 + B) g (n * B) r / (kirchhoffLamP p α) ^ (n * B) := by
    intro n; induction n with
    | zero =>
        intro r hr
        have hr' : r ∈ coprimeModP p (1 + B) := by simpa using hr
        simp [klLiftIter, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr').1]
    | succ n ih =>
        intro r hr
        have hmono := klLiftIter_mono_on (c := c) (k₀ := 1 + (n + 1) * B) hp hα
          (f := fun u => (γ ^ n * (kirchhoffLamP p α) ^ (n * B)) * g (u % p ^ (1 + B)))
          (g := klLiftIter p c α (1 + B) g (n * B))
          (fun u hu => by
            have h1 := ih u hu
            have hm := (le_div_iff₀ (pow_pos hlam_pos (n * B))).mp h1
            exact (le_of_eq (by ring)).trans hm)
          B r (by simpa [show 1 + (n + 1) * B + B = 1 + (n + 2) * B by ring] using hr)
        rw [klLiftIter_const_mul] at hmono
        have hadd := klLiftIter_add_loc (p := p) (c := c) (α := α) (k₀ := 1 + B) g (n * B) B r
        rw [show 1 + B + n * B = 1 + (n + 1) * B by ring] at hadd
        rw [hadd, show n * B + B = (n + 1) * B by ring] at hmono
        have hr2B : r % p ^ (1 + 2 * B) ∈ coprimeModP p (1 + 2 * B) := by
          rw [coprimeModP_mem_iff] at hr ⊢
          refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
          rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
        have hstep := hsub (r % p ^ (1 + 2 * B)) hr2B
        rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + B ≤ 1 + 2 * B))] at hstep
        have hstep_m := (le_div_iff₀ (pow_pos hlam_pos B)).mp hstep
        have hlift_eq : klLiftIter p c α (1 + (n + 1) * B) (fun u => g (u % p ^ (1 + B))) B r =
            klLiftIter p c α (1 + B) g B (r % p ^ (1 + 2 * B)) := by
          by_cases hn0 : n = 0
          · subst hn0
            have hlt : r < p ^ (1 + 2 * B) := by simpa [show 1 + (0 + 2) * B = 1 + 2 * B by ring] using (coprimeModP_mem_iff.mp hr).1
            simp only [show 1 + (0 + 1) * B = 1 + B by ring, Nat.mod_eq_of_lt hlt]
            have hcong : ∀ m : ℕ, ∀ s ∈ coprimeModP p (1 + B + m),
                klLiftIter p c α (1 + B) (fun u => g (u % p ^ (1 + B))) m s =
                  klLiftIter p c α (1 + B) g m s := fun m => by
              induction m with
              | zero =>
                  intro s hs
                  have hlt_s : s < p ^ (1 + B) := by
                    simpa [Nat.add_zero] using (coprimeModP_mem_iff.mp hs).1
                  change g (s % p ^ (1 + B)) = g s
                  rw [Nat.mod_eq_of_lt hlt_s]
              | succ m ihm =>
                  intro s _
                  change klCycleSum p c (1 + B + m + 1) α
                      (klLiftIter p c α (1 + B) (fun u => g (u % p ^ (1 + B))) m) s =
                    klCycleSum p c (1 + B + m + 1) α (klLiftIter p c α (1 + B) g m) s
                  exact klCycleSum_congr_on (fun u hu => ihm u (by simpa [show 1 + B + m + 1 - 1 = 1 + B + m by omega] using hu)) s
            exact hcong B r (by simpa [show 1 + B + B = 1 + 2 * B by omega] using hr)
          · have hcomp := klLiftIter_lift_compat (c := c) hp hp_odd hc hα
              (k₀ := 1 + B) (k₁ := 1 + (n + 1) * B) (by omega)
              (by have : 1 ≤ n := Nat.pos_of_ne_zero hn0; nlinarith)
              g B (r := r) (by simpa [show 1 + (n + 1) * B + B = 1 + (n + 2) * B by ring] using hr)
            simpa [show 1 + B + B = 1 + 2 * B by omega] using hcomp
        rw [hlift_eq] at hmono
        rw [le_div_iff₀ (pow_pos hlam_pos ((n + 1) * B))]
        calc γ ^ (n + 1) * g (r % p ^ (1 + B)) * (kirchhoffLamP p α) ^ ((n + 1) * B)
            = (γ ^ n * (kirchhoffLamP p α) ^ (n * B)) * (γ * g (r % p ^ (1 + B)) * (kirchhoffLamP p α) ^ B) := by
              rw [show (n + 1) * B = n * B + B by ring, pow_add, pow_succ]; ring
          _ ≤ (γ ^ n * (kirchhoffLamP p α) ^ (n * B)) * klLiftIter p c α (1 + B) g B (r % p ^ (1 + 2 * B)) :=
              mul_le_mul_of_nonneg_left hstep_m (by positivity)
          _ ≤ klLiftIter p c α (1 + B) g ((n + 1) * B) r := hmono
  have hmin_n : ∀ n : ℕ, 1 ≤ n →
      γ ^ n * (m_g / M_g) ≤ minSyracuseDensity p 1 α (n * B) := by
    intro n hn
    rw [← minSyracuseDensity_eq_one hp hp_odd hc hα (M := n * B),
      minSyracuseDensity_eq_inf' hp (c := c) (α := α) (M := n * B)]
    refine Finset.le_inf' _ _ fun r₀ hr₀ => ?_
    obtain ⟨r, hr, hrmod⟩ := lift_exists_coprime_loc hp (by omega : 1 ≤ 1 + n * B)
      (by nlinarith : 1 + n * B ≤ 1 + (n + 1) * B) hr₀
    have hlow := hiter_g n r hr
    have hr_b : r % p ^ (1 + B) ∈ coprimeModP p (1 + B) := by
      rw [coprimeModP_mem_iff] at hr ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
    have hm_le_g : m_g ≤ g (r % p ^ (1 + B)) := Finset.inf'_le g hr_b
    have hup := klLiftIter_mono_on (c := c) (k₀ := 1 + B) hp hα
      (f := g) (g := fun _ => M_g * 1)
      (fun u hu => by rw [mul_one]; exact Finset.le_sup' g hu) (n * B) r
      (by simpa [show 1 + B + n * B = 1 + (n + 1) * B by ring] using hr)
    rw [klLiftIter_const_mul, klLiftIter_lift_compat (c := c) hp hp_odd hc hα
      (k₀ := 1) (k₁ := 1 + B) le_rfl (by omega) (fun _ => 1) (n * B)
      (by simpa [show 1 + B + n * B = 1 + (n + 1) * B by ring] using hr), hrmod] at hup
    have h1 : γ ^ n * m_g ≤ M_g * normalizedSyracuseDensity p c α (n * B) r₀ := by
      unfold normalizedSyracuseDensity
      have hdiv := div_le_div_of_nonneg_right hup (pow_nonneg hlam_pos.le (n * B))
      have hm := (mul_le_mul_of_nonneg_left hm_le_g (pow_nonneg hγ.le n)).trans (hlow.trans hdiv)
      rwa [mul_div_assoc] at hm
    rw [show γ ^ n * (m_g / M_g) = (γ ^ n * m_g) / M_g by ring, div_le_iff₀ hM_pos]
    linarith
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα)
      (by positivity)
  set target : ℝ := γ ^ ((1 : ℝ) / (B : ℝ))
  have ht_pos : 0 < target := Real.rpow_pos_of_pos hγ _
  have hratio_pos : 0 < m_g / M_g := div_pos hm_pos hM_pos
  have ht_fac : Tendsto (fun n : ℕ =>
      (m_g / M_g) ^ ((1 : ℝ) / (((n + 1) * B : ℕ) : ℝ))) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1) * B : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp
        (tendsto_atTop_mono (fun n : ℕ => by nlinarith : ∀ n : ℕ, n ≤ (n + 1) * B) tendsto_id)
    have hc := (Real.continuousAt_const_rpow hratio_pos.ne').tendsto.comp hinv
    rw [Real.rpow_zero] at hc; exact hc
  by_contra hlt; push Not at hlt
  set ε : ℝ := (target - feketeKrasikovFloor p α) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  rw [Metric.tendsto_atTop] at ht_fac
  obtain ⟨N₀, hN₀⟩ := ht_fac (ε / target) (div_pos hε ht_pos)
  have hd := hN₀ N₀ le_rfl
  rw [Real.dist_eq, abs_lt] at hd
  have hlb := hmin_n (N₀ + 1) (by omega)
  have hpow := Real.rpow_le_rpow (by positivity) hlb (by positivity : (0 : ℝ) ≤ 1 / (((N₀ + 1) * B : ℕ) : ℝ))
  have hγ_pow : (γ ^ (N₀ + 1)) ^ ((1 : ℝ) / (((N₀ + 1) * B : ℕ) : ℝ)) = target := by
    dsimp only [target]
    rw [← Real.rpow_natCast γ (N₀ + 1), ← Real.rpow_mul hγ.le]
    congr 1; push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : N₀ + 1 ≠ 0), Nat.cast_ne_zero.mpr (by omega : B ≠ 0)]
  rw [Real.mul_rpow (by positivity) (by positivity), hγ_pow] at hpow
  have hsup : (minSyracuseDensity p 1 α ((N₀ + 1) * B)) ^ ((1 : ℝ) / (((N₀ + 1) * B : ℕ) : ℝ)) ≤
      feketeKrasikovFloor p α := le_ciSup hbdd ⟨(N₀ + 1) * B, by nlinarith⟩
  have hm := mul_lt_mul_of_pos_right (show 1 - ε / target <
    (m_g / M_g) ^ ((1 : ℝ) / (((N₀ + 1) * B : ℕ) : ℝ)) by linarith) ht_pos
  rw [sub_mul, one_mul, div_mul_cancel₀ _ ht_pos.ne'] at hm
  dsimp [ε] at hm; linarith

/-- Explicit spike-capped `min (h_B u) C` corollary with Stage-1 `ReachesSeed` bridge (`p = 3`). -/
theorem spike_capped_min_escape_implies_reachesSeed {α : ℝ} {B : ℕ} {C γ : ℝ}
    (hB : 1 ≤ B) (hα : 0 < α) (hC : 0 < C) (hγ : 0 < γ)
    (hpos : 0 < minSyracuseDensity 3 1 α B)
    (hsub : ∀ r ∈ coprimeModP 3 (1 + 2 * B),
      γ * min (normalizedSyracuseDensity 3 1 α B (r % 3 ^ (1 + B))) C ≤
        klLiftIter 3 1 α (1 + B) (fun u => min (normalizedSyracuseDensity 3 1 α B u) C) B r /
          (kirchhoffLamP 3 α) ^ B)
    (hgt : 1 < γ ^ ((1 : ℝ) / (B : ℝ)) * kirchhoffLamP 3 α) :
    ∃ (k : ℕ) (c_k : ℝ), 2 ≤ k ∧ 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ) := by
  have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 3) hα
  have hfl := spike_capped_subsolution_fekete_escape (by decide : Nat.Prime 3) (by decide) (by decide)
    hB hα hγ (fun u => min (normalizedSyracuseDensity 3 1 α B u) C)
    (fun u hu => lt_min (hpos.trans_le (minSyracuseDensity_le (by decide) hu)) hC) hsub
  have h1_lt : 1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α :=
    hgt.trans_le (mul_le_mul_of_nonneg_right hfl hlam_pos.le)
  have heq := krasikov_exists_level_iff_zero_lp_and_fekete
    (by decide : Nat.Prime 3) (by decide) (c := 1) (by decide) hα
  obtain ⟨k, hk, htmin⟩ := heq.2.1.mpr (heq.2.2.mpr h1_lt)
  obtain ⟨c_k, hc_k, hbd, _⟩ := tmin_subinvariant_implies_reachesSeed_pow_bound hk hα htmin
  exact ⟨k, c_k, hk, hc_k, hbd⟩

/-- **Power-Mean Jensen `Q_B`-Escape Lower Bound (`0` Axioms, `θ ∈ (0, 1]`):**
If `c_B ≤ E_{Q_B}[h_B ^ θ]` across `R_{1 + 2B}`, then `c_B ^ (1 / (θ * B)) ≤ feketeKrasikovFloor p α`. -/
theorem power_mean_jensen_q_escape_lower_bound {p : ℕ} {c : ℤ} {α : ℝ} {B : ℕ} {θ c_B : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hcB : 0 < c_B)
    (hpos : 0 < minSyracuseDensity p c α B)
    (hpow : ∀ r ∈ coprimeModP p (1 + 2 * B),
      c_B ≤ qBlockExpect p c α B (fun u => (normalizedSyracuseDensity p c α B u) ^ θ) r) :
    c_B ^ ((1 : ℝ) / (θ * (B : ℝ))) ≤ feketeKrasikovFloor p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hyoung : ∀ a : ℝ, 0 < a → a ^ θ ≤ θ * a + (1 - θ) := fun a ha => by
    have hcv := convexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (0 : ℝ))
      hθ0.le (by linarith : 0 ≤ 1 - θ) (by ring : θ + (1 - θ) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_log ha] at hcv
    have hrp : a ^ θ = Real.exp (θ * Real.log a) := by
      rw [Real.rpow_def_of_pos ha, mul_comm]
    linarith
  have hsub : ∀ r ∈ coprimeModP p (1 + 2 * B),
      c_B ^ (1 / θ) * normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) ≤
        klLiftIter p c α (1 + B) (normalizedSyracuseDensity p c α B) B r /
          (kirchhoffLamP p α) ^ B := by
    intro r hr
    have hr_b : r % p ^ (1 + B) ∈ coprimeModP p (1 + B) := by
      rw [coprimeModP_mem_iff] at hr ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
    have hden_pos : 0 < klLiftIter p c α 1 (fun _ => 1) B (r % p ^ (1 + B)) := by
      have hm := hpos.trans_le (minSyracuseDensity_le hp hr_b (c := c) (α := α) (M := B))
      unfold normalizedSyracuseDensity at hm
      exact (lt_div_iff₀ (pow_pos hlam_pos B)).mp hm |> (by simpa using ·)
    have hwt_nn : ∀ u ∈ coprimeModP p (1 + B), 0 ≤ qProb p c α B r u := fun u _ =>
      div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => by split_ifs <;> norm_num) B r
        (by simpa [show 1 + B + B = 1 + 2 * B by omega] using hr)) hden_pos.le
    have hwt_sum : ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u = 1 := by
      unfold qProb; rw [← Finset.sum_div]
      have h1 := qBlockExpect_eq_klLiftIter (p := p) (c := c) (α := α) (B := B) (fun _ => 1) hr
      unfold qBlockExpect qProb at h1; simp only [mul_one] at h1; rw [← Finset.sum_div] at h1
      have h2 := (div_left_inj₀ hden_pos.ne').mp h1
      rw [h2, klLiftIter_lift_compat (k₀ := 1) (k₁ := 1 + B) hp hp_odd hc hα le_rfl (by omega)
        (fun _ => 1) B (by simpa [show 1 + B + B = 1 + 2 * B by omega] using hr),
        div_self hden_pos.ne']
    set μ := qBlockExpect p c α B (normalizedSyracuseDensity p c α B) r
    have hμ_pos : 0 < μ := by
      by_contra hnp; push Not at hnp
      have hz : ∀ u ∈ coprimeModP p (1 + B),
          qProb p c α B r u * normalizedSyracuseDensity p c α B u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
          mul_nonneg (hwt_nn u hu) (hpos.trans_le (minSyracuseDensity_le hp hu)).le).mp
          (le_antisymm hnp (Finset.sum_nonneg fun u hu =>
            mul_nonneg (hwt_nn u hu) (hpos.trans_le (minSyracuseDensity_le hp hu)).le))
      have h0 : ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u = 0 :=
        Finset.sum_eq_zero fun u hu => (mul_eq_zero.mp (hz u hu)).resolve_right
          (hpos.trans_le (minSyracuseDensity_le hp hu)).ne'
      linarith
    have hjensen : qBlockExpect p c α B (fun u => (normalizedSyracuseDensity p c α B u) ^ θ) r ≤ μ ^ θ := by
      have h1 : ∑ u ∈ coprimeModP p (1 + B),
          qProb p c α B r u * ((normalizedSyracuseDensity p c α B u / μ) ^ θ) ≤ 1 := by
        calc _ ≤ ∑ u ∈ coprimeModP p (1 + B),
              qProb p c α B r u * (θ * (normalizedSyracuseDensity p c α B u / μ) + (1 - θ)) :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
                (hyoung _ (div_pos (hpos.trans_le (minSyracuseDensity_le hp hu)) hμ_pos)) (hwt_nn u hu)
          _ = θ * (μ / μ) + (1 - θ) * ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u := by
              rw [Finset.sum_congr rfl fun u _ =>
                (show qProb p c α B r u * (θ * (normalizedSyracuseDensity p c α B u / μ) + (1 - θ)) =
                  θ * (qProb p c α B r u * normalizedSyracuseDensity p c α B u / μ) +
                    (1 - θ) * qProb p c α B r u by ring),
                Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]; rfl
          _ = 1 := by rw [div_self hμ_pos.ne', hwt_sum]; ring
      have hrew : ∑ u ∈ coprimeModP p (1 + B),
          qProb p c α B r u * ((normalizedSyracuseDensity p c α B u / μ) ^ θ) =
          qBlockExpect p c α B (fun u => (normalizedSyracuseDensity p c α B u) ^ θ) r / μ ^ θ := by
        unfold qBlockExpect; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Real.div_rpow (hpos.trans_le (minSyracuseDensity_le hp hu)).le hμ_pos.le]; ring
      rw [hrew, div_le_one (Real.rpow_pos_of_pos hμ_pos θ)] at h1; exact h1
    have hcb_le_mu : c_B ^ (1 / θ) ≤ μ := by
      have hp' := Real.rpow_le_rpow hcB.le ((hpow r hr).trans hjensen) (by positivity : (0 : ℝ) ≤ 1 / θ)
      rwa [← Real.rpow_mul hμ_pos.le, mul_one_div_cancel hθ0.ne', Real.rpow_one] at hp'
    have hμ_eq : μ = (klLiftIter p c α (1 + B) (normalizedSyracuseDensity p c α B) B r /
        (kirchhoffLamP p α) ^ B) / normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) := by
      change qBlockExpect p c α B (normalizedSyracuseDensity p c α B) r = _
      rw [qBlockExpect_eq_klLiftIter _ hr]; unfold normalizedSyracuseDensity
      field_simp [hden_pos.ne', (pow_pos hlam_pos B).ne']
    rw [hμ_eq] at hcb_le_mu
    exact (le_div_iff₀ (hpos.trans_le (minSyracuseDensity_le hp hr_b))).mp hcb_le_mu
  have hres := spike_capped_subsolution_fekete_escape hp hp_odd hc hB hα
    (Real.rpow_pos_of_pos hcB _) (normalizedSyracuseDensity p c α B)
    (fun u hu => hpos.trans_le (minSyracuseDensity_le hp hu)) hsub
  rwa [← Real.rpow_mul hcB.le, show (1 / θ) * (1 / (B : ℝ)) = 1 / (θ * (B : ℝ)) by ring] at hres

/-! ## 2. Concrete Closed-Form `p = 3` Stationary Martingale Conservation -/

/-- Exact closed-form level-`1` stationary eigenweight for `p = 3`, `3 ∤ c`, `α > 0`. -/
def p3StatSeed (c : ℤ) (α : ℝ) (r : ℕ) : ℝ :=
  if (c % 3 = 1 ∧ r % 3 = 1) ∨ (c % 3 = 2 ∧ r % 3 = 2) then
    2 / ((2 : ℝ) ^ α + 1)
  else
    2 * (2 : ℝ) ^ α / ((2 : ℝ) ^ α + 1)

private lemma p3_dualCP_sum_mod3 {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range 3, dualCP 3 c 2 g (1 + 3 * j) =
      if c % 3 = 1 then 0 else g 1 + g 2) ∧
    (∑ j ∈ Finset.range 3, dualCP 3 c 2 g (2 + 3 * j) =
      if c % 3 = 1 then g 1 + g 2 else 0) := by
  have hc_mod : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hcop1 : coprimeModP 3 1 = {1, 2} := by decide
  have hcm : ∀ v ∈ ({1, 2} : Finset ℕ),
      oddChildModP 3 c 2 v < 9 ∧ ((oddChildModP 3 c 2 v : ℤ) % 3) = (2 * c) % 3 := fun v _ => by
    have hmem := oddChildModP_mem (p := 3) (c := c) (k := 2) (by decide) (by decide) hc (by decide) (r₀ := v)
    have h1 := oddChildModP_cast_eq c (by decide : Nat.Prime 3) v (k := 2)
    have h2 : (oddChildModP 3 c 2 v : ℤ) ≡ ((3 : ℤ) * (v : ℤ) + c) * 5 [ZMOD 9] := by
      simpa using (h1 ▸ Int.mod_modEq _ _)
    have h3 : (oddChildModP 3 c 2 v : ℤ) ≡ 2 * c [ZMOD 3] :=
      (h2.of_dvd (by decide : (3 : ℤ) ∣ 9)).trans (by
        rw [Int.modEq_iff_dvd]; exact ⟨-(5 * (v : ℤ) + c), by ring⟩)
    exact ⟨(coprimeModP_mem_iff.mp hmem).1, h3⟩
  have hsum_cls : ∀ (a : ℕ), (a = 1 ∨ a = 2) →
      (∑ j ∈ Finset.range 3, dualCP 3 c 2 g (a + 3 * j)) =
      if (2 * c) % 3 = (a : ℤ) then g 1 + g 2 else 0 := fun a ha => by
    unfold dualCP
    rw [show coprimeModP 3 (2 - 1) = {1, 2} from hcop1, Finset.sum_comm]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hterm : ∀ v ∈ ({1, 2} : Finset ℕ),
        (∑ j ∈ Finset.range 3, if oddChildModP 3 c 2 v = a + 3 * j then g v else 0) =
        if (2 * c) % 3 = (a : ℤ) then g v else 0 := fun v hv => by
      obtain ⟨hlt, hmod3⟩ := hcm v hv
      by_cases hhit : (2 * c) % 3 = (a : ℤ)
      · rw [ite_eq_left hhit]
        have hj_lt : oddChildModP 3 c 2 v / 3 < 3 := by omega
        have hdecomp : oddChildModP 3 c 2 v = a + 3 * (oddChildModP 3 c 2 v / 3) := by omega
        rw [Finset.sum_eq_single (oddChildModP 3 c 2 v / 3)]
        · rw [ite_eq_left hdecomp]
        · intro j _ hne; split_ifs with heq
          · exact absurd (by omega) hne
          · rfl
        · intro hn; exact absurd (Finset.mem_range.mpr hj_lt) hn
      · rw [ite_eq_right hhit]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with heq
        · exfalso; omega
        · rfl
    rw [hterm 1 (by decide), hterm 2 (by decide)]
    split_ifs <;> ring
  have h2c : (2 * c) % 3 = if c % 3 = 1 then 2 else 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [hsum_cls 1 (Or.inl rfl), h2c]; rcases hc_mod with hc1 | hc1 <;> simp [hc1]
  · rw [hsum_cls 2 (Or.inr rfl), h2c]; rcases hc_mod with hc1 | hc1 <;> simp [hc1]

/-- **Concrete Closed-Form `p = 3` Stationary Martingale Conservation (`0` Axioms).** -/
theorem concrete_p3_stationary_martingale_conservation {c : ℤ} {α : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ (M : ℕ), ∀ u ∈ coprimeModP 3 (1 + M),
      (1 / (3 : ℝ)) * ∑ j ∈ Finset.range 3,
        (klLiftIter 3 c α 1 (p3StatSeed c α) (M + 1) (u + j * 3 ^ (1 + M)) /
          (kirchhoffLamP 3 α) ^ (M + 1)) =
      klLiftIter 3 c α 1 (p3StatSeed c α) M u / (kirchhoffLamP 3 α) ^ M := by
  refine hStatIter_cylinder_avg_of_base (by decide : Nat.Prime 3) (by decide) hc hα (p3StatSeed c α) ?_
  intro u hu
  have hc_mod : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hu_12 : u = 1 ∨ u = 2 := by
    have : u ∈ ({1, 2} : Finset ℕ) := by simpa [show coprimeModP 3 1 = {1, 2} by decide] using hu
    simpa using this
  have hg_sum : p3StatSeed c α 1 + p3StatSeed c α 2 = 2 := by
    unfold p3StatSeed; rcases hc_mod with hc1 | hc1 <;> simp [hc1] <;> field_simp <;> ring
  have hdual := p3_dualCP_sum_mod3 hc (p3StatSeed c α)
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hw_eq : (2 : ℝ) ^ (-(α)) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
  have hsum_even : ∀ (w : ℝ), w ^ 2 ≠ 1 →
      (w ^ 0 + w ^ 2 + w ^ 4) / (1 - w ^ 6) = 1 / (1 - w ^ 2) := fun w hne => by
    have h1 : 1 - w ^ 6 = (1 - w ^ 2) * (1 + w ^ 2 + w ^ 4) := by ring
    have h2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
    have h3 : 1 + w ^ 2 + w ^ 4 ≠ 0 := by nlinarith [sq_nonneg w, sq_nonneg (w ^ 2)]
    rw [h1]; field_simp [h2, h3]
  have hsum_odd : ∀ (w : ℝ), w ^ 2 ≠ 1 →
      (w ^ 1 + w ^ 3 + w ^ 5) / (1 - w ^ 6) = w / (1 - w ^ 2) := fun w hne => by
    have h1 : 1 - w ^ 6 = (1 - w ^ 2) * (1 + w ^ 2 + w ^ 4) := by ring
    have h2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
    have h3 : 1 + w ^ 2 + w ^ 4 ≠ 0 := by nlinarith [sq_nonneg w, sq_nonneg (w ^ 2)]
    rw [h1]; field_simp [h2, h3]
  have htot9 : Nat.totient (3 ^ 2) = 6 := by decide
  set w : ℝ := (2 : ℝ) ^ (-α)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  have hw_lt1 : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hw2_ne : w ^ 2 ≠ 1 := by nlinarith
  have hmul_2 : ∀ (i : ℕ),
      (Finset.range 3).image (fun j => mul2PowP 3 2 i (u + j * 3)) =
      (Finset.range 3).image (fun j => (if (i % 2 = 0) = (u = 1) then 1 else 2) + 3 * j) := fun i => by
    have hinjL : Set.InjOn (fun j => mul2PowP 3 2 i (u + j * 3)) (Finset.range 3) := fun a ha b hb h => by
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h1 : 2 ^ i * (u + a * 3) ≡ 2 ^ i * (u + b * 3) [MOD 9] := h
      have hcop : Nat.Coprime (2 ^ i) (3 ^ 2) :=
        (Nat.coprime_two_left.mpr (by decide : Odd (3 ^ 2))).pow_left i
      have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
      have h3 : a * 3 ≡ b * 3 [MOD 9] := Nat.ModEq.add_left_cancel' u h2
      have h4 : a ≡ b [MOD 3] := Nat.ModEq.mul_right_cancel' (by decide) h3
      exact h4.eq_of_lt_of_lt ha' hb'
    have hinjR : Set.InjOn (fun j => (if (i % 2 = 0) = (u = 1) then 1 else 2) + 3 * j) (Finset.range 3) :=
      fun x _ y _ h => by dsimp only at h; omega
    refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
      have hmem := mul2PowP_mem (p := 3) (k := 2) (j := i) (r := u + j * 3) (by decide) (by decide)
        (by
          have hj_lt : j < 3 := Finset.mem_range.mp hj
          rw [coprimeModP_mem_iff]
          rcases hu_12 with rfl | rfl <;> exact ⟨by norm_num; omega, by omega⟩)
      have hlt9 : mul2PowP 3 2 i (u + j * 3) < 9 := (coprimeModP_mem_iff.mp hmem).1
      have h2p : 2 ^ i % 3 = if i % 2 = 0 then 1 else 2 := by
        clear hmem hlt9 hj hs hinjL hinjR
        induction i with
        | zero => simp
        | succ i ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            by_cases he : i % 2 = 0 <;> simp [he, show (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 by omega]
      have hm3 : mul2PowP 3 2 i (u + j * 3) % 3 = if (i % 2 = 0) = (u = 1) then 1 else 2 := by
        unfold mul2PowP
        rw [show (3 : ℕ) ^ 2 = 9 by decide, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), Nat.mul_mod, h2p]
        rcases hu_12 with rfl | rfl <;> by_cases he : i % 2 = 0 <;> simp [he] <;> omega
      exact Finset.mem_image.mpr ⟨mul2PowP 3 2 i (u + j * 3) / 3, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.card_image_of_injOn hinjL, Finset.card_image_of_injOn hinjR]
  have hsum_i : ∀ i : ℕ,
      (∑ j ∈ Finset.range 3, dualCP 3 c 2 (p3StatSeed c α) (mul2PowP 3 2 i (u + j * 3))) =
      if (i % 2 = 0) = ((u = 1) = (c % 3 = 2)) then 2 else 0 := fun i => by
    have hinjL : Set.InjOn (fun j => mul2PowP 3 2 i (u + j * 3)) (Finset.range 3) := fun a ha b hb h => by
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hcop : Nat.Coprime (2 ^ i) (3 ^ 2) :=
        (Nat.coprime_two_left.mpr (by decide : Odd (3 ^ 2))).pow_left i
      have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h
      exact (Nat.ModEq.mul_right_cancel' (by decide) (Nat.ModEq.add_left_cancel' u h2)).eq_of_lt_of_lt ha' hb'
    have hinjR : Set.InjOn (fun j => (if (i % 2 = 0) = (u = 1) then 1 else 2) + 3 * j) (Finset.range 3) :=
      fun x _ y _ h => by dsimp only at h; omega
    rw [← Finset.sum_image hinjL, hmul_2 i, Finset.sum_image hinjR]
    by_cases hcond : (i % 2 = 0) = (u = 1)
    · simp only [hcond, ↓reduceIte, hdual.1]
      rcases hc_mod with hc1 | hc1 <;> rcases hu_12 with rfl | rfl <;>
        simp [hc1, hg_sum] at hcond ⊢ <;> simp [hcond]
    · simp only [hcond, ↓reduceIte, hdual.2]
      rcases hc_mod with hc1 | hc1 <;> rcases hu_12 with rfl | rfl <;>
        simp [hc1, hg_sum] at hcond ⊢ <;> simp [hcond]
  unfold klCycleSum
  rw [← Finset.mul_sum, Finset.sum_comm, htot9]
  simp_rw [← Finset.mul_sum, hsum_i]
  have hwp : ∀ i : ℕ, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) = w ^ i := fun i => by
    dsimp only [w]; rw [← Real.rpow_natCast _ i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hlam_eq : kirchhoffLamP 3 α = (3 : ℝ) ^ α / (3 * ((2 : ℝ) ^ α - 1)) := by
    unfold kirchhoffLamP; push_cast
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    field_simp [(show (2 : ℝ) ^ α - 1 ≠ 0 by linarith)]
  have h32_eq : ((3 : ℝ) / 2) ^ α = (3 : ℝ) ^ α / (2 : ℝ) ^ α := Real.div_rpow (by norm_num) (by norm_num) _
  simp_rw [hwp]
  rw [show (6 : ℕ) = 5 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  have h2a2_ne : ((2 : ℝ) ^ α) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2a2_ne' : -1 + ((2 : ℝ) ^ α) ^ 2 ≠ 0 := by nlinarith
  have h1w2_ne : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2_ne.symm
  rcases hc_mod with h1 | h2 <;> rcases hu_12 with rfl | rfl
  · simp only [h1]
    norm_num
    have hfac : (1 - w ^ 6)⁻¹ * (w * ((3 : ℝ) / 2) ^ α * 2 + w ^ 3 * ((3 : ℝ) / 2) ^ α * 2 +
        w ^ 5 * ((3 : ℝ) / 2) ^ α * 2) = 2 * ((3 : ℝ) / 2) ^ α * ((w ^ 1 + w ^ 3 + w ^ 5) / (1 - w ^ 6)) := by ring
    rw [hfac, hsum_odd w hw2_ne, hlam_eq, h32_eq]
    unfold p3StatSeed; simp only [h1, show (1 : ℕ) % 3 = 1 by decide, true_and, true_or, ↓reduceIte, hw_eq]
    field_simp [h2a_pos.ne', h2a2_ne, h2a2_ne', h1w2_ne, (show (2 : ℝ) ^ α - 1 ≠ 0 by linarith), (show (2 : ℝ) ^ α + 1 ≠ 0 by linarith)]; ring
  · simp only [h1]
    norm_num
    have hfac : (1 - w ^ 6)⁻¹ * (((3 : ℝ) / 2) ^ α * 2 + w ^ 2 * ((3 : ℝ) / 2) ^ α * 2 +
        w ^ 4 * ((3 : ℝ) / 2) ^ α * 2) = 2 * ((3 : ℝ) / 2) ^ α * ((w ^ 0 + w ^ 2 + w ^ 4) / (1 - w ^ 6)) := by ring
    rw [hfac, hsum_even w hw2_ne, hlam_eq, h32_eq]
    unfold p3StatSeed; simp only [h1, show (2 : ℕ) % 3 = 2 by decide, show ¬ (2 : ℕ) = 1 by decide,
      show ¬ (1 : ℤ) = 2 by norm_num, and_false, false_or, or_false, and_true, true_and, ↓reduceIte, hw_eq]
    field_simp [h2a_pos.ne', h2a2_ne, h2a2_ne', h1w2_ne, (show (2 : ℝ) ^ α - 1 ≠ 0 by linarith), (show (2 : ℝ) ^ α + 1 ≠ 0 by linarith)]; ring
  · simp only [h2]
    norm_num
    have hfac : (1 - w ^ 6)⁻¹ * (((3 : ℝ) / 2) ^ α * 2 + w ^ 2 * ((3 : ℝ) / 2) ^ α * 2 +
        w ^ 4 * ((3 : ℝ) / 2) ^ α * 2) = 2 * ((3 : ℝ) / 2) ^ α * ((w ^ 0 + w ^ 2 + w ^ 4) / (1 - w ^ 6)) := by ring
    rw [hfac, hsum_even w hw2_ne, hlam_eq, h32_eq]
    unfold p3StatSeed; simp only [h2, show (1 : ℕ) % 3 = 1 by decide, show ¬ (2 : ℤ) = 1 by norm_num,
      show ¬ (1 : ℕ) = 2 by decide, false_and, false_or, or_false, and_true, true_and, ↓reduceIte, hw_eq]
    field_simp [h2a_pos.ne', h2a2_ne, h2a2_ne', h1w2_ne, (show (2 : ℝ) ^ α - 1 ≠ 0 by linarith), (show (2 : ℝ) ^ α + 1 ≠ 0 by linarith)]; ring
  · simp only [h2]
    norm_num
    have hfac : (1 - w ^ 6)⁻¹ * (w * ((3 : ℝ) / 2) ^ α * 2 + w ^ 3 * ((3 : ℝ) / 2) ^ α * 2 +
        w ^ 5 * ((3 : ℝ) / 2) ^ α * 2) = 2 * ((3 : ℝ) / 2) ^ α * ((w ^ 1 + w ^ 3 + w ^ 5) / (1 - w ^ 6)) := by ring
    rw [hfac, hsum_odd w hw2_ne, hlam_eq, h32_eq]
    unfold p3StatSeed; simp only [h2, show (2 : ℕ) % 3 = 2 by decide, true_and, or_true, ↓reduceIte, hw_eq]
    field_simp [h2a_pos.ne', h2a2_ne, h2a2_ne', h1w2_ne, (show (2 : ℝ) ^ α - 1 ≠ 0 by linarith), (show (2 : ℝ) ^ α + 1 ≠ 0 by linarith)]; ring

/-! ## 3. Lower Semicontinuity of `feketeKrasikovFloor` & `3`-Adic Sibling Anti-Starvation -/

private lemma continuousAt_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_klLiftIter_alpha {p : ℕ} {c : ℤ} {k₀ : ℕ}
    (hp : p.Prime) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∀ (M r : ℕ), ContinuousAt (fun α : ℝ => klLiftIter p c α k₀ (fun _ => 1) M r) α₀
  | 0, _ => continuousAt_const
  | M + 1, r => by
      have ih : ∀ u : ℕ, ContinuousAt (fun α : ℝ => klLiftIter p c α k₀ (fun _ => 1) M u) α₀ :=
        fun u => continuousAt_klLiftIter_alpha hp hα₀ M u
      have hd_pos : (0 : ℝ) < (Nat.totient (p ^ (k₀ + M + 1)) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
      have hden_ne : 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (k₀ + M + 1)) : ℕ) : ℝ) * α₀) ≠ 0 := by
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
          (by nlinarith : -((Nat.totient (p ^ (k₀ + M + 1)) : ℕ) : ℝ) * α₀ < 0)]
      have hinv : ContinuousAt (fun α : ℝ =>
          (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (k₀ + M + 1)) : ℕ) : ℝ) * α))⁻¹) α₀ :=
        (continuousAt_const.sub ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
          (continuousAt_const.mul continuousAt_id))).inv₀ hden_ne
      have hsum : ContinuousAt (fun α : ℝ =>
          ∑ j ∈ Finset.range (Nat.totient (p ^ (k₀ + M + 1))),
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              dualCP p c (k₀ + M + 1) (klLiftIter p c α k₀ (fun _ => 1) M)
                (mul2PowP p (k₀ + M + 1) j r)) α₀ :=
        continuousAt_finset_sum_loc _ fun j _ =>
          (((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
              (continuousAt_const.mul continuousAt_id)).mul
            (Real.continuousAt_const_rpow (by exact_mod_cast (by have := hp.pos; positivity : (0 : ℝ) < (p : ℝ) / 2).ne'))).mul
            (continuousAt_finset_sum_loc _ fun u _ => by
              split_ifs
              · exact ih u
              · exact continuousAt_const)
      exact hinv.mul hsum

/-- **Lower Semicontinuity of `α ↦ feketeKrasikovFloor p α` on `(0, ∞)` (`0` Axioms).** -/
theorem feketeKrasikovFloor_lowerSemicontinuous {p : ℕ} {α₀ y : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα₀ : 0 < α₀) (hy : y < feketeKrasikovFloor p α₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → |α - α₀| < δ → y < feketeKrasikovFloor p α := by
  obtain ⟨⟨M, hM⟩, hM_gt⟩ := exists_lt_of_lt_ciSup hy
  have hcont_r : ∀ r ∈ coprimeModP p (1 + M),
      ContinuousAt (fun α : ℝ => (normalizedSyracuseDensity p 1 α M r) ^ ((1 : ℝ) / (M : ℝ))) α₀ := by
    intro r _
    have hlam_c : ContinuousAt (fun α : ℝ => kirchhoffLamP p α) α₀ := by
      unfold kirchhoffLamP
      exact ((Real.continuousAt_const_rpow (by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0)).comp
        (continuousAt_id.sub continuousAt_const)).div
        ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).sub continuousAt_const)
        (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα₀])
    have hd_c : ContinuousAt (fun α : ℝ => normalizedSyracuseDensity p 1 α M r) α₀ :=
      (continuousAt_klLiftIter_alpha hp hα₀ M r).div (hlam_c.pow M)
        (pow_ne_zero M (kirchhoffLamP_pos hp hα₀).ne')
    exact (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))).continuousAt.comp hd_c
  have hev : ∀ᶠ α in 𝓝 α₀,
      ∀ r ∈ coprimeModP p (1 + M), y < (normalizedSyracuseDensity p 1 α M r) ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [Filter.eventually_all_finset]
    intro r hr
    have hlt_r : y < (normalizedSyracuseDensity p 1 α₀ M r) ^ ((1 : ℝ) / (M : ℝ)) :=
      hM_gt.trans_le (Real.rpow_le_rpow (minSyracuseDensity_nonneg hp hα₀)
        (minSyracuseDensity_le hp hr) (by positivity))
    exact (hcont_r r hr).eventually (lt_mem_nhds hlt_r)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun α hα hdist => ?_⟩
  have hmin_gt : y < (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) := by
    have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
    obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_inf' hne (normalizedSyracuseDensity p 1 α M)
    rw [minSyracuseDensity_eq_inf' hp, heq]
    exact hδ (by rwa [Real.dist_eq]) r hr
  have hbdd : BddAbove (Set.range fun M' : {M' : ℕ // 1 ≤ M'} =>
      (minSyracuseDensity p 1 α M'.1) ^ ((1 : ℝ) / (M'.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M', rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd
        (by intro hdvd; have := hp.two_le; have := Int.le_of_dvd (by norm_num) hdvd; omega) hα)
      (by positivity)
  exact hmin_gt.trans_le (le_ciSup hbdd ⟨M, hM⟩)

/-- **Exact `3`-Adic Sibling Anti-Starvation Identity (`0` Axioms):**
Along consecutive live backward preimages `v_a = (2^a * r - c) / 3` and
`v_{a+2} = (2^(a+2) * r - c) / 3`, `v_{a+2} = 4 * v_a + c`, and `v_a ≡ 7 * c (mod 9)` forces
`v_{a+2} ≡ 2 * c (mod 9)` (strictly escaping the worst starvation class `7 * c mod 9`). -/
theorem three_adic_sibling_anti_starvation {c r : ℤ} {a : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hdvd : (3 : ℤ) ∣ ((2 : ℤ) ^ a * r - c)) :
    let v_a := ((2 : ℤ) ^ a * r - c) / 3
    (3 : ℤ) ∣ ((2 : ℤ) ^ (a + 2) * r - c) ∧
    ((2 : ℤ) ^ (a + 2) * r - c) / 3 = 4 * v_a + c ∧
    (v_a ≡ 7 * c [ZMOD 9] →
      ((2 : ℤ) ^ (a + 2) * r - c) / 3 ≡ 2 * c [ZMOD 9] ∧
      ¬ (((2 : ℤ) ^ (a + 2) * r - c) / 3 ≡ 7 * c [ZMOD 9])) := by
  intro v_a
  have hva : 3 * v_a = (2 : ℤ) ^ a * r - c := by dsimp [v_a]; exact Int.mul_ediv_cancel' hdvd
  have hrel : (2 : ℤ) ^ (a + 2) * r - c = 3 * (4 * v_a + c) := by
    rw [pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]; linarith [hva]
  refine ⟨⟨4 * v_a + c, hrel⟩, by rw [hrel]; exact Int.mul_ediv_cancel_left _ (by norm_num), fun h7 => ?_⟩
  have h2 : 4 * v_a + c ≡ 2 * c [ZMOD 9] := by
    have hmul := h7.mul_left 4 |>.add_right c
    exact hmul.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-3 * c, by ring⟩)
  refine ⟨by rw [hrel, Int.mul_ediv_cancel_left _ (by norm_num)]; exact h2, fun hbad => ?_⟩
  rw [hrel, Int.mul_ediv_cancel_left _ (by norm_num)] at hbad
  have hdvd9 : (9 : ℤ) ∣ (5 * c) := by
    have := Int.modEq_iff_dvd.mp (h2.symm.trans hbad)
    simpa [show 7 * c - 2 * c = 5 * c by ring] using this
  have h3d : (3 : ℤ) ∣ (5 * c) := (by decide : (3 : ℤ) ∣ 9).trans hdvd9
  rcases (by decide : Prime (3 : ℤ)).dvd_or_dvd h3d with h | h <;> [norm_num at h; exact hc h]

/-! ## 4. Principal Declaration `#641` (`0` Axioms, Honest Scope) -/

/-- **Principal `#641` Bundle (`0` Axioms, Honest Scope).** -/
theorem krasikov_power_mean_capped_escape_and_p3_martingale_core :
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (γ : ℝ) (g : ℕ → ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α → 0 < γ →
      (∀ u ∈ coprimeModP p (1 + B), 0 < g u) →
      (∀ r ∈ coprimeModP p (1 + 2 * B),
        γ * g (r % p ^ (1 + B)) ≤ klLiftIter p c α (1 + B) g B r / (kirchhoffLamP p α) ^ B) →
      γ ^ ((1 : ℝ) / (B : ℝ)) ≤ feketeKrasikovFloor p α) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (θ c_B : ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α → 0 < θ → θ ≤ 1 → 0 < c_B →
      0 < minSyracuseDensity p c α B →
      (∀ r ∈ coprimeModP p (1 + 2 * B),
        c_B ≤ qBlockExpect p c α B (fun u => (normalizedSyracuseDensity p c α B u) ^ θ) r) →
      c_B ^ ((1 : ℝ) / (θ * (B : ℝ))) ≤ feketeKrasikovFloor p α) ∧
    (∀ (c : ℤ) (α : ℝ), ¬ ((3 : ℤ) ∣ c) → 0 < α →
      ∀ (M : ℕ), ∀ u ∈ coprimeModP 3 (1 + M),
        (1 / (3 : ℝ)) * ∑ j ∈ Finset.range 3,
          (klLiftIter 3 c α 1 (p3StatSeed c α) (M + 1) (u + j * 3 ^ (1 + M)) /
            (kirchhoffLamP 3 α) ^ (M + 1)) =
        klLiftIter 3 c α 1 (p3StatSeed c α) M u / (kirchhoffLamP 3 α) ^ M) ∧
    (∀ (p : ℕ) (α₀ y : ℝ), p.Prime → p % 2 = 1 → 0 < α₀ → y < feketeKrasikovFloor p α₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → |α - α₀| < δ → y < feketeKrasikovFloor p α) ∧
    (∀ (c r : ℤ) (a : ℕ), ¬ ((3 : ℤ) ∣ c) → (3 : ℤ) ∣ ((2 : ℤ) ^ a * r - c) →
      let v_a := ((2 : ℤ) ^ a * r - c) / 3
      (3 : ℤ) ∣ ((2 : ℤ) ^ (a + 2) * r - c) ∧
      ((2 : ℤ) ^ (a + 2) * r - c) / 3 = 4 * v_a + c ∧
      (v_a ≡ 7 * c [ZMOD 9] →
        ((2 : ℤ) ^ (a + 2) * r - c) / 3 ≡ 2 * c [ZMOD 9] ∧
        ¬ (((2 : ℤ) ^ (a + 2) * r - c) / 3 ≡ 7 * c [ZMOD 9]))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ _ _ hp hpo hc hB hα hγ hg hs =>
    spike_capped_subsolution_fekete_escape hp hpo hc hB hα hγ _ hg hs,
   fun _ _ _ _ _ _ hp hpo hc hB hα hθ0 hθ1 hcB hpos hpw =>
    power_mean_jensen_q_escape_lower_bound hp hpo hc hB hα hθ0 hθ1 hcB hpos hpw,
   fun _ _ hc hα => concrete_p3_stationary_martingale_conservation hc hα,
   fun _ _ _ hp hpo hα₀ hy => feketeKrasikovFloor_lowerSemicontinuous hp hpo hα₀ hy,
   fun _ _ _ hc hd => three_adic_sibling_anti_starvation hc hd,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore

/- APAF Bioinformatics | KrasikovPowerMeanCappedEscapeAndP3MartingaleCore.lean | Approved | 2026-12-24 -/
