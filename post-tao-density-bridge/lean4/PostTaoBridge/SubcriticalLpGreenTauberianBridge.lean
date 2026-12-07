/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.TwoThreeAdicCosetCore
import PostTaoBridge.SyrOrbitChernoffConcentration

/-!
# Campaign 14 Track 14B: Subcritical `L^p` Phase Transition & Green Uniform-Integrability Tauberian Bridge

Formalises the exact subcritical `L^p` phase-transition operator and the zero-loss Green's-function
uniform-integrability dynamical Tauberian bridge for Collatz natural density `1`:

1. **`syracuse_ifs_lp_subcritical_phase_transition`:**
   Proves the exact IFS geometric-series identity
   `∑' a, 3^(p - 1) * (2^(-p))^(a + 1) = 3^(p - 1) / (2^p - 1) = syracuseLpPhi p` for `p > 0`,
   exact boundary values `syracuseLpPhi 1 = 1` and `syracuseLpPhi 2 = 1`, strict subcritical
   contraction `syracuseLpPhi p < 1` (with `syracuseLpPhi(p)^n → 0`) on the entire subcritical
   regime `p ∈ (1, 2)`, and supercritical divergence `1 < syracuseLpPhi p` for `p > 2`.
2. **`pre_exhaustion_green_lp_implies_uniform_integrability`:**
   Proves the exact finite Green pushforward identity, the universal `L^p` uniform-integrability tail
   inequality (`syrGreenUITail K N A W M ≤ syrGreenLpMoment K N A W p / M ^ (p - 1)`), and
   uniform `L^p` boundedness (`p > 1`) ⇒ uniform integrability of Green Radon–Nikodym densities.
3. **`green_uniform_integrability_upgrades_log_density_to_nat_density_one`:**
   Proves the zero-loss odd-shell Green Tauberian bound (`≤ M * logDensityAt E N + UI_tail +
   exc_frac`) without `√K` or `(log₂ K)^2` blow-up, and lifts it via `v₂`-cosets to upgrade
   `HasLogDensityZero (collatzExceptionalSet f)` directly to `HasDyadicShellDecay`,
   `HasNaturalDensityZero`, and `HasNatDensityOne` for every `Monotone f : ℕ → ℝ`.
-/

namespace PostTaoBridge.SubcriticalLpGreenTauberianBridge

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay

/-! ## 1. Subcritical `L^p` Eigenvalue `syracuseLpPhi p = 3^(p - 1) / (2^p - 1)` -/

/-- Syracuse IFS `L^p` transfer eigenvalue `Φ(p) = 3^(p - 1) / (2^p - 1)`. -/
noncomputable def syracuseLpPhi (p : ℝ) : ℝ :=
  (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)

/-- Finite Green pushforward visitation count `∑ s ∈ W, #{x ∈ A : T_Syr^s(x) = y}`. -/
noncomputable def syrGreenCount (A W : Finset ℕ) (y : ℕ) : ℕ :=
  ∑ s ∈ W, (A.filter (fun x => Nat.iterate syrOddStep s x = y)).card

/-- Harmonic-Radon–Nikodym density `g_{K,N}(y) = H_N * y * G(y) / (|W| * 2^K)`. -/
noncomputable def syrGreenRN (K N : ℕ) (A W : Finset ℕ) (y : ℕ) : ℝ :=
  if y = 0 ∨ W.card = 0 then 0
  else (logNorm N * (y : ℝ) * (syrGreenCount A W y : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K)

/-- Weighted `L^p` moment `∑_{1 ≤ y ≤ N} g(y)^p / (y * H_N)`. -/
noncomputable def syrGreenLpMoment (K N : ℕ) (A W : Finset ℕ) (p : ℝ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N, (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N)

/-- Uniform-integrability tail `∑_{1 ≤ y ≤ N, g(y) > M} g(y) / (y * H_N)`. -/
noncomputable def syrGreenUITail (K N : ℕ) (A W : Finset ℕ) (M : ℝ) : ℝ :=
  ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
    syrGreenRN K N A W y / ((y : ℝ) * logNorm N)

private noncomputable def lpGreenConvexG (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.exp (q * Real.log (3 / 2)) + Real.exp (q * Real.log (1 / 2))

private lemma lpGreen_convexG_eq (q : ℝ) :
    lpGreenConvexG q = ((3 : ℝ) ^ (q - 1) + 1) / (2 : ℝ) ^ q := by
  have h32 : Real.exp (q * Real.log (3 / 2)) = (3 : ℝ) ^ q / (2 : ℝ) ^ q := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact Real.div_rpow (by norm_num) (by norm_num) q
  have h12 : Real.exp (q * Real.log (1 / 2)) = 1 / (2 : ℝ) ^ q := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.div_rpow (by norm_num) (by norm_num) q, Real.one_rpow]
  have h3m1 : (3 : ℝ) ^ (q - 1) = (3 : ℝ) ^ q / 3 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3) q 1, Real.rpow_one]
  have h2pos : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
  dsimp only [lpGreenConvexG]
  rw [h32, h12, h3m1]
  field_simp

private lemma lpGreen_convexG_one_two :
    lpGreenConvexG 1 = 1 ∧ lpGreenConvexG 2 = 1 := by
  rw [lpGreen_convexG_eq 1, lpGreen_convexG_eq 2]
  norm_num

private lemma lpGreen_exp_convex_lt {a b t : ℝ} (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (t * a + (1 - t) * b) < t * Real.exp a + (1 - t) * Real.exp b := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hsum : t + (1 - t) = 1 := by ring
  simpa [smul_eq_mul] using strictConvexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) hab ht0 h1mt hsum

/-- **Principal Declaration 1 (`syracuse_ifs_lp_subcritical_phase_transition`):**
Exact geometric-series IFS eigenvalue, boundary saturation `Φ(1) = Φ(2) = 1`, strict subcritical
contraction `Φ(p) < 1` (`Φ(p)^n → 0`) on all of `p ∈ (1, 2)`, and supercritical growth `1 < Φ(p)`
for `p > 2`. -/
theorem syracuse_ifs_lp_subcritical_phase_transition :
    (∀ p : ℝ, 0 < p →
      HasSum (fun a : ℕ => (3 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (-(p : ℝ))) ^ (a + 1))
        (syracuseLpPhi p)) ∧
    (syracuseLpPhi 1 = 1 ∧ syracuseLpPhi 2 = 1) ∧
    (∀ p : ℝ, 1 < p → p < 2 →
      syracuseLpPhi p < 1 ∧
        Filter.Tendsto (fun n : ℕ => (syracuseLpPhi p) ^ n) Filter.atTop (nhds 0)) ∧
    (∀ p : ℝ, 2 < p → 1 < syracuseLpPhi p) := by
  have hsum : ∀ p : ℝ, 0 < p →
      HasSum (fun a : ℕ => (3 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (-(p : ℝ))) ^ (a + 1))
        (syracuseLpPhi p) := by
    intro p hp
    have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hp
    have h2mp_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) (-p)
    have h2mp_eq : (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ := Real.rpow_neg (by norm_num) p
    have h2mp_lt1 : (2 : ℝ) ^ (-p) < 1 := by
      rw [h2mp_eq]
      exact inv_lt_one_of_one_lt₀ h2p_gt1
    have hgeom := hasSum_geometric_of_lt_one h2mp_nn h2mp_lt1
    have hmul := hgeom.mul_left ((3 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (-p))
    have hfun : (fun a : ℕ => ((3 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (-p)) * ((2 : ℝ) ^ (-p)) ^ a) =
        fun a : ℕ => (3 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (-p)) ^ (a + 1) := by
      funext a
      rw [pow_succ', mul_assoc]
    have hrhs : ((3 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (-p)) * (1 - (2 : ℝ) ^ (-p))⁻¹ = syracuseLpPhi p := by
      rw [h2mp_eq]
      have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by linarith
      have hsub_ne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
      unfold syracuseLpPhi
      field_simp
    rwa [hfun, hrhs] at hmul
  have hbdry : syracuseLpPhi 1 = 1 ∧ syracuseLpPhi 2 = 1 := by
    unfold syracuseLpPhi
    constructor <;> norm_num
  have hsub : ∀ p : ℝ, 1 < p → p < 2 →
      syracuseLpPhi p < 1 ∧
        Filter.Tendsto (fun n : ℕ => (syracuseLpPhi p) ^ n) Filter.atTop (nhds 0) := by
    intro p hp1 hp2
    have ht0 : 0 < 2 - p := by linarith
    have ht1 : 2 - p < 1 := by linarith
    have hlog32 : Real.log (3 / 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hlog12 : Real.log (1 / 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hexp1 := lpGreen_exp_convex_lt
      (a := 1 * Real.log (3 / 2)) (b := 2 * Real.log (3 / 2))
      (by intro h; apply hlog32; linarith) ht0 ht1
    have hexp2 := lpGreen_exp_convex_lt
      (a := 1 * Real.log (1 / 2)) (b := 2 * Real.log (1 / 2))
      (by intro h; apply hlog12; linarith) ht0 ht1
    have hp_eq1 : (2 - p) * (1 * Real.log (3 / 2)) + (1 - (2 - p)) * (2 * Real.log (3 / 2)) =
        p * Real.log (3 / 2) := by ring
    have hp_eq2 : (2 - p) * (1 * Real.log (1 / 2)) + (1 - (2 - p)) * (2 * Real.log (1 / 2)) =
        p * Real.log (1 / 2) := by ring
    rw [hp_eq1] at hexp1
    rw [hp_eq2] at hexp2
    have hg_lt : lpGreenConvexG p < (2 - p) * lpGreenConvexG 1 + (1 - (2 - p)) * lpGreenConvexG 2 := by
      dsimp only [lpGreenConvexG]
      have h1 : (1 / 3 : ℝ) * Real.exp (p * Real.log (3 / 2)) <
          (1 / 3 : ℝ) * ((2 - p) * Real.exp (1 * Real.log (3 / 2)) +
            (1 - (2 - p)) * Real.exp (2 * Real.log (3 / 2))) :=
        mul_lt_mul_of_pos_left hexp1 (by norm_num)
      linarith
    rw [lpGreen_convexG_one_two.1, lpGreen_convexG_one_two.2] at hg_lt
    have hg_lt1 : lpGreenConvexG p < 1 := by linarith
    rw [lpGreen_convexG_eq p] at hg_lt1
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have hnum_lt : (3 : ℝ) ^ (p - 1) + 1 < (2 : ℝ) ^ p := (div_lt_one h2p_pos).mp hg_lt1
    have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hphi_lt1 : syracuseLpPhi p < 1 := by
      unfold syracuseLpPhi
      rw [div_lt_one (by linarith)]
      linarith
    have hphi_nn : 0 ≤ syracuseLpPhi p := by
      unfold syracuseLpPhi
      exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
    exact ⟨hphi_lt1, tendsto_pow_atTop_nhds_zero_of_lt_one hphi_nn hphi_lt1⟩
  have hsup : ∀ p : ℝ, 2 < p → 1 < syracuseLpPhi p := by
    intro p hp2
    have hp1_pos : 0 < p - 1 := by linarith
    set a : ℝ := (p - 2) / (p - 1)
    have ha0 : 0 < a := div_pos (by linarith) hp1_pos
    have ha1 : a < 1 := (div_lt_one hp1_pos).mpr (by linarith)
    have h1ma : 1 - a = 1 / (p - 1) := by dsimp [a]; field_simp; ring
    have hlog32 : Real.log (3 / 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hlog12 : Real.log (1 / 2) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hne_p : (1 : ℝ) ≠ p := by linarith
    have hexp1 := lpGreen_exp_convex_lt
      (a := 1 * Real.log (3 / 2)) (b := p * Real.log (3 / 2))
      (by intro h; apply hne_p; exact mul_right_cancel₀ hlog32 h) ha0 ha1
    have hexp2 := lpGreen_exp_convex_lt
      (a := 1 * Real.log (1 / 2)) (b := p * Real.log (1 / 2))
      (by intro h; apply hne_p; exact mul_right_cancel₀ hlog12 h) ha0 ha1
    have h2_eq1 : a * (1 * Real.log (3 / 2)) + (1 - a) * (p * Real.log (3 / 2)) =
        2 * Real.log (3 / 2) := by
      dsimp [a]; field_simp; ring
    have h2_eq2 : a * (1 * Real.log (1 / 2)) + (1 - a) * (p * Real.log (1 / 2)) =
        2 * Real.log (1 / 2) := by
      dsimp [a]; field_simp; ring
    rw [h2_eq1] at hexp1
    rw [h2_eq2] at hexp2
    have hg_gt : lpGreenConvexG 2 < a * lpGreenConvexG 1 + (1 - a) * lpGreenConvexG p := by
      dsimp only [lpGreenConvexG]
      have h1 : (1 / 3 : ℝ) * Real.exp (2 * Real.log (3 / 2)) <
          (1 / 3 : ℝ) * (a * Real.exp (1 * Real.log (3 / 2)) +
            (1 - a) * Real.exp (p * Real.log (3 / 2))) :=
        mul_lt_mul_of_pos_left hexp1 (by norm_num)
      linarith
    rw [lpGreen_convexG_one_two.1, lpGreen_convexG_one_two.2] at hg_gt
    have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
    have hg_gt1 : 1 < lpGreenConvexG p := by
      nlinarith
    rw [lpGreen_convexG_eq p] at hg_gt1
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have hnum_gt : (2 : ℝ) ^ p < (3 : ℝ) ^ (p - 1) + 1 := (one_lt_div h2p_pos).mp hg_gt1
    have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
    unfold syracuseLpPhi
    rw [one_lt_div (by linarith)]
    linarith
  exact ⟨hsum, hbdry, hsub, hsup⟩

/-! ## 2. Green Pushforward Identity & `L^p → Uniform Integrability` -/

private lemma lpGreen_logNorm_pos {N : ℕ} (hN : 1 ≤ N) : 0 < logNorm N := by
  unfold logNorm
  have h1 : 1 ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle : (1 : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (n : ℝ) := by
    simpa using Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) h1
  linarith

private lemma lpGreen_rn_nonneg (K N : ℕ) (A W : Finset ℕ) (y : ℕ) :
    0 ≤ syrGreenRN K N A W y := by
  unfold syrGreenRN
  split_ifs with h
  · exact le_rfl
  · have hN_nn : 0 ≤ logNorm N := by
      unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
    positivity

private lemma lpGreen_pushforward_identity (E : Set ℕ) (K N : ℕ) (A W : Finset ℕ)
    (hN : 1 ≤ N) (hW : W.Nonempty) :
    ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRN K N A W y / ((y : ℝ) * logNorm N) =
      (∑ s ∈ W, ((A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
        Nat.iterate syrOddStep s x ∈ E)).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
  have hLN_pos : 0 < logNorm N := lpGreen_logNorm_pos hN
  have hW_ne : W.card ≠ 0 := Nat.pos_iff_ne_zero.mp hW.card_pos
  have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (· ∈ E),
      syrGreenRN K N A W y / ((y : ℝ) * logNorm N) =
        (syrGreenCount A W y : ℝ) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hy_ne : y ≠ 0 := by omega
    unfold syrGreenRN
    simp only [hy_ne, hW_ne, or_self, ↓reduceIte]
    have hyR : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy_ne
    have hLN_ne : logNorm N ≠ 0 := hLN_pos.ne'
    have hW_R : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_ne
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hdiv_sum :
      ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), (syrGreenCount A W y : ℝ) / ((W.card : ℝ) * (2 : ℝ) ^ K) =
        (∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), (syrGreenCount A W y : ℝ)) /
          ((W.card : ℝ) * (2 : ℝ) ^ K) := by
    rw [← Finset.sum_div]
  rw [hdiv_sum]
  congr 1
  have hnat_swap :
      ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenCount A W y =
        ∑ s ∈ W, (A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
          Nat.iterate syrOddStep s x ∈ E)).card := by
    unfold syrGreenCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 1 N).filter (· ∈ E)) : Set ℕ)
        (fun y => A.filter (fun x => Nat.iterate syrOddStep s x = y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    have hbi :
        ((Finset.Icc 1 N).filter (· ∈ E)).biUnion (fun y => A.filter (fun x => Nat.iterate syrOddStep s x = y)) =
          A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧ Nat.iterate syrOddStep s x ∈ E) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hyI, hyE⟩, hxA, hxy⟩
        exact ⟨hxA, by rwa [hxy], by rwa [hxy]⟩
      · rintro ⟨hxA, hxI, hxE⟩
        exact ⟨Nat.iterate syrOddStep s x, ⟨hxI, hxE⟩, hxA, rfl⟩
    rw [← hbi, Finset.card_biUnion hdisj]
  exact_mod_cast hnat_swap

private lemma lpGreen_lp_tail_le (K N : ℕ) (A W : Finset ℕ) (p M : ℝ)
    (hp : 1 < p) (hM : 0 < M) :
    syrGreenUITail K N A W M ≤ syrGreenLpMoment K N A W p / M ^ (p - 1) := by
  by_cases hN : 1 ≤ N
  · have hLN_pos : 0 < logNorm N := lpGreen_logNorm_pos hN
    have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM (p - 1)
    have hp1_nn : 0 ≤ p - 1 := by linarith
    have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
        M ^ (p - 1) * (syrGreenRN K N A W y / ((y : ℝ) * logNorm N)) ≤
          (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
      have hg_pos : 0 < syrGreenRN K N A W y := lt_trans hM hy.2
      have hpow_le : M ^ (p - 1) ≤ (syrGreenRN K N A W y) ^ (p - 1) :=
        Real.rpow_le_rpow hM.le hy.2.le hp1_nn
      have hmul_g : M ^ (p - 1) * syrGreenRN K N A W y ≤ (syrGreenRN K N A W y) ^ p := by
        calc M ^ (p - 1) * syrGreenRN K N A W y
            ≤ (syrGreenRN K N A W y) ^ (p - 1) * syrGreenRN K N A W y :=
              mul_le_mul_of_nonneg_right hpow_le hg_pos.le
          _ = (syrGreenRN K N A W y) ^ (p - 1) * (syrGreenRN K N A W y) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (syrGreenRN K N A W y) ^ ((p - 1) + 1) :=
              (Real.rpow_add hg_pos (p - 1) 1).symm
          _ = (syrGreenRN K N A W y) ^ p := by ring_nf
      have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos hy_pos hLN_pos
      calc M ^ (p - 1) * (syrGreenRN K N A W y / ((y : ℝ) * logNorm N))
          = (M ^ (p - 1) * syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) := by ring
        _ ≤ (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N) :=
            div_le_div_of_nonneg_right hmul_g hden_pos.le
    have hsum_filter :
        M ^ (p - 1) * syrGreenUITail K N A W M ≤
          ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
            (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N) := by
      unfold syrGreenUITail
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsum_sub :
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
          (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N) ≤
          syrGreenLpMoment K N A W p := by
      unfold syrGreenLpMoment
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro y _ _
      exact div_nonneg (Real.rpow_nonneg (lpGreen_rn_nonneg K N A W y) p) (by positivity)
    exact (le_div_iff₀ hMp_pos).mpr (by rw [mul_comm]; exact hsum_filter.trans hsum_sub)
  · have hN0 : N = 0 := by omega
    subst hN0
    unfold syrGreenUITail syrGreenLpMoment
    simp

/-- **Principal Declaration 2 (`pre_exhaustion_green_lp_implies_uniform_integrability`):**
Establishes the exact finite Green pushforward identity, the universal `L^p` UI tail bound
`syrGreenUITail ≤ syrGreenLpMoment / M^(p-1)` (`p > 1`), and uniform `L^p` boundedness ⇒
uniform integrability of pre-exhaustion Green Radon–Nikodym densities. -/
theorem pre_exhaustion_green_lp_implies_uniform_integrability :
    (∀ (E : Set ℕ) (K N : ℕ) (A W : Finset ℕ), 1 ≤ N → W.Nonempty →
      ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRN K N A W y / ((y : ℝ) * logNorm N) =
        (∑ s ∈ W, ((A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
          Nat.iterate syrOddStep s x ∈ E)).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K)) ∧
    (∀ (K N : ℕ) (A W : Finset ℕ) (p M : ℝ), 1 < p → 0 < M →
      syrGreenUITail K N A W M ≤ syrGreenLpMoment K N A W p / M ^ (p - 1)) ∧
    (∀ (A W : ℕ → Finset ℕ) (N : ℕ → ℕ) (p C : ℝ) (K₀ : ℕ),
      1 < p → 0 ≤ C →
      (∀ K ≥ K₀, syrGreenLpMoment K (N K) (A K) (W K) p ≤ C) →
      ∀ ε > 0, ∃ M > 0, ∀ K ≥ K₀, syrGreenUITail K (N K) (A K) (W K) M ≤ ε) := by
  refine ⟨fun E K N A W hN hW => lpGreen_pushforward_identity E K N A W hN hW,
    fun K N A W p M hp hM => lpGreen_lp_tail_le K N A W p M hp hM, ?_⟩
  intro A W N p C K₀ hp hC hLp ε hε
  have hp1_pos : 0 < p - 1 := by linarith
  have htend : Filter.Tendsto (fun M : ℝ => M ^ (p - 1)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hp1_pos
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨M₀, hM0⟩ := htend ((C + 1) / ε)
  refine ⟨max 1 M₀, lt_of_lt_of_le (by norm_num) (le_max_left 1 M₀), fun K hK => ?_⟩
  have hM_pos : 0 < max 1 M₀ := lt_of_lt_of_le (by norm_num) (le_max_left 1 M₀)
  have hMp_pos : 0 < (max 1 M₀) ^ (p - 1) := Real.rpow_pos_of_pos hM_pos (p - 1)
  have hpow_ge : (C + 1) / ε ≤ (max 1 M₀) ^ (p - 1) := hM0 (max 1 M₀) (le_max_right 1 M₀)
  have hC_le : C / (max 1 M₀) ^ (p - 1) ≤ ε := by
    rw [div_le_iff₀ hMp_pos]
    have hmul : C + 1 ≤ (max 1 M₀) ^ (p - 1) * ε := (div_le_iff₀ hε).mp hpow_ge
    linarith
  exact (lpGreen_lp_tail_le K (N K) (A K) (W K) p (max 1 M₀) hp hM_pos).trans
    ((div_le_div_of_nonneg_right (hLp K hK) hMp_pos.le).trans hC_le)

/-! ## 3. Zero-Loss Green Uniform-Integrability Dynamical Tauberian Bridge -/

private lemma lpGreen_odd_shell_tauberian_bound (f : ℕ → ℝ) (hf : Monotone f)
    (K : ℕ) (hK : 1 ≤ K) (A W : Finset ℕ) (hW : W.Nonempty)
    (hsub : A ⊆ oddDyadicShell (K + 1))
    (hnoninc : ∀ x ∈ A, ∀ s ∈ W, Nat.iterate syrOddStep s x ≤ x)
    (M : ℝ) (hM : 0 < M) :
    let E := collatzExceptionalSet f
    let N := 2 ^ (K + 1) - 1
    (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
      M * logDensityAt E N + syrGreenUITail K N A W M +
        (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K) := by
  intro E N
  have hN_ge1 : 1 ≤ N := by
    have h1 : 2 ^ 2 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    dsimp [N]; omega
  have hLN_pos : 0 < logNorm N := lpGreen_logNorm_pos hN_ge1
  have hpart_odd :
      ((oddDyadicShell (K + 1)).filter (· ∈ E)).card ≤
        (A.filter (· ∈ E)).card + (oddDyadicShell (K + 1) \ A).card := by
    have hinc : (oddDyadicShell (K + 1)).filter (· ∈ E) ⊆
        A.filter (· ∈ E) ∪ (oddDyadicShell (K + 1) \ A) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      by_cases hxA : x ∈ A
      · left; exact ⟨hxA, hx.2⟩
      · right; exact ⟨hx.1, hxA⟩
    exact (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
  have hpart_R :
      (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
        ((A.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K +
          (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K) := by
    have hnatR : (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) ≤
        ((A.filter (· ∈ E)).card : ℝ) + ((oddDyadicShell (K + 1) \ A).card : ℝ) := by
      exact_mod_cast hpart_odd
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnatR (by positivity)
  have hA_push :
      ((A.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
        ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRN K N A W y / ((y : ℝ) * logNorm N) := by
    rw [lpGreen_pushforward_identity E K N A W hN_ge1 hW]
    have hs_le : ∀ s ∈ W, (A.filter (· ∈ E)).card ≤
        (A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
          Nat.iterate syrOddStep s x ∈ E)).card := by
      intro s hs
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter] at hx ⊢
      have hx_odd : x ∈ oddDyadicShell (K + 1) := hsub hx.1
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hx_odd
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow K 2 (by decide)) hx_odd.1.1
      have hxs : Nat.iterate syrOddStep s x ≤ x := hnoninc x hx.1 s hs
      have hstep_ge1 : 1 ≤ Nat.iterate syrOddStep s x := by
        clear hs hxs
        induction s with
        | zero => simpa using hx1
        | succ m ih => rw [Function.iterate_succ_apply']; exact syrOddStep_pos ih
      have hstep_Icc : Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨hstep_ge1, by dsimp [N]; omega⟩
      have hdom := (collatzOrbitMin_syrOddStep_and_pow2_dominance x s 0).2.2.2 hx1 hx_odd.2
      have hE_y : Nat.iterate syrOddStep s x ∈ E := by
        refine ⟨hstep_ge1, ?_⟩
        have hfx : f (Nat.iterate syrOddStep s x) ≤ f x := hf hxs
        have hxE : f x < (collatzOrbitMin x : ℝ) := hx.2.2
        have hmin_le : (collatzOrbitMin x : ℝ) ≤ (collatzOrbitMin (Nat.iterate syrOddStep s x) : ℝ) := by
          exact_mod_cast hdom.2.2
        linarith
      exact ⟨hx.1, hstep_Icc, hE_y⟩
    have hsum_le : ((W.card : ℝ) * ((A.filter (· ∈ E)).card : ℝ)) ≤
        ∑ s ∈ W, ((A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
          Nat.iterate syrOddStep s x ∈ E)).card : ℝ) := by
      calc (W.card : ℝ) * ((A.filter (· ∈ E)).card : ℝ)
          = ∑ _s ∈ W, ((A.filter (· ∈ E)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ W, ((A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
              Nat.iterate syrOddStep s x ∈ E)).card : ℝ) :=
            Finset.sum_le_sum fun s hs => by exact_mod_cast hs_le s hs
    have hden_pos : 0 < (W.card : ℝ) * (2 : ℝ) ^ K := mul_pos (Nat.cast_pos.mpr hW.card_pos) (by positivity)
    calc ((A.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K
        = ((W.card : ℝ) * ((A.filter (· ∈ E)).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
            have hW_ne : (W.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW.card_pos).ne'
            field_simp
      _ ≤ (∑ s ∈ W, ((A.filter (fun x => Nat.iterate syrOddStep s x ∈ Finset.Icc 1 N ∧
              Nat.iterate syrOddStep s x ∈ E)).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) :=
            div_le_div_of_nonneg_right hsum_le hden_pos.le
  set S_E := (Finset.Icc 1 N).filter (· ∈ E)
  set S_lo := S_E.filter (fun y => syrGreenRN K N A W y ≤ M)
  set S_hi := S_E.filter (fun y => M < syrGreenRN K N A W y)
  have hsplit : S_E = S_lo ∪ S_hi := by
    ext y; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hy; by_cases h : syrGreenRN K N A W y ≤ M
      · left; exact ⟨hy, h⟩
      · right; exact ⟨hy, lt_of_not_ge h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro y h1 h2
    rw [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  have hlo_bound :
      ∑ y ∈ S_lo, syrGreenRN K N A W y / ((y : ℝ) * logNorm N) ≤ M * logDensityAt E N := by
    have h1 : ∑ y ∈ S_lo, syrGreenRN K N A W y / ((y : ℝ) * logNorm N) ≤
        ∑ y ∈ S_lo, M / ((y : ℝ) * logNorm N) := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Finset.mem_filter] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hy.1).1).1
      exact div_le_div_of_nonneg_right hy.2 (mul_pos hy_pos hLN_pos).le
    have h2 : ∑ y ∈ S_lo, M / ((y : ℝ) * logNorm N) ≤
        ∑ y ∈ S_E, M / ((y : ℝ) * logNorm N) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro y hy _
      have hy_pos : (0 : ℝ) < (y : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      exact div_nonneg hM.le (mul_pos hy_pos hLN_pos).le
    have h3 : ∑ y ∈ S_E, M / ((y : ℝ) * logNorm N) = M * logDensityAt E N := by
      have hterm : ∀ y ∈ S_E, M / ((y : ℝ) * logNorm N) = (M / logNorm N) * ((1 : ℝ) / (y : ℝ)) := by
        intro y _; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hlogW : ∑ y ∈ S_E, (1 : ℝ) / (y : ℝ) = logWeight E N := by
        unfold logWeight
        rw [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext y; simp]
        rw [← Finset.sum_filter]
      rw [hlogW]; unfold logDensityAt; ring
    exact h1.trans (h2.trans_eq h3)
  have hhi_bound :
      ∑ y ∈ S_hi, syrGreenRN K N A W y / ((y : ℝ) * logNorm N) ≤ syrGreenUITail K N A W M := by
    unfold syrGreenUITail
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
    · intro y hy _
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
      exact div_nonneg (lpGreen_rn_nonneg K N A W y) (mul_pos hy_pos hLN_pos).le
  have hsum_split :
      ∑ y ∈ S_E, syrGreenRN K N A W y / ((y : ℝ) * logNorm N) ≤
        M * logDensityAt E N + syrGreenUITail K N A W M := by
    rw [hsplit, Finset.sum_union hdisj]
    exact add_le_add hlo_bound hhi_bound
  linarith [hpart_R, hA_push, hsum_split]

/-- **Principal Declaration 3 (`green_uniform_integrability_upgrades_log_density_to_nat_density_one`):**
1. Zero-loss odd-shell UI dynamical Tauberian bound (`≤ M * logDensityAt E N + UI_tail + exc_frac`).
2. Full `v₂`-coset lift: uniform integrability on pre-exhaustion non-increasing odd subsets `A_K`
   with `(oddShell \ A_K).card / 2^K → 0` upgrades `HasLogDensityZero (collatzExceptionalSet f)`
   directly to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne`. -/
theorem green_uniform_integrability_upgrades_log_density_to_nat_density_one (f : ℕ → ℝ) (hf : Monotone f) :
    let E := collatzExceptionalSet f
    (∀ (K : ℕ) (A W : Finset ℕ) (M : ℝ), 1 ≤ K → W.Nonempty →
      A ⊆ oddDyadicShell (K + 1) →
      (∀ x ∈ A, ∀ s ∈ W, Nat.iterate syrOddStep s x ≤ x) → 0 < M →
      (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
        M * logDensityAt E (2 ^ (K + 1) - 1) + syrGreenUITail K (2 ^ (K + 1) - 1) A W M +
          (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K)) ∧
    (∀ (A W : ℕ → Finset ℕ),
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate syrOddStep s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ ε > 0, ∃ M > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        syrGreenUITail K (2 ^ (K + 1) - 1) (A K) (W K) M ≤ ε) →
      HasLogDensityZero E →
      HasDyadicShellDecay E ∧
      HasNaturalDensityZero E ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ)))) := by
  intro E
  refine ⟨fun K A W M hK hW hsub hnoninc hM =>
    lpGreen_odd_shell_tauberian_bound f hf K hK A W hW hsub hnoninc M hM, ?_⟩
  intro A W hAW hrem_tendsto hUI hlog0
  have hdecay : HasDyadicShellDecay E := by
    unfold HasDyadicShellDecay
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow2_tail : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun v : ℕ => ((1 / 2 : ℝ) ^ v) * 2) Filter.atTop (nhds (0 * 2)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
      rw [zero_mul] at h1
      refine h1.congr fun v => ?_
      rw [one_div, inv_pow]; ring
    rw [Metric.tendsto_atTop] at hpow2_tail
    obtain ⟨v₀, hv0⟩ := hpow2_tail (ε / 4) (by linarith)
    set v := max 1 v₀
    have hv1 : 1 ≤ v := le_max_left 1 v₀
    have hv_tail : (2 : ℝ) / (2 : ℝ) ^ v < ε / 4 := by
      have := hv0 v (le_max_right 1 v₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    obtain ⟨M, hM, K_ui, hK_ui⟩ := hUI (ε / 12) (by linarith)
    rw [Metric.tendsto_atTop] at hrem_tendsto
    obtain ⟨K_rem, hK_rem⟩ := hrem_tendsto (ε / 12) (by linarith)
    unfold HasLogDensityZero at hlog0
    rw [Metric.tendsto_atTop] at hlog0
    obtain ⟨N_log, hN_log⟩ := hlog0 (ε / (12 * M)) (by positivity)
    set K₀ := max (max (K_ui + v + 1) (K_rem + v + 1)) (max (N_log + v + 1) (2 * v + 2))
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_ui_v : K_ui + v + 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hK_rem_v : K_rem + v + 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK_log_v : N_log + v + 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK_2v : 2 * v + 2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    have hshell_lt : dyadicShellDensity E K < ε := by
      let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
      have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
        ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
        constructor
        · intro hn; have hm := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm.1.1
          have hv_lt : v2 n < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
            (lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hm.1.2)
          exact ⟨v2 n, hv_lt, hn, rfl⟩
        · rintro ⟨_, _, hn, _⟩; exact hn
      have hfib_inj : ∀ a : ℕ, Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
        intro a n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
        rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
        have hn1_pos : 0 < n₁ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₁.1.1.1
        have hn2_pos : 0 < n₂ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₂.1.1.1
        have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn1_pos
        have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn2_pos
        change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
        calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
          _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
          _ = n₂ := Nat.mul_div_cancel' hd₂
      have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ (K - a) := by
        intro a ha
        have hKa_ge1 : 1 ≤ K - a := by omega
        have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E) := by
          intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
          rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_gt⟩, hvn⟩
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
          have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
          have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
          have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
          have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
          have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a :=
            Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
          have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) :=
            Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
          have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
          have hu_E : n / 2 ^ a ∈ E := by
            refine ⟨hu_pos, ?_⟩
            have hfu : f (n / 2 ^ a) ≤ f n := hf (Nat.div_le_self n (2 ^ a))
            have hmin_le : collatzOrbitMin n ≤ collatzOrbitMin (n / 2 ^ a) := by
              have h := collatzOrbitMin_pow2_mul_le a (n / 2 ^ a)
              rwa [hn_eq] at h
            have hmin_R : (collatzOrbitMin n : ℝ) ≤ (collatzOrbitMin (n / 2 ^ a) : ℝ) := by
              exact_mod_cast hmin_le
            linarith [hn_gt.2]
          rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
          exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
        have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
        obtain ⟨hW_ne, hAK_sub, hAK_noninc⟩ := hAW (K - a) hKa_ge1
        have htaub := lpGreen_odd_shell_tauberian_bound f hf (K - a) hKa_ge1 (A (K - a)) (W (K - a))
          hW_ne hAK_sub hAK_noninc M hM
        have hui_le : syrGreenUITail (K - a) (2 ^ (K - a + 1) - 1) (A (K - a)) (W (K - a)) M ≤ ε / 12 :=
          hK_ui (K - a) (by omega)
        have hrem_le : ((oddDyadicShell (K - a + 1) \ A (K - a)).card : ℝ) / (2 : ℝ) ^ (K - a) ≤ ε / 12 := by
          have hd := hK_rem (K - a) (by omega)
          have hnn : 0 ≤ ((oddDyadicShell (K - a + 1) \ A (K - a)).card : ℝ) / (2 : ℝ) ^ (K - a) :=
            div_nonneg (Nat.cast_nonneg _) (by positivity)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
          exact hd.le
        have hN_ge_log : N_log ≤ 2 ^ (K - a + 1) - 1 := by
          have h1 : N_log < K - a + 1 := by omega
          have h2 : K - a + 1 < 2 ^ (K - a + 1) := Nat.lt_pow_self (by decide : 1 < 2)
          omega
        have hlog_le : logDensityAt E (2 ^ (K - a + 1) - 1) ≤ ε / (12 * M) := by
          have hd := hN_log (2 ^ (K - a + 1) - 1) hN_ge_log
          have hnn : 0 ≤ logDensityAt E (2 ^ (K - a + 1) - 1) := by
            unfold logDensityAt logWeight logNorm
            exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
          exact hd.le
        have hMlog : M * logDensityAt E (2 ^ (K - a + 1) - 1) ≤ ε / 12 := by
          calc M * logDensityAt E (2 ^ (K - a + 1) - 1) ≤ M * (ε / (12 * M)) :=
                mul_le_mul_of_nonneg_left hlog_le hM.le
            _ = ε / 12 := by field_simp
        have hfrac_le : (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ (K - a) ≤ ε / 4 := by
          linarith
        have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
        exact (div_le_iff₀ h2Ka_pos).mp ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hfrac_le)
      have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
        intro a ha; rw [Finset.mem_Ico] at ha
        have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
          intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
          rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, _⟩, hvn⟩
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
          have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
          have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
          exact Finset.mem_Ico.mpr
            ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
              Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
        exact_mod_cast (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)).trans_eq
          (by rw [Nat.card_Ico, pow_succ']; omega : (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))
      have hsum_ico : ∀ w : ℕ, w ≤ K → ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
        intro w hw
        have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
          intro N; induction N with | zero => decide | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
        have hnat : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - w) := by
          have hsum_eq : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - w + 1), 2 ^ b := by
            refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
            · intro b hb; rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega
            · intro a ha; rw [Finset.mem_Ico] at ha; omega
            · intro b hb; rw [Finset.mem_range] at hb; omega
            · intro _ _; rfl
          rw [hsum_eq]; have hg := hgeom (K - w); rw [pow_succ'] at hg; omega
        exact_mod_cast hnat
      have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
        rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
        simpa using hsum_ico 0 (Nat.zero_le K)
      have hsum_tail_two : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
        have hR := hsum_ico v (by omega)
        have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
          conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
        have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
        rw [hpow]; calc _ ≤ 2 * (2 : ℝ) ^ (K - v) := hR
          _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by field_simp
      have hsplit_range : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
        ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj_range : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
        rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hcard_tot : ((dyadicShell E K).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
        have hnat : (dyadicShell E K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
          rw [hpart]; exact Finset.card_biUnion_le
        have hR : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by exact_mod_cast hnat
        rw [hsplit_range, Finset.sum_union hdisj_range] at hR
        have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K := by
          calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
              ≤ ∑ a ∈ Finset.range v, (ε / 4) * (2 : ℝ) ^ (K - a) :=
                Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
            _ = (ε / 4) * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
            _ ≤ (ε / 4) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
                refine mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
                intro a ha; rw [Finset.mem_range] at ha ⊢; omega
            _ ≤ (ε / 4) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_all_two (by positivity)
            _ = (ε / 2) * (2 : ℝ) ^ K := by ring
        have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v :=
          (Finset.sum_le_sum hfib_tail).trans hsum_tail_two
        linarith
      unfold dyadicShellDensity
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hdiv_tot : ((dyadicShell E K).card : ℝ) / (2 : ℝ) ^ K ≤ ε / 2 + 2 / (2 : ℝ) ^ v := by
        have h1 := div_le_div_of_nonneg_right hcard_tot h2K_pos.le
        have h2K_ne : (2 : ℝ) ^ K ≠ 0 := h2K_pos.ne'
        have hrhs_eq : ((ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K =
            ε / 2 + 2 / (2 : ℝ) ^ v := by field_simp
        rwa [hrhs_eq] at h1
      linarith
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = E := by
      ext n; simp [E, collatzExceptionalSet]
    unfold HasNatDensityOne
    rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

end PostTaoBridge.SubcriticalLpGreenTauberianBridge

/- APAF Bioinformatics | SubcriticalLpGreenTauberianBridge.lean | Approved | 2026-12-07 -/
