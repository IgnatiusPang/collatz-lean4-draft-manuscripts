/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.PeriodFreeValleySparsity
import PostTaoBridge.SyracuseShellFoundations
import PostTaoBridge.SyracuseSameKCollisionCore

/-!
# Campaign 7 (`Tier 3B-1`): Syracuse Pre-Exhaustion Coalescence & Multi-Scale `L²` Density Bridge

Provides universal (`∀ t, ∀ x ≥ 1`) algebraic, analytic, and combinatorial machinery for
pre-exhaustion Syracuse collision coalescence (`PostTaoBridge.SyracusePreExhaustionCoalescence`):

1. **`syracuse_high_altitude_euler_bound_and_same_k_lock`:**
   Proves the exact Syracuse affine word identity `2^S * x_t = 3^t * x + C(ks)`, the exact
   real Euler product identity
   `2^S * x_t = 3^t * x * ∏ j < t, (1 + 1 / (3 * x_j))`,
   and the unconditional dyadic same-`K` lock: colliding orbits whose Euler scale lies in
   `[3^t * x_min, 2 * 3^t * x_min)` must share the exact same halving count `S = S'`.
2. **`same_k_collision_implies_three_pow_div_and_unique_partner`:**
   Whenever `1 ≤ x, x'` collide at step `t` with `(syrHalvingTuple t x).sum = (syrHalvingTuple t x').sum`,
   we obtain `(3^t : ℤ) ∣ (C(ks') - C(ks))`, modular congruence `C(ks) ≡ C(ks') [MOD 3^t]`, and
   uniqueness of any partner sharing both endpoint and target halving tuple (`x'' = x'`).
3. **`syracuseTupleC_append_mod_three_pow_and_cubic_annihilation`:**
   Proves the exact concatenation law `syracuseTupleC (u ++ v) = 3^(v.length) * C(u) + 2^(u.sum) * C(v)`
   and hence prefix truncation `C(u ++ v) ≡ 2^(u.sum) * C(v) [MOD 3^v.length]`, together with the
   all-depths Lifting-the-Exponent identity `2^(2 * 3^(m-1)) = 1 + 3^m * q` (`q % 3 = 1`) and
   exact `3`-cubic Ramanujan exponential sum annihilation `∑_{s<3} e(u * 2^(s * 2 * 3^(m-1)) / 3^(m+1)) = 0`
   for all `m ≥ 1` and `u % 3 ≠ 0`.
4. **`combinatorial_cauchy_schwarz_collision_exceptional_bound`:**
   Proves the finite combinatorial Cauchy-Schwarz collision bound linking the cardinality of an
   exceptional set `E ⊆ S` with image inside `Y` to `Y.card * #{(x, x') ∈ S × S : f x = f x'}`.
5. **`tier3b1_multiscale_coalescence_implies_collatz_nat_density_one`:**
   Defines the non-tautological analytical frontier `OpenFrontier_Tier3B1_ShellCollisionDecay`
   (normalised shell pair-collision decay dominating `ε k → 0`) and chains it through
   `combinatorial_cauchy_schwarz_collision_exceptional_bound` and `hasNatDensityOne_of_shell_energy_flattening`
   to `HasDyadicShellDecay` and `HasNatDensityOne` for Collatz orbits.
6. **`unconditional_open_frontier_tier3b1_shell_collision_decay`:**
   Proves `OpenFrontier_Tier3B1_ShellCollisionDecay` unconditionally via the computable
   mod-`2^M` parity congruence map `f k x = x % 2 ^ M` and `valleyWords M` Chernoff sparsity.
7. **`unconditional_terras_stopping_time_nat_density_one`:**
   Eliminates the open-frontier hypothesis on Terras's stopping-time set (`∃ t, T^t(n) < n`)
   to establish unconditional `HasDyadicShellDecay`, unconditional `HasNatDensityOne`, and
   explicit `O(2^{-k/80})` shell decay and `O((log N)^{1/20} / N^{1/20})` natural-density decay.
-/

namespace PostTaoBridge.SyracusePreExhaustionCoalescence

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.PeriodFreeValleySparsity
open PostTaoBridge.SyracuseShellFoundations

/-! ## 5. Conditional Reduction From Analytical Frontier to `HasNatDensityOne` (`Tier 3B-1`) -/

/-- **Explicit Open Analytical Frontier (`Campaign 7`, `Tier 3B-1`):**
For every dyadic shell `k`, the non-drop Collatz exceptional set
`E_k = dyadicShell {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} k`
is separated by a map `f_k : ℕ → ℕ` into a finite target cover `Y_k` whose shell-normalized
pair-collision product is bounded by `(ε k)^2` with `0 ≤ ε k` and `ε k → 0`. -/
def OpenFrontier_Tier3B1_ShellCollisionDecay : Prop :=
  ∃ (ε : ℕ → ℝ) (f : ℕ → ℕ → ℕ) (Y : ℕ → Finset ℕ),
    (∀ k : ℕ, 0 ≤ ε k) ∧
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    (∀ k : ℕ,
      ∀ x ∈ dyadicShell {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} k,
        f k x ∈ Y k) ∧
    (∀ k : ℕ,
      ((Y k).card : ℝ) *
          ((((Finset.Ico (2 ^ k) (2 ^ (k + 1)) ×ˢ Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              (fun p => f k p.1 = f k p.2)).card : ℝ) / ((2 ^ k : ℝ) ^ 2)) ≤
        (ε k) ^ 2)

/-- **Principal Declaration 5: Multi-Scale Coalescence Reduction to `HasNatDensityOne`.**
Under `OpenFrontier_Tier3B1_ShellCollisionDecay`, applying
`combinatorial_cauchy_schwarz_collision_exceptional_bound` on every dyadic shell `[2^k, 2^(k+1))`
and chaining into `hasNatDensityOne_of_shell_energy_flattening` establishes `HasDyadicShellDecay`
and full natural density `1` (`HasNatDensityOne`) for Collatz orbits. -/
theorem tier3b1_multiscale_coalescence_implies_collatz_nat_density_one
    (hfrontier : OpenFrontier_Tier3B1_ShellCollisionDecay) :
    HasDyadicShellDecay
        {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} ∧
      HasNatDensityOne
        (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) := by
  rcases hfrontier with ⟨ε, f, Y, hε_nn, hε_tendsto, hfY, hcoll_bd⟩
  let bad : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n}
  let P : ℕ → Prop := fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)
  have hnotP_eq : {n : ℕ | ¬ P n} = bad := by
    ext n; simp [P, bad]
  have hshell_eq : ∀ k : ℕ, dyadicShell {n : ℕ | ¬ P n} k = dyadicShell bad k := by
    intro k
    ext n
    simp [dyadicShell, bad, P]
  have hshell_le : ∀ k : ℕ, dyadicShellDensity {n : ℕ | ¬ P n} k ≤ ε k := by
    intro k
    let S := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    have hS_card : S.card = 2 ^ k := by
      dsimp only [S]
      rw [Nat.card_Ico, pow_succ]
      omega
    have hS_pos : 0 < S.card := by
      rw [hS_card]; exact Nat.pow_pos (by decide)
    have hES : dyadicShell {n : ℕ | ¬ P n} k ⊆ S := by
      intro n hn
      dsimp only [dyadicShell] at hn
      simp only [Finset.mem_filter] at hn
      exact hn.1
    have hfY_k : ∀ x ∈ dyadicShell {n : ℕ | ¬ P n} k, f k x ∈ Y k := by
      intro x hx
      rw [hshell_eq k] at hx
      exact hfY k x hx
    have hcs := (combinatorial_cauchy_schwarz_collision_exceptional_bound
      S (dyadicShell {n : ℕ | ¬ P n} k) (Y k) (f k) hES hfY_k).2 hS_pos
    have hsq_le : (dyadicShellDensity {n : ℕ | ¬ P n} k) ^ 2 ≤ (ε k) ^ 2 := by
      unfold dyadicShellDensity
      have hS_real : (S.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hS_card
      rw [hS_real] at hcs
      exact hcs.trans (hcoll_bd k)
    have hdens_nn : 0 ≤ dyadicShellDensity {n : ℕ | ¬ P n} k := by
      unfold dyadicShellDensity; positivity
    exact (abs_le_of_sq_le_sq' hsq_le (hε_nn k)).2
  have hflat := hasNatDensityOne_of_shell_energy_flattening P ε hε_tendsto hshell_le
  rw [hnotP_eq] at hflat
  exact hflat

/-! ## 6. Unconditional `OpenFrontier_Tier3B1_ShellCollisionDecay` & Terras `HasNatDensityOne` -/

private lemma dyadic_shell_mod_pow2_pair_collisions (k M : ℕ) (hMk : M ≤ k) :
    let S := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    ((S ×ˢ S).filter (fun p => p.1 % 2 ^ M = p.2 % 2 ^ M)).card =
        2 ^ M * (2 ^ (k - M)) ^ 2 ∧
      (((S ×ˢ S).filter (fun p => p.1 % 2 ^ M = p.2 % 2 ^ M)).card : ℝ) / ((2 ^ k : ℝ) ^ 2) =
        (1 : ℝ) / (2 : ℝ) ^ M := by
  intro S
  let F : ℕ → Finset ℕ := fun r => S.filter (fun x => x % 2 ^ M = r)
  have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
  have h2k_eq : 2 ^ k = 2 ^ (k - M) * 2 ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hMk]
  have h2k1_eq : 2 ^ (k + 1) = (2 * 2 ^ (k - M)) * 2 ^ M := by
    rw [pow_succ', h2k_eq]; ring
  have hF_card : ∀ r ∈ Finset.range (2 ^ M), (F r).card = 2 ^ (k - M) := by
    intro r hr
    rw [Finset.mem_range] at hr
    let Q := Finset.Ico (2 ^ (k - M)) (2 * 2 ^ (k - M))
    have hbij : Q.card = (F r).card := by
      refine Finset.card_bij (fun q _ => q * 2 ^ M + r) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_Ico] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
        · calc
            2 ^ k = 2 ^ (k - M) * 2 ^ M := h2k_eq
            _ ≤ q * 2 ^ M := Nat.mul_le_mul_right (2 ^ M) hq.1
            _ ≤ q * 2 ^ M + r := Nat.le_add_right _ r
        · have hq1 : q + 1 ≤ 2 * 2 ^ (k - M) := hq.2
          calc
            q * 2 ^ M + r < q * 2 ^ M + 2 ^ M := Nat.add_lt_add_left hr _
            _ = (q + 1) * 2 ^ M := by ring
            _ ≤ (2 * 2 ^ (k - M)) * 2 ^ M := Nat.mul_le_mul_right (2 ^ M) hq1
            _ = 2 ^ (k + 1) := h2k1_eq.symm
        · rw [Nat.mul_comm q (2 ^ M), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro q₁ _ q₂ _ heq
        have hmul : q₁ * 2 ^ M = q₂ * 2 ^ M := by omega
        exact Nat.eq_of_mul_eq_mul_right h2M_pos hmul
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        refine ⟨x / 2 ^ M, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Nat.le_div_iff_mul_le h2M_pos, ← h2k_eq]
          exact hx.1.1
        · rw [Nat.div_lt_iff_lt_mul h2M_pos, ← h2k1_eq]
          exact hx.1.2
        · calc
            (x / 2 ^ M) * 2 ^ M + r = 2 ^ M * (x / 2 ^ M) + x % 2 ^ M := by rw [mul_comm, hx.2]
            _ = x := Nat.div_add_mod x (2 ^ M)
    rw [← hbij]
    dsimp only [Q]
    rw [Nat.card_Ico, Nat.two_mul, Nat.add_sub_cancel]
  have hpart :
      (S ×ˢ S).filter (fun p => p.1 % 2 ^ M = p.2 % 2 ^ M) =
        (Finset.range (2 ^ M)).biUnion (fun r => F r ×ˢ F r) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range, F]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hmod⟩
      exact ⟨p.1 % 2 ^ M, Nat.mod_lt p.1 h2M_pos, ⟨⟨hp1, rfl⟩, ⟨hp2, hmod.symm⟩⟩⟩
    · rintro ⟨r, _, ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩⟩
      exact ⟨⟨hp1, hp2⟩, h1.trans h2.symm⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (2 ^ M) : Set ℕ) (fun r => F r ×ˢ F r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint (F r₁ ×ˢ F r₁) (F r₂ ×ˢ F r₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter, F] at hp₁ hp₂
    exact hne (hp₁.1.2.symm.trans hp₂.1.2)
  have hcard :
      ((S ×ˢ S).filter (fun p => p.1 % 2 ^ M = p.2 % 2 ^ M)).card =
        2 ^ M * (2 ^ (k - M)) ^ 2 := by
    rw [hpart, Finset.card_biUnion hdisj]
    calc
      ∑ r ∈ Finset.range (2 ^ M), (F r ×ˢ F r).card
          = ∑ r ∈ Finset.range (2 ^ M), (2 ^ (k - M)) ^ 2 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.card_product, hF_card r hr, sq]
      _ = 2 ^ M * (2 ^ (k - M)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) ^ 2 := by positivity
  have h2M_Rpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [div_eq_div_iff h2k_pos.ne' h2M_Rpos.ne']
  have hnat_eq : 2 ^ M * (2 ^ (k - M)) ^ 2 * 2 ^ M = 1 * (2 ^ k) ^ 2 := by
    calc
      2 ^ M * (2 ^ (k - M)) ^ 2 * 2 ^ M = 1 * (2 ^ (k - M) * 2 ^ M) ^ 2 := by ring
      _ = 1 * (2 ^ k) ^ 2 := by rw [← h2k_eq]
  exact_mod_cast hnat_eq

private lemma valley_residues_card_le (M : ℕ) :
    ((Finset.range (2 ^ M)).filter (fun r => terrasVec M r ∈ valleyWords M)).card ≤
      (valleyWords M).card := by
  let Y_M := (Finset.range (2 ^ M)).filter (fun r => terrasVec M r ∈ valleyWords M)
  have hinj : Set.InjOn (terrasVec M) (Y_M : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, Y_M] at hr₁ hr₂
    have hbij := (terras_parity_vector_bijection_mod_pow2 M).2.injective
    have hfin : (⟨r₁, hr₁.1⟩ : Fin (2 ^ M)) = ⟨r₂, hr₂.1⟩ := hbij heq
    exact Fin.mk.inj hfin
  have himg : Y_M.image (terrasVec M) ⊆ valleyWords M := by
    intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter] at hr
    exact hr.2
  calc
    Y_M.card = (Y_M.image (terrasVec M)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (valleyWords M).card := Finset.card_le_card himg

private lemma terras_shell_witness_bounds (k : ℕ) (hk : 8 ≤ k) :
    let bad : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n}
    let M := k - (Nat.log 2 k + 1)
    let f_k : ℕ → ℕ := fun x => x % 2 ^ M
    let Y_k : Finset ℕ := (Finset.range (2 ^ M)).filter (fun r => terrasVec M r ∈ valleyWords M)
    (∀ x ∈ dyadicShell bad k, f_k x ∈ Y_k) ∧
      ((Y_k.card : ℝ) *
          ((((Finset.Ico (2 ^ k) (2 ^ (k + 1)) ×ˢ Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              (fun p => f_k p.1 = f_k p.2)).card : ℝ) / ((2 ^ k : ℝ) ^ 2)) ≤
        ((2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ^ 2) := by
  intro bad M f_k Y_k
  obtain ⟨hM1, hMk, hk2M⟩ := half_k_le_valley_horizon hk
  have hdec := forward_dyadic_valley_cone_exponential_measure_decay M hM1
  constructor
  · intro x hx
    dsimp only [dyadicShell] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq, bad] at hx
    have hk_lt_log : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
    have hMx : M * 2 ^ M ≤ x := by
      have h1 : M * 2 ^ M ≤ k * 2 ^ M := Nat.mul_le_mul_right _ hMk
      have h2 : k * 2 ^ M < 2 ^ (Nat.log 2 k + 1) * 2 ^ M :=
        Nat.mul_lt_mul_of_pos_right hk_lt_log h2M_pos
      have h3 : 2 ^ (Nat.log 2 k + 1) * 2 ^ M = 2 ^ k := by
        rw [← pow_add]
        congr 1
        dsimp [M]
        omega
      omega
    have hnd : IsNonDroppingFor M x := ⟨hx.2.1, fun t _ => hx.2.2 t⟩
    have hval : terrasVec M x ∈ valleyWords M := hdec.2.2 x hnd hMx
    rw [terrasVec_mod_pow2 M x] at hval
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x h2M_pos), hval⟩
  · have hcoll := (dyadic_shell_mod_pow2_pair_collisions k M hMk).2
    have hY_card : (Y_k.card : ℝ) ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
      have h1 : (Y_k.card : ℝ) ≤ ((valleyWords M).card : ℝ) := by
        exact_mod_cast valley_residues_card_le M
      exact h1.trans hdec.2.1
    rw [hcoll]
    have h2M_posR : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hprod :
        (Y_k.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ M) ≤
          (2 : ℝ) ^ (-(1 / 20 : ℝ) * (M : ℝ)) := by
      calc
        (Y_k.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ M)
            ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ M) := by
              exact mul_le_mul_of_nonneg_right hY_card (by positivity)
        _ = (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ)) := by
              rw [one_div, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        _ = (2 : ℝ) ^ (-(1 / 20 : ℝ) * (M : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
    have hexp_le : -(1 / 20 : ℝ) * (M : ℝ) ≤ -(1 / 40 : ℝ) * (k : ℝ) := by
      have hk2M_R : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk2M
      linarith
    have hpow_le : (2 : ℝ) ^ (-(1 / 20 : ℝ) * (M : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 40 : ℝ) * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hsq_eq : ((2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ^ 2 =
        (2 : ℝ) ^ (-(1 / 40 : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hsq_eq]
    exact hprod.trans hpow_le

/-- **Principal Declaration 6 (`unconditional_open_frontier_tier3b1_shell_collision_decay`):**
Proves `OpenFrontier_Tier3B1_ShellCollisionDecay` unconditionally via the computable mod-`2^M`
parity congruence map `f k x = x % 2 ^ (k - (Nat.log 2 k + 1))` (`k ≥ 8`) and the `(12, 7, 19)`
`valleyWords` Chernoff bound from `PostTaoBridge.PeriodFreeValleySparsity`. -/
theorem unconditional_open_frontier_tier3b1_shell_collision_decay :
    OpenFrontier_Tier3B1_ShellCollisionDecay := by
  let M : ℕ → ℕ := fun k => k - (Nat.log 2 k + 1)
  let ε : ℕ → ℝ := fun k => if k < 8 then 1 else (2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))
  let f : ℕ → ℕ → ℕ := fun k x => if k < 8 then 0 else x % 2 ^ (M k)
  let Y : ℕ → Finset ℕ := fun k =>
    if k < 8 then {0} else (Finset.range (2 ^ (M k))).filter (fun r => terrasVec (M k) r ∈ valleyWords (M k))
  refine ⟨ε, f, Y, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [ε]
    split_ifs <;> positivity
  · have hbase_lt : (2 : ℝ) ^ (-(1 / 80 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num) _) hbase_lt
    rw [Metric.tendsto_atTop] at hpow ⊢
    intro r hr
    obtain ⟨N₀, hN₀⟩ := hpow r hr
    refine ⟨max N₀ 8, fun k hk => ?_⟩
    have hk8 : ¬ (k < 8) := by have := le_trans (le_max_right N₀ 8) hk; omega
    have hεk : ε k = ((2 : ℝ) ^ (-(1 / 80 : ℝ))) ^ k := by
      dsimp [ε]
      simp only [hk8, ↓reduceIte]
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
    rw [hεk]
    exact hN₀ k (le_trans (le_max_left N₀ 8) hk)
  · intro k x hx
    by_cases hk : k < 8
    · simp [f, Y, hk]
    · have hk8 : 8 ≤ k := by omega
      dsimp only [f, Y]
      simp only [hk, ↓reduceIte]
      exact (terras_shell_witness_bounds k hk8).1 x hx
  · intro k
    by_cases hk : k < 8
    · let S_k := Finset.Ico (2 ^ k) (2 ^ (k + 1))
      have hS_card : S_k.card = 2 ^ k := by
        dsimp only [S_k]
        rw [Nat.card_Ico, pow_succ]
        omega
      have hsub :
          (S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2) ⊆ S_k ×ˢ S_k :=
        Finset.filter_subset _ _
      have hcard_le :
          ((S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2)).card ≤ (2 ^ k) ^ 2 := by
        calc
          ((S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2)).card
              ≤ (S_k ×ˢ S_k).card := Finset.card_le_card hsub
          _ = S_k.card * S_k.card := Finset.card_product _ _
          _ = (2 ^ k) ^ 2 := by rw [hS_card, sq]
      have hratio_le :
          (((S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2)).card : ℝ) / ((2 ^ k : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hcard_le
      dsimp [Y, ε]
      simp only [hk, ↓reduceIte, Finset.card_singleton, Nat.cast_one, one_mul, one_pow]
      exact hratio_le
    · have hk8 : 8 ≤ k := by omega
      dsimp only [f, Y, ε]
      simp only [hk, ↓reduceIte]
      exact (terras_shell_witness_bounds k hk8).2

/-- **Principal Declaration 7 (`unconditional_terras_stopping_time_nat_density_one`):**
Closes `HasDyadicShellDecay` and `HasNatDensityOne` unconditionally for Terras's stopping-time
predicate `∃ t, collatzShortcut^[t] n < n`, together with quantitative `O(2^{-k/80})` dyadic-shell
decay (`k ≥ 8`) and `O((log N)^{1/20} / N^{1/20})` global natural-density decay (`N ≥ 2`). -/
theorem unconditional_terras_stopping_time_nat_density_one :
    OpenFrontier_Tier3B1_ShellCollisionDecay ∧
    HasDyadicShellDecay
      {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} ∧
    HasNatDensityOne
      (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
    (∀ k : ℕ, 8 ≤ k →
      dyadicShellDensity
        {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} k ≤
          (2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ∧
    (∀ N : ℕ, 2 ≤ N →
      natDensity
        {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} N ≤
          15 * (Real.log (N : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) /
            (N : ℝ) ^ (1 / 20 : ℝ)) := by
  have hfront := unconditional_open_frontier_tier3b1_shell_collision_decay
  have hbridge := tier3b1_multiscale_coalescence_implies_collatz_nat_density_one hfront
  refine ⟨hfront, hbridge.1, hbridge.2, ?_, ?_⟩
  · intro k hk
    let bad : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n}
    let M := k - (Nat.log 2 k + 1)
    let f_k : ℕ → ℕ := fun x => x % 2 ^ M
    let Y_k : Finset ℕ := (Finset.range (2 ^ M)).filter (fun r => terrasVec M r ∈ valleyWords M)
    let S := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    have hS_card : S.card = 2 ^ k := by
      dsimp only [S]
      rw [Nat.card_Ico, pow_succ]
      omega
    have hS_pos : 0 < S.card := by
      rw [hS_card]; exact Nat.pow_pos (by decide)
    have hES : dyadicShell bad k ⊆ S := by
      intro x hx
      dsimp only [dyadicShell] at hx
      simp only [Finset.mem_filter] at hx
      exact hx.1
    have hwit := terras_shell_witness_bounds k hk
    have hcs := (combinatorial_cauchy_schwarz_collision_exceptional_bound
      S (dyadicShell bad k) Y_k f_k hES hwit.1).2 hS_pos
    have hsq_le : (dyadicShellDensity bad k) ^ 2 ≤ ((2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ^ 2 := by
      unfold dyadicShellDensity
      have hS_real : (S.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hS_card
      rw [hS_real] at hcs
      exact hcs.trans hwit.2
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  · intro N hN
    let bad : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n}
    have hcount_eq : natCount bad N = (nonDroppingSeedsIn N).card := by
      unfold natCount nonDroppingSeedsIn
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Set.mem_ofPred_eq, bad]
      exact ⟨fun ⟨⟨hx1, hx2⟩, _, hP⟩ => ⟨⟨hx1, Nat.lt_succ_iff.mp hx2⟩, hP⟩,
        fun ⟨⟨hx1, hx2⟩, hP⟩ => ⟨⟨hx1, Nat.lt_succ_of_le hx2⟩, hx1, hP⟩⟩
    have hglob := unconditional_period_free_cycle_minimum_sublinear_sparsity.2.1 N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1_20_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hN_split : (N : ℝ) = (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    unfold natDensity
    rw [hcount_eq, div_le_div_iff₀ hN_pos hN1_20_pos]
    calc
      ((nonDroppingSeedsIn N).card : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)
          ≤ (15 * (Real.log (N : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (19 / 20 : ℝ)) *
              (N : ℝ) ^ (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_right hglob hN1_20_pos.le
      _ = 15 * (Real.log (N : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) *
            ((N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) := by ring
      _ = 15 * (Real.log (N : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (N : ℝ) := by
            rw [← hN_split]

end PostTaoBridge.SyracusePreExhaustionCoalescence

/- APAF Bioinformatics | SyracusePreExhaustionCoalescence.lean | Approved | 2026-12-06 -/
