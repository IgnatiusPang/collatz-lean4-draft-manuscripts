/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.TwoLogPadeBeukersSharp
import PostTaoBridge.PeriodFreeValleyConeBase
import PostTaoBridge.ThreeAdicClimbingCantorPinch

/-!
# Period-Free Forward `2`-Adic Valley Cone Sparsity (`Track 6A`, Pruned `v1.6.0`)

Formalises the pruned unconditional Track 6A core across three machine-checked declarations
(`valleyWords`, `IsNonDroppingFor`, `nonDroppingSeedsIn`, and
`forward_dyadic_valley_cone_exponential_measure_decay` live in
`PostTaoBridge.PeriodFreeValleyConeBase`, re-exported directly into
`namespace PostTaoBridge.PeriodFreeValleySparsity`):
1. **`forward_dyadic_valley_cone_exponential_measure_decay`** (re-exported from `PeriodFreeValleyConeBase`):
   Defines `valleyWords M` (`2^M < 3^A`) and `IsNonDroppingFor M x`, proves the exact Chernoff
   bound `((valleyWords M).card : ℝ) ≤ 2^((19 / 20 : ℝ) * M)` for all `M ≥ 1`, and proves every
   non-dropping integer `x ≥ M * 2^M` projects into `valleyWords M` via `terrasVec M x`.
2. **`unconditional_period_free_cycle_minimum_sublinear_sparsity`:**
   Proves unconditionally across ALL cycle periods `S ≥ 1` simultaneously that non-dropping seeds
   (including every `collatzShortcut` cycle minimum) in `[1, X]` satisfy the sublinear power-saving
   bound `15 * (log₂ X + 2)^(1 / 20) * X^(19 / 20)`.
3. **`unconditional_valley_seed_compression_on_subquadratic_and_beukers_windows`:**
   Combines Declaration 2 with `collatz_cycle_kappa13_and_parametric_min_cap` (`κ = 13`) to
   compress cycle minima to `O((log S)^(1/20) * S^(133/10))` (`S^{13.30}`) on `[1, (C₁₃ / 3) S^14]`
   and to `O((log S)^(1/20) * S^(19/10))` (`S^{1.90} = o(S^2)`) on non-convergent `[1, (2/5) S^2]`.
-/

namespace PostTaoBridge.PeriodFreeValleySparsity

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.SyracuseShellFoundations

/-! ## 3. Period-Free Dyadic-Shell Tiling & Global `O(X^{0.95})` Sparsity -/

private lemma div_and_terrasVec_inj (M x y : ℕ)
    (hdiv : x / 2 ^ M = y / 2 ^ M) (hter : terrasVec M x = terrasVec M y) : x = y := by
  have hmod_vec : terrasVec M (x % 2 ^ M) = terrasVec M (y % 2 ^ M) := by
    rw [← terrasVec_mod_pow2 M x, ← terrasVec_mod_pow2 M y, hter]
  have hbij := (terras_parity_vector_bijection_mod_pow2 M).2.injective
  have hx_lt : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (pow_pos (by decide) M)
  have hy_lt : y % 2 ^ M < 2 ^ M := Nat.mod_lt y (pow_pos (by decide) M)
  have hfin : (⟨x % 2 ^ M, hx_lt⟩ : Fin (2 ^ M)) = ⟨y % 2 ^ M, hy_lt⟩ := hbij hmod_vec
  have hmod : x % 2 ^ M = y % 2 ^ M := Fin.mk.inj hfin
  rw [← Nat.div_add_mod x (2 ^ M), ← Nat.div_add_mod y (2 ^ M), hdiv, hmod]

private lemma lt_two_pow_sub_one_of_three_le : ∀ k : ℕ, 3 ≤ k → k < 2 ^ (k - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := lt_two_pow_sub_one_of_three_le (k + 3) (by omega)
    have hrew : (k + 4) - 1 = (k + 3 - 1) + 1 := by omega
    rw [hrew, pow_succ']
    omega

private lemma dyadic_shell_nonDrop_bound (k : ℕ) (hk : 3 ≤ k) :
    let M := k - (Nat.log 2 k + 1)
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card ≤
      2 ^ (k - M) * (valleyWords M).card ∧
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card : ℝ) ≤
      (2 * (k : ℝ)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
  intro M
  have hlt_km1 : k < 2 ^ (k - 1) := lt_two_pow_sub_one_of_three_le k hk
  have hlog_lt : Nat.log 2 k < k - 1 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt_km1
  have hM_ge : 1 ≤ M := by dsimp [M]; omega
  have hMk : M ≤ k := Nat.sub_le k _
  have hcone := forward_dyadic_valley_cone_exponential_measure_decay M hM_ge
  let φ : ℕ → ℕ × (Fin M → Bool) := fun x => (x / 2 ^ M, terrasVec M x)
  let S_k := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)
  let T_k := Finset.Ico (2 ^ (k - M)) (2 * 2 ^ (k - M)) ×ˢ valleyWords M
  have hcard_nat : S_k.card ≤ 2 ^ (k - M) * (valleyWords M).card := by
    have hinj : Set.InjOn φ (S_k : Set ℕ) := by
      intro x _ y _ hxy
      have h1 : x / 2 ^ M = y / 2 ^ M := (Prod.ext_iff.mp hxy).1
      have h2 : terrasVec M x = terrasVec M y := (Prod.ext_iff.mp hxy).2
      exact div_and_terrasVec_inj M x y h1 h2
    have hsub : S_k.image φ ⊆ T_k := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_product, Finset.mem_Ico]
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have h2k_eq : 2 ^ k = 2 ^ (k - M) * 2 ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hMk]
      have h2k1_eq : 2 ^ (k + 1) = (2 * 2 ^ (k - M)) * 2 ^ M := by
        rw [pow_succ', h2k_eq]; ring
      have hdiv_lo : 2 ^ (k - M) ≤ x / 2 ^ M := by
        rw [Nat.le_div_iff_mul_le h2M_pos, ← h2k_eq]
        exact hx.1.1
      have hdiv_hi : x / 2 ^ M < 2 * 2 ^ (k - M) := by
        rw [Nat.div_lt_iff_lt_mul h2M_pos, ← h2k1_eq]
        exact hx.1.2
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow k 2 (by decide)) hx.1.1
      have hk_lt_log : k < 2 ^ (Nat.log 2 k + 1) :=
        Nat.lt_pow_succ_log_self (by decide) k
      have hM_x : M * 2 ^ M ≤ x := by
        have h1 : M * 2 ^ M ≤ k * 2 ^ M := Nat.mul_le_mul_right _ hMk
        have h2 : k * 2 ^ M < 2 ^ (Nat.log 2 k + 1) * 2 ^ M :=
          Nat.mul_lt_mul_of_pos_right hk_lt_log h2M_pos
        have h3 : 2 ^ (Nat.log 2 k + 1) * 2 ^ M = 2 ^ k := by
          rw [← pow_add, show Nat.log 2 k + 1 + M = k by dsimp [M]; omega]
        omega
      have hval : terrasVec M x ∈ valleyWords M :=
        hcone.2.2 x ⟨hx1, fun t _ => hx.2 t⟩ hM_x
      exact ⟨⟨hdiv_lo, hdiv_hi⟩, hval⟩
    have hT_card : T_k.card = 2 ^ (k - M) * (valleyWords M).card := by
      rw [Finset.card_product, Nat.card_Ico]
      congr 1
      omega
    calc S_k.card
        = (S_k.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T_k.card := Finset.card_le_card hsub
      _ = 2 ^ (k - M) * (valleyWords M).card := hT_card
  refine ⟨hcard_nat, ?_⟩
  have hvalR := hcone.2.1
  have hkM : k - M = Nat.log 2 k + 1 := by dsimp [M]; omega
  have hcast : (S_k.card : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
    calc (S_k.card : ℝ)
        ≤ ((2 ^ (k - M) * (valleyWords M).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (2 : ℝ) ^ (k - M) * ((valleyWords M).card : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
          rw [hkM]
          exact mul_le_mul_of_nonneg_left hvalR (by positivity)
  have h2pow_eq :
      (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) =
        (2 : ℝ) ^ ((1 / 20 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 k + 1), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    have hMR : (M : ℝ) = (k : ℝ) - ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      have : Nat.log 2 k + 1 ≤ k := by omega
      have hcast_eq : ((k - (Nat.log 2 k + 1) : ℕ) : ℝ) = (k : ℝ) - ((Nat.log 2 k + 1 : ℕ) : ℝ) :=
        Nat.cast_sub this
      exact hcast_eq
    rw [hMR]
    ring
  have hlog_le : (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) ≤ 2 * (k : ℝ) := by
    have hk_pos : 0 < k := by omega
    have hnat : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hnat2 : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by rw [pow_succ']; omega
    exact_mod_cast hnat2
  have hrpow_log :
      (2 : ℝ) ^ ((1 / 20 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) ≤ (2 * (k : ℝ)) ^ (1 / 20 : ℝ) := by
    have h1 : (2 : ℝ) ^ ((1 / 20 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) =
        ((2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ)) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 k + 1), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hlog_le (by norm_num)
  rw [h2pow_eq] at hcast
  exact hcast.trans (mul_le_mul_of_nonneg_right hrpow_log (by positivity))

private lemma r_19_20_ge_three_halves :
    (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (19 / 20 : ℝ) := by
  have hnat : 3 ^ 20 ≤ 2 ^ 19 * 2 ^ 20 := by norm_num
  have hpow : ((3 / 2 : ℝ)) ^ (20 : ℕ) ≤ ((2 : ℝ) ^ (19 / 20 : ℝ)) ^ (20 : ℕ) := by
    have hr : ((2 : ℝ) ^ (19 / 20 : ℝ)) ^ (20 : ℕ) = (2 : ℝ) ^ (19 : ℕ) := by
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hr, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 20 ≠ 0)).mp hpow

private lemma periodic_min_stays_nonDropping {S x₀ : ℕ} (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀)
    (hmin : ∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) :
    ∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀ := by
  have hmul : ∀ q r : ℕ, Nat.iterate collatzShortcut (q * S + r) x₀ =
      Nat.iterate collatzShortcut r x₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show (q + 1) * S + r = (q * S + r) + S by ring, Function.iterate_add_apply, hper, ih]
  intro t
  have hdiv : (t / S) * S + t % S = t := by rw [mul_comm]; exact Nat.div_add_mod t S
  rw [← hdiv, hmul]
  exact hmin (t % S) (Nat.mod_lt t hS)

private lemma nonDroppingSeedsIn_global_bound (X : ℕ) (hX : 2 ≤ X) :
    ((nonDroppingSeedsIn X).card : ℝ) ≤
      15 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
  set L : ℕ := Nat.log 2 X + 1
  have hL_ge2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    omega
  have hX_lt : X < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) X
  have h2pow_le_2X : (2 : ℝ) ^ L ≤ 2 * (X : ℝ) := by
    have : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ L ≤ 2 * X := by dsimp [L]; rw [pow_succ']; omega
    exact_mod_cast this
  have hLR_le : (L : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 + 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2L1 : (2 : ℝ) ^ (L - 1) ≤ (X : ℝ) := by
      have : L - 1 = Nat.log 2 X := by omega
      rw [this]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : Real.log ((2 : ℝ) ^ (L - 1)) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) h2L1
    rw [Real.log_pow] at hlog_pow
    have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      exact hlog_pow
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := Nat.cast_sub (by omega)
    linarith
  let P : ℕ → Prop := fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x
  have hsub : nonDroppingSeedsIn X ⊆
      ((Finset.Ico 1 8).filter P) ∪
        ((Finset.Ico 3 L).biUnion fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P) := by
    intro x hx
    rw [nonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion]
    by_cases hx8 : x < 8
    · left
      exact ⟨⟨hx.1.1, hx8⟩, hx.2⟩
    · right
      set k := Nat.log 2 x
      have hk3 : 3 ≤ k := by
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have hkx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) x
      have h2k_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hkL : k < L := by
        by_contra hge
        have hLk : L ≤ k := by omega
        have h2L : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hLk
        omega
      refine ⟨k, Finset.mem_Ico.mpr ⟨hk3, hkL⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2k_le, hkx_lt⟩, hx.2⟩⟩
  have hcard_le :
      ((nonDroppingSeedsIn X).card : ℝ) ≤
        (((Finset.Ico 1 8).filter P).card : ℝ) +
          ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ) := by
    have h1 : (nonDroppingSeedsIn X).card ≤
        ((Finset.Ico 1 8).filter P).card +
          ((Finset.Ico 3 L).biUnion fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 :
        ((Finset.Ico 3 L).biUnion fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card ≤
          ∑ k ∈ Finset.Ico 3 L, ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card :=
      Finset.card_biUnion_le
    exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
  have hsmall : (((Finset.Ico 1 8).filter P).card : ℝ) ≤ 7 := by
    have : ((Finset.Ico 1 8).filter P).card ≤ 7 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast this
  set r : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ)
  have hr_ge : (3 / 2 : ℝ) ≤ r := r_19_20_ge_three_halves
  have hsum_shells :
      ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ) ≤
        (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.range L, r ^ k := by
    calc ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ)
        ≤ ∑ k ∈ Finset.Ico 3 L, (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * r ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk_bd := (dyadic_shell_nonDrop_bound k hk.1).2
          have hkL : (2 * (k : ℝ)) ^ (1 / 20 : ℝ) ≤ (2 * (L : ℝ)) ^ (1 / 20 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk.2.le
            linarith
          have hrk : (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) = r ^ k := by
            dsimp [r]
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
          rw [hrk] at hk_bd
          exact hk_bd.trans (mul_le_mul_of_nonneg_right hkL (by positivity))
      _ = (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.Ico 3 L, r ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.range L, r ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ => by positivity
  have hgeom : ∑ k ∈ Finset.range L, r ^ k ≤ 2 * r ^ L := by
    have hgs := geom_sum_mul r L
    have hpos : 0 < r - 1 := by linarith
    have hsum_eq : ∑ k ∈ Finset.range L, r ^ k = (r ^ L - 1) / (r - 1) := by
      rw [eq_div_iff hpos.ne']
      exact hgs
    rw [hsum_eq, div_le_iff₀ hpos]
    have hrL_nn : 0 ≤ r ^ L := by positivity
    nlinarith
  have hrL_bd : r ^ L ≤ 2 * (X : ℝ) ^ (19 / 20 : ℝ) := by
    have hrL_eq : r ^ L = ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast _ L, ← Real.rpow_natCast (2 : ℝ) L,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hrL_eq]
    have h1 : ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ) ≤ (2 * (X : ℝ)) ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2pow_le_2X (by norm_num)
    have h2 : (2 * (X : ℝ)) ^ (19 / 20 : ℝ) = (2 : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
    have h2r_le2 : (2 : ℝ) ^ (19 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2r_le2
    calc ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ)
        ≤ (2 : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith
      _ ≤ 2 * (X : ℝ) ^ (19 / 20 : ℝ) := mul_le_mul_of_nonneg_right h2r_le2 (by positivity)
  have h2L_bd : (2 * (L : ℝ)) ^ (1 / 20 : ℝ) ≤ 2 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg L)]
    have h2_20 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 20 : ℝ) ≤ 1)
    have hL_20 : (L : ℝ) ^ (1 / 20 : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg L) hLR_le (by norm_num)
    exact mul_le_mul h2_20 hL_20 (by positivity) (by norm_num)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    exact Real.one_le_rpow this (by norm_num)
  have hlog_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) := by
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 1 ≤ Real.log (X : ℝ) / Real.log 2 + 2 := by
      have : 0 ≤ Real.log (X : ℝ) / Real.log 2 := div_nonneg hlogX_nn hlog2.le
      linarith
    exact Real.one_le_rpow hbase (by norm_num)
  have h7_le : (7 : ℝ) ≤ 7 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
    nlinarith [mul_le_mul hlog_ge1 hX_ge1 (by norm_num) (by positivity)]
  have hshell_final :
      ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ) ≤
        8 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
    calc ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ)
        ≤ (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * (2 * r ^ L) :=
          hsum_shells.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ ≤ (2 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ)) * (2 * (2 * (X : ℝ) ^ (19 / 20 : ℝ))) := by
          refine mul_le_mul h2L_bd ?_ (by positivity) (by positivity)
          linarith
      _ = 8 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by ring
  linarith

/-- **Principal Declaration 2 (`unconditional_period_free_cycle_minimum_sublinear_sparsity`):**
Proves unconditionally across ALL cycle periods `S ≥ 1` simultaneously:
1. Every dyadic shell `[2^k, 2^(k+1))` (`k ≥ 3`) contains at most `2^(k - M) * (valleyWords M).card`
   (`≤ (2k)^(1/20) * 2^((19/20) k)`) non-dropping seeds;
2. Globally for every `X ≥ 2`, non-dropping seeds in `[1, X]` obey
   `≤ 15 * (log₂ X + 2)^(1/20) * X^(19/20)`;
3. Every `collatzShortcut` cycle minimum `x₀ ≤ X` of any period `S ≥ 1` belongs to `nonDroppingSeedsIn X`. -/
theorem unconditional_period_free_cycle_minimum_sublinear_sparsity :
    (∀ k : ℕ, 3 ≤ k →
      let M := k - (Nat.log 2 k + 1)
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card ≤
        2 ^ (k - M) * (valleyWords M).card ∧
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card : ℝ) ≤
        (2 * (k : ℝ)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ))) ∧
    (∀ X : ℕ, 2 ≤ X →
      ((nonDroppingSeedsIn X).card : ℝ) ≤
        15 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ)) ∧
    (∀ S x₀ X : ℕ, 1 ≤ S → 1 ≤ x₀ → x₀ ≤ X →
      Nat.iterate collatzShortcut S x₀ = x₀ →
      (∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
      x₀ ∈ nonDroppingSeedsIn X) := by
  refine ⟨dyadic_shell_nonDrop_bound, nonDroppingSeedsIn_global_bound, ?_⟩
  intro S x₀ X hS hx₀ hxX hper hmin
  rw [nonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hx₀, hxX⟩, periodic_min_stays_nonDropping hS hper hmin⟩

/-! ## 4. Compression on Beukers `κ = 13` (`O(S^{13.30})`) & Subquadratic (`O(S^{1.90})`) Windows -/

private lemma shortcut_periodic_min_hasCollatzCycleWith (S x₀ : ℕ) (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀)
    (hmin : ∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) :
    HasCollatzCycleWith x₀ (wordOnes (shortcutItinerary S x₀)) S := by
  have hall_min := periodic_min_stays_nonDropping hS hper hmin
  have hm : 1 ≤ wordOnes (shortcutItinerary S x₀) := by
    by_contra hm0
    have hmz : wordOnes (shortcutItinerary S x₀) = 0 := by omega
    have hbohm : bohmShortNum (shortcutItinerary S x₀) = 0 := by
      have hgen : ∀ w : List Bool, wordOnes w = 0 → bohmShortNum w = 0 := by
        intro w hw
        induction w with
        | nil => rfl
        | cons b tl ih =>
          rw [wordOnes_cons] at hw
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hw
            simp [bohmShortNum, ih hw]
          · simp at hw
      exact hgen _ hmz
    have haff := collatz_orbit_affine_eq S x₀
    rw [hper, hmz, hbohm, pow_zero, one_mul, add_zero] at haff
    have h2 : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    nlinarith
  let y : ℕ → ℕ := fun t => Nat.iterate collatzShortcut t x₀
  let oddIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 1)
  let evenIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 0)
  have hcard_odd : oddIdx.card = wordOnes (shortcutItinerary S x₀) := by
    have hgen : ∀ T z, ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1)).card =
        wordOnes (shortcutItinerary T z) := by
      intro T
      induction T with
      | zero => intro z; simp [shortcutItinerary, wordOnes]
      | succ T ih =>
        intro z
        rw [shortcutItinerary, wordOnes_cons]
        have hpart : (Finset.range (T + 1)).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1) =
            (if z % 2 = 1 then {0} else ∅) ∪
              ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j (collatzShortcut z) % 2 = 1)).map
                ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext j
          cases j with
          | zero => by_cases hz : z % 2 = 1 <;> simp [hz]
          | succ k => by_cases hz : z % 2 = 1 <;> simp [hz, Function.iterate_succ_apply]
        rw [hpart, Finset.card_union_of_disjoint]
        · rw [Finset.card_map, ih (collatzShortcut z)]
          by_cases hz : z % 2 = 1 <;> simp [hz]
        · by_cases hz : z % 2 = 1 <;> simp [hz, Finset.disjoint_left]
    exact hgen S x₀
  have hpart_oe : oddIdx ∪ evenIdx = Finset.range S := by
    ext j
    simp only [oddIdx, evenIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hdisj : Disjoint oddIdx evenIdx := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [oddIdx, evenIdx, Finset.mem_filter] at h1 h2
    omega
  have hprod_shift : ∏ j ∈ Finset.range S, y (j + 1) = ∏ j ∈ Finset.range S, y j := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hS
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have hyK1 : y (K + 1) = y 0 := by simpa [y] using hper
    rw [hyK1, mul_comm]
  have hprod_two : ∏ j ∈ Finset.range S, (2 * y (j + 1)) = 2 ^ S * ∏ j ∈ Finset.range S, y j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod_shift]
  have hprod_step : ∏ j ∈ Finset.range S, (2 * y (j + 1)) =
      (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j := by
    rw [← hpart_oe, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
      rw [hy1]
      unfold collatzShortcut
      simp only [show ¬ (y j % 2 = 0) by omega, ↓reduceIte]
      omega
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
      rw [hy1]
      unfold collatzShortcut
      simp only [hj.2, ↓reduceIte]
      omega
  have hprod_rhs : 2 ^ S * ∏ j ∈ Finset.range S, y j =
      (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
    rw [← hpart_oe, Finset.prod_union hdisj]
    ring
  have heven_pos : 0 < ∏ j ∈ evenIdx, y j :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hx₀ (hall_min j)
  have hodd_prod : ∏ j ∈ oddIdx, (3 * y j + 1) = 2 ^ S * ∏ j ∈ oddIdx, y j := by
    have hmul : (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j =
        (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
      rw [← hprod_step, hprod_two, hprod_rhs]
    exact Nat.mul_right_cancel heven_pos hmul
  let e : Fin (wordOnes (shortcutItinerary S x₀)) ≃o oddIdx :=
    oddIdx.orderIsoOfFin hcard_odd
  let x : Fin (wordOnes (shortcutItinerary S x₀)) → ℕ := fun i => y (e i).1
  refine ⟨hx₀, hm, hS, x, fun i => hall_min (e i).1, ?_⟩
  have hperm_lhs : ∏ i : Fin (wordOnes (shortcutItinerary S x₀)), (3 * x i + 1) =
      ∏ j ∈ oddIdx, (3 * y j + 1) := by
    rw [← Finset.prod_coe_sort oddIdx]
    exact Fintype.prod_equiv e (fun i => 3 * x i + 1) (fun j : oddIdx => 3 * y j.1 + 1) fun _ => rfl
  have hperm_rhs : ∏ i : Fin (wordOnes (shortcutItinerary S x₀)), x i =
      ∏ j ∈ oddIdx, y j := by
    rw [← Finset.prod_coe_sort oddIdx]
    exact Fintype.prod_equiv e (fun i => x i) (fun j : oddIdx => y j.1) fun _ => rfl
  rw [hperm_lhs, hperm_rhs, hodd_prod]

/-- **Principal Declaration 3 (`unconditional_valley_seed_compression_on_subquadratic_and_beukers_windows`):**
Unifies Declaration 2 with `collatz_cycle_kappa13_and_parametric_min_cap` (`κ = 13`):
1. Every `collatzShortcut` cycle minimum `(S, x₀)` obeys `x₀ ≤ (C₁₃ / 3) * S^14` and lies inside
   `nonDroppingSeedsIn ⌊(C₁₃ / 3) * S^14⌋`;
2. On the Beukers `κ = 13` box `[1, ⌊(C₁₃ / 3) * S^14⌋]` (`S ≥ 2`), candidate cycle minima obey
   the sublinear exponent `(14 * 19/20) = 133/10` (`S^{13.30}`);
3. On any subquadratic box `[1, ⌊(2 / 5) * S^2⌋]` (`S ≥ 3`), candidate cycle minima obey
   the strictly subquadratic bound `15 * (log₂((2/5) S^2) + 2)^(1/20) * ((2/5) S^2)^(19/20)` (`O(S^{1.90} log^{1/20} S) = o(S^2)`). -/
theorem unconditional_valley_seed_compression_on_subquadratic_and_beukers_windows :
    (∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      (∀ S x₀ : ℕ, 1 ≤ S → 1 ≤ x₀ →
        Nat.iterate collatzShortcut S x₀ = x₀ →
        (∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
        (x₀ : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ) ∧
        x₀ ∈ nonDroppingSeedsIn (Nat.floor ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)))) ∧
      (∀ S : ℕ, 2 ≤ S → 2 ≤ Nat.floor ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) →
        ((nonDroppingSeedsIn (Nat.floor ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)))).card : ℝ) ≤
          15 * (Real.log ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) / Real.log 2 + 2) ^ (1 / 20 : ℝ) *
            ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) ^ (19 / 20 : ℝ))) ∧
    (∀ S : ℕ, 3 ≤ S →
      ((nonDroppingSeedsIn (Nat.floor ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)))).card : ℝ) ≤
        15 * (Real.log ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)) / Real.log 2 + 2) ^ (1 / 20 : ℝ) *
          ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)) ^ (19 / 20 : ℝ)) := by
  obtain ⟨C₁₃, hC13_pos, hcap13⟩ := collatz_cycle_kappa13_and_parametric_min_cap.2
  have hbox_bound : ∀ X_real : ℝ, 2 ≤ Nat.floor X_real → 0 ≤ X_real →
      ((nonDroppingSeedsIn (Nat.floor X_real)).card : ℝ) ≤
        15 * (Real.log X_real / Real.log 2 + 2) ^ (1 / 20 : ℝ) * X_real ^ (19 / 20 : ℝ) := by
    intro X_real hfl hXnn
    have h1 := nonDroppingSeedsIn_global_bound (Nat.floor X_real) hfl
    have hfl_le : ((Nat.floor X_real : ℕ) : ℝ) ≤ X_real := Nat.floor_le hXnn
    have hfl_pos : (0 : ℝ) < (Nat.floor X_real : ℝ) := by
      exact_mod_cast (by omega : 0 < Nat.floor X_real)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((Nat.floor X_real : ℕ) : ℝ) / Real.log 2 + 2 ≤
        Real.log X_real / Real.log 2 + 2 := by
      have := Real.log_le_log hfl_pos hfl_le
      nlinarith [div_le_div_of_nonneg_right this hlog2.le]
    have hr1 :
        (Real.log ((Nat.floor X_real : ℕ) : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) ≤
          (Real.log X_real / Real.log 2 + 2) ^ (1 / 20 : ℝ) := by
      refine Real.rpow_le_rpow ?_ hlog_le (by norm_num)
      have hlogfl : 0 ≤ Real.log ((Nat.floor X_real : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.floor X_real))
      have : 0 ≤ Real.log ((Nat.floor X_real : ℕ) : ℝ) / Real.log 2 := div_nonneg hlogfl hlog2.le
      linarith
    have hr2 : ((Nat.floor X_real : ℕ) : ℝ) ^ (19 / 20 : ℝ) ≤ X_real ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow hfl_pos.le hfl_le (by norm_num)
    have hprod := mul_le_mul hr1 hr2 (Real.rpow_nonneg hfl_pos.le _)
      (Real.rpow_nonneg (by
        have hlogfl : 0 ≤ Real.log ((Nat.floor X_real : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.floor X_real))
        have h1 : 0 ≤ Real.log X_real / Real.log 2 :=
          div_nonneg (le_trans hlogfl (Real.log_le_log hfl_pos hfl_le)) hlog2.le
        linarith) _)
    linarith
  refine ⟨⟨C₁₃, hC13_pos, ?_, ?_⟩, ?_⟩
  · intro S x₀ hS hx₀ hper hmin
    have hcyc := shortcut_periodic_min_hasCollatzCycleWith S x₀ hx₀ hS hper hmin
    have hbd := (hcap13 x₀ (wordOnes (shortcutItinerary S x₀)) S hcyc).2
    refine ⟨hbd, ?_⟩
    rw [nonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hx₀, Nat.le_floor hbd⟩, periodic_min_stays_nonDropping hS hper hmin⟩
  · intro S _ hfl
    exact hbox_bound _ hfl
      (mul_nonneg (div_nonneg hC13_pos.le (by norm_num)) (Real.rpow_nonneg (Nat.cast_nonneg S) _))
  · intro S hS3
    have hge_two : (2 : ℝ) ≤ (2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ) := by
      have hS_R : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS3
      have hsq : (9 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
      have hrp : (S : ℝ) ^ (2 : ℝ) = (S : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hrp]
      nlinarith
    have hfl2 : 2 ≤ Nat.floor ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)) :=
      Nat.le_floor hge_two
    exact hbox_bound _ hfl2 (by linarith)

end PostTaoBridge.PeriodFreeValleySparsity

/- APAF Bioinformatics | PeriodFreeValleySparsity.lean | Approved | 2026-12-26 -/
