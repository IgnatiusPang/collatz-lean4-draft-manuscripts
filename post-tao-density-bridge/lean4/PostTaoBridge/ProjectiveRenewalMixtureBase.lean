/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyracuseFixedSliceAdditiveWindowCore
import PostTaoBridge.ProjectiveTopTritPairGainBase
import PostTaoBridge.Tao2022InterfaceBridge

/-!
# Track A6 (Module 3B-i): Projective Renewal Mixture & Block-Scale Contraction

Builds the stationary renewal machinery and proves the unconditional block-scale
top-trit entropy deficit contraction for `stationarySyracuseMeasure`:

1. `topTritDeficit_pushLaw_affine_unit` and `topTritDeficit_mul_three_pow_sub`:
   exact invariance of `topTritDeficit` under invertible `3`-adic affine maps `z ↦ u * z + a`
   and level-lowering reduction under `z ↦ 3^m * z`.
2. `stationarySyracuseMeasure_iter_fixed` and `topTritDeficit_stationary_antitone`:
   1-step invariance under `syracuseRenewalOp` and antitonicity `s ↦ topTritDeficit s π_{s+1}`.
3. `stationarySyracuse_block_scale_contraction`:
   combining `negBin_central_right_band_mass_ge_quarter` and
   `syracuse_fixed_slice_additive_pair_depth` (`#215`) via pigeonhole over `Ico (11*t) (20*t)`
   and convexity of `topTritDeficit` gives
   `topTritDeficit (20 * t) π_{20*t+1} ≤ (1 - 1 / 80000) * topTritDeficit t π_{t+1}` for `660 ≤ t`.
-/

namespace PostTaoBridge.ProjectiveRenewalMixtureBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.Tao2022InterfaceBridge
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.SyracuseFixedSliceCombinatoricsBase
open PostTaoBridge.SyracuseFixedSliceAdditiveWindowCore
open PostTaoBridge.ProjectiveTopTritBase
open PostTaoBridge.ProjectiveTopTritPairGainBase

noncomputable section

/-! ## 1. Affine Unit Invariance & Convexity of `topTritDeficit` -/

lemma halfMod3Pow_isUnit (N : ℕ) : IsUnit (halfMod3Pow N) :=
  ⟨⟨halfMod3Pow N, 2, by rw [mul_comm]; exact two_mul_halfMod3Pow N, two_mul_halfMod3Pow N⟩, rfl⟩

private lemma pushLaw_affine_unit_eq (s : ℕ) (ρ : ZMod (3 ^ (s + 1)) → ℝ)
    (u a : ZMod (3 ^ (s + 1))) (hu : IsUnit u) :
    pushLaw ρ (fun z => u * z + a) =
      fun x => ρ (((hu.unit⁻¹ : (ZMod (3 ^ (s + 1)))ˣ) : ZMod (3 ^ (s + 1))) * x +
        (-(((hu.unit⁻¹ : (ZMod (3 ^ (s + 1)))ˣ) : ZMod (3 ^ (s + 1))) * a))) := by
  have := base_neZero_three_pow (s + 1)
  let u' : (ZMod (3 ^ (s + 1)))ˣ := hu.unit
  have hu'_eq : (u' : ZMod (3 ^ (s + 1))) = u := rfl
  ext x
  unfold pushLaw
  let z₀ : ZMod (3 ^ (s + 1)) := (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * x +
    (-((↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * a))
  refine (Finset.sum_eq_single z₀ (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ z₀) h)).trans ?_
  · have hne : u * z + a ≠ x := by
      intro heq
      apply hz
      have h1 : (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * (u * z + a) =
          (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * x := congrArg _ heq
      have hmul : (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * u = 1 := by
        rw [← hu'_eq]; exact_mod_cast u'.inv_mul
      dsimp [z₀]
      calc z = 1 * z + (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * a + (-((↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * a)) := by ring
        _ = (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * (u * z + a) +
              (-((↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * a)) := by rw [← hmul]; ring
        _ = (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * x + (-((↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * a)) := by rw [h1]
    simp only [hne, ↓reduceIte]
  · have hmul : u * (↑(u'⁻¹) : ZMod (3 ^ (s + 1))) = 1 := by
      rw [← hu'_eq]; exact_mod_cast u'.mul_inv
    have hsat : u * z₀ + a = x := by
      dsimp [z₀]
      calc u * ((↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * x +
              (-((↑(u'⁻¹) : ZMod (3 ^ (s + 1))) * a))) + a
          = (u * (↑(u'⁻¹) : ZMod (3 ^ (s + 1)))) * x -
              (u * (↑(u'⁻¹) : ZMod (3 ^ (s + 1)))) * a + a := by ring
        _ = x := by rw [hmul]; ring
    simp only [hsat, ↓reduceIte]
    rfl

theorem topTritDeficit_pushLaw_affine_unit (s : ℕ) (ρ : ZMod (3 ^ (s + 1)) → ℝ)
    (u a : ZMod (3 ^ (s + 1))) (hu : IsUnit u) :
    topTritDeficit s (pushLaw ρ (fun z => u * z + a)) = topTritDeficit s ρ := by
  rw [pushLaw_affine_unit_eq s ρ u a hu]
  unfold topTritDeficit topTritGain
  rw [condEntropy3_translate_mul_unit (s + 1) s (Nat.le_succ s) ρ _ _ (Units.isUnit hu.unit⁻¹)]

theorem topTritDeficit_mul_three_pow_sub (j m : ℕ) (hm : m ≤ j) (ρ : ZMod (3 ^ (j + 1)) → ℝ) :
    topTritDeficit j (pushLaw ρ (fun z => (3 : ZMod (3 ^ (j + 1))) ^ m * z)) =
      topTritDeficit (j - m) (marginal3 (j + 1) (j - m + 1) (by omega) ρ) := by
  obtain ⟨k, hjk⟩ := Nat.exists_eq_add_of_le' hm
  subst hjk
  have hsub : k + m - m = k := Nat.add_sub_cancel k m
  have hcast : ∀ x y (_hxy : x = y) (hx : x + 1 ≤ k + m + 1) (hy : y + 1 ≤ k + m + 1),
      topTritDeficit x (marginal3 (k + m + 1) (x + 1) hx ρ) =
        topTritDeficit y (marginal3 (k + m + 1) (y + 1) hy ρ) := by
    rintro x y rfl hx hy; rfl
  exact (topTritDeficit_mul_three_pow_add k m ρ).trans (hcast k (k + m - m) hsub.symm _ _)

theorem topTritDeficit_convex_finset {ι : Type*} (s : ℕ) (I : Finset ι)
    (w : ι → ℝ) (μ : ι → ZMod (3 ^ (s + 1)) → ℝ)
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i = 1)
    (hμ_nn : ∀ i ∈ I, ∀ x, 0 ≤ μ i x) (hμ_sum : ∀ i ∈ I, ∑ x, μ i x = 1) :
    topTritDeficit s (fun x => ∑ i ∈ I, w i * μ i x) ≤ ∑ i ∈ I, w i * topTritDeficit s (μ i) := by
  have hconc := condEntropy3_concave_finset s I w μ hw_nn hw_sum hμ_nn hμ_sum
  have hsplit : ∑ i ∈ I, w i * topTritDeficit s (μ i) =
      Real.log 3 - ∑ i ∈ I, w i * condEntropy3 (s + 1) s (Nat.le_succ s) (μ i) := by
    have hterm : ∀ i ∈ I, w i * topTritDeficit s (μ i) =
        w i * Real.log 3 - w i * condEntropy3 (s + 1) s (Nat.le_succ s) (μ i) := fun i _ => by
      unfold topTritDeficit topTritGain; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hsplit]
  unfold topTritDeficit topTritGain
  linarith

/-! ## 2. Stationary Fixed Point & Antitonicity of `topTritDeficit` -/

theorem stationarySyracuseMeasure_fixed (N : ℕ) (hN : 1 ≤ N) :
    syracuseRenewalOp N (stationarySyracuseMeasure N) = stationarySyracuseMeasure N := by
  have hpi := stationarySyracuseMeasure_prob N
  have hq_nn : ∀ x, 0 ≤ syracuseRenewalOp N (stationarySyracuseMeasure N) x :=
    syracuseRenewalOp_nonneg N _ hpi.1
  have hq_sum : ∑ x, syracuseRenewalOp N (stationarySyracuseMeasure N) x = 1 := by
    rw [syracuseRenewalOp_sum_eq N, hpi.2]
  have h1 : (syracuseRenewalOp N)^[N] (stationarySyracuseMeasure N) = stationarySyracuseMeasure N :=
    syracuseRenewalOp_pow_eq_stationary_pi hN _ hpi.1 hpi.2
  have h2 : (syracuseRenewalOp N)^[N] (syracuseRenewalOp N (stationarySyracuseMeasure N)) =
      stationarySyracuseMeasure N :=
    syracuseRenewalOp_pow_eq_stationary_pi hN _ hq_nn hq_sum
  have hcomm : (syracuseRenewalOp N)^[N] (syracuseRenewalOp N (stationarySyracuseMeasure N)) =
      syracuseRenewalOp N ((syracuseRenewalOp N)^[N] (stationarySyracuseMeasure N)) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcomm, h1] at h2
  exact h2

theorem stationarySyracuseMeasure_iter_fixed (N m : ℕ) (hN : 1 ≤ N) :
    (syracuseRenewalOp N)^[m] (stationarySyracuseMeasure N) = stationarySyracuseMeasure N := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stationarySyracuseMeasure_fixed N hN]

private lemma sum_fin_syracuseWeight_eq_one (N : ℕ) :
    ∑ k : Fin (syracusePeriod N), syracuseWeight N (k.1 + 1) = 1 := by
  rw [← sum_syracuseWeight_eq_one N]
  refine Finset.sum_bij (fun k _ => k.1 + 1)
    (fun k _ => Finset.mem_Icc.mpr ⟨by omega, k.2⟩)
    (fun k₁ _ k₂ _ h => Fin.ext (by omega))
    (fun a ha => ?_)
    (fun _ _ => rfl)
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haL⟩
  exact ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma foldSyrZMod_eq_affine (N : ℕ) (ks : List ℕ) (hpos : ∀ c ∈ ks, 1 ≤ c)
    (z : ZMod (3 ^ N)) :
    foldSyrZMod N ks z =
      (halfMod3Pow N) ^ ks.sum * ((3 : ZMod (3 ^ N)) ^ ks.length * z) +
        syrAffineBlock N ks := by
  have h1 := foldSyrZMod_eq_syracIterOffset_reverse N ks hpos z
  have h0 := foldSyrZMod_eq_syracIterOffset_reverse N ks hpos 0
  have haff : syrAffineBlock N ks = syracIterOffset (halfMod3Pow N) ks.reverse := by
    unfold syrAffineBlock
    rw [h0, mul_zero, zero_add]
  rw [h1, ← haff]
  ring

private lemma topTritDeficit_stationary_succ_le (s : ℕ) :
    topTritDeficit (s + 1) (stationarySyracuseMeasure (s + 2)) ≤
      topTritDeficit s (stationarySyracuseMeasure (s + 1)) := by
  let N : ℕ := s + 2
  have hN : 1 ≤ N := by omega
  have hpi := stationarySyracuseMeasure_prob N
  have hfix : stationarySyracuseMeasure N = (syracuseRenewalOp N)^[1] (stationarySyracuseMeasure N) :=
    (stationarySyracuseMeasure_iter_fixed N 1 hN).symm
  let ι := Fin 1 → Fin (syracusePeriod N)
  let wt : ι → ℝ := fun w => syracuseWeight N ((w 0).1 + 1)
  let μ : ι → ZMod (3 ^ N) → ℝ :=
    fun w => pushLaw (stationarySyracuseMeasure N) (foldSyrZMod N [(w 0).1 + 1])
  have hmix : stationarySyracuseMeasure N = fun y => ∑ w : ι, wt w * μ w y := by
    ext y
    conv_lhs => rw [hfix, syracuseRenewalOp_iter_eq_fin N 1 (stationarySyracuseMeasure N) y]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprod : (∏ i : Fin 1, syracuseWeight N ((w i).1 + 1)) = wt w := by
      simp [wt]
    have hlist : (List.ofFn fun i : Fin 1 => (w i).1 + 1) = [(w 0).1 + 1] := by
      simp [List.ofFn_succ]
    rw [hprod, hlist]
    dsimp [wt, μ]
    unfold pushLaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hwt_nn : ∀ w ∈ (Finset.univ : Finset ι), 0 ≤ wt w :=
    fun w _ => syracuseWeight_nonneg N ((w 0).1 + 1)
  have hwt_sum : ∑ w : ι, wt w = 1 := by
    have heq : (∑ w : ι, wt w) = ∑ k : Fin (syracusePeriod N), syracuseWeight N (k.1 + 1) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (syracusePeriod N)))
        wt (fun k => syracuseWeight N (k.1 + 1)) fun w => rfl
    rw [heq, sum_fin_syracuseWeight_eq_one N]
  have hμ_nn : ∀ w ∈ (Finset.univ : Finset ι), ∀ x, 0 ≤ μ w x :=
    fun w _ x => pushLaw_nonneg _ hpi.1 _ x
  have hμ_sum : ∀ w ∈ (Finset.univ : Finset ι), ∑ x, μ w x = 1 :=
    fun w _ => pushLaw_sum _ hpi.2 _
  have hconv := topTritDeficit_convex_finset (s + 1) Finset.univ wt μ hwt_nn hwt_sum hμ_nn hμ_sum
  rw [← hmix] at hconv
  have hstep : ∀ w : ι, topTritDeficit (s + 1) (μ w) =
      topTritDeficit s (stationarySyracuseMeasure (s + 1)) := fun w => by
    let ks : List ℕ := [(w 0).1 + 1]
    have hks_pos : ∀ c ∈ ks, 1 ≤ c := by
      intro c hc; simp only [ks, List.mem_singleton] at hc; omega
    have hfn : foldSyrZMod N ks = fun z : ZMod (3 ^ N) =>
        (halfMod3Pow N) ^ ks.sum * ((3 : ZMod (3 ^ N)) ^ 1 * z) + syrAffineBlock N ks := by
      ext z
      exact foldSyrZMod_eq_affine N ks hks_pos z
    have hcomp : μ w = pushLaw (pushLaw (stationarySyracuseMeasure N)
        (fun z : ZMod (3 ^ N) => (3 : ZMod (3 ^ N)) ^ 1 * z))
        (fun y => (halfMod3Pow N) ^ ks.sum * y + syrAffineBlock N ks) := by
      dsimp [μ]
      rw [hfn, pushLaw_comp]
    rw [hcomp, topTritDeficit_pushLaw_affine_unit (s + 1) _ _ _
        ((halfMod3Pow_isUnit N).pow ks.sum)]
    rw [topTritDeficit_mul_three_pow_add s 1 (stationarySyracuseMeasure N)]
    rw [stationarySyracuseMeasure_projective_consistency.1 (s + 1) (by omega)]
  have hrhs : (∑ w : ι, wt w * topTritDeficit (s + 1) (μ w)) =
      topTritDeficit s (stationarySyracuseMeasure (s + 1)) := by
    simp_rw [hstep, ← Finset.sum_mul, hwt_sum, one_mul]
  exact hconv.trans_eq hrhs

theorem topTritDeficit_stationary_antitone {a b : ℕ} (hab : a ≤ b) :
    topTritDeficit b (stationarySyracuseMeasure (b + 1)) ≤
      topTritDeficit a (stationarySyracuseMeasure (a + 1)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ k ih =>
    by_cases hle : a ≤ k
    · exact (topTritDeficit_stationary_succ_le k).trans (ih hle)
    · have ha : a = k + 1 := by omega
      subst ha; exact le_rfl

/-! ## 3. Central-Band Renewal Mixture & Block-Scale Contraction -/

private lemma period_ge_central_hi (j m : ℕ) (hj : m ≤ j) (_hm1 : 1 ≤ m) :
    2 * m + m / 20 ≤ syracusePeriod (j + 1) := by
  have hlin : ∀ k : ℕ, 2 * k + 1 ≤ 3 ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ r ihr => rw [pow_succ]; omega
  unfold syracusePeriod
  have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  have h3j := hlin j
  have hdiv := Nat.div_le_self m 20
  omega

private lemma tuple_weight_prod (N m : ℕ) (w : Fin m → Fin (syracusePeriod N)) :
    (∏ i : Fin m, syracuseWeight N ((w i).1 + 1)) =
      (2 : ℝ) ^ (m * syracusePeriod N - (List.ofFn fun i : Fin m => (w i).1 + 1).sum) /
        ((2 : ℝ) ^ syracusePeriod N - 1) ^ m := by
  let L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have hsub : ∀ i : Fin m, (2 : ℝ) ^ (L - ((w i).1 + 1)) / ((2 : ℝ) ^ L - 1) =
      (2 : ℝ) ^ (L - ((w i).1 + 1)) / ((2 : ℝ) ^ L - 1) := fun _ => rfl
  unfold syracuseWeight
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  clear hsub
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.sum_cons, Nat.succ_mul]
    let w' : Fin k → Fin L := fun i => w i.succ
    have ihk := ih w'
    have hle0 : (w 0).1 + 1 ≤ L := (w 0).2
    have hle_tail : (List.ofFn fun i : Fin k => (w' i).1 + 1).sum ≤ k * L := by
      have hsum_fin : (List.ofFn fun i : Fin k => (w' i).1 + 1).sum =
          ∑ i : Fin k, ((w' i).1 + 1) := by simp [List.sum_ofFn]
      rw [hsum_fin]
      calc ∑ i : Fin k, ((w' i).1 + 1) ≤ ∑ _i : Fin k, L :=
            Finset.sum_le_sum fun i _ => (w' i).2
        _ = k * L := by simp
    have hexp : (L - ((w 0).1 + 1)) + (k * L - (List.ofFn fun i : Fin k => (w' i).1 + 1).sum) =
        k * L + L - (((w 0).1 + 1) + (List.ofFn fun i : Fin k => (w' i).1 + 1).sum) := by omega
    rw [ihk, ← pow_add, hexp]

private noncomputable def sliceMass (N m S : ℕ) : ℝ :=
  ((posTuplesEq m S).card : ℝ) *
    ((2 : ℝ) ^ (m * syracusePeriod N - S) / ((2 : ℝ) ^ syracusePeriod N - 1) ^ m)

private lemma sliceMass_ge_prob (N m S : ℕ) (hS_le : S ≤ m * syracusePeriod N) :
    ((posTuplesEq m S).card : ℝ) * (1 / 2 : ℝ) ^ S ≤ sliceMass N m S := by
  unfold sliceMass
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have h2L : (1 : ℝ) < (2 : ℝ) ^ L := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hden_pos : 0 < ((2 : ℝ) ^ L - 1) ^ m := pow_pos (sub_pos.mpr h2L) m
  have hden_le : ((2 : ℝ) ^ L - 1) ^ m ≤ ((2 : ℝ) ^ L) ^ m :=
    pow_le_pow_left₀ (sub_nonneg.mpr h2L.le) (by linarith) m
  have h2mL : ((2 : ℝ) ^ L) ^ m = (2 : ℝ) ^ (m * L) := by
    rw [← pow_mul, mul_comm]
  have hsub : (1 / 2 : ℝ) ^ S = (2 : ℝ) ^ (m * L - S) / (2 : ℝ) ^ (m * L) := by
    rw [one_div, inv_eq_one_div, div_pow, one_pow,
      div_eq_div_iff (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      one_mul, ← pow_add, Nat.sub_add_cancel hS_le]
  rw [hsub, ← h2mL]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma nat_list_getElem_le_sum (l : List ℕ) : ∀ i (hi : i < l.length), l[i] ≤ l.sum := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < t.length := by simp at hi; omega
      have := ih k hk
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

private lemma slice_equiv_posTuplesEq (N m S : ℕ) (hSL : S ≤ syracusePeriod N) :
    (posTuplesEq m S).card =
      ((Finset.univ : Finset (Fin m → Fin (syracusePeriod N))).filter
        (fun w => (List.ofFn fun i : Fin m => (w i).1 + 1).sum = S)).card ∧
    ∀ z : ZMod (3 ^ N) → ℝ, ∀ y : ZMod (3 ^ N),
      ∑ w ∈ (Finset.univ : Finset (Fin m → Fin (syracusePeriod N))).filter
        (fun w => (List.ofFn fun i : Fin m => (w i).1 + 1).sum = S),
        pushLaw z (foldSyrZMod N (List.ofFn fun i : Fin m => (w i).1 + 1)) y =
      ∑ ks ∈ posTuplesEq m S, pushLaw z (foldSyrZMod N ks) y := by
  let L := syracusePeriod N
  let fw : (Fin m → Fin L) → List ℕ := fun w => List.ofFn fun i => (w i).1 + 1
  have hmem : ∀ w ∈ (Finset.univ : Finset (Fin m → Fin L)).filter (fun w => (fw w).sum = S),
      fw w ∈ posTuplesEq m S := fun w hw => by
    rw [Finset.mem_filter] at hw
    refine posTuplesEq_mem_iff.mpr ⟨List.length_ofFn, fun c hc => ?_, hw.2⟩
    rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
    omega
  have hinj : ∀ w₁ ∈ (Finset.univ : Finset (Fin m → Fin L)).filter (fun w => (fw w).sum = S),
      ∀ w₂ ∈ (Finset.univ : Finset (Fin m → Fin L)).filter (fun w => (fw w).sum = S),
      fw w₁ = fw w₂ → w₁ = w₂ := fun w₁ _ w₂ _ h => by
    ext i
    have hi : (fw w₁)[i.1]'(by simp [fw, i.2]) = (fw w₂)[i.1]'(by simp [fw, i.2]) := by
      congr 1
    have hi' : (w₁ i).1 + 1 = (w₂ i).1 + 1 := by
      simpa [fw, List.getElem_ofFn] using hi
    omega
  have hsurj : ∀ ks ∈ posTuplesEq m S, ∃ w, ∃ (_ : w ∈ (Finset.univ : Finset (Fin m → Fin L)).filter
      (fun w => (fw w).sum = S)), fw w = ks := fun ks hks => by
    rcases posTuplesEq_mem_iff.mp hks with ⟨hlen, hpos, hsum⟩
    have hle_sum : ∀ i (hi : i < ks.length), ks[i] ≤ S := fun i hi => by
      rw [← hsum]
      exact nat_list_getElem_le_sum ks i hi
    have hge_one : ∀ i (hi : i < ks.length), 1 ≤ ks[i] := fun i hi =>
      hpos _ (List.getElem_mem hi)
    let w : Fin m → Fin L := fun i => ⟨ks[i.1]'(by omega) - 1, by
      have := hle_sum i.1 (by omega); have := hge_one i.1 (by omega); omega⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hfw : fw w = ks := by
        refine List.ext_getElem (by simp [fw, hlen]) fun i hi1 hi2 => ?_
        have := hge_one i hi2
        simp only [fw, List.getElem_ofFn, w]
        omega
      rw [hfw, hsum]
    · refine List.ext_getElem (by simp [fw, hlen]) fun i hi1 hi2 => ?_
      have := hge_one i hi2
      simp only [fw, List.getElem_ofFn, w]
      omega
  constructor
  · exact (Finset.card_bij (fun w _ => fw w) hmem hinj hsurj).symm
  · intro z y
    exact Finset.sum_bij (fun w _ => fw w) hmem hinj hsurj (fun _ _ => rfl)

private lemma syrFixedSlice_conv3_eq (N m S : ℕ) (hn : 1 ≤ m) (hS : m ≤ S)
    (ρ : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    ((posTuplesEq m S).card : ℝ) *
        conv3 N (syrFixedSliceLaw N m S)
          (pushLaw ρ (fun z => ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z)) y =
      ∑ ks ∈ posTuplesEq m S, pushLaw ρ (foldSyrZMod N ks) y := by
  have hpos_card : ((posTuplesEq m S).card : ℝ) ≠ 0 := by
    exact_mod_cast (posTuplesEq_card_pos hn hS).ne'
  unfold conv3 syrFixedSliceLaw
  rw [Finset.mul_sum]
  have hterm : ∀ a : ZMod (3 ^ N),
      ((posTuplesEq m S).card : ℝ) *
        ((((posTuplesEq m S).filter (fun ks => syrAffineBlock N ks = a)).card : ℝ) /
          ((posTuplesEq m S).card : ℝ) *
          pushLaw ρ (fun z => ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z) (y - a)) =
      ∑ ks ∈ (posTuplesEq m S).filter (fun ks => syrAffineBlock N ks = a),
        pushLaw ρ (foldSyrZMod N ks) y := fun a => by
    rw [← mul_assoc, mul_div_cancel₀ _ hpos_card]
    trans ∑ _ks ∈ (posTuplesEq m S).filter (fun ks => syrAffineBlock N ks = a),
        pushLaw ρ (fun z => ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z) (y - a)
    · rw [Finset.sum_const, nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun ks hks => ?_
      have ha : syrAffineBlock N ks = a := (Finset.mem_filter.mp hks).2
      have hmem_ks := (Finset.mem_filter.mp hks).1
      rcases posTuplesEq_mem_iff.mp hmem_ks with ⟨hlen, hpos, hsum⟩
      unfold pushLaw
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [foldSyrZMod_eq_affine N ks hpos z, hlen, hsum, ha]
      have heq_iff : (halfMod3Pow N) ^ S * ((3 : ZMod (3 ^ N)) ^ m * z) + a = y ↔
          ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z = y - a := by
        constructor <;> intro h
        · calc ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z
              = (halfMod3Pow N) ^ S * ((3 : ZMod (3 ^ N)) ^ m * z) + a - a := by ring
            _ = y - a := by rw [h]
        · calc (halfMod3Pow N) ^ S * ((3 : ZMod (3 ^ N)) ^ m * z) + a
              = ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z + a := by ring
            _ = (y - a) + a := by rw [h]
            _ = y := sub_add_cancel y a
      simp only [heq_iff]
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  exact Finset.sum_fiberwise (posTuplesEq m S) (syrAffineBlock N)
    (fun ks => pushLaw ρ (foldSyrZMod N ks) y)

private lemma marginal3_stationarySyracuseMeasure {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    marginal3 s k hks (stationarySyracuseMeasure s) = stationarySyracuseMeasure k := by
  induction s with
  | zero => omega
  | succ r ih =>
    by_cases hkr : k ≤ r
    · rw [← marginal3_trans hkr (Nat.le_succ r),
        stationarySyracuseMeasure_projective_consistency.1 r (by omega)]
      exact ih hkr
    · have hk_eq : k = r + 1 := by omega
      subst hk_eq
      ext w; unfold marginal3; simp

private lemma pairCap3_le_one (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν_sum : ∑ w : ZMod (3 ^ (s + 1)), ν w = 1) :
    pairCap3 (s + 1) s le_rfl ν ≤ 1 := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  unfold pairCap3
  calc ∑ u : ZMod (3 ^ s), pairCap3Coset
          (marginal3 (s + 1) (s + 1) le_rfl ν (tritLift3 s u 0))
          (marginal3 (s + 1) (s + 1) le_rfl ν (tritLift3 s u 1))
          (marginal3 (s + 1) (s + 1) le_rfl ν (tritLift3 s u 2))
      ≤ ∑ u : ZMod (3 ^ s),
          (ν (tritLift3 s u 0) + ν (tritLift3 s u 1) + ν (tritLift3 s u 2)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hid : marginal3 (s + 1) (s + 1) le_rfl ν = ν := by ext w; unfold marginal3; simp
        rw [hid]; exact min_le_left _ _
    _ = ∑ u : ZMod (3 ^ s), marginal3 (s + 1) s (Nat.le_succ s) ν u :=
        Finset.sum_congr rfl fun u _ => (marginal3_succ_tritLift3 s ν u).symm
    _ = 1 := marginal3_sum_eq_one_of_prob (Nat.le_succ s) hν_sum

private lemma stationary_iter_central_contraction (j m t : ℕ)
    (hj_lo : m + t ≤ j) (hm : 1 ≤ m) (hSL : 2 * m + m / 20 ≤ syracusePeriod (j + 1)) :
    topTritDeficit j (stationarySyracuseMeasure (j + 1)) ≤
      (1 - (1 / 8 : ℝ) * ∑ S ∈ Finset.Icc (2 * m) (2 * m + m / 20),
        sliceMass (j + 1) m S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S)) *
        topTritDeficit t (stationarySyracuseMeasure (t + 1)) := by
  let N : ℕ := j + 1
  let L : ℕ := syracusePeriod N
  let Band : Finset ℕ := Finset.Icc (2 * m) (2 * m + m / 20)
  have hN : 1 ≤ N := by omega
  have hpi := stationarySyracuseMeasure_prob N
  have hfix : stationarySyracuseMeasure N = (syracuseRenewalOp N)^[m] (stationarySyracuseMeasure N) :=
    (stationarySyracuseMeasure_iter_fixed N m hN).symm
  let fw : (Fin m → Fin L) → List ℕ := fun w => List.ofFn fun i => (w i).1 + 1
  let wt : (Fin m → Fin L) → ℝ := fun w => ∏ i : Fin m, syracuseWeight N ((w i).1 + 1)
  let td : (Fin m → Fin L) → ZMod (3 ^ N) → ℝ :=
    fun w => pushLaw (stationarySyracuseMeasure N) (foldSyrZMod N (fw w))
  let Rem : Finset (Fin m → Fin L) := Finset.univ.filter (fun w => (fw w).sum ∉ Band)
  let Cent : Finset (Fin m → Fin L) := Finset.univ.filter (fun w => (fw w).sum ∈ Band)
  let idx : Finset (ℕ ⊕ (Fin m → Fin L)) := Band.image Sum.inl ∪ Rem.image Sum.inr
  let ρS : ℕ → ZMod (3 ^ N) → ℝ := fun S =>
    pushLaw (stationarySyracuseMeasure N)
      (fun z : ZMod (3 ^ N) => ((3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ S) * z)
  let wIdx : ℕ ⊕ (Fin m → Fin L) → ℝ := Sum.elim (sliceMass N m) wt
  let μIdx : ℕ ⊕ (Fin m → Fin L) → ZMod (3 ^ N) → ℝ :=
    Sum.elim (fun S => conv3 N (syrFixedSliceLaw N m S) (ρS S)) td
  have hdisj : Disjoint (Band.image Sum.inl) (Rem.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  have hslice_sum : ∀ S ∈ Band, ∀ y : ZMod (3 ^ N),
      ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin L => (fw w).sum = S), wt w * td w y =
      sliceMass N m S * conv3 N (syrFixedSliceLaw N m S) (ρS S) y := fun S hS y => by
    have hS_leL : S ≤ L := (Finset.mem_Icc.mp hS).2.trans hSL
    have hS_ge_m : m ≤ S := by have := (Finset.mem_Icc.mp hS).1; omega
    have hwt_const : ∀ w ∈ Finset.univ.filter (fun w : Fin m → Fin L => (fw w).sum = S),
        wt w = (2 : ℝ) ^ (m * L - S) / ((2 : ℝ) ^ L - 1) ^ m := fun w hw => by
      dsimp [wt]
      rw [tuple_weight_prod N m w, (Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl fun w hw => by rw [hwt_const w hw]]
    rw [← Finset.mul_sum]
    rw [(slice_equiv_posTuplesEq N m S hS_leL).2 (stationarySyracuseMeasure N) y]
    rw [← syrFixedSlice_conv3_eq N m S hm hS_ge_m (stationarySyracuseMeasure N) y]
    unfold sliceMass
    ring
  have hcent_bi : Cent = Band.biUnion (fun S => Finset.univ.filter (fun w : Fin m → Fin L => (fw w).sum = S)) := by
    ext w; simp [Cent, Band]
  have hbi_disj : (Band : Set ℕ).PairwiseDisjoint
      (fun S => Finset.univ.filter (fun w : Fin m → Fin L => (fw w).sum = S)) := fun S₁ _ S₂ _ hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
  have hmix : stationarySyracuseMeasure N = fun y => ∑ i ∈ idx, wIdx i * μIdx i y := by
    ext y
    have hsum_all : (∑ w : Fin m → Fin L, wt w * td w y) = stationarySyracuseMeasure N y := by
      conv_rhs => rw [hfix, syracuseRenewalOp_iter_eq_fin N m (stationarySyracuseMeasure N) y]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [wt, td, fw]; unfold pushLaw
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [← hsum_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin m → Fin L => (fw w).sum ∈ Band)]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    change (∑ w ∈ Cent, wt w * td w y) + (∑ w ∈ Rem, wt w * td w y) =
      (∑ S ∈ Band, sliceMass N m S * conv3 N (syrFixedSliceLaw N m S) (ρS S) y) +
        ∑ w ∈ Rem, wt w * td w y
    congr 1
    rw [hcent_bi, Finset.sum_biUnion hbi_disj]
    exact Finset.sum_congr rfl fun S hS => hslice_sum S hS y
  have hw_nn : ∀ i ∈ idx, 0 ≤ wIdx i := fun i _ => by
    rcases i with S | w
    · dsimp [wIdx]; unfold sliceMass
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (sub_nonneg.mpr
          (by have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ syracusePeriod N :=
                pow_le_pow_right₀ (by norm_num) (syracusePeriod_pos N)
              linarith)) _))
    · exact Finset.prod_nonneg fun k _ => syracuseWeight_nonneg N ((w k).1 + 1)
  have hw_sum : ∑ i ∈ idx, wIdx i = 1 := by
    have hsum1 : ∑ x : ZMod (3 ^ N), stationarySyracuseMeasure N x = 1 := hpi.2
    have hsum_idx : ∑ x : ZMod (3 ^ N), ∑ i ∈ idx, wIdx i * μIdx i x = 1 := by
      have := hsum1
      conv_lhs at this => rw [hmix]
      exact this
    have hμ_sum_all : ∀ i ∈ idx, ∑ x : ZMod (3 ^ N), μIdx i x = 1 := fun i hi => by
      rcases Finset.mem_union.mp hi with hi | hi
      · rcases Finset.mem_image.mp hi with ⟨S, hS, rfl⟩
        have hS_ge_m : m ≤ S := by have := (Finset.mem_Icc.mp hS).1; omega
        exact conv3_sum_eq_one N (syrFixedSliceLaw_sum_eq_one hm hS_ge_m) (pushLaw_sum _ hpi.2 _)
      · rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩
        exact pushLaw_sum _ hpi.2 _
    calc ∑ i ∈ idx, wIdx i = ∑ i ∈ idx, wIdx i * (∑ x : ZMod (3 ^ N), μIdx i x) :=
          Finset.sum_congr rfl fun i hi => by rw [hμ_sum_all i hi, mul_one]
      _ = ∑ i ∈ idx, ∑ x : ZMod (3 ^ N), wIdx i * μIdx i x :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ x : ZMod (3 ^ N), ∑ i ∈ idx, wIdx i * μIdx i x := Finset.sum_comm
      _ = 1 := hsum_idx
  have hμ_nn : ∀ i ∈ idx, ∀ x : ZMod (3 ^ N), 0 ≤ μIdx i x := fun i hi x => by
    rcases Finset.mem_union.mp hi with hi | hi
    · rcases Finset.mem_image.mp hi with ⟨S, _, rfl⟩
      exact conv3_nonneg N (syrFixedSliceLaw_nonneg N m S) (pushLaw_nonneg _ hpi.1 _) x
    · rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩
      exact pushLaw_nonneg _ hpi.1 _ x
  have hμ_sum : ∀ i ∈ idx, ∑ x : ZMod (3 ^ N), μIdx i x = 1 := fun i hi => by
    rcases Finset.mem_union.mp hi with hi | hi
    · rcases Finset.mem_image.mp hi with ⟨S, hS, rfl⟩
      have hS_ge_m : m ≤ S := by have := (Finset.mem_Icc.mp hS).1; omega
      exact conv3_sum_eq_one N (syrFixedSliceLaw_sum_eq_one hm hS_ge_m) (pushLaw_sum _ hpi.2 _)
    · rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩
      exact pushLaw_sum _ hpi.2 _
  have hconc := topTritDeficit_convex_finset j idx wIdx μIdx hw_nn hw_sum hμ_nn hμ_sum
  rw [← hmix] at hconc
  have hρ_def : ∀ S : ℕ, topTritDeficit j (ρS S) ≤ topTritDeficit t (stationarySyracuseMeasure (t + 1)) :=
    fun S => by
      let u : ZMod (3 ^ N) := (halfMod3Pow N) ^ S
      have hu : IsUnit u := (halfMod3Pow_isUnit N).pow S
      have hcomp : ρS S = pushLaw (pushLaw (stationarySyracuseMeasure N)
          (fun z : ZMod (3 ^ N) => (3 : ZMod (3 ^ N)) ^ m * z)) (fun y => u * y + 0) := by
        dsimp [ρS, u]; rw [pushLaw_comp]
        congr 1; ext z; ring
      rw [hcomp, topTritDeficit_pushLaw_affine_unit j _ u 0 hu]
      rw [topTritDeficit_mul_three_pow_sub j m (by omega)]
      rw [marginal3_stationarySyracuseMeasure (by omega) (by omega)]
      exact topTritDeficit_stationary_antitone (by omega)
  have hband_bd : ∀ S ∈ Band,
      topTritDeficit j (conv3 N (syrFixedSliceLaw N m S) (ρS S)) ≤
        (1 - (1 / 8 : ℝ) * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) *
          topTritDeficit t (stationarySyracuseMeasure (t + 1)) := fun S hS => by
    have hS_ge_m : m ≤ S := by have := (Finset.mem_Icc.mp hS).1; omega
    have hgain := topTritDeficit_conv3_le j (μ := ρS S) (ν := syrFixedSliceLaw N m S)
      (pushLaw_nonneg _ hpi.1 _) (pushLaw_sum _ hpi.2 _)
      (syrFixedSliceLaw_nonneg N m S) (syrFixedSliceLaw_sum_eq_one hm hS_ge_m)
    have hcomm_conv : conv3 N (syrFixedSliceLaw N m S) (ρS S) = conv3 N (ρS S) (syrFixedSliceLaw N m S) := by
      ext y; unfold conv3
      refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun a => ?_
      simp [sub_sub_cancel, mul_comm]
    have hc_le : pairCap3 N j le_rfl (syrFixedSliceLaw N m S) ≤ 1 :=
      pairCap3_le_one j (syrFixedSliceLaw_sum_eq_one hm hS_ge_m)
    have h1 : 0 ≤ pairCap3 N j le_rfl (syrFixedSliceLaw N m S) :=
      pairCap3_nonneg le_rfl _ (syrFixedSliceLaw_nonneg N m S)
    have hcoeff_nn : 0 ≤ 1 - (1 / 8 : ℝ) * pairCap3 N j le_rfl (syrFixedSliceLaw N m S) := by linarith
    rw [hcomm_conv]
    exact hgain.trans (mul_le_mul_of_nonneg_left (hρ_def S) hcoeff_nn)
  have hrem_bd : ∀ w ∈ Rem, topTritDeficit j (td w) ≤
      topTritDeficit t (stationarySyracuseMeasure (t + 1)) := fun w _ => by
    have hcomp : td w = pushLaw (ρS (fw w).sum)
        (fun y => (1 : ZMod (3 ^ N)) * y + syrAffineBlock N (fw w)) := by
      dsimp [td, ρS]; rw [pushLaw_comp]
      congr 1; ext z
      have hpos_fw : ∀ c ∈ fw w, 1 ≤ c := by
        intro c hc; rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; omega
      rw [foldSyrZMod_eq_affine N (fw w) hpos_fw z]
      have hlen : (fw w).length = m := List.length_ofFn
      rw [hlen]; ring
    rw [hcomp, topTritDeficit_pushLaw_affine_unit j _ 1 _ isUnit_one]
    exact hρ_def (fw w).sum
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at hconc
  have hw_split : (∑ S ∈ Band, sliceMass N m S) + ∑ w ∈ Rem, wt w = 1 := by
    have := hw_sum
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at this
    exact this
  let D_t := topTritDeficit t (stationarySyracuseMeasure (t + 1))
  have hD_t_nn : 0 ≤ D_t := topTritDeficit_nonneg t
    (stationarySyracuseMeasure_prob (t + 1)).1 (stationarySyracuseMeasure_prob (t + 1)).2
  calc topTritDeficit j (stationarySyracuseMeasure N)
      ≤ (∑ S ∈ Band, sliceMass N m S * topTritDeficit j (conv3 N (syrFixedSliceLaw N m S) (ρS S))) +
          ∑ w ∈ Rem, wt w * topTritDeficit j (td w) := hconc
    _ ≤ (∑ S ∈ Band, sliceMass N m S *
            ((1 - (1 / 8 : ℝ) * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t)) +
          ∑ w ∈ Rem, wt w * D_t := by
        refine add_le_add
          (Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hband_bd S hS)
            (mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (sub_nonneg.mpr
                (by have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ syracusePeriod N :=
                      pow_le_pow_right₀ (by norm_num) (syracusePeriod_pos N)
                    linarith)) _))))
          (Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hrem_bd w hw)
            (Finset.prod_nonneg fun k _ => syracuseWeight_nonneg N ((w k).1 + 1)))
    _ = (1 - (1 / 8 : ℝ) * ∑ S ∈ Band, sliceMass N m S *
          pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t := by
        have hband_alg : (∑ S ∈ Band, sliceMass N m S *
            ((1 - (1 / 8 : ℝ) * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t)) =
            ((∑ S ∈ Band, sliceMass N m S) -
              (1 / 8 : ℝ) * ∑ S ∈ Band, sliceMass N m S * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t := by
          have hx : ∀ S ∈ Band, sliceMass N m S *
              ((1 - (1 / 8 : ℝ) * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t) =
              (sliceMass N m S - (1 / 8 : ℝ) * (sliceMass N m S * pairCap3 N j le_rfl (syrFixedSliceLaw N m S))) * D_t :=
            fun S _ => by ring
          rw [Finset.sum_congr rfl hx, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hband_alg, ← Finset.sum_mul]
        calc ((∑ S ∈ Band, sliceMass N m S) -
                (1 / 8 : ℝ) * ∑ S ∈ Band, sliceMass N m S * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t +
              (∑ w ∈ Rem, wt w) * D_t
            = ((∑ S ∈ Band, sliceMass N m S + ∑ w ∈ Rem, wt w) -
                (1 / 8 : ℝ) * ∑ S ∈ Band, sliceMass N m S * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t := by ring
          _ = (1 - (1 / 8 : ℝ) * ∑ S ∈ Band, sliceMass N m S * pairCap3 N j le_rfl (syrFixedSliceLaw N m S)) * D_t := by
              rw [hw_split]

theorem stationarySyracuse_block_scale_contraction (t : ℕ) (ht : 660 ≤ t) :
    topTritDeficit (20 * t) (stationarySyracuseMeasure (20 * t + 1)) ≤
      (1 - (1 / 80000 : ℝ)) * topTritDeficit t (stationarySyracuseMeasure (t + 1)) := by
  let m : ℕ := 10 * t
  have hm : 6600 ≤ m := by omega
  let Band : Finset ℕ := Finset.Icc (2 * m) (2 * m + m / 20)
  let Win : Finset ℕ := Finset.Ico (11 * t) (20 * t)
  let pS : ℕ → ℝ := fun S => ((posTuplesEq m S).card : ℝ) * (1 / 2 : ℝ) ^ S
  have hpS_nn : ∀ S, 0 ≤ pS S := fun S => by dsimp [pS]; positivity
  have hmass : (1 / 4 : ℝ) ≤ ∑ S ∈ Band, pS S := negBin_central_right_band_mass_ge_quarter hm
  have hdepth : ∀ S ∈ Band, (t : ℝ) / 250 ≤
      ∑ j ∈ Win, pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) := fun S hS => by
    rcases Finset.mem_Icc.mp hS with ⟨hS_lo, hS_hi⟩
    have h215 := syracuse_fixed_slice_additive_pair_depth (s := 20 * t + 1) hm hS_lo hS_hi (by omega)
    have hwin_eq : Finset.Ico ((11 * m) / 10) (2 * m) = Win := by
      have ha : (11 * m) / 10 = 11 * t := by dsimp [m]; omega
      have hb : 2 * m = 20 * t := by dsimp [m]; omega
      rw [ha, hb]
    rw [hwin_eq] at h215
    have hcongr : ∑ j ∈ Win, (if h : j + 1 ≤ 20 * t + 1 then
        pairCap3 (20 * t + 1) j h (syrFixedSliceLaw (20 * t + 1) m S) else 0) =
        ∑ j ∈ Win, pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < 20 * t := (Finset.mem_Ico.mp hj).2
      have hle : j + 1 ≤ 20 * t + 1 := by omega
      simp only [hle, ↓reduceDIte]
      rw [pairCap3_projective (k := j + 1) le_rfl hle, marginal3_syrFixedSliceLaw (20 * t + 1) (j + 1) m S hle]
    rw [hcongr] at h215
    have hmul_rhs : (1 / 2500 : ℝ) * (m : ℝ) = (t : ℝ) / 250 := by
      have : (m : ℝ) = 10 * (t : ℝ) := by exact_mod_cast (rfl : m = 10 * t)
      rw [this]; ring
    linarith
  have hdouble : (9 * (t : ℝ)) * (1 / 9000 : ℝ) ≤
      ∑ j ∈ Win, ∑ S ∈ Band, pS S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) := by
    rw [Finset.sum_comm]
    calc (9 * (t : ℝ)) * (1 / 9000 : ℝ) = (1 / 4 : ℝ) * ((t : ℝ) / 250) := by ring
      _ ≤ (∑ S ∈ Band, pS S) * ((t : ℝ) / 250) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = ∑ S ∈ Band, pS S * ((t : ℝ) / 250) := Finset.sum_mul _ _ _
      _ ≤ ∑ S ∈ Band, pS S * ∑ j ∈ Win, pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hdepth S hS) (hpS_nn S)
      _ = ∑ S ∈ Band, ∑ j ∈ Win, pS S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) :=
          Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
  have hwin_ne : Win.Nonempty := ⟨11 * t, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hpig : ∃ j ∈ Win, (1 / 9000 : ℝ) ≤
      ∑ S ∈ Band, pS S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) := by
    by_contra hlt
    push Not at hlt
    have hcard : (Win.card : ℝ) = 9 * (t : ℝ) := by
      simp only [Win, Nat.card_Ico]; exact_mod_cast (by omega : 20 * t - 11 * t = 9 * t)
    have hsum_lt : ∑ j ∈ Win, ∑ S ∈ Band, pS S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) <
        ∑ _j ∈ Win, (1 / 9000 : ℝ) := Finset.sum_lt_sum (fun j hj => (hlt j hj).le)
      ⟨11 * t, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hlt _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_lt
    linarith
  obtain ⟨j, hj_mem, hj_pair⟩ := hpig
  rcases Finset.mem_Ico.mp hj_mem with ⟨hj_lo, hj_hi⟩
  have hper_ge : 2 * m + m / 20 ≤ syracusePeriod (j + 1) := period_ge_central_hi j m (by omega) (by omega)
  have hctr := stationary_iter_central_contraction j m t (by omega) (by omega) hper_ge
  have hmass_pair : (1 / 9000 : ℝ) ≤ ∑ S ∈ Band,
      sliceMass (j + 1) m S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) := by
    refine hj_pair.trans (Finset.sum_le_sum fun S hS => ?_)
    have hS_ge_m : m ≤ S := by have := (Finset.mem_Icc.mp hS).1; omega
    have hS_leL : S ≤ m * syracusePeriod (j + 1) := by
      have h1 : S ≤ 2 * m + m / 20 := (Finset.mem_Icc.mp hS).2
      have h2 : syracusePeriod (j + 1) ≤ m * syracusePeriod (j + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact mul_le_mul_of_nonneg_right (sliceMass_ge_prob (j + 1) m S hS_leL)
      (pairCap3_nonneg le_rfl _ (syrFixedSliceLaw_nonneg (j + 1) m S))
  have hanti : topTritDeficit (20 * t) (stationarySyracuseMeasure (20 * t + 1)) ≤
      topTritDeficit j (stationarySyracuseMeasure (j + 1)) :=
    topTritDeficit_stationary_antitone (by omega)
  have hD_t_nn : 0 ≤ topTritDeficit t (stationarySyracuseMeasure (t + 1)) :=
    topTritDeficit_nonneg t (stationarySyracuseMeasure_prob (t + 1)).1 (stationarySyracuseMeasure_prob (t + 1)).2
  have hcoeff : 1 - (1 / 8 : ℝ) * ∑ S ∈ Band,
      sliceMass (j + 1) m S * pairCap3 (j + 1) j le_rfl (syrFixedSliceLaw (j + 1) m S) ≤
      1 - (1 / 80000 : ℝ) := by linarith
  exact hanti.trans (hctr.trans (mul_le_mul_of_nonneg_right hcoeff hD_t_nn))

end

end PostTaoBridge.ProjectiveRenewalMixtureBase

/- APAF Bioinformatics | ProjectiveRenewalMixtureBase.lean | Approved | 2026-12-13 -/
