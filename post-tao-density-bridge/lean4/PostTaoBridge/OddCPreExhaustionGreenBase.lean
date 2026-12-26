/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCRenewalAndClimbingCore
import PostTaoBridge.OddCLogAveragingPassOptBase
import PostTaoBridge.SuperOrliczNaturalDensity

/-!
# Odd-`c` Pre-Exhaustion, Chernoff Transfer, & Green Tauberian Foundation (`PT #254`)

Transfers the `c = 1` pre-exhaustion, harmonic target-bin containment, symmetric Chernoff
remainder decay, `InjOn` modular preimage bound, Green Radon-Nikodym drift domination, and
dynamical Tauberian inequality to every odd `c : ℕ` (`c % 2 = 1`, `c % 3 ≠ 0`) above the
explicit shell floor `oddCPreExhaustionFloor c := max 2000 (8 * c)`.
-/

namespace PostTaoBridge.OddCPreExhaustionGreenBase

open Real
open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.SuperOrliczStationaryBound
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCRenewalAndClimbingCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase

noncomputable section

/-- Explicit shell floor ensuring `c * s < 2 ^ (K - a)` across the pre-exhaustion window. -/
def oddCPreExhaustionFloor (c : ℕ) : ℕ :=
  max 2000 (8 * c)

/-- Good odd-`c` pre-exhaustion seeds on `oddDyadicShell (K + 1)`. -/
def preExhaustionGoodSeedsC (c K : ℕ) : Finset ℕ :=
  if K < 2000 then ∅
  else (oddDyadicShell (K + 1)).filter fun x =>
    ∀ s ∈ preExhaustionWindow K,
      ∃ a ∈ Finset.Icc (2 * s - (s / 5 + 1)) (2 * s + (s / 5 + 1)),
        syrHalvingTupleC c s x ∈ goodDriftSlice s a (s / 5 + 1)

/-- Normalised odd-`c` modular slice Radon-Nikodym density `(3^s * p_{c,s}(a, w)) / q_{c,s}(a)`. -/
def modularSliceDensityC (c : ℤ) (s a : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  let F := canonicalDriftSlice s
  let p := syrTupleJointLawC c s (3 * s + 1)
  if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a

/-- Finite odd-`c` Green pushforward visitation count `∑ s ∈ W, #{x ∈ A : T_{Syr,c}^s(x) = y}`. -/
noncomputable def syrGreenCountC (c : ℕ) (A W : Finset ℕ) (y : ℕ) : ℕ :=
  ∑ s ∈ W, (A.filter (fun x => Nat.iterate (syrOddStepC c) s x = y)).card

/-- Odd-`c` harmonic Radon-Nikodym density `g_{c,K,N}(y) = H_N * y * G_c(y) / (|W| * 2^K)`. -/
noncomputable def syrGreenRNC (c K N : ℕ) (A W : Finset ℕ) (y : ℕ) : ℝ :=
  if y = 0 ∨ W.card = 0 then 0
  else (logNorm N * (y : ℝ) * (syrGreenCountC c A W y : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K)

/-- Odd-`c` uniform-integrability tail `∑_{1 ≤ y ≤ N, g_c(y) > M} g_c(y) / (y * H_N)`. -/
noncomputable def syrGreenUITailC (c K N : ℕ) (A W : Finset ℕ) (M : ℝ) : ℝ :=
  ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
    syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)

/-- Finite weighted odd-`c` Green Super-Orlicz moment on `Finset.Icc 1 N`. -/
noncomputable def syrGreenSuperOrliczMomentC (c r K N : ℕ) (A W : Finset ℕ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N,
    superOrliczPsi r (syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N)

/-! ## 1. Basic Positivity, Nonnegativity, & `mulOddCEquiv` Density Transport -/

lemma oddC_logNorm_pos (N : ℕ) (hN : 1 ≤ N) : 0 < logNorm N := by
  unfold logNorm
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ x ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (x : ℝ) :=
    Finset.single_le_sum (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
      (fun _ _ => by positivity) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  exact lt_of_lt_of_le (by norm_num) h1

lemma oddC_syrGreenRNC_nonneg (c K N : ℕ) (A W : Finset ℕ) (y : ℕ) :
    0 ≤ syrGreenRNC c K N A W y := by
  unfold syrGreenRNC
  split_ifs
  · exact le_rfl
  · have hlog : 0 ≤ logNorm N := by
      unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
    positivity

lemma oddC_driftWeight_nonneg (K s a y : ℕ) : 0 ≤ driftWeight K s a y := by
  unfold driftWeight
  split_ifs
  · have h1 : 0 ≤ logNorm (2 ^ (K + 1) - 1) := by
      unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
    have hq : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity
  · exact le_rfl

lemma modularSliceDensityC_nonneg (c : ℤ) (s a : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ modularSliceDensityC c s a w := by
  unfold modularSliceDensityC
  dsimp only
  split_ifs
  · exact le_rfl
  · have hp : 0 ≤ syrTupleJointLawC c s (3 * s + 1) a w := Finset.sum_nonneg fun _ _ => by positivity
    have hq : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC c s (3 * s + 1)) a :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity

lemma modularSliceDensityC_mul (c : ℤ) (s a : ℕ) (hc : c % 3 ≠ 0) (w : ZMod (3 ^ s)) :
    modularSliceDensityC c s a ((c : ZMod (3 ^ s)) * w) = modularSliceDensity s a w := by
  unfold modularSliceDensityC modularSliceDensity
  dsimp only
  rw [syrSliceQ_odd_c_eq c s (3 * s + 1) a hc (canonicalDriftSlice s),
    syrTupleJointLawC_mul c s (3 * s + 1) a hc w]

/-! ## 2. Odd-`c` Target-Bin Containment, Contraction, & Good-Seed Invariants -/

private lemma five_mul_sq_lt_two_pow (q : ℕ) (hq : 9 ≤ q) :
    5 * q ^ 2 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 5 * (k + 1) ^ 2 ≤ 2 * (5 * k ^ 2) := by
      have : 10 * k + 5 ≤ 5 * k ^ 2 := by nlinarith
      nlinarith
    calc 5 * (k + 1) ^ 2 ≤ 2 * (5 * k ^ 2) := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by rw [← pow_succ']

lemma oddC_syrOddStepC_iter_odd {c x t : ℕ} (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    Nat.iterate (syrOddStepC c) t x % 2 = 1 := by
  induction t generalizing x with
  | zero => exact hodd
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (syrOddStepC_pos hx) (syrOddStepC_odd hx)

theorem oddC_preExhaustion_hit_bin_and_contraction {c K x s : ℕ}
    (hK : oddCPreExhaustionFloor c ≤ K)
    (hx : x ∈ oddDyadicShell (K + 1)) (hs : s ∈ preExhaustionWindow K)
    (ha : (syrHalvingTupleC c s x).sum ∈ canonicalDriftSlice s) :
    let a := (syrHalvingTupleC c s x).sum
    let y := Nat.iterate (syrOddStepC c) s x
    1 ≤ y ∧ y % 2 = 1 ∧ y ≤ x ∧ inHarmonicBin K s a y := by
  intro a y
  have hK2000 : 2000 ≤ K := le_trans (le_max_left _ _) hK
  have hK8c : 8 * c ≤ K := le_trans (le_max_right _ _) hK
  have hK_not : ¬ K < 2000 := by omega
  simp only [preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs
  have ha_flt := Finset.mem_filter.mp ha
  have h7s : 7 * s ≤ 4 * a := ha_flt.2.1
  have h4a : 4 * a ≤ 9 * s := ha_flt.2.2
  have hx_flt := Finset.mem_filter.mp hx
  have hx_ico := Finset.mem_Ico.mp hx_flt.1
  simp only [Nat.add_sub_cancel] at hx_ico
  have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow K 2 (by decide)) hx_ico.1
  have hy_pos : 1 ≤ y := syrOddStepC_iter_pos hx_pos
  have hy_odd : y % 2 = 1 := oddC_syrOddStepC_iter_odd hx_pos hx_flt.2
  have haff : 2 ^ a * y = 3 ^ s * x + syracuseTupleCC c (syrHalvingTupleC c s x) :=
    syracuse_tuple_affine_eq_c c s x hx_pos
  have ha_le_K : a ≤ K := by omega
  have hcs_lt : c * s < 2 ^ (K - a) := by
    let q : ℕ := K / 4
    have hq_ge : 9 ≤ q := by dsimp [q]; omega
    have hq_le : q ≤ K - a := by dsimp [q]; omega
    have hc_le : c ≤ q := by dsimp [q]; omega
    have hs_le : s ≤ 5 * q := by dsimp [q]; omega
    calc c * s ≤ q * (5 * q) := Nat.mul_le_mul hc_le hs_le
      _ = 5 * q ^ 2 := by ring
      _ < 2 ^ q := five_mul_sq_lt_two_pow q hq_ge
      _ ≤ 2 ^ (K - a) := Nat.pow_le_pow_right (by decide) hq_le
  have hC_lt : syracuseTupleCC c (syrHalvingTupleC c s x) < 3 ^ s * 2 ^ K := by
    unfold syracuseTupleCC
    have hC_le := syracuseTupleC_le_len_mul_pow (syrHalvingTupleC c s x)
    rw [syrHalvingTupleC_length] at hC_le
    calc c * syracuseTupleC (syrHalvingTupleC c s x)
        ≤ c * (s * 3 ^ s * 2 ^ a) := Nat.mul_le_mul_left c hC_le
      _ = (c * s) * 3 ^ s * 2 ^ a := by ring
      _ < 2 ^ (K - a) * 3 ^ s * 2 ^ a :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_right hcs_lt (by positivity)) (by positivity)
      _ = 3 ^ s * 2 ^ K := by
          rw [mul_comm (2 ^ (K - a)) (3 ^ s), mul_assoc, ← pow_add, Nat.sub_add_cancel ha_le_K]
  have h23_le : 2 * 3 ^ s ≤ 2 ^ a := by
    have h5 : (2 * 3 ^ s) ^ 5 ≤ (2 ^ a) ^ 5 := by
      calc (2 * 3 ^ s) ^ 5 = 2 ^ 5 * (3 ^ 5) ^ s := by
            rw [mul_pow, ← pow_mul, mul_comm s 5, pow_mul]
        _ ≤ 2 ^ 5 * (2 ^ 8) ^ s :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) s)
        _ = 2 ^ (8 * s + 5) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (5 * a) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ a) ^ 5 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h5
  have hy_le_x : y ≤ x := by
    have hmul : 2 ^ a * y ≤ 2 ^ a * x :=
      calc 2 ^ a * y = 3 ^ s * x + syracuseTupleCC c (syrHalvingTupleC c s x) := haff
        _ ≤ 3 ^ s * x + 3 ^ s * 2 ^ K := Nat.add_le_add_left hC_lt.le _
        _ ≤ 3 ^ s * x + 3 ^ s * x := Nat.add_le_add_left (Nat.mul_le_mul_left _ hx_ico.1) _
        _ = (2 * 3 ^ s) * x := by ring
        _ ≤ 2 ^ a * x := Nat.mul_le_mul_right x h23_le
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have h2K : 2 ^ a * 2 ^ (K - a) = 2 ^ K := by
    rw [← pow_add, Nat.add_sub_cancel' ha_le_K]
  have hlo : 3 ^ s * 2 ^ (K - a) ≤ y := by
    have hmul : 2 ^ a * (3 ^ s * 2 ^ (K - a)) ≤ 2 ^ a * y := by
      calc 2 ^ a * (3 ^ s * 2 ^ (K - a)) = 3 ^ s * 2 ^ K := by rw [← h2K]; ring
        _ ≤ 3 ^ s * x := Nat.mul_le_mul_left _ hx_ico.1
        _ ≤ 3 ^ s * x + syracuseTupleCC c (syrHalvingTupleC c s x) := Nat.le_add_right _ _
        _ = 2 ^ a * y := haff.symm
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hhi : y < 4 * 3 ^ s * 2 ^ (K - a) := by
    have hmul : 2 ^ a * y < 2 ^ a * (4 * 3 ^ s * 2 ^ (K - a)) := by
      calc 2 ^ a * y = 3 ^ s * x + syracuseTupleCC c (syrHalvingTupleC c s x) := haff
        _ < 3 ^ s * 2 ^ (K + 1) + 3 ^ s * 2 ^ K :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hx_ico.2 (by positivity)) hC_lt
        _ = 3 * 3 ^ s * 2 ^ K := by rw [pow_succ]; ring
        _ < 4 * 3 ^ s * 2 ^ K := by
            have : 0 < 3 ^ s * 2 ^ K := by positivity
            linarith
        _ = 2 ^ a * (4 * 3 ^ s * 2 ^ (K - a)) := by rw [← h2K]; ring
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ a)).mp hmul
  exact ⟨hy_pos, hy_odd, hy_le_x, hlo, hhi⟩

lemma oddC_mem_canonical_of_goodSeeds {c K x s : ℕ} (hK : 2000 ≤ K)
    (hx : x ∈ preExhaustionGoodSeedsC c K) (hs : s ∈ preExhaustionWindow K) :
    x ∈ oddDyadicShell (K + 1) ∧ (syrHalvingTupleC c s x).sum ∈ canonicalDriftSlice s := by
  have hK_not : ¬ K < 2000 := by omega
  simp only [preExhaustionGoodSeedsC, hK_not, ↓reduceIte, Finset.mem_filter] at hx
  have hs_mem := hs
  simp only [preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
  obtain ⟨a, ha_icc, hgood⟩ := hx.2 s hs
  rw [Finset.mem_Icc] at ha_icc
  have hsum_eq : (syrHalvingTupleC c s x).sum = a := (Finset.mem_filter.mp hgood).2.1
  refine ⟨hx.1, ?_⟩
  rw [hsum_eq, canonicalDriftSlice, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by omega, by omega⟩

theorem preExhaustionGoodSeedsC_invariants {c K : ℕ} (hK : oddCPreExhaustionFloor c ≤ K) :
    (preExhaustionWindow K).Nonempty ∧
      preExhaustionGoodSeedsC c K ⊆ oddDyadicShell (K + 1) ∧
      ∀ x ∈ preExhaustionGoodSeedsC c K, ∀ s ∈ preExhaustionWindow K,
        Nat.iterate (syrOddStepC c) s x ≤ x := by
  have hK2000 : 2000 ≤ K := le_trans (le_max_left _ _) hK
  have hlt : ¬ K < 2000 := by omega
  have hW_ne : (preExhaustionWindow K).Nonempty := by
    simp only [preExhaustionWindow, hlt, ↓reduceIte]
    exact ⟨K / 10, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsub : preExhaustionGoodSeedsC c K ⊆ oddDyadicShell (K + 1) := by
    simp only [preExhaustionGoodSeedsC, hlt, ↓reduceIte]
    exact Finset.filter_subset _ _
  refine ⟨hW_ne, hsub, fun x hx s hs => ?_⟩
  obtain ⟨hx_sh, ha_can⟩ := oddC_mem_canonical_of_goodSeeds hK2000 hx hs
  exact (oddC_preExhaustion_hit_bin_and_contraction hK hx_sh hs ha_can).2.2.1

/-! ## 3. Exact Odd-`c` Chernoff Transfer & Remainder Bound -/

theorem oddDyadicShell_syrHalvingTupleC_symmetric_chernoff_tail
    {c : ℕ} (hc_odd : c % 2 = 1) (K t m : ℕ) (hK : 1 ≤ K) (hm : 2 ≤ m)
    (hhorizon : 2 * t + (t / m + 1) ≤ K - 1) :
    let B := t / m + 1
    (((oddDyadicShell (K + 1)).filter
        (fun x => ¬ ∃ a ∈ Finset.Icc (2 * t - B) (2 * t + B),
          syrHalvingTupleC c t x ∈ goodDriftSlice t a B)).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * (((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * m))) := by
  intro B
  let S := oddDyadicShell (K + 1)
  let G : Finset (List ℕ) :=
    (Finset.Icc (2 * t - B) (2 * t + B)).biUnion (fun a => goodDriftSlice t a B)
  have hgood_iff : ∀ (ks : List ℕ),
      (∃ a ∈ Finset.Icc (2 * t - B) (2 * t + B), ks ∈ goodDriftSlice t a B) ↔ ks ∈ G := by
    intro ks; simp [G]
  have hks_spec : ∀ ks ∈ G, ks.length = t ∧ ks.sum ≤ K - 1 := by
    intro ks hks
    rcases Finset.mem_biUnion.mp hks with ⟨a, ha, hgd⟩
    have ha_hi : a ≤ 2 * t + B := (Finset.mem_Icc.mp ha).2
    have hflt := Finset.mem_filter.mp hgd
    have hmem := (posTuplesLe_mem_iff t a ks).mp hflt.1
    exact ⟨hmem.1, by rw [hflt.2.1]; omega⟩
  have hcard_good_eq :
      (S.filter (fun x => syrHalvingTupleC c t x ∈ G)).card =
        (S.filter (fun x => syrHalvingTuple t x ∈ G)).card := by
    have hsplit_c : (S.filter (fun x => syrHalvingTupleC c t x ∈ G)).card =
        ∑ ks ∈ G, (S.filter (fun x => syrHalvingTupleC c t x = ks)).card := by
      have heq : S.filter (fun x => syrHalvingTupleC c t x ∈ G) =
          G.biUnion (fun ks => S.filter (fun x => syrHalvingTupleC c t x = ks)) := by
        ext x; simp [and_comm]
      rw [heq, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    have hsplit_1 : (S.filter (fun x => syrHalvingTuple t x ∈ G)).card =
        ∑ ks ∈ G, (S.filter (fun x => syrHalvingTuple t x = ks)).card := by
      have heq : S.filter (fun x => syrHalvingTuple t x ∈ G) =
          G.biUnion (fun ks => S.filter (fun x => syrHalvingTuple t x = ks)) := by
        ext x; simp [and_comm]
      rw [heq, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsplit_c, hsplit_1]
    refine Finset.sum_congr rfl fun ks hks => ?_
    obtain ⟨hlen, hsum⟩ := hks_spec ks hks
    have htr := oddDyadicShell_syrHalvingTupleC_card_eq hc_odd hK ks hsum
    simpa [S, hlen] using htr
  have hcomp_c := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => syrHalvingTupleC c t x ∈ G)
  have hcomp_1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => syrHalvingTuple t x ∈ G)
  have hcard_bad_eq :
      (S.filter (fun x => ¬ ∃ a ∈ Finset.Icc (2 * t - B) (2 * t + B),
        syrHalvingTupleC c t x ∈ goodDriftSlice t a B)).card =
      (S.filter (fun x => ¬ ∃ a ∈ Finset.Icc (2 * t - B) (2 * t + B),
        syrHalvingTuple t x ∈ goodDriftSlice t a B)).card := by
    simp_rw [hgood_iff]
    omega
  rw [hcard_bad_eq]
  exact oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail K t m hK hm hhorizon

theorem preExhaustion_shell_remainder_exp_bound_c {c K : ℕ} (hc_odd : c % 2 = 1) (hK : 2000 ≤ K) :
    ((oddDyadicShell (K + 1) \ preExhaustionGoodSeedsC c K).card : ℝ) / (2 : ℝ) ^ K ≤
      (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) := by
  have hK_not : ¬ K < 2000 := by omega
  let S := oddDyadicShell (K + 1)
  let W := preExhaustionWindow K
  let badAt : ℕ → Finset ℕ := fun s => S.filter fun x =>
    ¬ ∃ a ∈ Finset.Icc (2 * s - (s / 5 + 1)) (2 * s + (s / 5 + 1)),
      syrHalvingTupleC c s x ∈ goodDriftSlice s a (s / 5 + 1)
  have hsdiff_sub : S \ preExhaustionGoodSeedsC c K ⊆ W.biUnion badAt := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    simp only [preExhaustionGoodSeedsC, hK_not, ↓reduceIte, Finset.mem_filter] at hx
    by_contra hnone
    apply hx.2
    refine ⟨hx.1, fun s hs => ?_⟩
    by_contra hbad
    exact hnone (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hx.1, hbad⟩⟩)
  have hS_card_le : (S.card : ℝ) ≤ (2 : ℝ) ^ K := by
    have hc : S.card = 2 ^ (K - 1) := oddDyadicShell_card_local (k := K + 1) (by omega)
    have hle : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (hc.trans_le hle)
  have hbad_term : ∀ s ∈ W, ((badAt s).card : ℝ) ≤
      (2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000)) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    have hch := oddDyadicShell_syrHalvingTupleC_symmetric_chernoff_tail hc_odd K s 5 (by omega)
      (by decide) (by omega)
    have hpow_ge : (2 : ℝ) ^ (K / 2000) ≤ (2 : ℝ) ^ ((s / 5 + 1) / (8 * 5)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hs2_le : ((s + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show s + 2 ≤ K by omega)
    calc ((badAt s).card : ℝ)
        ≤ (S.card : ℝ) * (((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / 5 + 1) / (8 * 5))) := by
          simpa [S, badAt] using hch
      _ ≤ (2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000)) :=
          mul_le_mul hS_card_le
            (div_le_div₀ (by positivity) hs2_le (by positivity) hpow_ge)
            (by positivity) (by positivity)
  have hW_card_le : (W.card : ℝ) ≤ (K : ℝ) := by
    have hc : W.card ≤ K := by
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Nat.card_Icc]; omega
    exact_mod_cast hc
  have h1 : ((S \ preExhaustionGoodSeedsC c K).card : ℝ) ≤ ∑ s ∈ W, ((badAt s).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
  have h2 : ∑ s ∈ W, ((badAt s).card : ℝ) ≤
      (W.card : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) := by
    calc ∑ s ∈ W, ((badAt s).card : ℝ)
        ≤ ∑ _s ∈ W, (2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000)) :=
          Finset.sum_le_sum hbad_term
      _ = (W.card : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  calc ((S \ preExhaustionGoodSeedsC c K).card : ℝ)
      ≤ (W.card : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) := h1.trans h2
    _ ≤ (K : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) :=
        mul_le_mul_of_nonneg_right hW_card_le (by positivity)
    _ = ((K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000)) * (2 : ℝ) ^ K := by ring

/-! ## 4. Odd-`c` `InjOn` Preimage Bound, Green Drift Domination, & Tauberian Bound -/

theorem shell_preimage_card_le_jointLawC {c : ℕ} (hc_odd : c % 2 = 1)
    (K s M a y : ℕ) (hs : 1 ≤ s) (ha : a ≤ M) :
    ((((oddDyadicShell (K + 1)).filter
        (fun x => (syrHalvingTupleC c s x).sum = a ∧
          Nat.iterate (syrOddStepC c) s x = y)).card : ℝ)) ≤
      (2 : ℝ) ^ a * syrTupleJointLawC (c : ℤ) s M a (y : ZMod (3 ^ s)) := by
  let Pre := (oddDyadicShell (K + 1)).filter
    (fun x => (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y)
  let Tgt := (posTuplesLe s M).filter
    (fun ks => ks.sum = a ∧ foldSyrZModC (c : ℤ) s ks 0 = (y : ZMod (3 ^ s)))
  have hmaps : Set.MapsTo (syrHalvingTupleC c s) (Pre : Set ℕ) (Tgt : Set (List ℕ)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_sh, hsum, hy_eq⟩
    rcases Finset.mem_filter.mp hx_sh with ⟨hx_ico, hx_odd⟩
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ 2 (by decide)) (Finset.mem_Ico.mp hx_ico).1
    refine Finset.mem_filter.mpr ⟨(posTuplesLe_mem_iff s M _).mpr
      ⟨syrHalvingTupleC_length c s x, syrHalvingTupleC_pos hc_odd hx_pos hx_odd, hsum ▸ ha⟩,
      hsum, ?_⟩
    have hfold := syrOddStepC_iter_eq_foldSyrZModC hc_odd s hs s x hx_pos hx_odd
    rw [hy_eq, foldSyrZModC_eq_zero_seed (c : ℤ) s _ (syrHalvingTupleC_length c s x) (x : ZMod (3 ^ s))] at hfold
    exact hfold.symm
  have hinj : Set.InjOn (syrHalvingTupleC c s) (Pre : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ htuple
    rcases Finset.mem_filter.mp hx₁ with ⟨hx₁_sh, hsum₁, hy₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx₂_sh, hsum₂, hy₂⟩
    have hx₁_pos : 1 ≤ x₁ := le_trans (Nat.one_le_pow _ 2 (by decide))
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁_sh).1).1
    have hx₂_pos : 1 ≤ x₂ := le_trans (Nat.one_le_pow _ 2 (by decide))
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂_sh).1).1
    have haff₁ := syracuse_tuple_affine_eq_c c s x₁ hx₁_pos
    have haff₂ := syracuse_tuple_affine_eq_c c s x₂ hx₂_pos
    rw [hsum₁, htuple, hy₁] at haff₁
    rw [hsum₂, hy₂] at haff₂
    have h3 : 3 ^ s * x₁ = 3 ^ s * x₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ s) h3
  have hcard : (Pre.card : ℝ) ≤ (Tgt.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card_of_injOn (syrHalvingTupleC c s) hmaps hinj
  have hlaw : syrTupleJointLawC (c : ℤ) s M a (y : ZMod (3 ^ s)) =
      (Tgt.card : ℝ) * (1 / 2 : ℝ) ^ a := by
    unfold syrTupleJointLawC
    change (∑ ks ∈ Tgt, (1 / 2 : ℝ) ^ ks.sum) = _
    rw [Finset.sum_congr rfl (fun ks hks => show (1 / 2 : ℝ) ^ ks.sum = (1 / 2 : ℝ) ^ a by
      rw [(Finset.mem_filter.mp hks).2.1]), Finset.sum_const, nsmul_eq_mul]
  rw [hlaw, show (2 : ℝ) ^ a * ((Tgt.card : ℝ) * (1 / 2 : ℝ) ^ a) =
    (Tgt.card : ℝ) * ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) by ring, ← mul_pow,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, mul_one]
  exact hcard

theorem preOrlicz_syrGreenRNC_le_drift_sum {c K y : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hK : oddCPreExhaustionFloor c ≤ K) (hy1 : 1 ≤ y) :
    let N := 2 ^ (K + 1) - 1
    let A := preExhaustionGoodSeedsC c K
    let W := preExhaustionWindow K
    syrGreenRNC c K N A W y ≤
      ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
        driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) := by
  intro N A W
  have hK2000 : 2000 ≤ K := le_trans (le_max_left _ _) hK
  have hK_not : ¬ K < 2000 := by omega
  have hinv := preExhaustionGoodSeedsC_invariants (c := c) hK
  have hW_ne : W.Nonempty := hinv.1
  have hW_card_ne : W.card ≠ 0 := (Finset.card_pos.mpr hW_ne).ne'
  have hy_ne : y ≠ 0 := by omega
  have hLN_nn : 0 ≤ logNorm N := by
    unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
  have hc3Z : (c : ℤ) % 3 ≠ 0 := by omega
  unfold syrGreenRNC
  simp only [hy_ne, hW_card_ne, or_self, ↓reduceIte]
  have hrow : ∀ s ∈ W,
      (logNorm N * (y : ℝ) *
        ((A.filter (fun x => Nat.iterate (syrOddStepC c) s x = y)).card : ℝ)) /
        ((W.card : ℝ) * (2 : ℝ) ^ K) ≤
      ∑ a ∈ canonicalDriftSlice s,
        driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    have hs1 : 1 ≤ s := by omega
    let F := canonicalDriftSlice s
    let p := syrTupleJointLawC (c : ℤ) s (3 * s + 1)
    have hpart : (A.filter (fun x => Nat.iterate (syrOddStepC c) s x = y)).card =
        ∑ a ∈ F, (A.filter (fun x =>
          (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y)).card := by
      have heq : A.filter (fun x => Nat.iterate (syrOddStepC c) s x = y) =
          F.biUnion (fun a => A.filter (fun x =>
            (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxA, hy_eq⟩
          exact ⟨(syrHalvingTupleC c s x).sum, (oddC_mem_canonical_of_goodSeeds hK2000 hxA hs).2,
            hxA, rfl, hy_eq⟩
        · rintro ⟨_, _, hxA, _, hy_eq⟩
          exact ⟨hxA, hy_eq⟩
      rw [heq, Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne (((Finset.mem_filter.mp hx₁).2.1).symm.trans (Finset.mem_filter.mp hx₂).2.1)
    rw [hpart, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun a haF => ?_
    have ha_flt := Finset.mem_filter.mp haF
    have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
    have h4a : 4 * a ≤ 9 * s := ha_flt.2.2
    have haK : a ≤ K := by omega
    by_cases hbin : inHarmonicBin K s a y
    · have hsub_sh : A.filter (fun x =>
          (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y) ⊆
          (oddDyadicShell (K + 1)).filter (fun x =>
            (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxA, hrest⟩
        exact Finset.mem_filter.mpr
          ⟨(oddC_mem_canonical_of_goodSeeds hK2000 hxA hs).1, hrest⟩
      have hpre : ((A.filter (fun x =>
          (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y)).card : ℝ) ≤
          (2 : ℝ) ^ a * p a (y : ZMod (3 ^ s)) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub_sh)
          (shell_preimage_card_le_jointLawC hc_odd K s (3 * s + 1) a y hs1 haM)
      have hq_eq : syrSliceQ s F p a =
          syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a :=
        syrSliceQ_odd_c_eq (c : ℤ) s (3 * s + 1) a hc3Z F
      have hp_id : p a (y : ZMod (3 ^ s)) =
          (syrSliceQ s F p a / (3 : ℝ) ^ s) * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) := by
        unfold modularSliceDensityC
        change p a (y : ZMod (3 ^ s)) =
          (syrSliceQ s F p a / (3 : ℝ) ^ s) *
            (if syrSliceQ s F p a = 0 then 0
              else (3 : ℝ) ^ s * p a (y : ZMod (3 ^ s)) / syrSliceQ s F p a)
        by_cases hq0 : syrSliceQ s F p a = 0
        · simp only [hq0, ↓reduceIte, mul_zero]
          have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
          have hsum0 : ∑ w : ZMod (3 ^ s), p a w = 0 := hq0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity).mp hsum0 _ (Finset.mem_univ _)
        · simp only [hq0, ↓reduceIte]
          field_simp [hq0, show (3 : ℝ) ^ s ≠ 0 by positivity]
      have hy_lt : (y : ℝ) ≤ 4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a) := by
        have hlt := hbin.2
        exact_mod_cast hlt.le
      have h2K : (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ a = (2 : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel haK]
      unfold driftWeight
      simp only [hbin, ↓reduceIte]
      rw [← hq_eq]
      calc (logNorm N * (y : ℝ) * ((A.filter (fun x =>
              (syrHalvingTupleC c s x).sum = a ∧
                Nat.iterate (syrOddStepC c) s x = y)).card : ℝ)) /
              ((W.card : ℝ) * (2 : ℝ) ^ K)
          ≤ (logNorm N * (4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) *
              ((2 : ℝ) ^ a * p a (y : ZMod (3 ^ s)))) /
              ((W.card : ℝ) * (2 : ℝ) ^ K) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hy_lt hLN_nn) hpre
              (by positivity) (by positivity)
        _ = ((4 * logNorm N / (W.card : ℝ)) * syrSliceQ s F p a) *
              modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) := by
            rw [hp_id]
            have h3ne : (3 : ℝ) ^ s ≠ 0 := by positivity
            have h2ne : (2 : ℝ) ^ K ≠ 0 := by positivity
            calc (logNorm N * (4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) *
                  ((2 : ℝ) ^ a * ((syrSliceQ s F p a / (3 : ℝ) ^ s) *
                    modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))))) /
                  ((W.card : ℝ) * (2 : ℝ) ^ K)
                = (4 * logNorm N * syrSliceQ s F p a *
                    modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) *
                    ((3 : ℝ) ^ s / (3 : ℝ) ^ s) *
                    (((2 : ℝ) ^ (K - a) * (2 : ℝ) ^ a) / (2 : ℝ) ^ K)) / (W.card : ℝ) := by ring
              _ = ((4 * logNorm N / (W.card : ℝ)) * syrSliceQ s F p a) *
                    modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) := by
                  rw [div_self h3ne, h2K, div_self h2ne]; ring
    · have hempty : A.filter (fun x =>
          (syrHalvingTupleC c s x).sum = a ∧ Nat.iterate (syrOddStepC c) s x = y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxA, hsum, hy_eq⟩
        obtain ⟨hx_sh, ha_can⟩ := oddC_mem_canonical_of_goodSeeds hK2000 hxA hs
        have hhit := (oddC_preExhaustion_hit_bin_and_contraction hK hx_sh hs ha_can).2.2.2
        rw [hsum, hy_eq] at hhit
        exact hbin hhit
      rw [hempty, Finset.card_empty]
      unfold driftWeight
      simp [hbin]
  unfold syrGreenCountC
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum hrow

private lemma oddC_green_pushforward_identity (E : Set ℕ) (c K N : ℕ) (A W : Finset ℕ)
    (hN : 1 ≤ N) (hW : W.Nonempty) :
    ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) =
      (∑ s ∈ W,
        ((A.filter (fun x => Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N ∧
          Nat.iterate (syrOddStepC c) s x ∈ E)).card : ℝ)) /
        ((W.card : ℝ) * (2 : ℝ) ^ K) := by
  have hLN_pos : 0 < logNorm N := oddC_logNorm_pos N hN
  have hW_ne : W.card ≠ 0 := (Finset.card_pos.mpr hW).ne'
  have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (· ∈ E),
      syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) =
        (syrGreenCountC c A W y : ℝ) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hy_ne : y ≠ 0 := by omega
    have hyR_ne : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy_ne
    unfold syrGreenRNC
    simp only [hy_ne, hW_ne, or_self, ↓reduceIte]
    field_simp [hLN_pos.ne', hyR_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  unfold syrGreenCountC
  simp_rw [Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcard_eq : ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E),
      (A.filter (fun x => Nat.iterate (syrOddStepC c) s x = y)).card =
      (A.filter (fun x => Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N ∧
        Nat.iterate (syrOddStepC c) s x ∈ E)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hyI, hyE⟩, hxA, hxy⟩
        exact ⟨hxA, hxy ▸ hyI, hxy ▸ hyE⟩
      · rintro ⟨hxA, hI, hE⟩
        exact ⟨Nat.iterate (syrOddStepC c) s x, ⟨hI, hE⟩, hxA, rfl⟩
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  exact_mod_cast hcard_eq

/-- Odd-`c` dynamical Tauberian inequality on `oddDyadicShell (K + 1)`. -/
theorem oddC_green_odd_shell_tauberian_bound {c : ℕ} (hc_odd : c % 2 = 1)
    (g : ℕ → ℝ) (hg : Monotone g) (K : ℕ) (hK : 1 ≤ K)
    (A W : Finset ℕ) (hW : W.Nonempty) (hsub : A ⊆ oddDyadicShell (K + 1))
    (hnoninc : ∀ x ∈ A, ∀ s ∈ W, Nat.iterate (syrOddStepC c) s x ≤ x)
    (M : ℝ) (hM : 0 < M) :
    let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g
    let N := 2 ^ (K + 1) - 1
    (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
      M * logDensityAt E N + syrGreenUITailC c K N A W M +
        (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K) := by
  intro E N
  have hN_ge1 : 1 ≤ N := by
    have h1 : 2 ^ 2 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    dsimp [N]; omega
  have hLN_pos : 0 < logNorm N := oddC_logNorm_pos N hN_ge1
  have hE_eq : E = OddCFixedFloorCheckpointCore.collatzExceptionalSetC c g :=
    collatzExceptionalSetC_natCast_eq c g
  have hpart_odd : ((oddDyadicShell (K + 1)).filter (· ∈ E)).card ≤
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
  have hpart_R : (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
      ((A.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K +
        (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K) := by
    have hnatR : (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) ≤
        ((A.filter (· ∈ E)).card : ℝ) + ((oddDyadicShell (K + 1) \ A).card : ℝ) := by
      exact_mod_cast hpart_odd
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnatR (by positivity)
  have hA_push : ((A.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
      ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) := by
    rw [oddC_green_pushforward_identity E c K N A W hN_ge1 hW]
    have hs_le : ∀ s ∈ W, (A.filter (· ∈ E)).card ≤
        (A.filter (fun x => Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N ∧
          Nat.iterate (syrOddStepC c) s x ∈ E)).card := by
      intro s hs
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter] at hx ⊢
      have hx_odd : x ∈ oddDyadicShell (K + 1) := hsub hx.1
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hx_odd
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow K 2 (by decide)) hx_odd.1.1
      have hxs : Nat.iterate (syrOddStepC c) s x ≤ x := hnoninc x hx.1 s hs
      have hstep_ge1 : 1 ≤ Nat.iterate (syrOddStepC c) s x := syrOddStepC_iter_pos hx1
      have hstep_Icc : Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨hstep_ge1, by dsimp [N]; omega⟩
      have hxE : x ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c g := hE_eq ▸ hx.2
      have hmin_le : collatzOrbitMinC c x ≤ collatzOrbitMinC c (Nat.iterate (syrOddStepC c) s x) :=
        collatzOrbitMinC_le_syrOddStepC_iter hc_odd s x hx1 hx_odd.2
      have hmin_R : (collatzOrbitMinC c x : ℝ) ≤
          (collatzOrbitMinC c (Nat.iterate (syrOddStepC c) s x) : ℝ) := by exact_mod_cast hmin_le
      have hyE : Nat.iterate (syrOddStepC c) s x ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c g :=
        ⟨hstep_ge1, by linarith [hg hxs, hxE.2]⟩
      exact ⟨hx.1, hstep_Icc, hE_eq.symm ▸ hyE⟩
    have hsum_le : (W.card : ℝ) * ((A.filter (· ∈ E)).card : ℝ) ≤
        ∑ s ∈ W, ((A.filter (fun x => Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N ∧
          Nat.iterate (syrOddStepC c) s x ∈ E)).card : ℝ) := by
      have hnat : W.card * (A.filter (· ∈ E)).card ≤
          ∑ s ∈ W, (A.filter (fun x => Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N ∧
            Nat.iterate (syrOddStepC c) s x ∈ E)).card := by
        calc W.card * (A.filter (· ∈ E)).card = ∑ _s ∈ W, (A.filter (· ∈ E)).card := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hs_le
      exact_mod_cast hnat
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
    calc ((A.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K
        = ((W.card : ℝ) * ((A.filter (· ∈ E)).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
          field_simp [hW_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hsum_le (by positivity)
  have hsplit :
      ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) ≤
        M * logDensityAt E N + syrGreenUITailC c K N A W M := by
    let F_E := (Finset.Icc 1 N).filter (· ∈ E)
    have hpt : ∀ y ∈ F_E, syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) ≤
        M * (1 / ((y : ℝ) * logNorm N)) +
          if M < syrGreenRNC c K N A W y then
            syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) else 0 := by
      intro y hy
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos (Nat.cast_pos.mpr hy1) hLN_pos
      by_cases hgt : M < syrGreenRNC c K N A W y
      · simp only [hgt, ↓reduceIte]
        have : 0 ≤ M * (1 / ((y : ℝ) * logNorm N)) := by positivity
        linarith
      · simp only [hgt, ↓reduceIte, add_zero]
        have hle : syrGreenRNC c K N A W y ≤ M := le_of_not_gt hgt
        calc syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)
            ≤ M / ((y : ℝ) * logNorm N) := div_le_div_of_nonneg_right hle hden_pos.le
          _ = M * (1 / ((y : ℝ) * logNorm N)) := by ring
    have hsum1 : ∑ y ∈ F_E, M * (1 / ((y : ℝ) * logNorm N)) = M * logDensityAt E N := by
      rw [← Finset.mul_sum]
      congr 1
      unfold logDensityAt logWeight
      have hico : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext y; simp
      rw [hico, Finset.sum_div, Finset.sum_filter (s := Finset.Icc 1 N)]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyE : y ∈ E
      · simp [hyE]; ring
      · simp [hyE]
    have hsum2 : ∑ y ∈ F_E,
        (if M < syrGreenRNC c K N A W y then
          syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) else 0) ≤
        syrGreenUITailC c K N A W M := by
      unfold syrGreenUITailC
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
      · have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
        have hnn := oddC_syrGreenRNC_nonneg c K N A W y
        exact div_nonneg hnn (by positivity)
    calc ∑ y ∈ F_E, syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)
        ≤ ∑ y ∈ F_E, (M * (1 / ((y : ℝ) * logNorm N)) +
            if M < syrGreenRNC c K N A W y then
              syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ y ∈ F_E, M * (1 / ((y : ℝ) * logNorm N))) +
            ∑ y ∈ F_E, (if M < syrGreenRNC c K N A W y then
              syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) else 0) :=
          Finset.sum_add_distrib
      _ ≤ M * logDensityAt E N + syrGreenUITailC c K N A W M := by
          rw [hsum1]; linarith
  linarith

end
end PostTaoBridge.OddCPreExhaustionGreenBase

/- APAF Bioinformatics | OddCPreExhaustionGreenBase.lean | Approved | 2026-12-26 -/
