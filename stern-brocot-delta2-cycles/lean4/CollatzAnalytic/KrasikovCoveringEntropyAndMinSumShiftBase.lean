/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovHalvingChainEntryBandBase

/-!
# Positive-Integer Compositions, `S_min_X` Halving Shift & Non-Wieferich `x_last` (`SB #681` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
combinatorial and arithmetic foundations across all odd primes `p ≥ 3` and levels `M ≥ 1`:

1. **Positive-integer compositions (`posComp M S`) and exact stars-and-bars cardinality:**
   Defines `posComp M S` (`v : Fin M → ℕ` with `1 ≤ v i` and `∑ v i = S`) and proves via the
   Pascal recurrence `(posComp M S).card = Nat.choose (S - 1) (M - 1)` for all `1 ≤ M ≤ S`,
   plus the cumulative hockey-stick identity `∑ s ∈ Icc M S, Nat.choose (s - 1) (M - 1) = Nat.choose S M`.
2. **Exact `X_M(S)` Syracuse composition-sum map (`compToX`, `xSlice`):**
   Matches `oracle_w17a.py` identically via the recursion
   `X_{M+1}(v, a) = 2^{-a} * (1 + p * X_M(v)) mod p^{M+1}`, proving `xSlice p M S ⊆ coprimeModP p M`,
   `(xSlice p M S).card ≤ Nat.choose (S - 1) (M - 1)`, `(cumXSlice p M S).card ≤ Nat.choose S M`,
   and full reachability onto `coprimeModP p M` for all non-Wieferich primitive-root odd primes.
3. **Exact `S_min_X` halving-shift identity & entry-band global-maximum confinement:**
   Proves `y ∈ xSlice p M (S + 1) ↔ mul2PowP p M 1 y ∈ xSlice p M S` whenever `2 * y ≢ 1 (mod p)`,
   derives `sMinX p M y = sMinX p M (mul2PowP p M 1 y) + 1`, and confines the global maximum of
   `sMinX p M` to `entryBand p 1 M` (`x ≡ 1 mod p`) for non-Wieferich primitive-root odd primes.
4. **Non-Wieferich `mod p^2` `x_last` witness lemma:**
   For every non-Wieferich odd prime (`2^d ≢ 1 mod p^2`, `d = ord_p(2)`), any `x ∈ coprimeModP p (1 + M + 1)`
   satisfying `2^d * x ≡ 1 (mod p^2)` lies in `entryBand p 1 (1 + M + 1)`, has `p^2 ∣ (2^d * x - 1)`,
   misses `oddChildLevel2Shell p 1 (1 + M)` at step `d - 1`, and reaches the shell at step `2d - 1`
   with exact density scaling `2^{-(2d - 1) α}` plugging directly into `SB #680`.
-/

namespace CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase

/-! ## 1. Positive-Integer Compositions & Stars-and-Bars Cardinality -/

/-- Positive-integer compositions of `S` into `M` parts (`v : Fin M → ℕ`, `1 ≤ v i`, `∑ v i = S`). -/
def posComp (M S : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset (fun _ : Fin M => Finset.Icc 1 S)).filter (fun v => ∑ i, v i = S)

lemma mem_posComp_iff {M S : ℕ} {v : Fin M → ℕ} :
    v ∈ posComp M S ↔ (∀ i : Fin M, 1 ≤ v i) ∧ ∑ i : Fin M, v i = S := by
  simp only [posComp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hb, hs⟩ => ⟨fun i => (hb i).1, hs⟩, fun ⟨h1, hs⟩ => ⟨fun i => ⟨h1 i, ?_⟩, hs⟩⟩
  have hle : v i ≤ ∑ j : Fin M, v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma posComp_eq_empty_of_lt {M S : ℕ} (hlt : S < M) : posComp M S = ∅ := by
  ext v; simp only [mem_posComp_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h1, hs⟩
  have hge : M ≤ ∑ i : Fin M, v i :=
    calc M = ∑ _i : Fin M, 1 := by simp
      _ ≤ ∑ i : Fin M, v i := Finset.sum_le_sum fun i _ => h1 i
  omega

lemma posComp_one_card {S : ℕ} (hS : 1 ≤ S) : (posComp 1 S).card = 1 := by
  have heq : posComp 1 S = {fun _ => S} := by
    ext v; simp only [mem_posComp_iff, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun ⟨_, hs⟩ => funext fun i => by simpa [Fin.eq_zero i] using hs,
      fun h => by subst h; exact ⟨fun _ => hS, rfl⟩⟩
  rw [heq, Finset.card_singleton]

private lemma posComp_succ_succ_eq_union (M S : ℕ) :
    posComp (M + 2) (S + 1) =
      (posComp (M + 1) S).image (Fin.cons 1) ∪
      (posComp (M + 2) S).image (fun w => Function.update w 0 (w 0 + 1)) := by
  ext v
  simp only [Finset.mem_union, Finset.mem_image, mem_posComp_iff]
  constructor
  · rintro ⟨h1, hs⟩
    have hsum : v 0 + ∑ i : Fin (M + 1), v i.succ = S + 1 := by rwa [Fin.sum_univ_succ] at hs
    by_cases hv0 : v 0 = 1
    · left
      refine ⟨Fin.tail v, ⟨fun i => h1 i.succ, by simpa [Fin.tail, hv0] using
        (show ∑ i : Fin (M + 1), v i.succ = S by omega)⟩, ?_⟩
      funext j; cases j using Fin.cases with
      | zero => simp [hv0]
      | succ i => simp [Fin.tail]
    · right
      have hv0_ge2 : 2 ≤ v 0 := by have := h1 0; omega
      refine ⟨Function.update v 0 (v 0 - 1), ⟨fun i => ?_, ?_⟩, funext fun j => ?_⟩
      · by_cases hi : i = 0
        · subst hi; simp; omega
        · simp [Function.update_of_ne hi, h1 i]
      · rw [Fin.sum_univ_succ]; simp only [Function.update_self]
        have htail : ∑ i : Fin (M + 1), Function.update v 0 (v 0 - 1) i.succ =
            ∑ i : Fin (M + 1), v i.succ :=
          Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]; omega
      · by_cases hj : j = 0
        · subst hj; simp; omega
        · simp [Function.update_of_ne hj]
  · rintro (⟨w, ⟨hw1, hws⟩, rfl⟩ | ⟨w, ⟨hw1, hws⟩, rfl⟩)
    · refine ⟨fun i => by cases i using Fin.cases with | zero => simp | succ j => simp [hw1 j], ?_⟩
      rw [Fin.sum_univ_succ]; simp [hws]; omega
    · refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = 0
        · subst hi; simp
        · simp [Function.update_of_ne hi, hw1 i]
      · rw [Fin.sum_univ_succ]; simp only [Function.update_self]
        have htail : ∑ i : Fin (M + 1), Function.update w 0 (w 0 + 1) i.succ =
            ∑ i : Fin (M + 1), w i.succ :=
          Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]; rw [Fin.sum_univ_succ] at hws; omega

/-- **Exact stars-and-bars cardinality:** `(posComp M S).card = Nat.choose (S - 1) (M - 1)` for all
`1 ≤ M` and `M ≤ S`. -/
theorem posComp_card {M S : ℕ} (hM : 1 ≤ M) (hMS : M ≤ S) :
    (posComp M S).card = Nat.choose (S - 1) (M - 1) := by
  induction S generalizing M with
  | zero => omega
  | succ S ih =>
      by_cases hM1 : M = 1
      · subst hM1; rw [posComp_one_card (by omega)]; simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ M)
        rw [show 2 + m = m + 2 by omega, posComp_succ_succ_eq_union m S]
        have hdisj : Disjoint ((posComp (m + 1) S).image (Fin.cons 1))
            ((posComp (m + 2) S).image (fun w => Function.update w 0 (w 0 + 1))) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨w₂, hw₂, heq⟩
          have h0 := congrFun heq 0; simp only [Fin.cons_zero, Function.update_self] at h0
          have hw₂0 := (mem_posComp_iff.mp hw₂).1 0; omega
        have hinj1 : Set.InjOn (Fin.cons (α := fun _ => ℕ) 1) (posComp (m + 1) S : Set (Fin (m + 1) → ℕ)) :=
          fun _ _ _ _ heq => funext fun i => by simpa using congrFun heq i.succ
        have hinj2 : Set.InjOn (fun w : Fin (m + 2) → ℕ => Function.update w 0 (w 0 + 1))
            (posComp (m + 2) S : Set (Fin (m + 2) → ℕ)) :=
          fun _ _ _ _ heq => funext fun i => by
            by_cases hi : i = 0
            · subst hi; have h0 := congrFun heq 0; simp only [Function.update_self] at h0; omega
            · simpa [Function.update_of_ne hi] using congrFun heq i
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
        have hcard1 : (posComp (m + 1) S).card = Nat.choose (S - 1) m := by
          simpa using ih (M := m + 1) (by omega) (by omega)
        have hcard2 : (posComp (m + 2) S).card = Nat.choose (S - 1) (m + 1) := by
          by_cases hlt : S < m + 2
          · rw [posComp_eq_empty_of_lt hlt, Finset.card_empty]
            exact (Nat.choose_eq_zero_of_lt (by omega)).symm
          · simpa using ih (M := m + 2) (by omega) (by omega)
        rw [hcard1, hcard2]
        conv_rhs => rw [show m + 2 - 1 = m + 1 by omega, show S + 1 - 1 = (S - 1) + 1 by omega]
        have hS1 : S = (S - 1) + 1 := by omega
        exact (Nat.choose_succ_succ (S - 1) m).symm

/-- Hockey-stick identity: `∑ s ∈ Icc M S, Nat.choose (s - 1) (M - 1) = Nat.choose S M`. -/
theorem sum_choose_pred_eq_choose {M S : ℕ} (hM : 1 ≤ M) :
    ∑ s ∈ Finset.Icc M S, Nat.choose (s - 1) (M - 1) = Nat.choose S M := by
  induction S with
  | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ S ih =>
      by_cases hlt : S + 1 < M
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt hlt]
      · have hsplit : Finset.Icc M (S + 1) = insert (S + 1) (Finset.Icc M S) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
        simp only [Nat.add_sub_cancel_left]
        simpa [add_comm] using (Nat.choose_succ_succ S m).symm

/-! ## 2. Exact `X_M(S)` Syracuse Composition-Sum Map & Cardinality Bounds -/

/-- Syracuse `X`-coordinate map from an `M`-step positive-integer composition `v` modulo `p^M`:
`X_0 = 0`, `X_1(a) = 2^{-a} mod p`, and `X_{M+1}(v, a) = 2^{-a} (1 + p * X_M(v)) mod p^{M+1}`.
Matches `oracle_w17a.py` (`X_M = 2^{-S} W_M mod p^M`) identically. -/
def compToX (p : ℕ) : ∀ (M : ℕ), (Fin M → ℕ) → ℕ
  | 0, _ => 0
  | M + 1, v => div2PowP p (M + 1) (v (Fin.last M)) (1 + p * compToX p M (Fin.init v))

private lemma one_add_mul_lt_pow {p M x : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hx : x < p ^ M) :
    1 + p * x < p ^ (M + 1) := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm : 1 ≤ p ^ M := pow_pos hp.pos M
  have hmul : p * (x + 1) ≤ p * p ^ M := Nat.mul_le_mul_left p hx
  have hp_pow : p ^ (M + 1) = p * p ^ M := by ring
  linarith

lemma compToX_lt_pow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∀ (M : ℕ) (v : Fin M → ℕ), compToX p M v < p ^ M
  | 0, _ => by simp [compToX]
  | M + 1, v => by
      have harg_mem : 1 + p * compToX p M (Fin.init v) ∈ coprimeModP p (M + 1) :=
        coprimeModP_mem_iff.mpr ⟨one_add_mul_lt_pow hp hp_odd (compToX_lt_pow hp hp_odd M (Fin.init v)),
          by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]; exact one_ne_zero⟩
      exact (coprimeModP_mem_iff.mp (div2PowP_mem hp hp_odd (by omega) harg_mem)).1

lemma one_add_mul_compToX_mem {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (u : Fin M → ℕ) :
    1 + p * compToX p M u ∈ coprimeModP p (M + 1) :=
  coprimeModP_mem_iff.mpr ⟨one_add_mul_lt_pow hp hp_odd (compToX_lt_pow hp hp_odd M u),
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]; exact one_ne_zero⟩

lemma compToX_mem_coprimeModP {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hM : 1 ≤ M) (v : Fin M → ℕ) :
    compToX p M v ∈ coprimeModP p M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  exact div2PowP_mem hp hp_odd (by omega) (one_add_mul_compToX_mem hp hp_odd (Fin.init v))

lemma compToX_snoc_add_one {p M : ℕ} (u : Fin M → ℕ) (a : ℕ) :
    compToX p (M + 1) (Fin.snoc u (a + 1)) =
      div2PowP p (M + 1) 1 (compToX p (M + 1) (Fin.snoc u a)) := by
  simp only [compToX, Fin.snoc_last, Fin.init_snoc]
  rw [show a + 1 = 1 + a by omega, div2PowP_add]

lemma compToX_snoc_one_mem_exitBand {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (u : Fin M → ℕ) :
    compToX p (M + 1) (Fin.snoc u 1) ∈ exitBand p 1 (M + 1) := by
  have harg := one_add_mul_compToX_mem hp hp_odd u
  refine Finset.mem_filter.mpr ⟨compToX_mem_coprimeModP hp hp_odd (by omega) _, ?_⟩
  have h1 := div2PowP_modEq_mul_two_p (p := p) (k := M + 1) (j := 1) hp hp_odd (by omega) harg
  rw [pow_one] at h1
  have h2 : (2 : ℤ) * (compToX p (M + 1) (Fin.snoc u 1) : ℤ) ≡
      ((1 + p * compToX p M u : ℕ) : ℤ) [ZMOD (p : ℤ)] := by simpa [compToX] using h1
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-(compToX p M u : ℤ), by push_cast; ring⟩)

lemma compToX_snoc_last_eq_one_imp_exitBand {p M : ℕ} {v : Fin (M + 1) → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (h1 : v (Fin.last M) = 1) :
    compToX p (M + 1) v ∈ exitBand p 1 (M + 1) := by
  have hrew : v = Fin.snoc (Fin.init v) 1 := by simpa [h1] using (Fin.snoc_init_self v).symm
  rw [hrew]; exact compToX_snoc_one_mem_exitBand hp hp_odd (Fin.init v)

/-- Exact-sum slice `X_M(S) = compToX p M '' posComp M S` inside `(ℤ/p^M ℤ)*`. -/
def xSlice (p M S : ℕ) : Finset ℕ := (posComp M S).image (compToX p M)

/-- Cumulative slice `X_M(≤ S) = ⋃_{s = M}^S xSlice p M s`. -/
def cumXSlice (p M S : ℕ) : Finset ℕ := (Finset.Icc M S).biUnion (xSlice p M)

lemma xSlice_subset_coprimeModP {p M S : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) :
    xSlice p M S ⊆ coprimeModP p M := fun _ hx => by
  rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
  exact compToX_mem_coprimeModP hp hp_odd hM v

lemma cumXSlice_subset_coprimeModP {p M S : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) :
    cumXSlice p M S ⊆ coprimeModP p M := fun _ hx => by
  rcases Finset.mem_biUnion.mp hx with ⟨_, _, hs⟩
  exact xSlice_subset_coprimeModP hp hp_odd hM hs

/-- Exact-slice binomial cardinality upper bound: `(xSlice p M S).card ≤ choose (S - 1) (M - 1)`. -/
theorem xSlice_card_le_choose {p M S : ℕ} (hM : 1 ≤ M) :
    (xSlice p M S).card ≤ Nat.choose (S - 1) (M - 1) := by
  by_cases hMS : M ≤ S
  · exact (Finset.card_image_le).trans (posComp_card hM hMS).le
  · rw [xSlice, posComp_eq_empty_of_lt (by omega), Finset.image_empty, Finset.card_empty]
    exact Nat.zero_le _

/-- Cumulative binomial cardinality upper bound: `(cumXSlice p M S).card ≤ choose S M`. -/
theorem cumXSlice_card_le_choose {p M S : ℕ} (hM : 1 ≤ M) :
    (cumXSlice p M S).card ≤ Nat.choose S M :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => xSlice_card_le_choose hM).trans
    (sum_choose_pred_eq_choose hM).le)

/-! ## 3. Exact `S_min_X` Halving-Shift Law & Entry-Band Global-Maximum Confinement -/

lemma xSlice_step_div2 {p M S x : ℕ} (hM : 1 ≤ M) (hx : x ∈ xSlice p M S) :
    div2PowP p M 1 x ∈ xSlice p M (S + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  rcases mem_posComp_iff.mp hv with ⟨hv1, hvs⟩
  let v' : Fin (m + 1) → ℕ := Fin.snoc (Fin.init v) (v (Fin.last m) + 1)
  refine Finset.mem_image.mpr ⟨v', mem_posComp_iff.mpr ⟨fun i => by
    cases i using Fin.lastCases with
    | last => simp [v']
    | cast j => simpa [v', Fin.init] using hv1 j.castSucc, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_castSucc] at hvs ⊢
    simp only [v', Fin.snoc_last, Fin.snoc_castSucc, Fin.init]; omega
  · change compToX p (m + 1) (Fin.snoc (Fin.init v) (v (Fin.last m) + 1)) =
      div2PowP p (m + 1) 1 (compToX p (m + 1) v)
    rw [compToX_snoc_add_one (Fin.init v) (v (Fin.last m)), Fin.snoc_init_self]

/-- **Exact off-shell slice equivalence:** whenever `y ∈ coprimeModP p M` is off-shell
(`2 * y ≢ 1 mod p`), `y ∈ xSlice p M (S + 1) ↔ mul2PowP p M 1 y ∈ xSlice p M S`. -/
theorem mem_xSlice_succ_iff_mul2 {p M S y : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hy : y ∈ coprimeModP p M)
    (hoff : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)])) :
    y ∈ xSlice p M (S + 1) ↔ mul2PowP p M 1 y ∈ xSlice p M S := by
  constructor
  · intro hmem
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
    rcases mem_posComp_iff.mp hv with ⟨hv1, hvs⟩
    have hne1 : v (Fin.last m) ≠ 1 := fun h1 =>
      hoff (Finset.mem_filter.mp (compToX_snoc_last_eq_one_imp_exitBand hp hp_odd h1)).2
    have hge2 : 2 ≤ v (Fin.last m) := by have := hv1 (Fin.last m); omega
    let v' : Fin (m + 1) → ℕ := Fin.snoc (Fin.init v) (v (Fin.last m) - 1)
    refine Finset.mem_image.mpr ⟨v', mem_posComp_iff.mpr ⟨fun i => by
      cases i using Fin.lastCases with
      | last => simp [v']; omega
      | cast j => simpa [v', Fin.init] using hv1 j.castSucc, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc] at hvs ⊢
      simp only [v', Fin.snoc_last, Fin.snoc_castSucc, Fin.init]; omega
    · have hadd := compToX_snoc_add_one (p := p) (Fin.init v) (v (Fin.last m) - 1)
      rw [show v (Fin.last m) - 1 + 1 = v (Fin.last m) by omega, Fin.snoc_init_self] at hadd
      have hmul := congrArg (mul2PowP p (m + 1) 1) hadd
      rw [mul2PowP_div2PowP hp hp_odd (compToX_mem_coprimeModP hp hp_odd (by omega) v')] at hmul
      exact hmul.symm
  · intro hmul
    have hd := xSlice_step_div2 hM hmul
    rwa [div2PowP_mul2PowP hp hp_odd hy] at hd

lemma not_mem_xSlice_zero {p M y : ℕ} (hM : 1 ≤ M) : y ∉ xSlice p M 0 := by
  rw [xSlice, posComp_eq_empty_of_lt (by omega), Finset.image_empty]
  exact Finset.notMem_empty y

lemma off_shell_not_mem_xSlice_self {p M y : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hoff : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)])) :
    y ∉ xSlice p M M := by
  intro hmem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
  rcases mem_posComp_iff.mp hv with ⟨hv1, hvs⟩
  have hall1 : v (Fin.last m) = 1 := by
    by_contra hne
    have hge2 : 2 ≤ v (Fin.last m) := by have := hv1 (Fin.last m); omega
    have hinit : m ≤ ∑ i : Fin m, v i.castSucc :=
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, v i.castSucc := Finset.sum_le_sum fun i _ => hv1 i.castSucc
    rw [Fin.sum_univ_castSucc] at hvs; omega
  exact hoff (Finset.mem_filter.mp (compToX_snoc_last_eq_one_imp_exitBand hp hp_odd hall1)).2

/-- Minimum composition-sum functional `S_min_X(x)` (defined via `Nat.find` when reachable). -/
def sMinX (p M x : ℕ) (h : ∃ S, x ∈ xSlice p M S) : ℕ := Nat.find h

lemma sMinX_spec {p M x : ℕ} (h : ∃ S, x ∈ xSlice p M S) :
    x ∈ xSlice p M (sMinX p M x h) := Nat.find_spec h

lemma sMinX_min {p M x S : ℕ} (h : ∃ S, x ∈ xSlice p M S) (hS : x ∈ xSlice p M S) :
    sMinX p M x h ≤ S := Nat.find_min' h hS

lemma sMinX_ge_M {p M x : ℕ} (h : ∃ S, x ∈ xSlice p M S) : M ≤ sMinX p M x h := by
  by_contra hlt
  have hmem := sMinX_spec h
  rw [xSlice, posComp_eq_empty_of_lt (by omega), Finset.image_empty] at hmem
  exact Finset.notMem_empty x hmem

lemma exists_xSlice_iff_mul2 {p M y : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hy : y ∈ coprimeModP p M)
    (hoff : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)])) :
    (∃ S, y ∈ xSlice p M S) ↔ (∃ S, mul2PowP p M 1 y ∈ xSlice p M S) := by
  constructor
  · rintro ⟨S, hS⟩
    cases S with
    | zero => exact (not_mem_xSlice_zero hM hS).elim
    | succ s => exact ⟨s, (mem_xSlice_succ_iff_mul2 hp hp_odd hM hy hoff).mp hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨S + 1, (mem_xSlice_succ_iff_mul2 hp hp_odd hM hy hoff).mpr hS⟩

/-- **Exact `S_min_X` halving-shift identity (universal across all odd primes `p ≥ 3`, `M ≥ 1`):**
For every off-shell residue `y ∈ coprimeModP p M` (`2 * y ≢ 1 mod p`),
`sMinX p M y = sMinX p M (mul2PowP p M 1 y) + 1`. -/
theorem sMinX_off_shell_shift {p M y : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hy : y ∈ coprimeModP p M)
    (hoff : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)]))
    (hreach : ∃ S, mul2PowP p M 1 y ∈ xSlice p M S) :
    sMinX p M y ((exists_xSlice_iff_mul2 hp hp_odd hM hy hoff).mpr hreach) =
      sMinX p M (mul2PowP p M 1 y) hreach + 1 := by
  set hy_reach := (exists_xSlice_iff_mul2 hp hp_odd hM hy hoff).mpr hreach
  apply le_antisymm
  · exact sMinX_min hy_reach ((mem_xSlice_succ_iff_mul2 hp hp_odd hM hy hoff).mpr (sMinX_spec hreach))
  · have hpos : 1 ≤ sMinX p M y hy_reach := le_trans hM (sMinX_ge_M hy_reach)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sMinX p M y hy_reach ≠ 0)
    have hmem : y ∈ xSlice p M (s + 1) := by rw [Nat.succ_eq_add_one] at hs; rw [← hs]; exact sMinX_spec hy_reach
    have hle := sMinX_min hreach ((mem_xSlice_succ_iff_mul2 hp hp_odd hM hy hoff).mp hmem)
    omega

/-- Multi-step off-shell `S_min_X` shift: along `k` off-shell doublings, `S_min_X` drops by `k`. -/
theorem sMinX_off_shell_shift_steps {p M k y : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hy : y ∈ coprimeModP p M)
    (hoff : ∀ j : ℕ, j < k → ¬ ((2 : ℤ) * (mul2PowP p M j y : ℤ) ≡ 1 [ZMOD (p : ℤ)]))
    (hreach : ∃ S, mul2PowP p M k y ∈ xSlice p M S) :
    ∃ hy_reach : ∃ S, y ∈ xSlice p M S,
      sMinX p M y hy_reach = sMinX p M (mul2PowP p M k y) hreach + k := by
  induction k generalizing y with
  | zero =>
      have h0 : mul2PowP p M 0 y = y := mul2PowP_zero (coprimeModP_mem_iff.mp hy).1
      exact ⟨by rwa [h0] at hreach, by
        simp only [add_zero]
        have heq_f : ∀ (a b : ℕ) (ha : ∃ S, a ∈ xSlice p M S) (hb : ∃ S, b ∈ xSlice p M S),
            a = b → sMinX p M a ha = sMinX p M b hb := by
          intro a b ha hb hab; subst hab; rfl
        exact heq_f _ _ _ _ h0.symm⟩
  | succ k ih =>
      have hy1 : mul2PowP p M 1 y ∈ coprimeModP p M := mul2PowP_mem hp hp_odd hM hy
      have hoff_tail : ∀ j : ℕ, j < k →
          ¬ ((2 : ℤ) * (mul2PowP p M j (mul2PowP p M 1 y) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := fun j hj => by
        rw [← mul2PowP_add_steps]; exact hoff (j + 1) (by omega)
      have hreach_k : ∃ S, mul2PowP p M k (mul2PowP p M 1 y) ∈ xSlice p M S := by
        rw [← mul2PowP_add_steps]; exact hreach
      obtain ⟨h1_reach, h1_eq⟩ := ih hy1 hoff_tail hreach_k
      have hoff0 : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := by
        have := hoff 0 (by omega); rwa [mul2PowP_zero (coprimeModP_mem_iff.mp hy).1] at this
      refine ⟨(exists_xSlice_iff_mul2 hp hp_odd hM hy hoff0).mpr h1_reach, ?_⟩
      rw [sMinX_off_shell_shift hp hp_odd hM hy hoff0 h1_reach, h1_eq]
      have heq_r : mul2PowP p M k (mul2PowP p M 1 y) = mul2PowP p M (k + 1) y := by
        rw [← mul2PowP_add_steps]
      have hproof : sMinX p M (mul2PowP p M k (mul2PowP p M 1 y)) hreach_k =
          sMinX p M (mul2PowP p M (k + 1) y) hreach := by congr 1
      omega

/-- **Complete reachability for non-Wieferich primitive-root odd primes (`p = 3, 5, ...`):**
Every unit `x ∈ coprimeModP p M` belongs to `xSlice p M S` for some `S ≥ M`. -/
theorem exists_xSlice_of_nonWieferich_primRoot {p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)])) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ x ∈ coprimeModP p M, ∃ S, x ∈ xSlice p M S := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hpow2_mod_p : (2 : ℤ) ^ d ≡ 1 [ZMOD (p : ℤ)] := two_pow_orderOf_modEq_one
  have hfind_a : ∀ x ∈ coprimeModP p 1, ∃ a : ℕ, 1 ≤ a ∧
      (2 : ℤ) ^ a * (x : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    intro x hx
    have hact : x ∈ activeTwoCoset p 1 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have hne0 : (x : ZMod p) ≠ 0 := fun hz =>
        (coprimeModP_mem_iff.mp hx).2 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x p).mp hz))
      let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) fun hz => by
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
        have := hp.two_le; omega
      let ux : (ZMod p)ˣ := Units.mk0 (x : ZMod p) hne0
      have hord : orderOf u2 = p - 1 := by rw [← orderOf_units]; exact hprim
      have htop : Subgroup.zpowers u2 = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
            Nat.totient_prime hp])
      rcases mem_powers_iff_mem_zpowers.mpr (htop ▸ Subgroup.mem_top ux) with ⟨m, hm⟩
      have hlt_ord : m % (p - 1) < orderOf (2 : ZMod p) := by
        rw [show orderOf (2 : ZMod p) = p - 1 from hprim]
        exact Nat.mod_lt m (by have := hp.two_le; omega)
      refine Finset.mem_filter.mpr ⟨hx, m % (p - 1), Finset.mem_range.mpr hlt_ord, ?_⟩
      have hpow : u2 ^ (m % (p - 1)) = ux := by
        have := pow_mod_orderOf u2 m; rw [hord] at this; exact this.trans hm
      have hval : (2 : ZMod p) ^ (m % (p - 1)) = (x : ZMod p) := by
        simpa [u2, ux] using congrArg Units.val hpow
      exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by push_cast; simpa using hval.symm)
    rcases Finset.mem_filter.mp hact with ⟨_, j, hj, hj_mod⟩
    have hj_lt : j < d := Finset.mem_range.mp hj
    refine ⟨d - j, by omega, ?_⟩
    have hmul := hj_mod.mul_left ((2 : ℤ) ^ (d - j))
    rw [mul_one, ← pow_add, show d - j + j = d by omega] at hmul
    exact hmul.trans hpow2_mod_p
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
      cases M with
      | zero =>
          intro x hx
          obtain ⟨a, ha1, ha_mod⟩ := hfind_a x hx
          refine ⟨a, Finset.mem_image.mpr ⟨fun _ => a, mem_posComp_iff.mpr ⟨fun _ => ha1, by simp⟩, ?_⟩⟩
          change div2PowP p 1 a 1 = x
          have h1_mem : 1 ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr
            ⟨by rw [pow_one]; exact hp.one_lt,
             by rw [Nat.mod_eq_of_lt hp.one_lt]; exact one_ne_zero⟩
          have h1 := div2PowP_modEq_mul_two_p (p := p) (k := 1) (j := a) hp hp_odd le_rfl h1_mem
          have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ a) :=
            Int.isCoprime_iff_nat_coprime.mpr ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
              have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).symm.pow_right a)
          rcases Int.modEq_iff_dvd.mp (h1.trans ha_mod.symm) with ⟨q, hq⟩
          have hnat : div2PowP p 1 a 1 % p = x % p :=
            Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩))
          have hlt_d : div2PowP p 1 a 1 < p := by
            simpa using (coprimeModP_mem_iff.mp (div2PowP_mem (j := a) hp hp_odd le_rfl h1_mem)).1
          have hlt_x : x < p := by simpa using (coprimeModP_mem_iff.mp hx).1
          rwa [Nat.mod_eq_of_lt hlt_d, Nat.mod_eq_of_lt hlt_x] at hnat
      | succ m =>
          intro x hx
          have hx1 : x % p ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr
            ⟨by rw [pow_one]; exact Nat.mod_lt x hp.pos, by rw [Nat.mod_mod]; exact (coprimeModP_mem_iff.mp hx).2⟩
          obtain ⟨a0, ha0_1, ha0_mod⟩ := hfind_a (x % p) hx1
          have ha0_x : (2 : ℤ) ^ a0 * (x : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
            (((Int.mod_modEq (x : ℤ) (p : ℤ)).symm).mul_left ((2 : ℤ) ^ a0)).trans ha0_mod
          have ha_exists : ∃ a : ℕ, 1 ≤ a ∧
              (2 : ℤ) ^ a * (x : ℤ) ≡ 1 [ZMOD (p : ℤ)] ∧
              ¬ ((2 : ℤ) ^ a * (x : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) := by
            by_cases h2 : (2 : ℤ) ^ a0 * (x : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]
            · refine ⟨a0 + d, by omega, ?_, fun h2' => hnw ?_⟩
              · rw [pow_add, show (2 : ℤ) ^ a0 * (2 : ℤ) ^ d * (x : ℤ) =
                  (2 : ℤ) ^ d * ((2 : ℤ) ^ a0 * (x : ℤ)) by ring]
                have := hpow2_mod_p.mul_right ((2 : ℤ) ^ a0 * (x : ℤ))
                rw [one_mul] at this; exact this.trans ha0_x
              · rw [pow_add, show (2 : ℤ) ^ a0 * (2 : ℤ) ^ d * (x : ℤ) =
                  (2 : ℤ) ^ d * ((2 : ℤ) ^ a0 * (x : ℤ)) by ring] at h2'
                have h := (h2.mul_left ((2 : ℤ) ^ d)).symm.trans h2'
                rwa [mul_one] at h
            · exact ⟨a0, ha0_1, ha0_x, h2⟩
          obtain ⟨a, ha1, hamod1, hamod2⟩ := ha_exists
          set w : ℕ := mul2PowP p (m + 2) a x
          have hw_mem : w ∈ coprimeModP p (m + 2) := mul2PowP_mem hp hp_odd (by omega) hx
          have hw_mod1 : (w : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
            (mul2PowP_modEq_p (p := p) (k := m + 2) (j := a) (r := x) (by omega)).trans hamod1
          have hw_ge1 : 1 ≤ w := by
            by_contra h0; have hz : w = 0 := by omega
            exact (coprimeModP_mem_iff.mp hw_mem).2 (by simp [hz])
          have hdvd_w : p ∣ (w - 1) := by
            have h1 : (p : ℤ) ∣ ((w : ℤ) - (1 : ℕ)) := by simpa using Int.modEq_iff_dvd.mp hw_mod1.symm
            rw [← Nat.cast_sub hw_ge1] at h1
            exact_mod_cast h1
          set u : ℕ := (w - 1) / p
          have hw_eq : 1 + p * u = w := by
            have hc : p * u = w - 1 := Nat.mul_div_cancel' hdvd_w; omega
          have hu_lt : u < p ^ (m + 1) := by
            have hlt := (coprimeModP_mem_iff.mp hw_mem).1
            have hp_pow : p ^ (m + 2) = p * p ^ (m + 1) := by ring
            rw [hp_pow] at hlt; nlinarith
          have hu_nz : u % p ≠ 0 := by
            intro hz
            rcases Nat.dvd_of_mod_eq_zero hz with ⟨t, ht⟩
            have hweq2 : w = 1 + p ^ 2 * t := by rw [← hw_eq, ht]; ring
            have hmod2 : (w : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
              Int.modEq_iff_dvd.mpr ⟨-(t : ℤ), by
                have hcast : (w : ℤ) = 1 + ((p ^ 2 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hweq2
                linarith⟩
            have hdvd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (m + 2) : ℕ) : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ m + 2)
            have hm : (w : ℤ) ≡ (2 : ℤ) ^ a * (x : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
              unfold w mul2PowP
              exact_mod_cast (Int.mod_modEq ((2 ^ a * x : ℕ) : ℤ) ((p ^ (m + 2) : ℕ) : ℤ)).of_dvd hdvd_p2
            exact hamod2 (hm.symm.trans hmod2)
          obtain ⟨S', hS'⟩ := ih (by omega) u (coprimeModP_mem_iff.mpr ⟨hu_lt, hu_nz⟩)
          rcases Finset.mem_image.mp hS' with ⟨v', hv', hxv'⟩
          rcases mem_posComp_iff.mp hv' with ⟨hv'1, hv's⟩
          refine ⟨S' + a, Finset.mem_image.mpr ⟨Fin.snoc v' a, mem_posComp_iff.mpr ⟨fun i => by
            cases i using Fin.lastCases with | last => simp; exact ha1 | cast j => simp [hv'1 j],
            by rw [Fin.sum_univ_castSucc]; simp [hv's]⟩, ?_⟩⟩
          have hcomp : compToX p (m + 2) (Fin.snoc v' a) =
              div2PowP p (m + 2) a (1 + p * compToX p (m + 1) v') := by
            simp [compToX]
          rw [hcomp, hxv', hw_eq]
          exact div2PowP_mul2PowP hp hp_odd hx

/-- **Global maximum confinement of `S_min_X` to `entryBand p 1 M` (`x ≡ 1 mod p`):**
For every non-Wieferich primitive-root odd prime (`p = 3, 5, ...`), every global maximiser of
`sMinX p M` on `coprimeModP p M` satisfies `x_max ∈ entryBand p 1 M`. -/
theorem sMinX_max_mem_entryBand_of_primRoot {p M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    {x_max : ℕ} (hx_max : x_max ∈ coprimeModP p M)
    (hmax : ∀ x (hx : x ∈ coprimeModP p M),
      sMinX p M x (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw hM x hx) ≤
        sMinX p M x_max (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw hM x_max hx_max)) :
    x_max ∈ entryBand p 1 M := by
  by_contra hnot
  have hne1 : ¬ ((x_max : ℤ) ≡ 1 [ZMOD (p : ℤ)]) :=
    fun h => hnot (Finset.mem_filter.mpr ⟨hx_max, h⟩)
  set y := div2PowP p M 1 x_max
  have hy_mem : y ∈ coprimeModP p M := div2PowP_mem hp hp_odd hM hx_max
  have hy_off : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := fun h2 => by
    have h1 := div2PowP_modEq_mul_two_p (p := p) (k := M) (j := 1) hp hp_odd hM hx_max
    rw [pow_one] at h1; exact hne1 (h1.symm.trans h2)
  have hy_mul : mul2PowP p M 1 y = x_max := mul2PowP_div2PowP hp hp_odd hx_max
  have hxm_r : ∃ S, mul2PowP p M 1 y ∈ xSlice p M S := by
    rw [hy_mul]; exact exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw hM x_max hx_max
  have hshift := sMinX_off_shell_shift hp hp_odd hM hy_mem hy_off hxm_r
  have hrew : sMinX p M (mul2PowP p M 1 y) hxm_r =
      sMinX p M x_max (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw hM x_max hx_max) := by
    have heq_f : ∀ (a b : ℕ) (ha : ∃ S, a ∈ xSlice p M S) (hb : ∃ S, b ∈ xSlice p M S),
        a = b → sMinX p M a ha = sMinX p M b hb := by
      intro a b ha hb hab; subst hab; rfl
    exact heq_f _ _ _ _ hy_mul
  have hle := hmax y hy_mem
  have hrew_y : sMinX p M y ((exists_xSlice_iff_mul2 hp hp_odd hM hy_mem hy_off).mpr hxm_r) =
      sMinX p M y (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw hM y hy_mem) := rfl
  omega

/-! ## 4. Non-Wieferich `mod p^2` `x_last` Witness Lemma & `SB #680` Coupling -/

/-- **Universal non-Wieferich `mod p^2` `x_last` witness lemma:**
For any non-Wieferich odd prime `p ≥ 3` (`2^d ≢ 1 mod p^2`, `d = ord_p(2)`), any `M : ℕ`, `α > 0`,
and any `x ∈ coprimeModP p (1 + M + 1)` with `2^d * x ≡ 1 (mod p^2)`:
1. `x ∈ entryBand p 1 (1 + M + 1)`.
2. For all `0 < v < d`, `2^v * x ≢ 1 (mod p)`.
3. `p^2 ∣ (2^d * x - 1)`, so the parent coordinate hits `0 (mod p)` (forbidden in `coprimeModP`),
   and `mul2PowP (d - 1) x ∈ exitBand \ oddChildLevel2Shell`.
4. After `2 * d - 1` steps, `mul2PowP (2 * d - 1) x ∈ oddChildLevel2Shell p 1 (1 + M)`, achieving
   `H_{M+1}(x) = 2^{-(2d - 1) α} H_{M+1}(mul2PowP (2d - 1) x)` (the extremal `SB #680` exponent). -/
theorem nonWieferich_xLast_mod_p_sq_anatomy {p M x : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (hx : x ∈ coprimeModP p (1 + M + 1))
    (hx_sq : (2 : ℤ) ^ orderOf (2 : ZMod p) * (x : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) :
    let d := orderOf (2 : ZMod p)
    x ∈ entryBand p 1 (1 + M + 1) ∧
    (∀ v : ℕ, 0 < v → v < d → ¬ ((2 : ℤ) ^ v * (x : ℤ) ≡ 1 [ZMOD (p : ℤ)])) ∧
    ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ d * (x : ℤ) - 1) ∧
    mul2PowP p (1 + M + 1) (d - 1) x ∈ exitBand p 1 (1 + M + 1) ∧
    mul2PowP p (1 + M + 1) (d - 1) x ∉ oddChildLevel2Shell p 1 (1 + M) ∧
    mul2PowP p (1 + M + 1) (2 * d - 1) x ∈ oddChildLevel2Shell p 1 (1 + M) ∧
    statSyracuseDensity p 1 α (M + 1) x =
      (2 : ℝ) ^ (-((2 * d - 1 : ℕ) : ℝ) * α) *
        statSyracuseDensity p 1 α (M + 1) (mul2PowP p (1 + M + 1) (2 * d - 1) x) := by
  intro d
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have h2d_p : (2 : ℤ) ^ d ≡ 1 [ZMOD (p : ℤ)] := two_pow_orderOf_modEq_one
  have hx_p : (x : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
    (by simpa using h2d_p.mul_right (x : ℤ) : (2 : ℤ) ^ d * (x : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)]).symm.trans
      (hx_sq.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)))
  have hx_entry : x ∈ entryBand p 1 (1 + M + 1) := Finset.mem_filter.mpr ⟨hx, hx_p⟩
  have hshort : ∀ v : ℕ, 0 < v → v < d → ¬ ((2 : ℤ) ^ v * (x : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := by
    intro v hv_pos hv_lt hv_mod
    have h2v : (2 : ℤ) ^ v ≡ 1 [ZMOD (p : ℤ)] := by
      simpa using (hx_p.mul_left ((2 : ℤ) ^ v)).symm.trans hv_mod
    have hz : (2 : ZMod p) ^ v = 1 := by
      have h0 : (((2 : ℤ) ^ v - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.modEq_iff_dvd.mp h2v.symm)
      push_cast at h0; exact sub_eq_zero.mp h0
    have := Nat.le_of_dvd hv_pos (orderOf_dvd_of_pow_eq_one hz); omega
  have hdvd_sq : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ d * (x : ℤ) - 1) :=
    Int.modEq_iff_dvd.mp hx_sq.symm
  set s := mul2PowP p (1 + M + 1) (d - 1) x
  have hbij := (entryBand_image_mul2PowP_eq_exitBand (p := p) (k := 1 + M + 1) (c := 1)
    hp hp_odd (by omega)).1
  have hs_exit : s ∈ exitBand p 1 (1 + M + 1) := by
    rw [← hbij]; exact Finset.mem_image.mpr ⟨x, hx_entry, rfl⟩
  have hs_off : s ∉ oddChildLevel2Shell p 1 (1 + M) := fun hmem => by
    have hnot2 := ((two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd
      (Finset.mem_filter.mp hs_exit).1).mp hmem).2
    have hdvd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (1 + M + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ 1 + M + 1)
    have hm : (s : ℤ) ≡ (2 : ℤ) ^ (d - 1) * (x : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      unfold s mul2PowP
      exact_mod_cast (Int.mod_modEq ((2 ^ (d - 1) * x : ℕ) : ℤ) ((p ^ (1 + M + 1) : ℕ) : ℤ)).of_dvd hdvd_p2
    have h1 := hm.mul_left 2
    rw [show (2 : ℤ) * ((2 : ℤ) ^ (d - 1) * (x : ℤ)) = (2 : ℤ) ^ d * (x : ℤ) by
      rw [← mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]] at h1
    exact hnot2 (h1.trans hx_sq)
  obtain ⟨hin, hjump⟩ := exitBand_nonWieferich_jump_to_shell hp hp_odd hc1 hα hnw hs_exit hs_off
  have hadd_eq : mul2PowP p (1 + M + 1) d s = mul2PowP p (1 + M + 1) (2 * d - 1) x := by
    unfold s; rw [← mul2PowP_add_steps, show d + (d - 1) = 2 * d - 1 by omega]
  rw [hadd_eq] at hin hjump
  have hent := statSyracuseDensity_entry_eq_exit hp hp_odd hc1 hα hx_entry
  have hscale : statSyracuseDensity p 1 α (M + 1) x =
      (2 : ℝ) ^ (-((2 * d - 1 : ℕ) : ℝ) * α) *
        statSyracuseDensity p 1 α (M + 1) (mul2PowP p (1 + M + 1) (2 * d - 1) x) := by
    change statSyracuseDensity p 1 α (M + 1) x =
      (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) * α) * statSyracuseDensity p 1 α (M + 1) s at hent
    rw [hent, hjump, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2; rw [show 2 * d - 1 = (d - 1) + d by omega]; push_cast; ring
  exact ⟨hx_entry, hshort, hdvd_sq, hs_exit, hs_off, hin, hscale⟩

end

end CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase

-- APAF Bioinformatics | KrasikovCoveringEntropyAndMinSumShiftBase.lean | Approved | 2026-12-26
