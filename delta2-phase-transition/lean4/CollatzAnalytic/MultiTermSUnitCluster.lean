import CollatzAnalytic.InhomogeneousCycleElimination
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Phase 61 Milestone 4: Run-Compressed `{2, 3}` `S`-Unit Cluster Numerator & Prime-`p ≥ 5` GCD Engine

Formalizes the **`SUnitRunCluster` / `runClusterSUnitSum` / `SUnitClusterGcdFilter`** framework for
high-swap cycles with `m` `1`-runs:

1. **Exact `m`-Cluster `{2, 3}` Compression of `wordC` (`wordC_eq_runClusterSUnitSum`):**
   Compresses any `S`-periodic parity word `w` having `m` maximal contiguous `1`-runs `(pos_j, a_j)`
   identically into `runClusterSUnitSum (extractOneRuns S w) = ∑_j 3^(A_above j) * 2^(pos_j) * (3^(a_j) - 2^(a_j))`.
2. **Prime-`p ≥ 5` Multiplicative Order & `S`-Unit GCD Filter
   (`two_pow_eq_three_pow_zmod_of_dvd_D`, `prime_dvd_gcd_wordC_D_iff_clusterSum_zmod_zero`):**
   When `p ∣ 2^S - 3^A` (`p ≥ 5` prime), relates `2^S = 3^A` in `ZMod p`, unit order dividing
   `p - 1`, and characterizes `p ∣ gcd(wordC S w, 2^S - 3^A)` via vanishing of `runClusterSUnitSum`
   in `ZMod p` (separated from `ℤ[1/6]` ghosts `gcd(wordC 4 ghostWord57, 7) = 1`).
3. **Barrier `B-24` (`local_prime_s_unit_obstruction_barrier_295`):**
   Machine-checks on `(S = 10, A = 6, D = 295 = 5 * 59)` that **every** prime divisor `p ∣ D`
   admits an explicit weight-`6` `S`-unit cluster sum vanishing modulo `p`, yet **no** weight-`6`
   word on `[0, 10)` satisfies `D ∣ wordC 10 w` (proving single-prime `p ∣ wordC` divisibility
   cannot substitute for joint global CRT divisibility `D ∣ wordC`).
-/

namespace CollatzAnalytic.MultiTermSUnitCluster

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.InhomogeneousCycleElimination

/-! ### 1. Exact `m`-Cluster `{2, 3}` Compression (`SUnitRunCluster` / `runClusterSUnitSum`) -/

/-- A maximal contiguous `1`-run cluster in a binary parity word: start index `pos` and length `len`. -/
abbrev SUnitRunCluster := ℕ × ℕ

/-- Total number of `1`-bits across a list of `(pos, len)` run clusters. -/
def onesAfterRuns : List SUnitRunCluster → ℕ
  | [] => 0
  | (_, a) :: rest => a + onesAfterRuns rest

/-- Run-compressed `{2, 3}` `S`-unit sum:
    `∑_j 3^(A_above j) * 2^(pos_j) * (3^(a_j) - 2^(a_j))`. -/
def runClusterSUnitSum : List SUnitRunCluster → ℕ
  | [] => 0
  | (pos, a) :: rest =>
      3 ^ onesAfterRuns rest * 2 ^ pos * (3 ^ a - 2 ^ a) + runClusterSUnitSum rest

private def runEnd (S k : ℕ) (w : ℕ → Bool) : ℕ :=
  if _h : k < S then
    if w k then runEnd S (k + 1) w else k
  else S
termination_by S - k
decreasing_by omega

private lemma runEnd_bounds (S k : ℕ) (w : ℕ → Bool) (hk : k ≤ S) :
    k ≤ runEnd S k w ∧ runEnd S k w ≤ S := by
  have main : ∀ m k, S - k = m → k ≤ S → k ≤ runEnd S k w ∧ runEnd S k w ≤ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm hks
      rcases eq_or_lt_of_le hks with rfl | hlt
      · rw [runEnd]
        simp
      · rw [runEnd]
        simp only [hlt, ↓reduceDIte]
        cases hwk : w k
        · simp [Nat.le_of_lt hlt]
        · simp only [↓reduceIte]
          have ih' := ih (S - (k + 1)) (by omega) (k + 1) rfl (by omega)
          omega
  exact main (S - k) k rfl hk

private lemma runEnd_true_of_lt {S k : ℕ} (w : ℕ → Bool) (hk : k ≤ S) :
    ∀ t, k ≤ t → t < runEnd S k w → w t = true := by
  have main : ∀ m k, S - k = m → k ≤ S → ∀ t, k ≤ t → t < runEnd S k w → w t = true := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm hks t hkt htr
      rcases eq_or_lt_of_le hks with rfl | hlt
      · rw [runEnd] at htr; simp at htr; omega
      · rw [runEnd] at htr
        simp only [hlt, ↓reduceDIte] at htr
        cases hwk : w k
        · simp [hwk] at htr; omega
        · simp only [hwk, ↓reduceIte] at htr
          rcases eq_or_lt_of_le hkt with rfl | hkt'
          · exact hwk
          · exact ih (S - (k + 1)) (by omega) (k + 1) rfl (by omega) t hkt' htr
  exact main (S - k) k rfl hk

private lemma runEnd_at_end_false {S k : ℕ} (w : ℕ → Bool) (hk : k ≤ S)
    (hlt : runEnd S k w < S) : w (runEnd S k w) = false := by
  have main : ∀ m k, S - k = m → k ≤ S → runEnd S k w < S → w (runEnd S k w) = false := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm hks hlt'
      rcases eq_or_lt_of_le hks with rfl | hkS
      · rw [runEnd] at hlt'; simp at hlt'
      · rw [runEnd] at hlt' ⊢
        simp only [hkS, ↓reduceDIte] at hlt' ⊢
        cases hwk : w k
        · simp [hwk]
        · simp only [hwk, ↓reduceIte] at hlt' ⊢
          exact ih (S - (k + 1)) (by omega) (k + 1) rfl (by omega) hlt'
  exact main (S - k) k rfl hk hlt

private lemma runEnd_true_pos {S k : ℕ} (w : ℕ → Bool) (hk : k < S) (hwk : w k = true) :
    k < runEnd S k w := by
  rw [runEnd]
  simp only [hk, ↓reduceDIte, hwk, ↓reduceIte]
  have hb := (runEnd_bounds S (k + 1) w (by omega)).1
  omega

/-- Canonical maximal `1`-run extractor on `[k, S)`. -/
def extractOneRunsFrom (S k : ℕ) (w : ℕ → Bool) : List SUnitRunCluster :=
  if hk : k < S then
    if hw : w k then
      let k' := runEnd S k w
      have _hlt : k < k' := runEnd_true_pos w hk hw
      (k, k' - k) :: extractOneRunsFrom S k' w
    else
      extractOneRunsFrom S (k + 1) w
  else []
termination_by S - k
decreasing_by
  all_goals omega

/-- Canonical maximal contiguous `1`-run decomposition of `w` over `[0, S)`. -/
def extractOneRuns (S : ℕ) (w : ℕ → Bool) : List SUnitRunCluster :=
  extractOneRunsFrom S 0 w

private def wordCFrom (k S : ℕ) (w : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.Ico k S, if w i then 3 ^ onesAfter S w i * 2 ^ i else 0

private lemma onesCountIco_eq (_k S : ℕ) (w : ℕ → Bool) :
    ∀ a b, a ≤ b → b ≤ S →
      ((Finset.Ico a S).filter (fun i => w i = true)).card =
        ((Finset.Ico a b).filter (fun i => w i = true)).card +
          ((Finset.Ico b S).filter (fun i => w i = true)).card := by
  intro a b hab hbs
  have hpart : Finset.Ico a S = Finset.Ico a b ∪ Finset.Ico b S := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b S) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ico] at hi1 hi2
    omega
  rw [hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma onesAfter_eq_ico_card (S i : ℕ) (w : ℕ → Bool) :
    onesAfter S w i = ((Finset.Ico (i + 1) S).filter (fun j => w j = true)).card := by
  unfold onesAfter
  rw [show Finset.Ioo i S = Finset.Ico (i + 1) S from by
    ext j; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega]

private lemma geom_three_two_sum (a : ℕ) :
    ∑ t ∈ Finset.range a, 3 ^ (a - 1 - t) * 2 ^ t = 3 ^ a - 2 ^ a := by
  have hz :
      (∑ t ∈ Finset.range a, (3 : ℤ) ^ (a - 1 - t) * (2 : ℤ) ^ t) =
        (3 : ℤ) ^ a - (2 : ℤ) ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul]
      have hsub :
          (∑ t ∈ Finset.range a, (3 : ℤ) ^ (a - t) * (2 : ℤ) ^ t) =
            3 * ∑ t ∈ Finset.range a, (3 : ℤ) ^ (a - 1 - t) * (2 : ℤ) ^ t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have ht' : t < a := Finset.mem_range.mp ht
        have hsp : a - t = (a - 1 - t) + 1 := by omega
        rw [hsp, pow_succ']
        ring
      rw [hsub, ih]
      ring
  have hle : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  zify [hle]
  exact_mod_cast hz

private lemma geom_block_sum_eq (S k a : ℕ) (w : ℕ → Bool) (hka : k + a ≤ S)
    (htrue : ∀ t, k ≤ t → t < k + a → w t = true) :
    (∑ i ∈ Finset.Ico k (k + a), if w i then 3 ^ onesAfter S w i * 2 ^ i else 0) =
      3 ^ ((Finset.Ico (k + a) S).filter (fun j => w j = true)).card *
        2 ^ k * (3 ^ a - 2 ^ a) := by
  let A_ab := ((Finset.Ico (k + a) S).filter (fun j => w j = true)).card
  have hbij :
      (∑ i ∈ Finset.Ico k (k + a), if w i then 3 ^ onesAfter S w i * 2 ^ i else 0) =
        ∑ t ∈ Finset.range a, 3 ^ (A_ab + (a - 1 - t)) * 2 ^ (k + t) := by
    refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_Ico] at hi1 hi2
      omega
    · intro t ht
      have ht' : t < a := Finset.mem_range.mp ht
      refine ⟨k + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hwt : w i = true := htrue i hi.1 hi.2
      have ho : onesAfter S w i = A_ab + (a - 1 - (i - k)) := by
        rw [onesAfter_eq_ico_card]
        have hsp := onesCountIco_eq (k + a) S w (i + 1) (k + a) (by omega) hka
        have hfull :
            ((Finset.Ico (i + 1) (k + a)).filter (fun j => w j = true)) =
              Finset.Ico (i + 1) (k + a) := by
          rw [Finset.filter_eq_self]
          intro j hj
          simp only [Finset.mem_Ico] at hj
          exact htrue j (by omega) hj.2
        rw [hsp, hfull, Nat.card_Ico]
        dsimp [A_ab]
        omega
      simp only [hwt, ↓reduceIte, ho, show k + (i - k) = i by omega]
  rw [hbij]
  have hfac :
      (∑ t ∈ Finset.range a, 3 ^ (A_ab + (a - 1 - t)) * 2 ^ (k + t)) =
        3 ^ A_ab * 2 ^ k * ∑ t ∈ Finset.range a, 3 ^ (a - 1 - t) * 2 ^ t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_add, pow_add]
    ring
  rw [hfac, geom_three_two_sum]

private theorem extractOneRunsFrom_spec (S k : ℕ) (w : ℕ → Bool) (hk : k ≤ S) :
    onesAfterRuns (extractOneRunsFrom S k w) =
      ((Finset.Ico k S).filter (fun j => w j = true)).card ∧
    runClusterSUnitSum (extractOneRunsFrom S k w) = wordCFrom k S w := by
  have main : ∀ m k, S - k = m → k ≤ S →
      onesAfterRuns (extractOneRunsFrom S k w) =
        ((Finset.Ico k S).filter (fun j => w j = true)).card ∧
      runClusterSUnitSum (extractOneRunsFrom S k w) = wordCFrom k S w := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm hks
      rcases eq_or_lt_of_le hks with rfl | hkS
      · rw [extractOneRunsFrom]
        simp [onesAfterRuns, runClusterSUnitSum, wordCFrom]
      · rw [extractOneRunsFrom]
        simp only [hkS, ↓reduceDIte]
        cases hwk : w k
        · simp only [Bool.false_eq_true, ↓reduceDIte]
          obtain ⟨ih_ones, ih_sum⟩ := ih (S - (k + 1)) (by omega) (k + 1) rfl (by omega)
          have hsp := onesCountIco_eq (k + 1) S w k (k + 1) (by omega) (by omega)
          have hk_none : ((Finset.Ico k (k + 1)).filter (fun j => w j = true)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j hj
            simp only [Finset.mem_Ico] at hj
            have hjk : j = k := by omega
            subst hjk
            simp [hwk]
          rw [hk_none, Finset.card_empty, zero_add] at hsp
          have hword_step : wordCFrom k S w = wordCFrom (k + 1) S w := by
            unfold wordCFrom
            have hpart : Finset.Ico k S = insert k (Finset.Ico (k + 1) S) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hpart, Finset.sum_insert (by simp), hwk]
            simp
          exact ⟨ih_ones.trans hsp.symm, ih_sum.trans hword_step.symm⟩
        · simp only [↓reduceDIte]
          let k' := runEnd S k w
          have hk_lt : k < k' := runEnd_true_pos w hkS hwk
          have hk'_le : k' ≤ S := (runEnd_bounds S k w hks).2
          obtain ⟨ih_ones, ih_sum⟩ := ih (S - k') (by omega) k' rfl hk'_le
          have hsp := onesCountIco_eq k' S w k k' (le_of_lt hk_lt) hk'_le
          have hfull :
              ((Finset.Ico k k').filter (fun j => w j = true)) = Finset.Ico k k' := by
            rw [Finset.filter_eq_self]
            intro j hj
            simp only [Finset.mem_Ico] at hj
            exact runEnd_true_of_lt w hks j hj.1 hj.2
          have hcard_run : ((Finset.Ico k k').filter (fun j => w j = true)).card = k' - k := by
            rw [hfull, Nat.card_Ico]
          have hword_split :
              wordCFrom k S w =
                (∑ i ∈ Finset.Ico k (k + (k' - k)), if w i then 3 ^ onesAfter S w i * 2 ^ i else 0) +
                  wordCFrom k' S w := by
            unfold wordCFrom
            have hpart : Finset.Ico k S = Finset.Ico k k' ∪ Finset.Ico k' S := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
            have hdisj : Disjoint (Finset.Ico k k') (Finset.Ico k' S) := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              simp only [Finset.mem_Ico] at hj1 hj2
              omega
            rw [hpart, Finset.sum_union hdisj, show k + (k' - k) = k' by omega]
          have hblk := geom_block_sum_eq S k (k' - k) w (by omega)
            (fun t ht1 ht2 => runEnd_true_of_lt w hks t ht1 (by omega))
          rw [show k + (k' - k) = k' by omega] at hblk
          refine ⟨?_, ?_⟩
          · dsimp only [k'] at ih_ones hcard_run hsp
            simpa [onesAfterRuns, ih_ones, hcard_run] using hsp.symm
          · dsimp only [k'] at ih_ones ih_sum hword_split hblk
            have hword_split' :
                wordCFrom k S w =
                  (∑ i ∈ Finset.Ico k k', if w i then 3 ^ onesAfter S w i * 2 ^ i else 0) +
                    wordCFrom k' S w := by
              rw [hword_split, show k + (k' - k) = k' by omega]
            rw [runClusterSUnitSum, ih_ones, ih_sum, hword_split', hblk]
  exact main (S - k) k rfl hk

/-- **Exact `m`-Cluster Geometric `{2, 3}` Compression (`wordC_eq_runClusterSUnitSum`):**
    for every `S : ℕ` and `w : ℕ → Bool`,
    `wordC S w = runClusterSUnitSum (extractOneRuns S w)` and
    `onesAfterRuns (extractOneRuns S w) = onesTotal S w`. -/
theorem wordC_eq_runClusterSUnitSum (S : ℕ) (w : ℕ → Bool) :
    wordC S w = runClusterSUnitSum (extractOneRuns S w) ∧
    onesAfterRuns (extractOneRuns S w) = onesTotal S w := by
  obtain ⟨h1, h2⟩ := extractOneRunsFrom_spec S 0 w (Nat.zero_le S)
  have hwc : wordCFrom 0 S w = wordC S w := by
    unfold wordCFrom wordC
    congr 1
    ext i
    simp
  have hot : ((Finset.Ico 0 S).filter (fun j => w j = true)).card = onesTotal S w := by
    unfold onesTotal
    congr 2
    ext i
    simp
  exact ⟨(h2.trans hwc).symm, h1.trans hot⟩

/-! ### 2. Prime-`p ≥ 5` Multiplicative Order & `S`-Unit GCD Filter (`SUnitClusterGcdFilter`) -/

/-- Prime `p ≥ 5` filter bundling congruence constraints on `2^S - 3^A` and `runClusterSUnitSum`. -/
structure SUnitClusterGcdFilter (p S : ℕ) (w : ℕ → Bool) : Prop where
  hp_prime : Nat.Prime p
  hp_ge5 : 5 ≤ p
  hp_dvd_D : p ∣ (2 ^ S - 3 ^ onesTotal S w)
  hratio : 3 ^ onesTotal S w < 2 ^ S

/-- Whenever a prime `p ≥ 5` divides `2^S - 3^A`, we have `(2 : ZMod p)^S = (3 : ZMod p)^A`
    and both `2, 3` are invertible units in `ZMod p` with ratio `γ = 3 · 2⁻¹` obeying
    `γ^A = 2^(S - A)` (when `A ≤ S`) and `orderOf γ ∣ p - 1`. -/
theorem two_pow_eq_three_pow_zmod_of_dvd_D {p S A : ℕ} (hp : Nat.Prime p) (_hp5 : 5 ≤ p)
    (hratio : 3 ^ A < 2 ^ S) (hdvd : p ∣ (2 ^ S - 3 ^ A)) :
    ((2 : ZMod p) ^ S = (3 : ZMod p) ^ A) ∧
    ((2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0) ∧
    (∃ u2 u3 : (ZMod p)ˣ,
      (u2 : ZMod p) = 2 ∧ (u3 : ZMod p) = 3 ∧
      (A ≤ S → (u3 * u2⁻¹) ^ A = u2 ^ (S - A)) ∧
      orderOf (u3 * u2⁻¹) ∣ p - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hz : ((2 ^ S - 3 ^ A : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  rw [Nat.cast_sub (le_of_lt hratio), Nat.cast_pow, Nat.cast_pow] at hz
  have hpow : (2 : ZMod p) ^ S = (3 : ZMod p) ^ A := sub_eq_zero.mp hz
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd (by decide) h2dvd) (by omega)
  have h3nz : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3dvd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd (by decide) h3dvd) (by omega)
  let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2nz
  let u3 : (ZMod p)ˣ := Units.mk0 (3 : ZMod p) h3nz
  refine ⟨hpow, ⟨h2nz, h3nz⟩, u2, u3, rfl, rfl, ?_, ?_⟩
  · intro hAS
    apply Units.ext
    push_cast [u2, u3]
    have hinv : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := inv_mul_cancel₀ h2nz
    calc
      ((3 : ZMod p) * (2 : ZMod p)⁻¹) ^ A
          = (3 : ZMod p) ^ A * ((2 : ZMod p)⁻¹) ^ A := mul_pow _ _ _
      _ = (2 : ZMod p) ^ S * ((2 : ZMod p)⁻¹) ^ A := by rw [← hpow]
      _ = (2 : ZMod p) ^ (S - A + A) * ((2 : ZMod p)⁻¹) ^ A := by
            rw [Nat.sub_add_cancel hAS]
      _ = (2 : ZMod p) ^ (S - A) * (((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ A) := by
            rw [pow_add, mul_pow]; ring
      _ = (2 : ZMod p) ^ (S - A) := by rw [mul_comm (2 : ZMod p), hinv, one_pow, mul_one]
  · have hlag := orderOf_dvd_card (x := u3 * u2⁻¹)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hlag

/-- **Prime-`p` GCD Filter Equivalence:**
    under `SUnitClusterGcdFilter p S w`, `p ∣ gcd(wordC S w, 2^S - 3^A)` iff the run-compressed
    `S`-unit sum `(runClusterSUnitSum (extractOneRuns S w) : ZMod p)` vanishes modulo `p`. -/
theorem prime_dvd_gcd_wordC_D_iff_clusterSum_zmod_zero {p S : ℕ} {w : ℕ → Bool}
    (hf : SUnitClusterGcdFilter p S w) :
    p ∣ Nat.gcd (wordC S w) (2 ^ S - 3 ^ onesTotal S w) ↔
      (runClusterSUnitSum (extractOneRuns S w) : ZMod p) = 0 := by
  rw [Nat.dvd_gcd_iff, (wordC_eq_runClusterSUnitSum S w).1, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hf.hp_dvd_D⟩⟩

/-- **4-Foil Isolation (`ghostWord57` at `5/7`):** `gcd(wordC 4 ghostWord57, 2^4 - 3^2) = 1`,
    excluding every prime `p ≥ 5` from dividing the cycle denominator simultaneously with `C₀`. -/
theorem ghostWord57_gcd_eq_one :
    Nat.gcd (wordC 4 ghostWord57) (2 ^ 4 - 3 ^ onesTotal 4 ghostWord57) = 1 := by
  decide

/-! ### 3. Machine-Checked Barrier `B-24`: Single-Prime `p ∣ wordC` Local-Global Gap at `D = 295` -/

private def bitWord (m k : ℕ) : Bool :=
  m.testBit k

private def w5_295 : ℕ → Bool := bitWord 63
private def w59_295 : ℕ → Bool := bitWord 231

private def wordCOneFast : ℕ → (ℕ → Bool) → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, w =>
    let res := wordCOneFast n (fun k => w (k + 1))
    (2 * res.1 + (if w 0 then 3 ^ res.2 else 0), res.2 + (if w 0 then 1 else 0))

private lemma onesTotal_shift (n : ℕ) (w : ℕ → Bool) :
    onesTotal (n + 1) w = onesTotal n (fun k => w (k + 1)) + (if w 0 then 1 else 0) := by
  unfold onesTotal
  have hbij :
      ((Finset.range (n + 1)).filter (fun k => w k = true)).card =
        ((Finset.range n).filter (fun k => w (k + 1) = true)).card +
          (if w 0 = true then 1 else 0) := by
    rw [Finset.range_eq_Ico]
    have hsplit : Finset.Ico 0 (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert]
    have h0_not : (0 : ℕ) ∉ ((Finset.Ico 1 (n + 1)).filter (fun k => w k = true)) := by simp
    have hshift :
        ((Finset.Ico 1 (n + 1)).filter (fun k => w k = true)).card =
          ((Finset.range n).filter (fun k => w (k + 1) = true)).card := by
      refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show k - 1 + 1 = k by omega]
        exact hk.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hk.2⟩
    by_cases hw0 : w 0 = true
    · simp only [hw0, ↓reduceIte, Finset.card_insert_of_notMem h0_not, hshift]
    · simp [hw0, hshift]
  exact hbij

private lemma onesAfter_shift (n : ℕ) (w : ℕ → Bool) (k : ℕ) :
    onesAfter (n + 1) w (k + 1) = onesAfter n (fun j => w (j + 1)) k := by
  unfold onesAfter
  refine Finset.card_bij (fun i _ => i - 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show i - 1 + 1 = i by omega]
    exact hi.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
    refine ⟨i + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩

private lemma onesAfter_zero_eq_onesTotal (n : ℕ) (w : ℕ → Bool) :
    onesAfter (n + 1) w 0 = onesTotal n (fun j => w (j + 1)) := by
  unfold onesAfter onesTotal
  refine Finset.card_bij (fun i _ => i - 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show i - 1 + 1 = i by omega]
    exact hi.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩

private lemma wordCOneFast_spec :
    ∀ n (w : ℕ → Bool), (wordCOneFast n w).1 = wordC n w ∧ (wordCOneFast n w).2 = onesTotal n w
  | 0, w => by simp [wordCOneFast, wordC, onesTotal]
  | n + 1, w => by
    obtain ⟨ih1, ih2⟩ := wordCOneFast_spec n (fun k => w (k + 1))
    rw [wordCOneFast, ih1, ih2, ← onesTotal_shift n w]
    refine ⟨?_, rfl⟩
    unfold wordC
    rw [Finset.sum_range_succ']
    have hsum :
        (∑ k ∈ Finset.range n,
            if w (k + 1) = true then 3 ^ onesAfter (n + 1) w (k + 1) * 2 ^ (k + 1) else 0) =
          2 * ∑ k ∈ Finset.range n,
            if w (k + 1) = true then
              3 ^ onesAfter n (fun j => w (j + 1)) k * 2 ^ k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [onesAfter_shift n w k, pow_succ']
      cases w (k + 1) <;> simp <;> try ring
    rw [hsum, onesAfter_zero_eq_onesTotal]
    cases w 0 <;> simp <;> try ring

private def checkRange295 : ℕ → ℕ → Bool
  | 0, m =>
    let res := wordCOneFast 10 (bitWord m)
    if res.2 == 6 then res.1 % 295 != 0 else true
  | k + 1, m => checkRange295 k m && checkRange295 k (m + 2 ^ k)

private lemma checkRange295_spec (k base : ℕ) (hk : checkRange295 k base = true) :
    ∀ m, base ≤ m → m < base + 2 ^ k →
      (wordCOneFast 10 (bitWord m)).2 = 6 →
      (wordCOneFast 10 (bitWord m)).1 % 295 ≠ 0 := by
  induction k generalizing base with
  | zero =>
    intro m hm1 hm2
    have hmeq : m = base := by rw [Nat.pow_zero] at hm2; omega
    subst hmeq
    intro h6
    unfold checkRange295 at hk
    have hbeq : ((wordCOneFast 10 (bitWord m)).2 == 6) = true := beq_iff_eq.mpr h6
    dsimp only at hk
    rw [hbeq] at hk
    simpa [bne_iff_ne, ne_eq] using hk
  | succ k ih =>
    intro m hm1 hm2 h6
    unfold checkRange295 at hk
    rw [Bool.and_eq_true] at hk
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rcases lt_or_ge m (base + 2 ^ k) with hlt | hge
    · exact ih base hk.1 m hm1 hlt h6
    · exact ih (base + 2 ^ k) hk.2 m hge (by omega) h6

private theorem checkRange295_top_eq_true : checkRange295 10 0 = true := by
  decide

private def packWordBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 then 1 else 0) + 2 * packWordBits n (fun k => w (k + 1))

private lemma packWordBits_lt (n : ℕ) (w : ℕ → Bool) : packWordBits n w < 2 ^ n := by
  induction n generalizing w with
  | zero => simp [packWordBits]
  | succ n ih =>
    have ih' := ih (fun k => w (k + 1))
    rw [packWordBits, pow_succ']
    cases w 0 <;> simp <;> omega

private lemma packWordBits_testBit (n : ℕ) (w : ℕ → Bool) :
    ∀ k < n, (packWordBits n w).testBit k = w k := by
  induction n generalizing w with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [packWordBits]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      cases w 0 <;> simp
    | succ k' =>
      rw [Nat.testBit_succ]
      have hdiv : ((if w 0 then 1 else 0) + 2 * packWordBits n (fun j => w (j + 1))) / 2 =
          packWordBits n (fun j => w (j + 1)) := by
        cases w 0 <;> simp; omega
      rw [hdiv, ih (fun j => w (j + 1)) k' (by omega)]

/-- **Barrier `B-24` (Single-Prime `p ∣ wordC` Local-Global `S`-Unit Gap at `D = 295 = 5 × 59`):**
    for `S = 10`, `A = 6`, `D = 2^10 - 3^6 = 295 = 5 * 59`:
    1. Every prime divisor `p ∣ (2^10 - 3^6)` (`5` and `59`) admits an explicit weight-`6`
       parity word `w` (`w5_295` with `wordC = 665 = 5 * 133` and `w59_295` with `wordC = 1121 = 59 * 19`)
       satisfying `p ∣ Nat.gcd (wordC 10 w) (2^10 - 3^6)` and `(runClusterSUnitSum (extractOneRuns 10 w) : ZMod p) = 0`.
    2. Yet across **every** `w : ℕ → Bool` with `onesTotal 10 w = 6`, `(2^10 - 3^6) ∤ wordC 10 w`!
    Thus testing single primes `p ∣ D` independently without enforcing simultaneous joint
    CRT divisibility cannot separate local `S`-unit solutions from nonexistent global integer cycles. -/
theorem local_prime_s_unit_obstruction_barrier_295 :
    (2 ^ 10 - 3 ^ 6 = 295 ∧ Nat.Prime 5 ∧ Nat.Prime 59 ∧ 5 * 59 = 295) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ (2 ^ 10 - 3 ^ 6) →
      ∃ w : ℕ → Bool, onesTotal 10 w = 6 ∧
        p ∣ Nat.gcd (wordC 10 w) (2 ^ 10 - 3 ^ onesTotal 10 w)) ∧
    (∀ w : ℕ → Bool, onesTotal 10 w = 6 → ¬ ((2 ^ 10 - 3 ^ 6) ∣ wordC 10 w)) := by
  have hcheck := checkRange295_top_eq_true
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro p hp hdvd
    have hp_or : p = 5 ∨ p = 59 := by
      have h295 : 2 ^ 10 - 3 ^ 6 = 5 * 59 := by decide
      rw [h295] at hdvd
      rcases hp.dvd_mul.mp hdvd with h5 | h59
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h59)
    rcases hp_or with rfl | rfl
    · refine ⟨w5_295, by decide, by decide⟩
    · refine ⟨w59_295, by decide, by decide⟩
  · intro w hw6
    let mVal : ℕ := packWordBits 10 w
    have hm_lt : mVal < 1024 := by
      simpa [mVal] using packWordBits_lt 10 w
    have hbit_eq : ∀ k < 10, bitWord mVal k = w k := by
      intro k hk
      exact packWordBits_testBit 10 w k hk
    have h_ones : onesTotal 10 (bitWord mVal) = onesTotal 10 w := by
      unfold onesTotal
      exact congrArg Finset.card (Finset.filter_congr fun k hk => by
        have hk10 : k < 10 := Finset.mem_range.mp hk
        rw [hbit_eq k hk10])
    have h_oa : ∀ k < 10, onesAfter 10 (bitWord mVal) k = onesAfter 10 w k := by
      intro k _
      unfold onesAfter
      exact congrArg Finset.card (Finset.filter_congr fun i hi => by
        have hi10 : i < 10 := (Finset.mem_Ioo.mp hi).2
        rw [hbit_eq i hi10])
    have h_wc : wordC 10 (bitWord mVal) = wordC 10 w := by
      unfold wordC
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk10 : k < 10 := Finset.mem_range.mp hk
      rw [hbit_eq k hk10, h_oa k hk10]
    have hfast := wordCOneFast_spec 10 (bitWord mVal)
    have hw6' : (wordCOneFast 10 (bitWord mVal)).2 = 6 := by
      rw [hfast.2, h_ones, hw6]
    have hm_prop := checkRange295_spec 10 0 hcheck mVal (Nat.zero_le _) (by simpa using hm_lt) hw6'
    have hmod_ne : wordC 10 (bitWord mVal) % 295 ≠ 0 := by
      simpa [hfast.1] using hm_prop
    rw [← h_wc]
    intro hdvd
    exact hmod_ne (Nat.mod_eq_zero_of_dvd hdvd)

end CollatzAnalytic.MultiTermSUnitCluster
