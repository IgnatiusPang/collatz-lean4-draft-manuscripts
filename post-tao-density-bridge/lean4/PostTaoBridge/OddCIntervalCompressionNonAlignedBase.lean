/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCIntervalCompressionSuperCramerCore

/-!
# Odd-`c` Non-Aligned Interval Remainder & Extreme-Point TV Base (`PT #342`, File 1/2)

Standalone, `MeasureTheory`-free (in theorem statements), `native_decide`-free, `sorryAx`-free
foundation building on `PostTaoBridge.OddCIntervalCompressionSuperCramerCore` (zero duplicated
definitions) and formalising unconditionally for every odd `c` (`c % 2 = 1`), all `n s x0 m : ℕ`
with `0 < m`:
1. Exact full-block plus trailing-remainder decomposition of `[x0, x0 + m)` modulo `L = 2 ^ (n + s)`,
   exact remainder sum `∑ v, N_rem v = R`, the unconditional box constraint `N_rem v ≤ 2 ^ n`, and
   the exact positive-excess total-variation formula
   `tvDistUnif (empiricalLaw I (nextParityBitsC c n s)) = (∑ v, max (N_rem v - R / 2^s) 0) / m`.
2. The exact discrete extreme-point TV bound `exactExtremeTVBound n s m` (matching `w142b`
   `max_ratio = 1.0000`), proved unconditionally via the `a ≤ q` / `q + 1 ≤ a` counting split,
   together with exact universal sharpness (`ratio = 1`) at BOTH boundary remainders `R = 1` and
   `R = 2 ^ (n + s) - 1` (`1 ≤ s`).
3. The smooth concave remainder envelope `smoothConcaveTVBound n s m = R * (L - R) / (m * L)` and
   its exact monotone chain:
   `exactExtremeTVBound n s m ≤ smoothConcaveTVBound n s m ≤ 2 ^ (n + s) / (4 * m)`
   and `smoothConcaveTVBound n s m ≤ R / m`, giving a strict `4x` improvement over `PT #341`'s
   `2 ^ (n + s) / m`.

## External Attribution
- `hailstone_trio` / `rStation collatz_518`: uniform interval labelled-image compression framing.
- Reuses `OddCIntervalCompressionBase`, `OddCIntervalCompressionCore`,
  `OddCIntervalCompressionCarryBase`, and `OddCIntervalCompressionSuperCramerCore`.

## Scope & Closure Posture
`collatz_conjecture_closed = false`, `unconditional_c_prime_gt_cramer_achieved = false`.
-/

namespace PostTaoBridge.OddCIntervalCompressionNonAlignedBase

open scoped BigOperators Classical
open PostTaoBridge.OddCIntervalCompressionBase
open PostTaoBridge.OddCIntervalCompressionCore
open PostTaoBridge.OddCIntervalCompressionCarryBase

/-! ## 1. Block-Remainder Decomposition & Unconditional Box Constraint -/

/-- Trailing remainder length `R = m mod 2 ^ (n + s)` beyond aligned `2 ^ (n + s)`-blocks. -/
def remLen (n s m : ℕ) : ℕ :=
  m % 2 ^ (n + s)

/-- Trailing remainder sub-interval `[x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s), x0 + m)`. -/
def remInterval (n s x0 m : ℕ) : Finset ℕ :=
  Finset.Ico (x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s)) (x0 + m)

/-- Remainder multiplicity `N_rem(v)` of the next-`s` parity word `v` on `remInterval`. -/
def remCountC (c n s x0 m : ℕ) (v : Fin s → Bool) : ℕ :=
  ((remInterval n s x0 m).filter (fun x => nextParityBitsC c n s x = v)).card

/-- Full-block count: on every aligned block `[a, a + 2 ^ (n + s))`, each `v : Fin s → Bool`
appears identically `2 ^ n` times under `nextParityBitsC c n s`. -/
theorem fullBlock_nextParityBitsC_card {c : ℕ} (hc : c % 2 = 1)
    (n s a : ℕ) (v : Fin s → Bool) :
    ((Finset.Ico a (a + 2 ^ (n + s))).filter (fun x => nextParityBitsC c n s x = v)).card =
      2 ^ n := by
  have hbi : Finset.Ico a (a + 2 ^ (n + s)) =
      (Finset.Ico a (a + 2 ^ n)).biUnion (fun x => wordFibreTranslateSet c n x s) :=
    Ico_eq_biUnion_wordFibreTranslateSet c n a s
  rw [hbi, Finset.filter_biUnion,
    Finset.card_biUnion (fun x hx y hy hne =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (pairwiseDisjoint_wordFibreTranslateSet c n a s hx hy hne))]
  simp [card_wordFibreTranslateSet_filter_nextParityBitsC hc n _ s v]

/-- Exact block-remainder partition of `[x0, x0 + m)`. -/
theorem interval_eq_full_union_rem (n s x0 m : ℕ) :
    Finset.Ico x0 (x0 + m) =
      Finset.Ico x0 (x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s)) ∪ remInterval n s x0 m ∧
    Disjoint (Finset.Ico x0 (x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s))) (remInterval n s x0 m) := by
  have hmul_le : (m / 2 ^ (n + s)) * 2 ^ (n + s) ≤ m := Nat.div_mul_le_self m _
  refine ⟨?_, ?_⟩
  · ext x; simp only [remInterval, Finset.mem_Ico, Finset.mem_union]; omega
  · rw [Finset.disjoint_left]; intro x h1 h2
    have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega

/-- Cardinality of the trailing remainder interval equals `remLen n s m`. -/
theorem remInterval_card (n s x0 m : ℕ) :
    (remInterval n s x0 m).card = remLen n s m := by
  unfold remInterval remLen
  simp only [Nat.card_Ico]
  have hm_eq : (m / 2 ^ (n + s)) * 2 ^ (n + s) + m % 2 ^ (n + s) = m := by
    have := Nat.div_add_mod m (2 ^ (n + s)); rw [mul_comm] at this; exact this
  omega

/-- Exact count on `Q` consecutive full `2 ^ (n + s)`-blocks. -/
theorem fullBlocks_nextParityBitsC_card {c : ℕ} (hc : c % 2 = 1)
    (n s x0 Q : ℕ) (v : Fin s → Bool) :
    ((Finset.Ico x0 (x0 + Q * 2 ^ (n + s))).filter (fun x => nextParityBitsC c n s x = v)).card =
      Q * 2 ^ n := by
  let L := 2 ^ (n + s)
  have hLpos : 0 < L := pow_pos (by omega) (n + s)
  have hblocks : Finset.Ico x0 (x0 + Q * L) =
      (Finset.range Q).biUnion (fun k => Finset.Ico (x0 + k * L) (x0 + k * L + L)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hlo, hhi⟩
      refine ⟨(x - x0) / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega), ?_, ?_⟩
      · have hdm := Nat.div_mul_le_self (x - x0) L; omega
      · have hdm := Nat.div_add_mod (x - x0) L
        have hmod := Nat.mod_lt (x - x0) hLpos
        rw [mul_comm] at hdm
        have : ((x - x0) / L) * L + L > x - x0 := by linarith
        omega
    · rintro ⟨k, hk, h1, h2⟩
      have hle : (k + 1) * L ≤ Q * L := Nat.mul_le_mul_right L hk
      rw [Nat.succ_mul] at hle
      exact ⟨by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ)
      (fun k => Finset.Ico (x0 + k * L) (x0 + k * L + L)) := by
    intro k1 _ k2 _ hne
    change Disjoint (Finset.Ico (x0 + k1 * L) (x0 + k1 * L + L))
      (Finset.Ico (x0 + k2 * L) (x0 + k2 * L + L))
    rw [Finset.disjoint_left]; intro x h1 h2
    have hb1 := Finset.mem_Ico.mp h1; have hb2 := Finset.mem_Ico.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k1 + 1) * L ≤ k2 * L := Nat.mul_le_mul_right L hlt
      rw [Nat.succ_mul] at hle; omega
    · have hle : (k2 + 1) * L ≤ k1 * L := Nat.mul_le_mul_right L hgt
      rw [Nat.succ_mul] at hle; omega
  rw [hblocks, Finset.filter_biUnion,
    Finset.card_biUnion (fun k1 hk1 k2 hk2 hne =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hk1 hk2 hne))]
  simp [L, fullBlock_nextParityBitsC_card hc n s _ v]

/-- Exact block-remainder count split: `N_I(v) = (m / 2 ^ (n + s)) * 2 ^ n + N_rem(v)`. -/
theorem interval_nextParityBitsC_count_split {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (v : Fin s → Bool) :
    ((Finset.Ico x0 (x0 + m)).filter (fun x => nextParityBitsC c n s x = v)).card =
      (m / 2 ^ (n + s)) * 2 ^ n + remCountC c n s x0 m v := by
  have hpart := interval_eq_full_union_rem n s x0 m
  rw [hpart.1, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hpart.2),
    fullBlocks_nextParityBitsC_card hc n s x0 (m / 2 ^ (n + s)) v]
  rfl

/-- Exact sum of remainder counts equals `remLen n s m`. -/
theorem sum_remCountC_eq (c n s x0 m : ℕ) :
    ∑ v : Fin s → Bool, remCountC c n s x0 m v = remLen n s m := by
  have hreal : (∑ v : Fin s → Bool, (remCountC c n s x0 m v : ℝ)) = (remLen n s m : ℝ) := by
    unfold remCountC
    rw [← empirical_event_card_eq_sum (remInterval n s x0 m) (nextParityBitsC c n s) Finset.univ]
    have hfilt : (remInterval n s x0 m).filter (fun x => nextParityBitsC c n s x ∈ Finset.univ) =
        remInterval n s x0 m := by ext x; simp
    rw [hfilt, remInterval_card]
  exact_mod_cast hreal

/-- **Unconditional Box Constraint**: every remainder count satisfies `N_rem(v) ≤ 2 ^ n`. -/
theorem remCountC_le_two_pow {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (v : Fin s → Bool) :
    remCountC c n s x0 m v ≤ 2 ^ n := by
  let a := x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s)
  have hm_eq : (m / 2 ^ (n + s)) * 2 ^ (n + s) + m % 2 ^ (n + s) = m := by
    have := Nat.div_add_mod m (2 ^ (n + s)); rw [mul_comm] at this; exact this
  have hrem_lt : m % 2 ^ (n + s) < 2 ^ (n + s) := Nat.mod_lt m (pow_pos (by omega) (n + s))
  have hsub : remInterval n s x0 m ⊆ Finset.Ico a (a + 2 ^ (n + s)) := by
    intro x hx
    have hxb := Finset.mem_Ico.mp hx
    exact Finset.mem_Ico.mpr ⟨hxb.1, by omega⟩
  unfold remCountC
  calc ((remInterval n s x0 m).filter (fun x => nextParityBitsC c n s x = v)).card
      ≤ ((Finset.Ico a (a + 2 ^ (n + s))).filter (fun x => nextParityBitsC c n s x = v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ = 2 ^ n := fullBlock_nextParityBitsC_card hc n s a v

/-- Exact deviation identity on `[x0, x0 + m)` expressed purely via the trailing remainder. -/
theorem empiricalLaw_sub_unif_eq_rem {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) (v : Fin s → Bool) :
    empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s) v - 1 / (2 : ℝ) ^ s =
      ((remCountC c n s x0 m v : ℝ) - (remLen n s m : ℝ) / (2 : ℝ) ^ s) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hm_eq : (m / 2 ^ (n + s)) * 2 ^ (n + s) + remLen n s m = m := by
    unfold remLen
    have := Nat.div_add_mod m (2 ^ (n + s)); rw [mul_comm] at this; exact this
  have hm_real : (m : ℝ) = ((m / 2 ^ (n + s) : ℕ) : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ s +
      (remLen n s m : ℝ) := by
    have h : (m : ℝ) = ((m / 2 ^ (n + s) : ℕ) : ℝ) * (2 : ℝ) ^ (n + s) +
        (remLen n s m : ℝ) := by exact_mod_cast hm_eq.symm
    rw [h, pow_add]; ring
  unfold empiricalLaw
  rw [interval_nextParityBitsC_count_split hc n s x0 m v, Nat.card_Ico,
    show x0 + m - x0 = m by omega]
  push_cast
  field_simp [hm_pos.ne', h2s_pos.ne']
  rw [hm_real]; ring

/-- General positive-excess identity for any zero-sum function on a finite type:
`(1 / 2) * ∑ i, |g i| = ∑ i, max (g i) 0`. -/
theorem half_sum_abs_eq_sum_max_zero {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (hsum : ∑ i : ι, g i = 0) :
    (1 / 2 : ℝ) * ∑ i : ι, |g i| = ∑ i : ι, max (g i) 0 := by
  have hpt : ∀ x : ℝ, |x| = 2 * max x 0 - x := fun x => by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · push Not at h
      rw [abs_of_neg h, max_eq_right h.le]; ring
  have hrew : ∑ i : ι, |g i| = 2 * ∑ i : ι, max (g i) 0 - ∑ i : ι, g i := by
    calc ∑ i : ι, |g i|
        = ∑ i : ι, (2 * max (g i) 0 - g i) := Finset.sum_congr rfl fun i _ => hpt (g i)
      _ = ∑ i : ι, 2 * max (g i) 0 - ∑ i : ι, g i := Finset.sum_sub_distrib _ _
      _ = 2 * ∑ i : ι, max (g i) 0 - ∑ i : ι, g i := by rw [← Finset.mul_sum]
  rw [hrew, hsum, sub_zero]; ring

/-- **Exact Positive-Excess TV Formula** on every arbitrary-length interval `[x0, x0 + m)`. -/
theorem tvDistUnif_interval_nextParityBitsC_eq_pos_excess {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) :
    tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) =
      (∑ v : Fin s → Bool,
        max ((remCountC c n s x0 m v : ℝ) - (remLen n s m : ℝ) / (2 : ℝ) ^ s) 0) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  let g : (Fin s → Bool) → ℝ := fun v =>
    empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s) v - 1 / (2 : ℝ) ^ s
  have hsum_g : ∑ v : Fin s → Bool, g v = 0 := by
    have hne : (Finset.Ico x0 (x0 + m)).Nonempty := ⟨x0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    simp only [g, Finset.sum_sub_distrib, sum_empiricalLaw_eq_one hne,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [h2s_pos.ne']; ring
  unfold tvDistUnif
  change (1 / 2 : ℝ) * ∑ v : Fin s → Bool, |g v| = _
  rw [half_sum_abs_eq_sum_max_zero g hsum_g, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [g]
  rw [empiricalLaw_sub_unif_eq_rem hc n s x0 m hm v]
  conv_lhs => arg 2; rw [show (0 : ℝ) = 0 / (m : ℝ) by rw [zero_div]]
  exact max_div_div_right hm_pos.le _ _

/-! ## 2. Exact Discrete Extreme-Point TV Bound & Universal Sharpness -/

/-- Exact discrete extreme-point upper bound on `tvDistUnif` for remainder `R = m mod 2 ^ (n + s)`
subject to the unconditional box constraint `0 ≤ N_rem(v) ≤ 2 ^ n` (matching `w142b`). -/
noncomputable def exactExtremeTVBound (n s m : ℕ) : ℝ :=
  let R := m % 2 ^ (n + s)
  let q := R / 2 ^ n
  let r := R % 2 ^ n
  let mu := (R : ℝ) / (2 : ℝ) ^ s
  ((q : ℝ) * ((2 : ℝ) ^ n - mu) + max ((r : ℝ) - mu) 0) / (m : ℝ)

theorem exactExtremeTVBound_nonneg (n s m : ℕ) :
    0 ≤ exactExtremeTVBound n s m := by
  unfold exactExtremeTVBound
  dsimp only
  have hR_lt : m % 2 ^ (n + s) < 2 ^ (n + s) := Nat.mod_lt m (pow_pos (by omega) (n + s))
  have hmu_le : ((m % 2 ^ (n + s) : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ (2 : ℝ) ^ n := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
    have : ((m % 2 ^ (n + s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + s) := by exact_mod_cast hR_lt.le
    rw [pow_add] at this
    have : ((m % 2 ^ (n + s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ s := by
      simpa [pow_add] using this
    linarith
  have hnum : 0 ≤ ((m % 2 ^ (n + s) / 2 ^ n : ℕ) : ℝ) *
      ((2 : ℝ) ^ n - ((m % 2 ^ (n + s) : ℕ) : ℝ) / (2 : ℝ) ^ s) +
      max (((m % 2 ^ (n + s) % 2 ^ n : ℕ) : ℝ) -
        ((m % 2 ^ (n + s) : ℕ) : ℝ) / (2 : ℝ) ^ s) 0 := by
    have h1 : 0 ≤ ((m % 2 ^ (n + s) / 2 ^ n : ℕ) : ℝ) *
        ((2 : ℝ) ^ n - ((m % 2 ^ (n + s) : ℕ) : ℝ) / (2 : ℝ) ^ s) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hmu_le)
    have h2 : 0 ≤ max (((m % 2 ^ (n + s) % 2 ^ n : ℕ) : ℝ) -
        ((m % 2 ^ (n + s) : ℕ) : ℝ) / (2 : ℝ) ^ s) 0 := le_max_right _ _
    linarith
  exact div_nonneg hnum (by positivity)

theorem exactExtremeTVBound_of_dvd (n s m : ℕ) (hdvd : 2 ^ (n + s) ∣ m) :
    exactExtremeTVBound n s m = 0 := by
  unfold exactExtremeTVBound
  have hmod : m % 2 ^ (n + s) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp [hmod]

/-- **Box Extreme-Point Lemma**: for any `f : ι → ℕ` with `|ι| = K`, `f i ≤ B`, and `∑ i, f i = R`
(`R < K * B`), the positive excess above `mu = R / K` is maximised by placing `q = R / B`
coordinates at `B` and one coordinate at `r = R % B`. -/
theorem sum_max_sub_le_extreme_point (B K R : ℕ) (hK : 0 < K) (hR : R < K * B)
    {ι : Type*} [Fintype ι] (_hcard : Fintype.card ι = K)
    (f : ι → ℕ) (hbound : ∀ i, f i ≤ B) (hsum : ∑ i, f i = R) :
    let q := R / B
    let r := R % B
    let mu := (R : ℝ) / (K : ℝ)
    ∑ i, max ((f i : ℝ) - mu) 0 ≤ (q : ℝ) * ((B : ℝ) - mu) + max ((r : ℝ) - mu) 0 := by
  intro q r mu
  let A : Finset ι := Finset.univ.filter (fun i => mu ≤ (f i : ℝ))
  have hpos_sum : ∑ i : ι, max ((f i : ℝ) - mu) 0 = ∑ i ∈ A, ((f i : ℝ) - mu) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => mu ≤ (f i : ℝ))]
    have h1 : ∑ i ∈ A, max ((f i : ℝ) - mu) 0 = ∑ i ∈ A, ((f i : ℝ) - mu) :=
      Finset.sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬mu ≤ (f i : ℝ)),
        max ((f i : ℝ) - mu) 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hlt : (f i : ℝ) < mu := lt_of_not_ge (Finset.mem_filter.mp hi).2
        exact max_eq_right (by linarith)
    change ∑ i ∈ A, max ((f i : ℝ) - mu) 0 +
      ∑ i ∈ Finset.univ.filter (fun i : ι => ¬mu ≤ (f i : ℝ)), max ((f i : ℝ) - mu) 0 = _
    rw [h1, h2, add_zero]
  have hsub_eq : ∑ i ∈ A, ((f i : ℝ) - mu) = (∑ i ∈ A, (f i : ℝ)) - (A.card : ℝ) * mu := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmu_nn : 0 ≤ mu := div_nonneg (by positivity) hK_pos.le
  have hB_ge_mu : 0 ≤ (B : ℝ) - mu := by
    have : (R : ℝ) ≤ (K : ℝ) * (B : ℝ) := by exact_mod_cast hR.le
    have : mu ≤ (B : ℝ) := (div_le_iff₀ hK_pos).mpr (by linarith)
    linarith
  rw [hpos_sum, hsub_eq]
  by_cases ha : A.card ≤ q
  · have hsum_le : ∑ i ∈ A, (f i : ℝ) ≤ (A.card : ℝ) * (B : ℝ) := by
      calc ∑ i ∈ A, (f i : ℝ)
          ≤ ∑ _i ∈ A, (B : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hbound i
        _ = (A.card : ℝ) * (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have ha_le : (A.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha
    have hstep : (A.card : ℝ) * ((B : ℝ) - mu) ≤ (q : ℝ) * ((B : ℝ) - mu) :=
      mul_le_mul_of_nonneg_right ha_le hB_ge_mu
    have hmax_nn : 0 ≤ max ((r : ℝ) - mu) 0 := le_max_right _ _
    linarith
  · push Not at ha
    have ha_ge : (q : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast ha
    have hsum_nat : ∑ i ∈ A, f i ≤ R :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq hsum
    have hR_eq : R = q * B + r := by
      dsimp only [q, r]
      have := Nat.div_add_mod R B; rw [mul_comm] at this; exact this.symm
    have hsum_le : ∑ i ∈ A, (f i : ℝ) ≤ (q : ℝ) * (B : ℝ) + (r : ℝ) := by
      have : (∑ i ∈ A, f i : ℕ) ≤ q * B + r := by omega
      exact_mod_cast this
    have hmu_ge : ((q : ℝ) + 1) * mu ≤ (A.card : ℝ) * mu :=
      mul_le_mul_of_nonneg_right ha_ge hmu_nn
    have hmax_ge : (r : ℝ) - mu ≤ max ((r : ℝ) - mu) 0 := le_max_left _ _
    linarith

/-- **Unconditional Exact Discrete Extreme-Point TV Bound (`PT #342`)**:
for every odd `c`, all `n s x0 m : ℕ` (`0 < m`),
`tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) ≤ exactExtremeTVBound n s m`. -/
theorem tvDistUnif_interval_nextParityBitsC_le_exactExtreme {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) :
    tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) ≤
      exactExtremeTVBound n s m := by
  rw [tvDistUnif_interval_nextParityBitsC_eq_pos_excess hc n s x0 m hm]
  unfold exactExtremeTVBound
  dsimp only
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hK : 0 < 2 ^ s := pow_pos (by omega) s
  have hR : remLen n s m < 2 ^ s * 2 ^ n := by
    unfold remLen
    rw [show 2 ^ s * 2 ^ n = 2 ^ (n + s) by rw [pow_add, mul_comm]]
    exact Nat.mod_lt m (pow_pos (by omega) (n + s))
  have hcard : Fintype.card (Fin s → Bool) = 2 ^ s := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hbound := sum_max_sub_le_extreme_point (2 ^ n) (2 ^ s) (remLen n s m) hK hR hcard
    (remCountC c n s x0 m) (remCountC_le_two_pow hc n s x0 m) (sum_remCountC_eq c n s x0 m)
  simpa [remLen] using hbound

/-- **Universal Exact Sharpness at `R = 1`**: whenever `m % 2 ^ (n + s) = 1`, the exact discrete
extreme-point bound is attained with ratio identically `1` for every odd `c`, `n`, `s`, and `x0`. -/
theorem tvDistUnif_interval_sharp_rem_one {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) (hR : m % 2 ^ (n + s) = 1) :
    tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) =
      exactExtremeTVBound n s m ∧
    exactExtremeTVBound n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ) := by
  have h2s_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.one_le_pow s 2 (by omega)
  have hmu_le1 : (1 : ℝ) / (2 : ℝ) ^ s ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h2s_ge
  have hext : exactExtremeTVBound n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ) := by
    unfold exactExtremeTVBound
    dsimp only
    rw [hR]
    by_cases hn : n = 0
    · subst hn
      simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.cast_one, Nat.cast_zero, one_mul]
      rw [max_eq_right (sub_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ s))]
      ring
    · have h2n_gt1 : 1 < 2 ^ n := by
        calc 1 = 2 ^ 0 := by norm_num
          _ < 2 ^ n := Nat.pow_lt_pow_right (by omega) (Nat.pos_of_ne_zero hn)
      rw [Nat.div_eq_of_lt h2n_gt1, Nat.mod_eq_of_lt h2n_gt1]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one]
      rw [max_eq_left (by linarith)]
  rw [hext, tvDistUnif_interval_nextParityBitsC_eq_pos_excess hc n s x0 m hm]
  refine ⟨?_, rfl⟩
  let a := x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s)
  let v0 := nextParityBitsC c n s a
  have hm_eq : (m / 2 ^ (n + s)) * 2 ^ (n + s) + 1 = m := by
    have := Nat.div_add_mod m (2 ^ (n + s)); rw [mul_comm, hR] at this; exact this
  have hrem_eq : remInterval n s x0 m = {a} := by
    ext x; simp only [remInterval, a, Finset.mem_Ico, Finset.mem_singleton]; omega
  have hcnt : ∀ v : Fin s → Bool, remCountC c n s x0 m v = if v = v0 then 1 else 0 := fun v => by
    unfold remCountC
    rw [hrem_eq]
    by_cases hv : v = v0
    · subst hv; simp [v0, Finset.filter_singleton]
    · simp only [hv, ↓reduceIte, Finset.filter_singleton,
        show ¬(nextParityBitsC c n s a = v) from Ne.symm hv, Finset.card_empty]
  congr 1
  have hlen : remLen n s m = 1 := by unfold remLen; exact hR
  rw [hlen, Nat.cast_one, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)]
  have h1 : max ((remCountC c n s x0 m v0 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ s) 0 =
      1 - 1 / (2 : ℝ) ^ s := by
    rw [hcnt v0]; simp only [↓reduceIte, Nat.cast_one]
    exact max_eq_left (by linarith)
  have h2 : ∑ v ∈ (Finset.univ : Finset (Fin s → Bool)).erase v0,
      max ((remCountC c n s x0 m v : ℝ) - (1 : ℝ) / (2 : ℝ) ^ s) 0 = 0 :=
    Finset.sum_eq_zero fun v hv => by
      rw [hcnt v]; simp only [Finset.ne_of_mem_erase hv, ↓reduceIte, Nat.cast_zero]
      exact max_eq_right (by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ s by positivity])
  rw [h1, h2, add_zero]

/-- **Universal Exact Sharpness at `R = 2 ^ (n + s) - 1`**: whenever `m % 2 ^ (n + s) = 2 ^ (n + s) - 1`
and `1 ≤ s`, the exact discrete extreme-point bound is attained with ratio identically `1` for
every odd `c`, `n`, `s ≥ 1`, and `x0`. -/
theorem tvDistUnif_interval_sharp_rem_max {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) (hR : m % 2 ^ (n + s) = 2 ^ (n + s) - 1) :
    tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) =
      exactExtremeTVBound n s m ∧
    exactExtremeTVBound n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ) := by
  have h2n_pos : 0 < 2 ^ n := pow_pos (by omega) n
  have h2s_pos : 0 < 2 ^ s := pow_pos (by omega) s
  have hL_eq : 2 ^ (n + s) = 2 ^ s * 2 ^ n := by rw [pow_add, mul_comm]
  have h2s_rpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h2s_pos
  have hinv_le1 : 1 / (2 : ℝ) ^ s ≤ 1 := by rw [div_le_one h2s_rpos]; exact h2s_ge1
  have hR_real : ((2 ^ (n + s) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ s - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow (n + s) 2 (by omega)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, pow_add]
  have hmu_eq : ((2 ^ (n + s) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ s = (2 : ℝ) ^ n - 1 / (2 : ℝ) ^ s := by
    rw [hR_real]; field_simp [h2s_rpos.ne']
  have hext : exactExtremeTVBound n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ) := by
    unfold exactExtremeTVBound
    dsimp only
    rw [hR]
    have hqr : 2 ^ (n + s) - 1 = (2 ^ s - 1) * 2 ^ n + (2 ^ n - 1) := by
      have hsub : (2 ^ s - 1) * 2 ^ n = 2 ^ s * 2 ^ n - 2 ^ n := by rw [Nat.sub_mul, one_mul]
      have hle : 2 ^ n ≤ 2 ^ s * 2 ^ n := Nat.le_mul_of_pos_left _ h2s_pos
      rw [hL_eq, hsub]; omega
    have hq_val : (2 ^ (n + s) - 1) / 2 ^ n = 2 ^ s - 1 := by
      rw [hqr, show (2 ^ s - 1) * 2 ^ n + (2 ^ n - 1) = (2 ^ n - 1) + (2 ^ s - 1) * 2 ^ n by omega,
        Nat.add_mul_div_right _ _ h2n_pos, Nat.div_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n), zero_add]
    have hr_val : (2 ^ (n + s) - 1) % 2 ^ n = 2 ^ n - 1 := by
      rw [hqr, show (2 ^ s - 1) * 2 ^ n + (2 ^ n - 1) = (2 ^ n - 1) + (2 ^ s - 1) * 2 ^ n by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n)]
    rw [hq_val, hr_val, hmu_eq, Nat.cast_sub h2s_pos, Nat.cast_sub h2n_pos,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hneg : ((2 : ℝ) ^ n - 1) - ((2 : ℝ) ^ n - 1 / (2 : ℝ) ^ s) ≤ 0 := by linarith
    rw [max_eq_right hneg, add_zero]
    congr 1
    field_simp [h2s_rpos.ne']
    ring
  rw [hext, tvDistUnif_interval_nextParityBitsC_eq_pos_excess hc n s x0 m hm]
  refine ⟨?_, rfl⟩
  let a := x0 + (m / 2 ^ (n + s)) * 2 ^ (n + s)
  let y0 := a + (2 ^ (n + s) - 1)
  let v0 := nextParityBitsC c n s y0
  have hm_eq : (m / 2 ^ (n + s)) * 2 ^ (n + s) + (2 ^ (n + s) - 1) = m := by
    have := Nat.div_add_mod m (2 ^ (n + s)); rw [mul_comm, hR] at this; exact this
  have hfull_eq : Finset.Ico a (a + 2 ^ (n + s)) = remInterval n s x0 m ∪ {y0} ∧
      Disjoint (remInterval n s x0 m) {y0} := by
    have hLpos : 0 < 2 ^ (n + s) := pow_pos (by omega) (n + s)
    refine ⟨?_, ?_⟩
    · ext x; simp only [remInterval, a, y0, Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      omega
    · rw [Finset.disjoint_singleton_right]
      simp only [remInterval, a, y0, Finset.mem_Ico]; omega
  have hcnt : ∀ v : Fin s → Bool,
      remCountC c n s x0 m v = if v = v0 then 2 ^ n - 1 else 2 ^ n := fun v => by
    have hfb := fullBlock_nextParityBitsC_card hc n s a v
    rw [hfull_eq.1, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hfull_eq.2)] at hfb
    change remCountC c n s x0 m v + (({y0} : Finset ℕ).filter
      (fun x => nextParityBitsC c n s x = v)).card = 2 ^ n at hfb
    by_cases hv : v = v0
    · subst hv; simp only [↓reduceIte]; simp only [v0, Finset.filter_singleton, ↓reduceIte,
        Finset.card_singleton] at hfb; exact Nat.eq_sub_of_add_eq hfb
    · simp only [hv, ↓reduceIte]
      simp only [Finset.filter_singleton, show ¬(nextParityBitsC c n s y0 = v) from Ne.symm hv,
        ↓reduceIte, Finset.card_empty, add_zero] at hfb
      exact hfb
  congr 1
  have hlen : remLen n s m = 2 ^ (n + s) - 1 := by unfold remLen; exact hR
  rw [hlen, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)]
  have h1 : max ((remCountC c n s x0 m v0 : ℝ) - ((2 ^ (n + s) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ s) 0 = 0 := by
    rw [hcnt v0, hmu_eq]; simp only [↓reduceIte]
    rw [Nat.cast_sub h2n_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact max_eq_right (by linarith)
  have h2 : ∑ v ∈ (Finset.univ : Finset (Fin s → Bool)).erase v0,
      max ((remCountC c n s x0 m v : ℝ) - ((2 ^ (n + s) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ s) 0 =
      ((2 ^ s - 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ s) := by
    have hterm : ∀ v ∈ (Finset.univ : Finset (Fin s → Bool)).erase v0,
        max ((remCountC c n s x0 m v : ℝ) - ((2 ^ (n + s) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ s) 0 =
        1 / (2 : ℝ) ^ s := fun v hv => by
      rw [hcnt v, hmu_eq]; simp only [Finset.ne_of_mem_erase hv, ↓reduceIte, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [show (2 : ℝ) ^ n - ((2 : ℝ) ^ n - 1 / (2 : ℝ) ^ s) = 1 / (2 : ℝ) ^ s by ring]
      exact max_eq_left (by positivity)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [h1, h2, zero_add, Nat.cast_sub h2s_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp [h2s_rpos.ne']

/-! ## 3. Smooth Concave Remainder Bound & `4x` Quadratic Envelope -/

/-- Smooth concave remainder bound `R * (L - R) / (m * L)` for `L = 2 ^ (n + s)` and
`R = m mod 2 ^ (n + s)`. -/
noncomputable def smoothConcaveTVBound (n s m : ℕ) : ℝ :=
  let L := (2 : ℝ) ^ (n + s)
  let R := ((m % 2 ^ (n + s) : ℕ) : ℝ)
  R * (L - R) / ((m : ℝ) * L)

theorem smoothConcaveTVBound_nonneg (n s m : ℕ) :
    0 ≤ smoothConcaveTVBound n s m := by
  unfold smoothConcaveTVBound
  dsimp only
  have hR_le : ((m % 2 ^ (n + s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + s) := by
    exact_mod_cast (Nat.mod_lt m (pow_pos (by omega) (n + s))).le
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hR_le)) (by positivity)

theorem smoothConcaveTVBound_of_dvd (n s m : ℕ) (hdvd : 2 ^ (n + s) ∣ m) :
    smoothConcaveTVBound n s m = 0 := by
  unfold smoothConcaveTVBound
  simp [Nat.mod_eq_zero_of_dvd hdvd]

/-- Exact dominance of the discrete extreme-point bound by the smooth concave envelope. -/
theorem exactExtremeTVBound_le_smoothConcave (n s m : ℕ) :
    exactExtremeTVBound n s m ≤ smoothConcaveTVBound n s m := by
  unfold exactExtremeTVBound smoothConcaveTVBound
  dsimp only
  set R_nat : ℕ := m % 2 ^ (n + s)
  set q : ℕ := R_nat / 2 ^ n
  set r : ℕ := R_nat % 2 ^ n
  set B : ℝ := (2 : ℝ) ^ n
  set K : ℝ := (2 : ℝ) ^ s
  set L : ℝ := (2 : ℝ) ^ (n + s)
  set R : ℝ := (R_nat : ℝ)
  set mu : ℝ := R / K
  have hB_pos : 0 < B := by positivity
  have hK_pos : 0 < K := by positivity
  have hL_pos : 0 < L := by positivity
  have hL_eq : L = B * K := by dsimp [L, B, K]; rw [pow_add]
  have hR_eq : R = (q : ℝ) * B + (r : ℝ) := by
    have : R_nat = q * 2 ^ n + r := by
      have := Nat.div_add_mod R_nat (2 ^ n); rw [mul_comm] at this; exact this.symm
    have hr : (R_nat : ℝ) = (q : ℝ) * (2 : ℝ) ^ n + (r : ℝ) := by exact_mod_cast this
    exact hr
  have hr_lt : (r : ℝ) < B := by
    change ((R_nat % 2 ^ n : ℕ) : ℝ) < (2 : ℝ) ^ n
    have hlt : R_nat % 2 ^ n < 2 ^ n := Nat.mod_lt R_nat (pow_pos (by omega) n)
    have : ((R_nat % 2 ^ n : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hlt
    simpa using this
  have hR_le_L : R ≤ L := by
    change ((m % 2 ^ (n + s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + s)
    have hle : m % 2 ^ (n + s) ≤ 2 ^ (n + s) := (Nat.mod_lt m (pow_pos (by omega) (n + s))).le
    have : ((m % 2 ^ (n + s) : ℕ) : ℝ) ≤ ((2 ^ (n + s) : ℕ) : ℝ) := by exact_mod_cast hle
    simpa using this
  have hrhs_eq : R * (L - R) / ((m : ℝ) * L) = (R * (L - R) / L) / (m : ℝ) := by
    rw [div_div, mul_comm L (m : ℝ)]
  rw [hrhs_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hmu_div : mu / B = R / L := by
    dsimp only [mu]; rw [div_div, hL_eq, mul_comm K B]
  by_cases hrmu : (r : ℝ) ≤ mu
  · rw [max_eq_right (by linarith), add_zero]
    have hqB_le : (q : ℝ) * B ≤ R := by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    have hlhs : (q : ℝ) * (B - mu) = (q : ℝ) * B * ((L - R) / L) := by
      have h1 : B - mu = B * (1 - mu / B) := by field_simp [hB_pos.ne']
      rw [h1, hmu_div, show 1 - R / L = (L - R) / L by field_simp [hL_pos.ne']]
      ring
    have hrhs : R * (L - R) / L = R * ((L - R) / L) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hqB_le (div_nonneg (sub_nonneg.mpr hR_le_L) hL_pos.le)
  · push Not at hrmu
    rw [max_eq_left (by linarith)]
    have hprod : R * (L - R) / L = R - R * mu / B := by
      have h1 : R ^ 2 / L = R * mu / B := by
        dsimp only [mu]; rw [hL_eq]; field_simp [hB_pos.ne', hK_pos.ne']
      rw [show R * (L - R) / L = R - R ^ 2 / L by field_simp [hL_pos.ne'], h1]
    have hlhs : (q : ℝ) * (B - mu) + ((r : ℝ) - mu) = R - ((q : ℝ) + 1) * mu := by linarith
    have hlt_q1 : R / B ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ hB_pos]; linarith
    have hstep : (R / B) * mu ≤ ((q : ℝ) + 1) * mu :=
      mul_le_mul_of_nonneg_right hlt_q1 (div_nonneg (by positivity) hK_pos.le)
    have hr_rew : R * mu / B = (R / B) * mu := by ring
    linarith

/-- **Quadratic `4x` Envelope**: `smoothConcaveTVBound n s m ≤ 2 ^ (n + s) / (4 * m)`. -/
theorem smoothConcaveTVBound_le_quarter_L_div_m (n s m : ℕ) :
    smoothConcaveTVBound n s m ≤ (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) := by
  by_cases hm : m = 0
  · subst hm; simp [smoothConcaveTVBound]
  unfold smoothConcaveTVBound
  dsimp only
  set L : ℝ := (2 : ℝ) ^ (n + s)
  set R : ℝ := ((m % 2 ^ (n + s) : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hL_pos : 0 < L := by positivity
  rw [div_le_div_iff₀ (mul_pos hm_pos hL_pos) (mul_pos (by norm_num) hm_pos)]
  have hsq : 0 ≤ (L - 2 * R) ^ 2 := sq_nonneg _
  nlinarith

/-- Remainder-linear dominance: `smoothConcaveTVBound n s m ≤ (m % 2 ^ (n + s)) / m`. -/
theorem smoothConcaveTVBound_le_rem_div_m (n s m : ℕ) :
    smoothConcaveTVBound n s m ≤ ((m % 2 ^ (n + s) : ℕ) : ℝ) / (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp [smoothConcaveTVBound]
  unfold smoothConcaveTVBound
  dsimp only
  set L : ℝ := (2 : ℝ) ^ (n + s)
  set R : ℝ := ((m % 2 ^ (n + s) : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hL_pos : 0 < L := by positivity
  rw [div_le_div_iff₀ (mul_pos hm_pos hL_pos) hm_pos]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ R by positivity) (show (0 : ℝ) ≤ R * (m : ℝ) by positivity)]

/-- Direct `4x` domination over `PT #341`'s `2 ^ (n + s) / m`. -/
theorem exactExtremeTVBound_le_quarter_L_div_m (n s m : ℕ) :
    exactExtremeTVBound n s m ≤ (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) :=
  (exactExtremeTVBound_le_smoothConcave n s m).trans (smoothConcaveTVBound_le_quarter_L_div_m n s m)

end PostTaoBridge.OddCIntervalCompressionNonAlignedBase

-- <!-- APAF Bioinformatics | OddCIntervalCompressionNonAlignedBase.lean | Approved | 2027-01-01 -->
