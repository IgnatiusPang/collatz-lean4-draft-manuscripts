/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.CriticalLpHelpers

/-!
# `CollatzSynthesis.StationaryL2PolyBound`

Establishes unconditionally (zero Fourier assumptions) the critical `p = 2` polynomial
stationary `L²` bound
`(1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * syracIterDist s s w)^2 ≤ 22 * (s + 1)^5`
for every `s ≥ 1`, via `ExactPrefixGood` buckets on `l.sum ≤ 5 * s` and the
exponential tilt `t = 3 / 2` tail bound `(32 / 81)^s` on `5 * s < l.sum`.
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open Real CollatzLean CollatzAnalytic CollatzSynthesis

noncomputable section

/-! ## 1. `ExactPrefixGood` Buckets & `syracIterScaledNat` Fibre Bound -/

/-- Exact binary-ternary prefix slack predicate on halving tuples `l : List ℕ`. -/
def ExactPrefixGood (d : ℕ) (l : List ℕ) : Prop :=
  (∀ r < l.length, 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + d)) ∧
    3 ^ l.length ≤ 2 ^ (l.sum + d)

/-- Disjointness-enforcing minimal bucket `d` for `ExactPrefixGood`. -/
def IsExactBucket (d : ℕ) (l : List ℕ) : Prop :=
  ExactPrefixGood d l ∧ (d = 0 ∨ ¬ ExactPrefixGood (d - 1) l)

lemma exactPrefixGood_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {l : List ℕ}
    (h : ExactPrefixGood d₁ l) : ExactPrefixGood d₂ l :=
  ⟨fun r hr => (h.1 r hr).trans (Nat.pow_le_pow_right (by decide) (by omega)),
   h.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private lemma stLp_sum_take_ge {l₀ : List ℕ} (hl₀ : ∀ a ∈ l₀, 1 ≤ a) :
    ∀ k ≤ l₀.length, k ≤ (l₀.take k).sum := by
  induction l₀ with
  | nil => intro k hk; simp at hk; subst hk; simp
  | cons a l' ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.sum_cons]
      have ha1 : 1 ≤ a := hl₀ a (by simp)
      have hih := ih (fun x hx => hl₀ x (by simp [hx])) k' (by simp at hk; omega)
      omega

lemma exactPrefixGood_of_ge_len {s d : ℕ} (hsd : s ≤ d) {l : List ℕ}
    (hlen : l.length = s) (hpos : ∀ a ∈ l, 1 ≤ a) :
    ExactPrefixGood d l := by
  have h3_le_4 : ∀ n : ℕ, 3 ^ n ≤ 2 ^ (2 * n) := fun n => by
    calc 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
      _ = (2 ^ 2) ^ n := by norm_num
      _ = 2 ^ (2 * n) := by rw [← pow_mul]
  refine ⟨fun r hr => ?_, ?_⟩
  · have hk := stLp_sum_take_ge hpos (r + 1) (by omega)
    exact (h3_le_4 r).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have hls : l.length ≤ l.sum := by simpa using stLp_sum_take_ge hpos l.length le_rfl
    exact (h3_le_4 l.length).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma exists_isExactBucket_le {n : ℕ} {l : List ℕ} (h : ExactPrefixGood n l) :
    ∃ d ∈ Finset.range (n + 1), IsExactBucket d l := by
  induction n with
  | zero => exact ⟨0, Finset.mem_range.mpr (by omega), h, Or.inl rfl⟩
  | succ k ih =>
    by_cases hk : ExactPrefixGood k l
    · obtain ⟨d, hd, hbk⟩ := ih hk
      exact ⟨d, Finset.mem_range.mpr (by rw [Finset.mem_range] at hd; omega), hbk⟩
    · exact ⟨k + 1, Finset.mem_range.mpr (by omega), h, Or.inr hk⟩

lemma isExactBucket_unique {d₁ d₂ : ℕ} {l : List ℕ}
    (h1 : IsExactBucket d₁ l) (h2 : IsExactBucket d₂ l) : d₁ = d₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h2.2.resolve_left (by omega)) (exactPrefixGood_mono (by omega) h1.1)
  · exact (h1.2.resolve_left (by omega)) (exactPrefixGood_mono (by omega) h2.1)

lemma syracIterScaledNat_le_of_exactPrefixGood {d : ℕ} {l : List ℕ}
    (hpg : ExactPrefixGood d l) :
    syracIterScaledNat l.sum l ≤ l.length * 2 ^ d * 2 ^ l.sum := by
  rcases hpg with ⟨hpg1, _⟩
  rw [syracIterScaledNat_eq_sum]
  calc ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
      ≤ ∑ _r ∈ Finset.range l.length, 2 ^ d * 2 ^ l.sum := by
        refine Finset.sum_le_sum fun r hr => ?_
        have h3_le := hpg1 r (Finset.mem_range.mp hr)
        have hsum_le : (l.take (r + 1)).sum ≤ l.sum := by
          conv_rhs => rw [← List.take_append_drop (r + 1) l]
          rw [List.sum_append]; exact Nat.le_add_right _ _
        calc 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
            ≤ 2 ^ ((l.take (r + 1)).sum + d) * 2 ^ (l.sum - (l.take (r + 1)).sum) :=
              Nat.mul_le_mul_right _ h3_le
          _ = 2 ^ d * (2 ^ (l.take (r + 1)).sum * 2 ^ (l.sum - (l.take (r + 1)).sum)) := by
              rw [pow_add]; ring
          _ = 2 ^ d * 2 ^ l.sum := by rw [← pow_add, Nat.add_sub_cancel' hsum_le]
    _ = l.length * 2 ^ d * 2 ^ l.sum := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

theorem exactPrefixGood_fiber_card_le {s d S : ℕ} (u : ZMod (3 ^ s)) :
    (((boundedTuples S s).filter (fun l =>
      ExactPrefixGood d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℝ) ≤
      (s : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ S / (3 : ℝ) ^ s + 1 := by
  have := neZero_three_pow s
  let S_fin := (boundedTuples S s).filter (fun l =>
    ExactPrefixGood d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)
  let Q : ℕ := 3 ^ s
  let M : ℕ := s * 2 ^ d * 2 ^ S
  let target : ZMod Q := (2 : ZMod Q) ^ S * u
  let qmap : List ℕ → ℕ := fun l => (syracIterScaledNat S l) / Q
  have hmap : ∀ l ∈ S_fin, qmap l ∈ Finset.range (M / Q + 1) := fun l hl => by
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    have hlen : l.length = s := (mem_boundedTuples_iff.mp hbd).1
    have hle : syracIterScaledNat S l ≤ M := by
      rw [← hsum]; exact (syracIterScaledNat_le_of_exactPrefixGood hpg).trans_eq (by rw [hlen, hsum])
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hinj : Set.InjOn qmap S_fin := fun l₁ hl₁ l₂ hl₂ heq => by
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hlen1 := (mem_boundedTuples_iff.mp hbd1).1
    have hlen2 := (mem_boundedTuples_iff.mp hbd2).1
    have hpos1 : ∀ a ∈ l₁, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1
    have hpos2 : ∀ a ∈ l₂, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1
    have hz1 : ((syracIterScaledNat S l₁ : ℕ) : ZMod Q) = target := by
      rw [show syracIterScaledNat S l₁ = syracIterScaledNat l₁.sum l₁ by rw [hsum1],
        syracIterScaledNat_zmod_eq s l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S l₂ : ℕ) : ZMod Q) = target := by
      rw [show syracIterScaledNat S l₂ = syracIterScaledNat l₂.sum l₂ by rw [hsum2],
        syracIterScaledNat_zmod_eq s l₂, hsum2, hoff2]
    have hnat_eq : syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ := by
      rw [hsum1, hsum2]
      calc syracIterScaledNat S l₁ = Q * qmap l₁ + syracIterScaledNat S l₁ % Q := (Nat.div_add_mod _ Q).symm
        _ = Q * qmap l₂ + syracIterScaledNat S l₂ % Q := by
            rw [heq, ← ZMod.val_natCast, hz1, ← hz2, ZMod.val_natCast]
        _ = syracIterScaledNat S l₂ := Nat.div_add_mod _ Q
    exact syracIterScaledNat_injective (hlen1.trans hlen2.symm) (hsum1.trans hsum2.symm) hpos1 hpos2 hnat_eq
  have hcard_r : (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  have hdiv_r : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) :=
    (le_div_iff₀ hQ_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M Q)
  calc (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := hcard_r
    _ ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = (s : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ S / (3 : ℝ) ^ s + 1 := by dsimp [M, Q]; push_cast; ring

/-! ## 2. Critical `L²` Bucket Tail & `5 * s < l.sum` MGF Tail Bounds -/

private lemma exactPrefixGood_tail_le_l2 (s d : ℕ) (hs : 1 ≤ s) (_hd : 1 ≤ d) :
    geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) ≤
      (s : ℝ) * (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
  have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) :=
    summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)
  have hval : geomRealExpect (fun a : ℕ => (1 / 2 : ℝ) ^ a) = 1 / 3 := by
    rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)]; norm_num
  let ind_r : ℕ → List ℕ → ℝ := fun r l =>
    if 2 ^ ((l.take r).sum + (d - 1)) < 3 ^ (r - 1) ∨
      (r = s ∧ 2 ^ ((l.take r).sum + (d - 1)) < 3 ^ s) then 1 else 0
  have himp : ∀ l : List ℕ, l.length = s → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) ≤
        ∑ r ∈ Finset.Icc 1 s, ind_r r l := by
    intro l hlen _
    by_cases hpg : ExactPrefixGood (d - 1) l
    · simp only [hpg, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num
    · simp only [hpg, not_false_eq_true, ↓reduceIte]
      unfold ExactPrefixGood at hpg; push Not at hpg
      by_cases h1 : ∀ r < l.length, 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + (d - 1))
      · have hs_bad : 2 ^ ((l.take s).sum + (d - 1)) < 3 ^ s := by
          rw [← hlen, List.take_length]; exact hpg h1
        have hsm : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs, le_rfl⟩
        have hsing := Finset.single_le_sum (s := Finset.Icc 1 s) (f := fun r => ind_r r l)
          (fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num) hsm
        have hval1 : ind_r s l = 1 := by dsimp [ind_r]; simp [hs_bad]
        linarith
      · push Not at h1
        obtain ⟨r0, hr0, hbad0⟩ := h1
        have hrm : r0 + 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsing := Finset.single_le_sum (s := Finset.Icc 1 s) (f := fun r => ind_r r l)
          (fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num) hrm
        have hval1 : ind_r (r0 + 1) l = 1 := by dsimp [ind_r]; simp [hbad0]
        linarith
  have hmono := geomRealTupleExpect_mono_of_bd s (max 1 (s : ℝ)) (by positivity) _ _
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num,
      (Finset.sum_le_sum fun _ _ => (by dsimp [ind_r]; split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans (by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact le_trans (by exact_mod_cast (by omega : s + 1 - 1 ≤ s)) (le_max_right _ _))⟩) himp
  rw [geomRealTupleExpect_finset_sum_of_bd (Finset.Icc 1 s) s 1 (by norm_num) _
    (fun _ _ _ _ _ => by dsimp [ind_r]; split_ifs <;> norm_num)] at hmono
  have hterm : ∀ r ∈ Finset.Icc 1 s,
      geomRealTupleExpect s (ind_r r) ≤ (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
    intro r hr; rw [Finset.mem_Icc] at hr
    have hrs : s = r + (s - r) := by omega
    let ind₁ : List ℕ → ℝ := fun l₁ =>
      if 2 ^ (l₁.sum + (d - 1)) < 3 ^ (r - 1) ∨
        (r = s ∧ 2 ^ (l₁.sum + (d - 1)) < 3 ^ s) then 1 else 0
    have hrew_app : geomRealTupleExpect s (ind_r r) =
        geomRealTupleExpect (r + (s - r)) (fun l => ind₁ (l.take r)) := by
      conv_lhs => arg 1; rw [hrs]
    rw [hrew_app, geomRealTupleExpect_append_split r (s - r) (fun l₁ _ => ind₁ l₁)]
    have hconst1 : (fun l₁ : List ℕ => geomRealTupleExpect (s - r) (fun _ => ind₁ l₁)) = ind₁ :=
      funext fun l₁ => by
        rw [show (fun _ : List ℕ => ind₁ l₁) = fun _ => ind₁ l₁ * 1 by funext _; ring,
          geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    simp_rw [hconst1]
    have hind := geomRealTupleExpect_indicator_le_prod (m := r)
      (P := fun l₁ => 2 ^ (l₁.sum + (d - 1)) < 3 ^ (r - 1) ∨
        (r = s ∧ 2 ^ (l₁.sum + (d - 1)) < 3 ^ s))
      (f := fun a : ℕ => (1 / 2 : ℝ) ^ a)
      (C := (3 : ℝ) ^ r * (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))
      (by positivity) (fun _ => by positivity) hsumm fun l₁ _ _ hP => by
      have h3r : 2 ^ (l₁.sum + (d - 1)) < 3 ^ r := by
        rcases hP with h1 | ⟨rfl, h2⟩
        · exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        · exact h2
      have hpow_le : (2 : ℝ) ^ (l₁.sum + (d - 1)) ≤ (3 : ℝ) ^ r := by exact_mod_cast h3r.le
      rw [list_map_pow_prod]
      have h2sum_pos : (0 : ℝ) < (2 : ℝ) ^ l₁.sum := by positivity
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
      have hhalf_eq : ((1 / 2 : ℝ) ^ l₁.sum) = ((2 : ℝ) ^ l₁.sum)⁻¹ := by simp [one_div]
      have h2m_eq : (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (d - 1))⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [pow_add] at hpow_le
      rw [hhalf_eq, h2m_eq]
      calc (1 : ℝ) = ((2 : ℝ) ^ l₁.sum * (2 : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ (d - 1))⁻¹ * ((2 : ℝ) ^ l₁.sum)⁻¹ := by
            field_simp [h2sum_pos.ne', h2d_pos.ne']
        _ ≤ (3 : ℝ) ^ r * ((2 : ℝ) ^ (d - 1))⁻¹ * ((2 : ℝ) ^ l₁.sum)⁻¹ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity)
    rw [hval] at hind
    refine hind.trans_eq ?_
    calc (3 : ℝ) ^ r * (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ r
        = ((3 : ℝ) * (1 / 3 : ℝ)) ^ r * (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by norm_num
  calc geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0)
      ≤ ∑ _r ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := hmono.trans (Finset.sum_le_sum hterm)
    _ = (s : ℝ) * (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

private lemma geomRealTupleExpect_sum_gt_five_s_le (s : ℕ) :
    geomRealTupleExpect s (fun l => if 5 * s < l.sum then (1 : ℝ) else 0) ≤ (32 / 81 : ℝ) ^ s := by
  let t : ℝ := (3 / 2 : ℝ)
  have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) :=
    summable_geomRealExpect_pow_ratio (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)
  have hval : geomRealExpect (fun a => t ^ a) = 3 := by
    rw [geomRealExpect_pow_ratio (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)]; dsimp [t]; norm_num
  have hind := geomRealTupleExpect_indicator_le_prod (m := s)
    (P := fun l => 5 * s < l.sum) (f := fun a => t ^ a)
    (C := (2 / 3 : ℝ) ^ (5 * s)) (by positivity) (fun _ => by positivity) hsumm
    fun l _ _ hlt => by
      rw [list_map_pow_prod]
      have hpow : t ^ (5 * s) ≤ t ^ l.sum := pow_le_pow_right₀ (by dsimp [t]; norm_num) hlt.le
      calc (1 : ℝ) = (2 / 3 : ℝ) ^ (5 * s) * t ^ (5 * s) := by
            rw [← mul_pow]; dsimp [t]; norm_num
        _ ≤ (2 / 3 : ℝ) ^ (5 * s) * t ^ l.sum := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [hval] at hind
  refine hind.trans_eq ?_
  calc (2 / 3 : ℝ) ^ (5 * s) * (3 : ℝ) ^ s
      = ((2 / 3 : ℝ) ^ 5) ^ s * (3 : ℝ) ^ s := by rw [pow_mul]
    _ = (((2 / 3 : ℝ) ^ 5) * 3) ^ s := by rw [← mul_pow]
    _ = (32 / 81 : ℝ) ^ s := by norm_num

private lemma stLp_bucket_density_le (s d S : ℕ) (w : ZMod (3 ^ s)) :
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) ≤
      ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by
  have := neZero_three_pow s
  let P_fin := (boundedTuples S s).filter (fun l =>
    IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w)
  have hcard_eq : geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
      (P_fin.card : ℝ) * (1 / 2 : ℝ) ^ S := by
    have h1 := geomRealTupleExpect_eq_finset_sum_of_sum_eq s S S le_rfl
      (fun l => IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w)
    have hflt : ((boundedTuples S s).filter (fun l => l.sum = S ∧ (IsExactBucket d l ∧ l.sum = S ∧
        syracIterOffset (halfMod3Pow s) l = w))).card = P_fin.card := by
      congr 1; ext l; simp only [Finset.mem_filter, P_fin]; tauto
    rw [hflt] at h1
    rw [← h1]
    refine geomRealTupleExpect_congr_len s _ _ fun l _ _ => ?_
    by_cases hc : IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w
    · simp [hc]
    · simp [hc]
  rw [hcard_eq]
  by_cases hne : P_fin.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    rcases Finset.mem_filter.mp hl₀ with ⟨hbd₀, hbk₀, hsum₀, _⟩
    have h3_le_2 : 3 ^ s ≤ 2 ^ (S + d) := by
      rw [← (mem_boundedTuples_iff.mp hbd₀).1, ← hsum₀]; exact hbk₀.1.2
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have h32_le : (3 : ℝ) ^ s * (1 / 2 : ℝ) ^ S ≤ (2 : ℝ) ^ d := by
      have h32_r : (3 : ℝ) ^ s ≤ (2 : ℝ) ^ (S + d) := by exact_mod_cast h3_le_2
      rw [pow_add] at h32_r
      calc (3 : ℝ) ^ s * (1 / 2 : ℝ) ^ S = (3 : ℝ) ^ s / (2 : ℝ) ^ S := by rw [one_div, inv_pow]; ring
        _ ≤ ((2 : ℝ) ^ S * (2 : ℝ) ^ d) / (2 : ℝ) ^ S := div_le_div_of_nonneg_right h32_r h2S_pos.le
        _ = (2 : ℝ) ^ d := by field_simp [h2S_pos.ne']
    have hsub : P_fin ⊆ (boundedTuples S s).filter (fun l =>
        ExactPrefixGood d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w) :=
      fun l hl => by rcases Finset.mem_filter.mp hl with ⟨h1, h2, h3, h4⟩; exact Finset.mem_filter.mpr ⟨h1, h2.1, h3, h4⟩
    have hcard_le : (P_fin.card : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ S / (3 : ℝ) ^ s + 1 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (exactPrefixGood_fiber_card_le w)
    calc (3 : ℝ) ^ s * ((P_fin.card : ℝ) * (1 / 2 : ℝ) ^ S)
        ≤ (3 : ℝ) ^ s * (((s : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ S / (3 : ℝ) ^ s + 1) * (1 / 2 : ℝ) ^ S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
      _ = (s : ℝ) * (2 : ℝ) ^ d + (3 : ℝ) ^ s * (1 / 2 : ℝ) ^ S := by
          rw [one_div, inv_pow]; field_simp [h2S_pos.ne', show (3 : ℝ) ^ s ≠ 0 by positivity]
      _ ≤ (s : ℝ) * (2 : ℝ) ^ d + (2 : ℝ) ^ d := by linarith
      _ = ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by push_cast; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]; positivity

private lemma stationary_l2_add_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-! ## 3. Principal Declaration (`stationary_l2_poly_bound`) -/

/-- Unconditionally (zero Fourier assumptions), the normalised stationary Syracuse measure
    satisfies `(1 / 3^s) * ∑ w : ZMod (3^s), (3^s * syracIterDist s s w)^2 ≤ 22 * (s + 1)^5`
    for all `s ≥ 1`. -/
theorem stationary_l2_poly_bound :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syracIterDist s s w) ^ 2 ≤
        C_2 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
  refine ⟨22, by norm_num, fun s hs => ?_⟩
  have := neZero_three_pow s
  let g_core : ℕ → ZMod (3 ^ s) → ℝ := fun d w =>
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
  let g_tail : ZMod (3 ^ s) → ℝ := fun w =>
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
  have hgc_nn : ∀ d w, 0 ≤ g_core d w := fun d w => by
    dsimp [g_core]
    exact mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hgt_nn : ∀ w, 0 ≤ g_tail w := fun w => by
    dsimp [g_tail]
    exact mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hdecomp : ∀ w : ZMod (3 ^ s),
      (3 : ℝ) ^ s * syracIterDist s s w =
        (∑ d ∈ Finset.range (s + 1), g_core d w) + g_tail w := by
    intro w
    change (3 : ℝ) ^ s * geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = w then 1 else 0) = _
    have hsplit : geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        (∑ d ∈ Finset.range (s + 1), geomRealTupleExpect s (fun l =>
          if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)) +
          geomRealTupleExpect s (fun l =>
            if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (s + 1)) s 1 (by norm_num) _
          (fun _ _ _ _ _ => by split_ifs <;> norm_num),
        ← geomRealTupleExpect_add_of_bd s (s + 1 : ℝ) (by positivity) _ _
          (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
            (Finset.sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans (by simp)⟩)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by
            split_ifs
            · exact_mod_cast Nat.le_add_left 1 s
            · positivity⟩)]
      refine geomRealTupleExpect_congr_len s _ _ fun l hlen hpos => ?_
      by_cases hw : syracIterOffset (halfMod3Pow s) l = w
      · by_cases h5 : l.sum ≤ 5 * s
        · have hpg_s : ExactPrefixGood s l := exactPrefixGood_of_ge_len le_rfl hlen hpos
          obtain ⟨d₀, hd₀_mem, hbk₀⟩ := exists_isExactBucket_le hpg_s
          have hsum_d : (∑ d ∈ Finset.range (s + 1),
              if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w
              then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single d₀
              (fun d _ hne => ite_eq_right_iff.mpr fun h => absurd (isExactBucket_unique h.1 hbk₀) hne)
              (fun h => absurd hd₀_mem h)]
            simp [hbk₀, h5, hw]
          have h5n : ¬ (5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w) := by omega
          have hzero : (if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h h5n
          have hlhs : (if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd hw h
          rw [hlhs, hsum_d, hzero, add_zero]
        · have h5n : 5 * s < l.sum := by omega
          simp [hw, h5, h5n]
      · simp [hw]
    rw [hsplit, mul_add, Finset.mul_sum]
  have hlinf_core : ∀ d ∈ Finset.range (s + 1), ∀ w : ZMod (3 ^ s),
      g_core d w ≤ (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := fun d _ w => by
    dsimp [g_core]
    have hexp_split : geomRealTupleExpect s (fun l =>
        if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.Icc s (5 * s), geomRealTupleExpect s (fun l =>
          if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc s (5 * s)) s 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_congr_len s _ _ fun l hlen hpos => ?_
      by_cases hcond : IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w
      · have hls_ge : s ≤ l.sum := by
          rw [← hlen]; simpa using stLp_sum_take_ge hpos l.length le_rfl
        have hS_mem : l.sum ∈ Finset.Icc s (5 * s) := Finset.mem_Icc.mpr ⟨hls_ge, hcond.2.1⟩
        rw [Finset.sum_eq_single l.sum
          (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd h.2.1.symm hne)
          (fun h => absurd hS_mem h)]
        simp [hcond]
      · rw [Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun h =>
          absurd ⟨h.1, by rw [h.2.1]; exact (Finset.mem_Icc.mp hS).2, h.2.2⟩ hcond]
        simp [hcond]
    rw [hexp_split, Finset.mul_sum]
    calc ∑ S ∈ Finset.Icc s (5 * s), (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
          if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
        ≤ ∑ _S ∈ Finset.Icc s (5 * s), ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d :=
          Finset.sum_le_sum fun S _ => stLp_bucket_density_le s d S w
      _ = (((Finset.Icc s (5 * s)).card : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * ((s + 1 : ℕ) : ℝ)) * (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc s (5 * s)).card ≤ 5 * (s + 1) := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := by ring
  have hl1_core : ∀ d ∈ Finset.range (s + 1),
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w ≤
        2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := fun d _ => by
    have hsum_w : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w ≤
        geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0) := by
      dsimp [g_core]
      rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      have hws : ∀ l : List ℕ, (∑ w : ZMod (3 ^ s),
          if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
          if IsExactBucket d l ∧ l.sum ≤ 5 * s then (1 : ℝ) else 0 := fun l => by
        by_cases hls : IsExactBucket d l ∧ l.sum ≤ 5 * s
        · have heq : (∑ w : ZMod (3 ^ s),
              if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
              ∑ w : ZMod (3 ^ s), if w = syracIterOffset (halfMod3Pow s) l then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => by simp [hls, eq_comm]
          rw [heq, Finset.sum_ite_eq' Finset.univ]; simp [hls]
        · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hls]; simp [hls]
      simp_rw [hws]
      rw [← mul_assoc, show (1 / (3 : ℝ) ^ s) * (3 : ℝ) ^ s = 1 by
        field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity], one_mul]
      exact geomRealTupleExpect_mono_of_bd s 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun l _ _ => by by_cases hbk : IsExactBucket d l <;> simp [hbk]; split_ifs <;> norm_num)
    refine hsum_w.trans ?_
    by_cases hd0 : d = 0
    · subst hd0
      have hle1 : geomRealTupleExpect s (fun l => if IsExactBucket 0 l then (1 : ℝ) else 0) ≤ 1 :=
        geomRealTupleExpect_le_const s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
      have hs1_ge : (1 : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) := by
        simp; exact_mod_cast (by omega : 1 ≤ 2 * (s + 1))
      exact hle1.trans hs1_ge
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hbad_le : geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0) ≤
          geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) :=
        geomRealTupleExpect_mono_of_bd s 1 (by norm_num) _ _
          (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
          (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
          (fun l _ _ => by
            by_cases hbk : IsExactBucket d l
            · simp [hbk, hbk.2.resolve_left hd0]
            · split_ifs <;> norm_num)
      have htail := hbad_le.trans (exactPrefixGood_tail_le_l2 s d hs hd1)
      have hexp : (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-(d : ℝ)) := by
        rw [Nat.cast_sub hd1, Nat.cast_one, show -((d : ℝ) - 1) = 1 + -(d : ℝ) by ring,
          Real.rpow_add (by norm_num), Real.rpow_one]
      rw [hexp] at htail
      have hs_le : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s
      calc geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0)
          ≤ (s : ℝ) * (2 * (2 : ℝ) ^ (-(d : ℝ))) := htail
        _ = 2 * (s : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by ring
        _ ≤ 2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by gcongr
  have hl2_core : ∀ d ∈ Finset.range (s + 1),
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2 ≤
        10 * ((s + 1 : ℕ) : ℝ) ^ 3 := fun d hd => by
    let M_d : ℝ := 5 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d
    have hpt : ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2 ≤ M_d * ∑ w : ZMod (3 ^ s), g_core d w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlinf_core d hd w) (hgc_nn d w)
    have h2id : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2
        ≤ (1 / (3 : ℝ) ^ s) * (M_d * ∑ w : ZMod (3 ^ s), g_core d w) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = M_d * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w) := by ring
      _ ≤ M_d * (2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left (hl1_core d hd) (by positivity)
      _ = 10 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ))) := by
          dsimp [M_d]; ring
      _ = 10 * ((s + 1 : ℕ) : ℝ) ^ 3 := by rw [h2id, mul_one]
  have hcore_tot : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2 ≤ 10 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
    have hcs : ∀ w : ZMod (3 ^ s),
        (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2 ≤
          ((s + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.range (s + 1), (g_core d w) ^ 2 := fun w => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (s + 1))
        (fun _ => (1 : ℝ)) (fun d => g_core d w)
      simpa using h1
    calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2
        ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            ((s + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.range (s + 1), (g_core d w) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hcs w) (by positivity)
      _ = ((s + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.range (s + 1),
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring_nf
      _ ≤ ((s + 1 : ℕ) : ℝ) * ∑ _d ∈ Finset.range (s + 1), (10 * ((s + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl2_core) (by positivity)
      _ = 10 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hl1_tail : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_tail w ≤ (32 / 81 : ℝ) ^ s := by
    dsimp [g_tail]
    rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    have hsum_eq : (fun l => ∑ w : ZMod (3 ^ s),
        if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        fun l => if 5 * s < l.sum then (1 : ℝ) else 0 := funext fun l => by
      by_cases h5 : 5 * s < l.sum
      · have heq : (∑ w : ZMod (3 ^ s),
            if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
            ∑ w : ZMod (3 ^ s), if w = syracIterOffset (halfMod3Pow s) l then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun _ _ => by simp [h5, eq_comm]
        rw [heq, Finset.sum_ite_eq' Finset.univ]; simp [h5]
      · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 h5]; simp [h5]
    rw [hsum_eq, ← mul_assoc, show (1 / (3 : ℝ) ^ s) * (3 : ℝ) ^ s = 1 by
      field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity], one_mul]
    exact geomRealTupleExpect_sum_gt_five_s_le s
  have htail_tot : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) ^ 5 := by
    have hlinf_tail : ∀ w : ZMod (3 ^ s), g_tail w ≤ (32 / 27 : ℝ) ^ s := fun w => by
      have hsum_bd : ∑ u : ZMod (3 ^ s), g_tail u ≤ (3 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
        have := mul_le_mul_of_nonneg_left hl1_tail h3pos.le
        rwa [← mul_assoc, show (3 : ℝ) ^ s * (1 / (3 : ℝ) ^ s) = 1 by field_simp [h3pos.ne'], one_mul] at this
      calc g_tail w ≤ ∑ u : ZMod (3 ^ s), g_tail u := Finset.single_le_sum (fun u _ => hgt_nn u) (Finset.mem_univ w)
        _ ≤ (3 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := hsum_bd
        _ = (32 / 27 : ℝ) ^ s := by rw [← mul_pow]; ring_nf
    have hpt_bd : ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2 ≤ (32 / 27 : ℝ) ^ s * ∑ w : ZMod (3 ^ s), g_tail w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlinf_tail w) (hgt_nn w)
    have hpow1 : (32 / 27 : ℝ) ^ s * (32 / 81 : ℝ) ^ s ≤ 1 := by
      rw [← mul_pow]
      exact (pow_le_one₀ (by positivity) (by norm_num)).trans le_rfl
    have htail_1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2 ≤ 1 := calc
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2
          ≤ (1 / (3 : ℝ) ^ s) * ((32 / 27 : ℝ) ^ s * ∑ w : ZMod (3 ^ s), g_tail w) :=
            mul_le_mul_of_nonneg_left hpt_bd (by positivity)
      _ = (32 / 27 : ℝ) ^ s * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_tail w) := by ring
      _ ≤ (32 / 27 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := mul_le_mul_of_nonneg_left hl1_tail (by positivity)
      _ ≤ 1 := hpow1
    have hs1_5 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos s)
    exact htail_1.trans hs1_5
  calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syracIterDist s s w) ^ 2
      ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          (2 * (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2 + 2 * (g_tail w) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        rw [hdecomp w]; exact stationary_l2_add_sq_le _ _
    _ = 2 * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2) +
          2 * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 2 * (10 * ((s + 1 : ℕ) : ℝ) ^ 5) + 2 * ((s + 1 : ℕ) : ℝ) ^ 5 :=
        add_le_add (mul_le_mul_of_nonneg_left hcore_tot (by norm_num))
          (mul_le_mul_of_nonneg_left htail_tot (by norm_num))
    _ = 22 * ((s + 1 : ℕ) : ℝ) ^ 5 := by ring

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | StationaryL2PolyBound.lean | Approved | 2026-12-10 -/
