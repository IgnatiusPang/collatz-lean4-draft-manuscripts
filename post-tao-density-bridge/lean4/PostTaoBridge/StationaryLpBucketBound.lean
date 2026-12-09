/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.TwistedPrefixGoodInjectivity
import PostTaoBridge.TwistedRealGeomChernoff
import PostTaoBridge.TwistedSection6ParsevalCore
import PostTaoBridge.TwistedSection6StepDecay
import PostTaoBridge.SubcriticalLpGreenTauberianBridge
import PostTaoBridge.SliceLpRatioCancellation

/-!
# Track A3 (Module 1): `ExactPrefixGood` Buckets & Polynomial-in-`s` Stationary `L^{p₁}` Bound

Proves unconditionally (zero Fourier assumptions required) that for every `p₁ ∈ (1, 2)`,
there exists `C_poly > 0` such that the normalised stationary Syracuse density
`g_s(w) = 3^s * π_s(w)` satisfies
`((1 / 3^s) * ∑ w : ZMod (3^s), g_s(w)^p₁)^(1 / p₁) ≤ C_poly * (s + 1)^2` for all `s ≥ 1`.
-/

namespace PostTaoBridge.StationaryLpBucketBound

open scoped BigOperators Classical
open Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.SliceLpRatioCancellation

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

/-! ## 2. Subcritical `Φ(q)` Bucket Tail & `5 * s < l.sum` Tail Bounds -/

private lemma stLp_list_map_rpow_prod (t : ℝ) (ht : 0 < t) (l : List ℕ) :
    (l.map fun a : ℕ => t ^ (a : ℝ)).prod = t ^ (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons, Nat.cast_add, Real.rpow_add ht]

private lemma stLp_geomRealExpect_two_neg_rpow {q : ℝ} (hq : 1 < q) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-(q - 1))) ^ ((k + 1 : ℕ) : ℝ)) ∧
      geomRealExpect (fun a : ℕ => ((2 : ℝ) ^ (-(q - 1))) ^ (a : ℝ)) = 1 / ((2 : ℝ) ^ q - 1) := by
  let t : ℝ := (2 : ℝ) ^ (-(q - 1))
  have h2qm1_gt1 : (1 : ℝ) < (2 : ℝ) ^ (q - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  have ht_lt1 : t < 1 := by
    dsimp [t]; rw [Real.rpow_neg (by norm_num)]; exact inv_lt_one_of_one_lt₀ h2qm1_gt1
  have ht_nn : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ ((k + 1 : ℕ) : ℝ)) =
      fun k => (t / 2) * (t / 2) ^ k := funext fun k => by rw [Real.rpow_natCast, pow_succ']; ring
  refine ⟨by rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _, ?_⟩
  unfold geomRealExpect
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have ht_eq : t = ((2 : ℝ) ^ (q - 1))⁻¹ := Real.rpow_neg (by norm_num) (q - 1)
  have hden1 : 1 - t / 2 ≠ 0 := by linarith
  have hden2 : (2 : ℝ) ^ (q - 1) ≠ 0 := by linarith
  have hden3 : (2 : ℝ) ^ q - 1 ≠ 0 := by linarith
  rw [h2q, ht_eq]
  field_simp [hden1, hden2, hden3]

private lemma stLp_geom_ico_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (s : ℕ) :
    ∑ r ∈ Finset.Icc 1 s, u ^ r ≤ u / (1 - u) := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have hind : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, u ^ r = u * (1 - u ^ n) / (1 - u) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ihm, pow_succ]
      field_simp [h1mu.ne']; ring
  rw [hind s]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hu0 (sub_le_self 1 (pow_nonneg hu0 s))) h1mu.le

lemma exactPrefixGood_tail_le_phi_sum {q : ℝ} (hq1 : 1 < q)
    (s d : ℕ) (hs : 1 ≤ s) (_hd : 1 ≤ d) :
    geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) ≤
      (∑ r ∈ Finset.Icc 1 s, (syracuseLpPhi q) ^ r) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := by
  let t : ℝ := (2 : ℝ) ^ (-(q - 1))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hsumm_t, hval_t⟩ := stLp_geomRealExpect_two_neg_rpow hq1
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
        have hval1 : ind_r (r0 + 1) l = 1 := by
          dsimp [ind_r]; simp [hbad0]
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
      geomRealTupleExpect s (ind_r r) ≤
        (syracuseLpPhi q) ^ r * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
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
      (f := fun a : ℕ => t ^ (a : ℝ))
      (C := (3 : ℝ) ^ ((q - 1) * (r : ℝ)) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)))
      (by positivity) (fun _ => by positivity) hsumm_t fun l₁ _ _ hP => by
      have h3r : 2 ^ (l₁.sum + (d - 1)) < 3 ^ r := by
        rcases hP with h1 | ⟨rfl, h2⟩
        · exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        · exact h2
      have hpow_le : ((2 : ℝ) ^ (l₁.sum + (d - 1))) ^ (q - 1) ≤ ((3 : ℝ) ^ r) ^ (q - 1) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 2 ^ (l₁.sum + (d - 1)) ≤ 3 ^ r from h3r.le))
          (by linarith)
      have hf1 : ((2 : ℝ) ^ (d - 1)) ^ (q - 1) = ((2 : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ (q - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (d - 1)]
      have hf2 : ((2 : ℝ) ^ l₁.sum) ^ (q - 1) = (t ^ (l₁.sum : ℝ))⁻¹ := by
        dsimp [t]
        rw [← Real.rpow_natCast (2 : ℝ) l₁.sum, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      have hlhs_rw : ((2 : ℝ) ^ (l₁.sum + (d - 1))) ^ (q - 1) =
          ((2 : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ (q - 1) * (t ^ (l₁.sum : ℝ))⁻¹ := by
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity), mul_comm, hf1, hf2]
      have hrhs_rw : ((3 : ℝ) ^ r) ^ (q - 1) = (3 : ℝ) ^ ((q - 1) * (r : ℝ)) := by
        rw [← Real.rpow_natCast (3 : ℝ) r, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [hlhs_rw, hrhs_rw] at hpow_le
      have hprod_t : (l₁.map fun a : ℕ => t ^ (a : ℝ)).prod = t ^ (l₁.sum : ℝ) :=
        stLp_list_map_rpow_prod t ht_pos l₁
      rw [hprod_t]
      have htpow_pos : 0 < t ^ (l₁.sum : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have hmul_pos := mul_le_mul_of_nonneg_right hpow_le htpow_pos.le
      rw [mul_assoc, inv_mul_cancel₀ htpow_pos.ne', mul_one] at hmul_pos
      have h2m_pos : 0 < (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      calc (1 : ℝ) = ((2 : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ (q - 1) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
              show ((d - 1 : ℕ) : ℝ) * (q - 1) + -(q - 1) * ((d - 1 : ℕ) : ℝ) = 0 by ring, Real.rpow_zero]
        _ ≤ (3 : ℝ) ^ ((q - 1) * (r : ℝ)) * t ^ (l₁.sum : ℝ) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul_pos h2m_pos.le
        _ = (3 : ℝ) ^ ((q - 1) * (r : ℝ)) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) * t ^ (l₁.sum : ℝ) := by ring
    refine hind.trans_eq ?_
    rw [hval_t]
    have hphi_r : (3 : ℝ) ^ ((q - 1) * (r : ℝ)) * (1 / ((2 : ℝ) ^ q - 1)) ^ r = (syracuseLpPhi q) ^ r := by
      have h3e : (3 : ℝ) ^ ((q - 1) * (r : ℝ)) = ((3 : ℝ) ^ (q - 1)) ^ r := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h3e, ← mul_pow, show (3 : ℝ) ^ (q - 1) * (1 / ((2 : ℝ) ^ q - 1)) = syracuseLpPhi q by
        unfold syracuseLpPhi; ring]
    calc (3 : ℝ) ^ ((q - 1) * (r : ℝ)) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) *
          (1 / ((2 : ℝ) ^ q - 1)) ^ r
        = ((3 : ℝ) ^ ((q - 1) * (r : ℝ)) * (1 / ((2 : ℝ) ^ q - 1)) ^ r) *
            (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := by ring
      _ = (syracuseLpPhi q) ^ r * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := by rw [hphi_r]
  calc geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0)
      ≤ ∑ r ∈ Finset.Icc 1 s, (syracuseLpPhi q) ^ r * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) :=
        hmono.trans (Finset.sum_le_sum hterm)
    _ = (∑ r ∈ Finset.Icc 1 s, (syracuseLpPhi q) ^ r) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) :=
        (Finset.sum_mul _ _ _).symm

theorem exactPrefixGood_tail_le_phi_geom {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) ≤
      (syracuseLpPhi q / (1 - syracuseLpPhi q)) * (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) := by
  have hphi_lt1 : syracuseLpPhi q < 1 := (syracuse_ifs_lp_subcritical_phase_transition.2.2.1 q hq1 hq2).1
  have hphi_pos : 0 < syracuseLpPhi q := by
    unfold syracuseLpPhi
    have h2q : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) (by linarith)
    positivity
  exact (exactPrefixGood_tail_le_phi_sum hq1 s d hs hd).trans (mul_le_mul_of_nonneg_right
    (stLp_geom_ico_le hphi_pos.le hphi_lt1 s) (Real.rpow_nonneg (by norm_num) _))

theorem geomRealTupleExpect_sum_gt_five_s_le (s : ℕ) :
    geomRealTupleExpect s (fun l => if 5 * s < l.sum then (1 : ℝ) else 0) ≤ (32 / 81 : ℝ) ^ s := by
  let t : ℝ := (3 / 2 : ℝ)
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := funext fun k => by
    dsimp [t]; rw [← mul_pow, pow_succ']; ring
  have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) := by
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval : geomRealExpect (fun a => t ^ a) = 3 := by
    unfold geomRealExpect
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hlist_prod : ∀ l : List ℕ, (l.map fun a => t ^ a).prod = t ^ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, pow_add]
  have hind := geomRealTupleExpect_indicator_le_prod (m := s)
    (P := fun l => 5 * s < l.sum) (f := fun a => t ^ a)
    (C := (2 / 3 : ℝ) ^ (5 * s)) (by positivity) (fun _ => by positivity) hsumm
    fun l _ _ hlt => by
      rw [hlist_prod l]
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

/-! ## 3. Principal Declaration: Polynomial-in-`s` Stationary `L^{p₁}` Bound (`p₁ ∈ (1, 2)`) -/

lemma stLp_stationary_eq_geomReal (s : ℕ) (hs : 1 ≤ s) (w : ZMod (3 ^ s)) :
    stationarySyracuseMeasure s w =
      geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) := by
  have htw := syrTwistedDist_zero_eq_stationarySyracuseMeasure s hs w
  have hrew : syrTwistedDist s 0 w =
      (geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) : ℂ) := by
    unfold syrTwistedDist
    refine (geomTupleExpect_congr_len s _
      (fun l => ((if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0 : ℝ) : ℂ))
      fun _ _ _ => by split_ifs <;> simp).trans ?_
    exact geomTupleExpect_ofReal s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
  exact_mod_cast htw.symm.trans hrew

lemma stLp_bucket_density_le (s d S : ℕ) (w : ZMod (3 ^ s)) :
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) ≤
      ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by
  have := neZero_three_pow s
  let P_fin := (boundedTuples S s).filter (fun l =>
    IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w)
  have hcard_eq : geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
      (P_fin.card : ℝ) * (1 / 2 : ℝ) ^ S := by
    have hC_eq : (geomRealTupleExpect s (fun l =>
        if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) : ℂ) =
        geomTupleExpect s (fun l => if l.sum = S ∧ (IsExactBucket d l ∧ l.sum = S ∧
          syracIterOffset (halfMod3Pow s) l = w) then (1 : ℂ) else 0) := by
      rw [← geomTupleExpect_ofReal s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num]
      refine geomTupleExpect_congr_len s _ _ fun l _ _ => ?_
      by_cases h1 : IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w
      · simp [h1]
      · simp [h1]
    rw [geomTupleExpect_eq_finset_sum_of_sum_eq s S S le_rfl] at hC_eq
    have hflt : ((boundedTuples S s).filter (fun l => l.sum = S ∧ (IsExactBucket d l ∧ l.sum = S ∧
        syracIterOffset (halfMod3Pow s) l = w))).card = P_fin.card := by
      congr 1; ext l; simp only [Finset.mem_filter, P_fin]; tauto
    rw [hflt] at hC_eq
    have hC_cast : (P_fin.card : ℂ) * (1 / 2 : ℂ) ^ S = (((P_fin.card : ℝ) * (1 / 2 : ℝ) ^ S : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hC_cast] at hC_eq
    exact_mod_cast hC_eq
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

/-- **Principal Declaration (`stationary_lp_poly_bound`):**
    For every `p₁ ∈ (1, 2)`, the normalised stationary Syracuse density `3^s * π_s` satisfies
    `((1 / 3^s) * ∑ w : ZMod (3^s), (3^s * π_s(w))^p₁)^(1 / p₁) ≤ C_poly * (s + 1)^2` for all `s ≥ 1`. -/
theorem stationary_lp_poly_bound (p₁ : ℝ) (hp₁_gt : 1 < p₁) (hp₁_lt : p₁ < 2) :
    ∃ C_poly : ℝ, 0 < C_poly ∧ ∀ s : ℕ, 1 ≤ s →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ p₁) ^ (1 / p₁) ≤
        C_poly * ((s + 1 : ℕ) : ℝ) ^ 2 := by
  have hp₁_pos : 0 < p₁ := lt_trans zero_lt_one hp₁_gt
  have hp₁_ge1 : 1 ≤ p₁ := hp₁_gt.le
  let q : ℝ := (p₁ + 2) / 2
  have hq_gt_p₁ : p₁ < q := by dsimp [q]; linarith
  have hq_gt1 : 1 < q := lt_trans hp₁_gt hq_gt_p₁
  have hq_lt2 : q < 2 := by dsimp [q]; linarith
  let C_q : ℝ := max 1 ((syracuseLpPhi q / (1 - syracuseLpPhi q)) * (2 : ℝ) ^ (q - 1))
  have hC_q_pos : 0 < C_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ρ : ℝ := (2 : ℝ) ^ (-(q - p₁) / p₁)
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]; rw [show -(q - p₁) / p₁ = -((q - p₁) / p₁) by ring, Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (div_pos (sub_pos.mpr hq_gt_p₁) hp₁_pos))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  let C_core : ℝ := (5 : ℝ) * C_q ^ (1 / p₁)
  let C_poly : ℝ := C_core / (1 - ρ) + 1
  have hC_core_pos : 0 < C_core := by positivity
  refine ⟨C_poly, by have : 0 < 1 - ρ := sub_pos.mpr hρ_lt1; positivity, fun s hs => ?_⟩
  have := neZero_three_pow s
  let g_bucket : ℕ → ℕ → ZMod (3 ^ s) → ℝ := fun d S w =>
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
  let g_core : ℕ → ZMod (3 ^ s) → ℝ := fun d w => ∑ S ∈ Finset.Icc s (5 * s), g_bucket d S w
  let g_tail : ZMod (3 ^ s) → ℝ := fun w =>
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
  have hgb_nn : ∀ d S w, 0 ≤ g_bucket d S w := fun d S w =>
    mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hgc_nn : ∀ d w, 0 ≤ g_core d w := fun d w => Finset.sum_nonneg fun S _ => hgb_nn d S w
  have hgt_nn : ∀ w, 0 ≤ g_tail w := fun w =>
    mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hdecomp : ∀ w : ZMod (3 ^ s),
      (3 : ℝ) ^ s * stationarySyracuseMeasure s w = (∑ d ∈ Finset.range (s + 1), g_core d w) + g_tail w := by
    intro w
    rw [stLp_stationary_eq_geomReal s hs w]
    dsimp [g_core, g_bucket, g_tail]
    simp_rw [← Finset.mul_sum, ← mul_add]
    congr 1
    let B_S : ℝ := ((Finset.Icc s (5 * s)).card : ℝ)
    let B_all : ℝ := ((Finset.range (s + 1)).card : ℝ) * B_S + 1
    have hBS_nn : 0 ≤ B_S := Nat.cast_nonneg _
    have hBall_nn : 0 ≤ B_all := by positivity
    have hinner_eq : ∀ d ∈ Finset.range (s + 1),
        ∑ S ∈ Finset.Icc s (5 * s),
          geomRealTupleExpect s (fun l =>
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        geomRealTupleExpect s (fun l =>
          ∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) :=
      fun d _ => (geomRealTupleExpect_finset_sum_of_bd (Finset.Icc s (5 * s)) s 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)).symm
    have houter_bd : ∀ d ∈ Finset.range (s + 1), ∀ l : List ℕ, l.length = s → (∀ c ∈ l, 1 ≤ c) →
        0 ≤ (∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) ∧
          (∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) ≤ B_S :=
      fun _ _ _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
        (Finset.sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])⟩
    have hsum_all_bd : ∀ l : List ℕ, l.length = s → (∀ c ∈ l, 1 ≤ c) →
        0 ≤ (∑ d ∈ Finset.range (s + 1), ∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) ∧
          (∑ d ∈ Finset.range (s + 1), ∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) ≤ B_all :=
      fun l hl hm => ⟨Finset.sum_nonneg fun d hd => (houter_bd d hd l hl hm).1,
        ((Finset.sum_le_sum fun d hd => (houter_bd d hd l hl hm).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans (by dsimp [B_all]; linarith)⟩
    have hB_ge1 : 1 ≤ B_all := by
      dsimp [B_all]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hBS_nn)
    rw [Finset.sum_congr rfl hinner_eq,
      ← geomRealTupleExpect_finset_sum_of_bd (Finset.range (s + 1)) s B_S hBS_nn _ houter_bd,
      ← geomRealTupleExpect_add_of_bd s B_all hBall_nn _ _ hsum_all_bd
        (fun _ _ _ => by split_ifs <;> [exact ⟨by norm_num, hB_ge1⟩; exact ⟨le_rfl, hBall_nn⟩])]
    refine geomRealTupleExpect_congr_len s _ _ fun l hlen hpos => ?_
    have hsum_ge : s ≤ l.sum := by
      have := stLp_sum_take_ge hpos l.length le_rfl
      rwa [List.take_length, hlen] at this
    by_cases hoff : syracIterOffset (halfMod3Pow s) l = w
    · by_cases htail : 5 * s < l.sum
      · have hsum0 : (∑ d ∈ Finset.range (s + 1), ∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun S hS => by
            rw [ite_eq_right_iff]; intro h; exfalso; rw [Finset.mem_Icc] at hS; omega
        have htail_eq : (if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 1 := by
          simp [htail, hoff]
        rw [hsum0, zero_add, htail_eq]; simp [hoff]
      · have hS_mem : l.sum ∈ Finset.Icc s (5 * s) := Finset.mem_Icc.mpr ⟨hsum_ge, by omega⟩
        obtain ⟨d₀, hd₀_mem, hbk₀⟩ := exists_isExactBucket_le (exactPrefixGood_of_ge_len le_rfl hlen hpos)
        have hsum1 : (∑ d ∈ Finset.range (s + 1), ∑ S ∈ Finset.Icc s (5 * s),
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single d₀
            (fun d _ hne => Finset.sum_eq_zero fun _ _ => by
              rw [ite_eq_right_iff]; intro hc; exact absurd (isExactBucket_unique hc.1 hbk₀) hne)
            (fun h => absurd hd₀_mem h),
            Finset.sum_eq_single l.sum
              (fun _ _ hne => by rw [ite_eq_right_iff]; intro hc; exact absurd hc.2.1.symm hne)
              (fun h => absurd hS_mem h)]
          simp [hbk₀, hoff]
        have hnot : (if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 0 := by
          simp [htail]
        rw [hsum1, hnot, add_zero]; simp [hoff]
    · have h0a : ∀ d S, (if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 0 :=
        fun _ _ => by rw [ite_eq_right_iff]; intro h; exact absurd h.2.2 hoff
      simp_rw [h0a]; simp [hoff]
  have hlinf_core : ∀ d ∈ Finset.range (s + 1), ∀ w : ZMod (3 ^ s),
      g_core d w ≤ (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := fun _ _ w => by
    calc ∑ S ∈ Finset.Icc s (5 * s), g_bucket _ S w
        ≤ ∑ _S ∈ Finset.Icc s (5 * s), ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ _ :=
          Finset.sum_le_sum fun S _ => stLp_bucket_density_le s _ S w
      _ = ((Finset.Icc s (5 * s)).card : ℝ) * (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ _) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * ((s + 1 : ℕ) : ℝ)) * (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ _) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc s (5 * s)).card ≤ 5 * (s + 1))
      _ = (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ _ := by ring
  have hl1_core : ∀ d ∈ Finset.range (s + 1),
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w ≤ C_q * (2 : ℝ) ^ (-(q - 1) * (d : ℝ)) := fun d _ => by
    have hsum_w : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w ≤
        geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0) := by
      dsimp [g_core, g_bucket]
      have hcomm : ∑ w : ZMod (3 ^ s), ∑ S ∈ Finset.Icc s (5 * s), (3 : ℝ) ^ s *
          geomRealTupleExpect s (fun l =>
            if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
          (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
            if IsExactBucket d l ∧ l.sum ∈ Finset.Icc s (5 * s) then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        have hws : ∀ S ∈ Finset.Icc s (5 * s),
            ∑ w : ZMod (3 ^ s), (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
              if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
            (3 : ℝ) ^ s * geomRealTupleExpect s (fun l => if IsExactBucket d l ∧ l.sum = S then (1 : ℝ) else 0) :=
          fun S _ => by
            rw [← Finset.mul_sum]; congr 1
            rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
              (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
            refine geomRealTupleExpect_congr_len s _ _ fun l _ _ => ?_
            by_cases hls : IsExactBucket d l ∧ l.sum = S
            · have heq : (∑ w : ZMod (3 ^ s),
                  if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
                  ∑ w : ZMod (3 ^ s), if w = syracIterOffset (halfMod3Pow s) l then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun w _ => by simp [hls, eq_comm]
              rw [heq, Finset.sum_ite_eq' Finset.univ]; simp [hls]
            · rw [Finset.sum_eq_zero fun w _ => by
                rw [ite_eq_right_iff]; intro h; exact absurd ⟨h.1, h.2.1⟩ hls]; simp [hls]
        rw [Finset.sum_congr rfl hws, ← Finset.mul_sum]; congr 1
        rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc s (5 * s)) s 1 (by norm_num) _
          (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
        refine geomRealTupleExpect_congr_len s _ _ fun l _ _ => ?_
        by_cases hc : IsExactBucket d l ∧ l.sum ∈ Finset.Icc s (5 * s)
        · rw [Finset.sum_eq_single l.sum
            (fun _ _ hne => by rw [ite_eq_right_iff]; intro h; exact absurd h.2.symm hne)
            (fun h => absurd hc.2 h)]
          simp [hc]
        · rw [Finset.sum_eq_zero fun S hS => by
            rw [ite_eq_right_iff]; intro h; exact absurd ⟨h.1, by rw [h.2]; exact hS⟩ hc]
          have hnot_hc : (if IsExactBucket d l ∧ l.sum ∈ Finset.Icc s (5 * s) then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h hc
          exact hnot_hc.symm
      rw [hcomm, ← mul_assoc, show (1 / (3 : ℝ) ^ s) * (3 : ℝ) ^ s = 1 by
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
      have hC1 : 1 ≤ C_q := by dsimp [C_q]; exact le_max_left _ _
      simpa [Nat.cast_zero, mul_zero, Real.rpow_zero] using hle1.trans hC1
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
      have htail := hbad_le.trans (exactPrefixGood_tail_le_phi_geom hq_gt1 hq_lt2 s d hs hd1)
      have hexp : (2 : ℝ) ^ (-(q - 1) * ((d - 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (-(q - 1) * (d : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), Nat.cast_sub hd1, Nat.cast_one]; congr 1; ring
      rw [hexp] at htail
      have hmul_assoc : (syracuseLpPhi q / (1 - syracuseLpPhi q)) * ((2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (-(q - 1) * (d : ℝ))) =
          ((syracuseLpPhi q / (1 - syracuseLpPhi q)) * (2 : ℝ) ^ (q - 1)) * (2 : ℝ) ^ (-(q - 1) * (d : ℝ)) := by ring
      rw [hmul_assoc] at htail
      exact htail.trans (mul_le_mul_of_nonneg_right (by dsimp [C_q]; exact le_max_right _ _)
        (Real.rpow_nonneg (by norm_num) _))
  have hlp_core : ∀ d ∈ Finset.range (s + 1),
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁) ^ (1 / p₁) ≤
        C_core * ((s + 1 : ℕ) : ℝ) ^ 2 * ρ ^ d := fun d hd => by
    set M_d : ℝ := (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d
    have hM_nn : 0 ≤ M_d := by positivity
    have hpm1_nn : 0 ≤ p₁ - 1 := by linarith
    have hpt_bd : ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁ ≤ M_d ^ (p₁ - 1) * ∑ w : ZMod (3 ^ s), g_core d w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hw_nn := hgc_nn d w
      conv_lhs => rw [show p₁ = (p₁ - 1) + 1 by ring, Real.rpow_add' hw_nn (by linarith), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw_nn (hlinf_core d hd w) hpm1_nn) hw_nn
    have hsum_bd : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁ ≤
        (((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ (p₁ - 1) * C_q) * (2 : ℝ) ^ (-(q - p₁) * (d : ℝ)) := by
      have h1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁ ≤
          M_d ^ (p₁ - 1) * (C_q * (2 : ℝ) ^ (-(q - 1) * (d : ℝ))) :=
        calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁
            ≤ (1 / (3 : ℝ) ^ s) * (M_d ^ (p₁ - 1) * ∑ w : ZMod (3 ^ s), g_core d w) :=
              mul_le_mul_of_nonneg_left hpt_bd (by positivity)
          _ = M_d ^ (p₁ - 1) * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w) := by ring
          _ ≤ M_d ^ (p₁ - 1) * (C_q * (2 : ℝ) ^ (-(q - 1) * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left (hl1_core d hd) (Real.rpow_nonneg hM_nn _)
      refine h1.trans_eq ?_
      have hM_split : M_d ^ (p₁ - 1) =
          ((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ (p₁ - 1) * ((2 : ℝ) ^ d) ^ (p₁ - 1) :=
        Real.mul_rpow (by positivity) (by positivity)
      have h2_comb : ((2 : ℝ) ^ d) ^ (p₁ - 1) * (2 : ℝ) ^ (-(q - 1) * (d : ℝ)) =
          (2 : ℝ) ^ (-(q - p₁) * (d : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [hM_split]
      calc (((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ (p₁ - 1) * ((2 : ℝ) ^ d) ^ (p₁ - 1)) *
            (C_q * (2 : ℝ) ^ (-(q - 1) * (d : ℝ)))
          = (((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ (p₁ - 1) * C_q) *
              (((2 : ℝ) ^ d) ^ (p₁ - 1) * (2 : ℝ) ^ (-(q - 1) * (d : ℝ))) := by ring
        _ = _ := by rw [h2_comb]
    have hsum_nn : 0 ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hgc_nn d w) _)
    have hrpow_bd := Real.rpow_le_rpow hsum_nn hsum_bd (by positivity : 0 ≤ 1 / p₁)
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) hC_q_pos.le) (Real.rpow_nonneg (by norm_num) _),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hC_q_pos.le] at hrpow_bd
    have hs1_ge1 : (1 : ℝ) ≤ (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      nlinarith
    have hs_pow_bd : (((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ (p₁ - 1)) ^ (1 / p₁) ≤
        (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_mul (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le hs1_ge1 (by
        rw [← div_eq_mul_one_div, div_le_one hp₁_pos]; linarith)).trans_eq (Real.rpow_one _)
    have h2_rho : ((2 : ℝ) ^ (-(q - p₁) * (d : ℝ))) ^ (1 / p₁) = ρ ^ d := by
      dsimp [ρ]; rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(q - p₁) / p₁)) d,
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h2_rho] at hrpow_bd
    calc ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁) ^ (1 / p₁)
        ≤ ((((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ (p₁ - 1)) ^ (1 / p₁) * C_q ^ (1 / p₁)) * ρ ^ d := hrpow_bd
      _ ≤ ((5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * C_q ^ (1 / p₁)) * ρ ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_pow_bd (by positivity)) (by positivity)
      _ = C_core * ((s + 1 : ℕ) : ℝ) ^ 2 * ρ ^ d := by dsimp [C_core]; ring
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
      · rw [Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right_iff]; intro h; exact absurd h.1 h5]; simp [h5]
    rw [hsum_eq, ← mul_assoc, show (1 / (3 : ℝ) ^ s) * (3 : ℝ) ^ s = 1 by
      field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity], one_mul]
    exact geomRealTupleExpect_sum_gt_five_s_le s
  have hlp_tail : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁) ^ (1 / p₁) ≤
      ((s + 1 : ℕ) : ℝ) ^ 2 := by
    have hlinf_tail : ∀ w : ZMod (3 ^ s), g_tail w ≤ (32 / 27 : ℝ) ^ s := fun w => by
      have hsum_bd : ∑ u : ZMod (3 ^ s), g_tail u ≤ (3 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
        have := mul_le_mul_of_nonneg_left hl1_tail h3pos.le
        rwa [← mul_assoc, show (3 : ℝ) ^ s * (1 / (3 : ℝ) ^ s) = 1 by field_simp [h3pos.ne'], one_mul] at this
      calc g_tail w ≤ ∑ u : ZMod (3 ^ s), g_tail u :=
            Finset.single_le_sum (fun u _ => hgt_nn u) (Finset.mem_univ w)
        _ ≤ (3 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := hsum_bd
        _ = (32 / 27 : ℝ) ^ s := by rw [← mul_pow]; ring_nf
    have hpt_bd : ∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁ ≤
        ((32 / 27 : ℝ) ^ s) ^ (p₁ - 1) * ∑ w : ZMod (3 ^ s), g_tail w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hw_nn := hgt_nn w
      conv_lhs => rw [show p₁ = (p₁ - 1) + 1 by ring, Real.rpow_add' hw_nn (by linarith), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw_nn (hlinf_tail w) (by linarith)) hw_nn
    have hpow_le1 : ((32 / 27 : ℝ) ^ s) ^ (p₁ - 1) ≤ (32 / 27 : ℝ) ^ s :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)).trans_eq (Real.rpow_one _)
    have hsum_tail_le : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁ ≤ 1 := calc
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁
          ≤ (1 / (3 : ℝ) ^ s) * (((32 / 27 : ℝ) ^ s) ^ (p₁ - 1) * ∑ w : ZMod (3 ^ s), g_tail w) :=
            mul_le_mul_of_nonneg_left hpt_bd (by positivity)
      _ = ((32 / 27 : ℝ) ^ s) ^ (p₁ - 1) * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_tail w) := by ring
      _ ≤ (32 / 27 : ℝ) ^ s * (32 / 81 : ℝ) ^ s :=
          mul_le_mul hpow_le1 hl1_tail (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hgt_nn w))
            (by positivity)
      _ = (1024 / 2187 : ℝ) ^ s := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hsum_tail_nn : 0 ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hgt_nn w) _)
    have hr1 := Real.rpow_le_rpow hsum_tail_nn hsum_tail_le (by positivity : 0 ≤ 1 / p₁)
    rw [Real.one_rpow] at hr1
    have hs1_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      nlinarith
    exact hr1.trans hs1_ge1
  have hnorm_scale : ∀ f : ZMod (3 ^ s) → ℝ, (∀ w, 0 ≤ f w) →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (f w) ^ p₁) ^ (1 / p₁) =
        (1 / (3 : ℝ) ^ s) ^ (1 / p₁) * (∑ w : ZMod (3 ^ s), (f w) ^ p₁) ^ (1 / p₁) :=
    fun f hf => Real.mul_rpow (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hf w) _)
  rw [hnorm_scale _ (fun w => mul_nonneg (by positivity) ((stationarySyracuseMeasure_prob s).1 w)),
    Finset.sum_congr rfl fun w _ => by rw [hdecomp w]]
  have hmink1 := finset_lp_minkowski_add Finset.univ (fun w => ∑ d ∈ Finset.range (s + 1), g_core d w)
    g_tail p₁ hp₁_ge1 (fun w _ => Finset.sum_nonneg fun d _ => hgc_nn d w) (fun w _ => hgt_nn w)
  have hmink2 := finset_lp_minkowski_sum (Finset.range (s + 1)) Finset.univ g_core p₁ hp₁_ge1
    (fun d _ w _ => hgc_nn d w)
  have hcombined : (1 / (3 : ℝ) ^ s) ^ (1 / p₁) *
      (∑ w : ZMod (3 ^ s), ((∑ d ∈ Finset.range (s + 1), g_core d w) + g_tail w) ^ p₁) ^ (1 / p₁) ≤
      (∑ d ∈ Finset.range (s + 1),
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁) ^ (1 / p₁)) +
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁) ^ (1 / p₁) := by
    calc (1 / (3 : ℝ) ^ s) ^ (1 / p₁) *
          (∑ w : ZMod (3 ^ s), ((∑ d ∈ Finset.range (s + 1), g_core d w) + g_tail w) ^ p₁) ^ (1 / p₁)
        ≤ (1 / (3 : ℝ) ^ s) ^ (1 / p₁) *
            ((∑ d ∈ Finset.range (s + 1), (∑ w : ZMod (3 ^ s), (g_core d w) ^ p₁) ^ (1 / p₁)) +
              (∑ w : ZMod (3 ^ s), (g_tail w) ^ p₁) ^ (1 / p₁)) :=
          mul_le_mul_of_nonneg_left (hmink1.trans (add_le_add hmink2 le_rfl)) (by positivity)
      _ = _ := by
          rw [mul_add, Finset.mul_sum]; congr 1
          · exact Finset.sum_congr rfl fun d _ => (hnorm_scale (g_core d) (hgc_nn d)).symm
          · exact (hnorm_scale g_tail hgt_nn).symm
  have hrho_sum : ∑ d ∈ Finset.range (s + 1), ρ ^ d ≤ 1 / (1 - ρ) := by
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
    have hden_neg : ρ - 1 < 0 := by linarith
    rw [geom_sum_eq hρ_lt1.ne]
    calc (ρ ^ (s + 1) - 1) / (ρ - 1) = (1 - ρ ^ (s + 1)) / (1 - ρ) := by
          field_simp [h1mρ.ne', hden_neg.ne]; ring
      _ ≤ 1 / (1 - ρ) := div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_pos.le _)) h1mρ.le
  calc (1 / (3 : ℝ) ^ s) ^ (1 / p₁) *
        (∑ w : ZMod (3 ^ s), ((∑ d ∈ Finset.range (s + 1), g_core d w) + g_tail w) ^ p₁) ^ (1 / p₁)
      ≤ (∑ d ∈ Finset.range (s + 1), C_core * ((s + 1 : ℕ) : ℝ) ^ 2 * ρ ^ d) + ((s + 1 : ℕ) : ℝ) ^ 2 :=
        hcombined.trans (add_le_add (Finset.sum_le_sum hlp_core) hlp_tail)
    _ = (C_core * ((s + 1 : ℕ) : ℝ) ^ 2) * (∑ d ∈ Finset.range (s + 1), ρ ^ d) + ((s + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (C_core * ((s + 1 : ℕ) : ℝ) ^ 2) * (1 / (1 - ρ)) + ((s + 1 : ℕ) : ℝ) ^ 2 := by gcongr
    _ = C_poly * ((s + 1 : ℕ) : ℝ) ^ 2 := by dsimp [C_poly]; ring

end
end PostTaoBridge.StationaryLpBucketBound

/- APAF Bioinformatics | StationaryLpBucketBound.lean | Approved | 2026-12-09 -/