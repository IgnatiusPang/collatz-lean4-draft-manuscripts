/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic

/-!
# Pure-`ℕ`/`ℤ` Spitzer Ballot Core & Baxter Wiener-Hopf Convolution

Supporting core module for `CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound`:
- Finite prefix-weight ballot sets (`ballotPosWords`, `ballotNegWords`, `tailWords`)
- Pure-`ℕ` drift height injectivity & Wiener-Hopf unique-argmin bijection
  (`wiener_hopf_ballot_weight_identity`)
- Baxter's recursive logarithmic-derivative weights (`cPos`, `cNeg`) and exact Vandermonde
  sign-partition identity (`cPos_eq_ite_choose`)
-/

namespace CollatzAnalytic.SpitzerBallotCore

open scoped BigOperators Classical

/-! ## 1. Pure-`ℕ` Prefix Drift & Baxter Wiener-Hopf Bijection -/

/-- Prefix sum of ones over the first `t` entries of `w : Fin K → Bool`. -/
def finOnesPrefix {K : ℕ} (t : ℕ) (w : Fin K → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin K => i.val < t ∧ w i = true)).card

/-- Strict positive irrational-ballot words (`3^(A_t(w)) > 2^t` for all `1 ≤ t ≤ K`). -/
def ballotPosWords (K : ℕ) : Finset (Fin K → Bool) :=
  Finset.univ.filter (fun w => ∀ t : ℕ, 1 ≤ t → t ≤ K → 2 ^ t < 3 ^ finOnesPrefix t w)

/-- Strict negative irrational-ballot words (`3^(A_t(w)) < 2^t` for all `1 ≤ t ≤ K`). -/
def ballotNegWords (K : ℕ) : Finset (Fin K → Bool) :=
  Finset.univ.filter (fun w => ∀ t : ℕ, 1 ≤ t → t ≤ K → 3 ^ finOnesPrefix t w < 2 ^ t)

/-- Number of positive ballot words of length `K` and total weight `a`. -/
def ballotPosWeight (K a : ℕ) : ℕ :=
  ((ballotPosWords K).filter (fun w => finOnesPrefix K w = a)).card

/-- Number of negative ballot words of length `K` and total weight `a`. -/
def ballotNegWeight (K a : ℕ) : ℕ :=
  ((ballotNegWords K).filter (fun w => finOnesPrefix K w = a)).card

/-- Cardinality of positive irrational-ballot words of length `K`. -/
def ballotWordCount (K : ℕ) : ℕ := (ballotPosWords K).card

/-- Single-horizon strict-tail words (`2^n < 3^(A_n(w))`). -/
def tailWords (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun w => 2 ^ n < 3 ^ finOnesPrefix n w)

/-- Cardinality of single-horizon strict-tail words of length `n`. -/
def tailWordCount (n : ℕ) : ℕ := (tailWords n).card

/-- Pure-`ℕ` drift height `3^(A_t(w)) * 2^(K - t)` along `w : Fin K → Bool`. -/
def natDrift (K : ℕ) (w : Fin K → Bool) (t : Fin (K + 1)) : ℕ :=
  3 ^ finOnesPrefix t.val w * 2 ^ (K - t.val)

private lemma two_pow_ne_three_pow (d a : ℕ) (hd : 1 ≤ d) : 2 ^ d ≠ 3 ^ a := by
  intro heq
  rcases d with _ | d
  · omega
  · have h2 : 2 ^ (d + 1) % 2 = 0 := by rw [pow_succ]; simp
    have hodd : 3 ^ a % 2 = 1 := by
      clear heq
      induction a with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    have hmod := congrArg (· % 2) heq
    rw [h2, hodd] at hmod
    exact absurd hmod (by decide)

lemma finOnesPrefix_zero {K : ℕ} (w : Fin K → Bool) : finOnesPrefix 0 w = 0 := by
  simp [finOnesPrefix]

private lemma finOnesPrefix_mono {K : ℕ} (w : Fin K → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    finOnesPrefix t₁ w ≤ finOnesPrefix t₂ w := by
  unfold finOnesPrefix
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

private lemma natDrift_cmp_of_lt {K : ℕ} (w : Fin K → Bool) {t₁ t₂ : Fin (K + 1)}
    (hlt : t₁.val < t₂.val) :
    let d : ℕ := t₂.val - t₁.val
    let da : ℕ := finOnesPrefix t₂.val w - finOnesPrefix t₁.val w
    natDrift K w t₁ ≠ natDrift K w t₂ ∧
    (natDrift K w t₁ < natDrift K w t₂ ↔ 2 ^ d < 3 ^ da) ∧
    (natDrift K w t₂ < natDrift K w t₁ ↔ 3 ^ da < 2 ^ d) := by
  intro d da
  have ha_le : finOnesPrefix t₁.val w ≤ finOnesPrefix t₂.val w := finOnesPrefix_mono w hlt.le
  have ht2_le : t₂.val ≤ K := Nat.le_of_lt_succ t₂.isLt
  have hK_split : K - t₁.val = (K - t₂.val) + d := by dsimp [d]; omega
  have ha_split : finOnesPrefix t₂.val w = finOnesPrefix t₁.val w + da := (Nat.add_sub_of_le ha_le).symm
  have hbase_pos : 0 < 3 ^ finOnesPrefix t₁.val w * 2 ^ (K - t₂.val) := by positivity
  have h1_eq : natDrift K w t₁ = (3 ^ finOnesPrefix t₁.val w * 2 ^ (K - t₂.val)) * 2 ^ d := by
    unfold natDrift; rw [hK_split, pow_add]; ring
  have h2_eq : natDrift K w t₂ = (3 ^ finOnesPrefix t₁.val w * 2 ^ (K - t₂.val)) * 3 ^ da := by
    unfold natDrift; rw [ha_split, pow_add]; ring
  have hne23 : 2 ^ d ≠ 3 ^ da := two_pow_ne_three_pow d da (by dsimp [d]; omega)
  rw [h1_eq, h2_eq]
  refine ⟨fun h => hne23 (Nat.mul_left_cancel hbase_pos h), Nat.mul_lt_mul_left hbase_pos,
    Nat.mul_lt_mul_left hbase_pos⟩

private lemma minDriftPos_unique (K : ℕ) (w : Fin K → Bool) :
    ∃! m : Fin (K + 1), ∀ t : Fin (K + 1), t ≠ m → natDrift K w m < natDrift K w t := by
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ (natDrift K w) Finset.univ_nonempty
  refine ⟨m, ?_, ?_⟩
  · intro t htne
    have hle : natDrift K w m ≤ natDrift K w t := hm_min t (Finset.mem_univ t)
    have hne : natDrift K w m ≠ natDrift K w t := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with hlt | hgt
      · exact (natDrift_cmp_of_lt w hlt).1.symm
      · exact (natDrift_cmp_of_lt w hgt).1
    exact lt_of_le_of_ne hle hne
  · intro m' hm'
    by_contra hne
    have h1 := hm' m (Ne.symm hne)
    have h2 : natDrift K w m ≤ natDrift K w m' := hm_min m' (Finset.mem_univ m')
    omega

private lemma finOnesPrefix_rev {K m t : ℕ} (hm : m ≤ K) (ht : t ≤ m) (w : Fin K → Bool) :
    finOnesPrefix m w - finOnesPrefix (m - t) w =
      finOnesPrefix t (fun i : Fin m => w ⟨m - 1 - i.val, by have := i.isLt; omega⟩) := by
  let S_lhs := Finset.univ.filter (fun j : Fin K => m - t ≤ j.val ∧ j.val < m ∧ w j = true)
  have hsplit : Finset.univ.filter (fun j : Fin K => j.val < m ∧ w j = true) =
      Finset.univ.filter (fun j : Fin K => j.val < m - t ∧ w j = true) ∪ S_lhs := by
    ext j; simp only [S_lhs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : w j = true
    · simp only [hw, and_true]; omega
    · simp [hw]
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin K => j.val < m - t ∧ w j = true)) S_lhs := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S_lhs, Finset.mem_filter] at h1 h2; omega
  have hcard_lhs : finOnesPrefix m w - finOnesPrefix (m - t) w = S_lhs.card := by
    unfold finOnesPrefix; rw [hsplit, Finset.card_union_of_disjoint hdisj]; omega
  rw [hcard_lhs]; unfold finOnesPrefix; symm
  refine Finset.card_bij (fun i _ => ⟨m - 1 - i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hi_lt : i.val < m := i.isLt
    exact ⟨by omega, by omega, hi.2⟩
  · intro i₁ _ i₂ _ heq
    have hv := congrArg Fin.val heq; dsimp only at hv
    have h1 : i₁.val < m := i₁.isLt; have h2 : i₂.val < m := i₂.isLt
    exact Fin.ext (by omega)
  · intro j hj
    simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt : j.val < K := j.isLt
    have hsub : m - 1 - (m - 1 - j.val) = j.val := by omega
    refine ⟨⟨m - 1 - j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩,
      Fin.ext (by dsimp only; exact hsub)⟩
    have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin K) = j := Fin.ext (by dsimp only; exact hsub)
    simpa [hidx] using hj.2.2

private lemma finOnesPrefix_suf {K m t : ℕ} (hm : m ≤ K) (ht : t ≤ K - m) (w : Fin K → Bool) :
    finOnesPrefix (m + t) w - finOnesPrefix m w =
      finOnesPrefix t (fun j : Fin (K - m) => w ⟨m + j.val, by have := j.isLt; omega⟩) := by
  let S_lhs := Finset.univ.filter (fun j : Fin K => m ≤ j.val ∧ j.val < m + t ∧ w j = true)
  have hsplit : Finset.univ.filter (fun j : Fin K => j.val < m + t ∧ w j = true) =
      Finset.univ.filter (fun j : Fin K => j.val < m ∧ w j = true) ∪ S_lhs := by
    ext j; simp only [S_lhs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : w j = true
    · simp only [hw, and_true]; omega
    · simp [hw]
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin K => j.val < m ∧ w j = true)) S_lhs := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S_lhs, Finset.mem_filter] at h1 h2; omega
  have hcard_lhs : finOnesPrefix (m + t) w - finOnesPrefix m w = S_lhs.card := by
    unfold finOnesPrefix; rw [hsplit, Finset.card_union_of_disjoint hdisj]; omega
  rw [hcard_lhs]; unfold finOnesPrefix; symm
  refine Finset.card_bij (fun j _ => ⟨m + j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_
  · intro j hj
    simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, by omega, hj.2⟩
  · intro j₁ _ j₂ _ heq
    have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  · intro i hi
    simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩,
      Fin.ext (by dsimp only; omega)⟩
    have hidx : (⟨m + (i.val - m), by omega⟩ : Fin K) = i := Fin.ext (by dsimp only; omega)
    simpa [hidx] using hi.2.2

lemma finOnesPrefix_card_eq_choose (K a : ℕ) :
    (Finset.univ.filter (fun w : Fin K → Bool => finOnesPrefix K w = a)).card = Nat.choose K a := by
  have hmap : (Finset.univ.filter (fun w : Fin K → Bool => finOnesPrefix K w = a)).card =
      ((Finset.univ : Finset (Fin K)).powersetCard a).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin K => w i = true)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      simpa [finOnesPrefix] using hw
    · intro w₁ _ w₂ _ hS
      ext i
      have hi : (i ∈ Finset.univ.filter (fun j : Fin K => w₁ j = true)) ↔
          (i ∈ Finset.univ.filter (fun j : Fin K => w₂ j = true)) := by rw [hS]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
      let w : Fin K → Bool := fun i => decide (i ∈ S)
      have hw_set : Finset.univ.filter (fun i : Fin K => w i = true) = S := by ext i; simp [w]
      have hw_pref : finOnesPrefix K w = a := by
        unfold finOnesPrefix
        rw [show (Finset.univ.filter (fun i : Fin K => i.val < K ∧ w i = true)) = S by ext i; simp [w]]
        exact hScard
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_pref⟩, hw_set⟩
  rw [hmap, Finset.card_powersetCard, Finset.card_fin]

/-- Concatenate reversed left word `u : Fin m → Bool` and right word `v : Fin (K - m) → Bool` at split `m ≤ K`. -/
def joinWords {K m : ℕ} (hm : m ≤ K) (u : Fin m → Bool) (v : Fin (K - m) → Bool) : Fin K → Bool :=
  fun i => if hi : i.val < m then u ⟨m - 1 - i.val, by omega⟩ else v ⟨i.val - m, by omega⟩

private lemma joinWords_left {K m : ℕ} (hm : m ≤ K) (u : Fin m → Bool) (v : Fin (K - m) → Bool)
    (i : Fin m) : joinWords hm u v ⟨m - 1 - i.val, by have := i.isLt; omega⟩ = u i := by
  unfold joinWords
  have hi := i.isLt
  have hlt : (⟨m - 1 - i.val, by omega⟩ : Fin K).val < m := by dsimp only; omega
  simp only [hlt, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)

private lemma joinWords_right {K m : ℕ} (hm : m ≤ K) (u : Fin m → Bool) (v : Fin (K - m) → Bool)
    (j : Fin (K - m)) : joinWords hm u v ⟨m + j.val, by have := j.isLt; omega⟩ = v j := by
  unfold joinWords
  have hj := j.isLt
  have hnot : ¬ (⟨m + j.val, by omega⟩ : Fin K).val < m := by dsimp only; omega
  simp only [hnot, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)

private lemma joinWords_minDrift {K m : ℕ} (hm_lt : m < K + 1)
    {u : Fin m → Bool} {v : Fin (K - m) → Bool}
    (hu : u ∈ ballotNegWords m) (hv : v ∈ ballotPosWords (K - m)) :
    ∀ t : Fin (K + 1), t ≠ ⟨m, hm_lt⟩ →
      natDrift K (joinWords (Nat.lt_succ_iff.mp hm_lt) u v) ⟨m, hm_lt⟩ <
        natDrift K (joinWords (Nat.lt_succ_iff.mp hm_lt) u v) t := by
  intro t htne
  have hm_le : m ≤ K := Nat.lt_succ_iff.mp hm_lt
  let w := joinWords hm_le u v
  simp only [ballotNegWords, ballotPosWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with hlt | hgt
  · let d := m - t.val
    have htv : t.val < m := hlt
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdm : d ≤ m := by dsimp [d]; omega
    have hrev : finOnesPrefix m w - finOnesPrefix t.val w = finOnesPrefix d u := by
      have hr := finOnesPrefix_rev hm_le hdm w
      rw [show m - d = t.val by dsimp [d]; omega] at hr
      rw [hr, show (fun i : Fin m => w ⟨m - 1 - i.val, by have := i.isLt; omega⟩) = u from
        funext (joinWords_left hm_le u v)]
    exact ((natDrift_cmp_of_lt w hlt).2.2).mpr (by
      change 3 ^ (finOnesPrefix m w - finOnesPrefix t.val w) < 2 ^ (m - t.val)
      rw [show m - t.val = d by rfl, hrev]; exact hu d hd1 hdm)
  · let d := t.val - m
    have htv : m < t.val := hgt
    have htK : t.val ≤ K := Nat.lt_succ_iff.mp t.isLt
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdt : d ≤ K - m := by dsimp [d]; omega
    have hsuf : finOnesPrefix t.val w - finOnesPrefix m w = finOnesPrefix d v := by
      have hs := finOnesPrefix_suf hm_le hdt w
      rw [show m + d = t.val by dsimp [d]; omega] at hs
      rw [hs, show (fun j : Fin (K - m) => w ⟨m + j.val, by have := j.isLt; omega⟩) = v from
        funext (joinWords_right hm_le u v)]
    exact ((natDrift_cmp_of_lt w hgt).2.1).mpr (by
      change 2 ^ (t.val - m) < 3 ^ (finOnesPrefix t.val w - finOnesPrefix m w)
      rw [show t.val - m = d by rfl, hsuf]; exact hv d hd1 hdt)

lemma wiener_hopf_ballot_weight_identity (K a : ℕ) :
    ∑ m ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (a + 1),
      ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) = Nat.choose K a := by
  let LHS := Finset.univ.filter (fun w : Fin K → Bool => finOnesPrefix K w = a)
  let RHS := (Finset.range (K + 1)).sigma fun m =>
    (Finset.range (a + 1)).sigma fun a₁ =>
      ((ballotNegWords m).filter (fun u => finOnesPrefix m u = a₁)) ×ˢ
        ((ballotPosWords (K - m)).filter (fun v => finOnesPrefix (K - m) v = a - a₁))
  have hRHS_card : RHS.card =
      ∑ m ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (a + 1),
        ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) := by
    simp only [RHS, Finset.card_sigma, Finset.card_product, ballotNegWeight, ballotPosWeight]
  rw [← hRHS_card, ← finOnesPrefix_card_eq_choose K a]
  refine Finset.card_bij
    (fun p hp =>
      let m := p.1
      have hm : m ≤ K := by
        simp only [RHS, Finset.mem_sigma, Finset.mem_range] at hp
        exact Nat.lt_succ_iff.mp hp.1
      joinWords hm p.2.2.1 p.2.2.2) ?_ ?_ ?_
  · intro ⟨m, ⟨a₁, ⟨u, v⟩⟩⟩ hp
    simp only [RHS, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter] at hp
    rcases hp with ⟨hm, ha1, ⟨_, hu_a1⟩, ⟨_, hv_a2⟩⟩
    have hm_le : m ≤ K := Nat.lt_succ_iff.mp hm
    have ha1_le : a₁ ≤ a := Nat.lt_succ_iff.mp ha1
    have hw_pref_m : finOnesPrefix m (joinWords hm_le u v) = a₁ := by
      have h1 := finOnesPrefix_rev hm_le le_rfl (joinWords hm_le u v)
      rw [Nat.sub_self, finOnesPrefix_zero, Nat.sub_zero] at h1
      rw [h1, show (fun i : Fin m => joinWords hm_le u v ⟨m - 1 - i.val, by have := i.isLt; omega⟩) = u from
        funext (joinWords_left hm_le u v), hu_a1]
    have hw_suf : finOnesPrefix K (joinWords hm_le u v) - finOnesPrefix m (joinWords hm_le u v) = a - a₁ := by
      have h2 := finOnesPrefix_suf hm_le le_rfl (joinWords hm_le u v)
      rw [Nat.add_sub_of_le hm_le] at h2
      rw [h2, show (fun j : Fin (K - m) => joinWords hm_le u v ⟨m + j.val, by have := j.isLt; omega⟩) = v from
        funext (joinWords_right hm_le u v), hv_a2]
    have hm_le_K : finOnesPrefix m (joinWords hm_le u v) ≤ finOnesPrefix K (joinWords hm_le u v) :=
      finOnesPrefix_mono (joinWords hm_le u v) hm_le
    dsimp only; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
  · intro ⟨m₁, ⟨a₁₁, ⟨u₁, v₁⟩⟩⟩ hp₁ ⟨m₂, ⟨a₁₂, ⟨u₂, v₂⟩⟩⟩ hp₂ hw_eq
    simp only [RHS, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨hm₁, _, ⟨hu₁_neg, hu₁_a⟩, ⟨hv₁_pos, _⟩⟩
    rcases hp₂ with ⟨hm₂, _, ⟨hu₂_neg, hu₂_a⟩, ⟨hv₂_pos, _⟩⟩
    have hm₁_le : m₁ ≤ K := Nat.lt_succ_iff.mp hm₁
    have hm₂_le : m₂ ≤ K := Nat.lt_succ_iff.mp hm₂
    let w₁ := joinWords hm₁_le u₁ v₁
    have hm_eq : m₁ = m₂ := by
      have hmin1 := joinWords_minDrift hm₁ hu₁_neg hv₁_pos
      have hmin2 := joinWords_minDrift hm₂ hu₂_neg hv₂_pos
      by_contra hne
      have hne_fin : (⟨m₁, hm₁⟩ : Fin (K + 1)) ≠ ⟨m₂, hm₂⟩ := fun h => hne (congrArg Fin.val h)
      have hlt1 := hmin1 ⟨m₂, hm₂⟩ hne_fin.symm
      have hlt2 := hmin2 ⟨m₁, hm₁⟩ hne_fin
      have hw' : joinWords hm₁_le u₁ v₁ = joinWords hm₂_le u₂ v₂ := hw_eq
      rw [hw'] at hlt1
      omega
    subst hm_eq
    have hw' : joinWords hm₁_le u₁ v₁ = joinWords hm₂_le u₂ v₂ := hw_eq
    have hu_eq : u₁ = u₂ := funext fun i => by
      have hi := i.isLt; have h := congrFun hw' ⟨m₁ - 1 - i.val, by omega⟩
      rwa [joinWords_left hm₁_le u₁ v₁ i, joinWords_left hm₂_le u₂ v₂ i] at h
    have hv_eq : v₁ = v₂ := funext fun j => by
      have hj := j.isLt; have h := congrFun hw' ⟨m₁ + j.val, by omega⟩
      rwa [joinWords_right hm₁_le u₁ v₁ j, joinWords_right hm₂_le u₂ v₂ j] at h
    have ha_eq : a₁₁ = a₁₂ := by rw [← hu₁_a, hu_eq, hu₂_a]
    subst ha_eq; subst hu_eq; subst hv_eq; rfl
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hw_pref : finOnesPrefix K w = a := hw.2
    let mFin := Classical.choose (minDriftPos_unique K w)
    have hmSpec := (Classical.choose_spec (minDriftPos_unique K w)).1
    let m := mFin.val
    have hm_le : m ≤ K := Nat.lt_succ_iff.mp mFin.isLt
    let a₁ := finOnesPrefix m w
    have ha₁ : a₁ ≤ a := by rw [← hw_pref]; exact finOnesPrefix_mono w hm_le
    let u : Fin m → Bool := fun i => w ⟨m - 1 - i.val, by have := i.isLt; omega⟩
    let v : Fin (K - m) → Bool := fun j => w ⟨m + j.val, by have := j.isLt; omega⟩
    refine ⟨⟨m, ⟨a₁, (u, v)⟩⟩, ?_, ?_⟩
    · simp only [RHS, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
        ballotNegWords, ballotPosWords, Finset.mem_univ, true_and]
      refine ⟨Nat.lt_succ_of_le hm_le, Nat.lt_succ_of_le ha₁, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · intro t ht1 htm
        have hmt : (⟨m - t, by omega⟩ : Fin (K + 1)) ≠ mFin := by
          intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; change m - t = m at hv; omega
        have hlt_drift := hmSpec ⟨m - t, by omega⟩ hmt
        have hlt_idx : (⟨m - t, by omega⟩ : Fin (K + 1)).val < mFin.val := by change m - t < m; omega
        have hcmp := ((natDrift_cmp_of_lt w hlt_idx).2.2).mp hlt_drift
        have hdt : mFin.val - (⟨m - t, by omega⟩ : Fin (K + 1)).val = t := by change m - (m - t) = t; omega
        rw [hdt, finOnesPrefix_rev hm_le htm w] at hcmp; exact hcmp
      · dsimp [u, a₁]
        have hrev := (finOnesPrefix_rev hm_le le_rfl w).symm
        simpa only [Nat.sub_self, finOnesPrefix_zero, Nat.sub_zero] using hrev
      · intro t ht1 htm
        have hmt : mFin ≠ (⟨m + t, by omega⟩ : Fin (K + 1)) := by
          intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; change m = m + t at hv; omega
        have hlt_drift := hmSpec ⟨m + t, by omega⟩ hmt.symm
        have hlt_idx : mFin.val < (⟨m + t, by omega⟩ : Fin (K + 1)).val := by change m < m + t; omega
        have hcmp := ((natDrift_cmp_of_lt w hlt_idx).2.1).mp hlt_drift
        have hdt : (⟨m + t, by omega⟩ : Fin (K + 1)).val - mFin.val = t := by change m + t - m = t; omega
        rw [hdt, finOnesPrefix_suf hm_le htm w] at hcmp; exact hcmp
      · dsimp [v, a₁]
        have hsuf := (finOnesPrefix_suf hm_le le_rfl w).symm
        rwa [Nat.add_sub_of_le hm_le, hw_pref] at hsuf
    · ext i; dsimp only [joinWords, u, v]; have hi_lt : i.val < K := i.isLt
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)

/-! ## 2. Baxter's 2D Polynomial Convolution & Sign Partition -/

/-- Generic 2D recursive logarithmic-derivative coefficient for weight table `wt`. -/
def logDerivCoeff (wt : ℕ → ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, a => ((n + 1 : ℕ) : ℤ) * (wt (n + 1) a : ℤ) -
      ∑ k ∈ (Finset.Ico 1 (n + 1)).attach, ∑ b ∈ Finset.range (a + 1),
        logDerivCoeff wt k.1 b * (wt (n + 1 - k.1) (a - b) : ℤ)
decreasing_by have hk := (Finset.mem_Ico.mp k.2).2; omega

/-- Positive-ballot logarithmic-derivative coefficients. -/
abbrev cPos : ℕ → ℕ → ℤ := logDerivCoeff ballotPosWeight

/-- Negative-ballot logarithmic-derivative coefficients. -/
abbrev cNeg : ℕ → ℕ → ℤ := logDerivCoeff ballotNegWeight

private lemma ballotPosWeight_zero_zero : ballotPosWeight 0 0 = 1 := by
  unfold ballotPosWeight ballotPosWords
  have hs : (Finset.univ.filter (fun w : Fin 0 → Bool =>
      ∀ t : ℕ, 1 ≤ t → t ≤ 0 → 2 ^ t < 3 ^ finOnesPrefix t w)).filter
      (fun w => finOnesPrefix 0 w = 0) = Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, finOnesPrefix_zero, and_true, iff_true, true_and]
    intro t ht1 ht0; omega
  rw [hs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma ballotNegWeight_zero_zero : ballotNegWeight 0 0 = 1 := by
  unfold ballotNegWeight ballotNegWords
  have hs : (Finset.univ.filter (fun w : Fin 0 → Bool =>
      ∀ t : ℕ, 1 ≤ t → t ≤ 0 → 3 ^ finOnesPrefix t w < 2 ^ t)).filter
      (fun w => finOnesPrefix 0 w = 0) = Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, finOnesPrefix_zero, and_true, iff_true, true_and]
    intro t ht1 ht0; omega
  rw [hs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma logDerivCoeff_succ_eq (wt : ℕ → ℕ → ℕ)
    (h00 : wt 0 0 = 1) (h0d : ∀ d : ℕ, 1 ≤ d → wt 0 d = 0) (n a : ℕ) :
    ((n + 1 : ℕ) : ℤ) * (wt (n + 1) a : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.range (a + 1),
        logDerivCoeff wt k b * (wt (n + 1 - k) (a - b) : ℤ) := by
  have hdef : logDerivCoeff wt (n + 1) a = ((n + 1 : ℕ) : ℤ) * (wt (n + 1) a : ℤ) -
      ∑ k ∈ Finset.Ico 1 (n + 1), ∑ b ∈ Finset.range (a + 1),
        logDerivCoeff wt k b * (wt (n + 1 - k) (a - b) : ℤ) := by
    conv_lhs => rw [logDerivCoeff]
    congr 1
    exact Finset.sum_attach (Finset.Ico 1 (n + 1)) fun k =>
      ∑ b ∈ Finset.range (a + 1), logDerivCoeff wt k b * (wt (n + 1 - k) (a - b) : ℤ)
  have htop : ∑ b ∈ Finset.range (a + 1), logDerivCoeff wt (n + 1) b * (wt 0 (a - b) : ℤ) =
      logDerivCoeff wt (n + 1) a := by
    rw [Finset.sum_eq_single a]
    · simp [h00]
    · intro b hb hne
      have hlt : b < a := by have := Finset.mem_range.mp hb; omega
      simp [h0d (a - b) (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, htop]; linarith

lemma cPos_succ_eq (n a : ℕ) :
    ((n + 1 : ℕ) : ℤ) * (ballotPosWeight (n + 1) a : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.range (a + 1),
        cPos k b * (ballotPosWeight (n + 1 - k) (a - b) : ℤ) := by
  refine logDerivCoeff_succ_eq ballotPosWeight ballotPosWeight_zero_zero ?_ n a
  intro d hd; unfold ballotPosWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw0; simp [finOnesPrefix_zero] at hw0; omega

private lemma cNeg_succ_eq (n a : ℕ) :
    ((n + 1 : ℕ) : ℤ) * (ballotNegWeight (n + 1) a : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.range (a + 1),
        cNeg k b * (ballotNegWeight (n + 1 - k) (a - b) : ℤ) := by
  refine logDerivCoeff_succ_eq ballotNegWeight ballotNegWeight_zero_zero ?_ n a
  intro d hd; unfold ballotNegWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw0; simp [finOnesPrefix_zero] at hw0; omega

private lemma ballotPosWeight_zero_of_le {n a : ℕ} (hn : 1 ≤ n) (hle : 3 ^ a ≤ 2 ^ n) :
    ballotPosWeight n a = 0 := by
  unfold ballotPosWeight ballotPosWords
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpref
  have h2lt3 := (Finset.mem_filter.mp hw).2 n hn le_rfl
  rw [hpref] at h2lt3; omega

private lemma ballotNegWeight_zero_of_ge {n a : ℕ} (hn : 1 ≤ n) (hge : 2 ^ n ≤ 3 ^ a) :
    ballotNegWeight n a = 0 := by
  unfold ballotNegWeight ballotNegWords
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpref
  have h3lt2 := (Finset.mem_filter.mp hw).2 n hn le_rfl
  rw [hpref] at h3lt2; omega

private lemma cPos_support : ∀ n a : ℕ, 1 ≤ n → cPos n a ≠ 0 → 2 ^ n < 3 ^ a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro a hn hne
      rcases n with _ | m
      · omega
      · by_contra hle_not
        have hle : 3 ^ a ≤ 2 ^ (m + 1) := Nat.not_lt.mp hle_not
        have hdef : cPos (m + 1) a = ((m + 1 : ℕ) : ℤ) * (ballotPosWeight (m + 1) a : ℤ) -
            ∑ k ∈ Finset.Ico 1 (m + 1), ∑ b ∈ Finset.range (a + 1),
              cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) := by
          conv_lhs => rw [cPos, logDerivCoeff]
          congr 1
          exact Finset.sum_attach (Finset.Ico 1 (m + 1)) fun k =>
            ∑ b ∈ Finset.range (a + 1), cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ)
        have hb0 : ballotPosWeight (m + 1) a = 0 := ballotPosWeight_zero_of_le (by omega) hle
        have hsum0 : ∑ k ∈ Finset.Ico 1 (m + 1), ∑ b ∈ Finset.range (a + 1),
            cPos k b * (ballotPosWeight (m + 1 - k) (a - b) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun b hb => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkm : k < m + 1 := (Finset.mem_Ico.mp hk).2
          have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          by_cases hc0 : cPos k b = 0
          · simp [hc0]
          · have hkb := ih k hkm b hk1 hc0
            have hrem_le : 3 ^ (a - b) ≤ 2 ^ (m + 1 - k) := by
              by_contra hgt_not
              have hgt : 2 ^ (m + 1 - k) < 3 ^ (a - b) := Nat.not_le.mp hgt_not
              have hmul : 2 ^ (m + 1) < 3 ^ a := by
                rw [show m + 1 = k + (m + 1 - k) by omega, show a = b + (a - b) by omega, pow_add, pow_add]
                exact Nat.mul_lt_mul'' hkb hgt
              omega
            rw [ballotPosWeight_zero_of_le (by omega) hrem_le]; simp
        rw [hdef, hb0, hsum0] at hne; simp at hne

private lemma cNeg_support : ∀ n a : ℕ, 1 ≤ n → cNeg n a ≠ 0 → 3 ^ a < 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro a hn hne
      rcases n with _ | m
      · omega
      · by_contra hge_not
        have hge : 2 ^ (m + 1) ≤ 3 ^ a := Nat.not_lt.mp hge_not
        have hdef : cNeg (m + 1) a = ((m + 1 : ℕ) : ℤ) * (ballotNegWeight (m + 1) a : ℤ) -
            ∑ k ∈ Finset.Ico 1 (m + 1), ∑ b ∈ Finset.range (a + 1),
              cNeg k b * (ballotNegWeight (m + 1 - k) (a - b) : ℤ) := by
          conv_lhs => rw [cNeg, logDerivCoeff]
          congr 1
          exact Finset.sum_attach (Finset.Ico 1 (m + 1)) fun k =>
            ∑ b ∈ Finset.range (a + 1), cNeg k b * (ballotNegWeight (m + 1 - k) (a - b) : ℤ)
        have hb0 : ballotNegWeight (m + 1) a = 0 := ballotNegWeight_zero_of_ge (by omega) hge
        have hsum0 : ∑ k ∈ Finset.Ico 1 (m + 1), ∑ b ∈ Finset.range (a + 1),
            cNeg k b * (ballotNegWeight (m + 1 - k) (a - b) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun b hb => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkm : k < m + 1 := (Finset.mem_Ico.mp hk).2
          have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          by_cases hc0 : cNeg k b = 0
          · simp [hc0]
          · have hkb := ih k hkm b hk1 hc0
            have hrem_ge : 2 ^ (m + 1 - k) ≤ 3 ^ (a - b) := by
              by_contra hlt_not
              have hlt : 3 ^ (a - b) < 2 ^ (m + 1 - k) := Nat.not_le.mp hlt_not
              have hmul : 3 ^ a < 2 ^ (m + 1) := by
                rw [show m + 1 = k + (m + 1 - k) by omega, show a = b + (a - b) by omega, pow_add, pow_add]
                exact Nat.mul_lt_mul'' hkb hlt
              omega
            rw [ballotNegWeight_zero_of_ge (by omega) hrem_ge]; simp
        rw [hdef, hb0, hsum0] at hne; simp at hne

private lemma vandermonde_range (k m a : ℕ) :
    ∑ u ∈ Finset.range (a + 1), Nat.choose k u * Nat.choose m (a - u) = Nat.choose (k + m) a := by
  rw [Nat.add_choose_eq k m a]; symm
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_antidiagonal] at hp; exact Finset.mem_range.mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_antidiagonal] at hp₁ hp₂; exact Prod.ext heq (by omega)
  · intro u hu; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    exact ⟨(u, a - u), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro p hp; rw [Finset.mem_antidiagonal] at hp; rw [show a - p.1 = p.2 by omega]

private lemma conv2d_assoc_left (F G H : ℕ → ℕ → ℤ) (N a : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (a + 1),
      (∑ k ∈ Finset.Icc 1 m, ∑ u ∈ Finset.range (b + 1), F k u * G (m - k) (b - u)) *
        H (N - m) (a - b) =
    ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
      F k u * (∑ m' ∈ Finset.range (N - k + 1), ∑ b' ∈ Finset.range (a - u + 1),
        G m' b' * H (N - k - m') (a - u - b')) := by
  let S1 := (Finset.Icc 1 N).sigma fun k =>
    (Finset.range (a + 1)).sigma fun u => (Finset.range (N - k + 1)) ×ˢ (Finset.range (a - u + 1))
  let S2 := (Finset.range (N + 1)).sigma fun m =>
    (Finset.range (a + 1)).sigma fun b => (Finset.Icc 1 m) ×ˢ (Finset.range (b + 1))
  have hR : ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
      F k u * (∑ m' ∈ Finset.range (N - k + 1), ∑ b' ∈ Finset.range (a - u + 1),
        G m' b' * H (N - k - m') (a - u - b')) =
      ∑ p ∈ S1, F p.1 p.2.1 * G p.2.2.1 p.2.2.2 * H (N - p.1 - p.2.2.1) (a - p.2.1 - p.2.2.2) := by
    simp only [S1, Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ => by ring
  have hL : ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (a + 1),
      (∑ k ∈ Finset.Icc 1 m, ∑ u ∈ Finset.range (b + 1), F k u * G (m - k) (b - u)) *
        H (N - m) (a - b) =
      ∑ q ∈ S2, F q.2.2.1 q.2.2.2 * G (q.1 - q.2.2.1) (q.2.1 - q.2.2.2) * H (N - q.1) (a - q.2.1) := by
    simp only [S2, Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_mul]
  rw [hL, hR]; symm
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2.2.1, ⟨p.2.1 + p.2.2.2, (p.1, p.2.1)⟩⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, ⟨u, ⟨m', b'⟩⟩⟩ hp
    simp only [S1, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range, Finset.mem_product] at hp
    rcases hp with ⟨⟨hk1, hkN⟩, hu, hm', hb'⟩
    simp only [S2, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_Icc]
    exact ⟨by omega, by omega, ⟨by omega, by omega⟩, by omega⟩
  · intro ⟨k₁, ⟨u₁, ⟨m₁', b₁'⟩⟩⟩ _ ⟨k₂, ⟨u₂, ⟨m₂', b₂'⟩⟩⟩ _ heq
    have hk : k₁ = k₂ := congrArg (fun x => x.2.2.1) heq
    have hu : u₁ = u₂ := congrArg (fun x => x.2.2.2) heq
    have hm : k₁ + m₁' = k₂ + m₂' := congrArg Sigma.fst heq
    have hb : u₁ + b₁' = u₂ + b₂' := congrArg (fun x => x.2.1) heq
    subst hk; subst hu
    have hm' : m₁' = m₂' := by omega
    have hb' : b₁' = b₂' := by omega
    subst hm'; subst hb'; rfl
  · intro ⟨m, ⟨b, ⟨k, u⟩⟩⟩ hq
    simp only [S2, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_Icc] at hq
    rcases hq with ⟨hm, hb, ⟨hk1, hkm⟩, hub⟩
    refine ⟨⟨k, ⟨u, (m - k, b - u)⟩⟩, ?_, ?_⟩
    · simp only [S1, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range, Finset.mem_product]
      exact ⟨⟨hk1, by omega⟩, by omega, by omega, by omega⟩
    · have hm_eq : k + (m - k) = m := Nat.add_sub_of_le hkm
      have hb_eq : u + (b - u) = b := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hub)
      dsimp only; rw [hm_eq, hb_eq]
  · intro ⟨k, ⟨u, ⟨m', b'⟩⟩⟩ _
    simp only [Nat.add_sub_cancel_left, Nat.sub_sub]

private lemma cPos_add_cNeg_eq_choose :
    ∀ N a : ℕ, 1 ≤ N → cPos N a + cNeg N a = (Nat.choose N a : ℤ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro a hN
      rcases N with _ | n
      · omega
      · let N := n + 1
        have hWH : (N : ℤ) * (Nat.choose N a : ℤ) =
            ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (a + 1),
              ((m : ℤ) * (ballotNegWeight m b : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ) +
               (ballotNegWeight m b : ℤ) * ((N - m : ℕ) : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ)) := by
          rw [← wiener_hopf_ballot_weight_identity N a]
          push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hNm : ((N - m : ℕ) : ℤ) + (m : ℤ) = (N : ℤ) := by exact_mod_cast Nat.sub_add_cancel hm_le
          calc (N : ℤ) * ((ballotNegWeight m b : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ))
              = (((N - m : ℕ) : ℤ) + (m : ℤ)) *
                  ((ballotNegWeight m b : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ)) := by rw [hNm]
            _ = (m : ℤ) * (ballotNegWeight m b : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ) +
                  (ballotNegWeight m b : ℤ) * ((N - m : ℕ) : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ) := by ring
        have hsplit_LR : ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (a + 1),
              ((m : ℤ) * (ballotNegWeight m b : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ) +
               (ballotNegWeight m b : ℤ) * ((N - m : ℕ) : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ)) =
            (∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (a + 1),
              (∑ k ∈ Finset.Icc 1 m, ∑ u ∈ Finset.range (b + 1),
                cNeg k u * (ballotNegWeight (m - k) (b - u) : ℤ)) * (ballotPosWeight (N - m) (a - b) : ℤ)) +
            (∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (a + 1),
              (∑ k ∈ Finset.Icc 1 m, ∑ u ∈ Finset.range (b + 1),
                cPos k u * (ballotPosWeight (m - k) (b - u) : ℤ)) * (ballotNegWeight (N - m) (a - b) : ℤ)) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
            rcases m with _ | m'
            · simp
            · rw [← cNeg_succ_eq m' b]
          · rw [← Finset.sum_flip (f := fun m => ∑ b ∈ Finset.range (a + 1),
                (ballotNegWeight m b : ℤ) * ((N - m : ℕ) : ℤ) * (ballotPosWeight (N - m) (a - b) : ℤ))]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [Nat.sub_sub_self hm_le, ← Finset.sum_flip (f := fun b =>
              (ballotNegWeight (N - m) b : ℤ) * (m : ℤ) * (ballotPosWeight m (a - b) : ℤ))]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hb_le : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            rw [Nat.sub_sub_self hb_le]
            rcases m with _ | m'
            · simp
            · rw [show (ballotNegWeight (N - (m' + 1)) (a - b) : ℤ) * ((m' + 1 : ℕ) : ℤ) *
                  (ballotPosWeight (m' + 1) b : ℤ) =
                  (((m' + 1 : ℕ) : ℤ) * (ballotPosWeight (m' + 1) b : ℤ)) *
                    (ballotNegWeight (N - (m' + 1)) (a - b) : ℤ) by ring,
                cPos_succ_eq m' b]
        have hL_rew := conv2d_assoc_left cNeg (fun x y => (ballotNegWeight x y : ℤ))
          (fun x y => (ballotPosWeight x y : ℤ)) N a
        have hR_rew := conv2d_assoc_left cPos (fun x y => (ballotPosWeight x y : ℤ))
          (fun x y => (ballotNegWeight x y : ℤ)) N a
        have hL_wh : ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
            cNeg k u * (∑ m' ∈ Finset.range (N - k + 1), ∑ b' ∈ Finset.range (a - u + 1),
              (ballotNegWeight m' b' : ℤ) * (ballotPosWeight (N - k - m') (a - u - b') : ℤ)) =
            ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
              cNeg k u * (Nat.choose (N - k) (a - u) : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
          congr 1; exact_mod_cast wiener_hopf_ballot_weight_identity (N - k) (a - u)
        have hR_wh : ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
            cPos k u * (∑ m' ∈ Finset.range (N - k + 1), ∑ b' ∈ Finset.range (a - u + 1),
              (ballotPosWeight m' b' : ℤ) * (ballotNegWeight (N - k - m') (a - u - b') : ℤ)) =
            ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
              cPos k u * (Nat.choose (N - k) (a - u) : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
          congr 1
          have hsym := wiener_hopf_ballot_weight_identity (N - k) (a - u)
          have hswap : ∑ m' ∈ Finset.range (N - k + 1), ∑ b' ∈ Finset.range (a - u + 1),
              ballotPosWeight m' b' * ballotNegWeight (N - k - m') (a - u - b') =
              ∑ m' ∈ Finset.range (N - k + 1), ∑ b' ∈ Finset.range (a - u + 1),
              ballotNegWeight m' b' * ballotPosWeight (N - k - m') (a - u - b') := by
            rw [← Finset.sum_flip (f := fun m' => ∑ b' ∈ Finset.range (a - u + 1),
              ballotPosWeight m' b' * ballotNegWeight (N - k - m') (a - u - b'))]
            refine Finset.sum_congr rfl fun m' hm' => ?_
            have hm'_le : m' ≤ N - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
            rw [Nat.sub_sub_self hm'_le, ← Finset.sum_flip (f := fun b' =>
              ballotPosWeight (N - k - m') b' * ballotNegWeight m' (a - u - b'))]
            refine Finset.sum_congr rfl fun b' hb' => ?_
            have hb'_le : b' ≤ a - u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
            rw [Nat.sub_sub_self hb'_le]; ring
          exact_mod_cast hswap.trans hsym
        have hcomb : (N : ℤ) * (Nat.choose N a : ℤ) =
            ∑ k ∈ Finset.Icc 1 N, ∑ u ∈ Finset.range (a + 1),
              (cPos k u + cNeg k u) * (Nat.choose (N - k) (a - u) : ℤ) := by
          rw [hWH, hsplit_LR, hL_rew, hR_rew, hL_wh, hR_wh, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        have hIcc : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; dsimp [N]; omega
        have htop : ∑ u ∈ Finset.range (a + 1), (cPos N u + cNeg N u) * (Nat.choose (N - N) (a - u) : ℤ) =
            cPos N a + cNeg N a := by
          rw [Nat.sub_self, Finset.sum_eq_single a]
          · simp
          · intro u hu hne
            have hlt : u < a := by have := Finset.mem_range.mp hu; omega
            have h0 : Nat.choose 0 (a - u) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h0]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot
        have hbot : ∑ k ∈ Finset.Ico 1 N, ∑ u ∈ Finset.range (a + 1),
              (cPos k u + cNeg k u) * (Nat.choose (N - k) (a - u) : ℤ) =
            ((N - 1 : ℕ) : ℤ) * (Nat.choose N a : ℤ) := by
          calc ∑ k ∈ Finset.Ico 1 N, ∑ u ∈ Finset.range (a + 1),
                (cPos k u + cNeg k u) * (Nat.choose (N - k) (a - u) : ℤ)
              = ∑ k ∈ Finset.Ico 1 N, ∑ u ∈ Finset.range (a + 1),
                  ((Nat.choose k u : ℤ) * (Nat.choose (N - k) (a - u) : ℤ)) := by
                  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun u _ => ?_
                  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
                  have hkN : k < N := (Finset.mem_Ico.mp hk).2
                  rw [ih k hkN u hk1]
            _ = ∑ k ∈ Finset.Ico 1 N, (Nat.choose N a : ℤ) := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hkN : k ≤ N := (Finset.mem_Ico.mp hk).2.le
                  have hv : ∑ u ∈ Finset.range (a + 1), Nat.choose k u * Nat.choose (N - k) (a - u) =
                      Nat.choose N a := by
                    rw [vandermonde_range k (N - k) a, Nat.add_sub_of_le hkN]
                  exact_mod_cast hv
            _ = ((N - 1 : ℕ) : ℤ) * (Nat.choose N a : ℤ) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hNnot : N ∉ Finset.Ico 1 N := by simp
        rw [hIcc, Finset.sum_insert hNnot, htop, hbot] at hcomb
        have hN1 : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := rfl
        nlinarith

lemma cPos_eq_ite_choose (k a : ℕ) (hk : 1 ≤ k) :
    cPos k a = if 2 ^ k < 3 ^ a then (Nat.choose k a : ℤ) else 0 := by
  by_cases hgt : 2 ^ k < 3 ^ a
  · simp only [hgt, ↓reduceIte]
    have hneg0 : cNeg k a = 0 := by by_contra hc; have := cNeg_support k a hk hc; omega
    have hadd := cPos_add_cNeg_eq_choose k a hk; omega
  · simp only [hgt, ↓reduceIte]
    by_contra hc; exact hgt (cPos_support k a hk hc)

end CollatzAnalytic.SpitzerBallotCore
