/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FareyLiftingQuietSlabBase

/-!
# Universal Farey-Lifting Quiet-Slab Lock & Exact Ballot DP Log-Concavity Base (`#587` Base)

Facade & Section 3 module for `#587` (`VertexLoudSupermartingaleAndAllFreqThinningCore`):
- Re-exports `CollatzAnalytic.FareyLiftingQuietSlabBase` (natural-number swap-generator
  factorisation, step carry-quotient, exact `{1..8}` Bezout norm `≤ 40`, Branch 1 UF slab
  bound, and Universal Farey-Lifting `3`-adic Lock).
- Proves exact ballot DP log-concavity with interval positive support (`IsLogConcaveInterval`),
  matches `ballotDPCount` to `(ballotCompletions r (M - j) s j).card`, proves right-of-mode
  decreasing monotonicity, and combines with `#586`'s double-counting law to obtain an
  unconditional unimodal right-of-mode `p₁` lower bound.
-/

namespace CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase

export CollatzAnalytic.FareyLiftingQuietSlabBase
  (jPref swapInvA swapGen_eq_pow3_mul_swapInvA swapGen_step_carry_quotient
   bezout_norm_le_forty_on_Icc_eight branch1_generic_uf_quiet_slab_cap
   universal_farey_lifting_three_adic_lock)

/-! ## 3. Exact Ballot DP Log-Concavity & Unimodal Right-of-Mode `p₁` Floor -/

/-- Log-concavity paired with interval (gap-free) positive support on `ℤ → ℕ`. -/
def IsLogConcaveInterval (f : ℤ → ℕ) : Prop :=
  (∀ j : ℤ, f (j - 1) * f (j + 1) ≤ f j ^ 2) ∧
    (∀ a b c : ℤ, a ≤ b → b ≤ c → 0 < f a → 0 < f c → 0 < f b)

private lemma logConcaveInterval_cross_le {f : ℤ → ℕ} (hf : IsLogConcaveInterval f) (j : ℤ) :
    f (j - 1) * f (j + 2) ≤ f j * f (j + 1) := by
  by_cases hj0 : f j = 0
  · have hside : f (j - 1) = 0 ∨ f (j + 2) = 0 := by
      by_contra hcon
      have ha : 0 < f (j - 1) := Nat.pos_of_ne_zero (fun h => hcon (Or.inl h))
      have hc : 0 < f (j + 2) := Nat.pos_of_ne_zero (fun h => hcon (Or.inr h))
      have hb := hf.2 (j - 1) j (j + 2) (by omega) (by omega) ha hc
      omega
    rcases hside with h | h <;> simp [h, hj0]
  · by_cases hj1 : f (j + 1) = 0
    · have hside : f (j - 1) = 0 ∨ f (j + 2) = 0 := by
        by_contra hcon
        have ha : 0 < f (j - 1) := Nat.pos_of_ne_zero (fun h => hcon (Or.inl h))
        have hc : 0 < f (j + 2) := Nat.pos_of_ne_zero (fun h => hcon (Or.inr h))
        have hb := hf.2 (j - 1) (j + 1) (j + 2) (by omega) (by omega) ha hc
        omega
      rcases hside with h | h <;> simp [h, hj1]
    · have h1 := hf.1 j
      have h2 := hf.1 (j + 1)
      have hprod_pos : 0 < f j * f (j + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hj1)
      have hsq : (f (j - 1) * f (j + 2)) * (f j * f (j + 1)) ≤ (f j * f (j + 1)) * (f j * f (j + 1)) := by
        have h1' : f (j - 1) * f (j + 1) ≤ f j * f j := by simpa [sq] using h1
        have h2' : f j * f (j + 2) ≤ f (j + 1) * f (j + 1) := by
          simpa [sq, show (j + 1 - 1 : ℤ) = j by omega, show (j + 1 + 1 : ℤ) = j + 2 by omega] using h2
        calc (f (j - 1) * f (j + 2)) * (f j * f (j + 1))
            = (f (j - 1) * f (j + 1)) * (f j * f (j + 2)) := by ring
          _ ≤ (f j * f j) * (f (j + 1) * f (j + 1)) := Nat.mul_le_mul h1' h2'
          _ = (f j * f (j + 1)) * (f j * f (j + 1)) := by ring
      exact Nat.le_of_mul_le_mul_right hsq hprod_pos

/-- `(1, 1)`-shift convolution preserves `IsLogConcaveInterval`. -/
theorem isLogConcaveInterval_add_shift {f : ℤ → ℕ} (hf : IsLogConcaveInterval f) :
    IsLogConcaveInterval (fun j => f j + f (j + 1)) := by
  refine ⟨fun j => ?_, fun a b c hab hbc ha hc => ?_⟩
  · have h1 := hf.1 j
    have h2 : f j * f (j + 2) ≤ f (j + 1) ^ 2 := by
      simpa [show (j + 1 - 1 : ℤ) = j by omega, show (j + 1 + 1 : ℤ) = j + 2 by omega] using hf.1 (j + 1)
    have h3 := logConcaveInterval_cross_le hf j
    dsimp only; rw [sub_add_cancel, show (j + 1 + 1 : ℤ) = j + 2 by omega]
    calc (f (j - 1) + f j) * (f (j + 1) + f (j + 2))
        = f (j - 1) * f (j + 1) + f (j - 1) * f (j + 2) + f j * f (j + 1) + f j * f (j + 2) := by ring
      _ ≤ f j ^ 2 + f j * f (j + 1) + f j * f (j + 1) + f (j + 1) ^ 2 := by gcongr
      _ = (f j + f (j + 1)) ^ 2 := by ring
  · dsimp only at ha hc ⊢
    have ha' : 0 < f a ∨ 0 < f (a + 1) := by omega
    have hc' : 0 < f c ∨ 0 < f (c + 1) := by omega
    rcases ha' with ha0 | ha1 <;> rcases hc' with hc0 | hc1
    · have := hf.2 a b c hab hbc ha0 hc0; omega
    · by_cases hbc_eq : b = c
      · subst hbc_eq; omega
      · have := hf.2 a (b + 1) (c + 1) (by omega) (by omega) ha0 hc1; omega
    · by_cases hab_eq : a = b
      · subst hab_eq; omega
      · have := hf.2 (a + 1) b c (by omega) hbc ha1 hc0; omega
    · have := hf.2 (a + 1) (b + 1) (c + 1) (by omega) (by omega) ha1 hc1; omega

/-- Upward-closed interval truncation preserves `IsLogConcaveInterval`. -/
theorem isLogConcaveInterval_truncate {f : ℤ → ℕ} (hf : IsLogConcaveInterval f)
    (P : ℤ → Prop) (hup : ∀ a b : ℤ, a ≤ b → P a → P b) :
    IsLogConcaveInterval (fun j => if P j then f j else 0) := by
  refine ⟨fun j => ?_, fun a b c hab hbc ha hc => ?_⟩
  · by_cases hpj : P j
    · simp only [hpj, ↓reduceIte]
      have h1 : (if P (j - 1) then f (j - 1) else 0) ≤ f (j - 1) := by split_ifs <;> omega
      have h2 : (if P (j + 1) then f (j + 1) else 0) ≤ f (j + 1) := by split_ifs <;> omega
      exact (Nat.mul_le_mul h1 h2).trans (hf.1 j)
    · have hnm : ¬ P (j - 1) := fun hm => hpj (hup (j - 1) j (by omega) hm)
      simp [hpj, hnm]
  · by_cases hpa : P a
    · by_cases hpc : P c
      · have hpb := hup a b hab hpa
        simp only [hpa, hpb, hpc, ↓reduceIte] at ha hc ⊢
        exact hf.2 a b c hab hbc ha hc
      · simp [hpc] at hc
    · simp [hpa] at ha

/-- Ballot prefix cutoff predicate `(0 ≤ j) ∧ (s = 0 ∨ 4^s < 3^j)`. -/
def ballotMinJ (s : ℕ) (j : ℤ) : Prop :=
  0 ≤ j ∧ (s = 0 ∨ 4 ^ s < 3 ^ j.toNat)

private lemma ballotMinJ_upward (s : ℕ) : ∀ a b : ℤ, a ≤ b → ballotMinJ s a → ballotMinJ s b := by
  intro a b hab ⟨ha0, hpow⟩
  refine ⟨by omega, ?_⟩
  rcases hpow with hs0 | hlt
  · left; exact hs0
  · right; exact hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Exact weighted ballot DP recursion `D(r, s, j)` (`r` remaining pairs from state `(2*s, j)`
with target odd total `M`). -/
def ballotDPCount (M : ℕ) : ℕ → ℕ → ℤ → ℕ
  | 0, _, j => if j = (M : ℤ) then 1 else 0
  | r + 1, s, j =>
      if ballotMinJ s j then
        ballotDPCount M r (s + 1) j +
          2 * ballotDPCount M r (s + 1) (j + 1) +
          ballotDPCount M r (s + 1) (j + 2)
      else 0

/-- **Exact Ballot DP Log-Concavity Theorem:** For every `M r s`, `j ↦ ballotDPCount M r s j`
is log-concave with interval positive support. -/
theorem ballotDP_isLogConcaveInterval (M r s : ℕ) :
    IsLogConcaveInterval (ballotDPCount M r s) := by
  induction r generalizing s with
  | zero =>
      refine ⟨fun j => ?_, fun a b c hab hbc ha hc => ?_⟩ <;>
        · dsimp [ballotDPCount] at *; split_ifs at * <;> omega
  | succ r ih =>
      have hg1 := isLogConcaveInterval_add_shift (ih (s + 1))
      have hg2 := isLogConcaveInterval_add_shift hg1
      have htrunc := isLogConcaveInterval_truncate hg2 (ballotMinJ s) (ballotMinJ_upward s)
      have hfun_eq : (fun j => if ballotMinJ s j then
          (ballotDPCount M r (s + 1) j + ballotDPCount M r (s + 1) (j + 1)) +
            (ballotDPCount M r (s + 1) (j + 1) + ballotDPCount M r (s + 1) (j + 1 + 1)) else 0) =
          ballotDPCount M (r + 1) s := by
        funext j; dsimp [ballotDPCount]; rw [show (j + 1 + 1 : ℤ) = j + 2 by omega]; ring_nf
      rwa [hfun_eq] at htrunc

private lemma ballotDPCount_eq_zero_of_lt {M : ℕ} :
    ∀ (r s : ℕ) (j : ℤ), (M : ℤ) < j → ballotDPCount M r s j = 0 := by
  intro r
  induction r with
  | zero => intro s j hj; dsimp [ballotDPCount]; split_ifs <;> omega
  | succ r ih =>
      intro s j hj; dsimp [ballotDPCount]; split_ifs
      · rw [ih (s + 1) j hj, ih (s + 1) (j + 1) (by omega), ih (s + 1) (j + 2) (by omega)]
      · rfl

private lemma fin_pair_split_filter_card {r : ℕ} (v : Fin (2 * (r + 1)) → Bool) (K : ℕ) :
    let tail : Fin (2 * r) → Bool := fun i => v ⟨i.val + 2, by omega⟩
    let d0 : ℕ := (if v ⟨0, by omega⟩ then 1 else 0) + (if v ⟨1, by omega⟩ then 1 else 0)
    (Finset.univ.filter fun i : Fin (2 * (r + 1)) => i.val < K + 2 ∧ v i = true).card =
      d0 + (Finset.univ.filter fun i : Fin (2 * r) => i.val < K ∧ tail i = true).card := by
  dsimp only
  let S := Finset.univ.filter fun i : Fin (2 * (r + 1)) => i.val < K + 2 ∧ v i = true
  let T := Finset.univ.filter fun i : Fin (2 * r) => i.val < K ∧ v ⟨i.val + 2, by omega⟩ = true
  let p0 : Fin (2 * (r + 1)) := ⟨0, by omega⟩
  let p1 : Fin (2 * (r + 1)) := ⟨1, by omega⟩
  let emb : Fin (2 * r) ↪ Fin (2 * (r + 1)) :=
    ⟨fun i => ⟨i.val + 2, by omega⟩, fun a b h => Fin.ext (by simp only [Fin.ext_iff] at h; omega)⟩
  let S0 : Finset (Fin (2 * (r + 1))) := if v p0 = true then {p0} else ∅
  let S1 : Finset (Fin (2 * (r + 1))) := if v p1 = true then {p1} else ∅
  have hS_eq : S = S0 ∪ (S1 ∪ T.map emb) := by
    ext x
    simp only [S, S0, S1, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · intro ⟨hxK, hvx⟩
      rcases hx_cases : x.val with _ | _ | k
      · left; have hx0 : x = p0 := Fin.ext hx_cases; subst hx0; simp [hvx]
      · right; left; have hx1 : x = p1 := Fin.ext hx_cases; subst hx1; simp [hvx]
      · right; right
        have hkK : k < K := by omega
        have hxk : (⟨k + 2, by omega⟩ : Fin (2 * (r + 1))) = x := Fin.ext (by simp [hx_cases])
        refine ⟨⟨k, by omega⟩, ⟨hkK, ?_⟩, ?_⟩
        · simpa [hxk] using hvx
        · exact Fin.ext (by change k + 2 = x.val; omega)
    · intro h
      rcases h with h0 | h1 | ⟨i, ⟨hiK, hvi⟩, hxi⟩
      · have hvp0 : v p0 = true := by by_contra hf; simp [hf] at h0
        simp only [hvp0, ↓reduceIte, Finset.mem_singleton] at h0
        subst h0; exact ⟨by change 0 < K + 2; omega, hvp0⟩
      · have hvp1 : v p1 = true := by by_contra hf; simp [hf] at h1
        simp only [hvp1, ↓reduceIte, Finset.mem_singleton] at h1
        subst h1; exact ⟨by change 1 < K + 2; omega, hvp1⟩
      · subst hxi; exact ⟨by change i.val + 2 < K + 2; omega, hvi⟩
  have hd01 : Disjoint S0 (S1 ∪ T.map emb) := by
    rw [Finset.disjoint_left]; intro x hx0 hrest
    have hx_eq0 : x = p0 := by by_cases h : v p0 = true <;> simp [S0, h] at hx0; exact hx0
    subst hx_eq0
    rcases Finset.mem_union.mp hrest with h1 | hmap
    · have hp : p0 = p1 := by by_cases h : v p1 = true <;> simp [S1, h] at h1; exact h1
      have hpv : p0.val = p1.val := congrArg Fin.val hp
      change 0 = 1 at hpv; omega
    · rcases Finset.mem_map.mp hmap with ⟨i, _, hi⟩
      have hiv : (emb i).val = p0.val := congrArg Fin.val hi
      change i.val + 2 = 0 at hiv; omega
  have hd1t : Disjoint S1 (T.map emb) := by
    rw [Finset.disjoint_left]; intro x hx1 hmap
    have hx_eq1 : x = p1 := by by_cases h : v p1 = true <;> simp [S1, h] at hx1; exact hx1
    subst hx_eq1
    rcases Finset.mem_map.mp hmap with ⟨i, _, hi⟩
    have hiv : (emb i).val = p1.val := congrArg Fin.val hi
    change i.val + 2 = 1 at hiv; omega
  have hcard_S : S.card = S0.card + S1.card + (T.map emb).card := by
    rw [hS_eq, Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd1t, add_assoc]
  rw [Finset.card_map] at hcard_S
  have hc0 : S0.card = if v p0 then 1 else 0 := by cases hv0 : v p0 <;> simp [S0, hv0]
  have hc1 : S1.card = if v p1 then 1 else 0 := by cases hv1 : v p1 <;> simp [S1, hv1]
  dsimp only [S, T, p0, p1] at hcard_S hc0 hc1
  omega

private lemma fin_pair_split_total_card {r : ℕ} (v : Fin (2 * (r + 1)) → Bool) :
    let tail : Fin (2 * r) → Bool := fun i => v ⟨i.val + 2, by omega⟩
    let d0 : ℕ := (if v ⟨0, by omega⟩ then 1 else 0) + (if v ⟨1, by omega⟩ then 1 else 0)
    (Finset.univ.filter fun i : Fin (2 * (r + 1)) => v i = true).card =
      d0 + (Finset.univ.filter fun i : Fin (2 * r) => tail i = true).card := by
  have h1 := fin_pair_split_filter_card v (2 * r)
  have hL : (Finset.univ.filter fun i : Fin (2 * (r + 1)) => i.val < 2 * r + 2 ∧ v i = true) =
      Finset.univ.filter fun i : Fin (2 * (r + 1)) => v i = true := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨i.isLt, h⟩⟩
  have hR : (Finset.univ.filter fun i : Fin (2 * r) => i.val < 2 * r ∧ v ⟨i.val + 2, by omega⟩ = true) =
      Finset.univ.filter fun i : Fin (2 * r) => v ⟨i.val + 2, by omega⟩ = true := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨i.isLt, h⟩⟩
  dsimp only at h1 ⊢; rwa [hL, hR] at h1

/-- Exact identity between `ballotDPCount` and `(ballotCompletions r (M - j) s j).card`
whenever `4^(s + r) < 3^M`. -/
theorem ballotDPCount_eq_ballotCompletions_card {M : ℕ} :
    ∀ (r s j : ℕ), 4 ^ (s + r) < 3 ^ M → j ≤ M → (s = 0 ∨ 4 ^ s < 3 ^ j) →
      ballotDPCount M r s (j : ℤ) = (ballotCompletions r (M - j) s j).card := by
  intro r
  induction r with
  | zero =>
      intro s j _ hjM _
      dsimp [ballotDPCount, ballotCompletions]
      by_cases hjm : j = M
      · subst hjm
        simp only [↓reduceIte, Nat.sub_self]
        have hfilt : Finset.univ.filter (fun v : Fin 0 → Bool =>
            (Finset.univ.filter fun i : Fin 0 => v i = true).card = 0 ∧
              ∀ t : ℕ, 1 ≤ t → t ≤ 0 →
                4 ^ (s + t) < 3 ^ (j + (Finset.univ.filter fun i : Fin 0 => i.val < 2 * t ∧ v i = true).card)) =
            Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨by simp, fun t ht1 ht0 => by omega⟩
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      · have hjne : (j : ℤ) ≠ (M : ℤ) := by omega
        simp only [hjne, ↓reduceIte]
        symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; rw [Finset.mem_filter] at hv
        have h0 : (Finset.univ.filter fun i : Fin 0 => v i = true).card = 0 := by simp
        omega
  | succ r ih =>
      intro s j hsr hjM hsj
      have hmin : ballotMinJ s (j : ℤ) := ⟨Int.natCast_nonneg j, by simpa using hsj⟩
      dsimp [ballotDPCount]; simp only [hmin, ↓reduceIte]
      let f_split : (Fin (2 * (r + 1)) → Bool) → (Bool × Bool) × (Fin (2 * r) → Bool) :=
        fun v => ((v ⟨0, by omega⟩, v ⟨1, by omega⟩), fun i => v ⟨i.val + 2, by omega⟩)
      let g_join : (Bool × Bool) × (Fin (2 * r) → Bool) → (Fin (2 * (r + 1)) → Bool) :=
        fun p i => if h0 : i.val = 0 then p.1.1 else if h1 : i.val = 1 then p.1.2 else p.2 ⟨i.val - 2, by omega⟩
      have h_g0 : ∀ (p : (Bool × Bool) × (Fin (2 * r) → Bool)), g_join p ⟨0, by omega⟩ = p.1.1 := by
        intro p; rfl
      have h_g1 : ∀ (p : (Bool × Bool) × (Fin (2 * r) → Bool)), g_join p ⟨1, by omega⟩ = p.1.2 := by
        intro p
        have h1_mod : (⟨1, by omega⟩ : Fin (2 * (r + 1))).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * (r + 1))
        dsimp [g_join]; split_ifs with h1
        · rfl
        · exact absurd h1_mod h1
      have h_gt : ∀ (p : (Bool × Bool) × (Fin (2 * r) → Bool)) (i : Fin (2 * r)),
          g_join p ⟨i.val + 2, by omega⟩ = p.2 i := by
        intro p i; dsimp [g_join]; congr 1
      have hinvL : ∀ v, g_join (f_split v) = v := fun v => by
        funext i; dsimp [g_join, f_split]
        split_ifs with h0 h1
        · exact congrArg v (Fin.ext (by simp [h0]))
        · exact congrArg v (Fin.ext (by rw [h1]; exact (Nat.mod_eq_of_lt (by omega : 1 < 2 * (r + 1))).symm))
        · exact congrArg v (Fin.ext (by change (i.val - 2) + 2 = i.val; omega))
      have hinvR : ∀ p, f_split (g_join p) = p := fun ⟨⟨b0, b1⟩, tail⟩ =>
        Prod.ext (Prod.ext (h_g0 _) (h_g1 _)) (funext fun i => h_gt _ i)
      let e : (Fin (2 * (r + 1)) → Bool) ≃ (Bool × Bool) × (Fin (2 * r) → Bool) :=
        ⟨f_split, g_join, hinvL, hinvR⟩
      let S_target := (ballotCompletions (r + 1) (M - j) s j).map e.toEmbedding
      rw [show (ballotCompletions (r + 1) (M - j) s j).card = S_target.card from (Finset.card_map _).symm]
      let B00 := Finset.univ.filter fun tail : Fin (2 * r) → Bool =>
        (4 ^ (s + 1) < 3 ^ j) ∧ j ≤ M ∧ tail ∈ ballotCompletions r (M - j) (s + 1) j
      let B10 := Finset.univ.filter fun tail : Fin (2 * r) → Bool =>
        (4 ^ (s + 1) < 3 ^ (j + 1)) ∧ j + 1 ≤ M ∧ tail ∈ ballotCompletions r (M - (j + 1)) (s + 1) (j + 1)
      let B11 := Finset.univ.filter fun tail : Fin (2 * r) → Bool =>
        (4 ^ (s + 1) < 3 ^ (j + 2)) ∧ j + 2 ≤ M ∧ tail ∈ ballotCompletions r (M - (j + 2)) (s + 1) (j + 2)
      let mkPair : Bool → Bool → Finset (Fin (2 * r) → Bool) → Finset ((Bool × Bool) × (Fin (2 * r) → Bool)) :=
        fun b0 b1 B => B.map ⟨fun t => ((b0, b1), t), fun x y h => by simpa using h⟩
      have hS_eq : S_target =
          mkPair false false B00 ∪ (mkPair true false B10 ∪ (mkPair false true B10 ∪ mkPair true true B11)) := by
        ext ⟨⟨b0, b1⟩, tail⟩
        simp only [S_target, Finset.mem_map, Finset.mem_union, mkPair,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨v, hv, hev⟩
          have hv' : v = e.symm ((b0, b1), tail) := e.eq_symm_apply.mpr hev
          subst hv'
          dsimp [e] at hv
          have hb0 : g_join ((b0, b1), tail) ⟨0, by omega⟩ = b0 := h_g0 _
          have hb1 : g_join ((b0, b1), tail) ⟨1, by omega⟩ = b1 := h_g1 _
          have htail : ∀ i : Fin (2 * r), g_join ((b0, b1), tail) ⟨i.val + 2, by omega⟩ = tail i := h_gt _
          rw [ballotCompletions, Finset.mem_filter] at hv; obtain ⟨_, htot, hpref⟩ := hv
          have htot_sp := fin_pair_split_total_card (g_join ((b0, b1), tail))
          dsimp only at htot_sp; simp only [hb0, hb1, htail] at htot_sp
          have ht1 := hpref 1 le_rfl (by omega)
          have ht1_sp := fin_pair_split_filter_card (g_join ((b0, b1), tail)) 0
          dsimp only at ht1_sp; simp only [hb0, hb1, htail] at ht1_sp
          have hrem0 : (Finset.univ.filter fun i : Fin (2 * r) => i.val < 0 ∧ tail i = true).card = 0 := by simp
          rw [hrem0, add_zero] at ht1_sp
          have htail_pref : ∀ t : ℕ, 1 ≤ t → t ≤ r →
              4 ^ ((s + 1) + t) < 3 ^ ((j + ((if b0 then 1 else 0) + (if b1 then 1 else 0))) +
                (Finset.univ.filter fun i : Fin (2 * r) => i.val < 2 * t ∧ tail i = true).card) := by
            intro t ht1 htr
            have hpt := hpref (t + 1) (by omega) (by omega)
            have hpt_sp := fin_pair_split_filter_card (g_join ((b0, b1), tail)) (2 * t)
            dsimp only at hpt_sp; simp only [hb0, hb1, htail] at hpt_sp
            rw [show s + (t + 1) = (s + 1) + t by omega, show 2 * (t + 1) = 2 * t + 2 by omega, hpt_sp] at hpt
            simpa [add_assoc] using hpt
          cases b0 <;> cases b1
          · left; refine ⟨tail, ?_, rfl⟩
            simp only [B00, Finset.mem_filter, Finset.mem_univ, true_and, ballotCompletions]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at htot_sp ht1_sp htail_pref
            rw [ht1_sp, add_zero] at ht1; exact ⟨ht1, hjM, by omega, htail_pref⟩
          · right; right; left; refine ⟨tail, ?_, rfl⟩
            simp only [B10, Finset.mem_filter, Finset.mem_univ, true_and, ballotCompletions]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at htot_sp ht1_sp htail_pref
            rw [ht1_sp] at ht1; refine ⟨ht1, by omega, by omega, htail_pref⟩
          · right; left; refine ⟨tail, ?_, rfl⟩
            simp only [B10, Finset.mem_filter, Finset.mem_univ, true_and, ballotCompletions]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at htot_sp ht1_sp htail_pref
            rw [ht1_sp] at ht1; refine ⟨ht1, by omega, by omega, htail_pref⟩
          · right; right; right; refine ⟨tail, ?_, rfl⟩
            simp only [B11, Finset.mem_filter, Finset.mem_univ, true_and, ballotCompletions]
            simp only [↓reduceIte] at htot_sp ht1_sp htail_pref
            rw [ht1_sp] at ht1; refine ⟨ht1, by omega, by omega, htail_pref⟩
        · intro hmem
          refine ⟨g_join ((b0, b1), tail), ?_, hinvR ((b0, b1), tail)⟩
          have hmem_pair : ∀ (c0 c1 : Bool) (B : Finset (Fin (2 * r) → Bool))
              (f : (Fin (2 * r) → Bool) ↪ (Bool × Bool) × (Fin (2 * r) → Bool)),
              (∀ t, f t = ((c0, c1), t)) → (∃ a ∈ B, f a = ((b0, b1), tail)) →
              b0 = c0 ∧ b1 = c1 ∧ tail ∈ B := by
            intro c0 c1 B f hf ⟨a, ha, heq⟩
            rw [hf a] at heq
            rcases Prod.mk.inj heq with ⟨hc, rfl⟩
            rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, ha⟩
          have hcond_step : ∀ (d : ℕ) (hb_sum : (if b0 then 1 else 0) + (if b1 then 1 else 0) = d),
              (4 ^ (s + 1) < 3 ^ (j + d)) ∧ j + d ≤ M ∧ tail ∈ ballotCompletions r (M - (j + d)) (s + 1) (j + d) →
              g_join ((b0, b1), tail) ∈ ballotCompletions (r + 1) (M - j) s j := by
            intro d hb_sum ht0
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotCompletions] at ht0 ⊢
            rcases ht0 with ⟨ht1, _, htot_t, hpref_t⟩
            have hb0 : g_join ((b0, b1), tail) ⟨0, by omega⟩ = b0 := h_g0 _
            have hb1 : g_join ((b0, b1), tail) ⟨1, by omega⟩ = b1 := h_g1 _
            have htail : ∀ i : Fin (2 * r), g_join ((b0, b1), tail) ⟨i.val + 2, by omega⟩ = tail i := h_gt _
            have htot_sp := fin_pair_split_total_card (g_join ((b0, b1), tail))
            dsimp only at htot_sp; simp only [hb0, hb1, htail] at htot_sp
            refine ⟨by rw [htot_sp, htot_t, hb_sum]; omega, fun t h1 htr => ?_⟩
            rcases eq_or_lt_of_le h1 with rfl | ht_gt1
            · have ht1_sp := fin_pair_split_filter_card (g_join ((b0, b1), tail)) 0
              dsimp only at ht1_sp; simp only [hb0, hb1, htail] at ht1_sp
              have hrem0 : (Finset.univ.filter fun i : Fin (2 * r) => i.val < 0 ∧ tail i = true).card = 0 := by simp
              have hcard2 : (Finset.univ.filter fun i : Fin (2 * (r + 1)) =>
                  i.val < 2 * 1 ∧ g_join ((b0, b1), tail) i = true).card = d := by
                have hs : (Finset.univ.filter fun i : Fin (2 * (r + 1)) =>
                      i.val < 2 * 1 ∧ g_join ((b0, b1), tail) i = true) =
                    (Finset.univ.filter fun i : Fin (2 * (r + 1)) =>
                      i.val < 0 + 2 ∧ g_join ((b0, b1), tail) i = true) := by ext x; simp
                rw [hs, ht1_sp, hrem0, add_zero, hb_sum]
              rwa [hcard2]
            · have hp := hpref_t (t - 1) (by omega) (by omega)
              have hp_sp := fin_pair_split_filter_card (g_join ((b0, b1), tail)) (2 * (t - 1))
              dsimp only at hp_sp; simp only [hb0, hb1, htail] at hp_sp
              rw [show s + t = s + 1 + (t - 1) by omega, show 2 * t = 2 * (t - 1) + 2 by omega, hp_sp, hb_sum]
              simpa [add_assoc] using hp
          rcases hmem with h | h | h | h
          · obtain ⟨rfl, rfl, ht0⟩ := hmem_pair false false B00 _ (fun _ => rfl) h
            exact hcond_step 0 rfl (by simpa [B00] using ht0)
          · obtain ⟨rfl, rfl, ht0⟩ := hmem_pair true false B10 _ (fun _ => rfl) h
            exact hcond_step 1 rfl (by simpa [B10] using ht0)
          · obtain ⟨rfl, rfl, ht0⟩ := hmem_pair false true B10 _ (fun _ => rfl) h
            exact hcond_step 1 rfl (by simpa [B10] using ht0)
          · obtain ⟨rfl, rfl, ht0⟩ := hmem_pair true true B11 _ (fun _ => rfl) h
            exact hcond_step 2 rfl (by simpa [B11] using ht0)
      have hdisj : ∀ (b0 b1 c0 c1 : Bool) (A B : Finset (Fin (2 * r) → Bool)),
          (b0 ≠ c0 ∨ b1 ≠ c1) → Disjoint (mkPair b0 b1 A) (mkPair c0 c1 B) := fun b0 b1 c0 c1 A B hne => by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨t1, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨t2, _, heq⟩
        change ((c0, c1), t2) = ((b0, b1), t1) at heq
        rcases Prod.mk.inj heq with ⟨hc, _⟩; rcases Prod.mk.inj hc with ⟨hb0, hb1⟩
        rcases hne with h | h <;> exact h (by symm; assumption)
      rw [hS_eq, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_union_right]; refine ⟨hdisj false false true false _ _ (Or.inl (by decide)),
            Finset.disjoint_union_right.mpr ⟨hdisj false false false true _ _ (Or.inr (by decide)),
              hdisj false false true true _ _ (Or.inl (by decide))⟩⟩),
        Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_union_right]; exact ⟨hdisj true false false true _ _ (Or.inl (by decide)),
            hdisj true false true true _ _ (Or.inr (by decide))⟩),
        Finset.card_union_of_disjoint (hdisj false true true true _ _ (Or.inl (by decide)))]
      simp only [mkPair, Finset.card_map]
      have hterm : ∀ d : ℕ,
          (Finset.univ.filter fun tail : Fin (2 * r) → Bool =>
            (4 ^ (s + 1) < 3 ^ (j + d)) ∧ j + d ≤ M ∧ tail ∈ ballotCompletions r (M - (j + d)) (s + 1) (j + d)).card =
          ballotDPCount M r (s + 1) ((j : ℤ) + d) := by
        intro d
        by_cases hcond : 4 ^ (s + 1) < 3 ^ (j + d) ∧ j + d ≤ M
        · have hfilt : (Finset.univ.filter fun tail : Fin (2 * r) → Bool =>
              (4 ^ (s + 1) < 3 ^ (j + d)) ∧ j + d ≤ M ∧ tail ∈ ballotCompletions r (M - (j + d)) (s + 1) (j + d)) =
              ballotCompletions r (M - (j + d)) (s + 1) (j + d) := by ext t; simp [hcond.1, hcond.2]
          rw [hfilt, ← ih (s + 1) (j + d) (by rwa [show s + 1 + r = s + (r + 1) by omega]) hcond.2 (Or.inr hcond.1)]
          push_cast; rfl
        · have hzero : (Finset.univ.filter fun tail : Fin (2 * r) → Bool =>
              (4 ^ (s + 1) < 3 ^ (j + d)) ∧ j + d ≤ M ∧ tail ∈ ballotCompletions r (M - (j + d)) (s + 1) (j + d)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht; simp only [Finset.mem_filter] at ht; exact hcond ⟨ht.2.1, ht.2.2.1⟩
          rw [hzero]
          by_cases hj_le : j + d ≤ M
          · have hnot4 : ¬ 4 ^ (s + 1) < 3 ^ (j + d) := fun h => hcond ⟨h, hj_le⟩
            rcases r with _ | r'
            · dsimp [ballotDPCount]
              have hne : (j : ℤ) + (d : ℤ) ≠ (M : ℤ) := fun heq => by
                have heqn : j + d = M := by omega
                rw [show s + (0 + 1) = s + 1 by omega] at hsr
                exact hnot4 (heqn ▸ hsr)
              simp [hne]
            · dsimp [ballotDPCount]
              have hnotm : ¬ ballotMinJ (s + 1) ((j : ℤ) + (d : ℤ)) := fun ⟨_, hm⟩ => by
                rcases hm with hs0 | hlt
                · omega
                · have htn : ((j : ℤ) + (d : ℤ)).toNat = j + d := by omega
                  rw [htn] at hlt; exact hnot4 hlt
              simp [hnotm]
          · exact (ballotDPCount_eq_zero_of_lt r (s + 1) ((j : ℤ) + d) (by omega)).symm
      have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
      simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
      dsimp only [B00, B10, B11]
      rw [h0, h1, h2]
      ring

/-- **Unimodal Right-of-Mode Propagation:** log-concavity propagates `f (k + 1) ≤ f k`
throughout the entire right tail whenever `0 < f k` and `f (k + 1) ≤ f k` at `k`. -/
theorem logConcaveInterval_right_tail_antitone {f : ℤ → ℕ} (hf : IsLogConcaveInterval f)
    {k : ℤ} (hk_pos : 0 < f k) (hdec : f (k + 1) ≤ f k) :
    ∀ t : ℕ, f (k + (t : ℤ) + 1) ≤ f (k + (t : ℤ)) := by
  intro t
  induction t with
  | zero => simpa using hdec
  | succ t ih =>
      have hlc := hf.1 (k + (t : ℤ) + 1)
      have hstep : f (k + (t : ℤ)) * f (k + (t : ℤ) + 2) ≤ f (k + (t : ℤ) + 1) ^ 2 := by
        simpa [show k + (t : ℤ) + 1 - 1 = k + (t : ℤ) by omega,
          show k + (t : ℤ) + 1 + 1 = k + (t : ℤ) + 2 by omega] using hlc
      rw [show k + ((t + 1 : ℕ) : ℤ) + 1 = k + (t : ℤ) + 2 by omega,
        show k + ((t + 1 : ℕ) : ℤ) = k + (t : ℤ) + 1 by omega]
      by_cases hz : f (k + (t : ℤ) + 1) = 0
      · by_cases hp2 : 0 < f (k + (t : ℤ) + 2)
        · exfalso
          have hmid := hf.2 k (k + (t : ℤ) + 1) (k + (t : ℤ) + 2) (by omega) (by omega) hk_pos hp2
          omega
        · omega
      · have hkt_pos : 0 < f (k + ↑t) := by omega
        exact Nat.le_of_mul_le_mul_left (hstep.trans (by
          rw [sq]; exact Nat.mul_le_mul_right _ ih)) hkt_pos

/-- **Unconditional Unimodal Right-of-Mode `p₁` Floor:**
Combines `#586`'s `evenStepBallot_completion_double_count` with `ballotDPCount` monotonicity
to bound `2 * D(r, s+1, j+1) / (D(r, s+1, j) + 2*D(r, s+1, j+1) + D(r, s+1, j+2))` from below
by `2 / (3 + (2*r - m) / (m + 1))` whenever `D(r, s+1, j+2) ≤ D(r, s+1, j+1)` and `D(r, s+1, j+1) > 0`. -/
theorem unimodal_right_of_mode_p1_floor {M r s j : ℕ}
    (hsr : 4 ^ (s + 1 + r) < 3 ^ M)
    (hj1_le : j + 1 ≤ M) (hrem_le : M - j ≤ 2 * r)
    (hsj0 : 4 ^ (s + 1) < 3 ^ j)
    (hright : ballotDPCount M r (s + 1) (j + 2) ≤ ballotDPCount M r (s + 1) (j + 1))
    (hpos : 0 < ballotDPCount M r (s + 1) (j + 1)) :
    let d0 := (ballotDPCount M r (s + 1) j : ℝ)
    let d1 := (ballotDPCount M r (s + 1) (j + 1) : ℝ)
    let d2 := (ballotDPCount M r (s + 1) (j + 2) : ℝ)
    let m : ℝ := ((M - (j + 1) : ℕ) : ℝ)
    2 / (3 + ((2 * r : ℝ) - m) / (m + 1)) ≤ (2 * d1) / (d0 + 2 * d1 + d2) := by
  dsimp only
  set m_nat := M - (j + 1)
  have hm0 : M - j = m_nat + 1 := by omega
  have hdc := (evenStepBallot_completion_double_count (r := r) (m := m_nat + 1) (s := s + 1) (j := j)
    (by omega) (by omega)).1
  have hd0_eq : ballotDPCount M r (s + 1) j = (ballotCompletions r (M - j) (s + 1) j).card :=
    ballotDPCount_eq_ballotCompletions_card r (s + 1) j hsr (by omega) (Or.inr hsj0)
  have hsj1 : 4 ^ (s + 1) < 3 ^ (j + 1) :=
    hsj0.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hd1_eq : ballotDPCount M r (s + 1) (j + 1) = (ballotCompletions r m_nat (s + 1) (j + 1)).card :=
    ballotDPCount_eq_ballotCompletions_card r (s + 1) (j + 1) hsr hj1_le (Or.inr hsj1)
  have hm_sub : M - j - 1 = m_nat := by omega
  have hm_rem : 2 * r - (M - j) + 1 = 2 * r - m_nat := by omega
  rw [← hm0, hm_sub, hm_rem, ← hd0_eq, ← hd1_eq] at hdc
  have hd0_le_nat : (m_nat + 1) * ballotDPCount M r (s + 1) j ≤
      (2 * r - m_nat) * ballotDPCount M r (s + 1) (j + 1) := by
    rw [← hm0]; exact hdc
  have hd0_le_r : ((m_nat + 1 : ℕ) : ℝ) * (ballotDPCount M r (s + 1) j : ℝ) ≤
      ((2 * r - m_nat : ℕ) : ℝ) * (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by
    exact_mod_cast hd0_le_nat
  have hm1_pos : (0 : ℝ) < (m_nat : ℝ) + 1 := by positivity
  have hd1_pos : (0 : ℝ) < (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by exact_mod_cast hpos
  have hd0_nn : (0 : ℝ) ≤ (ballotDPCount M r (s + 1) j : ℝ) := Nat.cast_nonneg _
  have hd2_nn : (0 : ℝ) ≤ (ballotDPCount M r (s + 1) (j + 2) : ℝ) := Nat.cast_nonneg _
  have hright_r : (ballotDPCount M r (s + 1) (j + 2) : ℝ) ≤ (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by
    exact_mod_cast hright
  have hm_le_2r : m_nat ≤ 2 * r := by omega
  have h2rm_cast : ((2 * r - m_nat : ℕ) : ℝ) = (2 * r : ℝ) - (m_nat : ℝ) := by
    rw [Nat.cast_sub hm_le_2r]; push_cast; rfl
  have hm1_cast : ((m_nat + 1 : ℕ) : ℝ) = (m_nat : ℝ) + 1 := by push_cast; rfl
  rw [h2rm_cast, hm1_cast] at hd0_le_r
  have hsum_le : (ballotDPCount M r (s + 1) j : ℝ) + 2 * (ballotDPCount M r (s + 1) (j + 1) : ℝ) +
      (ballotDPCount M r (s + 1) (j + 2) : ℝ) ≤
      (3 + ((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1)) * (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by
    have hd0_div : (ballotDPCount M r (s + 1) j : ℝ) ≤
        (((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1)) * (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm1_pos]
      linarith
    linarith
  have hden_pos : (0 : ℝ) < (ballotDPCount M r (s + 1) j : ℝ) +
      2 * (ballotDPCount M r (s + 1) (j + 1) : ℝ) + (ballotDPCount M r (s + 1) (j + 2) : ℝ) := by
    linarith
  have h3_pos : (0 : ℝ) < 3 + ((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1) := by
    have hrm_nn : 0 ≤ ((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1) := by
      have : (m_nat : ℝ) ≤ 2 * r := by exact_mod_cast hm_le_2r
      exact div_nonneg (by linarith) hm1_pos.le
    linarith
  rw [div_le_div_iff₀ h3_pos hden_pos]
  nlinarith

end

end CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase

-- APAF Bioinformatics | FareyLiftingQuietSlabAndLogConcavityBase.lean | Approved | 2026-12-18
