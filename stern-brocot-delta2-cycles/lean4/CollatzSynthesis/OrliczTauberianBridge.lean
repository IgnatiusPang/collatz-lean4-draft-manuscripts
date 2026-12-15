/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.PreExhaustionOrliczBridge


namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis

noncomputable section

/-! ## 1. Monotone Lower Envelope & `collatzMin` Orbit Dominance -/

/-- Integer-valued monotone lower envelope `inf_{k ≥ n} ⌊max 0 (f k)⌋₊` cast to `ℝ`. -/
def monoNatEnvelope (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.cast (sInf {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b})

/-- Dyadic shell `[2^k, 2^(k+1))` filtered by predicate `P`. -/
def dyadicShellPred (P : ℕ → Prop) [DecidablePred P] (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P

/-- Dyadic shell density `|(dyadicShellPred P k)| / 2^k`. -/
def dyadicShellDensityPred (P : ℕ → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  ((dyadicShellPred P k).card : ℝ) / (2 : ℝ) ^ k

lemma t22Uncond_monoNatEnvelope_props (f : ℕ → ℝ) :
    Monotone (monoNatEnvelope f) ∧
      (∀ n : ℕ, 1 ≤ n → ¬ ((collatzMin n : ℝ) < f n) →
        ¬ ((collatzMin n : ℝ) < monoNatEnvelope f n)) ∧
      (Filter.Tendsto f Filter.atTop Filter.atTop →
        Filter.Tendsto (monoNatEnvelope f) Filter.atTop Filter.atTop) := by
  let S : ℕ → Set ℕ := fun n => {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b}
  have hne : ∀ n : ℕ, (S n).Nonempty := fun n => ⟨Nat.floor (max 0 (f n)), n, le_rfl, rfl⟩
  have hmono : Monotone (monoNatEnvelope f) := by
    intro n₁ n₂ hn
    unfold monoNatEnvelope
    obtain ⟨k, hk, hfk⟩ : sInf (S n₂) ∈ S n₂ := Nat.sInf_mem (hne n₂)
    have hmem1 : sInf (S n₂) ∈ S n₁ := ⟨k, le_trans hn hk, hfk⟩
    exact_mod_cast Nat.sInf_le hmem1
  have hsub : ∀ n : ℕ, 1 ≤ n → ¬ ((collatzMin n : ℝ) < f n) →
      ¬ ((collatzMin n : ℝ) < monoNatEnvelope f n) := by
    intro n hn1 hfn
    have hfn_le : f n ≤ (collatzMin n : ℝ) := not_lt.mp hfn
    rw [not_lt]
    unfold monoNatEnvelope
    have hle_self : sInf (S n) ≤ Nat.floor (max 0 (f n)) := Nat.sInf_le ⟨n, le_rfl, rfl⟩
    have hle_R : ((sInf (S n) : ℕ) : ℝ) ≤ (Nat.floor (max 0 (f n)) : ℝ) := by exact_mod_cast hle_self
    have hfl_le : (Nat.floor (max 0 (f n)) : ℝ) ≤ max 0 (f n) :=
      Nat.floor_le (le_max_left 0 (f n))
    have hmin_ge1 : (1 : ℝ) ≤ (collatzMin n : ℝ) := by
      obtain ⟨k, hk⟩ := collatzMin_attained n
      have h1 : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn1
      rw [hk] at h1; exact_mod_cast h1
    rcases le_or_gt (f n) 0 with hneg | hpos_f
    · have hm0 : max 0 (f n) = 0 := max_eq_left hneg
      linarith
    · have hm_f : max 0 (f n) = f n := max_eq_right hpos_f.le
      linarith
  refine ⟨hmono, hsub, fun hf => ?_⟩
  rw [Filter.tendsto_atTop_atTop] at hf ⊢
  intro B
  obtain ⟨N₀, hN₀⟩ := hf (max B 0 + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  unfold monoNatEnvelope
  obtain ⟨k, hk_ge, hfk_eq⟩ : sInf (S n) ∈ S n := Nat.sInf_mem (hne n)
  rw [← hfk_eq]
  have hfk_ge : max B 0 + 1 ≤ f k := hN₀ k (le_trans hn hk_ge)
  have hmax_ge : max B 0 + 1 ≤ max 0 (f k) := le_trans hfk_ge (le_max_right 0 (f k))
  have hlt_succ : max 0 (f k) < (Nat.floor (max 0 (f k)) : ℝ) + 1 :=
    Nat.lt_floor_add_one (max 0 (f k))
  have hB_le : B ≤ max B 0 := le_max_left B 0
  linarith

private lemma t22Uncond_collatzMin_iterSyracuse_le (s x : ℕ) (hx_odd : x % 2 = 1) :
    collatzMin x ≤ collatzMin (iterSyracuse s x) := by
  obtain ⟨k₀, hk₀⟩ := iterSyracuse_embeds s x hx_odd
  obtain ⟨k₁, hk₁⟩ := collatzMin_attained (iterSyracuse s x)
  have hcomb : iterCollatz (k₀ + k₁) x = collatzMin (iterSyracuse s x) := by
    rw [iterCollatz_add, hk₀, hk₁]
  rw [← hcomb]
  exact collatzMin_le_iter (k₀ + k₁) x

lemma t22Uncond_collatzMin_two_pow_mul_le (a u : ℕ) :
    collatzMin (2 ^ a * u) ≤ collatzMin u := by
  have hit : iterCollatz a (2 ^ a * u) = u := by
    induction a with
    | zero => simp [iterCollatz]
    | succ a ih =>
      have hstep : collatzStep (2 ^ (a + 1) * u) = 2 ^ a * u := by
        rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc]
        unfold collatzStep; split_ifs with h <;> omega
      simp only [iterCollatz, hstep]
      exact ih
  obtain ⟨k₁, hk₁⟩ := collatzMin_attained u
  have hcomb : iterCollatz (a + k₁) (2 ^ a * u) = collatzMin u := by
    rw [iterCollatz_add, hit, hk₁]
  rw [← hcomb]
  exact collatzMin_le_iter (a + k₁) (2 ^ a * u)

/-! ## 2. Green Pushforward Identity & Zero-Loss Odd-Shell UI Tauberian Bound -/

private lemma t22Uncond_green_pushforward (P : ℕ → Prop) [DecidablePred P]
    (K N : ℕ) (A W : Finset ℕ) (hN : 1 ≤ N) (hW : W.Nonempty) :
    ∑ y ∈ (Finset.Icc 1 N).filter P, syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) =
      (∑ s ∈ W, ((A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧
        P (iterSyracuse s x))).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
  have hLN_pos : (0 : ℝ) < (harmonic N : ℝ) := by exact_mod_cast harmonic_pos_of_pos hN
  have hW_ne : W.card ≠ 0 := Nat.pos_iff_ne_zero.mp hW.card_pos
  have hterm : ∀ y ∈ (Finset.Icc 1 N).filter P,
      syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) =
        (syrGreenCount A W y : ℝ) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hy_ne : y ≠ 0 := by omega
    unfold syrGreenRN
    simp only [hy_ne, hW_ne, or_self, ↓reduceIte]
    have hyR : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy_ne
    have hLN_ne : (harmonic N : ℝ) ≠ 0 := hLN_pos.ne'
    have hW_R : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_ne
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hnat_swap :
      ∑ y ∈ (Finset.Icc 1 N).filter P, syrGreenCount A W y =
        ∑ s ∈ W, (A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧
          P (iterSyracuse s x))).card := by
    unfold syrGreenCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 1 N).filter P) : Set ℕ)
        (fun y => A.filter (fun x => iterSyracuse s x = y)) := by
      intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2; exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hbi :
        ((Finset.Icc 1 N).filter P).biUnion (fun y => A.filter (fun x => iterSyracuse s x = y)) =
          A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧ P (iterSyracuse s x)) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨hyI, hyP⟩, hxA, hxy⟩ => ⟨hxA, hxy ▸ hyI, hxy ▸ hyP⟩,
        fun ⟨hxA, hxI, hxP⟩ => ⟨iterSyracuse s x, ⟨hxI, hxP⟩, hxA, rfl⟩⟩
    rw [← hbi, Finset.card_biUnion hdisj]
  exact_mod_cast hnat_swap

private lemma t22Uncond_sum_inv_filter_eq_logWeight (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ∑ y ∈ (Finset.Icc 1 N).filter P, (1 : ℝ) / (y : ℝ) = (logWeight P N : ℝ) := by
  rw [Finset.sum_filter]
  unfold logWeight
  rw [Rat.cast_sum]
  refine Finset.sum_nbij' (fun y => y - 1) (fun i => i + 1)
    (fun y hy => by rw [Finset.mem_Icc] at hy; exact Finset.mem_range.mpr (by omega))
    (fun i hi => by rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun y hy => by rw [Finset.mem_Icc] at hy; omega)
    (fun i _ => by omega)
    (fun y hy => by
      rw [Finset.mem_Icc] at hy
      rw [show y - 1 + 1 = y by omega]
      by_cases hp : P y <;> simp [hp, one_div])

lemma t22Uncond_odd_shell_tauberian_bound (g : ℕ → ℝ) (hg : Monotone g)
    (K : ℕ) (hK : 1 ≤ K) (M : ℝ) (hM : 0 < M) :
    let P_g : ℕ → Prop := fun n => ¬ ((collatzMin n : ℝ) < g n)
    let N := 2 ^ (K + 1) - 1
    let A := preExhaustionGoodSeeds K
    let W := preExhaustionWindow K
    (((oddDyadicShell (K + 1)).filter P_g).card : ℝ) / (2 : ℝ) ^ K ≤
      M * ((logWeight P_g N : ℝ) / (harmonic N : ℝ)) + syrGreenUITail K N A W M +
        (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K) := by
  intro P_g N A W
  obtain ⟨hW, hsub, hnoninc⟩ := preExhaustion_goodSeeds_invariants K hK
  have hN_ge1 : 1 ≤ N := by
    have h1 : 2 ^ 2 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    dsimp [N]; omega
  have hLN_pos : (0 : ℝ) < (harmonic N : ℝ) := by exact_mod_cast harmonic_pos_of_pos hN_ge1
  have hpart_odd :
      ((oddDyadicShell (K + 1)).filter P_g).card ≤
        (A.filter P_g).card + (oddDyadicShell (K + 1) \ A).card := by
    have hinc : (oddDyadicShell (K + 1)).filter P_g ⊆
        A.filter P_g ∪ (oddDyadicShell (K + 1) \ A) := fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      by_cases hxA : x ∈ A <;> [exact Or.inl ⟨hxA, hx.2⟩; exact Or.inr ⟨hx.1, hxA⟩]
    exact (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
  have hpart_R :
      (((oddDyadicShell (K + 1)).filter P_g).card : ℝ) / (2 : ℝ) ^ K ≤
        ((A.filter P_g).card : ℝ) / (2 : ℝ) ^ K +
          (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hpart_odd) (by positivity)
  have hA_push :
      ((A.filter P_g).card : ℝ) / (2 : ℝ) ^ K ≤
        ∑ y ∈ (Finset.Icc 1 N).filter P_g, syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) := by
    rw [t22Uncond_green_pushforward P_g K N A W hN_ge1 hW]
    have hs_le : ∀ s ∈ W, (A.filter P_g).card ≤
        (A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧ P_g (iterSyracuse s x))).card := by
      intro s hs
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter] at hx ⊢
      have hx_odd : x ∈ oddDyadicShell (K + 1) := hsub hx.1
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hx_odd
      have hxs : iterSyracuse s x ≤ x := hnoninc x hx.1 s hs
      have hy_odd : iterSyracuse s x % 2 = 1 := iterSyracuse_odd s x hx_odd.2
      have hstep_Icc : iterSyracuse s x ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨by omega, by dsimp [N]; omega⟩
      have hP_y : P_g (iterSyracuse s x) := by
        dsimp [P_g] at hx ⊢
        rw [not_lt] at hx ⊢
        have hgx : g (iterSyracuse s x) ≤ g x := hg hxs
        have hmin_le : (collatzMin x : ℝ) ≤ (collatzMin (iterSyracuse s x) : ℝ) := by
          exact_mod_cast t22Uncond_collatzMin_iterSyracuse_le s x hx_odd.2
        linarith [hx.2]
      exact ⟨hx.1, hstep_Icc, hP_y⟩
    have hsum_le : ((W.card : ℝ) * ((A.filter P_g).card : ℝ)) ≤
        ∑ s ∈ W, ((A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧
          P_g (iterSyracuse s x))).card : ℝ) := by
      calc (W.card : ℝ) * ((A.filter P_g).card : ℝ)
          = ∑ _s ∈ W, ((A.filter P_g).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ W, ((A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧
              P_g (iterSyracuse s x))).card : ℝ) :=
            Finset.sum_le_sum fun s hs => by exact_mod_cast hs_le s hs
    have hW_ne : (W.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW.card_pos).ne'
    calc ((A.filter P_g).card : ℝ) / (2 : ℝ) ^ K
        = ((W.card : ℝ) * ((A.filter P_g).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) := by
            field_simp [hW_ne]
      _ ≤ (∑ s ∈ W, ((A.filter (fun x => iterSyracuse s x ∈ Finset.Icc 1 N ∧
              P_g (iterSyracuse s x))).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
  set S_E := (Finset.Icc 1 N).filter P_g
  set S_lo := S_E.filter (fun y => syrGreenRN K N A W y ≤ M)
  set S_hi := S_E.filter (fun y => M < syrGreenRN K N A W y)
  have hsplit : S_E = S_lo ∪ S_hi := by
    ext y; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy
      by_cases h : syrGreenRN K N A W y ≤ M
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, lt_of_not_ge h⟩
    · intro h; exact h.elim And.left And.left
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro y h1 h2
    rw [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  have hlo_bound :
      ∑ y ∈ S_lo, syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) ≤
        M * ((logWeight P_g N : ℝ) / (harmonic N : ℝ)) := by
    have h1 : ∑ y ∈ S_lo, syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) ≤
        ∑ y ∈ S_lo, M / ((y : ℝ) * (harmonic N : ℝ)) :=
      Finset.sum_le_sum fun y hy => by
        rw [Finset.mem_filter] at hy
        have hy_pos : (0 : ℝ) < (y : ℝ) :=
          Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hy.1).1).1
        exact div_le_div_of_nonneg_right hy.2 (mul_pos hy_pos hLN_pos).le
    have h2 : ∑ y ∈ S_lo, M / ((y : ℝ) * (harmonic N : ℝ)) ≤
        ∑ y ∈ S_E, M / ((y : ℝ) * (harmonic N : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ => by
        have hy_pos : (0 : ℝ) < (y : ℝ) :=
          Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
        exact div_nonneg hM.le (mul_pos hy_pos hLN_pos).le
    have h3 : ∑ y ∈ S_E, M / ((y : ℝ) * (harmonic N : ℝ)) =
        M * ((logWeight P_g N : ℝ) / (harmonic N : ℝ)) := by
      have hterm : ∀ y ∈ S_E, M / ((y : ℝ) * (harmonic N : ℝ)) =
          (M / (harmonic N : ℝ)) * ((1 : ℝ) / (y : ℝ)) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        t22Uncond_sum_inv_filter_eq_logWeight P_g N]
      ring
    exact h1.trans (h2.trans_eq h3)
  have hhi_bound :
      ∑ y ∈ S_hi, syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) ≤ syrGreenUITail K N A W M := by
    unfold syrGreenUITail
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy => by rw [Finset.mem_filter] at hy ⊢; exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩)
      (fun y hy _ => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hy
        exact div_nonneg (syrGreenRN_nonneg K N A W y)
          (mul_pos (Nat.cast_pos.mpr hy.1.1) hLN_pos).le)
  have hsum_split :
      ∑ y ∈ S_E, syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)) ≤
        M * ((logWeight P_g N : ℝ) / (harmonic N : ℝ)) + syrGreenUITail K N A W M := by
    rw [hsplit, Finset.sum_union hdisj]; exact add_le_add hlo_bound hhi_bound
  linarith [hpart_R, hA_push, hsum_split]

/-! ## 3. `val2` / `oddPart` Coset Lift & Dyadic-Shell-to-Natural-Density Upgrade -/

private lemma t22Uncond_dyadic_icos_cover (K : ℕ) :
    Finset.Ico 1 (2 ^ K) = (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]
    have : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
    omega

private lemma t22Uncond_natCount_eq_card_ico (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    natCount P N = ((Finset.Ico 1 (N + 1)).filter P).card := by
  unfold natCount
  rw [Finset.card_filter]
  refine Finset.sum_nbij' (fun i => i + 1) (fun n => n - 1)
    (fun i hi => by rw [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun n hn => by rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega))
    (fun i _ => by omega)
    (fun n hn => by rw [Finset.mem_Ico] at hn; omega)
    (fun i _ => rfl)

lemma t22Uncond_dyadic_decay_implies_natDensityZero (P : ℕ → Prop) [DecidablePred P]
    (hdecay : Filter.Tendsto (dyadicShellDensityPred P) Filter.atTop (nhds 0)) :
    HasNatDensityZero P := by
  rw [HasNatDensityZero, Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hdecay
  obtain ⟨k₀, hk₀⟩ := hdecay (ε / 4) (by linarith)
  have hdecay_le : ∀ k, k₀ ≤ k → dyadicShellDensityPred P k ≤ ε / 4 := fun k hk => by
    have hdist := hk₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold dyadicShellDensityPred; positivity)] at hdist
    exact hdist.le
  have hsum_two_pow : ∀ m : ℕ, (∑ k ∈ Finset.range m, (2 : ℝ) ^ k) = (2 : ℝ) ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 : ℝ) ^ (k₀ + 1) / ε)
  refine ⟨max (2 ^ k₀) (N₁ + 1), fun N hN => ?_⟩
  have hN_ge_pow : 2 ^ k₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt_N1 : N₁ < N := lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_trans (le_max_right _ _) hN)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN_ge_pow
  let K := Nat.log 2 N
  have hK_ge : k₀ ≤ K := (Nat.le_log_iff_pow_le (by decide) hN_pos.ne').mpr hN_ge_pow
  have hN_lt_pow : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hpow_le_N : 2 ^ K ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hcount : natCount P N ≤ ∑ k ∈ Finset.range (K + 1), (dyadicShellPred P k).card := by
    rw [t22Uncond_natCount_eq_card_ico]
    have hsub : (Finset.Ico 1 (N + 1)).filter P ⊆ (Finset.range (K + 1)).biUnion (dyadicShellPred P) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      have hmem : n ∈ Finset.Ico 1 (2 ^ (K + 1)) := Finset.mem_Ico.mpr ⟨hn.1.1, by omega⟩
      rw [t22Uncond_dyadic_icos_cover, Finset.mem_biUnion] at hmem
      rcases hmem with ⟨k, hk, hnk⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hnk, hn.2⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hk₀_le_K1 : k₀ ≤ K + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range (K + 1), ((dyadicShellPred P k).card : ℝ) =
      (∑ k ∈ Finset.range k₀, ((dyadicShellPred P k).card : ℝ)) +
        (∑ k ∈ Finset.Ico k₀ (K + 1), ((dyadicShellPred P k).card : ℝ)) :=
    (Finset.sum_range_add_sum_Ico _ hk₀_le_K1).symm
  have hhead : (∑ k ∈ Finset.range k₀, ((dyadicShellPred P k).card : ℝ)) ≤ (2 : ℝ) ^ k₀ := by
    calc (∑ k ∈ Finset.range k₀, ((dyadicShellPred P k).card : ℝ))
        ≤ ∑ k ∈ Finset.range k₀, (2 : ℝ) ^ k := Finset.sum_le_sum fun k _ => by
          have hc : (dyadicShellPred P k).card ≤ 2 ^ k :=
            (Finset.card_filter_le _ _).trans_eq (by simp [Nat.pow_succ, Nat.mul_two])
          exact_mod_cast hc
      _ = (2 : ℝ) ^ k₀ - 1 := hsum_two_pow k₀
      _ ≤ (2 : ℝ) ^ k₀ := by linarith
  have htail : (∑ k ∈ Finset.Ico k₀ (K + 1), ((dyadicShellPred P k).card : ℝ)) ≤
      (ε / 4) * (2 : ℝ) ^ (K + 1) := by
    calc (∑ k ∈ Finset.Ico k₀ (K + 1), ((dyadicShellPred P k).card : ℝ))
        ≤ ∑ k ∈ Finset.Ico k₀ (K + 1), (ε / 4) * (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk =>
            (div_le_iff₀ (by positivity)).mp (hdecay_le k (Finset.mem_Ico.mp hk).1)
      _ ≤ ∑ k ∈ Finset.range (K + 1), (ε / 4) * (2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            (fun _ _ _ => by positivity)
      _ = (ε / 4) * ((2 : ℝ) ^ (K + 1) - 1) := by rw [← Finset.mul_sum, hsum_two_pow]
      _ ≤ (ε / 4) * (2 : ℝ) ^ (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hpow_le_NR : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast hpow_le_N
  have hhead_div : (2 : ℝ) ^ k₀ / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_posR]
    have h1 : (2 : ℝ) ^ (k₀ + 1) < (N₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₁
    have h2 : (N₁ : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_N1
    rw [pow_succ] at h1; nlinarith
  have htail_div : ((ε / 4) * (2 : ℝ) ^ (K + 1)) / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hN_posR, pow_succ]; nlinarith
  have htot : (natCount P N : ℝ) / (N : ℝ) < ε := by
    have hcR : (natCount P N : ℝ) ≤ (2 : ℝ) ^ k₀ + (ε / 4) * (2 : ℝ) ^ (K + 1) := by
      have hc1 : (natCount P N : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), ((dyadicShellPred P k).card : ℝ) :=
        by exact_mod_cast hcount
      linarith
    calc (natCount P N : ℝ) / (N : ℝ)
        ≤ ((2 : ℝ) ^ k₀ + (ε / 4) * (2 : ℝ) ^ (K + 1)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcR hN_posR.le
      _ = (2 : ℝ) ^ k₀ / (N : ℝ) + ((ε / 4) * (2 : ℝ) ^ (K + 1)) / (N : ℝ) := add_div _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_div htail_div
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact htot

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | OrliczTauberianBridge.lean | Approved | 2026-12-07 -/
