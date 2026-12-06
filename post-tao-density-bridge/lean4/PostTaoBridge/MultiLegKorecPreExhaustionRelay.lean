/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyracusePreExhaustionCoalescence

/-!
# Campaign 8 (`Pair #1`, Rung 1): Fourier-Free `2`-Adic Injectivity & Multi-Leg Coalescence Relay

Formalises the four unconditional universal theorems underlying Rung 1 (`Pair #1`), proving
pre-exhaustion $L^2$ anti-clumping on `ZMod (3^t)` via `2`-adic valuation peeling and
archimedean box pigeonhole (bypassing `DE-0024` Fourier operator-norm obstructions completely):

1. **`syracuseTupleC_injective_of_length_and_sum_eq`:**
   Via `2`-adic valuation peeling (`v₀ = v₂(C(ks) - 3^(t-1))`), `syracuseTupleC` is injective over `ℕ`
   on positive halving tuples of equal length and equal total halving count.
2. **`syracuseTupleC_prefix_drift_archimedean_bound`:**
   Whenever prefix halving sums obey `(ks.take j).sum ≤ 2 * j + B` (`∀ j < ks.length`), the
   Syracuse numerator obeys the exact archimedean height cap
   `syracuseTupleC ks + 3 ^ ks.length * 2 ^ B ≤ 4 ^ ks.length * 2 ^ B` (and `< 4 ^ ks.length * 2 ^ B`).
3. **`mod_three_pow_collision_pairs_pigeonhole_bound`:**
   On any finite slice `G` of equal-length, equal-sum positive halving words bounded by
   `syracuseTupleC ks < M * 3^t`, the number of colliding pairs `C(u) ≡ C(v) [MOD 3^t]` is at
   most `G.card * (2 * M - 1)`.
4. **`pre_exhaustion_slice_coalescence_contraction_bridge`:**
   Chains Declarations `1–3` with `same_k_collision_implies_three_pow_div_and_unique_partner` and
   `combinatorial_cauchy_schwarz_collision_exceptional_bound` from
   `PostTaoBridge.SyracusePreExhaustionCoalescence` to bound pre-exhaustion exceptional slices across
   multi-leg relays without Fourier analysis.
-/

namespace PostTaoBridge.MultiLegKorecPreExhaustionRelay

open scoped BigOperators Classical
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence

/-! ## 1. `2`-Adic Valuation Peeling Injectivity of `syracuseTupleC` Over `ℕ` -/

private lemma syracuseTupleC_cons_odd (k : ℕ) (tl : List ℕ) (hk : 1 ≤ k) :
    syracuseTupleC (k :: tl) % 2 = 1 := by
  rw [syracuseTupleC]
  have hpow3 : 3 ^ tl.length % 2 = 1 := by
    induction tl.length with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have hpow2 : 2 ^ k % 2 = 0 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk_eq, pow_succ]
    omega
  have hk_mul : (2 ^ k * syracuseTupleC tl) % 2 = 0 := by
    rw [Nat.mul_mod, hpow2, Nat.zero_mul]
  rw [Nat.add_mod, hpow3, hk_mul]

private lemma two_pow_mul_odd_eq_cancel_pair :
    ∀ {a b u v : ℕ}, u % 2 = 1 → v % 2 = 1 → 2 ^ a * u = 2 ^ b * v → a = b ∧ u = v
  | 0, 0, u, v, _, _, heq => ⟨rfl, by simpa using heq⟩
  | 0, b + 1, u, v, hu, _, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ'] at heq
    have hdvd : 2 ∣ u := ⟨2 ^ b * v, by rw [heq]; ring⟩
    omega
  | a + 1, 0, u, v, _, hv, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ'] at heq
    have hdvd : 2 ∣ v := ⟨2 ^ a * u, by rw [← heq]; ring⟩
    omega
  | a + 1, b + 1, u, v, hu, hv, heq => by
    have heq' : 2 ^ a * u = 2 ^ b * v := by
      have hmul : 2 * (2 ^ a * u) = 2 * (2 ^ b * v) := by
        simpa [pow_succ', mul_assoc] using heq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    obtain ⟨hab, huv⟩ := two_pow_mul_odd_eq_cancel_pair hu hv heq'
    exact ⟨congrArg Nat.succ hab, huv⟩

/-- **Principal Declaration 1 (`syracuseTupleC_injective_of_length_and_sum_eq`):**
`syracuseTupleC` is injective over `ℕ` on positive halving tuples of equal length and equal
total halving sum. -/
theorem syracuseTupleC_injective_of_length_and_sum_eq :
    ∀ (u v : List ℕ),
      (∀ c ∈ u, 1 ≤ c) → (∀ c ∈ v, 1 ≤ c) →
      u.length = v.length → u.sum = v.sum →
      syracuseTupleC u = syracuseTupleC v → u = v
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | a :: u_tl, b :: v_tl, hu, hv, hlen, hsum, heq => by
    cases u_tl with
    | nil =>
      cases v_tl with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [hsum]
      | cons _ _ => simp at hlen
    | cons a₂ tl₁ =>
      cases v_tl with
      | nil => simp at hlen
      | cons b₂ tl₂ =>
        have hlen_tl : (a₂ :: tl₁).length = (b₂ :: tl₂).length := by
          simpa using hlen
        have ha₂ : 1 ≤ a₂ := hu a₂ (by simp)
        have hb₂ : 1 ≤ b₂ := hv b₂ (by simp)
        have hodd_u : syracuseTupleC (a₂ :: tl₁) % 2 = 1 :=
          syracuseTupleC_cons_odd a₂ tl₁ ha₂
        have hodd_v : syracuseTupleC (b₂ :: tl₂) % 2 = 1 :=
          syracuseTupleC_cons_odd b₂ tl₂ hb₂
        have heq_mul :
            2 ^ a * syracuseTupleC (a₂ :: tl₁) = 2 ^ b * syracuseTupleC (b₂ :: tl₂) := by
          have h1 := heq
          rw [syracuseTupleC, syracuseTupleC, hlen_tl] at h1
          exact Nat.add_left_cancel h1
        obtain ⟨hab, hC_tl⟩ := two_pow_mul_odd_eq_cancel_pair hodd_u hodd_v heq_mul
        have hsum_tl : (a₂ :: tl₁).sum = (b₂ :: tl₂).sum := by
          have hadd : a + (a₂ :: tl₁).sum = b + (b₂ :: tl₂).sum := by
            simpa [List.sum_cons] using hsum
          rw [hab] at hadd
          exact Nat.add_left_cancel hadd
        have hu_tl : ∀ c ∈ (a₂ :: tl₁), 1 ≤ c := fun c hc => hu c (List.mem_cons_of_mem a hc)
        have hv_tl : ∀ c ∈ (b₂ :: tl₂), 1 ≤ c := fun c hc => hv c (List.mem_cons_of_mem b hc)
        have htl_eq :=
          syracuseTupleC_injective_of_length_and_sum_eq
            (a₂ :: tl₁) (b₂ :: tl₂) hu_tl hv_tl hlen_tl hsum_tl hC_tl
        rw [hab, htl_eq]

/-! ## 2. Prefix-Drift Archimedean Box Bound on `syracuseTupleC` -/

/-- **Principal Declaration 2 (`syracuseTupleC_prefix_drift_archimedean_bound`):**
Whenever every prefix sum satisfies `(ks.take j).sum ≤ 2 * j + B` (`∀ j < ks.length`), the
Syracuse numerator obeys `syracuseTupleC ks + 3 ^ ks.length * 2 ^ B ≤ 4 ^ ks.length * 2 ^ B`
and `syracuseTupleC ks < 4 ^ ks.length * 2 ^ B`. -/
theorem syracuseTupleC_prefix_drift_archimedean_bound (ks : List ℕ) (B : ℕ)
    (hdrift : ∀ j < ks.length, (ks.take j).sum ≤ 2 * j + B) :
    syracuseTupleC ks + 3 ^ ks.length * 2 ^ B ≤ 4 ^ ks.length * 2 ^ B ∧
      syracuseTupleC ks < 4 ^ ks.length * 2 ^ B := by
  have hmain : syracuseTupleC ks + 3 ^ ks.length * 2 ^ B ≤ 4 ^ ks.length * 2 ^ B := by
    induction ks using List.reverseRecOn with
    | nil => simp [syracuseTupleC]
    | append_singleton u k ih =>
      have hu_drift : ∀ j < u.length, (u.take j).sum ≤ 2 * j + B := by
        intro j hj
        have htake : (u ++ [k]).take j = u.take j :=
          List.take_append_of_le_length (Nat.le_of_lt hj)
        have hmem := hdrift j (by rw [List.length_append]; omega)
        rwa [htake] at hmem
      have hih := ih hu_drift
      have hu_last : u.sum ≤ 2 * u.length + B := by
        have htake : (u ++ [k]).take u.length = u := by
          simp
        have hmem := hdrift u.length (by rw [List.length_append]; simp)
        rwa [htake] at hmem
      have h2u : 2 ^ u.sum ≤ 4 ^ u.length * 2 ^ B := by
        calc
          2 ^ u.sum ≤ 2 ^ (2 * u.length + B) := Nat.pow_le_pow_right (by decide) hu_last
          _ = (2 ^ 2) ^ u.length * 2 ^ B := by rw [pow_add, pow_mul]
          _ = 4 ^ u.length * 2 ^ B := by norm_num
      have happ : syracuseTupleC (u ++ [k]) = 3 * syracuseTupleC u + 2 ^ u.sum := by
        rw [syracuseTupleC_append]
        have hsingle : syracuseTupleC [k] = 1 := by simp [syracuseTupleC]
        rw [List.length_singleton, hsingle, pow_one, mul_one]
      rw [List.length_append, List.length_singleton, happ]
      calc
        (3 * syracuseTupleC u + 2 ^ u.sum) + 3 ^ (u.length + 1) * 2 ^ B
            = 3 * (syracuseTupleC u + 3 ^ u.length * 2 ^ B) + 2 ^ u.sum := by
              rw [pow_succ']; ring
        _ ≤ 3 * (4 ^ u.length * 2 ^ B) + 4 ^ u.length * 2 ^ B :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hih) h2u
        _ = 4 ^ (u.length + 1) * 2 ^ B := by rw [pow_succ']; ring
  have hpos : 1 ≤ 3 ^ ks.length * 2 ^ B := by
    have h3 : 1 ≤ 3 ^ ks.length := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide)
    nlinarith [h3, h2]
  exact ⟨hmain, by omega⟩

/-! ## 3. Fourier-Free `mod 3^t` Pair-Collision Pigeonhole Bound -/

/-- **Principal Declaration 3 (`mod_three_pow_collision_pairs_pigeonhole_bound`):**
On any finite word family `G` of positive halving tuples of uniform length `t`, uniform sum `S`,
and bounded Syracuse numerators `syracuseTupleC ks < M * 3 ^ t` (`1 ≤ M`), the number of colliding
pairs `C(u) ≡ C(v) [MOD 3^t]` satisfies `card ≤ G.card * (2 * M - 1)`. -/
theorem mod_three_pow_collision_pairs_pigeonhole_bound
    (G : Finset (List ℕ)) (t S M : ℕ) (hM : 1 ≤ M)
    (hpos : ∀ ks ∈ G, ∀ c ∈ ks, 1 ≤ c)
    (hlen : ∀ ks ∈ G, ks.length = t)
    (hsum : ∀ ks ∈ G, ks.sum = S)
    (hlt : ∀ ks ∈ G, syracuseTupleC ks < M * 3 ^ t) :
    ((G ×ˢ G).filter (fun p => syracuseTupleC p.1 ≡ syracuseTupleC p.2 [MOD 3 ^ t])).card ≤
      G.card * (2 * M - 1) := by
  let src := (G ×ˢ G).filter (fun p => syracuseTupleC p.1 ≡ syracuseTupleC p.2 [MOD 3 ^ t])
  let K : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)
  let tgt := G ×ˢ K
  let φ : List ℕ × List ℕ → List ℕ × ℤ :=
    fun p => (p.1, ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) / (3 ^ t : ℤ))
  have h3t_pos : (0 : ℤ) < (3 ^ t : ℤ) := by positivity
  have h3t_ne : (3 ^ t : ℤ) ≠ 0 := h3t_pos.ne'
  have hmaps : ∀ p ∈ src, φ p ∈ tgt := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, src] at hp
    have hlt1 : (syracuseTupleC p.1 : ℤ) < (M : ℤ) * (3 ^ t : ℤ) := by
      exact_mod_cast hlt p.1 hp.1.1
    have hlt2 : (syracuseTupleC p.2 : ℤ) < (M : ℤ) * (3 ^ t : ℤ) := by
      exact_mod_cast hlt p.2 hp.1.2
    have hnn1 : (0 : ℤ) ≤ (syracuseTupleC p.1 : ℤ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℤ) ≤ (syracuseTupleC p.2 : ℤ) := Nat.cast_nonneg _
    have hdvd : (3 ^ t : ℤ) ∣ ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) := by
      have hZ : ((3 ^ t : ℕ) : ℤ) ∣ ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hp.2)
      simpa using hZ
    have hmul_eq :
        (((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) / (3 ^ t : ℤ)) * (3 ^ t : ℤ) =
          (syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ) :=
      Int.ediv_mul_cancel hdvd
    let kZ : ℤ := ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) / (3 ^ t : ℤ)
    have hloZ : -(M : ℤ) < kZ := by
      by_contra hnot
      have hk_le : kZ ≤ -(M : ℤ) := Int.not_lt.mp hnot
      have hmul_le : kZ * (3 ^ t : ℤ) ≤ -(M : ℤ) * (3 ^ t : ℤ) :=
        mul_le_mul_of_nonneg_right hk_le h3t_pos.le
      dsimp only [kZ] at hmul_le
      rw [hmul_eq] at hmul_le
      linarith
    have hhiZ : kZ < (M : ℤ) := by
      by_contra hnot
      have hk_ge : (M : ℤ) ≤ kZ := Int.not_lt.mp hnot
      have hmul_ge : (M : ℤ) * (3 ^ t : ℤ) ≤ kZ * (3 ^ t : ℤ) :=
        mul_le_mul_of_nonneg_right hk_ge h3t_pos.le
      dsimp only [kZ] at hmul_ge
      rw [hmul_eq] at hmul_ge
      linarith
    have hmemK : kZ ∈ K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_product.mpr ⟨hp.1.1, hmemK⟩
  have hinj : ∀ p ∈ src, ∀ q ∈ src, φ p = φ q → p = q := by
    intro p hp q hq hφ
    simp only [Finset.mem_filter, Finset.mem_product, src] at hp hq
    have hp1_eq : p.1 = q.1 := (Prod.ext_iff.mp hφ).1
    have hquot :
        ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) / (3 ^ t : ℤ) =
          ((syracuseTupleC q.2 : ℤ) - (syracuseTupleC q.1 : ℤ)) / (3 ^ t : ℤ) :=
      (Prod.ext_iff.mp hφ).2
    have hdvd_p : (3 ^ t : ℤ) ∣ ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) := by
      have hZ : ((3 ^ t : ℕ) : ℤ) ∣ ((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hp.2)
      simpa using hZ
    have hdvd_q : (3 ^ t : ℤ) ∣ ((syracuseTupleC q.2 : ℤ) - (syracuseTupleC q.1 : ℤ)) := by
      have hZ : ((3 ^ t : ℕ) : ℤ) ∣ ((syracuseTupleC q.2 : ℤ) - (syracuseTupleC q.1 : ℤ)) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hq.2)
      simpa using hZ
    have hdiff_eq :
        (syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ) =
          (syracuseTupleC q.2 : ℤ) - (syracuseTupleC q.1 : ℤ) := by
      calc
        (syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)
            = (((syracuseTupleC p.2 : ℤ) - (syracuseTupleC p.1 : ℤ)) / (3 ^ t : ℤ)) * (3 ^ t : ℤ) :=
              (Int.ediv_mul_cancel hdvd_p).symm
        _ = (((syracuseTupleC q.2 : ℤ) - (syracuseTupleC q.1 : ℤ)) / (3 ^ t : ℤ)) * (3 ^ t : ℤ) := by
              rw [hquot]
        _ = (syracuseTupleC q.2 : ℤ) - (syracuseTupleC q.1 : ℤ) := Int.ediv_mul_cancel hdvd_q
    rw [hp1_eq] at hdiff_eq
    have hC_nat : syracuseTupleC p.2 = syracuseTupleC q.2 := by
      have hC_int : (syracuseTupleC p.2 : ℤ) = (syracuseTupleC q.2 : ℤ) := by omega
      exact Int.ofNat.inj hC_int
    have hp2_eq : p.2 = q.2 :=
      syracuseTupleC_injective_of_length_and_sum_eq p.2 q.2
        (hpos p.2 hp.1.2) (hpos q.2 hq.1.2)
        ((hlen p.2 hp.1.2).trans (hlen q.2 hq.1.2).symm)
        ((hsum p.2 hp.1.2).trans (hsum q.2 hq.1.2).symm)
        hC_nat
    exact Prod.ext hp1_eq hp2_eq
  have hle_tgt : src.card ≤ tgt.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have hK_card : K.card = 2 * M - 1 := by
    dsimp only [K]
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, hK_card] at hle_tgt
  exact hle_tgt

/-! ## 4. Pre-Exhaustion Coalescence Contraction Bridge (Rung 1 Multi-Leg Interface) -/

/-- **Principal Declaration 4 (`pre_exhaustion_slice_coalescence_contraction_bridge`):**
On any finite set of positive odd-step seeds `S_slice` whose `t`-step halving tuples lie in `G`
(uniform length `t`, sum `S`, denominator height `< M * 3^t`, and cylinder multiplicity `≤ W`):
(a) `t`-step trajectory collisions in `S_slice × S_slice` are bounded by `W * (G.card * (2 * M - 1))`;
(b) exceptional seeds mapping into `Y_bad` obey `(E_slice.card : ℝ)^2 ≤ Y_bad.card * (W * G.card * (2 * M - 1))`. -/
theorem pre_exhaustion_slice_coalescence_contraction_bridge
    (S_slice Y_bad : Finset ℕ) (G : Finset (List ℕ)) (t S M W : ℕ)
    (hM : 1 ≤ M)
    (hS_pos : ∀ x ∈ S_slice, 1 ≤ x)
    (hS_word : ∀ x ∈ S_slice, syrHalvingTuple t x ∈ G)
    (hG_pos : ∀ ks ∈ G, ∀ c ∈ ks, 1 ≤ c)
    (hG_len : ∀ ks ∈ G, ks.length = t)
    (hG_sum : ∀ ks ∈ G, ks.sum = S)
    (hG_lt : ∀ ks ∈ G, syracuseTupleC ks < M * 3 ^ t)
    (hcyl : ∀ ks ∈ G, (S_slice.filter (fun x => syrHalvingTuple t x = ks)).card ≤ W) :
    ((S_slice ×ˢ S_slice).filter
        (fun p => Nat.iterate syrOddStep t p.1 = Nat.iterate syrOddStep t p.2)).card ≤
      W * (G.card * (2 * M - 1)) ∧
    ((S_slice.filter (fun x => Nat.iterate syrOddStep t x ∈ Y_bad)).card : ℝ) ^ 2 ≤
      (Y_bad.card : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) := by
  let C_pairs := (S_slice ×ˢ S_slice).filter
    (fun p => Nat.iterate syrOddStep t p.1 = Nat.iterate syrOddStep t p.2)
  let G_pairs := (G ×ˢ G).filter (fun q => syracuseTupleC q.1 ≡ syracuseTupleC q.2 [MOD 3 ^ t])
  let fiber : List ℕ × List ℕ → Finset (ℕ × ℕ) :=
    fun q => C_pairs.filter (fun p => (syrHalvingTuple t p.1, syrHalvingTuple t p.2) = q)
  have hsub_union : C_pairs ⊆ G_pairs.biUnion fiber := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, C_pairs] at hp
    have hx1 : 1 ≤ p.1 := hS_pos p.1 hp.1.1
    have hx2 : 1 ≤ p.2 := hS_pos p.2 hp.1.2
    have hks1 : syrHalvingTuple t p.1 ∈ G := hS_word p.1 hp.1.1
    have hks2 : syrHalvingTuple t p.2 ∈ G := hS_word p.2 hp.1.2
    have hsum_eq : (syrHalvingTuple t p.1).sum = (syrHalvingTuple t p.2).sum :=
      (hG_sum _ hks1).trans (hG_sum _ hks2).symm
    have hmod := (same_k_collision_implies_three_pow_div_and_unique_partner
      t p.1 p.2 hx1 hx2 hp.2 hsum_eq).2.1
    rw [Finset.mem_biUnion]
    refine ⟨(syrHalvingTuple t p.1, syrHalvingTuple t p.2), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hks1, hks2⟩, hmod⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp.1, hp.2⟩, rfl⟩
  have hfiber_le : ∀ q ∈ G_pairs, (fiber q).card ≤ W := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, G_pairs] at hq
    let target := S_slice.filter (fun x => syrHalvingTuple t x = q.1)
    have hmaps : ∀ p ∈ fiber q, p.1 ∈ target := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, C_pairs, fiber] at hp
      have hfst : syrHalvingTuple t p.1 = q.1 := (Prod.ext_iff.mp hp.2).1
      exact Finset.mem_filter.mpr ⟨hp.1.1.1, hfst⟩
    have hinj : ∀ p ∈ fiber q, ∀ p' ∈ fiber q, p.1 = p'.1 → p = p' := by
      intro p hp p' hp' h1
      simp only [Finset.mem_filter, Finset.mem_product, C_pairs, fiber] at hp hp'
      have hx1 : 1 ≤ p.1 := hS_pos p.1 hp.1.1.1
      have hx2 : 1 ≤ p.2 := hS_pos p.2 hp.1.1.2
      have hx2' : 1 ≤ p'.2 := hS_pos p'.2 hp'.1.1.2
      have hks1 : syrHalvingTuple t p.1 ∈ G := hS_word p.1 hp.1.1.1
      have hks2 : syrHalvingTuple t p.2 ∈ G := hS_word p.2 hp.1.1.2
      have hsum_eq : (syrHalvingTuple t p.1).sum = (syrHalvingTuple t p.2).sum :=
        (hG_sum _ hks1).trans (hG_sum _ hks2).symm
      have huniq := (same_k_collision_implies_three_pow_div_and_unique_partner
        t p.1 p.2 hx1 hx2 hp.1.2 hsum_eq).2.2
      have hcoll' : Nat.iterate syrOddStep t p'.2 = Nat.iterate syrOddStep t p.1 := by
        rw [h1, ← hp'.1.2]
      have hks' : syrHalvingTuple t p'.2 = syrHalvingTuple t p.2 := by
        have hq2a : syrHalvingTuple t p.2 = q.2 := (Prod.ext_iff.mp hp.2).2
        have hq2b : syrHalvingTuple t p'.2 = q.2 := (Prod.ext_iff.mp hp'.2).2
        exact hq2b.trans hq2a.symm
      exact Prod.ext h1 (huniq p'.2 hx2' hcoll' hks').symm
    have hcard1 : (fiber q).card ≤ target.card :=
      Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    exact hcard1.trans (hcyl q.1 hq.1.1)
  have hC_le : C_pairs.card ≤ W * (G.card * (2 * M - 1)) := by
    have h1 : C_pairs.card ≤ (G_pairs.biUnion fiber).card := Finset.card_le_card hsub_union
    have h2 : (G_pairs.biUnion fiber).card ≤ ∑ q ∈ G_pairs, (fiber q).card :=
      Finset.card_biUnion_le
    have h3 : ∑ q ∈ G_pairs, (fiber q).card ≤ ∑ _q ∈ G_pairs, W :=
      Finset.sum_le_sum hfiber_le
    have h4 : (∑ _q ∈ G_pairs, W) = G_pairs.card * W := by
      rw [Finset.sum_const, smul_eq_mul]
    have h5 : G_pairs.card ≤ G.card * (2 * M - 1) :=
      mod_three_pow_collision_pairs_pigeonhole_bound G t S M hM hG_pos hG_len hG_sum hG_lt
    calc
      C_pairs.card ≤ G_pairs.card * W := h1.trans (h2.trans (h3.trans h4.le))
      _ = W * G_pairs.card := Nat.mul_comm _ _
      _ ≤ W * (G.card * (2 * M - 1)) := Nat.mul_le_mul_left W h5
  refine ⟨hC_le, ?_⟩
  let E_slice := S_slice.filter (fun x => Nat.iterate syrOddStep t x ∈ Y_bad)
  have hES : E_slice ⊆ S_slice := Finset.filter_subset _ _
  have hfY : ∀ x ∈ E_slice, Nat.iterate syrOddStep t x ∈ Y_bad := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hcs := (combinatorial_cauchy_schwarz_collision_exceptional_bound
    S_slice E_slice Y_bad (Nat.iterate syrOddStep t) hES hfY).1
  have hC_real : (C_pairs.card : ℝ) ≤ ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hC_le
  exact hcs.trans (mul_le_mul_of_nonneg_left hC_real (Nat.cast_nonneg _))

end PostTaoBridge.MultiLegKorecPreExhaustionRelay

/- APAF Bioinformatics | MultiLegKorecPreExhaustionRelay.lean | Approved | 2026-12-06 -/
