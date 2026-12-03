/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.InjectiveHammingCarryPinch

/-!
# Track 3: Generalised `3n + d` Carry Conservation & Real-Cycle Classification (`GeneralisedAffineCarryEnvelope`)

Generalises Syracuse binary-carry conservation, valuation-carry domination, Archimedean carry
ceilings, `00`-island carry splitting, and Baker-window Hamming-ball pinches from `3n + 1`
(`d = 1`) to the entire affine family `T_d(n) = (3n + d) / 2^{v₂(3n + d)}` (`d ≥ 1` odd), where
genuine non-trivial integer cycles exist (`d = 5, 7, 11, ...`).

Formalises `7` kernel-verified theorems with zero `sorryAx` and zero `Lean.ofReduceBool`:
1. `odd_add_carries2_decomp`
2. `gen_syracuse_two_stage_carry_conservation`
3. `gen_syracuse_valuation_le_two_stage_carries`
4. `gen_syracuse_archimedean_carry_ceiling`
5. `gen_syracuse_double_zero_island_split`
6. `gen_syracuse_cycle_carry_and_hamming_pinch`
7. `real_nontrivial_cycles_3n_plus_5_and_7_sharpness`
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-- Odd-to-odd generalised Syracuse map `T_d(n) = (3n + d) / 2^{v₂(3n + d)}`. -/
def syracuseGenOdd (d n : ℕ) : ℕ :=
  (3 * n + d) / 2 ^ padicValNat 2 (3 * n + d)

private lemma padicValNat_two_odd_g3 (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul_g3 {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h2ne0 : (2 : ℕ) ≠ 0 := by decide
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hmul_ne : 2 * k ≠ 0 := Nat.mul_ne_zero h2ne0 hk
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : multiplicity 2 k + 2 ≤ multiplicity 2 (2 * k) := by omega
    have hd : 2 ^ (multiplicity 2 k + 2) ∣ 2 * k :=
      (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
    rw [show multiplicity 2 k + 2 = 1 + (multiplicity 2 k + 1) by ring, pow_add, pow_one] at hd
    have hd' : 2 ^ (multiplicity 2 k + 1) ∣ k := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
    have hm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mp hd'
    omega
  · have hd : 2 ^ (multiplicity 2 k + 1) ∣ 2 * k := by
      rw [add_comm, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mpr le_rfl)
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd

private lemma carries2_two_mul (a b : ℕ) : carries2 (2 * a) (2 * b) = carries2 a b := by
  unfold carries2
  rw [show 2 * a + 2 * b = 2 * (a + b) by ring,
    popcount2_two_mul, popcount2_two_mul, popcount2_two_mul]

/-- **Odd-Addition Carry Decomposition:**
Adding two odd numbers `(2i + 1) + (2j + 1)` splits its carries into `carries₂(i, j)` plus the
exact trailing-carry cascade length `v₂((2i + 1) + (2j + 1))`. -/
theorem odd_add_carries2_decomp (i j : ℕ) :
    carries2 (2 * i + 1) (2 * j + 1) =
      carries2 i j + padicValNat 2 ((2 * i + 1) + (2 * j + 1)) := by
  have hsum : (2 * i + 1) + (2 * j + 1) = 2 * (i + j + 1) := by ring
  have hv : padicValNat 2 (2 * (i + j + 1)) = padicValNat 2 (i + j + 1) + 1 :=
    padicValNat_two_mul_g3 (by omega)
  have hp_succ := popcount2_succ_add_padicValNat (i + j)
  have hle : popcount2 (i + j) ≤ popcount2 i + popcount2 j := popcount2_add_le i j
  unfold carries2
  rw [hsum, hv, popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
  omega

/-- **Exact Two-Stage Carry Conservation for `3n + d` (`∀ d, n`):**
For every `d, n` with `3n + d > 0`, splitting `3n + d = 2n + (n + d)` satisfies:
`s₂(T_d(n)) + carries₂(n, d) + carries₂(2n, n + d) = 2 * s₂(n) + s₂(d)`. -/
theorem gen_syracuse_two_stage_carry_conservation (d n : ℕ) (_hpos : 0 < 3 * n + d) :
    popcount2 (syracuseGenOdd d n) + carries2 n d + carries2 (2 * n) (n + d) =
      2 * popcount2 n + popcount2 d := by
  have hdiv : popcount2 (syracuseGenOdd d n) = popcount2 (3 * n + d) := by
    unfold syracuseGenOdd
    exact popcount2_div_two_pow_padicValNat (3 * n + d)
  have hle1 : popcount2 (n + d) ≤ popcount2 n + popcount2 d := popcount2_add_le n d
  have hle2 : popcount2 (3 * n + d) ≤ popcount2 (2 * n) + popcount2 (n + d) := by
    rw [show 3 * n + d = 2 * n + (n + d) by ring]
    exact popcount2_add_le (2 * n) (n + d)
  unfold carries2
  rw [hdiv, show 2 * n + (n + d) = 3 * n + d by ring, popcount2_two_mul] at *
  omega

/-- **Exact Valuation-Carry Domination for `3n + d` (Zero `+1` Slack):**
For all odd `n = 2k + 1` and `d = 2j + 1`, the `2`-adic drop `v₂(3n + d)` never exceeds the
two-stage binary carry count `carries₂(n, d) + carries₂(2n, n + d)`. -/
theorem gen_syracuse_valuation_le_two_stage_carries (j k : ℕ) :
    padicValNat 2 (3 * (2 * k + 1) + (2 * j + 1)) ≤
      carries2 (2 * k + 1) (2 * j + 1) + carries2 (2 * (2 * k + 1)) ((2 * k + 1) + (2 * j + 1)) := by
  have hodd1 := odd_add_carries2_decomp k j
  set s := k + j + 1
  have hs_pos : 1 ≤ s := by omega
  have hsum1 : (2 * k + 1) + (2 * j + 1) = 2 * s := by omega
  rcases Nat.even_or_odd' s with ⟨u, hu | hu⟩
  · have hu1 : 1 ≤ u := by omega
    have hv_ge2 : 2 ≤ padicValNat 2 ((2 * k + 1) + (2 * j + 1)) := by
      rw [hsum1, hu, show 2 * (2 * u) = 2 * (2 * u) by ring,
        padicValNat_two_mul_g3 (by omega), padicValNat_two_mul_g3 (by omega)]
      omega
    have h3_odd : 3 * (2 * k + 1) + (2 * j + 1) = 2 * (2 * (k + u) + 1) := by omega
    have hv3_1 : padicValNat 2 (3 * (2 * k + 1) + (2 * j + 1)) = 1 := by
      rw [h3_odd, padicValNat_two_mul_g3 (by omega), padicValNat_two_odd_g3]
    omega
  · have hsum_u : (2 * k + 1) + (2 * j + 1) = 2 * (2 * u + 1) := by omega
    have hv1 : padicValNat 2 ((2 * k + 1) + (2 * j + 1)) = 1 := by
      rw [hsum_u, padicValNat_two_mul_g3 (by omega), padicValNat_two_odd_g3]
    have hcar2 : carries2 (2 * (2 * k + 1)) ((2 * k + 1) + (2 * j + 1)) =
        carries2 (2 * k + 1) (2 * u + 1) := by
      rw [hsum_u, carries2_two_mul]
    have hodd2 := odd_add_carries2_decomp k u
    have h3_eq : 3 * (2 * k + 1) + (2 * j + 1) = 2 * ((2 * k + 1) + (2 * u + 1)) := by omega
    have hv3_eq : padicValNat 2 (3 * (2 * k + 1) + (2 * j + 1)) =
        padicValNat 2 ((2 * k + 1) + (2 * u + 1)) + 1 := by
      rw [h3_eq, padicValNat_two_mul_g3 (by omega)]
    omega

/-- **Generalised Archimedean Carry Ceiling (`∀ d, n ≥ 1`):**
`carries₂(n, d) + carries₂(2n, n + d) + 2 ≤ L₂(n + d) + L₂(3n + d)`. -/
theorem gen_syracuse_archimedean_carry_ceiling (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    carries2 n d + carries2 (2 * n) (n + d) + 2 ≤ bitLength2 (n + d) + bitLength2 (3 * n + d) := by
  have h1 := (popcount2_add_le_bitLength2_add_popcount2 n d).1 (by omega)
  have h2 := (popcount2_add_le_bitLength2_add_popcount2 (2 * n) (n + d)).1 (by omega)
  have hle1 : popcount2 (n + d) ≤ popcount2 n + popcount2 d := popcount2_add_le n d
  have hle2 : popcount2 (3 * n + d) ≤ popcount2 (2 * n) + popcount2 (n + d) := by
    rw [show 3 * n + d = 2 * n + (n + d) by ring]
    exact popcount2_add_le (2 * n) (n + d)
  unfold carries2
  rw [show 2 * n + (n + d) = 3 * n + d by ring] at *
  omega

/-- **Exact `00`-Barrier Carry Splitting for Generalised `3n + d`:**
When `3 ≤ m`, `r < 2 ^ (m - 2)`, and `d ≤ 2 ^ (m - 2)`, zero carry crosses bit `m`:
`carries₂(n, d) + carries₂(2n, n + d) = carries₂(2q, q) + carries₂(r, d) + carries₂(2r, r + d)`. -/
theorem gen_syracuse_double_zero_island_split (m q r d : ℕ)
    (hm : 3 ≤ m) (hr : r < 2 ^ (m - 2)) (hd : d ≤ 2 ^ (m - 2)) :
    carries2 (2 ^ m * q + r) d + carries2 (2 * (2 ^ m * q + r)) (2 ^ m * q + r + d) =
      carries2 (2 * q) q + carries2 r d + carries2 (2 * r) (r + d) := by
  have hm_eq : 2 + (m - 2) = m := by omega
  have hp4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    calc 2 ^ m = 2 ^ (2 + (m - 2)) := congrArg (2 ^ ·) hm_eq.symm
    _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; ring
  have hr_m : r < 2 ^ m := by omega
  have h2r_m : 2 * r < 2 ^ m := by omega
  have hrd_m : r + d < 2 ^ m := by omega
  have h3rd_m : 3 * r + d < 2 ^ m := by omega
  have hs1 : popcount2 (2 ^ m * q + r) = popcount2 q + popcount2 r :=
    popcount2_shift_add_of_lt_two_pow m q r hr_m
  have hs2 : popcount2 (2 * (2 ^ m * q + r)) = popcount2 (2 * q) + popcount2 (2 * r) := by
    rw [show 2 * (2 ^ m * q + r) = 2 ^ m * (2 * q) + 2 * r by ring]
    exact popcount2_shift_add_of_lt_two_pow m (2 * q) (2 * r) h2r_m
  have hsd : popcount2 (2 ^ m * q + r + d) = popcount2 q + popcount2 (r + d) := by
    rw [show 2 ^ m * q + r + d = 2 ^ m * q + (r + d) by ring]
    exact popcount2_shift_add_of_lt_two_pow m q (r + d) hrd_m
  have hs3 : popcount2 (3 * (2 ^ m * q + r) + d) = popcount2 (3 * q) + popcount2 (3 * r + d) := by
    rw [show 3 * (2 ^ m * q + r) + d = 2 ^ m * (3 * q) + (3 * r + d) by ring]
    exact popcount2_shift_add_of_lt_two_pow m (3 * q) (3 * r + d) h3rd_m
  have hle_q : popcount2 (3 * q) ≤ popcount2 (2 * q) + popcount2 q := by
    rw [show 3 * q = 2 * q + q by ring]; exact popcount2_add_le _ _
  have hle_rd : popcount2 (r + d) ≤ popcount2 r + popcount2 d := popcount2_add_le r d
  have hle_3rd : popcount2 (3 * r + d) ≤ popcount2 (2 * r) + popcount2 (r + d) := by
    rw [show 3 * r + d = 2 * r + (r + d) by ring]; exact popcount2_add_le _ _
  have hle_n : popcount2 (2 ^ m * q + r + d) ≤ popcount2 (2 ^ m * q + r) + popcount2 d :=
    popcount2_add_le _ _
  have hle_3n : popcount2 (3 * (2 ^ m * q + r) + d) ≤
      popcount2 (2 * (2 ^ m * q + r)) + popcount2 (2 ^ m * q + r + d) := by
    rw [show 3 * (2 ^ m * q + r) + d = 2 * (2 ^ m * q + r) + (2 ^ m * q + r + d) by ring]
    exact popcount2_add_le _ _
  unfold carries2
  rw [show 2 * q + q = 3 * q by ring, show 2 * r + (r + d) = 3 * r + d by ring,
    show 2 * (2 ^ m * q + r) + (2 ^ m * q + r + d) = 3 * (2 ^ m * q + r) + d by ring,
    hs1, hs2, hsd, hs3] at *
  omega

/-- **Generalised `3n + d` Cycle Carry Conservation & Hamming-Ball Window Pinch:**
Around *any* injective periodic odd orbit `orb` under `T_d` (`d` odd, period `m`,
`∀ t < m, L₂(orb t) ≤ L`), exact two-stage carry sum equals `∑ s₂(orb t) + m * s₂(d)`,
total `2`-adic halvings are bounded by that exact sum, and Hamming-ball counting forces
`s₂` and carry sums to diverge as `m → ∞` inside Baker-bounded windows. -/
theorem gen_syracuse_cycle_carry_and_hamming_pinch (orb : ℕ → ℕ) (d m L K : ℕ)
    (hd_odd : d % 2 = 1)
    (hper : orb m = orb 0)
    (hstep : ∀ t, t < m → orb t % 2 = 1 ∧ orb (t + 1) = syracuseGenOdd d (orb t))
    (hinj : Set.InjOn orb (Finset.range m))
    (hlen : ∀ t < m, bitLength2 (orb t) ≤ L) :
    (∑ t ∈ Finset.range m, (carries2 (orb t) d + carries2 (2 * orb t) (orb t + d)) =
        (∑ t ∈ Finset.range m, popcount2 (orb t)) + m * popcount2 d) ∧
      (∑ t ∈ Finset.range m, padicValNat 2 (3 * orb t + d) ≤
        (∑ t ∈ Finset.range m, popcount2 (orb t)) + m * popcount2 d) ∧
      ((K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) + m * popcount2 d ≤
        ∑ t ∈ Finset.range m, (carries2 (orb t) d + carries2 (2 * orb t) (orb t + d))) := by
  have hshift : ∑ t ∈ Finset.range m, popcount2 (orb (t + 1)) =
      ∑ t ∈ Finset.range m, popcount2 (orb t) := by
    have h1 := Finset.sum_range_succ' (fun t => popcount2 (orb t)) m
    have h2 := Finset.sum_range_succ (fun t => popcount2 (orb t)) m
    rw [hper] at h2
    omega
  have hpt : ∀ t ∈ Finset.range m,
      popcount2 (orb (t + 1)) + (carries2 (orb t) d + carries2 (2 * orb t) (orb t + d)) =
        2 * popcount2 (orb t) + popcount2 d := by
    intro t ht
    obtain ⟨_, hnx⟩ := hstep t (Finset.mem_range.mp ht)
    rw [hnx]
    have hcons := gen_syracuse_two_stage_carry_conservation d (orb t) (by omega)
    omega
  have hsum_eq := Finset.sum_congr rfl hpt
  have h2s : ∑ t ∈ Finset.range m, (2 * popcount2 (orb t) + popcount2 d) =
      2 * (∑ t ∈ Finset.range m, popcount2 (orb t)) + m * popcount2 d := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp
  nth_rw 1 [Finset.sum_add_distrib] at hsum_eq
  rw [hshift, h2s] at hsum_eq
  have hcar_cyc :
      ∑ t ∈ Finset.range m, (carries2 (orb t) d + carries2 (2 * orb t) (orb t + d)) =
        (∑ t ∈ Finset.range m, popcount2 (orb t)) + m * popcount2 d := by
    omega
  have hv_pt : ∀ t ∈ Finset.range m,
      padicValNat 2 (3 * orb t + d) ≤ carries2 (orb t) d + carries2 (2 * orb t) (orb t + d) := by
    intro t ht
    obtain ⟨ht_odd, _⟩ := hstep t (Finset.mem_range.mp ht)
    have hd_eq : d = 2 * (d / 2) + 1 := by omega
    have ho_eq : orb t = 2 * (orb t / 2) + 1 := by omega
    rw [hd_eq, ho_eq]
    exact gen_syracuse_valuation_le_two_stage_carries (d / 2) (orb t / 2)
  have hv_cyc := le_trans (Finset.sum_le_sum hv_pt) (le_of_eq hcar_cyc)
  let ps : ℕ → Prop := fun t => popcount2 (orb t) ≤ K
  let lowS := (Finset.range m).filter ps
  let highS := (Finset.range m).filter (fun t => ¬ ps t)
  have hsplitS : lowS.card + highS.card = m := by
    simpa [lowS, highS] using Finset.sum_filter_add_sum_filter_not (Finset.range m) ps (fun _ => (1 : ℕ))
  have hinjS : Set.InjOn orb (lowS : Set ℕ) :=
    hinj.mono (by intro t ht; exact (Finset.mem_filter.mp ht).1)
  have himgS : lowS.image orb ⊆ (Finset.range (2 ^ L)).filter (fun n => popcount2 n ≤ K) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    have htR := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hpop := (Finset.mem_filter.mp ht).2
    have hodd := (hstep t htR).1
    obtain ⟨_, hhi⟩ := bitLength2_bounds (by omega : 0 < orb t)
    have hpow : 2 ^ bitLength2 (orb t) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (hlen t htR)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hhi hpow), hpop⟩
  have hlowS_le : lowS.card ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := by
    calc lowS.card = (lowS.image orb).card := (Finset.card_image_of_injOn hinjS).symm
    _ ≤ ((Finset.range (2 ^ L)).filter (fun n => popcount2 n ≤ K)).card := Finset.card_le_card himgS
    _ ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := card_lt_two_pow_popcount2_le_sum_choose L K
  have hhighS_ge : m - ∑ j ∈ Finset.range (K + 1), L.choose j ≤ highS.card := by omega
  have hS_bound :
      (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        ∑ t ∈ Finset.range m, popcount2 (orb t) := by
    have hptS : ∀ t ∈ highS, K + 1 ≤ popcount2 (orb t) := by
      intro t ht
      have hnot : ¬ (popcount2 (orb t) ≤ K) := (Finset.mem_filter.mp ht).2
      omega
    have hsum_high : (K + 1) * highS.card ≤ ∑ t ∈ highS, popcount2 (orb t) := by
      calc (K + 1) * highS.card = ∑ _t ∈ highS, (K + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ highS, popcount2 (orb t) := Finset.sum_le_sum hptS
    have hsum_le : ∑ t ∈ highS, popcount2 (orb t) ≤ ∑ t ∈ Finset.range m, popcount2 (orb t) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact le_trans (Nat.mul_le_mul_left _ hhighS_ge) (le_trans hsum_high hsum_le)
  exact ⟨hcar_cyc, hv_cyc, by omega⟩

private lemma popcount2_5_g3 : popcount2 5 = 2 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by decide, popcount2_two_mul_add_one,
    show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_7_g3 : popcount2 7 = 3 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by decide, popcount2_two_mul_add_one,
    show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_11_g3 : popcount2 11 = 3 := by
  rw [show (11 : ℕ) = 2 * 5 + 1 by decide, popcount2_two_mul_add_one, popcount2_5_g3]

private lemma popcount2_19_g3 : popcount2 19 = 3 := by
  rw [show (19 : ℕ) = 2 * 9 + 1 by decide, popcount2_two_mul_add_one,
    show (9 : ℕ) = 2 * 4 + 1 by decide, popcount2_two_mul_add_one,
    show (4 : ℕ) = 2 * 2 by decide, popcount2_two_mul,
    show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_31_g3 : popcount2 31 = 5 := by
  rw [show (31 : ℕ) = 2 * 15 + 1 by decide, popcount2_two_mul_add_one,
    show (15 : ℕ) = 2 * 7 + 1 by decide, popcount2_two_mul_add_one, popcount2_7_g3]

private lemma popcount2_49_g3 : popcount2 49 = 3 := by
  rw [show (49 : ℕ) = 2 * 24 + 1 by decide, popcount2_two_mul_add_one,
    show (24 : ℕ) = 2 * 12 by decide, popcount2_two_mul,
    show (12 : ℕ) = 2 * 6 by decide, popcount2_two_mul,
    show (6 : ℕ) = 2 * 3 by decide, popcount2_two_mul,
    show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_12_g3 : popcount2 12 = 2 := by
  rw [show (12 : ℕ) = 2 * 6 by decide, popcount2_two_mul,
    show (6 : ℕ) = 2 * 3 by decide, popcount2_two_mul,
    show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_18_g3 : popcount2 18 = 2 := by
  rw [show (18 : ℕ) = 2 * 9 by decide, popcount2_two_mul,
    show (9 : ℕ) = 2 * 4 + 1 by decide, popcount2_two_mul_add_one,
    show (4 : ℕ) = 2 * 2 by decide, popcount2_two_mul,
    show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_24_g3 : popcount2 24 = 2 := by
  rw [show (24 : ℕ) = 2 * 12 by decide, popcount2_two_mul, popcount2_12_g3]

private lemma popcount2_36_g3 : popcount2 36 = 2 := by
  rw [show (36 : ℕ) = 2 * 18 by decide, popcount2_two_mul, popcount2_18_g3]

private lemma popcount2_54_g3 : popcount2 54 = 4 := by
  rw [show (54 : ℕ) = 2 * 27 by decide, popcount2_two_mul,
    show (27 : ℕ) = 2 * 13 + 1 by decide, popcount2_two_mul_add_one,
    show (13 : ℕ) = 2 * 6 + 1 by decide, popcount2_two_mul_add_one,
    show (6 : ℕ) = 2 * 3 by decide, popcount2_two_mul,
    show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one,
    show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma syracuseGenOdd_mul_pow2 {n k u : ℕ} (hk : 3 * n + k = 2 * u) (hu : u % 2 = 1) :
    syracuseGenOdd k n = u := by
  unfold syracuseGenOdd
  have hv : padicValNat 2 (3 * n + k) = 1 := by
    rw [hk, padicValNat_two_mul_g3 (by omega), show u = 2 * (u / 2) + 1 by omega,
      padicValNat_two_odd_g3]
  rw [hv, hk]; simp

private lemma syracuseGenOdd_mul_pow8 {n k u : ℕ} (hk : 3 * n + k = 8 * u) (hu : u % 2 = 1) :
    syracuseGenOdd k n = u := by
  unfold syracuseGenOdd
  have hv : padicValNat 2 (3 * n + k) = 3 := by
    rw [hk, show 8 * u = 2 * (2 * (2 * u)) by ring,
      padicValNat_two_mul_g3 (by omega), padicValNat_two_mul_g3 (by omega),
      padicValNat_two_mul_g3 (by omega), show u = 2 * (u / 2) + 1 by omega,
      padicValNat_two_odd_g3]
  rw [hv, hk]; simp

/-- **Real Non-Trivial Cycles on `3n + 5` & `3n + 7` Realising Exact Carry Conservation:**
Explicitly certifies the period-3 cycle `(19, 31, 49)` under `T_5` (`∑ s₂ = 11`, total
two-stage carry `= 17 = 11 + 3 * s₂(5)`) and the period-2 cycle `(5, 11)` under `T_7`
(`∑ s₂ = 5`, total two-stage carry `= 11 = 5 + 2 * s₂(7)`). -/
theorem real_nontrivial_cycles_3n_plus_5_and_7_sharpness :
    (syracuseGenOdd 5 19 = 31 ∧ syracuseGenOdd 5 31 = 49 ∧ syracuseGenOdd 5 49 = 19) ∧
      ((carries2 19 5 + carries2 (2 * 19) (19 + 5)) +
          (carries2 31 5 + carries2 (2 * 31) (31 + 5)) +
          (carries2 49 5 + carries2 (2 * 49) (49 + 5)) =
        (popcount2 19 + popcount2 31 + popcount2 49) + 3 * popcount2 5) ∧
      (syracuseGenOdd 7 5 = 11 ∧ syracuseGenOdd 7 11 = 5) ∧
      ((carries2 5 7 + carries2 (2 * 5) (5 + 7)) +
          (carries2 11 7 + carries2 (2 * 11) (11 + 7)) =
        (popcount2 5 + popcount2 11) + 2 * popcount2 7) := by
  have h19 : syracuseGenOdd 5 19 = 31 := syracuseGenOdd_mul_pow2 (by decide) (by decide)
  have h31 : syracuseGenOdd 5 31 = 49 := syracuseGenOdd_mul_pow2 (by decide) (by decide)
  have h49 : syracuseGenOdd 5 49 = 19 := syracuseGenOdd_mul_pow8 (by decide) (by decide)
  have h5 : syracuseGenOdd 7 5 = 11 := syracuseGenOdd_mul_pow2 (by decide) (by decide)
  have h11 : syracuseGenOdd 7 11 = 5 := syracuseGenOdd_mul_pow8 (by decide) (by decide)
  have hc19 : carries2 19 5 + carries2 (2 * 19) (19 + 5) = 3 := by
    unfold carries2
    rw [show (19 : ℕ) + 5 = 24 by decide, show 2 * 19 + 24 = 2 * 31 by decide,
      popcount2_two_mul, popcount2_two_mul, popcount2_19_g3, popcount2_5_g3, popcount2_24_g3, popcount2_31_g3]
  have hc31 : carries2 31 5 + carries2 (2 * 31) (31 + 5) = 9 := by
    unfold carries2
    rw [show (31 : ℕ) + 5 = 36 by decide, show 2 * 31 + 36 = 2 * 49 by decide,
      popcount2_two_mul, popcount2_two_mul, popcount2_31_g3, popcount2_5_g3, popcount2_36_g3, popcount2_49_g3]
  have hc49 : carries2 49 5 + carries2 (2 * 49) (49 + 5) = 5 := by
    unfold carries2
    rw [show (49 : ℕ) + 5 = 54 by decide, show 2 * 49 + 54 = 8 * 19 by decide,
      show 8 * 19 = 2 * (2 * (2 * 19)) by ring, popcount2_two_mul, popcount2_two_mul,
      popcount2_two_mul, popcount2_two_mul, popcount2_49_g3, popcount2_5_g3, popcount2_54_g3, popcount2_19_g3]
  have hc5 : carries2 5 7 + carries2 (2 * 5) (5 + 7) = 4 := by
    unfold carries2
    rw [show (5 : ℕ) + 7 = 12 by decide, show 2 * 5 + 12 = 2 * 11 by decide,
      popcount2_two_mul, popcount2_two_mul, popcount2_5_g3, popcount2_7_g3, popcount2_12_g3, popcount2_11_g3]
  have hc11 : carries2 11 7 + carries2 (2 * 11) (11 + 7) = 7 := by
    unfold carries2
    rw [show (11 : ℕ) + 7 = 18 by decide, show 2 * 11 + 18 = 8 * 5 by decide,
      show 8 * 5 = 2 * (2 * (2 * 5)) by ring, popcount2_two_mul, popcount2_two_mul,
      popcount2_two_mul, popcount2_two_mul, popcount2_11_g3, popcount2_7_g3, popcount2_18_g3, popcount2_5_g3]
  refine ⟨⟨h19, h31, h49⟩, ?_, ⟨h5, h11⟩, ?_⟩
  · rw [hc19, hc31, hc49, popcount2_19_g3, popcount2_31_g3, popcount2_49_g3, popcount2_5_g3]
  · rw [hc5, hc11, popcount2_5_g3, popcount2_11_g3, popcount2_7_g3]

end InvariantFilterSoundness
