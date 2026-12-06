/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyrOrbitChernoffConcentration

/-!
# Campaign 9 Part 2: Even-to-Odd Dyadic-Shell Lift, Drift Window & Base Decay

Provides `even_to_odd_dyadic_shell_power_lift`, `good_slice_drop_and_window`, `odd_base_case_decay`, and arithmetic helpers for the multi-leg relay.
-/

namespace PostTaoBridge.SubpolynomialNaturalDensityRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.MultiLegKorecPreExhaustionRelay

/-! ## 3. Multi-Leg Relay Dyadic-Shell Exponential Hierarchy (`2^18 * 2^(-K / 2^(4^(r+2)))`) -/

lemma even_to_odd_dyadic_shell_power_lift (θ δ C : ℝ)
    (hθ_pos : 0 < θ) (_hθ_lt : θ < 1) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hC_nn : 0 ≤ C)
    (hodd_bd : ∀ m : ℕ,
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ θ < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
        C * (2 : ℝ) ^ m * (2 : ℝ) ^ (-δ * (m : ℝ))) :
    ∀ K : ℕ,
      dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ θ)) K ≤
        4 * C * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ)) := by
  intro K
  let Eθ := collatzExceptionalSet (fun n => (n : ℝ) ^ θ)
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell Eθ K).filter (fun n => v2 n = a)
  have hpart : dyadicShell Eθ K = (Finset.range (K + 1)).biUnion fiber := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    constructor
    · intro hn
      have hn_mem := hn
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn_mem
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_mem.1.1
      have hv_lt : v2 n < K + 1 := by
        have hdvd : 2 ^ v2 n ∣ n := two_pow_v2_dvd hn_pos
        have hle : 2 ^ v2 n ≤ n := Nat.le_of_dvd hn_pos hdvd
        have hpow_lt : 2 ^ v2 n < 2 ^ (K + 1) := lt_of_le_of_lt hle hn_mem.1.2
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      exact ⟨v2 n, hv_lt, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩
      exact hn
  have hfiber_bd : ∀ a ∈ Finset.range (K + 1),
      ((fiber a).card : ℝ) ≤ C * (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) := by
    intro a ha
    rw [Finset.mem_range] at ha
    have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha
    by_cases hne : (fiber a).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico,
        Set.mem_ofPred_eq] at hn₀
      rcases hn₀ with ⟨⟨⟨hn₀_lo, hn₀_hi⟩, hn₀_pos, hn₀_exc⟩, ha_eq⟩
      let u₀ := n₀ / 2 ^ a
      have hn₀_nz : 0 < n₀ := hn₀_pos
      have hdvd : 2 ^ a ∣ n₀ := by rw [← ha_eq]; exact two_pow_v2_dvd hn₀_nz
      have hu₀_odd : u₀ % 2 = 1 := by
        dsimp only [u₀]; rw [← ha_eq]; exact div_two_pow_v2_odd hn₀_nz
      have hn₀_eq : 2 ^ a * u₀ = n₀ := Nat.mul_div_cancel' hdvd
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by
        rw [← pow_add]; congr 1; omega
      have hu₀_hi : u₀ < 2 ^ (K - a + 1) := by
        have h1 : 2 ^ a * u₀ < 2 ^ a * 2 ^ (K - a + 1) := by rw [hn₀_eq, ← h2Ka1]; exact hn₀_hi
        exact Nat.lt_of_mul_lt_mul_left h1
      have hmin_lt : (collatzOrbitMin n₀ : ℝ) < (2 : ℝ) ^ (K - a + 1) := by
        have h1 : collatzOrbitMin n₀ ≤ u₀ := by
          rw [← hn₀_eq]
          exact (collatzOrbitMin_pow2_mul_le a u₀).trans (collatzOrbitMin_le_iterate u₀ 0)
        have hu₀_R : (u₀ : ℝ) < (2 : ℝ) ^ (K - a + 1) := by exact_mod_cast hu₀_hi
        exact lt_of_le_of_lt (Nat.cast_le.mpr h1) hu₀_R
      have h2K_le : (2 : ℝ) ^ (θ * (K : ℝ)) ≤ (n₀ : ℝ) ^ θ := by
        have h1 : (2 : ℝ) ^ K ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_lo
        have h2 : ((2 : ℝ) ^ K) ^ θ ≤ (n₀ : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) h1 hθ_pos.le
        rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), mul_comm (K : ℝ) θ] at h2
        exact h2
      have hpow_lt : (2 : ℝ) ^ (θ * (K : ℝ)) < (2 : ℝ) ^ ((K - a + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact lt_of_le_of_lt h2K_le (lt_trans hn₀_exc hmin_lt)
      have hexp_lt : θ * (K : ℝ) < ((K - a + 1 : ℕ) : ℝ) := by
        by_contra hnot
        have hge := not_lt.mp hnot
        have hpow_ge : (2 : ℝ) ^ ((K - a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (θ * (K : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
        linarith
      have hKa_ge : θ * (K : ℝ) - 1 < ((K - a : ℕ) : ℝ) := by
        have h1 : ((K - a + 1 : ℕ) : ℝ) = ((K - a : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith
      have hδ_exp : -δ * ((K - a : ℕ) : ℝ) ≤ -(θ * δ) * (K : ℝ) + δ := by nlinarith
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈
          (oddDyadicShell (K - a + 1)).filter (fun u : ℕ => (u : ℝ) ^ θ < (collatzOrbitMin u : ℝ)) := by
        intro n hn
        rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico,
          Set.mem_ofPred_eq] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_exc⟩, hvn⟩
        have hdvd_n : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
        have hu_odd : (n / 2 ^ a) % 2 = 1 := by
          rw [← hvn]; exact div_two_pow_v2_odd hn_pos
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd_n
        have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a := by
          have h1 : 2 ^ a * 2 ^ (K - a) ≤ 2 ^ a * (n / 2 ^ a) := by rw [← h2Ka, hn_eq]; exact hn_lo
          exact Nat.le_of_mul_le_mul_left h1 (by positivity)
        have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) := by
          have h1 : 2 ^ a * (n / 2 ^ a) < 2 ^ a * 2 ^ (K - a + 1) := by rw [hn_eq, ← h2Ka1]; exact hn_hi
          exact Nat.lt_of_mul_lt_mul_left h1
        have hu_le_n : n / 2 ^ a ≤ n := Nat.div_le_self n (2 ^ a)
        have hu_pow_le : ((n / 2 ^ a : ℕ) : ℝ) ^ θ ≤ (n : ℝ) ^ θ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu_le_n) hθ_pos.le
        have hmin_le : collatzOrbitMin n ≤ collatzOrbitMin (n / 2 ^ a) := by
          conv_lhs => rw [← hn_eq]
          exact collatzOrbitMin_pow2_mul_le a (n / 2 ^ a)
        have hu_exc : ((n / 2 ^ a : ℕ) : ℝ) ^ θ < (collatzOrbitMin (n / 2 ^ a) : ℝ) :=
          lt_of_le_of_lt hu_pow_le (lt_of_lt_of_le hn_exc (by exact_mod_cast hmin_le))
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
        simp only [Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_exc⟩
      have hinj : Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only [fiber] at hn₁ hn₂
        rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico,
          Set.mem_ofPred_eq] at hn₁ hn₂
        have hn₁_pos : 0 < n₁ := hn₁.1.2.1
        have hn₂_pos : 0 < n₂ := hn₂.1.2.1
        have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn₁_pos
        have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn₂_pos
        change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
        calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
          _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
          _ = n₂ := Nat.mul_div_cancel' hd₂
      have hcard_le : ((fiber a).card : ℝ) ≤
          (((oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
            (u : ℝ) ^ θ < (collatzOrbitMin u : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
      have hodd := hodd_bd (K - a)
      have hpow_δ : (2 : ℝ) ^ (-δ * ((K - a : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_exp
      calc ((fiber a).card : ℝ)
          ≤ C * (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ (-δ * ((K - a : ℕ) : ℝ)) := hcard_le.trans hodd
        _ ≤ C * (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) :=
            mul_le_mul_of_nonneg_left hpow_δ (mul_nonneg hC_nn (by positivity))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_pow : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    have hnat : ∑ a ∈ Finset.range (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ K := by
      have hsum_eq : ∑ a ∈ Finset.range (K + 1), 2 ^ (K - a) =
          ∑ b ∈ Finset.range (K + 1), 2 ^ b := by
        refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        · intro a ha; rw [Finset.mem_range] at ha; omega
        · intro b hb; rw [Finset.mem_range] at hb; omega
        · intro a _; rfl
      rw [hsum_eq]
      clear hsum_eq
      have hpow_sum : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1), 2 ^ b ≤ 2 * 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, pow_succ']
          omega
      exact hpow_sum K
    exact_mod_cast hnat
  have htot : ((dyadicShell Eθ K).card : ℝ) ≤
      C * (2 * (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) := by
    have hcard_le : ((dyadicShell Eθ K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      have h1 : (dyadicShell Eθ K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion_le
      exact_mod_cast h1
    calc ((dyadicShell Eθ K).card : ℝ)
        ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := hcard_le
      _ ≤ ∑ a ∈ Finset.range (K + 1), C * (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) :=
          Finset.sum_le_sum hfiber_bd
      _ = C * (∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a)) * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C * (2 * (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_pow hC_nn) (by positivity)
  have h2δ_le2 : (2 : ℝ) ^ δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ_le
  have hsplit : (2 : ℝ) ^ (-(θ * δ) * (K : ℝ) + δ) =
      (2 : ℝ) ^ (-(θ * δ) * (K : ℝ)) * (2 : ℝ) ^ δ := Real.rpow_add (by norm_num) _ _
  unfold dyadicShellDensity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  calc ((dyadicShell Eθ K).card : ℝ)
      ≤ C * (2 * (2 : ℝ) ^ K) * ((2 : ℝ) ^ (-(θ * δ) * (K : ℝ)) * (2 : ℝ) ^ δ) := by
        rwa [hsplit] at htot
    _ ≤ C * (2 * (2 : ℝ) ^ K) * ((2 : ℝ) ^ (-(θ * δ) * (K : ℝ)) * 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left h2δ_le2 (by positivity)
    _ = 4 * C * (2 : ℝ) ^ (-(θ * δ) * (K : ℝ)) * (2 : ℝ) ^ K := by ring

lemma good_slice_drop_and_window (m_odd m_drift : ℕ) (hm : 220 ≤ m_odd) (hmd : 16 ≤ m_drift) :
    let q := m_odd / 22
    let t := 10 * q
    let B := t / m_drift + 1
    2 * t + B ≤ m_odd - 2 ∧
    (∀ S ∈ Finset.Icc (2 * t - B) (2 * t + B), ∀ x ∈ oddDyadicShell (m_odd + 1),
      syrHalvingTuple t x ∈ goodDriftSlice t S B →
      let y := Nat.iterate syrOddStep t x
      let k_tgt := Nat.log 2 ((3 ^ t * 2 ^ m_odd) / 2 ^ S)
      (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) ∧
      m_odd / 2 ≤ k_tgt ∧
      2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd ∧
      y ∈ Finset.Ico (2 ^ k_tgt) (2 ^ (k_tgt + 3))) := by
  intro q t B
  have hB_le : B ≤ q + 1 := by
    have h1 : t / m_drift ≤ t / 16 := Nat.div_le_div_left hmd (by decide)
    dsimp [B, t] at h1 ⊢
    omega
  have h2tB : 2 * t + B ≤ m_odd - 2 := by
    dsimp [t, q] at hB_le ⊢
    omega
  refine ⟨h2tB, ?_⟩
  intro S hS x hx hgood y k_tgt
  rw [Finset.mem_Icc] at hS
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
  rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hgood
  rcases hgood with ⟨⟨hlen, _, _⟩, hsum_eq, hdrift⟩
  have hlen' : (syrHalvingTuple t x).length = t := hlen
  have hdrift' : ∀ j < (syrHalvingTuple t x).length, ((syrHalvingTuple t x).take j).sum ≤ 2 * j + B := by
    intro j hj
    rw [hlen'] at hj
    exact hdrift j hj
  have hC_lt := (syracuseTupleC_prefix_drift_archimedean_bound (syrHalvingTuple t x) B hdrift').2
  rw [hlen'] at hC_lt
  have h2B_lt_2m : 4 ^ t * 2 ^ B < 3 ^ t * 2 ^ m_odd := by
    have h4t : 4 ^ t = 2 ^ (2 * t) := by
      calc 4 ^ t = (2 ^ 2) ^ t := by norm_num
        _ = 2 ^ (2 * t) := by rw [← pow_mul]
    have hpow2_lt : 2 ^ (2 * t + B) < 2 ^ m_odd :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have h3t_pos : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    calc 4 ^ t * 2 ^ B = 2 ^ (2 * t + B) := by rw [h4t, ← pow_add]
      _ < 2 ^ m_odd := hpow2_lt
      _ = 1 * 2 ^ m_odd := (one_mul _).symm
      _ ≤ 3 ^ t * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_pos
  have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1
  have haff := syracuse_word_affine_identity t x hx_pos
  rw [hsum_eq] at haff
  have h3_10_hi : (3 ^ 10 : ℕ) < 2 ^ 16 := by decide
  have h3_10_lo : (2 ^ 15 : ℕ) < 3 ^ 10 := by decide
  have h3t_hi : 3 ^ t ≤ 2 ^ (16 * q) := by
    dsimp [t]
    calc 3 ^ (10 * q) = (3 ^ 10) ^ q := by rw [pow_mul]
      _ ≤ (2 ^ 16) ^ q := Nat.pow_le_pow_left h3_10_hi.le q
      _ = 2 ^ (16 * q) := by rw [← pow_mul]
  have h3t_lo : 2 ^ (15 * q) ≤ 3 ^ t := by
    dsimp [t]
    calc 2 ^ (15 * q) = (2 ^ 15) ^ q := by rw [pow_mul]
      _ ≤ (3 ^ 10) ^ q := Nat.pow_le_pow_left h3_10_lo.le q
      _ = 3 ^ (10 * q) := by rw [← pow_mul]
  have h2Sy_lt : 2 ^ S * y < 3 * (3 ^ t * 2 ^ m_odd) := by
    have h3x_lt : 3 ^ t * x < 3 ^ t * (2 * 2 ^ m_odd) := by
      have h2m1 : 2 ^ (m_odd + 1) = 2 * 2 ^ m_odd := by rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left (by rw [← h2m1]; exact hx.1.2) (by positivity)
    calc 2 ^ S * y = 3 ^ t * x + syracuseTupleC (syrHalvingTuple t x) := haff
      _ < 3 ^ t * (2 * 2 ^ m_odd) + 4 ^ t * 2 ^ B := Nat.add_lt_add h3x_lt hC_lt
      _ < 3 ^ t * (2 * 2 ^ m_odd) + 3 ^ t * 2 ^ m_odd := Nat.add_lt_add_left h2B_lt_2m _
      _ = 3 * (3 ^ t * 2 ^ m_odd) := by ring
  have hy_lt_nat : y < 2 ^ (m_odd - 4 * q + B + 2) := by
    have hS1 : 20 * q - B ≤ S := by dsimp only [t] at hS; omega
    have h2S_ge : 2 ^ (20 * q - B) ≤ 2 ^ S :=
      Nat.pow_le_pow_right (by decide) hS1
    have hB_lt_20q : B ≤ 20 * q := by
      dsimp [q] at hB_le ⊢
      omega
    have hmul_lt : 2 ^ (20 * q - B) * y < 2 ^ (20 * q - B) * 2 ^ (m_odd - 4 * q + B + 2) := by
      calc 2 ^ (20 * q - B) * y ≤ 2 ^ S * y := Nat.mul_le_mul_right y h2S_ge
        _ < 3 * (3 ^ t * 2 ^ m_odd) := h2Sy_lt
        _ < 4 * (2 ^ (16 * q) * 2 ^ m_odd) := by
            have h1 : 3 ^ t * 2 ^ m_odd ≤ 2 ^ (16 * q) * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_hi
            have hpos_m : 0 < 2 ^ (16 * q) * 2 ^ m_odd := by positivity
            omega
        _ = 2 ^ (m_odd + 16 * q + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
            congr 1; omega
        _ = 2 ^ (20 * q - B) * 2 ^ (m_odd - 4 * q + B + 2) := by
            rw [← pow_add]
            congr 1
            dsimp [q] at hB_le ⊢
            omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hy_lt_real : (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) := by
    have h9 : 10 * (m_odd - 4 * q + B + 2) ≤ 9 * m_odd := by
      dsimp [q] at hB_le ⊢
      omega
    have hleR : ((m_odd - 4 * q + B + 2 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * (m_odd : ℝ) := by
      have h9R : (10 : ℝ) * ((m_odd - 4 * q + B + 2 : ℕ) : ℝ) ≤ 9 * (m_odd : ℝ) := by exact_mod_cast h9
      linarith
    have h2_lt : (y : ℝ) < (2 : ℝ) ^ (m_odd - 4 * q + B + 2) := by exact_mod_cast hy_lt_nat
    have hpow : (2 : ℝ) ^ (m_odd - 4 * q + B + 2) ≤ (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hleR
    exact lt_of_lt_of_le h2_lt hpow
  have hdiv_ge : 2 ^ (m_odd / 2) ≤ (3 ^ t * 2 ^ m_odd) / 2 ^ S := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hS2 : S ≤ 20 * q + B := by dsimp only [t] at hS; omega
    have h2S_le : 2 ^ S ≤ 2 ^ (20 * q + B) :=
      Nat.pow_le_pow_right (by decide) hS2
    have h2m2 : m_odd / 2 + (20 * q + B) ≤ 15 * q + m_odd := by
      dsimp [q] at hB_le ⊢
      omega
    calc 2 ^ (m_odd / 2) * 2 ^ S ≤ 2 ^ (m_odd / 2) * 2 ^ (20 * q + B) :=
          Nat.mul_le_mul_left _ h2S_le
      _ = 2 ^ (m_odd / 2 + (20 * q + B)) := by rw [← pow_add]
      _ ≤ 2 ^ (15 * q + m_odd) := Nat.pow_le_pow_right (by decide) h2m2
      _ = 2 ^ (15 * q) * 2 ^ m_odd := by rw [pow_add]
      _ ≤ 3 ^ t * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_lo
  have h2m2_pos : 0 < 2 ^ (m_odd / 2) := by positivity
  have hq_pos : 0 < (3 ^ t * 2 ^ m_odd) / 2 ^ S := lt_of_lt_of_le h2m2_pos hdiv_ge
  have hktgt_ge : m_odd / 2 ≤ k_tgt :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hq_pos.ne').mpr hdiv_ge
  have hk2S_le : 2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd := by
    have h1 : 2 ^ k_tgt ≤ (3 ^ t * 2 ^ m_odd) / 2 ^ S :=
      Nat.pow_log_le_self 2 hq_pos.ne'
    exact (Nat.le_div_iff_mul_le (by positivity)).mp h1
  have hy_mem : y ∈ Finset.Ico (2 ^ k_tgt) (2 ^ (k_tgt + 3)) := by
    have hlt_log1 : (3 ^ t * 2 ^ m_odd) / 2 ^ S < 2 ^ (k_tgt + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hlt_num : 3 ^ t * 2 ^ m_odd < 2 ^ S * 2 ^ (k_tgt + 1) := by
      have hdm := Nat.div_add_mod (3 ^ t * 2 ^ m_odd) (2 ^ S)
      have hmod : (3 ^ t * 2 ^ m_odd) % 2 ^ S < 2 ^ S := Nat.mod_lt _ (by positivity)
      nlinarith
    have hy_lo : 2 ^ k_tgt ≤ y := by
      have hx_lo' : 2 ^ m_odd ≤ x := by simpa only [Nat.add_sub_cancel] using hx.1.1
      have hmul : 2 ^ S * 2 ^ k_tgt ≤ 2 ^ S * y := by
        calc 2 ^ S * 2 ^ k_tgt = 2 ^ k_tgt * 2 ^ S := by ring
          _ ≤ 3 ^ t * 2 ^ m_odd := hk2S_le
          _ ≤ 3 ^ t * x := Nat.mul_le_mul_left _ hx_lo'
          _ ≤ 3 ^ t * x + syracuseTupleC (syrHalvingTuple t x) := Nat.le_add_right _ _
          _ = 2 ^ S * y := haff.symm
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hy_hi : y < 2 ^ (k_tgt + 3) := by
      have hmul : 2 ^ S * y < 2 ^ S * 2 ^ (k_tgt + 3) := by
        calc 2 ^ S * y < 3 * (3 ^ t * 2 ^ m_odd) := h2Sy_lt
          _ < 4 * (2 ^ S * 2 ^ (k_tgt + 1)) := by nlinarith
          _ = 2 ^ S * 2 ^ (k_tgt + 3) := by
              rw [show k_tgt + 3 = (k_tgt + 1) + 2 by omega, pow_add]
              norm_num; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact Finset.mem_Ico.mpr ⟨hy_lo, hy_hi⟩
  exact ⟨hy_lt_real, hktgt_ge, hk2S_le, hy_mem⟩

private lemma nat_le_two_pow_half (u : ℕ) (hu : 6 ≤ u) : u ≤ 2 ^ (u / 2) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hsmall : u ≤ 7
    · interval_cases u <;> decide
    · have hu_ge8 : 8 ≤ u := by omega
      have hprev : 6 ≤ u - 2 := by omega
      have ih_prev := ih (u - 2) (by omega) hprev
      have hdiv : u / 2 = (u - 2) / 2 + 1 := by omega
      rw [hdiv, pow_succ', Nat.two_mul]
      have hge3 : 3 ≤ 2 ^ ((u - 2) / 2) := by omega
      omega

private lemma rpow_neg_div_pow_le {A B : ℕ} (hAB : A ≤ B) (K : ℕ) :
    (2 : ℝ) ^ (-(K : ℝ) / (2 ^ A : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ) / (2 ^ B : ℝ)) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hpow : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ B := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hAB
  have h1 : (K : ℝ) / (2 ^ B : ℝ) ≤ (K : ℝ) / (2 ^ A : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by positivity) hpow
  rw [neg_div, neg_div]
  exact neg_le_neg h1

lemma rpow_neg_div_nat_pow_le {A B : ℕ} (hAB : A ≤ B) (K : ℕ) :
    (2 : ℝ) ^ (-(K : ℝ) / ((2 ^ A : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ) / ((2 ^ B : ℕ) : ℝ)) := by
  push_cast
  exact rpow_neg_div_pow_le hAB K

lemma odd_base_case_decay (m : ℕ) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
      (2 ^ 16 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) := by
  by_cases hm : m < 2 ^ 18
  · have hcard : ((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card ≤ 2 ^ m := by
      have h1 : ((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card ≤ (oddDyadicShell (m + 1)).card :=
        Finset.card_filter_le _ _
      have h2 : (oddDyadicShell (m + 1)).card ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := by
        rw [oddDyadicShell, Nat.add_sub_cancel]
        exact Finset.card_filter_le _ _
      have h3 : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Ico, pow_succ', Nat.two_mul, Nat.add_sub_cancel]
      exact le_trans h1 (le_trans h2 h3.le)
    have hpow_ge : (1 : ℝ) ≤ (2 ^ 16 : ℝ) * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) := by
      have hm_exp : (-16 : ℝ) ≤ -(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ) := by
        have hm_R : (m : ℝ) ≤ (2 ^ 18 : ℝ) := by exact_mod_cast hm.le
        norm_num
        linarith
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_exp
      have hprod : (2 ^ 16 : ℝ) * (2 : ℝ) ^ (-16 : ℝ) = 1 := by
        rw [show (2 ^ 16 : ℝ) = (2 : ℝ) ^ (16 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        norm_num
      linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 ^ 16 : ℝ))]
    calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ => (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card : ℝ)
        ≤ (2 : ℝ) ^ m := by exact_mod_cast hcard
      _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ m * ((2 ^ 16 : ℝ) * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = (2 ^ 16 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) := by ring
  · have hm_ge : 2 ^ 18 ≤ m := Nat.not_lt.mp hm
    let q := m / 22
    let t := 10 * q
    let B := t / 16 + 1
    have hwin := good_slice_drop_and_window m 16 (by omega) le_rfl
    have hsub :
        (oddDyadicShell (m + 1)).filter (fun u : ℕ => (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ)) ⊆
          (oddDyadicShell (m + 1)).filter (fun u =>
            ¬ ∃ S ∈ Finset.Icc (2 * t - B) (2 * t + B), syrHalvingTuple t u ∈ goodDriftSlice t S B) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rintro ⟨S, hS, hgood⟩
      have hx_mem := hx.1
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx_mem
      have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_mem.1.1
      have hy_lt := (hwin.2 S hS x hx.1 hgood).1
      have hmin_le : collatzOrbitMin x ≤ Nat.iterate syrOddStep t x :=
        (collatzOrbitMin_syrOddStep_and_pow2_dominance x t 0).2.2.2 hx_pos hx_mem.2 |>.2.1
      have hpow_le : (2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ)) ≤ (x : ℝ) ^ (9 / 10 : ℝ) := by
        have h1 : (2 : ℝ) ^ m ≤ (x : ℝ) := by exact_mod_cast hx_mem.1.1
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ)] at h2
        exact h2
      have hmin_R : (collatzOrbitMin x : ℝ) ≤ ((Nat.iterate syrOddStep t x : ℕ) : ℝ) := Nat.cast_le.mpr hmin_le
      linarith [hx.2]
    have hchern := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail m t 16 (by omega)
      (by decide) (le_trans hwin.1 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m))
    have hcard_le : (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
        ((oddDyadicShell (m + 1)).card : ℝ) * (((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * 16))) := by
      have hcl : (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
          (((oddDyadicShell (m + 1)).filter (fun u =>
            ¬ ∃ S ∈ Finset.Icc (2 * t - B) (2 * t + B), syrHalvingTuple t u ∈ goodDriftSlice t S B)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans hcl (by convert hchern)
    have hs_ge : m / 8192 ≤ B / (8 * 16) := by
      dsimp [B, t, q]
      omega
    have hm_div : m / 16384 + m / 16384 ≤ m / 8192 := by omega
    have hu6 : 6 ≤ m / 16384 := by omega
    have hnat_u := nat_le_two_pow_half (m / 16384) hu6
    have hm_le_pow : 2 * m ≤ 2 ^ 15 * 2 ^ (m / 16384) := by
      have hm_small : m ≤ 2 ^ 15 * (m / 16384) := by omega
      have hm_s' : m ≤ 2 ^ 14 * 2 * (m / 16384) := hm_small
      calc 2 * m ≤ 2 ^ 15 * (2 * (m / 16384)) := by omega
        _ = 2 ^ 15 * (2 * (m / 16384)) := rfl
        _ ≤ 2 ^ 15 * (2 * 2 ^ ((m / 16384) / 2)) := by
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hnat_u)
        _ ≤ 2 ^ 15 * (2 ^ 1 * 2 ^ ((m / 16384) / 2)) := by simp
        _ = 2 ^ 15 * 2 ^ ((m / 16384) / 2 + 1) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ 15 * 2 ^ (m / 16384) := by
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have ht2_le : t + 2 ≤ m := by dsimp [t, q]; omega
    have hshell_le : (oddDyadicShell (m + 1)).card ≤ 2 ^ m := by
      rw [oddDyadicShell_card_local (by omega)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hnum_le : ((t + 2 : ℕ) : ℝ) ≤ (2 ^ 15 : ℝ) * (2 : ℝ) ^ (m / 16384) := by
      exact_mod_cast le_trans ht2_le (le_trans (by omega : m ≤ 2 * m) hm_le_pow)
    have hden_ge : (2 : ℝ) ^ (m / 16384 + m / 16384) ≤ (2 : ℝ) ^ (B / (8 * 16)) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide) (le_trans hm_div hs_ge) :
        2 ^ (m / 16384 + m / 16384) ≤ 2 ^ (B / (8 * 16)))
    have hratio : ((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * 16)) ≤
        (2 ^ 15 : ℝ) / (2 : ℝ) ^ (m / 16384) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((t + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m / 16384)
          ≤ ((2 ^ 15 : ℝ) * (2 : ℝ) ^ (m / 16384)) * (2 : ℝ) ^ (m / 16384) :=
            mul_le_mul_of_nonneg_right hnum_le (by positivity)
        _ = (2 ^ 15 : ℝ) * (2 : ℝ) ^ (m / 16384 + m / 16384) := by rw [pow_add]; ring
        _ ≤ (2 ^ 15 : ℝ) * (2 : ℝ) ^ (B / (8 * 16)) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hinv_pow : (1 : ℝ) / (2 : ℝ) ^ (m / 16384) ≤ 2 * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) := by
      have hm_exp : (1 : ℝ) / (2 ^ 14 : ℕ) * (m : ℝ) - 1 ≤ ((m / 16384 : ℕ) : ℝ) := by
        have hm_div_eq : (m / 16384) * 16384 + m % 16384 = m := by
          rw [mul_comm]; exact Nat.div_add_mod m 16384
        have hm_mod : m % 16384 < 16384 := Nat.mod_lt m (by decide)
        have hm_R : ((m / 16384 : ℕ) : ℝ) * 16384 + 16384 ≥ (m : ℝ) := by
          have : (m / 16384) * 16384 + 16384 ≥ m := by omega
          exact_mod_cast this
        norm_num
        linarith
      have hpow_ge : (2 : ℝ) ^ ((1 : ℝ) / (2 ^ 14 : ℕ) * (m : ℝ) - 1) ≤ (2 : ℝ) ^ (m / 16384) := by
        rw [← Real.rpow_natCast (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_exp
      have hsub_eq : (2 : ℝ) ^ ((1 : ℝ) / (2 ^ 14 : ℕ) * (m : ℝ) - 1) =
          (2 : ℝ) ^ ((1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) / 2 := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      rw [hsub_eq] at hpow_ge
      have hinv := one_div_le_one_div_of_le (by positivity) hpow_ge
      have hrneg : (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) =
          1 / (2 : ℝ) ^ ((1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) := by
        rw [neg_mul, Real.rpow_neg (by norm_num), ← one_div]
      rw [hrneg]
      calc (1 : ℝ) / (2 : ℝ) ^ (m / 16384)
          ≤ 1 / ((2 : ℝ) ^ ((1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) / 2) := hinv
        _ = 2 * (1 / (2 : ℝ) ^ ((1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ))) := by ring
    calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ => (u : ℝ) ^ (9 / 10 : ℝ) < (collatzOrbitMin u : ℝ))).card : ℝ)
        ≤ ((oddDyadicShell (m + 1)).card : ℝ) * (((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * 16))) := hcard_le
      _ ≤ (2 : ℝ) ^ m * ((2 ^ 15 : ℝ) / (2 : ℝ) ^ (m / 16384)) :=
          mul_le_mul (by exact_mod_cast hshell_le) hratio (by positivity) (by positivity)
      _ = (2 ^ 15 : ℝ) * (2 : ℝ) ^ m * ((1 : ℝ) / (2 : ℝ) ^ (m / 16384)) := by ring
      _ ≤ (2 ^ 15 : ℝ) * (2 : ℝ) ^ m * (2 * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_pow (by positivity)
      _ = (2 ^ 16 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ)) := by ring

private lemma two_pow_three_mul_add_four_ge (L : ℕ) (hL : 16 ≤ L) :
    3 * L + 4 ≤ 2 ^ (L - 6) := by
  have h1 : 3 * L + 4 ≤ 4 * L := by omega
  have hL6 : 10 ≤ L - 6 := by omega
  have h3L : 4 * (L - 6 + 6) ≤ 2 ^ (L - 6) := by
    induction L, hL using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk6 : k + 1 - 6 = (k - 6) + 1 := by omega
      rw [hk6, pow_succ', Nat.two_mul]
      omega
  have heq : 4 * (L - 6 + 6) = 4 * L := by omega
  omega

lemma odd_slice_exp_lin (m B : ℕ) (hm : 220 ≤ m) (hB : B ≤ m / 22 + 1) :
    m / 2 + (20 * (m / 22) + B) ≤ 15 * (m / 22) + m := by
  omega

private lemma four_mul_add_22_le_pow (L : ℕ) (hL : 16 ≤ L) :
    4 * L + 22 ≤ 2 ^ (L - 6) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 6 = (k - 6) + 1 by omega, pow_succ', Nat.two_mul]
    omega

private lemma u_exp_step (L u : ℕ) (h1 : 4 * L + 22 ≤ u) :
    2 * L + 11 + u / 2 ≤ u := by
  omega

lemma icc_card_le_m (m B : ℕ) (hm : 220 ≤ m) (hB : B ≤ m / 22 + 1) :
    2 * B + 1 ≤ m := by
  omega

lemma m_le_rpow_two_pow (L m : ℕ) (hL16 : 16 ≤ L) (hm_ge : 2 ^ (3 * L + 4) ≤ m) :
    (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ)) := by
  have hm_kill : (m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ)) := by
    let u := m / 2 ^ (2 * L + 10)
    have hu_ge : 2 ^ (L - 6) ≤ u := by
      have hexp_eq : 3 * L + 4 = (L - 6) + (2 * L + 10) :=
        (fun L' (_ : 16 ≤ L') => by omega) L hL16
      have hm1 : 2 ^ (3 * L + 4) = 2 ^ (L - 6) * 2 ^ (2 * L + 10) := by
        rw [hexp_eq, pow_add]
      rw [hm1] at hm_ge
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hm_ge
    have hu_6 : 6 ≤ u := by
      have h1 : 2 ^ 10 ≤ 2 ^ (L - 6) :=
        Nat.pow_le_pow_right (by decide) ((fun L' (_ : 16 ≤ L') => by omega) L hL16)
      have h6 : 6 ≤ 2 ^ 10 := by decide
      exact le_trans (le_trans h6 h1) hu_ge
    have hu_lt_m : m ≤ 2 ^ (2 * L + 11) * u := by
      have hdiv : 2 ^ (2 * L + 10) * u + m % 2 ^ (2 * L + 10) = m :=
        Nat.div_add_mod m (2 ^ (2 * L + 10))
      have hmod := Nat.mod_lt m (by positivity : 0 < 2 ^ (2 * L + 10))
      have h211 : 2 ^ (2 * L + 11) = 2 * 2 ^ (2 * L + 10) := by rw [pow_succ']
      have hu_pos : 1 ≤ u := le_trans (by decide : 1 ≤ 6) hu_6
      calc m = 2 ^ (2 * L + 10) * u + m % 2 ^ (2 * L + 10) := hdiv.symm
        _ ≤ 2 ^ (2 * L + 10) * u + 2 ^ (2 * L + 10) * 1 := by
            rw [mul_one]
            exact Nat.add_le_add_left hmod.le _
        _ ≤ 2 ^ (2 * L + 10) * u + 2 ^ (2 * L + 10) * u :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hu_pos) _
        _ = 2 ^ (2 * L + 11) * u := by rw [h211]; ring
    have hu2 : u ≤ 2 ^ (u / 2) := nat_le_two_pow_half u hu_6
    have hnat_m : m ≤ 2 ^ u := by
      have h3Lu : 2 * L + 11 + u / 2 ≤ u :=
        u_exp_step L u (le_trans (four_mul_add_22_le_pow L hL16) hu_ge)
      calc m ≤ 2 ^ (2 * L + 11) * u := hu_lt_m
        _ ≤ 2 ^ (2 * L + 11) * 2 ^ (u / 2) := Nat.mul_le_mul_left _ hu2
        _ = 2 ^ (2 * L + 11 + u / 2) := by rw [← pow_add]
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) h3Lu
    have hu_R : (u : ℝ) ≤ (m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ) := by
      have h1 : u * 2 ^ (2 * L + 10) ≤ m := Nat.div_mul_le_self m (2 ^ (2 * L + 10))
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
    have h2m : (m : ℝ) ≤ (2 : ℝ) ^ u := by exact_mod_cast hnat_m
    have h2u : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) u]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_R
    exact h2m.trans h2u
  have hsplit_exp : (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) + (m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ) ≤
      -(m : ℝ) / ((2 ^ (3 * L) : ℕ) : ℝ) := by
    have h210 : ((2 ^ (2 * L + 10) : ℕ) : ℝ) = 2 * ((2 ^ (2 * L + 9) : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    have hle_exp : 2 * L + 10 ≤ 3 * L := by omega
    have h1 : (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) + (m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ) =
        -(m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ) := by
      rw [h210]; ring
    have h2 : -(m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ) ≤ -(m : ℝ) / ((2 ^ (3 * L) : ℕ) : ℝ) := by
      have hpow : ((2 ^ (2 * L + 10) : ℕ) : ℝ) ≤ ((2 ^ (3 * L) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hle_exp)
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hpow
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    linarith
  have h1 : (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right hm_kill (by positivity)
  have h2 : (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ)) *
      (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ) + (m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num), add_comm]
  have h3 : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ) + (m : ℝ) / ((2 ^ (2 * L + 10) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (3 * L) : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hsplit_exp
  have h4 : -(m : ℝ) / ((2 ^ (3 * L) : ℕ) : ℝ) = -(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ) := by ring
  rw [h4] at h3
  exact h1.trans (h2.trans_le h3)

end PostTaoBridge.SubpolynomialNaturalDensityRelay

/- APAF Bioinformatics | EvenToOddShellAndBaseRelay.lean | Approved | 2026-12-06 -/
