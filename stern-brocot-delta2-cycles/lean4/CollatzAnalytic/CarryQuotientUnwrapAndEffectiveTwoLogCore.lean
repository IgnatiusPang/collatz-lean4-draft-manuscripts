/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase
import CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore
import CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore

/-!
# Carry-Quotient Unwrapping, Linear Collision Reduction, Ballot Monotonicity, & Effective Two-Log Core (`#586`)

Packages the four unconditional (`0`-premise) structural theorems of
`WALL1_CORE_CARRY_QUOTIENT_UNWRAP_AND_EFFECTIVE_TWOLOG_PLAN_20261218.md` (paired with `DE-0211`):

1. **Elementary `11`-Prefix Injection & Bipartite Survival Monotonicity (`Base`):**
   `Fib(B_{P,M}) ↪ C_{2P+2, M+2}` without Stirling asymptotics and exact completion survival
   monotonicity `ψ(s, j) ≤ ψ(s, j + 1)`.
2. **Effective Iterated `3`-Adic Two-Log Loud-Step Divergence:**
   Any multiplicative quiet-slab growth cap `j b + 1 ≤ Λ * (j a + 1)` iterates geometrically
   across `R` loud steps to `j (s_lo + d) + 1 ≤ (3 * Λ)^(R + 1) * (j s_lo + 1)`, forcing
   effective growth `R = Ω(log B / log log B)` without Ridout ineffectiveness.
3. **Carry-Quotient Collision Unwrapping & Exact Parseval Subset-Sum Formula:**
   Eliminates `mod 3^M` wrap-around, trapezoids, and `h`-tails at purely polynomial cost
   `(N_cap + 1)^2`, proving the exact `Z / 2^k Z` cosine-squared Parseval collision identity
   on every swap fibre `skelSwapChoices σ`.
4. **End-to-End Unwrapped Continuation Counting Reduction:**
   Unconditionally bounds `(∑ σ ∈ B_set, |E_k hits in Fib(σ)|)^2` by
   `(P + 1)^2 * |E_k| * (∑ 2^N₁) * ∑ 2^N₁ * Coll_lin(σ, k)`.
-/

namespace CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore

noncomputable section

open scoped BigOperators Classical
open Real Complex
open CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase
open CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
open CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase

/-! ## 1. Effective Iterated `p`-Adic Two-Log Loud-Step Divergence -/

private lemma loud_filter_sub_max {s_lo d : ℕ} {isLoud : ℕ → Bool}
    {s_last : ℕ} (hs_lo : s_lo ≤ s_last) (hs_hi : s_last < s_lo + d)
    (hloud : isLoud s_last = true) :
    ((Finset.Ico s_lo s_last).filter (fun s => isLoud s = true)).card + 1 ≤
      ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card := by
  let S₁ := (Finset.Ico s_lo s_last).filter (fun s => isLoud s = true)
  let S₂ := (Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)
  have hsub : insert s_last S₁ ⊆ S₂ := by
    intro s hs
    rw [Finset.mem_insert] at hs
    rw [Finset.mem_filter, Finset.mem_Ico]
    rcases hs with rfl | hs
    · exact ⟨⟨hs_lo, hs_hi⟩, hloud⟩
    · rw [Finset.mem_filter, Finset.mem_Ico] at hs
      exact ⟨⟨hs.1.1, hs.1.2.trans hs_hi⟩, hs.2⟩
  have hnin : s_last ∉ S₁ := by
    simp [S₁]
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnin] at hc

/-- **Pillar 2 Effective Geometric Two-Log Loud-Step Bound:**
If consecutive step jumps obey `j t ≤ j (t + 1) ≤ j t + 2` and every contiguous quiet interval
`[a, b] ⊆ [s_lo, s_lo + d]` satisfies `j b + 1 ≤ Λ * (j a + 1)` (`1 ≤ Λ`), then
`j (s_lo + d) + 1 ≤ (3 * Λ)^(R + 1) * (j s_lo + 1)` where `R` counts loud steps in `[s_lo, s_lo + d)`.
When `2 ≤ Λ`, this yields the explicit real logarithmic lower bound on `R`. -/
theorem iterated_padic_two_log_forces_loud_steps
    {s_lo Λ : ℕ} (hΛ : 2 ≤ Λ) (j : ℕ → ℕ) (isLoud : ℕ → Bool)
    (hstep : ∀ t : ℕ, s_lo ≤ t → j t ≤ j (t + 1) ∧ j (t + 1) ≤ j t + 2)
    (d : ℕ)
    (hquiet : ∀ a b : ℕ, s_lo ≤ a → a ≤ b → b ≤ s_lo + d →
      (∀ t : ℕ, a ≤ t → t < b → isLoud t = false) → j b + 1 ≤ Λ * (j a + 1)) :
    let R := ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card
    j (s_lo + d) + 1 ≤ (3 * Λ) ^ (R + 1) * (j s_lo + 1) ∧
      Real.log (((j (s_lo + d) + 1 : ℕ) : ℝ) / ((j s_lo + 1 : ℕ) : ℝ)) /
        Real.log (3 * (Λ : ℝ)) - 1 ≤ (R : ℝ) := by
  have hgeom : ∀ (d' : ℕ),
      (∀ a b : ℕ, s_lo ≤ a → a ≤ b → b ≤ s_lo + d' →
        (∀ t : ℕ, a ≤ t → t < b → isLoud t = false) → j b + 1 ≤ Λ * (j a + 1)) →
      j (s_lo + d') + 1 ≤
        (3 * Λ) ^ (((Finset.Ico s_lo (s_lo + d')).filter (fun s => isLoud s = true)).card + 1) *
          (j s_lo + 1) := by
    intro d'
    induction d' using Nat.strongRecOn with
    | ind d' ih =>
        intro hq'
        let L := (Finset.Ico s_lo (s_lo + d')).filter (fun s => isLoud s = true)
        by_cases hne : L.Nonempty
        · let s_last : ℕ := L.max' hne
          have hs_mem : s_last ∈ L := Finset.max'_mem L hne
          have hs_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hs_mem).1
          have hloud : isLoud s_last = true := (Finset.mem_filter.mp hs_mem).2
          have hd_sub : s_last - s_lo < d' := by omega
          have hq_sub : ∀ a b : ℕ, s_lo ≤ a → a ≤ b → b ≤ s_lo + (s_last - s_lo) →
              (∀ t : ℕ, a ≤ t → t < b → isLoud t = false) → j b + 1 ≤ Λ * (j a + 1) := by
            intro a b ha hab hb ht
            exact hq' a b ha hab (by omega) ht
          have hih := ih (s_last - s_lo) hd_sub hq_sub
          have hs_eq : s_lo + (s_last - s_lo) = s_last := by omega
          rw [hs_eq] at hih
          have htail_quiet : ∀ t : ℕ, s_last + 1 ≤ t → t < s_lo + d' → isLoud t = false := by
            intro t ht1 ht2
            by_contra htrue
            have ht_eq : isLoud t = true := Bool.eq_true_of_not_eq_false htrue
            have hmem : t ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ht2⟩, ht_eq⟩
            have hle : t ≤ s_last := Finset.le_max' L t hmem
            omega
          have htail := hq' (s_last + 1) (s_lo + d') (by omega) (by omega) le_rfl htail_quiet
          have hjump : j (s_last + 1) + 1 ≤ 3 * (j s_last + 1) := by
            have := (hstep s_last hs_ico.1).2
            omega
          have hcard_le := loud_filter_sub_max hs_ico.1 hs_ico.2 hloud
          have h3L_pos : 1 ≤ 3 * Λ := by omega
          have hpow_le : (3 * Λ) ^
              (((Finset.Ico s_lo s_last).filter (fun s => isLoud s = true)).card + 1) ≤
              (3 * Λ) ^ L.card := Nat.pow_le_pow_right h3L_pos hcard_le
          have hprev : j s_last + 1 ≤ (3 * Λ) ^ L.card * (j s_lo + 1) :=
            hih.trans (Nat.mul_le_mul_right _ hpow_le)
          calc j (s_lo + d') + 1 ≤ Λ * (j (s_last + 1) + 1) := htail
            _ ≤ Λ * (3 * (j s_last + 1)) := Nat.mul_le_mul_left _ hjump
            _ = (3 * Λ) * (j s_last + 1) := by ring
            _ ≤ (3 * Λ) * ((3 * Λ) ^ L.card * (j s_lo + 1)) := Nat.mul_le_mul_left _ hprev
            _ = (3 * Λ) ^ (L.card + 1) * (j s_lo + 1) := by rw [pow_succ']; ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hcard0 : L.card = 0 := by rw [hne, Finset.card_empty]
          have hall_quiet : ∀ t : ℕ, s_lo ≤ t → t < s_lo + d' → isLoud t = false := by
            intro t ht1 ht2
            by_contra htrue
            have ht_eq : isLoud t = true := Bool.eq_true_of_not_eq_false htrue
            have hmem : t ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, ht_eq⟩
            rw [hne] at hmem
            exact Finset.notMem_empty t hmem
          have hq0 := hq' s_lo (s_lo + d') le_rfl (by omega) le_rfl hall_quiet
          rw [hcard0]
          calc j (s_lo + d') + 1 ≤ Λ * (j s_lo + 1) := hq0
            _ ≤ (3 * Λ) ^ (0 + 1) * (j s_lo + 1) := by
                rw [zero_add, pow_one]
                exact Nat.mul_le_mul_right _ (by omega)
  have hmain := hgeom d hquiet
  refine ⟨hmain, ?_⟩
  let R := ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card
  have hmain_r : ((j (s_lo + d) + 1 : ℕ) : ℝ) ≤
      (3 * (Λ : ℝ)) ^ (R + 1) * ((j s_lo + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmain
  have hjs_pos : (0 : ℝ) < ((j s_lo + 1 : ℕ) : ℝ) := by positivity
  have hjd_pos : (0 : ℝ) < ((j (s_lo + d) + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ((j (s_lo + d) + 1 : ℕ) : ℝ) / ((j s_lo + 1 : ℕ) : ℝ) ≤ (3 * (Λ : ℝ)) ^ (R + 1) :=
    (div_le_iff₀ hjs_pos).mpr hmain_r
  have hlog3L : 0 < Real.log (3 * (Λ : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
    linarith
  have hlog_le := Real.log_le_log (div_pos hjd_pos hjs_pos) hdiv
  rw [Real.log_pow] at hlog_le
  have hdiv_log :
      Real.log (((j (s_lo + d) + 1 : ℕ) : ℝ) / ((j s_lo + 1 : ℕ) : ℝ)) /
        Real.log (3 * (Λ : ℝ)) ≤ ((R + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hlog3L).mpr hlog_le
  have hcast_r : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
  change Real.log (((j (s_lo + d) + 1 : ℕ) : ℝ) / ((j s_lo + 1 : ℕ) : ℝ)) /
      Real.log (3 * (Λ : ℝ)) - 1 ≤ (R : ℝ)
  linarith [hdiv_log, hcast_r]

/-! ## 2. Carry-Quotient Collision Unwrapping & Exact Parseval Subset-Sum Formula -/

/-- **Pillar 3a Carry-Quotient Collision Unwrapping:**
If `g i + q i * Q = f i` with bounded quotients `q i ≤ N_cap` on `I`, then wrapping modulo `Q`
increases `Z / K Z` collision energy by at most a polynomial factor `(N_cap + 1)^2`. -/
theorem fiber_wrapped_collision_le_sq_linear_collision {α : Type*} (I : Finset α)
    {Q K N_cap : ℕ} (hK : 1 ≤ K) (g f q : α → ℕ)
    (hq : ∀ i ∈ I, q i ≤ N_cap ∧ g i + q i * Q = f i) :
    ∑ u ∈ Finset.range K, ((I.filter fun i => g i % K = u).card : ℝ) ^ 2 ≤
      ((N_cap + 1 : ℝ) ^ 2) *
        ∑ v ∈ Finset.range K, ((I.filter fun i => f i % K = v).card : ℝ) ^ 2 := by
  have hK_pos : 0 < K := by omega
  have hpt : ∀ u ∈ Finset.range K,
      ((I.filter fun i => g i % K = u).card : ℝ) ^ 2 ≤
        (N_cap + 1 : ℝ) *
          ∑ qv ∈ Finset.range (N_cap + 1),
            ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) ^ 2 := by
    intro u _hu
    have hpart : (I.filter fun i => g i % K = u).card =
        ∑ qv ∈ Finset.range (N_cap + 1),
          (I.filter fun i => g i % K = u ∧ q i = qv).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro ⟨hiI, hgu⟩
          exact ⟨q i, Nat.lt_succ_of_le (hq i hiI).1, hiI, hgu, rfl⟩
        · rintro ⟨qv, _, hiI, hgu, _⟩
          exact ⟨hiI, hgu⟩
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1 hi2
        exact hne (hi1.2.2.symm.trans hi2.2.2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N_cap + 1))
      (fun _ => (1 : ℝ))
      (fun qv => ((I.filter fun i => g i % K = u ∧ q i = qv).card : ℝ))
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
      Nat.cast_add, Nat.cast_one] at hcs
    rw [← Nat.cast_sum, ← hpart] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun qv _ => ?_) (by positivity))
    have hsub : I.filter (fun i => g i % K = u ∧ q i = qv) ⊆
        I.filter (fun i => f i % K = (u + qv * Q) % K) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      refine ⟨hi.1, ?_⟩
      rw [← (hq i hi.1).2, hi.2.2]
      simp [Nat.add_mod, hi.2.1]
    have hcard : (I.filter fun i => g i % K = u ∧ q i = qv).card ≤
        (I.filter fun i => f i % K = (u + qv * Q) % K).card := Finset.card_le_card hsub
    have hcard_r : ((I.filter fun i => g i % K = u ∧ q i = qv).card : ℝ) ≤
        ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) := by exact_mod_cast hcard
    exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ (I.filter _).card by positivity]) hcard_r
  have hsum_u : ∑ u ∈ Finset.range K, ((I.filter fun i => g i % K = u).card : ℝ) ^ 2 ≤
      (N_cap + 1 : ℝ) * ∑ qv ∈ Finset.range (N_cap + 1),
        ∑ u ∈ Finset.range K, ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) ^ 2 := by
    calc ∑ u ∈ Finset.range K, ((I.filter fun i => g i % K = u).card : ℝ) ^ 2
        ≤ ∑ u ∈ Finset.range K, (N_cap + 1 : ℝ) * ∑ qv ∈ Finset.range (N_cap + 1),
            ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) ^ 2 :=
          Finset.sum_le_sum hpt
      _ = (N_cap + 1 : ℝ) * ∑ u ∈ Finset.range K, ∑ qv ∈ Finset.range (N_cap + 1),
            ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (N_cap + 1 : ℝ) * ∑ qv ∈ Finset.range (N_cap + 1), ∑ u ∈ Finset.range K,
            ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
  have hbij : ∀ qv : ℕ,
      ∑ u ∈ Finset.range K, ((I.filter fun i => f i % K = (u + qv * Q) % K).card : ℝ) ^ 2 =
        ∑ v ∈ Finset.range K, ((I.filter fun i => f i % K = v).card : ℝ) ^ 2 := by
    intro qv
    let off : ℕ := (qv * Q) % K
    have hoff_lt : off < K := Nat.mod_lt _ hK_pos
    refine Finset.sum_bij (fun u _ => (u + qv * Q) % K) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (Nat.mod_lt _ hK_pos)
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ < K := Finset.mem_range.mp hu₁
      have h2 : u₂ < K := Finset.mem_range.mp hu₂
      have heq' : (u₁ + off) % K = (u₂ + off) % K := by
        simpa [off, Nat.add_mod] using heq
      have hmod_cases : ∀ a : ℕ, a < K →
          (a + off < K ∧ (a + off) % K = a + off) ∨
            (K ≤ a + off ∧ a + off < 2 * K ∧ (a + off) % K = a + off - K) := by
        intro a ha
        by_cases hlt : a + off < K
        · left; exact ⟨hlt, Nat.mod_eq_of_lt hlt⟩
        · right
          have hge : K ≤ a + off := by omega
          have hsub_lt : a + off - K < K := by omega
          have heq_sub := Nat.mod_eq_sub_mod hge
          rw [Nat.mod_eq_of_lt hsub_lt] at heq_sub
          exact ⟨hge, by omega, heq_sub⟩
      rcases hmod_cases u₁ h1 with ⟨_, hm1⟩ | ⟨_, _, hm1⟩ <;>
        rcases hmod_cases u₂ h2 with ⟨_, hm2⟩ | ⟨_, _, hm2⟩ <;> omega
    · intro v hv
      have hv_lt : v < K := Finset.mem_range.mp hv
      refine ⟨(v + (K - off)) % K, Finset.mem_range.mpr (Nat.mod_lt _ hK_pos), ?_⟩
      calc ((v + (K - off)) % K + qv * Q) % K
          = ((v + (K - off)) + off) % K := by simp [off, Nat.add_mod]
        _ = (v + K) % K := by congr 1; omega
        _ = v := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
    · intro _ _; rfl
  refine hsum_u.trans_eq ?_
  simp_rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

private lemma zmod_orthogonality_sum {K : ℕ} (hK : 1 ≤ K) (Δ : ℤ) :
    (∑ r ∈ Finset.range K,
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * Δ : ℤ) : ℂ) / (K : ℂ))) =
      if (K : ℤ) ∣ Δ then (K : ℂ) else 0 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_c : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  by_cases hdvd : (K : ℤ) ∣ Δ
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hterm : ∀ r ∈ Finset.range K,
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * ((K : ℤ) * m) : ℤ) : ℂ) / (K : ℂ)) = 1 := by
      intro r _
      have harg : 2 * Real.pi * Complex.I * (((r : ℤ) * ((K : ℤ) * m) : ℤ) : ℂ) / (K : ℂ) =
          (((r : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hK_c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) / (K : ℂ))
    have hζ_pow : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * Δ : ℤ) : ℂ) / (K : ℂ)) = ζ ^ r := by
      intro r
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hζK : ζ ^ K = 1 := by
      rw [← hζ_pow K]
      have harg : 2 * Real.pi * Complex.I * (((K : ℤ) * Δ : ℤ) : ℂ) / (K : ℂ) =
          (Δ : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hK_c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hid_z : 2 * Real.pi * Complex.I * (Δ : ℂ) / (K : ℂ) =
          ((2 * Real.pi * (Δ : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hrhs_z : (n : ℤ) * (2 * Real.pi * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hid_z, hrhs_z] at hn
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero] at him
      have hdiv : (Δ : ℝ) / (K : ℝ) = (n : ℝ) := by
        apply mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
        calc (Δ : ℝ) / (K : ℝ) * (2 * Real.pi)
            = 2 * Real.pi * (Δ : ℝ) / (K : ℝ) := by ring
          _ = (n : ℝ) * (2 * Real.pi) := him
      have hmul : (Δ : ℝ) = ((n : ℝ) * (K : ℝ)) := (div_eq_iff hK_pos.ne').mp hdiv
      have hz : Δ = n * (K : ℤ) := by exact_mod_cast hmul
      exact hdvd ⟨n, by linarith⟩
    simp_rw [hζ_pow]
    have hgeom := geom_sum_mul ζ K
    rw [hζK, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne1)

private lemma swapLinSum_norm_eq {P M K : ℕ} (σ : Fin P → Fin 3) (inv2B r : ℕ) (_hK : 1 ≤ K) :
    ‖∑ τ ∈ skelSwapChoices σ,
      Complex.exp (2 * Real.pi * Complex.I * (((r * swapLinSum σ inv2B M τ : ℕ) : ℝ) / (K : ℝ) : ℂ))‖ =
    (2 : ℝ) ^ swapCount σ *
      ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
        |Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / (K : ℝ))| := by
  let S1 : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => (σ i).val = 1)
  let constPhase : ℝ := (r : ℝ) * (swapBaseY0 σ inv2B M : ℝ) / (K : ℝ)
  let stepExp : Fin P → Bool → ℂ := fun s b =>
    Complex.exp (2 * Real.pi * Complex.I *
      (((r * swapGen σ inv2B M s * swapBit (fun _ => b) s : ℕ) : ℝ) / (K : ℝ) : ℂ))
  have hsum_eq :
      (∑ τ ∈ skelSwapChoices σ,
        Complex.exp (2 * Real.pi * Complex.I *
          (((r * swapLinSum σ inv2B M τ : ℕ) : ℝ) / (K : ℝ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (constPhase : ℂ)) *
        ∑ τ ∈ skelSwapChoices σ, ∏ s ∈ S1, stepExp s (τ s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hsplit_r : ((r * swapLinSum σ inv2B M τ : ℕ) : ℝ) / (K : ℝ) =
        constPhase + ∑ s ∈ S1, ((r * swapGen σ inv2B M s * swapBit (fun _ => τ s) s : ℕ) : ℝ) / (K : ℝ) := by
      dsimp only [constPhase, swapLinSum, S1]
      push_cast
      rw [mul_add, Finset.mul_sum, add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [swapBit]
      push_cast
      ring
    have hsplit_c :
        2 * Real.pi * Complex.I * (((r * swapLinSum σ inv2B M τ : ℕ) : ℝ) / (K : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (constPhase : ℂ) +
            ∑ s ∈ S1, 2 * Real.pi * Complex.I *
              (((r * swapGen σ inv2B M s * swapBit (fun _ => τ s) s : ℕ) : ℝ) / (K : ℝ) : ℂ) := by
      have hcr := congrArg Complex.ofReal hsplit_r
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sum] at hcr
      rw [hcr, mul_add, Finset.mul_sum]
    rw [hsplit_c, Complex.exp_add, Complex.exp_sum]
  rw [hsum_eq, norm_mul]
  have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (constPhase : ℂ))‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I * (constPhase : ℂ) =
        ((2 * Real.pi * constPhase : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hprod : (∑ τ ∈ skelSwapChoices σ, ∏ s ∈ S1, stepExp s (τ s)) =
      ∏ s ∈ S1, (stepExp s false + stepExp s true) := by
    have hfilt_eq : skelSwapChoices σ =
        Finset.univ.filter (fun τ : Fin P → Bool => ∀ i, i ∉ S1 → τ i = false) := by
      ext τ; simp [skelSwapChoices, S1]
    rw [hfilt_eq]
    exact sum_filter_prod_eq_prod_add S1 stepExp
  rw [hunit, one_mul, hprod, Complex.norm_prod]
  have hcard : (2 : ℝ) ^ swapCount σ = ∏ _s ∈ S1, (2 : ℝ) := by
    rw [Finset.prod_const]; rfl
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hpair := norm_cexp_add_cexp_eq_two_abs_cos
    (((r * swapGen σ inv2B M s : ℕ) : ℝ) / (K : ℝ)) 0
  have hfalse : stepExp s false = Complex.exp (2 * Real.pi * Complex.I *
      ((((r * swapGen σ inv2B M s : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ)) := by
    simp [stepExp, swapBit]
  have htrue : stepExp s true = Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by
    simp [stepExp, swapBit]
  rw [hfalse, htrue, hpair, sub_zero, mul_div_assoc']

/-- **Pillar 3b Exact Parseval Linear Subset-Sum Collision Identity:**
For every `σ : Fin P → Fin 3`, `1 ≤ k`, and `inv2B`, exact `mod 2^k` linear collision energy
equals `((2^N₁)^2 / 2^k) * ∑_{r < 2^k} ∏_{s ∈ S₁} cos^2(π * r * swapGen σ inv2B M s / 2^k)`. -/
theorem linear_subset_sum_collision_parseval {P M k inv2B : ℕ} (σ : Fin P → Fin 3) (_hk : 1 ≤ k) :
    ∑ v ∈ Finset.range (2 ^ k),
      (((skelSwapChoices σ).filter fun τ => swapLinSum σ inv2B M τ % 2 ^ k = v).card : ℝ) ^ 2 =
    (((2 : ℝ) ^ swapCount σ) ^ 2 / ((2 : ℝ) ^ k)) *
      ∑ r ∈ Finset.range (2 ^ k),
        ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
          (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2 := by
  let K : ℕ := 2 ^ k
  let S := skelSwapChoices σ
  let F : (Fin P → Bool) → ℕ := swapLinSum σ inv2B M
  have hK_pos : 1 ≤ K := Nat.one_le_pow k 2 (by norm_num)
  have hK_r : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_c : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h_lhs :
      (K : ℂ) * ((∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 : ℝ) : ℂ) =
      ∑ τ₁ ∈ S, ∑ τ₂ ∈ S,
        if (K : ℤ) ∣ (F τ₁ : ℤ) - (F τ₂ : ℤ) then (K : ℂ) else 0 := by
    have hdiag :
        (∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2) =
        ∑ τ₁ ∈ S, ∑ τ₂ ∈ S, if F τ₁ % K = F τ₂ % K then (1 : ℝ) else 0 := by
      have hsq : ∀ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 =
          ∑ τ₁ ∈ S, ∑ τ₂ ∈ S, if F τ₁ % K = v ∧ F τ₂ % K = v then (1 : ℝ) else 0 := by
        intro v _
        have hcf : ((S.filter fun τ => F τ % K = v).card : ℝ) =
            ∑ τ ∈ S, if F τ % K = v then (1 : ℝ) else 0 := by
          rw [Finset.card_filter]; push_cast; rfl
        rw [sq, hcf, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
        by_cases h1 : F τ₁ % K = v <;> by_cases h2 : F τ₂ % K = v <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      trans ∑ τ₁ ∈ S, ∑ v ∈ Finset.range K, ∑ τ₂ ∈ S,
          if F τ₁ % K = v ∧ F τ₂ % K = v then (1 : ℝ) else 0
      · rfl
      · refine Finset.sum_congr rfl fun τ₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ₂ _ => ?_
        split_ifs with hmod
        · have hmem : F τ₁ % K ∈ Finset.range K := Finset.mem_range.mpr (Nat.mod_lt _ hK_pos)
          rw [Finset.sum_eq_single (F τ₁ % K)]
          · simp [hmod]
          · intro v _ hv
            have hn : ¬ (F τ₁ % K = v ∧ F τ₂ % K = v) := fun h => hv h.1.symm
            split_ifs
            rfl
          · intro hnm; exact absurd hmem hnm
        · refine Finset.sum_eq_zero fun v _ => ?_
          have hn : ¬ (F τ₁ % K = v ∧ F τ₂ % K = v) := fun h => hmod (h.1.trans h.2.symm)
          split_ifs
          rfl
    rw [hdiag, Complex.ofReal_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    have hiff : F τ₁ % K = F τ₂ % K ↔ (K : ℤ) ∣ (F τ₁ : ℤ) - (F τ₂ : ℤ) := by
      have h1 : F τ₁ % K = F τ₂ % K ↔ F τ₁ ≡ F τ₂ [MOD K] := Iff.rfl
      rw [h1, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      constructor
      · intro hd; simpa [neg_sub] using hd.neg_right
      · intro hd; simpa [neg_sub] using hd.neg_right
    by_cases heq : F τ₁ % K = F τ₂ % K
    · simp only [heq, hiff.mp heq, ↓reduceIte, Complex.ofReal_one, mul_one]
    · simp only [heq, mt hiff.mpr heq, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  have h_rhs :
      (∑ τ₁ ∈ S, ∑ τ₂ ∈ S, if (K : ℤ) ∣ (F τ₁ : ℤ) - (F τ₂ : ℤ) then (K : ℂ) else 0) =
      ((∑ r ∈ Finset.range K,
        (‖∑ τ ∈ S, Complex.exp (2 * Real.pi * Complex.I *
          (((r * F τ : ℕ) : ℝ) / (K : ℝ) : ℂ))‖) ^ 2 : ℝ) : ℂ) := by
    have hswap :
        (∑ τ₁ ∈ S, ∑ τ₂ ∈ S, if (K : ℤ) ∣ (F τ₁ : ℤ) - (F τ₂ : ℤ) then (K : ℂ) else 0) =
        ∑ r ∈ Finset.range K,
          (∑ τ₁ ∈ S, Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₁ : ℕ) : ℝ) / (K : ℝ) : ℂ))) *
          star (∑ τ₂ ∈ S, Complex.exp (2 * Real.pi * Complex.I *
            (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ))) := by
      have horth : ∀ τ₁ τ₂ : Fin P → Bool,
          (if (K : ℤ) ∣ (F τ₁ : ℤ) - (F τ₂ : ℤ) then (K : ℂ) else 0) =
          ∑ r ∈ Finset.range K,
            Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₁ : ℕ) : ℝ) / (K : ℝ) : ℂ)) *
            star (Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ))) := by
        intro τ₁ τ₂
        rw [← zmod_orthogonality_sum hK_pos ((F τ₁ : ℤ) - (F τ₂ : ℤ))]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hst : star (Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ))) =
            Complex.exp (-(2 * Real.pi * Complex.I * (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ))) := by
          change starRingEnd ℂ (Complex.exp _) = _
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [hst, ← Complex.exp_add]
        congr 1
        push_cast; field_simp [hK_c]; ring
      simp_rw [horth]
      trans ∑ τ₁ ∈ S, ∑ r ∈ Finset.range K, ∑ τ₂ ∈ S,
          Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₁ : ℕ) : ℝ) / (K : ℝ) : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ)))
      · refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hst_sum :
            star (∑ τ₂ ∈ S, Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ))) =
              ∑ τ₂ ∈ S, star (Complex.exp (2 * Real.pi * Complex.I * (((r * F τ₂ : ℕ) : ℝ) / (K : ℝ) : ℂ))) :=
          map_sum (starRingEnd ℂ) _ S
        rw [hst_sum, Finset.sum_mul_sum]
    rw [hswap, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (∑ τ ∈ S, _) * starRingEnd ℂ (∑ τ ∈ S, _) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have heq_r : (K : ℝ) * ∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 =
      ∑ r ∈ Finset.range K,
        (‖∑ τ ∈ S, Complex.exp (2 * Real.pi * Complex.I *
          (((r * F τ : ℕ) : ℝ) / (K : ℝ) : ℂ))‖) ^ 2 := by
    have hc : (((K : ℝ) * ∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 : ℝ) : ℂ) =
        ((∑ r ∈ Finset.range K, (‖∑ τ ∈ S, Complex.exp (2 * Real.pi * Complex.I *
          (((r * F τ : ℕ) : ℝ) / (K : ℝ) : ℂ))‖) ^ 2 : ℝ) : ℂ) := by
      calc (((K : ℝ) * ∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 : ℝ) : ℂ)
          = (K : ℂ) * ((∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 : ℝ) : ℂ) := by
              push_cast; rfl
        _ = _ := h_lhs.trans h_rhs
    exact Complex.ofReal_injective hc
  have hnorm_rw :
      (∑ r ∈ Finset.range K, (‖∑ τ ∈ S, Complex.exp (2 * Real.pi * Complex.I *
        (((r * F τ : ℕ) : ℝ) / (K : ℝ) : ℂ))‖) ^ 2) =
      ((2 : ℝ) ^ swapCount σ) ^ 2 *
        ∑ r ∈ Finset.range K,
          ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
            (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / (K : ℝ))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [swapLinSum_norm_eq σ inv2B r hK_pos, mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [sq_abs]
  rw [hnorm_rw] at heq_r
  have heq_div : ∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2 =
      (((2 : ℝ) ^ swapCount σ) ^ 2 / (K : ℝ)) *
        ∑ r ∈ Finset.range K,
          ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
            (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / (K : ℝ))) ^ 2 := by
    calc ∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2
        = ((K : ℝ) * ∑ v ∈ Finset.range K, ((S.filter fun τ => F τ % K = v).card : ℝ) ^ 2) / (K : ℝ) :=
            (mul_div_cancel_left₀ _ hK_r.ne').symm
      _ = (((2 : ℝ) ^ swapCount σ) ^ 2 *
            ∑ r ∈ Finset.range K, ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
              (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / (K : ℝ))) ^ 2) / (K : ℝ) := by
            rw [heq_r]
      _ = _ := (div_mul_eq_mul_div _ _ _).symm
  have hKr_eq : (K : ℝ) = (2 : ℝ) ^ k := by
    dsimp [K]
    push_cast
    rfl
  rw [hKr_eq] at heq_div
  exact heq_div

/-! ## 3. End-to-End Carry-Unwrapped Continuation Counting Reduction (`#586`) -/

/-- **Pillar 4 End-to-End Carry-Unwrapped Continuation Reduction:**
For any finite skeleton family `B_set`, `1 ≤ k`, target continuation set `E_k ⊆ range (2^k)`,
and modular inverse `inv2B`, the total `E_k` hit count squared over `B_set` obeys:
`(∑ σ ∈ B_set, |{τ ∈ Fib(σ) | wrapVal % 2^k ∈ E_k}|)^2 ≤ (P + 1)^2 * |E_k| * (∑ 2^N₁) * ∑ 2^N₁ * Coll_lin(σ, k)`. -/
theorem evenStepBallot_continuation_sq_le_carry_unwrapped_collision
    {P M k inv2B : ℕ} (hk : 1 ≤ k) (E_k : Finset ℕ) (hEk : E_k ⊆ Finset.range (2 ^ k))
    (B_set : Finset (Fin P → Fin 3)) :
    (∑ σ ∈ B_set,
      (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k ∈ E_k).card : ℝ)) ^ 2 ≤
    ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) *
      (∑ σ ∈ B_set, (2 : ℝ) ^ swapCount σ) *
      (∑ σ ∈ B_set, (2 : ℝ) ^ swapCount σ *
        ((1 / ((2 : ℝ) ^ k)) *
          ∑ r ∈ Finset.range (2 ^ k),
            ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
              (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2)) := by
  let cnt : (Fin P → Fin 3) → ℝ := fun σ =>
    (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k ∈ E_k).card : ℝ)
  let wt : (Fin P → Fin 3) → ℝ := fun σ => (2 : ℝ) ^ swapCount σ
  have hwt_pos : ∀ σ, 0 < wt σ := fun σ => by positivity
  have hcs_outer :
      (∑ σ ∈ B_set, cnt σ) ^ 2 ≤
        (∑ σ ∈ B_set, wt σ) * (∑ σ ∈ B_set, (cnt σ) ^ 2 / wt σ) := by
    have hmul := Finset.sum_mul_sq_le_sq_mul_sq B_set
      (fun σ => Real.sqrt (wt σ))
      (fun σ => cnt σ / Real.sqrt (wt σ))
    have hid_l : (∑ σ ∈ B_set, Real.sqrt (wt σ) * (cnt σ / Real.sqrt (wt σ))) = ∑ σ ∈ B_set, cnt σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsq : Real.sqrt (wt σ) ≠ 0 := (Real.sqrt_pos.mpr (hwt_pos σ)).ne'
      field_simp
    have hid_r1 : (∑ σ ∈ B_set, (Real.sqrt (wt σ)) ^ 2) = ∑ σ ∈ B_set, wt σ :=
      Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (hwt_pos σ).le
    have hid_r2 : (∑ σ ∈ B_set, (cnt σ / Real.sqrt (wt σ)) ^ 2) = ∑ σ ∈ B_set, (cnt σ) ^ 2 / wt σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [div_pow, Real.sq_sqrt (hwt_pos σ).le]
    rwa [hid_l, hid_r1, hid_r2] at hmul
  have hper_fib : ∀ σ ∈ B_set,
      (cnt σ) ^ 2 / wt σ ≤
        ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) * (wt σ *
          ((1 / ((2 : ℝ) ^ k)) *
            ∑ r ∈ Finset.range (2 ^ k),
              ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
                (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2)) := by
    intro σ _hσ
    have hcs_e :
        (cnt σ) ^ 2 ≤ (E_k.card : ℝ) *
          ∑ u ∈ E_k, (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card : ℝ) ^ 2 := by
      have hpart :
          ((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k ∈ E_k).card =
          ∑ u ∈ E_k, ((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext τ
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨hS, hm⟩ => ⟨_, hm, hS, rfl⟩, fun ⟨u, hu, hS, heq⟩ => ⟨hS, heq ▸ hu⟩⟩
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro τ ht1 ht2
          rw [Finset.mem_filter] at ht1 ht2
          exact hne (ht1.2.symm.trans ht2.2)
      have hq := Finset.sum_mul_sq_le_sq_mul_sq E_k
        (fun _ => (1 : ℝ))
        (fun u => (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card : ℝ))
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hq
      rwa [← Nat.cast_sum, ← hpart] at hq
    have hsum_ek :
        ∑ u ∈ E_k, (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card : ℝ) ^ 2 ≤
        ∑ u ∈ Finset.range (2 ^ k),
          (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hEk (fun _ _ _ => sq_nonneg _)
    let q_fn : (Fin P → Bool) → ℕ := fun τ => swapLinSum σ inv2B M τ / 3 ^ M
    have hq_prop : ∀ τ ∈ skelSwapChoices σ,
        q_fn τ ≤ P ∧ swapWrapVal σ inv2B M τ + q_fn τ * 3 ^ M = swapLinSum σ inv2B M τ := by
      intro τ _
      have hun := evenStepBallot_fiber_carry_quotient_unwrap (M := M) σ inv2B τ
      have hQ_pos : 0 < 3 ^ M := by positivity
      have hsw_le : swapCount σ ≤ P := by
        have hc : (Finset.univ.filter fun i : Fin P => (σ i).val = 1).card ≤ (Finset.univ : Finset (Fin P)).card :=
          Finset.card_le_univ _
        rw [Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      rcases hun.2 with ⟨q, hq_le, hq_sum⟩
      have hq_val : q_fn τ = q := by
        have hlt_w : swapWrapVal σ inv2B M τ < 3 ^ M := Nat.mod_lt _ hQ_pos
        dsimp [q_fn]
        rw [← hq_sum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hlt_w, zero_add]
      exact ⟨hq_val ▸ (hq_le.trans hsw_le), hq_val ▸ hq_sum⟩
    have hunwrap := fiber_wrapped_collision_le_sq_linear_collision (skelSwapChoices σ)
      (Nat.one_le_pow k 2 (by norm_num)) (fun τ => swapWrapVal σ inv2B M τ)
      (fun τ => swapLinSum σ inv2B M τ) q_fn hq_prop
    have hpars := linear_subset_sum_collision_parseval (P := P) (M := M) (inv2B := inv2B) σ hk
    have hcomb : (cnt σ) ^ 2 ≤ ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) *
        ∑ v ∈ Finset.range (2 ^ k),
          (((skelSwapChoices σ).filter fun τ => swapLinSum σ inv2B M τ % 2 ^ k = v).card : ℝ) ^ 2 := by
      calc (cnt σ) ^ 2
          ≤ (E_k.card : ℝ) * ∑ u ∈ E_k,
              (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card : ℝ) ^ 2 := hcs_e
        _ ≤ (E_k.card : ℝ) * ∑ u ∈ Finset.range (2 ^ k),
              (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k = u).card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_ek (by positivity)
        _ ≤ (E_k.card : ℝ) * (((P + 1 : ℝ) ^ 2) * ∑ v ∈ Finset.range (2 ^ k),
              (((skelSwapChoices σ).filter fun τ => swapLinSum σ inv2B M τ % 2 ^ k = v).card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hunwrap (by positivity)
        _ = ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) * ∑ v ∈ Finset.range (2 ^ k),
              (((skelSwapChoices σ).filter fun τ => swapLinSum σ inv2B M τ % 2 ^ k = v).card : ℝ) ^ 2 := by ring
    rw [hpars] at hcomb
    have hdiv : (cnt σ) ^ 2 / wt σ ≤
        (((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) * (((wt σ) ^ 2 / ((2 : ℝ) ^ k)) *
          ∑ r ∈ Finset.range (2 ^ k),
            ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
              (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2)) / wt σ :=
      div_le_div_of_nonneg_right hcomb (hwt_pos σ).le
    refine hdiv.trans_eq ?_
    have hw_ne : wt σ ≠ 0 := (hwt_pos σ).ne'
    field_simp
  have hsum_per :
      ∑ σ ∈ B_set, (cnt σ) ^ 2 / wt σ ≤
        ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) *
          ∑ σ ∈ B_set, (wt σ * ((1 / ((2 : ℝ) ^ k)) *
            ∑ r ∈ Finset.range (2 ^ k),
              ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
                (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hper_fib
  calc (∑ σ ∈ B_set, cnt σ) ^ 2
      ≤ (∑ σ ∈ B_set, wt σ) * (∑ σ ∈ B_set, (cnt σ) ^ 2 / wt σ) := hcs_outer
    _ ≤ (∑ σ ∈ B_set, wt σ) * (((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) *
          ∑ σ ∈ B_set, (wt σ * ((1 / ((2 : ℝ) ^ k)) *
            ∑ r ∈ Finset.range (2 ^ k),
              ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
                (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_per (Finset.sum_nonneg fun σ _ => (hwt_pos σ).le)
    _ = ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) *
          (∑ σ ∈ B_set, wt σ) *
          ∑ σ ∈ B_set, (wt σ * ((1 / ((2 : ℝ) ^ k)) *
            ∑ r ∈ Finset.range (2 ^ k),
              ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
                (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2)) := by
        ring

/-! ## 4. Packaged Principal Declaration (`#586`) -/

/-- **Principal Declaration `#586`:** Unconditional (`0`-premise) Carry-Quotient Unwrapping,
Linear `Z / 2^k Z` Subset-Sum Collision Reduction, Ballot Survival Monotonicity, & Effective
Iterated `3`-Adic Two-Log Loud-Step Divergence Core:
1. Elementary `11`-prefix injection `Fib(B_{P,M}) ↪ C_{2P+2, M+2}` without Stirling asymptotics,
   and bipartite single-one-flip double-counting monotonicity `ψ(s, j) ≤ ψ(s, j + 1)`.
2. Strict `3^M` swap-fibre injectivity (`3^M ∤ wordC τ₁ - wordC τ₂`), exact carry-quotient
   unwrapping `swapWrapVal + q * 3^M = swapLinSum` (`q ≤ swapCount σ`), `2`-adic reciprocal
   window congruence, and consecutive step congruence `3^(σ (s+1)) * d_{s+1} ≡ 4 * d_s [ZMOD 3^M]`.
3. Effective iterated `p`-adic two-log geometric bound `j (s_lo + d) + 1 ≤ (3 * Λ)^(R + 1) * (j s_lo + 1)`
   and logarithmic loud-step lower bound (`R = Ω(log B / log log B)`).
4. Polynomial `(N_cap + 1)^2` quotient-unwrapping collision bound, exact Parseval cosine-squared
   formula for `Coll_lin(σ, k)`, and the end-to-end `E_k` continuation counting reduction. -/
theorem carry_quotient_unwrap_linear_collision_ballot_monotonicity_and_effective_two_log_core :
    ((∀ {P : ℕ} {w : ℕ → Bool}, evenStepBallotWord P w →
        CollatzAnalytic.LinearHorizonBallotDisjointnessCore.IsStrictBallotWord (2 * P + 2) (prependTT w) ∧
          CollatzAnalytic.TwoSwapCutRotation.onesTotal (2 * P + 2) (prependTT w) =
            CollatzAnalytic.TwoSwapCutRotation.onesTotal (2 * P) w + 2) ∧
      (∀ P M : ℕ,
        (finEvenStepBallotWords P M).card ≤ (finStrictBallotWords (2 * P + 2) (M + 2)).card) ∧
      (∀ {r m s j : ℕ}, 1 ≤ m → m ≤ 2 * r →
        m * (ballotCompletions r m s j).card ≤
          (2 * r - m + 1) * (ballotCompletions r (m - 1) s (j + 1)).card ∧
        ((ballotCompletions r m s j).card : ℝ) / (Nat.choose (2 * r) m : ℝ) ≤
          ((ballotCompletions r (m - 1) s (j + 1)).card : ℝ) /
            (Nat.choose (2 * r) (m - 1) : ℝ))) ∧
    ((∀ {P M : ℕ} {σ : Fin P → Fin 3}, (∑ i : Fin P, (σ i).val) = M →
        ∀ {τ₁ τ₂ : Fin P → Bool}, τ₁ ∈ skelSwapChoices σ → τ₂ ∈ skelSwapChoices σ →
          τ₁ ≠ τ₂ → ¬ ((3 : ℤ) ^ M ∣
            (CollatzAnalytic.TwoSwapCutRotation.wordC (2 * P) (wordOfSkel σ τ₁) : ℤ) -
              (CollatzAnalytic.TwoSwapCutRotation.wordC (2 * P) (wordOfSkel σ τ₂) : ℤ))) ∧
      (∀ {P M : ℕ} (σ : Fin P → Fin 3) (inv2B : ℕ) (τ : Fin P → Bool),
        swapWrapVal σ inv2B M τ = swapLinSum σ inv2B M τ % 3 ^ M ∧
          ∃ q : ℕ, q ≤ swapCount σ ∧
            swapWrapVal σ inv2B M τ + q * 3 ^ M = swapLinSum σ inv2B M τ) ∧
      (∀ {P M k beta_Ek inv2B : ℕ} {σ : Fin P → Fin 3},
        (∑ i : Fin P, (σ i).val) = M →
        ∀ s : Fin P, (σ s).val = 1 →
        (2 ^ (2 * P) * inv2B) % 3 ^ M = 1 →
        (1 + 3 ^ ((∑ j ∈ Finset.univ.filter (fun j : Fin P => j.val < s.val), (σ j).val) + 1) * beta_Ek) %
          2 ^ (2 * P - 2 * s.val + k) = 0 →
        ((3 : ℤ) ^ M * ((beta_Ek / 2 ^ (2 * P - 2 * s.val) : ℕ) : ℤ) +
          (swapGen σ inv2B M s : ℤ)) % ((2 : ℤ) ^ k) = 0) ∧
      (∀ {P M : ℕ} (σ : Fin P → Fin 3) (inv2B s : ℕ) (hs : s + 1 < P),
        ((3 : ℤ) ^ (σ ⟨s + 1, hs⟩).val * (swapGen σ inv2B M ⟨s + 1, hs⟩ : ℤ)) ≡
          (4 * (swapGen σ inv2B M ⟨s, Nat.lt_of_succ_lt hs⟩ : ℤ)) [ZMOD (3 ^ M : ℤ)])) ∧
    (∀ {s_lo Λ : ℕ}, 2 ≤ Λ → ∀ (j : ℕ → ℕ) (isLoud : ℕ → Bool),
      (∀ t : ℕ, s_lo ≤ t → j t ≤ j (t + 1) ∧ j (t + 1) ≤ j t + 2) →
      ∀ d : ℕ,
        (∀ a b : ℕ, s_lo ≤ a → a ≤ b → b ≤ s_lo + d →
          (∀ t : ℕ, a ≤ t → t < b → isLoud t = false) → j b + 1 ≤ Λ * (j a + 1)) →
        let R := ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card
        j (s_lo + d) + 1 ≤ (3 * Λ) ^ (R + 1) * (j s_lo + 1) ∧
          Real.log (((j (s_lo + d) + 1 : ℕ) : ℝ) / ((j s_lo + 1 : ℕ) : ℝ)) /
            Real.log (3 * (Λ : ℝ)) - 1 ≤ (R : ℝ)) ∧
    ((∀ {P M k inv2B : ℕ} (σ : Fin P → Fin 3), 1 ≤ k →
        ∑ v ∈ Finset.range (2 ^ k),
          (((skelSwapChoices σ).filter fun τ => swapLinSum σ inv2B M τ % 2 ^ k = v).card : ℝ) ^ 2 =
        (((2 : ℝ) ^ swapCount σ) ^ 2 / ((2 : ℝ) ^ k)) *
          ∑ r ∈ Finset.range (2 ^ k),
            ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
              (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2) ∧
      (∀ {P M k inv2B : ℕ}, 1 ≤ k → ∀ (E_k : Finset ℕ), E_k ⊆ Finset.range (2 ^ k) →
        ∀ (B_set : Finset (Fin P → Fin 3)),
        (∑ σ ∈ B_set,
          (((skelSwapChoices σ).filter fun τ => swapWrapVal σ inv2B M τ % 2 ^ k ∈ E_k).card : ℝ)) ^ 2 ≤
        ((P + 1 : ℝ) ^ 2) * (E_k.card : ℝ) *
          (∑ σ ∈ B_set, (2 : ℝ) ^ swapCount σ) *
          (∑ σ ∈ B_set, (2 : ℝ) ^ swapCount σ *
            ((1 / ((2 : ℝ) ^ k)) *
              ∑ r ∈ Finset.range (2 ^ k),
                ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
                  (Real.cos (Real.pi * ((r * swapGen σ inv2B M s : ℕ) : ℝ) / ((2 : ℝ) ^ k))) ^ 2)))) :=
  ⟨⟨evenStepBallot_prependTT_strictBallot,
    fib_evenStepBallot_card_le_strictBallot_add_two,
    evenStepBallot_completion_double_count⟩,
   ⟨swap_fiber_three_adic_injective,
    evenStepBallot_fiber_carry_quotient_unwrap,
    swap_generator_two_adic_reciprocal_window,
    swap_generator_step_congruence⟩,
   iterated_padic_two_log_forces_loud_steps,
   ⟨linear_subset_sum_collision_parseval,
    fun hk _ hEk B_set => evenStepBallot_continuation_sq_le_carry_unwrapped_collision hk _ hEk B_set⟩⟩

end

end CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore

-- APAF Bioinformatics | CarryQuotientUnwrapAndEffectiveTwoLogCore.lean | Approved | 2026-12-18
