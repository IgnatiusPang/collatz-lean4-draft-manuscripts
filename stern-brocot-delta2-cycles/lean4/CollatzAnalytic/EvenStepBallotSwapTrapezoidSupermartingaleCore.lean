/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleBase

/-!
# `v_3` Non-Vanishing Lock, Ray Multiplicity, & `#585` Bundle (Facade: Sections 4 & 5)

Re-exports `CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleBase` (Section 3:
zero-`sqrt(B)` conditioned finite-filtration bridge supermartingale) inside the same
namespace, and proves the lifted `v_3` non-vanishing lock, quiet-slab loud-step floor,
primitive-ray collinearity multiplicity caps, and principal bundle `#585`.
-/

namespace CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore

open scoped BigOperators Classical
open Real Complex
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

/-! ## 4. `v_3` Non-Vanishing Lock, Loud-Step Divergence Floor, & Collinearity Multiplicity -/

/-- **Pillar 4a `v_3` Non-Vanishing Lock:**
For `1 ≤ r < 2^k` with `2^k * η_r - r * 3^M = ξ_r`, `|ξ_r| ≤ 2^(k-1)`, and shift `|h| ≤ H₀`,
`ξ_tilde := ξ_r + 2^k * h` is non-zero (`2^k ∤ ξ_tilde`), satisfies `|ξ_tilde| ≤ 2^k * (H₀ + 1)`,
and cannot be divisible by `3^(j_a + 1)` once `2^k * (H₀ + 1) < 3^(j_a + 1)`; hence in any
quiet-slab divisibility `3^(j_b + 1) ∣ 2^E * u_a - ξ_tilde` (`j_a ≤ j_b`), `u_a ≠ 0`. -/
theorem lifted_bohr_v3_nonvanishing_lock {k M r H₀ j_a j_b E : ℕ}
    (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr2 : r < 2 ^ k)
    {η_r ξ_r h u_a : ℤ} (hmod : (2 : ℤ) ^ k * η_r - (r : ℤ) * (3 : ℤ) ^ M = ξ_r)
    (hξr : |ξ_r| ≤ (2 : ℤ) ^ (k - 1)) (hh : |h| ≤ (H₀ : ℤ))
    (hcut : (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) < (3 : ℤ) ^ (j_a + 1))
    (hjab : j_a ≤ j_b)
    (hdvd : (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ E * u_a - (ξ_r + (2 : ℤ) ^ k * h)) :
    (ξ_r + (2 : ℤ) ^ k * h ≠ 0) ∧
      |ξ_r + (2 : ℤ) ^ k * h| ≤ (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) ∧
      u_a ≠ 0 := by
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hξ_lt : |ξ_r| < (2 : ℤ) ^ k := by
    have hp : (2 : ℤ) ^ (k - 1) < (2 : ℤ) ^ k :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    omega
  have hξ_ne : ξ_r ≠ 0 := by
    intro h0
    rw [h0] at hmod
    have hdvd_r : (2 : ℤ) ^ k ∣ (r : ℤ) * (3 : ℤ) ^ M := ⟨η_r, by linarith⟩
    have hcop : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ M) :=
      IsCoprime.pow (by decide : IsCoprime (2 : ℤ) 3)
    have h2r : (2 : ℤ) ^ k ∣ (r : ℤ) := hcop.dvd_of_dvd_mul_right hdvd_r
    have hle : (2 : ℤ) ^ k ≤ (r : ℤ) := Int.le_of_dvd (by exact_mod_cast hr1) h2r
    have hr_lt_z : (r : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hr2
    omega
  have hndvd : ¬ ((2 : ℤ) ^ k ∣ ξ_r + (2 : ℤ) ^ k * h) := by
    intro hdiv
    have hdiv_r : (2 : ℤ) ^ k ∣ ξ_r := by
      have hsub := dvd_sub hdiv ⟨h, mul_comm _ _⟩
      have hid : ξ_r + (2 : ℤ) ^ k * h - h * (2 : ℤ) ^ k = ξ_r := by ring
      rwa [hid] at hsub
    have hdvd_abs : (2 : ℤ) ^ k ∣ |ξ_r| := by
      rcases abs_choice ξ_r with hc | hc <;> rw [hc]
      · exact hdiv_r
      · exact hdiv_r.neg_right
    have hle : (2 : ℤ) ^ k ≤ |ξ_r| := Int.le_of_dvd (abs_pos.mpr hξ_ne) hdvd_abs
    omega
  have htilde_ne : ξ_r + (2 : ℤ) ^ k * h ≠ 0 := fun h0 => hndvd (by rw [h0]; exact dvd_zero _)
  have htilde_le : |ξ_r + (2 : ℤ) ^ k * h| ≤ (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) := by
    calc |ξ_r + (2 : ℤ) ^ k * h|
        ≤ |ξ_r| + |(2 : ℤ) ^ k * h| := abs_add_le _ _
      _ = |ξ_r| + (2 : ℤ) ^ k * |h| := by rw [abs_mul, abs_of_pos h2k_pos]
      _ ≤ (2 : ℤ) ^ k + (2 : ℤ) ^ k * (H₀ : ℤ) := by
          have := mul_le_mul_of_nonneg_left hh h2k_pos.le
          linarith
      _ = (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) := by ring
  refine ⟨htilde_ne, htilde_le, ?_⟩
  intro hua0
  rw [hua0, mul_zero, zero_sub] at hdvd
  have h3a_b : (3 : ℤ) ^ (j_a + 1) ∣ (3 : ℤ) ^ (j_b + 1) := pow_dvd_pow 3 (by omega)
  have h3a_dvd : (3 : ℤ) ^ (j_a + 1) ∣ -(ξ_r + (2 : ℤ) ^ k * h) := dvd_trans h3a_b hdvd
  have h3a_neg : (3 : ℤ) ^ (j_a + 1) ∣ ξ_r + (2 : ℤ) ^ k * h := dvd_neg.mp h3a_dvd
  have h3a_abs : (3 : ℤ) ^ (j_a + 1) ∣ |ξ_r + (2 : ℤ) ^ k * h| := by
    rcases abs_choice (ξ_r + (2 : ℤ) ^ k * h) with hc | hc <;> rw [hc]
    · exact h3a_neg
    · exact h3a_dvd
  have hle := Int.le_of_dvd (abs_pos.mpr htilde_ne) h3a_abs
  omega

/-- **Pillar 4b Quiet-Slab Cap -> Loud-Step Count Floor:**
If `j` steps by `{0, 1, 2}` and every contiguous quiet interval `[a, b] ⊆ [s_lo, s_hi]` has
height gain `j b - j a ≤ Δ_max`, then `j s_hi - j s_lo ≤ Δ_max + (Δ_max + 2) * R`, where `R` is
the exact count of loud steps `s ∈ Ico s_lo s_hi`. -/
theorem quiet_slab_cap_forces_loud_step_count
    {s_lo Δ_max : ℕ} (j : ℕ → ℕ) (isLoud : ℕ → Bool)
    (hstep : ∀ t : ℕ, s_lo ≤ t → j t ≤ j (t + 1) ∧ j (t + 1) ≤ j t + 2) :
    ∀ d : ℕ,
      (∀ a b : ℕ, s_lo ≤ a → a ≤ b → b ≤ s_lo + d →
        (∀ t : ℕ, a ≤ t → t < b → isLoud t = false) → j b - j a ≤ Δ_max) →
      j (s_lo + d) - j s_lo ≤
        Δ_max + (Δ_max + 2) * ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro hquiet
      let Lset := (Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)
      by_cases hne : Lset.Nonempty
      · let t_last := Lset.max' hne
        have ht_mem : t_last ∈ Lset := Finset.max'_mem Lset hne
        have ht_ico : t_last ∈ Finset.Ico s_lo (s_lo + d) := (Finset.mem_filter.mp ht_mem).1
        have ht_lo : s_lo ≤ t_last := (Finset.mem_Ico.mp ht_ico).1
        have ht_hi : t_last < s_lo + d := (Finset.mem_Ico.mp ht_ico).2
        let d' := t_last - s_lo
        have hd' : d' < d := by omega
        have heq_t : s_lo + d' = t_last := by omega
        have hih := ih d' hd' fun a b ha hab hb hq =>
          hquiet a b ha hab (by omega) hq
        rw [heq_t] at hih
        have hmono : ∀ a b : ℕ, s_lo ≤ a → a ≤ b → j a ≤ j b := by
          intro a b ha hab
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction m with
          | zero => simp
          | succ m ihm =>
              have hle := ihm (by omega)
              have hs := (hstep (a + m) (by omega)).1
              rw [← Nat.add_assoc]
              omega
        have hj_step : j (t_last + 1) - j t_last ≤ 2 := (hstep t_last ht_lo).2 |> fun h => by omega
        have hj_tail : j (s_lo + d) - j (t_last + 1) ≤ Δ_max := by
          refine hquiet (t_last + 1) (s_lo + d) (by omega) (by omega) le_rfl fun t ht1 ht2 => ?_
          by_contra hnot
          have ht_true : isLoud t = true := by cases h : isLoud t <;> simp_all
          have hmem_t : t ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ht2⟩, ht_true⟩
          have hle_max := Finset.le_max' Lset t hmem_t
          omega
        have hcard_lt :
            ((Finset.Ico s_lo t_last).filter (fun s => isLoud s = true)).card + 1 ≤ Lset.card := by
          have hss : insert t_last ((Finset.Ico s_lo t_last).filter (fun s => isLoud s = true)) ⊆ Lset := by
            intro s hs
            rcases Finset.mem_insert.mp hs with rfl | hsm
            · exact ht_mem
            · rw [Finset.mem_filter, Finset.mem_Ico] at hsm
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hsm.1.1, by omega⟩, hsm.2⟩
          have hnin : t_last ∉ (Finset.Ico s_lo t_last).filter (fun s => isLoud s = true) := by
            simp [Finset.mem_filter, Finset.mem_Ico]
          have hc := Finset.card_le_card hss
          rw [Finset.card_insert_of_notMem hnin] at hc
          exact hc
        have hm1 := hmono s_lo t_last le_rfl ht_lo
        have hm2 := hmono t_last (t_last + 1) ht_lo (by omega)
        have hm3 := hmono (t_last + 1) (s_lo + d) (by omega) (by omega)
        have hsum_j : j (s_lo + d) - j s_lo =
            (j t_last - j s_lo) + (j (t_last + 1) - j t_last) + (j (s_lo + d) - j (t_last + 1)) := by
          omega
        have hcard_mul : (Δ_max + 2) *
            (((Finset.Ico s_lo t_last).filter (fun s => isLoud s = true)).card + 1) ≤
            (Δ_max + 2) * ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card :=
          Nat.mul_le_mul_left _ hcard_lt
        rw [Nat.mul_succ] at hcard_mul
        omega
      · have hzero : Lset.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        have hq : j (s_lo + d) - j s_lo ≤ Δ_max := by
          refine hquiet s_lo (s_lo + d) le_rfl (by omega) le_rfl fun t ht1 ht2 => ?_
          by_contra hnot
          have ht_true : isLoud t = true := by cases h : isLoud t <;> simp_all
          exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, ht_true⟩⟩
        change j (s_lo + d) - j s_lo ≤ Δ_max + (Δ_max + 2) * Lset.card
        rw [hzero, mul_zero, add_zero]
        exact hq

private lemma lattice_collinear_gen {r J j_a : ℕ} (hj : j_a ≤ J)
    {B_lim u₁ ξ₁ u₂ ξ₂ : ℤ} (hB_pos : 0 < B_lim)
    (hdvd₁ : (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ r * u₁ - ξ₁)
    (hdvd₂ : (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ r * u₂ - ξ₂)
    (hu₁ : 26 * |u₁| < (3 : ℤ) ^ (j_a + 1)) (hu₂ : 26 * |u₂| < (3 : ℤ) ^ (j_a + 1))
    (hξ₁ : |ξ₁| ≤ B_lim) (hξ₂ : |ξ₂| ≤ B_lim)
    (hgap : B_lim < 13 * (3 : ℤ) ^ (J - j_a)) :
    u₁ * ξ₂ = u₂ * ξ₁ := by
  set Δ : ℤ := u₁ * ξ₂ - u₂ * ξ₁
  have hdvd_neg : (3 : ℤ) ^ (J + 1) ∣ -Δ := by
    have hcomb := dvd_sub (dvd_mul_of_dvd_right hdvd₂ u₁) (dvd_mul_of_dvd_right hdvd₁ u₂)
    have hrew : u₁ * ((2 : ℤ) ^ r * u₂ - ξ₂) - u₂ * ((2 : ℤ) ^ r * u₁ - ξ₁) = -Δ := by
      dsimp [Δ]; ring
    rwa [hrew] at hcomb
  have hdvd_Δ : (3 : ℤ) ^ (J + 1) ∣ Δ := dvd_neg.mp hdvd_neg
  have h26Δ_le : 26 * |Δ| ≤ 26 * (|u₁| * |ξ₂| + |u₂| * |ξ₁|) := by
    have htri : |Δ| ≤ |u₁| * |ξ₂| + |u₂| * |ξ₁| := by
      calc |Δ| = |u₁ * ξ₂ + -(u₂ * ξ₁)| := by dsimp [Δ]; ring_nf
        _ ≤ |u₁ * ξ₂| + |-(u₂ * ξ₁)| := abs_add_le _ _
        _ = |u₁| * |ξ₂| + |u₂| * |ξ₁| := by rw [abs_mul, abs_neg, abs_mul]
    linarith
  have ht1 : (26 * |u₁|) * |ξ₂| < (3 : ℤ) ^ (j_a + 1) * B_lim := by
    have h1 : 26 * |u₁| ≤ (3 : ℤ) ^ (j_a + 1) - 1 := by omega
    have h_a := mul_le_mul_of_nonneg_left hξ₂ (by positivity : 0 ≤ 26 * |u₁|)
    have h_b := mul_le_mul_of_nonneg_right h1 hB_pos.le
    linarith
  have ht2 : (26 * |u₂|) * |ξ₁| < (3 : ℤ) ^ (j_a + 1) * B_lim := by
    have h1 : 26 * |u₂| ≤ (3 : ℤ) ^ (j_a + 1) - 1 := by omega
    have h_a := mul_le_mul_of_nonneg_left hξ₁ (by positivity : 0 ≤ 26 * |u₂|)
    have h_b := mul_le_mul_of_nonneg_right h1 hB_pos.le
    linarith
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ (j_a + 1) := by positivity
  have h3mul : (3 : ℤ) ^ (j_a + 1) * (3 : ℤ) ^ (J - j_a) = (3 : ℤ) ^ (J + 1) := by
    rw [← pow_add]; congr 1; omega
  have hgap_mul : 2 * ((3 : ℤ) ^ (j_a + 1) * B_lim) < 26 * (3 : ℤ) ^ (J + 1) := by
    calc 2 * ((3 : ℤ) ^ (j_a + 1) * B_lim)
        < 2 * ((3 : ℤ) ^ (j_a + 1) * (13 * (3 : ℤ) ^ (J - j_a))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgap h3pos) (by norm_num)
      _ = 26 * ((3 : ℤ) ^ (j_a + 1) * (3 : ℤ) ^ (J - j_a)) := by ring
      _ = 26 * (3 : ℤ) ^ (J + 1) := by rw [h3mul]
  have hΔ_lt : |Δ| < (3 : ℤ) ^ (J + 1) := by
    have hcomb : 26 * |Δ| < 26 * (3 : ℤ) ^ (J + 1) := by linarith
    omega
  by_contra hne
  have hnz : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hdvd_abs : (3 : ℤ) ^ (J + 1) ∣ |Δ| := by
    rcases abs_choice Δ with hc | hc <;> rw [hc]
    · exact hdvd_Δ
    · exact hdvd_Δ.neg_right
  have hle := Int.le_of_dvd (abs_pos.mpr hnz) hdvd_abs
  omega

/-- **Pillar 4c Upgraded `#584` `2D`-Lattice Primitive-Ray Multiplicity Bounds:**
Any non-empty set `S_bad ⊆ Ico 1 (2^k)` of frequencies with quiet-slab solutions `(u r, ξ r + 2^k * h)`
obeying `|ξ r| ≤ 2^(k-1)`, `26 * |u r| < 3^(j_a + 1)`, and `2^k * (H₀ + 1) < 13 * 3^(J - j_a)`
lies on a single primitive ray `(u₀, ξ₀)` (`Nat.Coprime u₀.natAbs ξ₀.natAbs`, `ξ₀ ≠ 0`) with
`13 * (S_bad.card : ℤ) * |u₀| < 3^(j_a + 1)` and `((S_bad.card - 1 : ℕ) : ℤ) * |ξ₀| ≤ 2^k`. -/
theorem bohr_quiet_slab_primitive_ray_multiplicity_caps
    {R J j_a k H₀ M : ℕ} (hk : 1 ≤ k) (hj : j_a ≤ J)
    {h : ℤ} (hh : |h| ≤ (H₀ : ℤ))
    {S_bad : Finset ℕ} (hne : S_bad.Nonempty) (hS_sub : S_bad ⊆ Finset.Ico 1 (2 ^ k))
    (u ξ η : ℕ → ℤ)
    (hmod : ∀ r ∈ S_bad, (2 : ℤ) ^ k * η r - (r : ℤ) * (3 : ℤ) ^ M = ξ r)
    (hξ_bd : ∀ r ∈ S_bad, |ξ r| ≤ (2 : ℤ) ^ (k - 1))
    (hdvd : ∀ r ∈ S_bad, (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ R * u r - (ξ r + (2 : ℤ) ^ k * h))
    (hu_bd : ∀ r ∈ S_bad, 26 * |u r| < (3 : ℤ) ^ (j_a + 1))
    (hgap : (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) < 13 * (3 : ℤ) ^ (J - j_a)) :
    ∃ (u₀ ξ₀ : ℤ), Nat.Coprime u₀.natAbs ξ₀.natAbs ∧ ξ₀ ≠ 0 ∧
      (∀ r ∈ S_bad, ∃ m : ℤ, u r = m * u₀ ∧ ξ r + (2 : ℤ) ^ k * h = m * ξ₀) ∧
      13 * (S_bad.card : ℤ) * |u₀| < (3 : ℤ) ^ (j_a + 1) ∧
      ((S_bad.card - 1 : ℕ) : ℤ) * |ξ₀| ≤ (2 : ℤ) ^ k := by
  have hS_pos : 1 ≤ S_bad.card := Finset.Nonempty.card_pos hne
  let ξ_t : ℕ → ℤ := fun r => ξ r + (2 : ℤ) ^ k * h
  have hB_pos : (0 : ℤ) < (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) := by positivity
  have hlock : ∀ r ∈ S_bad, ξ_t r ≠ 0 ∧ |ξ_t r| ≤ (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) := by
    intro r hr
    have hico := Finset.mem_Ico.mp (hS_sub hr)
    have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    have hξ_lt : |ξ r| < (2 : ℤ) ^ k := by
      have hp : (2 : ℤ) ^ (k - 1) < (2 : ℤ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
      have := hξ_bd r hr; omega
    have hξ_ne : ξ r ≠ 0 := by
      intro h0
      have hm := hmod r hr
      rw [h0] at hm
      have hcop : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ M) := IsCoprime.pow (by decide : IsCoprime (2 : ℤ) 3)
      have h2r : (2 : ℤ) ^ k ∣ (r : ℤ) := hcop.dvd_of_dvd_mul_right ⟨η r, by linarith⟩
      have hle : (2 : ℤ) ^ k ≤ (r : ℤ) := Int.le_of_dvd (by exact_mod_cast hico.1) h2r
      have hr2 : (r : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hico.2
      omega
    have hndvd : ¬ ((2 : ℤ) ^ k ∣ ξ_t r) := by
      intro hdiv
      have hdiv_r : (2 : ℤ) ^ k ∣ ξ r := by
        have hsub := dvd_sub hdiv ⟨h, mul_comm _ _⟩
        have hid : ξ_t r - h * (2 : ℤ) ^ k = ξ r := by dsimp [ξ_t]; ring
        rwa [hid] at hsub
      have hdvd_abs : (2 : ℤ) ^ k ∣ |ξ r| := by
        rcases abs_choice (ξ r) with hc | hc <;> rw [hc]
        · exact hdiv_r
        · exact hdiv_r.neg_right
      have hle : (2 : ℤ) ^ k ≤ |ξ r| := Int.le_of_dvd (abs_pos.mpr hξ_ne) hdvd_abs
      omega
    refine ⟨fun h0 => hndvd (by rw [h0]; exact dvd_zero _), ?_⟩
    calc |ξ_t r| ≤ |ξ r| + |(2 : ℤ) ^ k * h| := abs_add_le _ _
      _ = |ξ r| + (2 : ℤ) ^ k * |h| := by rw [abs_mul, abs_of_pos h2k_pos]
      _ ≤ (2 : ℤ) ^ k + (2 : ℤ) ^ k * (H₀ : ℤ) := by
          have := mul_le_mul_of_nonneg_left hh h2k_pos.le; linarith
      _ = (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) := by ring
  obtain ⟨r_star, hr_star⟩ := hne
  let g_nat : ℕ := Int.gcd (u r_star).natAbs (ξ_t r_star).natAbs
  have hξstar_ne : ξ_t r_star ≠ 0 := (hlock r_star hr_star).1
  have hg_pos : 0 < g_nat := Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_ne_zero (fun h0 => hξstar_ne (Int.natAbs_eq_zero.mp h0)))
  let g : ℤ := (g_nat : ℤ)
  have hg_u : g ∣ u r_star := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_ξ : g ∣ ξ_t r_star := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let u₀ : ℤ := u r_star / g
  let ξ₀ : ℤ := ξ_t r_star / g
  have hu_eq : u r_star = u₀ * g := (Int.ediv_mul_cancel hg_u).symm
  have hξ_eq : ξ_t r_star = ξ₀ * g := (Int.ediv_mul_cancel hg_ξ).symm
  have hξ0_ne : ξ₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hξ_eq; exact hξstar_ne hξ_eq
  have hcop_nat : Nat.Coprime u₀.natAbs ξ₀.natAbs := by
    have hg_ne0 : g_nat ≠ 0 := hg_pos.ne'
    have hna_u : u₀.natAbs = (u r_star).natAbs / g_nat := by
      have : (u r_star).natAbs = u₀.natAbs * g_nat := by
        calc (u r_star).natAbs = (u₀ * g).natAbs := by rw [hu_eq]
          _ = u₀.natAbs * g_nat := by rw [Int.natAbs_mul]; simp [g]
      exact Nat.eq_div_of_mul_eq_left hg_ne0 this.symm
    have hna_ξ : ξ₀.natAbs = (ξ_t r_star).natAbs / g_nat := by
      have : (ξ_t r_star).natAbs = ξ₀.natAbs * g_nat := by
        calc (ξ_t r_star).natAbs = (ξ₀ * g).natAbs := by rw [hξ_eq]
          _ = ξ₀.natAbs * g_nat := by rw [Int.natAbs_mul]; simp [g]
      exact Nat.eq_div_of_mul_eq_left hg_ne0 this.symm
    rw [hna_u, hna_ξ]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_z : IsCoprime u₀ ξ₀ := Int.isCoprime_iff_nat_coprime.mpr hcop_nat
  have hray : ∀ r ∈ S_bad, ∃ m : ℤ, u r = m * u₀ ∧ ξ_t r = m * ξ₀ := by
    intro r hr
    have hcol := lattice_collinear_gen hj hB_pos (hdvd r_star hr_star) (hdvd r hr) (hu_bd r_star hr_star)
      (hu_bd r hr) (hlock r_star hr_star).2 (hlock r hr).2 hgap
    have hg_ne0 : g ≠ 0 := by dsimp [g]; exact_mod_cast hg_pos.ne'
    have hcol_prim : u₀ * ξ_t r = u r * ξ₀ := by
      have hmul : g * (u₀ * ξ_t r) = g * (u r * ξ₀) := by
        calc g * (u₀ * ξ_t r) = (u₀ * g) * ξ_t r := by ring
          _ = u r_star * ξ_t r := by rw [← hu_eq]
          _ = u r * ξ_t r_star := hcol
          _ = u r * (ξ₀ * g) := by rw [hξ_eq]
          _ = g * (u r * ξ₀) := by ring
      exact mul_left_cancel₀ hg_ne0 hmul
    have hdvd_ξ : ξ₀ ∣ ξ_t r := hcop_z.symm.dvd_of_dvd_mul_left ⟨u r, by rw [hcol_prim]; ring⟩
    rcases hdvd_ξ with ⟨m, hm⟩
    refine ⟨m, ?_, by rw [hm, mul_comm]⟩
    have hu_mul : u r * ξ₀ = (m * u₀) * ξ₀ := by
      calc u r * ξ₀ = u₀ * ξ_t r := hcol_prim.symm
        _ = u₀ * (ξ₀ * m) := by rw [hm]
        _ = (m * u₀) * ξ₀ := by ring
    exact mul_right_cancel₀ hξ0_ne hu_mul
  have hξ_inj : Set.InjOn ξ_t (S_bad : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hS_sub hr₁; have h2 := hS_sub hr₂
    rw [Finset.mem_coe] at hr₁ hr₂
    have hsub_ξ : ξ r₁ = ξ r₂ := by dsimp [ξ_t] at heq; omega
    have hdiv_3 : (2 : ℤ) ^ k ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (3 : ℤ) ^ M := by
      refine ⟨η r₁ - η r₂, ?_⟩
      linarith [hmod r₁ hr₁, hmod r₂ hr₂]
    have hcop : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ M) := IsCoprime.pow (by decide : IsCoprime (2 : ℤ) 3)
    have hdiv_r : (2 : ℤ) ^ k ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcop.dvd_of_dvd_mul_right hdiv_3
    have hr1_lt : (r₁ : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast (Finset.mem_Ico.mp h1).2
    have hr2_lt : (r₂ : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast (Finset.mem_Ico.mp h2).2
    by_contra hne_r
    have hdvd_abs : (2 : ℤ) ^ k ∣ |(r₁ : ℤ) - (r₂ : ℤ)| := by
      rcases abs_choice ((r₁ : ℤ) - (r₂ : ℤ)) with hc | hc <;> rw [hc]
      · exact hdiv_r
      · exact hdiv_r.neg_right
    have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne_r))) hdvd_abs
    have hlt_abs : |(r₁ : ℤ) - (r₂ : ℤ)| < (2 : ℤ) ^ k := by rw [abs_lt]; omega
    omega
  choose m_fn hm_prop using hray
  let M_set : Finset ℤ := S_bad.attach.image (fun p => m_fn p.1 p.2)
  have hm_attach_inj : Function.Injective (fun p : S_bad => m_fn p.1 p.2) := by
    intro p₁ p₂ heq
    have h1 := (hm_prop p₁.1 p₁.2).2
    have h2 := (hm_prop p₂.1 p₂.2).2
    have hp_eq : p₁.1 = p₂.1 := hξ_inj p₁.2 p₂.2 (by dsimp only at heq; rw [h1, h2, heq])
    exact Subtype.ext hp_eq
  have hM_card : M_set.card = S_bad.card := by
    dsimp [M_set]
    rw [Finset.card_image_of_injective _ hm_attach_inj, Finset.card_attach]
  have hM_ne : M_set.Nonempty := ⟨m_fn r_star hr_star, Finset.mem_image.mpr ⟨⟨r_star, hr_star⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hM_nz : ∀ m ∈ M_set, m ≠ 0 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨r, hr⟩, _, rfl⟩
    intro hm0
    have h0 := (hm_prop r hr).2
    rw [hm0, zero_mul] at h0
    exact (hlock r hr).1 h0
  let m_max := M_set.max' hM_ne
  let m_min := M_set.min' hM_ne
  have hspan : (S_bad.card - 1 : ℤ) ≤ m_max - m_min := by
    have hsub_ico : M_set ⊆ Finset.Icc m_min m_max := fun m hm =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le M_set m hm, Finset.le_max' M_set m hm⟩
    have hle := Finset.card_le_card hsub_ico
    rw [Int.card_Icc, hM_card] at hle
    omega
  have h_ico_span : ∀ r ∈ S_bad, ξ r + (2 : ℤ) ^ k * h ∈
      Finset.Icc (-(2 : ℤ) ^ (k - 1) + (2 : ℤ) ^ k * h) ((2 : ℤ) ^ (k - 1) + (2 : ℤ) ^ k * h) := by
    intro r hr
    have := abs_le.mp (hξ_bd r hr)
    rw [Finset.mem_Icc]; omega
  rcases Finset.mem_image.mp (Finset.max'_mem M_set hM_ne) with ⟨⟨r_hi, hr_hi⟩, _, hm_hi⟩
  rcases Finset.mem_image.mp (Finset.min'_mem M_set hM_ne) with ⟨⟨r_lo, hr_lo⟩, _, hm_lo⟩
  have hξ_span : (m_max - m_min) * |ξ₀| ≤ (2 : ℤ) ^ k := by
    have h_hi := Finset.mem_Icc.mp (h_ico_span r_hi hr_hi)
    have h_lo := Finset.mem_Icc.mp (h_ico_span r_lo hr_lo)
    have hdiff_abs : |(ξ r_hi + (2 : ℤ) ^ k * h) - (ξ r_lo + (2 : ℤ) ^ k * h)| ≤ (2 : ℤ) ^ k := by
      have h2k_eq : 2 * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one]
        ring
      rw [abs_le]; omega
    have hprod_eq : |(ξ r_hi + (2 : ℤ) ^ k * h) - (ξ r_lo + (2 : ℤ) ^ k * h)| = (m_max - m_min) * |ξ₀| := by
      have hhi_eq : ξ r_hi + (2 : ℤ) ^ k * h = m_max * ξ₀ := by
        simpa [ξ_t, hm_hi] using (hm_prop r_hi hr_hi).2
      have hlo_eq : ξ r_lo + (2 : ℤ) ^ k * h = m_min * ξ₀ := by
        simpa [ξ_t, hm_lo] using (hm_prop r_lo hr_lo).2
      rw [hhi_eq, hlo_eq, ← sub_mul, abs_mul]
      have hm_le : m_min ≤ m_max := Finset.min'_le M_set _ (Finset.max'_mem M_set hM_ne)
      rw [abs_of_nonneg (sub_nonneg.mpr hm_le)]
    linarith
  have hξ_cap : ((S_bad.card - 1 : ℕ) : ℤ) * |ξ₀| ≤ (2 : ℤ) ^ k := by
    have hcast_s : ((S_bad.card - 1 : ℕ) : ℤ) = (S_bad.card : ℤ) - 1 := by omega
    rw [hcast_s]
    exact (mul_le_mul_of_nonneg_right hspan (abs_nonneg _)).trans hξ_span
  have hex_max_abs : ∃ (r_abs : ℕ) (hr_abs : r_abs ∈ S_bad), (S_bad.card : ℤ) ≤ 2 * |m_fn r_abs hr_abs| := by
    let abs_set := M_set.image (fun m : ℤ => |m|)
    have hA_ne : abs_set.Nonempty :=
      ⟨|m_max|, Finset.mem_image.mpr ⟨m_max, Finset.max'_mem M_set hM_ne, rfl⟩⟩
    let B_m : ℤ := abs_set.max' hA_ne
    have hBm_mem := Finset.max'_mem abs_set hA_ne
    rcases Finset.mem_image.mp hBm_mem with ⟨m_pick, hm_pick, hm_abs_eq⟩
    rcases Finset.mem_image.mp hm_pick with ⟨⟨r_abs, hr_abs⟩, _, hm_eq⟩
    have hsub_pm : M_set ⊆ (Finset.Icc (-B_m) B_m).erase 0 := by
      intro m hm
      refine Finset.mem_erase.mpr ⟨hM_nz m hm, Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
      exact Finset.le_max' abs_set |m| (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    have hB_pos_m : 0 < B_m := by
      have hm_pos : 0 < |m_pick| := abs_pos.mpr (hM_nz m_pick hm_pick)
      change |m_pick| = B_m at hm_abs_eq
      omega
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-B_m) B_m := by
      rw [Finset.mem_Icc]; omega
    have hcard_er : ((Finset.Icc (-B_m) B_m).erase 0).card = (2 * B_m).toNat := by
      rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
      omega
    have hc := Finset.card_le_card hsub_pm
    rw [hM_card, hcard_er] at hc
    have hc_z : (S_bad.card : ℤ) ≤ 2 * B_m := by
      have : (S_bad.card : ℤ) ≤ ((2 * B_m).toNat : ℤ) := by exact_mod_cast hc
      rwa [Int.toNat_of_nonneg (by omega)] at this
    refine ⟨r_abs, hr_abs, ?_⟩
    have hm_r_eq : |m_fn r_abs hr_abs| = B_m := by
      change m_fn r_abs hr_abs = m_pick at hm_eq
      rw [hm_eq]; exact hm_abs_eq
    linarith
  rcases hex_max_abs with ⟨r_abs, hr_abs, hm_abs_bd⟩
  have hu_abs_eq : |u r_abs| = |m_fn r_abs hr_abs| * |u₀| := by
    rw [(hm_prop r_abs hr_abs).1, abs_mul]
  have hu_cap : 13 * (S_bad.card : ℤ) * |u₀| < (3 : ℤ) ^ (j_a + 1) := by
    have hu0_nn : 0 ≤ |u₀| := abs_nonneg _
    calc 13 * (S_bad.card : ℤ) * |u₀|
        ≤ 13 * (2 * |m_fn r_abs hr_abs|) * |u₀| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_abs_bd (by norm_num)) hu0_nn
      _ = 26 * |u r_abs| := by rw [hu_abs_eq]; ring
      _ < (3 : ℤ) ^ (j_a + 1) := hu_bd r_abs hr_abs
  exact ⟨u₀, ξ₀, hcop_nat, hξ0_ne, fun r hr => ⟨m_fn r hr, hm_prop r hr⟩, hu_cap, hξ_cap⟩

/-! ## 5. Packaged Principal Declaration (`#585`) -/

/-- **Principal Declaration `#585`:** Unconditional (`0`-premise) Even-Step Ballot Swap-Hypercube,
Discrete Two-Window Trapezoid Transfer, Zero-`sqrt(B)` Conditioned Bridge Supermartingale, &
Collinearity Ray Multiplicity Theorem:
1. Unpinned even-step ballot inclusion `IsStrictBallotWord (2 * P) w → evenStepBallotWord P w`,
   exact `2^(swapCount σ)` swap-hypercube fibre size (`DE-0185` bypass), and exact cosine-product
   exponential sum norm equality.
2. Non-negative `M`-periodic discrete two-window trapezoid covering `1 ≤ trapPhi1 Y + trapPhi2 Y`,
   wrap cap `≤ 2`, product-of-Dirichlet-kernels `O(|h|^-2)` Fourier decay, Jordan bound, and
   `∑_{h ∈ Ico H₀ N} 1 / h^2 ≤ 2 / H₀`.
3. Zero-`sqrt(B)` finite-filtration conditioned bridge supermartingale bound
   `≤ bad_corridor + (1 - p_min * δ_c)^R * total_mass` (`DE-0202` bypass).
4. Lifted `v_3` non-vanishing lock `u_a ≠ 0`, quiet-slab cap -> loud-step divergence bound
   `j s_hi - j s_lo ≤ Δ_max + (Δ_max + 2) * R`, and `#584`-upgraded primitive-ray collinearity
   multiplicity caps `13 * S_bad.card * |u₀| < 3^(j_a + 1)` and `((S_bad.card - 1 : ℕ) : ℤ) * |ξ₀| ≤ 2^k`. -/
theorem even_step_ballot_swap_trapezoid_conditioned_supermartingale_and_thinning_bridge :
    ((∀ {P : ℕ} {w : ℕ → Bool}, IsStrictBallotWord (2 * P) w → evenStepBallotWord P w) ∧
      (∀ {P M : ℕ} {σ : Fin P → Fin 3}, IsEvenStepBallotSkeleton P M σ →
        (∀ τ : Fin P → Bool, evenStepBallotWord P (wordOfSkel σ τ) ∧
          onesTotal (2 * P) (wordOfSkel σ τ) = M) ∧
        (skelSwapChoices σ).card = 2 ^ swapCount σ) ∧
      (∀ (P : ℕ) (σ : Fin P → Fin 3) (γ : ℝ),
        ‖∑ τ ∈ skelSwapChoices σ,
          Complex.exp (2 * Real.pi * Complex.I * (γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℂ))‖ =
        (2 : ℝ) ^ swapCount σ *
          ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
            |Real.cos (Real.pi * (γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) : ℕ) : ℝ)))|)) ∧
    ((∀ {M : ℕ}, 16 ≤ M → ∀ Y : ℤ,
        0 ≤ trapPhi1 M Y ∧ 0 ≤ trapPhi2 M Y ∧
        ((0 ≤ Y ∧ Y < (M : ℤ)) → 1 ≤ trapPhi1 M Y + trapPhi2 M Y) ∧
        (∑ n ∈ ({-1, 0, 1} : Finset ℤ), (trapPhi1 M (Y + n * (M : ℤ)) + trapPhi2 M (Y + n * (M : ℤ)))) ≤ 2) ∧
      (∀ (W L_A : ℕ), 1 ≤ W → ∀ θ : ℝ, Real.sin (Real.pi * θ) ≠ 0 →
        ‖∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
            (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ))‖ ≤
          1 / ((W : ℝ) * |Real.sin (Real.pi * θ)| ^ 2)) ∧
      (∀ t : ℝ, |t| ≤ 1 / 2 → 2 * |t| ≤ |Real.sin (Real.pi * t)|) ∧
      (∀ H₀ N : ℕ, 2 ≤ H₀ →
        (∑ h ∈ Finset.Ico H₀ N, (1 : ℝ) / ((h : ℝ) ^ 2)) ≤ 2 / (H₀ : ℝ))) ∧
    (∀ (n R : ℕ) (wt : (Fin n → Fin 3) → ℝ) (good : (Fin n → Fin 3) → Prop)
      (loudCount : (Fin n → Fin 3) → ℕ) (prodCos : (Fin n → Fin 3) → ℝ)
      (p_min δ_c : ℝ),
      0 ≤ p_min → p_min ≤ 1 → 0 ≤ δ_c → δ_c ≤ 1 →
      IsConditionedBridgeSystem n wt good loudCount prodCos p_min δ_c →
      (∑ σ : Fin n → Fin 3, wt σ * prodCos σ) ≤
        (∑ σ ∈ Finset.univ.filter (fun σ => ¬ (good σ ∧ R ≤ loudCount σ)), wt σ) +
          (1 - p_min * δ_c) ^ R * ∑ σ : Fin n → Fin 3, wt σ) ∧
    ((∀ {k M r H₀ j_a j_b E : ℕ},
        1 ≤ k → 1 ≤ r → r < 2 ^ k →
        ∀ {η_r ξ_r h u_a : ℤ},
        (2 : ℤ) ^ k * η_r - (r : ℤ) * (3 : ℤ) ^ M = ξ_r →
        |ξ_r| ≤ (2 : ℤ) ^ (k - 1) → |h| ≤ (H₀ : ℤ) →
        (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) < (3 : ℤ) ^ (j_a + 1) →
        j_a ≤ j_b →
        (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ E * u_a - (ξ_r + (2 : ℤ) ^ k * h) →
        (ξ_r + (2 : ℤ) ^ k * h ≠ 0) ∧
          |ξ_r + (2 : ℤ) ^ k * h| ≤ (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) ∧ u_a ≠ 0) ∧
      (∀ {s_lo Δ_max : ℕ} (j : ℕ → ℕ) (isLoud : ℕ → Bool),
        (∀ t : ℕ, s_lo ≤ t → j t ≤ j (t + 1) ∧ j (t + 1) ≤ j t + 2) →
        ∀ d : ℕ,
          (∀ a b : ℕ, s_lo ≤ a → a ≤ b → b ≤ s_lo + d →
            (∀ t : ℕ, a ≤ t → t < b → isLoud t = false) → j b - j a ≤ Δ_max) →
          j (s_lo + d) - j s_lo ≤
            Δ_max + (Δ_max + 2) * ((Finset.Ico s_lo (s_lo + d)).filter (fun s => isLoud s = true)).card) ∧
      (∀ {R J j_a k H₀ M : ℕ}, 1 ≤ k → j_a ≤ J →
        ∀ {h : ℤ}, |h| ≤ (H₀ : ℤ) →
        ∀ {S_bad : Finset ℕ}, S_bad.Nonempty → S_bad ⊆ Finset.Ico 1 (2 ^ k) →
        ∀ (u ξ η : ℕ → ℤ),
        (∀ r ∈ S_bad, (2 : ℤ) ^ k * η r - (r : ℤ) * (3 : ℤ) ^ M = ξ r) →
        (∀ r ∈ S_bad, |ξ r| ≤ (2 : ℤ) ^ (k - 1)) →
        (∀ r ∈ S_bad, (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ R * u r - (ξ r + (2 : ℤ) ^ k * h)) →
        (∀ r ∈ S_bad, 26 * |u r| < (3 : ℤ) ^ (j_a + 1)) →
        (2 : ℤ) ^ k * ((H₀ : ℤ) + 1) < 13 * (3 : ℤ) ^ (J - j_a) →
        ∃ (u₀ ξ₀ : ℤ), Nat.Coprime u₀.natAbs ξ₀.natAbs ∧ ξ₀ ≠ 0 ∧
          (∀ r ∈ S_bad, ∃ m : ℤ, u r = m * u₀ ∧ ξ r + (2 : ℤ) ^ k * h = m * ξ₀) ∧
          13 * (S_bad.card : ℤ) * |u₀| < (3 : ℤ) ^ (j_a + 1) ∧
          ((S_bad.card - 1 : ℕ) : ℤ) * |ξ₀| ≤ (2 : ℤ) ^ k)) :=
  ⟨⟨fun {_P _w} hw => strictBallotWord_implies_evenStepBallotWord hw,
    fun {_P _M _σ} hσ => evenStepBallot_unpinned_fiber_card hσ,
    fun _P σ γ => evenStepBallot_fiber_swap_norm_eq σ γ⟩,
   ⟨fun {_M} hM Y => discrete_trapezoid_covering_and_periodic_cap hM Y,
    fun W L_A hW θ hsin => discrete_trapezoid_fourier_and_quadratic_tail.1 W L_A hW θ hsin,
    discrete_trapezoid_fourier_and_quadratic_tail.2.1,
    discrete_trapezoid_fourier_and_quadratic_tail.2.2⟩,
   conditioned_bridge_supermartingale_le,
   ⟨fun {_k _M _r _H₀ _j_a _j_b _E} hk hr1 hr2 {_η_r _ξ_r _h _u_a} hmod hξ hh hcut hj hdvd =>
      lifted_bohr_v3_nonvanishing_lock hk hr1 hr2 hmod hξ hh hcut hj hdvd,
    fun {_s_lo _Δ_max} j isLoud hstep d hquiet => quiet_slab_cap_forces_loud_step_count j isLoud hstep d hquiet,
    fun {_R _J _j_a _k _H₀ _M} hk hj {_h} hh {_S_bad} hne hsub u ξ η hmod hξ hdvd hu hgap =>
      bohr_quiet_slab_primitive_ray_multiplicity_caps hk hj hh hne hsub u ξ η hmod hξ hdvd hu hgap⟩⟩

end CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore

/- APAF Bioinformatics | EvenStepBallotSwapTrapezoidSupermartingaleCore.lean | Approved | 2026-12-26 -/
