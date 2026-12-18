/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase

/-!
# Log-Concavity `k`-th Root Left-of-Mode `p₁` Floor & Concrete Escape Union Bound (`#588` Base)

Submodule 2 for `#588` (`TwoStepVerticalSupermartingaleAndLeftModeCore`):
1. **Unconditional Log-Concavity `k`-th Root Left-of-Mode `p₁` Floor:**
   Proves `(f (j₀ + k + 1))^k * f j₀ ≤ (f (j₀ + k))^(k + 1)` from `IsLogConcaveInterval`,
   closing the left-of-mode `p₁` floor on `ballotDPCount` via `#586`'s double-counting law.
2. **Concrete Superharmonic Escape Quotient & Union Bound:**
   Constructs `ballotEscapeDP / ballotDPCount`, proves every superharmonic hypothesis required
   by `#587`'s `conditioned_corridor_vertex_loud_le`, and bounds `pEscBallot 0 0` explicitly by
   `(∑_{s < P, j ∈ [0, M], ¬ inG s j} prefWt s j * D(P - s, s, j)) / D(P, 0, 0)`.
-/

namespace CollatzAnalytic.LogConcavityKRootAndCorridorEscapeBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase
open CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase

/-- **Log-Concavity `k`-th Root Ratio Bound:**
For any `IsLogConcaveInterval` function `f : ℤ → ℕ`, `j₀ : ℤ`, and `k : ℕ` (`1 ≤ k`),
`(f (j₀ + k + 1) : ℝ) ^ k * (f j₀ : ℝ) ≤ (f (j₀ + k) : ℝ) ^ (k + 1)`. -/
theorem log_concave_ratio_pow_le {f : ℤ → ℕ} (hf : IsLogConcaveInterval f)
    (j₀ : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (f (j₀ + (k : ℤ) + 1) : ℝ) ^ k * (f j₀ : ℝ) ≤ (f (j₀ + (k : ℤ)) : ℝ) ^ (k + 1) := by
  have hcross_nat : ∀ a b : ℤ, a ≤ b → f (b + 1) * f a ≤ f b * f (a + 1) := by
    intro a b hab
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg.mpr hab)
    have hb_eq : b = a + (n : ℤ) := by omega
    rw [hb_eq]
    have hind_n : ∀ m : ℕ, f (a + (m : ℤ) + 1) * f a ≤ f (a + (m : ℤ)) * f (a + 1) := by
      intro m
      induction m with
      | zero => simp [mul_comm]
      | succ m ih =>
          rw [Nat.cast_succ, show a + ((m : ℤ) + 1) + 1 = a + (m : ℤ) + 2 by omega,
            show a + ((m : ℤ) + 1) = a + (m : ℤ) + 1 by omega]
          by_cases hz : f (a + (m : ℤ) + 1) = 0
          · by_cases hposa : 0 < f a ∧ 0 < f (a + (m : ℤ) + 2)
            · exfalso
              have := hf.2 a (a + (m : ℤ) + 1) (a + (m : ℤ) + 2) (by omega) (by omega) hposa.1 hposa.2
              omega
            · have : f a = 0 ∨ f (a + (m : ℤ) + 2) = 0 := by omega
              rcases this with ha0 | hb0
              · simp [hz, ha0]
              · simp [hz, hb0]
          · have hpos_mid : 0 < f (a + (m : ℤ) + 1) := Nat.pos_of_ne_zero hz
            have hlc := hf.1 (a + (m : ℤ) + 1)
            have hlc' : f (a + (m : ℤ)) * f (a + (m : ℤ) + 2) ≤ f (a + (m : ℤ) + 1) ^ 2 := by
              simpa [show a + (m : ℤ) + 1 - 1 = a + (m : ℤ) by omega,
                show a + (m : ℤ) + 1 + 1 = a + (m : ℤ) + 2 by omega] using hlc
            have hmul : (f (a + (m : ℤ) + 2) * f a) * f (a + (m : ℤ) + 1) ≤
                (f (a + (m : ℤ) + 1) * f (a + 1)) * f (a + (m : ℤ) + 1) := by
              calc (f (a + (m : ℤ) + 2) * f a) * f (a + (m : ℤ) + 1)
                  = f (a + (m : ℤ) + 2) * (f (a + (m : ℤ) + 1) * f a) := by ring
                _ ≤ f (a + (m : ℤ) + 2) * (f (a + (m : ℤ)) * f (a + 1)) :=
                    Nat.mul_le_mul_left _ ih
                _ = (f (a + (m : ℤ)) * f (a + (m : ℤ) + 2)) * f (a + 1) := by ring
                _ ≤ (f (a + (m : ℤ) + 1) ^ 2) * f (a + 1) := Nat.mul_le_mul_right _ hlc'
                _ = (f (a + (m : ℤ) + 1) * f (a + 1)) * f (a + (m : ℤ) + 1) := by ring
            exact Nat.le_of_mul_le_mul_right hmul hpos_mid
    exact hind_n n
  have hnat : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      f (j₀ + (k : ℤ) + 1) ^ t * f (j₀ + (k : ℤ) - (t : ℤ)) ≤ f (j₀ + (k : ℤ)) ^ (t + 1) := by
    intro t ht1 htk
    induction t with
    | zero => omega
    | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · have hlc := hf.1 (j₀ + (k : ℤ))
          simpa [pow_one, mul_comm, show (1 + 1 : ℕ) = 2 by rfl] using hlc
        · have iht := ih ht_pos (by omega)
          have hc := hcross_nat (j₀ + (k : ℤ) - ((t + 1 : ℕ) : ℤ)) (j₀ + (k : ℤ)) (by omega)
          have hshift : j₀ + (k : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = j₀ + (k : ℤ) - (t : ℤ) := by omega
          rw [hshift] at hc
          calc f (j₀ + (k : ℤ) + 1) ^ (t + 1) * f (j₀ + (k : ℤ) - ((t + 1 : ℕ) : ℤ))
              = f (j₀ + (k : ℤ) + 1) ^ t *
                  (f (j₀ + (k : ℤ) + 1) * f (j₀ + (k : ℤ) - ((t + 1 : ℕ) : ℤ))) := by ring
            _ ≤ f (j₀ + (k : ℤ) + 1) ^ t * (f (j₀ + (k : ℤ)) * f (j₀ + (k : ℤ) - (t : ℤ))) :=
                Nat.mul_le_mul_left _ hc
            _ = f (j₀ + (k : ℤ)) * (f (j₀ + (k : ℤ) + 1) ^ t * f (j₀ + (k : ℤ) - (t : ℤ))) := by ring
            _ ≤ f (j₀ + (k : ℤ)) * f (j₀ + (k : ℤ)) ^ (t + 1) := Nat.mul_le_mul_left _ iht
            _ = f (j₀ + (k : ℤ)) ^ (t + 1 + 1) := by ring
  have hmain := hnat k hk le_rfl
  rw [add_sub_cancel_right] at hmain
  exact_mod_cast hmain

/-- **Unconditional Left-of-Mode Log-Concave `k`-th Root `p₁` Floor:**
Combines `log_concave_ratio_pow_le` with `#586`'s `evenStepBallot_completion_double_count`
and any boundary upper bound `d₁ ≤ B_ratio^k * d(j₀)` to bound `d₂ ≤ B_ratio * d₁` and
prove `2 / (2 + (2*r - m)/(m + 1) + B_ratio) ≤ (2 * d₁) / (d₀ + 2 * d₁ + d₂)`. -/
theorem left_of_mode_k_root_p1_floor {M r s j k : ℕ} (hk : 1 ≤ k)
    (hsr : 4 ^ (s + 1 + r) < 3 ^ M) (hj1_le : j + 1 ≤ M) (hrem_le : M - j ≤ 2 * r)
    (hsj0 : 4 ^ (s + 1) < 3 ^ j) (j₀ : ℤ) (hj0_eq : j₀ + (k : ℤ) = ((j + 1 : ℕ) : ℤ))
    (B_ratio : ℝ) (hB : 0 ≤ B_ratio)
    (hj0_pos : 0 < ballotDPCount M r (s + 1) j₀)
    (hj1_pos : 0 < ballotDPCount M r (s + 1) (j + 1))
    (hbr : (ballotDPCount M r (s + 1) (j + 1) : ℝ) ≤
      B_ratio ^ k * (ballotDPCount M r (s + 1) j₀ : ℝ)) :
    let d0 := (ballotDPCount M r (s + 1) j : ℝ)
    let d1 := (ballotDPCount M r (s + 1) (j + 1) : ℝ)
    let d2 := (ballotDPCount M r (s + 1) (j + 2) : ℝ)
    let m : ℝ := ((M - (j + 1) : ℕ) : ℝ)
    2 / (2 + ((2 * r : ℝ) - m) / (m + 1) + B_ratio) ≤ (2 * d1) / (d0 + 2 * d1 + d2) := by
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
      (2 * r - m_nat) * ballotDPCount M r (s + 1) (j + 1) := by rw [← hm0]; exact hdc
  have hd0_le_r : ((m_nat + 1 : ℕ) : ℝ) * (ballotDPCount M r (s + 1) j : ℝ) ≤
      ((2 * r - m_nat : ℕ) : ℝ) * (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by exact_mod_cast hd0_le_nat
  have hm_le_2r : m_nat ≤ 2 * r := by omega
  have h2rm_cast : ((2 * r - m_nat : ℕ) : ℝ) = (2 * r : ℝ) - (m_nat : ℝ) := by
    rw [Nat.cast_sub hm_le_2r]; push_cast; rfl
  have hm1_cast : ((m_nat + 1 : ℕ) : ℝ) = (m_nat : ℝ) + 1 := by push_cast; rfl
  rw [h2rm_cast, hm1_cast] at hd0_le_r
  have hlc := log_concave_ratio_pow_le (ballotDP_isLogConcaveInterval M r (s + 1)) j₀ k hk
  rw [hj0_eq, show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by omega] at hlc
  have hd0_j0_pos : (0 : ℝ) < (ballotDPCount M r (s + 1) j₀ : ℝ) := by exact_mod_cast hj0_pos
  have hd1_pos : (0 : ℝ) < (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by exact_mod_cast hj1_pos
  have hd2_nn : (0 : ℝ) ≤ (ballotDPCount M r (s + 1) (j + 2) : ℝ) := Nat.cast_nonneg _
  have hd2_pow : (ballotDPCount M r (s + 1) (j + 2) : ℝ) ^ k ≤
      (B_ratio * (ballotDPCount M r (s + 1) (j + 1) : ℝ)) ^ k := by
    have hmul : (ballotDPCount M r (s + 1) (j + 2) : ℝ) ^ k * (ballotDPCount M r (s + 1) j₀ : ℝ) ≤
        (B_ratio * (ballotDPCount M r (s + 1) (j + 1) : ℝ)) ^ k * (ballotDPCount M r (s + 1) j₀ : ℝ) := by
      calc (ballotDPCount M r (s + 1) (j + 2) : ℝ) ^ k * (ballotDPCount M r (s + 1) j₀ : ℝ)
          ≤ (ballotDPCount M r (s + 1) (j + 1) : ℝ) ^ (k + 1) := hlc
        _ = (ballotDPCount M r (s + 1) (j + 1) : ℝ) * (ballotDPCount M r (s + 1) (j + 1) : ℝ) ^ k := by
            ring
        _ ≤ (B_ratio ^ k * (ballotDPCount M r (s + 1) j₀ : ℝ)) *
              (ballotDPCount M r (s + 1) (j + 1) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hbr (pow_nonneg hd1_pos.le k)
        _ = (B_ratio * (ballotDPCount M r (s + 1) (j + 1) : ℝ)) ^ k *
              (ballotDPCount M r (s + 1) j₀ : ℝ) := by rw [mul_pow]; ring
    exact le_of_mul_le_mul_right hmul hd0_j0_pos
  have hd2_le_d1 : (ballotDPCount M r (s + 1) (j + 2) : ℝ) ≤
      B_ratio * (ballotDPCount M r (s + 1) (j + 1) : ℝ) :=
    le_of_pow_le_pow_left₀ (by omega) (mul_nonneg hB hd1_pos.le) hd2_pow
  have hm1_pos : (0 : ℝ) < (m_nat : ℝ) + 1 := by positivity
  have hd0_div : (ballotDPCount M r (s + 1) j : ℝ) ≤
      (((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1)) * (ballotDPCount M r (s + 1) (j + 1) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm1_pos]; linarith
  have hd0_nn : (0 : ℝ) ≤ (ballotDPCount M r (s + 1) j : ℝ) := Nat.cast_nonneg _
  have hden_pos : (0 : ℝ) < (ballotDPCount M r (s + 1) j : ℝ) +
      2 * (ballotDPCount M r (s + 1) (j + 1) : ℝ) + (ballotDPCount M r (s + 1) (j + 2) : ℝ) := by
    linarith
  have h2_pos : (0 : ℝ) < 2 + ((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1) + B_ratio := by
    have : 0 ≤ ((2 * r : ℝ) - (m_nat : ℝ)) / ((m_nat : ℝ) + 1) :=
      div_nonneg (by rw [← h2rm_cast]; exact Nat.cast_nonneg _) hm1_pos.le
    linarith
  rw [div_le_div_iff₀ h2_pos hden_pos]
  nlinarith

/-- Exact weighted escape-count recursion on `ballotDPCount M r s j` against corridor `inG`. -/
def ballotEscapeDP (M : ℕ) (inG : ℕ → ℤ → Prop) : ℕ → ℕ → ℤ → ℕ
  | 0, _, _ => 0
  | r + 1, s, j =>
      if ballotMinJ s j then
        if inG s j then
          ballotEscapeDP M inG r (s + 1) j +
            2 * ballotEscapeDP M inG r (s + 1) (j + 1) +
            ballotEscapeDP M inG r (s + 1) (j + 2)
        else
          ballotDPCount M (r + 1) s j
      else 0

private lemma ballotEscapeDP_le_ballotDPCount (M : ℕ) (inG : ℕ → ℤ → Prop) :
    ∀ r s j, ballotEscapeDP M inG r s j ≤ ballotDPCount M r s j := by
  intro r
  induction r with
  | zero => intro s j; dsimp [ballotEscapeDP]; omega
  | succ r ih =>
      intro s j
      dsimp [ballotEscapeDP, ballotDPCount]
      split_ifs
      · have h0 := ih (s + 1) j
        have h1 := ih (s + 1) (j + 1)
        have h2 := ih (s + 1) (j + 2)
        omega
      · exact le_rfl
      · exact le_rfl

private lemma ballotDPCount_gt_zero {M : ℕ} :
    ∀ r s j, (M : ℤ) < j → ballotDPCount M r s j = 0 := by
  intro r
  induction r with
  | zero => intro s j hj; dsimp [ballotDPCount]; split_ifs <;> omega
  | succ r ih =>
      intro s j hj; dsimp [ballotDPCount]; split_ifs
      · rw [ih (s + 1) j hj, ih (s + 1) (j + 1) (by omega), ih (s + 1) (j + 2) (by omega)]
      · rfl

private lemma ballotEscapeDP_eq_zero_of_lt {M : ℕ} {inG : ℕ → ℤ → Prop}
    (r s : ℕ) (j : ℤ) (hj : (M : ℤ) < j) : ballotEscapeDP M inG r s j = 0 := by
  have hle := ballotEscapeDP_le_ballotDPCount M inG r s j
  have h0 := ballotDPCount_gt_zero r s j hj
  omega

/-- Canonical normalized ballot transition weights `(p₀, p₁, p₂)` on `ballotDPCount M (P - s) s j`. -/
def ballotStepWeights (M P : ℕ) (s : ℕ) (j : ℤ) : ℝ × ℝ × ℝ :=
  if 0 < ballotDPCount M (P - s) s j ∧ s < P then
    let r := P - (s + 1)
    let D := (ballotDPCount M (P - s) s j : ℝ)
    ((ballotDPCount M r (s + 1) j : ℝ) / D,
     (2 * (ballotDPCount M r (s + 1) (j + 1) : ℝ)) / D,
     (ballotDPCount M r (s + 1) (j + 2) : ℝ) / D)
  else (1, 0, 0)

/-- Concrete superharmonic escape quotient `pEscBallot M P inG s j = ballotEscapeDP / ballotDPCount`. -/
def pEscBallot (M P : ℕ) (inG : ℕ → ℤ → Prop) (s : ℕ) (j : ℤ) : ℝ :=
  if 0 < ballotDPCount M (P - s) s j then
    (ballotEscapeDP M inG (P - s) s j : ℝ) / (ballotDPCount M (P - s) s j : ℝ)
  else 1

private lemma ballot_shift_sum_le {M : ℕ} (f w : ℤ → ℕ)
    (hw : ∀ j : ℤ, (M : ℤ) < j → w j = 0) (d : ℕ) :
    ∑ j ∈ Finset.Icc (0 : ℤ) (M : ℤ), f j * w (j + (d : ℤ)) ≤
      ∑ j' ∈ Finset.Icc (0 : ℤ) (M : ℤ), f (j' - (d : ℤ)) * w j' := by
  let I := Finset.Icc (0 : ℤ) (M : ℤ)
  let I_in := I.filter (fun j => j + (d : ℤ) ≤ (M : ℤ))
  have hpart : ∑ j ∈ I, f j * w (j + (d : ℤ)) = ∑ j ∈ I_in, f j * w (j + (d : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun j => j + (d : ℤ) ≤ (M : ℤ))]
    have hzero : ∑ j ∈ I.filter (fun j => ¬ (j + (d : ℤ) ≤ (M : ℤ))), f j * w (j + (d : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_filter] at hj
      rw [hw (j + (d : ℤ)) (by omega), mul_zero]
    rw [hzero, add_zero]
  rw [hpart]
  let img := I_in.image (fun j => j + (d : ℤ))
  have himg_sub : img ⊆ I := by
    intro j' hj'
    rw [Finset.mem_image] at hj'
    rcases hj' with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_Icc]; omega
  have hbij : ∑ j ∈ I_in, f j * w (j + (d : ℤ)) = ∑ j' ∈ img, f (j' - (d : ℤ)) * w j' := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)

/-- **Concrete Ballot-Corridor Superharmonic Escape & Union Bound:**
Constructs `pEscBallot M P inG` on the `(1, 2, 1)` ballot DP DAG, proves every superharmonic
condition required by `#587`'s `conditioned_corridor_vertex_loud_le`, and bounds `pEscBallot 0 0`
explicitly by `(∑_{s < P, j ∈ [0, M], ¬ inG s j} prefWt s j * D(P - s, s, j)) / D(P, 0, 0)`. -/
theorem ballot_corridor_escape_union_bound (M P : ℕ) (inG : ℕ → ℤ → Prop) (prefWt : ℕ → ℤ → ℕ)
    (hpref00 : prefWt 0 0 = 1) (hpref0_ne : ∀ j : ℤ, j ≠ 0 → prefWt 0 j = 0)
    (hpref_step : ∀ s : ℕ, ∀ j : ℤ,
      prefWt s j + 2 * prefWt s (j - 1) + prefWt s (j - 2) ≤ prefWt (s + 1) j) :
    let p₀ : ℕ → ℤ → ℝ := fun s j => (ballotStepWeights M P s j).1
    let p₁ : ℕ → ℤ → ℝ := fun s j => (ballotStepWeights M P s j).2.1
    let p₂ : ℕ → ℤ → ℝ := fun s j => (ballotStepWeights M P s j).2.2
    let pEsc := pEscBallot M P inG
    (∀ s j, s < P → 0 ≤ p₀ s j ∧ 0 ≤ p₁ s j ∧ 0 ≤ p₂ s j) ∧
    (∀ s j, s < P → p₀ s j + p₁ s j + p₂ s j = 1) ∧
    (∀ s j, s ≤ P → 0 ≤ pEsc s j ∧ pEsc s j ≤ 1) ∧
    (∀ s j, s < P → ¬ inG s j → 1 ≤ pEsc s j) ∧
    (∀ s j, s < P → inG s j →
      p₀ s j * pEsc (s + 1) j + p₁ s j * pEsc (s + 1) (j + 1) + p₂ s j * pEsc (s + 1) (j + 2) ≤
        pEsc s j) ∧
    (ballotEscapeDP M inG P 0 0 ≤
      ∑ s ∈ Finset.range P,
        ∑ j ∈ (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun j => ¬ inG s j),
          prefWt s j * ballotDPCount M (P - s) s j) ∧
    (0 < ballotDPCount M P 0 0 →
      pEsc 0 0 ≤
        (∑ s ∈ Finset.range P,
          ∑ j ∈ (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun j => ¬ inG s j),
            (prefWt s j * ballotDPCount M (P - s) s j : ℝ)) /
          (ballotDPCount M P 0 0 : ℝ)) := by
  dsimp only
  have hp_nn : ∀ s j, s < P →
      0 ≤ (ballotStepWeights M P s j).1 ∧
      0 ≤ (ballotStepWeights M P s j).2.1 ∧
      0 ≤ (ballotStepWeights M P s j).2.2 := by
    intro s j _
    dsimp [ballotStepWeights]; split_ifs
    · exact ⟨by positivity, by positivity, by positivity⟩
    · exact ⟨zero_le_one, le_rfl, le_rfl⟩
  have hp_sum : ∀ s j, s < P →
      (ballotStepWeights M P s j).1 + (ballotStepWeights M P s j).2.1 +
        (ballotStepWeights M P s j).2.2 = 1 := by
    intro s j _
    dsimp [ballotStepWeights]; split_ifs with hcond
    · have hD_pos_nat := hcond.1
      have hs := hcond.2
      have hPs : P - s = P - (s + 1) + 1 := by omega
      have hD_eq : ballotDPCount M (P - s) s j =
          ballotDPCount M (P - (s + 1)) (s + 1) j +
            2 * ballotDPCount M (P - (s + 1)) (s + 1) (j + 1) +
            ballotDPCount M (P - (s + 1)) (s + 1) (j + 2) := by
        have h1 : ballotDPCount M (P - s) s j = ballotDPCount M (P - (s + 1) + 1) s j := by
          rw [hPs]
        rw [h1] at hD_pos_nat ⊢
        dsimp [ballotDPCount] at hD_pos_nat ⊢
        by_cases hbm : ballotMinJ s j
        · simp [hbm]
        · simp [hbm] at hD_pos_nat
      have hD_pos : (0 : ℝ) < (ballotDPCount M (P - s) s j : ℝ) := by exact_mod_cast hD_pos_nat
      have hD_r : (ballotDPCount M (P - s) s j : ℝ) =
          (ballotDPCount M (P - (s + 1)) (s + 1) j : ℝ) +
            2 * (ballotDPCount M (P - (s + 1)) (s + 1) (j + 1) : ℝ) +
            (ballotDPCount M (P - (s + 1)) (s + 1) (j + 2) : ℝ) := by exact_mod_cast hD_eq
      field_simp [hD_pos.ne']
      linarith
    · norm_num
  have hpEsc_bd : ∀ s j, s ≤ P → 0 ≤ pEscBallot M P inG s j ∧ pEscBallot M P inG s j ≤ 1 := by
    intro s j _
    dsimp [pEscBallot]; split_ifs with hpos
    · have hD_pos : (0 : ℝ) < (ballotDPCount M (P - s) s j : ℝ) := by exact_mod_cast hpos
      have hle : (ballotEscapeDP M inG (P - s) s j : ℝ) ≤ (ballotDPCount M (P - s) s j : ℝ) := by
        exact_mod_cast ballotEscapeDP_le_ballotDPCount M inG (P - s) s j
      exact ⟨by positivity, (div_le_one hD_pos).mpr hle⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hpEsc_out : ∀ s j, s < P → ¬ inG s j → 1 ≤ pEscBallot M P inG s j := by
    intro s j hs hnot
    dsimp [pEscBallot]; split_ifs with hpos
    · have hD_pos : (0 : ℝ) < (ballotDPCount M (P - s) s j : ℝ) := by exact_mod_cast hpos
      have hPs : P - s = P - (s + 1) + 1 := by omega
      have hD1 : 0 < ballotDPCount M (P - (s + 1) + 1) s j := hPs ▸ hpos
      have hbm : ballotMinJ s j := by
        by_contra hn; dsimp [ballotDPCount] at hD1; simp [hn] at hD1
      have heq_esc : ballotEscapeDP M inG (P - s) s j = ballotDPCount M (P - s) s j := by
        rw [hPs]; dsimp [ballotEscapeDP]; simp [hbm, hnot]
      rw [heq_esc, div_self hD_pos.ne']
    · exact le_rfl
  have hpEsc_in : ∀ s j, s < P → inG s j →
      (ballotStepWeights M P s j).1 * pEscBallot M P inG (s + 1) j +
      (ballotStepWeights M P s j).2.1 * pEscBallot M P inG (s + 1) (j + 1) +
      (ballotStepWeights M P s j).2.2 * pEscBallot M P inG (s + 1) (j + 2) ≤
        pEscBallot M P inG s j := by
    intro s j hs hG
    dsimp [ballotStepWeights]
    split_ifs with hcond
    · have hD_pos_nat := hcond.1
      have hD_pos : (0 : ℝ) < (ballotDPCount M (P - s) s j : ℝ) := by exact_mod_cast hD_pos_nat
      have hterm : ∀ (c : ℝ) (d : ℤ),
          (c * (ballotDPCount M (P - (s + 1)) (s + 1) (j + d) : ℝ)) /
            (ballotDPCount M (P - s) s j : ℝ) *
            pEscBallot M P inG (s + 1) (j + d) =
          c * (ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + d) : ℝ) /
            (ballotDPCount M (P - s) s j : ℝ) := by
        intro c d
        dsimp [pEscBallot]
        by_cases hdp : 0 < ballotDPCount M (P - (s + 1)) (s + 1) (j + d)
        · simp only [hdp, ↓reduceIte]
          have hdp_r : (ballotDPCount M (P - (s + 1)) (s + 1) (j + d) : ℝ) ≠ 0 := by
            exact_mod_cast hdp.ne'
          field_simp [hdp_r, hD_pos.ne']
        · have hd0 : ballotDPCount M (P - (s + 1)) (s + 1) (j + d) = 0 := by omega
          have he0 : ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + d) = 0 := by
            have := ballotEscapeDP_le_ballotDPCount M inG (P - (s + 1)) (s + 1) (j + d)
            omega
          simp [hd0, he0]
      have ht0 := hterm 1 0
      simp only [one_mul, add_zero] at ht0
      have ht1 := hterm 2 1
      have ht2 := hterm 1 2
      simp only [one_mul] at ht2
      have hPs : P - s = P - (s + 1) + 1 := by omega
      have hD1 : 0 < ballotDPCount M (P - (s + 1) + 1) s j := hPs ▸ hD_pos_nat
      have hbm : ballotMinJ s j := by
        by_contra hn; dsimp [ballotDPCount] at hD1; simp [hn] at hD1
      have he_eq : ballotEscapeDP M inG (P - s) s j =
          ballotEscapeDP M inG (P - (s + 1)) (s + 1) j +
            2 * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1) +
            ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2) := by
        rw [hPs]; dsimp [ballotEscapeDP]; simp [hbm, hG]
      have he_r : (ballotEscapeDP M inG (P - s) s j : ℝ) =
          (ballotEscapeDP M inG (P - (s + 1)) (s + 1) j : ℝ) +
            2 * (ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1) : ℝ) +
            (ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2) : ℝ) := by exact_mod_cast he_eq
      have hsum_eq :
          ((ballotDPCount M (P - (s + 1)) (s + 1) j : ℝ) / (ballotDPCount M (P - s) s j : ℝ)) *
              pEscBallot M P inG (s + 1) j +
            ((2 * (ballotDPCount M (P - (s + 1)) (s + 1) (j + 1) : ℝ)) /
              (ballotDPCount M (P - s) s j : ℝ)) *
              pEscBallot M P inG (s + 1) (j + 1) +
            ((ballotDPCount M (P - (s + 1)) (s + 1) (j + 2) : ℝ) / (ballotDPCount M (P - s) s j : ℝ)) *
              pEscBallot M P inG (s + 1) (j + 2) =
          (ballotEscapeDP M inG (P - s) s j : ℝ) / (ballotDPCount M (P - s) s j : ℝ) := by
        rw [ht0, ht1, ht2, he_r]; ring
      dsimp [pEscBallot]; simp only [hD_pos_nat, ↓reduceIte]
      exact hsum_eq.le
    · have hD0 : ¬ 0 < ballotDPCount M (P - s) s j := fun h => hcond ⟨h, hs⟩
      dsimp [pEscBallot]; simp only [hD0, ↓reduceIte, one_mul, zero_mul, add_zero]
      exact (hpEsc_bd (s + 1) j (by omega)).2
  have hunion : ballotEscapeDP M inG P 0 0 ≤
      ∑ s ∈ Finset.range P,
        ∑ j ∈ (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun j => ¬ inG s j),
          prefWt s j * ballotDPCount M (P - s) s j := by
    let I := Finset.Icc (0 : ℤ) (M : ℤ)
    let S : ℕ → ℕ := fun s => ∑ j ∈ I, prefWt s j * ballotEscapeDP M inG (P - s) s j
    let Bad : ℕ → ℕ := fun s =>
      ∑ j ∈ I.filter (fun j => ¬ inG s j), prefWt s j * ballotDPCount M (P - s) s j
    have hstep_S : ∀ s < P, S s ≤ S (s + 1) + Bad s := by
      intro s hs
      have hPs : P - s = P - (s + 1) + 1 := by omega
      have hsplit : S s =
          (∑ j ∈ I.filter (fun j => inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j) +
          (∑ j ∈ I.filter (fun j => ¬ inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j) := by
        dsimp [S]
        rw [Finset.sum_filter_add_sum_filter_not I (fun j => inG s j)
          (fun j => prefWt s j * ballotEscapeDP M inG (P - s) s j)]
      have hbad : ∑ j ∈ I.filter (fun j => ¬ inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j ≤
          Bad s := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul_left _ (ballotEscapeDP_le_ballotDPCount M inG (P - s) s j)
      have hin_le : ∑ j ∈ I.filter (fun j => inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j ≤
          S (s + 1) := by
        have h1 : ∑ j ∈ I.filter (fun j => inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j ≤
            ∑ j ∈ I, prefWt s j *
              (ballotEscapeDP M inG (P - (s + 1)) (s + 1) j +
                2 * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1) +
                ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2)) := by
          calc ∑ j ∈ I.filter (fun j => inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j
              ≤ ∑ j ∈ I.filter (fun j => inG s j), prefWt s j *
                  (ballotEscapeDP M inG (P - (s + 1)) (s + 1) j +
                    2 * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1) +
                    ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_filter] at hj
                rw [hPs]; dsimp [ballotEscapeDP]
                by_cases hbm : ballotMinJ s j
                · simp only [hbm, hj.2, ↓reduceIte, le_rfl]
                · simp only [hbm, ↓reduceIte, mul_zero, Nat.zero_le]
            _ ≤ ∑ j ∈ I, prefWt s j *
                  (ballotEscapeDP M inG (P - (s + 1)) (s + 1) j +
                    2 * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1) +
                    ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Nat.zero_le _)
        have h1_sh := ballot_shift_sum_le (prefWt s)
          (fun j => ballotEscapeDP M inG (P - (s + 1)) (s + 1) j)
          (fun j hj => ballotEscapeDP_eq_zero_of_lt (P - (s + 1)) (s + 1) j hj) 1
        have h2_sh := ballot_shift_sum_le (prefWt s)
          (fun j => ballotEscapeDP M inG (P - (s + 1)) (s + 1) j)
          (fun j hj => ballotEscapeDP_eq_zero_of_lt (P - (s + 1)) (s + 1) j hj) 2
        simp only [Nat.cast_one, Nat.cast_ofNat] at h1_sh h2_sh
        calc ∑ j ∈ I.filter (fun j => inG s j), prefWt s j * ballotEscapeDP M inG (P - s) s j
            ≤ ∑ j ∈ I, prefWt s j *
                (ballotEscapeDP M inG (P - (s + 1)) (s + 1) j +
                  2 * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1) +
                  ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2)) := h1
          _ = (∑ j ∈ I, prefWt s j * ballotEscapeDP M inG (P - (s + 1)) (s + 1) j) +
                2 * (∑ j ∈ I, prefWt s j * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 1)) +
                (∑ j ∈ I, prefWt s j * ballotEscapeDP M inG (P - (s + 1)) (s + 1) (j + 2)) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ (∑ j' ∈ I, prefWt s j' * ballotEscapeDP M inG (P - (s + 1)) (s + 1) j') +
                2 * (∑ j' ∈ I, prefWt s (j' - 1) * ballotEscapeDP M inG (P - (s + 1)) (s + 1) j') +
                (∑ j' ∈ I, prefWt s (j' - 2) * ballotEscapeDP M inG (P - (s + 1)) (s + 1) j') := by
              exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2 h1_sh)) h2_sh
          _ = ∑ j' ∈ I, (prefWt s j' + 2 * prefWt s (j' - 1) + prefWt s (j' - 2)) *
                ballotEscapeDP M inG (P - (s + 1)) (s + 1) j' := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
              refine Finset.sum_congr rfl fun j' _ => by ring
          _ ≤ S (s + 1) := by
              dsimp [S]
              exact Finset.sum_le_sum fun j' _ => Nat.mul_le_mul_right _ (hpref_step s j')
      omega
    have hSP : S P = 0 := by
      dsimp [S]; simp [ballotEscapeDP]
    have htele : ∀ t s : ℕ, s + t = P → S s ≤ ∑ k ∈ Finset.Ico s P, Bad k := by
      intro t
      induction t with
      | zero =>
          intro s hs; rw [show s = P by omega, hSP]; exact Nat.zero_le _
      | succ t ih =>
          intro s hs
          have hs_lt : s < P := by omega
          have h1 := hstep_S s hs_lt
          have h2 := ih (s + 1) (by omega)
          have hico : Finset.Ico s P = insert s (Finset.Ico (s + 1) P) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp)]
          omega
    have hS0 : S 0 = ballotEscapeDP M inG P 0 0 := by
      dsimp [S]
      have hsplit0 : I = insert (0 : ℤ) (I.erase 0) :=
        (Finset.insert_erase (Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg M⟩)).symm
      rw [hsplit0, Finset.sum_insert (Finset.notMem_erase _ _), hpref00, one_mul]
      have hrest0 : ∑ j ∈ I.erase 0, prefWt 0 j * ballotEscapeDP M inG (P - 0) 0 j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hpref0_ne j (Finset.ne_of_mem_erase hj), zero_mul]
      simp only [Nat.sub_zero] at hrest0 ⊢
      rw [hrest0, add_zero]
    have hfinal := htele P 0 (by omega)
    rw [hS0, show Finset.Ico 0 P = Finset.range P by ext x; simp] at hfinal
    exact hfinal
  refine ⟨hp_nn, hp_sum, hpEsc_bd, hpEsc_out, hpEsc_in, hunion, fun hD0 => ?_⟩
  have hD_pos : (0 : ℝ) < (ballotDPCount M P 0 0 : ℝ) := by exact_mod_cast hD0
  dsimp [pEscBallot]; simp only [hD0, ↓reduceIte]
  rw [div_le_div_iff_of_pos_right hD_pos]
  exact_mod_cast hunion

end

end CollatzAnalytic.LogConcavityKRootAndCorridorEscapeBase

-- APAF Bioinformatics | LogConcavityKRootAndCorridorEscapeBase.lean | Approved | 2026-12-18
