/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-!
# Linear-Horizon Ballot-Cone Modular Disjointness Reduction (`#562`)

Compresses `#550`'s polynomial Wu-horizon condition (`C₉ * L^10 < 3 * x₀`, i.e., `L ~ x₀^(1/10)`)
unconditionally down to a **linear-horizon** modular disjointness condition (`L = 21 * B`, i.e.,
`L = O(log₂ x₀)`):

1. Every `x₀ ∈ [2^B, 2^(B+1))` staying in the strict forward ballot cone up to horizon `L`
   (with `C₉ * L^10 < 3 * 2^B`) produces a strict ballot word `w` of length `L` such that
   `2^L ∣ 3^(onesTotal L w) * x₀ + wordC L w`.
2. For `L_fn B = 21 * B`, exponential growth `3 * 2^B` unconditionally dominates `C₉ * (21 * B)^10`
   for all sufficiently large `B ≥ B_lin`.
3. Consequently, proving disjointness of `C_{21*B}` from `(-3^m) * [2^B, 2^(B+1)) mod 2^(21*B)`
   for all `B ≥ B₀` (`LinearHorizonBallotDisjoint`) unconditionally closes `#550` (`Wall 1`),
   eliminating all divergent orbits and all large cycles without Wall 2 (`Seam2B`) or `abc`.
-/

namespace CollatzAnalytic.LinearHorizonBallotDisjointnessCore

open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-! ## 1. Strict Ballot Words and Modular Disjointness Predicate -/

/-- A binary parity word `w : ℕ → Bool` is strictly forward-ballot-valid through length `L`
if every prefix `1 ≤ t ≤ L` satisfies `2^t < 3^(onesTotal t w)`. -/
def IsStrictBallotWord (L : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ t < 3 ^ onesTotal t w

/-- Linear-horizon modular disjointness: for every dyadic shell `B ≥ B₀`, no integer
`x₀ ∈ [2^B, 2^(B+1))` and strict ballot word `w` of length `L = L_fn B` satisfy
`2^L ∣ 3^(onesTotal L w) * x₀ + wordC L w`. -/
def LinearHorizonBallotDisjoint (L_fn : ℕ → ℕ) (B₀ : ℕ) : Prop :=
  ∀ B : ℕ, B₀ ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
    ∀ w : ℕ → Bool, IsStrictBallotWord (L_fn B) w →
      ¬ (2 ^ L_fn B ∣ 3 ^ onesTotal (L_fn B) w * x₀ + wordC (L_fn B) w)

/-! ## 2. Exact Trajectory-to-Congruence and Shell-Membership Lemmas -/

/-- Every `L`-step shortcut trajectory obeys `2^L ∣ 3^(onesTotal L w) * x₀ + wordC L w`
for its exact parity word `w k = (iterShortcut k x₀ % 2 == 1)`. -/
theorem iterShortcut_wordC_two_pow_dvd (L x₀ : ℕ) :
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    2 ^ L ∣ 3 ^ onesTotal L w * x₀ + wordC L w := by
  intro w
  have hblock := collatz_block_eq_wordC L w (fun k => iterShortcut k x₀) fun k _hk => by
    simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
  dsimp [iterShortcut] at hblock
  exact ⟨iterShortcut L x₀, hblock.symm⟩

/-- Any integer `x₀ ≥ 2^B` belongs to a dyadic shell `[2^b, 2^(b+1))` with `B ≤ b`. -/
lemma exists_dyadic_shell_ge {B x₀ : ℕ} (hx : 2 ^ B ≤ x₀) :
    ∃ b : ℕ, B ≤ b ∧ 2 ^ b ≤ x₀ ∧ x₀ < 2 ^ (b + 1) := by
  have hx_pos : 0 < x₀ := lt_of_lt_of_le (by positivity) hx
  have hx_ne : x₀ ≠ 0 := Nat.ne_of_gt hx_pos
  refine ⟨Nat.log 2 x₀, ?_, Nat.pow_log_le_self 2 hx_ne, Nat.lt_pow_succ_log_self (by omega) x₀⟩
  exact Nat.le_log_of_pow_le (by omega) hx

/-! ## 3. Elementary Exponential Dominance Over `(21 * B)^10` -/

private lemma nat_twentyone_mul_pow_ten_le (B : ℕ) (hB : 20 ≤ B) :
    (21 * B) ^ 10 ≤ 840 ^ 10 * 2 ^ (B / 2) := by
  set m := B / 20
  have hm1 : 1 ≤ m := by omega
  have hB_lt : B ≤ 40 * m := by omega
  have hbase : 21 * B ≤ 840 * m := by omega
  have hpow1 : (21 * B) ^ 10 ≤ (840 * m) ^ 10 := Nat.pow_le_pow_left hbase 10
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hpow2 : (840 * m) ^ 10 = 840 ^ 10 * m ^ 10 := by ring
  have hm_pow : m ^ 10 ≤ (2 ^ m) ^ 10 := Nat.pow_le_pow_left (le_of_lt hm_lt) 10
  have hm_exp : (2 ^ m) ^ 10 = 2 ^ (10 * m) := by rw [← Nat.pow_mul]; ring_nf
  have h10m : 10 * m ≤ B / 2 := by omega
  have hexp_le : 2 ^ (10 * m) ≤ 2 ^ (B / 2) := Nat.pow_le_pow_right (by omega) h10m
  calc
    (21 * B) ^ 10 ≤ 840 ^ 10 * m ^ 10 := by rw [← hpow2]; exact hpow1
    _ ≤ 840 ^ 10 * 2 ^ (10 * m) := Nat.mul_le_mul_left _ (by rw [← hm_exp]; exact hm_pow)
    _ ≤ 840 ^ 10 * 2 ^ (B / 2) := Nat.mul_le_mul_left _ hexp_le

/-- For any positive constant `C₉ > 0`, `C₉ * (21 * B)^10 < 3 * 2^B` eventually holds cleanly. -/
theorem exists_linear_horizon_below_wu_threshold {C₉ : ℝ} (hC9 : 0 < C₉) :
    ∃ B_lin : ℕ, ∀ B : ℕ, B_lin ≤ B →
      1 ≤ 21 * B ∧ C₉ * ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C₉ * ((840 : ℝ) ^ (10 : ℕ)) / 3)
  have hK_pow : C₉ * (840 : ℝ) ^ (10 : ℕ) < 3 * (2 ^ K : ℝ) := by
    have hK_lt : (K : ℝ) < (2 ^ K : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
    linarith
  refine ⟨max 20 (2 * K), fun B hB => ⟨by omega, ?_⟩⟩
  have hB20 : 20 ≤ B := le_trans (le_max_left _ _) hB
  have hBK : 2 * K ≤ B := le_trans (le_max_right _ _) hB
  have hsplit : K + (B / 2) ≤ B := by omega
  have hnat_bound := nat_twentyone_mul_pow_ten_le B hB20
  have hreal_bound : ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) ≤ (840 : ℝ) ^ (10 : ℕ) * (2 ^ (B / 2) : ℝ) := by
    exact_mod_cast hnat_bound
  have hpos_half : (0 : ℝ) < (2 ^ (B / 2) : ℝ) := by positivity
  have hpow_split : (2 ^ K : ℝ) * (2 ^ (B / 2) : ℝ) ≤ (2 ^ B : ℝ) := by
    have hnat_pow : 2 ^ (K + B / 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hsplit
    have hreal_pow : (2 ^ (K + B / 2) : ℝ) ≤ (2 ^ B : ℝ) := by exact_mod_cast hnat_pow
    simpa [pow_add] using hreal_pow
  calc
    C₉ * ((21 * B : ℕ) : ℝ) ^ (10 : ℕ)
        ≤ C₉ * ((840 : ℝ) ^ (10 : ℕ) * (2 ^ (B / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal_bound (le_of_lt hC9)
    _ = (C₉ * (840 : ℝ) ^ (10 : ℕ)) * (2 ^ (B / 2) : ℝ) := by ring
    _ < (3 * (2 ^ K : ℝ)) * (2 ^ (B / 2) : ℝ) :=
          mul_lt_mul_of_pos_right hK_pow hpos_half
    _ = 3 * ((2 ^ K : ℝ) * (2 ^ (B / 2) : ℝ)) := by ring
    _ ≤ 3 * (2 ^ B : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_split (by norm_num)

/-! ## 4. Unconditional Linear-Horizon Disjointness Reduction (`#562`) -/

/-- Generic disjointness reduction: if `L_fn B` stays inside Wu's horizon `C₉ * L^10 < 3 * 2^B`
and `LinearHorizonBallotDisjoint L_fn B₀` holds, then NO integer `x₀ ≥ 2^B₀` remains in the
strict forward ballot cone (`¬ ObeysStrictForwardBallotCone C₉ x₀`). -/
theorem disjointness_implies_not_obeysStrictForwardBallotCone
    {C₉ : ℝ} (hC9_nn : 0 ≤ C₉) {L_fn : ℕ → ℕ} {B₀ : ℕ}
    (hL : ∀ B : ℕ, B₀ ≤ B → 1 ≤ L_fn B ∧ C₉ * (L_fn B : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ))
    (hdisj : LinearHorizonBallotDisjoint L_fn B₀) :
    ∀ x₀ : ℕ, 2 ^ B₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀ := by
  intro x₀ hx₀ hcone
  obtain ⟨b, hBb, hlo, hhi⟩ := exists_dyadic_shell_ge hx₀
  obtain ⟨hL_pos, hL_wu⟩ := hL b hBb
  set L := L_fn b
  set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hstrict : IsStrictBallotWord L w := by
    intro t ht1 htL
    have ht_wu : C₉ * (t : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
      have ht_le : (t : ℝ) ^ (10 : ℕ) ≤ (L : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast htL) 10
      have hx_ge : (2 ^ b : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hlo
      calc
        C₉ * (t : ℝ) ^ (10 : ℕ) ≤ C₉ * (L : ℝ) ^ (10 : ℕ) := mul_le_mul_of_nonneg_left ht_le hC9_nn
        _ < 3 * (2 ^ b : ℝ) := hL_wu
        _ ≤ 3 * (x₀ : ℝ) := by linarith
    exact hcone t ht1 ht_wu
  exact hdisj b hBb x₀ hlo hhi w hstrict (iterShortcut_wordC_two_pow_dvd L x₀)

/-- **Principal Declaration `#562` (Unconditional Linear-Horizon Ballot Disjointness Reduction):**
Without any `abc`, `Seam2B`, or polynomial-horizon hypothesis, modular disjointness at linear
horizon `L(B) = 21 * B` for all `B ≥ B₀` unconditionally implies full Wall 1 extinction (`#550`),
eliminating all divergent `iterShortcut` orbits, all cycles with `max 3 (2 ^ B₀) ≤ x_min`, and
(paired with finite stopping-time verification `< 2 ^ B₀`) resolving the full Collatz conjecture. -/
theorem unconditional_linear_horizon_ballot_disjointness_reduction :
    ∃ B_lin : ℕ,
      (∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) (max B₀ B_lin) →
        (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
        (∀ S x_min : ℕ, 1 ≤ S → max 3 (2 ^ max B₀ B_lin) ≤ x_min →
          iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
        ((∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_lin → ∃ t : ℕ, iterShortcut t x < x) →
          ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1)) := by
  obtain ⟨C₉, hC9_pos, hred⟩ := unconditional_unified_ballot_cone_collatz_reduction
  obtain ⟨B_lin, hlin⟩ := exists_linear_horizon_below_wu_threshold hC9_pos
  refine ⟨B_lin, fun B₀ hdisj => ?_⟩
  have hL : ∀ B : ℕ, max B₀ B_lin ≤ B →
      1 ≤ 21 * B ∧ C₉ * ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) :=
    fun B hB => hlin B (le_trans (le_max_right _ _) hB)
  have hext : ∀ x₀ : ℕ, 2 ^ max B₀ B_lin ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀ :=
    disjointness_implies_not_obeysStrictForwardBallotCone (le_of_lt hC9_pos) hL hdisj
  exact hred (2 ^ max B₀ B_lin) hext

/-! ## 5. Zero-Wrap Two-Prime Reciprocity & Strict-Ballot Linear Carry Sandwich (`#564`) -/

section TwoPrimeReciprocity

open scoped BigOperators

/-- Universal zero-wrap orbit bound: whenever `x₀ < 2 ^ K * 3 ^ M` and `t ≤ K`, the `t`-step
shortcut iterate satisfies `iterShortcut t x₀ < 2 ^ (K - t) * 3 ^ (M + onesTotal t w)`. -/
theorem iterShortcut_lt_two_pow_mul_three_pow (x₀ : ℕ) :
    ∀ K M t : ℕ, t ≤ K → x₀ < 2 ^ K * 3 ^ M →
      iterShortcut t x₀ <
        2 ^ (K - t) * 3 ^ (M + onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1))) := by
  intro K M t ht hx
  induction t with
  | zero =>
      simpa [iterShortcut, onesTotal] using hx
  | succ t ih =>
      have ht_le : t ≤ K := Nat.le_of_succ_le ht
      have h_ih := ih ht_le
      set y := iterShortcut t x₀
      set m := onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1))
      set k' := K - (t + 1)
      have hKt : K - t = k' + 1 := by omega
      have h2_eq : 2 ^ (K - t) = 2 * 2 ^ k' := by rw [hKt, pow_succ']
      set A := 2 ^ k' * 3 ^ (M + m)
      have hy_lt : y < 2 * A := by
        calc
          y < 2 ^ (K - t) * 3 ^ (M + m) := h_ih
          _ = (2 * 2 ^ k') * 3 ^ (M + m) := by rw [h2_eq]
          _ = 2 * A := by dsimp [A]; ring
      rw [iterShortcut_succ_right, onesTotal_succ]
      by_cases hodd : y % 2 = 1
      · have hwb : (y % 2 == 1) = true := by simp [hodd]
        have hs : shortcutStep y = (3 * y + 1) / 2 := by
          unfold shortcutStep
          simp [hodd]
        have hlt3A : (3 * y + 1) / 2 < 3 * A := by omega
        have hpow_eq : 2 ^ (K - (t + 1)) * 3 ^ (M + (m + (if (y % 2 == 1) = true then 1 else 0))) = 3 * A := by
          simp only [hwb, ↓reduceIte]
          rw [← Nat.add_assoc, pow_succ']
          dsimp [A, k']
          ring
        rw [hpow_eq, hs]
        exact hlt3A
      · have hev : y % 2 = 0 := by omega
        have hwb : (y % 2 == 1) = false := by simp [hev]
        have hs : shortcutStep y = y / 2 := by
          unfold shortcutStep
          simp [hev]
        have hltA : y / 2 < A := by omega
        have hpow_eq : 2 ^ (K - (t + 1)) * 3 ^ (M + (m + (if (y % 2 == 1) = true then 1 else 0))) = A := by
          simp only [hwb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rfl
        rw [hpow_eq, hs]
        exact hltA

/-- Corollary at full horizon `L`: any `x₀ < 2 ^ L` satisfies `iterShortcut L x₀ < 3 ^ onesTotal L w`,
so `2 ^ L * iterShortcut L x₀ = 3 ^ m * x₀ + wordC L w` holds with zero wrap-around mod `3 ^ m`. -/
theorem iterShortcut_lt_three_pow_onesTotal {L x₀ : ℕ} (hx : x₀ < 2 ^ L) :
    iterShortcut L x₀ < 3 ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  have h := iterShortcut_lt_two_pow_mul_three_pow x₀ L 0 L le_rfl (by simpa using hx)
  simpa using h

/-- Divisibility `2 ^ L ∣ 3 ^ (onesTotal L w) * x₀ + wordC L w` uniquely forces `w` to match the
actual parity trajectory of `x₀` on `0 .. L - 1` and identifies the quotient as `iterShortcut L x₀`. -/
theorem dvd_three_pow_mul_add_wordC_implies_parity_eq (x₀ : ℕ) :
    ∀ (L : ℕ) (w : ℕ → Bool),
      2 ^ L ∣ 3 ^ onesTotal L w * x₀ + wordC L w →
        (∀ k < L, w k = (iterShortcut k x₀ % 2 == 1)) ∧
          2 ^ L * iterShortcut L x₀ = 3 ^ onesTotal L w * x₀ + wordC L w := by
  intro L
  induction L with
  | zero =>
      intro w _
      exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp [iterShortcut, onesTotal, wordC]⟩
  | succ L ih =>
      intro w hdvd
      rw [onesTotal_succ, wordC_succ] at hdvd
      cases hwL : w L
      · simp only [hwL, Bool.false_eq_true, ↓reduceIte, add_zero] at hdvd
        have h2L_dvd_succ : 2 ^ L ∣ 2 ^ (L + 1) := ⟨2, by rw [pow_succ]⟩
        obtain ⟨hpar, hquot⟩ := ih w (dvd_trans h2L_dvd_succ hdvd)
        rw [← hquot] at hdvd
        have h2_dvd : 2 ∣ iterShortcut L x₀ := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hmul : 2 ^ L * iterShortcut L x₀ = 2 ^ L * (2 * q) := by
            calc
              2 ^ L * iterShortcut L x₀ = 2 ^ (L + 1) * q := hq
              _ = 2 ^ L * (2 * q) := by rw [pow_succ]; ring
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) L) hmul
        have hL_even : (iterShortcut L x₀ % 2 == 1) = false := by
          have hm : iterShortcut L x₀ % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
          simp [hm]
        refine ⟨fun k hk => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hpar k hlt
          · simpa [hwL] using hL_even.symm
        · have hstep : 2 * iterShortcut (L + 1) x₀ = iterShortcut L x₀ := by
            rw [iterShortcut_succ_right]
            have hm : iterShortcut L x₀ % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
            unfold shortcutStep
            simp [hm]
            omega
          rw [onesTotal_succ, wordC_succ]
          simp only [hwL, Bool.false_eq_true, ↓reduceIte, add_zero]
          calc
            2 ^ (L + 1) * iterShortcut (L + 1) x₀ = 2 ^ L * (2 * iterShortcut (L + 1) x₀) := by
              rw [pow_succ]; ring
            _ = 2 ^ L * iterShortcut L x₀ := by rw [hstep]
            _ = 3 ^ onesTotal L w * x₀ + wordC L w := hquot
      · simp only [hwL, ↓reduceIte] at hdvd
        have hrew :
            3 ^ (onesTotal L w + 1) * x₀ + (3 * wordC L w + 2 ^ L) =
              3 * (3 ^ onesTotal L w * x₀ + wordC L w) + 2 ^ L := by
          rw [pow_succ]; ring
        rw [hrew] at hdvd
        have h2L_dvd_succ : 2 ^ L ∣ 2 ^ (L + 1) := ⟨2, by rw [pow_succ]⟩
        have h2L_dvd_sum : 2 ^ L ∣ 3 * (3 ^ onesTotal L w * x₀ + wordC L w) + 2 ^ L :=
          dvd_trans h2L_dvd_succ hdvd
        have h2L_dvd_3 : 2 ^ L ∣ 3 * (3 ^ onesTotal L w * x₀ + wordC L w) :=
          (Nat.dvd_add_left (dvd_refl (2 ^ L))).mp h2L_dvd_sum
        have hcop : Nat.Coprime (2 ^ L) 3 := Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 3)
        obtain ⟨hpar, hquot⟩ := ih w (hcop.dvd_of_dvd_mul_left h2L_dvd_3)
        rw [← hquot] at hdvd
        have h2_dvd : 2 ∣ 3 * iterShortcut L x₀ + 1 := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hmul : 2 ^ L * (3 * iterShortcut L x₀ + 1) = 2 ^ L * (2 * q) := by
            calc
              2 ^ L * (3 * iterShortcut L x₀ + 1) = 3 * (2 ^ L * iterShortcut L x₀) + 2 ^ L := by ring
              _ = 2 ^ (L + 1) * q := hq
              _ = 2 ^ L * (2 * q) := by rw [pow_succ]; ring
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) L) hmul
        have hL_odd : (iterShortcut L x₀ % 2 == 1) = true := by
          have hm : (3 * iterShortcut L x₀ + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
          have hm2 : iterShortcut L x₀ % 2 = 1 := by omega
          simp [hm2]
        refine ⟨fun k hk => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hpar k hlt
          · simpa [hwL] using hL_odd.symm
        · have hstep : 2 * iterShortcut (L + 1) x₀ = 3 * iterShortcut L x₀ + 1 := by
            rw [iterShortcut_succ_right]
            have hm : (3 * iterShortcut L x₀ + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
            have hm2 : iterShortcut L x₀ % 2 = 1 := by omega
            unfold shortcutStep
            simp [hm2]
            omega
          rw [onesTotal_succ, wordC_succ]
          simp only [hwL, ↓reduceIte]
          calc
            2 ^ (L + 1) * iterShortcut (L + 1) x₀ = 2 ^ L * (2 * iterShortcut (L + 1) x₀) := by
              rw [pow_succ]; ring
            _ = 2 ^ L * (3 * iterShortcut L x₀ + 1) := by rw [hstep]
            _ = 3 * (2 ^ L * iterShortcut L x₀) + 2 ^ L := by ring
            _ = 3 * (3 ^ onesTotal L w * x₀ + wordC L w) + 2 ^ L := by rw [hquot]
            _ = 3 ^ (onesTotal L w + 1) * x₀ + (3 * wordC L w + 2 ^ L) := by rw [pow_succ]; ring

/-- Universal lower carry bound: `3 ^ (onesTotal L w) ≤ wordC L w + 2 ^ (onesTotal L w)` for every word. -/
theorem three_pow_le_wordC_add_two_pow :
    ∀ (L : ℕ) (w : ℕ → Bool), 3 ^ onesTotal L w ≤ wordC L w + 2 ^ onesTotal L w
  | 0, w => by simp [onesTotal, wordC]
  | L + 1, w => by
      have ih := three_pow_le_wordC_add_two_pow L w
      rw [onesTotal_succ, wordC_succ]
      cases hwt : w L
      · simpa [hwt] using ih
      · simp only [↓reduceIte]
        have hm_le : onesTotal L w ≤ L :=
          le_trans (Finset.card_filter_le (Finset.range L) _) (by simp)
        have h2_le : 2 ^ onesTotal L w ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hm_le
        calc
          3 ^ (onesTotal L w + 1) = 3 * 3 ^ onesTotal L w := by rw [pow_succ']
          _ ≤ 3 * (wordC L w + 2 ^ onesTotal L w) := Nat.mul_le_mul_left 3 ih
          _ = 3 * wordC L w + 2 ^ onesTotal L w + 2 ^ (onesTotal L w + 1) := by
            rw [pow_succ']; ring
          _ ≤ 3 * wordC L w + 2 ^ L + 2 ^ (onesTotal L w + 1) := by omega

private lemma onesTotal_add_onesAfter_add_one {k L : ℕ} (hk : k < L) {w : ℕ → Bool} (hw : w k = true) :
    onesTotal k w + 1 + onesAfter L w k = onesTotal L w := by
  unfold onesTotal onesAfter
  have hdisj1 : Disjoint ((Finset.range k).filter (fun i => w i = true)) ({k} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i hi hik
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_singleton] at hik
    omega
  have hdisj2 :
      Disjoint (insert k ((Finset.range k).filter (fun i => w i = true)))
        ((Finset.Ioo k L).filter (fun i => w i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hi1
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi2
    rcases hi1 with rfl | hi1 <;> omega
  have hpart :
      (Finset.range L).filter (fun i => w i = true) =
        insert k ((Finset.range k).filter (fun i => w i = true)) ∪
          (Finset.Ioo k L).filter (fun i => w i = true) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    constructor
    · intro ⟨hiL, hwi⟩
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact Or.inl (Or.inr ⟨hik, hwi⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨⟨hki, hiL⟩, hwi⟩
    · intro hi
      rcases hi with (rfl | ⟨hik, hwi⟩) | ⟨⟨_, hiL⟩, hwi⟩
      · exact ⟨hk, hw⟩
      · exact ⟨lt_trans hik hk, hwi⟩
      · exact ⟨hiL, hwi⟩
  have hnot_mem : k ∉ (Finset.range k).filter (fun i => w i = true) := by simp
  rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_insert_of_notMem hnot_mem]

/-- Linear upper carry bound for strict ballot words: `3 * wordC L w ≤ onesTotal L w * 3 ^ onesTotal L w`. -/
theorem strictBallotWord_three_mul_wordC_le {L : ℕ} {w : ℕ → Bool}
    (h : IsStrictBallotWord L w) :
    3 * wordC L w ≤ onesTotal L w * 3 ^ onesTotal L w := by
  unfold wordC
  rw [Finset.mul_sum]
  have hterm :
      ∀ k ∈ Finset.range L,
        3 * (if w k then 3 ^ onesAfter L w k * 2 ^ k else 0) ≤
          if w k then 3 ^ onesTotal L w else 0 := by
    intro k hk
    have hkL : k < L := Finset.mem_range.mp hk
    cases hwk : w k
    · simp
    · simp only [↓reduceIte]
      have hpow2_le : 2 ^ k ≤ 3 ^ onesTotal k w := by
        cases k with
        | zero => simp [onesTotal]
        | succ k' => exact le_of_lt (h (k' + 1) (by omega) (le_of_lt hkL))
      have hexp : onesTotal k w + (onesAfter L w k + 1) = onesTotal L w := by
        have hsum := onesTotal_add_onesAfter_add_one hkL hwk
        omega
      calc
        3 * (3 ^ onesAfter L w k * 2 ^ k) = 3 ^ (onesAfter L w k + 1) * 2 ^ k := by
          rw [pow_succ']; ring
        _ ≤ 3 ^ (onesAfter L w k + 1) * 3 ^ onesTotal k w := Nat.mul_le_mul_left _ hpow2_le
        _ = 3 ^ (onesTotal k w + (onesAfter L w k + 1)) := by
          rw [← pow_add, Nat.add_comm (onesTotal k w)]
        _ = 3 ^ onesTotal L w := by rw [hexp]
  calc
    ∑ k ∈ Finset.range L, 3 * (if w k then 3 ^ onesAfter L w k * 2 ^ k else 0)
        ≤ ∑ k ∈ Finset.range L, (if w k then 3 ^ onesTotal L w else 0) :=
          Finset.sum_le_sum hterm
    _ = onesTotal L w * 3 ^ onesTotal L w := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl

/-- Dual `3`-adic short-interval disjointness at linear horizon `L = 21 * B`:
no strict ballot word `w` of length `21 * B` admits `y ≥ 1` with `2^(20 * B) * y < 3 * 3^m` and
`3^m ∣ (2^(21 * B) * y - wordC (21 * B) w)`. -/
def DualThreeAdicShortIntervalDisjoint (B₀ : ℕ) : Prop :=
  ∀ B : ℕ, B₀ ≤ B → ∀ w : ℕ → Bool, IsStrictBallotWord (21 * B) w →
    ¬ ∃ y : ℕ, 1 ≤ y ∧
      2 ^ (20 * B) * y < 3 * 3 ^ onesTotal (21 * B) w ∧
      wordC (21 * B) w ≤ 2 ^ (21 * B) * y ∧
      3 ^ onesTotal (21 * B) w ∣ (2 ^ (21 * B) * y - wordC (21 * B) w)

/-- For every `B ≥ 6`, `7 * B < 2 ^ B`. -/
theorem seven_mul_lt_two_pow {B : ℕ} (hB : 6 ≤ B) : 7 * B < 2 ^ B := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk2 : 42 ≤ k * 7 := by omega
      have h2k : 42 < 2 ^ k := lt_of_le_of_lt hk2 (by omega)
      rw [pow_succ']
      omega

/-- Exact `2`-adic/`3`-adic equivalence at linear horizon `L = 21 * B` for `B₀ ≥ 6`:
dual `3`-adic short-interval disjointness unconditionally implies `LinearHorizonBallotDisjoint`. -/
theorem dualThreeAdicDisjoint_implies_linearHorizonBallotDisjoint {B₀ : ℕ} (hB₀ : 6 ≤ B₀)
    (h3 : DualThreeAdicShortIntervalDisjoint B₀) :
    LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ := by
  intro B hBB₀ x₀ hxlo hxhi w hstrict hdvd
  have hB6 : 6 ≤ B := le_trans hB₀ hBB₀
  have hx_pos : 1 ≤ x₀ := le_trans (Nat.one_le_pow B 2 (by decide)) hxlo
  obtain ⟨_hpar, hquot⟩ := dvd_three_pow_mul_add_wordC_implies_parity_eq x₀ (21 * B) w hdvd
  have hy_pos : 1 ≤ iterShortcut (21 * B) x₀ := iterShortcut_pos hx_pos (21 * B)
  have hC_le : wordC (21 * B) w ≤ 2 ^ (21 * B) * iterShortcut (21 * B) x₀ := by omega
  have h3_dvd : 3 ^ onesTotal (21 * B) w ∣ (2 ^ (21 * B) * iterShortcut (21 * B) x₀ - wordC (21 * B) w) :=
    ⟨x₀, by omega⟩
  have h3C_le : 3 * wordC (21 * B) w ≤ (21 * B) * 3 ^ onesTotal (21 * B) w := by
    have h1 := strictBallotWord_three_mul_wordC_le hstrict
    have h2 : onesTotal (21 * B) w ≤ 21 * B :=
      le_trans (Finset.card_filter_le (Finset.range (21 * B)) _) (by simp)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have h7B : 7 * B < 2 ^ B := seven_mul_lt_two_pow hB6
  have h3_mul_lt :
      3 * 2 ^ B * (2 ^ (20 * B) * iterShortcut (21 * B) x₀) <
        3 * 2 ^ B * (3 * 3 ^ onesTotal (21 * B) w) := by
    have h21_eq : 2 ^ B * 2 ^ (20 * B) = 2 ^ (21 * B) := by
      rw [← pow_add, show B + 20 * B = 21 * B by ring]
    have hx_2B : x₀ < 2 * 2 ^ B := by simpa [pow_succ'] using hxhi
    have hx_mul : 3 * 3 ^ onesTotal (21 * B) w * x₀ <
        3 * 3 ^ onesTotal (21 * B) w * (2 * 2 ^ B) :=
      Nat.mul_lt_mul_of_pos_left hx_2B (by positivity)
    calc
      3 * 2 ^ B * (2 ^ (20 * B) * iterShortcut (21 * B) x₀)
          = 3 * (2 ^ (21 * B) * iterShortcut (21 * B) x₀) := by rw [← h21_eq]; ring
      _ = 3 * (3 ^ onesTotal (21 * B) w * x₀ + wordC (21 * B) w) := by rw [hquot]
      _ = 3 * 3 ^ onesTotal (21 * B) w * x₀ + 3 * wordC (21 * B) w := by ring
      _ < 3 * 3 ^ onesTotal (21 * B) w * (2 * 2 ^ B) + (21 * B) * 3 ^ onesTotal (21 * B) w := by
            omega
      _ = 3 ^ onesTotal (21 * B) w * (6 * 2 ^ B + 3 * (7 * B)) := by ring
      _ < 3 ^ onesTotal (21 * B) w * (6 * 2 ^ B + 3 * 2 ^ B) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            omega
      _ = 3 * 2 ^ B * (3 * 3 ^ onesTotal (21 * B) w) := by ring
  have hy_short : 2 ^ (20 * B) * iterShortcut (21 * B) x₀ < 3 * 3 ^ onesTotal (21 * B) w :=
    Nat.lt_of_mul_lt_mul_left h3_mul_lt
  exact h3 B hBB₀ w hstrict ⟨iterShortcut (21 * B) x₀, hy_pos, hy_short, hC_le, h3_dvd⟩

/-- **Principal Declaration `#564` (Zero-Wrap Two-Prime Reciprocity & Dual `3`-Adic Reduction):**
Unconditionally certifies:
1. Zero-wrap reciprocity across every `L` and `x₀ < 2 ^ L`: `iterShortcut L x₀ < 3 ^ m` and
   `2 ^ L * iterShortcut L x₀ = 3 ^ m * x₀ + wordC L w`.
2. Linear carry sandwich for strict ballot words: `3 ^ m ≤ wordC L w + 2 ^ m` and
   `3 * wordC L w ≤ m * 3 ^ m`.
3. Dual `3`-adic short-interval disjointness at linear horizon (`2 ^ (20 * B) * y < 3 * 3 ^ m`)
   reduces full Collatz extinction identically to Wall 1 (`#562`). -/
theorem zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich :
    (∀ L x₀ : ℕ, x₀ < 2 ^ L →
      let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
      iterShortcut L x₀ < 3 ^ onesTotal L w ∧
        2 ^ L * iterShortcut L x₀ = 3 ^ onesTotal L w * x₀ + wordC L w) ∧
    (∀ (L : ℕ) (w : ℕ → Bool),
      3 ^ onesTotal L w ≤ wordC L w + 2 ^ onesTotal L w ∧
        (IsStrictBallotWord L w → 3 * wordC L w ≤ onesTotal L w * 3 ^ onesTotal L w)) ∧
    (∃ B_lin : ℕ, ∀ B₀ : ℕ,
      DualThreeAdicShortIntervalDisjoint (max 6 (max B₀ B_lin)) →
        (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
        (∀ S x_min : ℕ, 1 ≤ S → max 3 (2 ^ max 6 (max B₀ B_lin)) ≤ x_min →
          iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
        ((∀ x : ℕ, 2 ≤ x → x < 2 ^ max 6 (max B₀ B_lin) → ∃ t : ℕ, iterShortcut t x < x) →
          ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1)) := by
  refine ⟨fun L x₀ hx => ⟨iterShortcut_lt_three_pow_onesTotal hx, ?_⟩,
    fun L w => ⟨three_pow_le_wordC_add_two_pow L w, strictBallotWord_three_mul_wordC_le⟩, ?_⟩
  · exact collatz_block_eq_wordC L (fun k => (iterShortcut k x₀ % 2 == 1)) (fun k => iterShortcut k x₀)
      fun k _ => by simpa [iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
  · obtain ⟨B_lin, hred⟩ := unconditional_linear_horizon_ballot_disjointness_reduction
    refine ⟨B_lin, fun B₀ h3 => ?_⟩
    have hdisj6 : LinearHorizonBallotDisjoint (fun B => 21 * B) (max 6 (max B₀ B_lin)) :=
      dualThreeAdicDisjoint_implies_linearHorizonBallotDisjoint (le_max_left 6 _) h3
    have hred_b := hred (max 6 B₀)
    have hdisj_assoc : LinearHorizonBallotDisjoint (fun B => 21 * B) (max (max 6 B₀) B_lin) := by
      intro B hB
      exact hdisj6 B (by rw [← Nat.max_assoc]; exact hB)
    have heq : max 6 (max B₀ B_lin) = max (max 6 B₀) B_lin := (Nat.max_assoc 6 B₀ B_lin).symm
    rw [heq]
    exact hred_b hdisj_assoc

end TwoPrimeReciprocity

end CollatzAnalytic.LinearHorizonBallotDisjointnessCore

-- APAF Bioinformatics | LinearHorizonBallotDisjointnessCore.lean | Approved | 2026-12-18
