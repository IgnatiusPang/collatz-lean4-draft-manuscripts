/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
import CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Single-Speed Hölder Reduction Foundations (`SB #712` Base)

Unconditional, non-closing Side-A foundations for the post-`SB #710` Wall 3 `Q1` v2 plan
(`collatz_conjecture_closed = false`; pure `Finset`/`Real`/`ZMod`, zero `MeasureTheory`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy
`#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones):

1. **Lemma 4.4 (exact halving law & cold-set containment on `SB #710`/`#711` `syrH`):**
   With `q = 2^{-α}` (`0 < q < 1`), `syrH (l + 1) (2⁻¹ * y) ≥ q * syrH (l + 1) y` with exact
   equality whenever `y.val.val % p ≠ 1`, yielding `syrH (2^m * u) ≤ q^{-m} * syrH u` and
   `2^m * syrColdSet τ ⊆ syrColdSet (q^{-m} * τ)`. (Fixes the v2 prose swap between `r = 1 - q`
   and `q = 2^{-α}`.)
2. **Top-of-window single-speed pullback containment & exact bijection cardinality:**
   Anchored at `S_top = S_ref + J` (not `S_ref`), every `S_w ∈ [S_ref, S_top]` hitting `B_d(τ)`
   pulls back into the single set `E_a = a - 2^{-S_top} B_d(q^{-J} τ)` with `|E_a| = |B_d(q^{-J} τ)|`.
3. **Tree-Doubling non-zero-carry mass floor:** With exact `d = 1` normalisation factor
   `φ(p^{b+1}) / (φ(p^b) φ(p)) = p / (p - 1)` (`= 3/2` at `p = 3`), `H_{b+1}/H_b ≥ 2/7` and
   `H_1 ≤ 4/3` yield `P_{x_0}(c(w) ≠ a_0 mod 3) ≥ (2/7) / ((3/2) * (4/3)) = 1/7` exact.
4. **Lemma 4.2 (top-digit uniform averaging `= 1`) & Lemma 4.3 (fibre-atom lower bound).**
5. **Exact Rényi-`q` capacity formula `s_q(p, α)`:** `s_2(3, 1) = 1`, `s_{3/2}(3, 1) > 1`,
   `s_2(3, 2) < 1`, and `s_2(5, 1) < 1`.
-/

namespace CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore

/-! ## 1. Lemma 4.4: Exact Halving Law & Cold-Set Containment on `syrH` -/

section HalvingAndColdSet
variable (p : ℕ) [hp_fact : Fact p.Prime]

/-- Mean-one normalisation of `syrH`: `∑ u, syrH l u = syrD (l + 1)`. -/
theorem syrH_sum_eq_card {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ u : (ZMod (p ^ (l + 1)))ˣ, syrH p hp2 q l u = (syrD p (l + 1) : ℝ) := by
  unfold syrH
  rw [← Finset.mul_sum, syrNu_sum_eq_one p hq0 hq1, mul_one]

/-- Average of `syrH` over `(ZMod (p ^ (l + 1)))ˣ` equals `1`. -/
theorem syrH_mean_eq_one {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((syrD p (l + 1) : ℝ)⁻¹) * ∑ u : (ZMod (p ^ (l + 1)))ˣ, syrH p hp2 q l u = 1 := by
  rw [syrH_sum_eq_card p hq0 hq1]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (syrD_pos p (l + 1)).ne')

/-- Positivity of `syrH` when `2` generates `(ZMod (p ^ (l + 1)))ˣ`. -/
theorem syrH_pos {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 1) hp2) (u : (ZMod (p ^ (l + 1)))ˣ) :
    0 < syrH p hp2 q l u :=
  mul_pos (Nat.cast_pos.mpr (syrD_pos p (l + 1))) (syrNu_pos p hq0 hq1 hgen u)

/-- Exact two-map halving identity for `syrNu` (derived directly from public `twoMap_telescope`). -/
theorem syrNu_halving_eq {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (y : (ZMod (p ^ (l + 2)))ˣ) :
    syrNu p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y) =
      q * syrNu p hp2 q (l + 1) y +
      ∑ v : (ZMod (p ^ (l + 1)))ˣ,
        if y = syrNextLift p l v then (1 - q) * syrNu p hp2 q l v else 0 := by
  have h := twoMap_telescope (twoUnit p (l + 2) hp2) pow_card_eq_one
    (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 2))).ne'
    (fun x => ∑ v : (ZMod (p ^ (l + 1)))ˣ,
      if twoUnit p (l + 2) hp2 * x = syrNextLift p l v then (1 - q) * syrNu p hp2 q l v else 0)
    ((twoUnit p (l + 2) hp2)⁻¹ * y)
  have hpow : ∀ (r : Fin (syrD p (l + 2))) (x : (ZMod (p ^ (l + 2)))ˣ),
      twoUnit p (l + 2) hp2 * (twoUnit p (l + 2) hp2 ^ r.val * x) =
        twoUnit p (l + 2) hp2 ^ (r.val + 1) * x := fun _ _ => by rw [← mul_assoc, ← pow_succ']
  dsimp only [syrNu] at h ⊢
  have h' := by simpa only [hpow] using h
  rw [mul_inv_cancel_left] at h'
  linarith

/-- Exact self-similar halving identity for normalised density `syrH` (Lemma 4.4). -/
theorem syrH_halving_eq {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (y : (ZMod (p ^ (l + 2)))ˣ) :
    syrH p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y) =
      q * syrH p hp2 q (l + 1) y +
      (p : ℝ) * (1 - q) * ∑ v : (ZMod (p ^ (l + 1)))ˣ,
        if y = syrNextLift p l v then syrH p hp2 q l v else 0 := by
  unfold syrH
  rw [syrNu_halving_eq p hq0 hq1 l y, mul_add, ← mul_assoc, mul_comm (syrD p (l + 2) : ℝ) q,
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  rw [syrD_succ p l]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> push_cast <;> ring

/-- Non-negativity of `syrNu` without requiring `GeneratesUnits`. -/
lemma syrNu_nonneg {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (u : (ZMod (p ^ (l + 1)))ˣ) : 0 ≤ syrNu p hp2 q l u := by
  induction l with
  | zero =>
      dsimp only [syrNu]
      refine mul_nonneg (one_div_nonneg.mpr (one_sub_pow_pos hq0 hq1 (syrD_pos p 1)).le)
        (Finset.sum_nonneg fun r _ => ?_)
      split_ifs
      · exact mul_nonneg (pow_nonneg hq0.le _) (by linarith)
      · simp
  | succ l ih =>
      dsimp only [syrNu]
      refine mul_nonneg (one_div_nonneg.mpr (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 2))).le)
        (Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg hq0.le _)
          (Finset.sum_nonneg fun v _ => ?_))
      split_ifs
      · exact mul_nonneg (by linarith) (ih v)
      · exact le_rfl

/-- Non-negativity of `syrH`. -/
lemma syrH_nonneg {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (u : (ZMod (p ^ (l + 1)))ˣ) : 0 ≤ syrH p hp2 q l u :=
  mul_nonneg (Nat.cast_nonneg _) (syrNu_nonneg p hq0 hq1 l u)

/-- **Lemma 4.4 (Pointwise halving lower bound):** `q * H_d(y) ≤ H_d(2⁻¹ * y)` (`q = 2^{-α}`). -/
theorem syrH_halving_ge {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (y : (ZMod (p ^ (l + 2)))ˣ) :
    q * syrH p hp2 q (l + 1) y ≤ syrH p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y) := by
  rw [syrH_halving_eq p hq0 hq1 l y]
  have hsum_nn : 0 ≤ ∑ v : (ZMod (p ^ (l + 1)))ˣ,
      if y = syrNextLift p l v then syrH p hp2 q l v else 0 :=
    Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact syrH_nonneg p hq0 hq1 l v
      · exact le_rfl
  have hc_nn : 0 ≤ (p : ℝ) * (1 - q) := mul_nonneg (Nat.cast_nonneg p) (by linarith)
  linarith [mul_nonneg hc_nn hsum_nn]

/-- Any `syrNextLift` output satisfies `val % p = 1`. -/
lemma syrNextLift_val_mod_p (l : ℕ) (v : (ZMod (p ^ (l + 1)))ˣ) :
    ((syrNextLift p l v : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))).val % p = 1 := by
  have hdvd : p ∣ p ^ (l + 2) := dvd_pow_self p (by omega)
  have hval : ((syrNextLift p l v : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))).val =
      (p * v.val.val + 1) % p ^ (l + 2) := by
    change (((p * v.val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))).val = _
    exact ZMod.val_natCast (p ^ (l + 2)) (p * v.val.val + 1)
  rw [hval, Nat.mod_mod_of_dvd _ hdvd]
  have h1 : (p * v.val.val + 1) % p = 1 % p := by
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  rw [h1, Nat.mod_eq_of_lt hp_fact.out.one_lt]

/-- **Lemma 4.4 (Exact off-shell equality):** if `y ≢ 1 (mod p)`, then `H_d(2⁻¹ * y) = q * H_d(y)`. -/
theorem syrH_halving_eq_of_ne_one_mod_p {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) {y : (ZMod (p ^ (l + 2)))ˣ} (hne : y.val.val % p ≠ 1) :
    syrH p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y) = q * syrH p hp2 q (l + 1) y := by
  rw [syrH_halving_eq p hq0 hq1 l y]
  have hzero : ∀ v : (ZMod (p ^ (l + 1)))ˣ, y ≠ syrNextLift p l v := fun v heq => by
    apply hne
    rw [heq]
    exact syrNextLift_val_mod_p p l v
  simp [hzero]

/-- One-step forward doubling upper bound: `H_d(2 * u) ≤ q⁻¹ * H_d(u)`. -/
theorem syrH_mul_two_le {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (u : (ZMod (p ^ (l + 2)))ˣ) :
    syrH p hp2 q (l + 1) (twoUnit p (l + 2) hp2 * u) ≤ q⁻¹ * syrH p hp2 q (l + 1) u := by
  have h := syrH_halving_ge p (hp2 := hp2) hq0 hq1 l (twoUnit p (l + 2) hp2 * u)
  rw [inv_mul_cancel_left] at h
  calc syrH p hp2 q (l + 1) (twoUnit p (l + 2) hp2 * u)
      = q⁻¹ * (q * syrH p hp2 q (l + 1) (twoUnit p (l + 2) hp2 * u)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
    _ ≤ q⁻¹ * syrH p hp2 q (l + 1) u := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq0.le)

/-- Iterated `m`-step forward doubling bound: `H_d(2^m * u) ≤ q⁻¹ ^ m * H_d(u)`. -/
theorem syrH_mul_twoPow_le {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l m : ℕ) (u : (ZMod (p ^ (l + 2)))ˣ) :
    syrH p hp2 q (l + 1) (twoUnit p (l + 2) hp2 ^ m * u) ≤ q⁻¹ ^ m * syrH p hp2 q (l + 1) u := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ' (twoUnit p (l + 2) hp2) m, mul_assoc, pow_succ' q⁻¹ m, mul_assoc]
      exact (syrH_mul_two_le p hq0 hq1 l (twoUnit p (l + 2) hp2 ^ m * u)).trans
        (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hq0.le))

/-- Cold sublevel set `B_d(τ) = {u ∈ (ℤ/p^d ℤ)ˣ : H_d(u) ≤ τ}` (`d = l + 1`). -/
noncomputable def syrColdSet (hp2 : p ≠ 2) (q : ℝ) (l : ℕ) (τ : ℝ) :
    Finset (ZMod (p ^ (l + 1)))ˣ :=
  by classical exact Finset.univ.filter fun u => syrH p hp2 q l u ≤ τ

lemma mem_syrColdSet_iff {hp2 : p ≠ 2} {q : ℝ} {l : ℕ} {τ : ℝ} {u : (ZMod (p ^ (l + 1)))ˣ} :
    u ∈ syrColdSet p hp2 q l τ ↔ syrH p hp2 q l u ≤ τ := by
  classical simp [syrColdSet]

/-- Monotonicity of cold sublevel sets in the threshold `τ`. -/
lemma syrColdSet_mono {hp2 : p ≠ 2} {q : ℝ} {l : ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    syrColdSet p hp2 q l τ₁ ⊆ syrColdSet p hp2 q l τ₂ := fun _ hu =>
  (mem_syrColdSet_iff p).mpr (((mem_syrColdSet_iff p).mp hu).trans hτ)

/-- **Lemma 4.4 (Cold-set containment):** `2^m * B_d(τ) ⊆ B_d(q⁻¹ ^ m * τ)` for all `m ≥ 0`. -/
theorem syrColdSet_mul_twoPow_subset {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l m : ℕ) (τ : ℝ) :
    (syrColdSet p hp2 q (l + 1) τ).image (fun u => twoUnit p (l + 2) hp2 ^ m * u) ⊆
      syrColdSet p hp2 q (l + 1) (q⁻¹ ^ m * τ) := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  exact (mem_syrColdSet_iff p).mpr <|
    (syrH_mul_twoPow_le p hq0 hq1 l m u).trans
      (mul_le_mul_of_nonneg_left ((mem_syrColdSet_iff p).mp hu) (pow_nonneg (inv_nonneg.mpr hq0.le) m))

/-- `α`-parameterised form of Lemma 4.4: for `q = 2^{-α}`, `2^m * B_d(τ) ⊆ B_d(2^{m α} * τ)`. -/
theorem syrColdSet_mul_twoPow_alpha {α : ℝ} (hα : 0 < α) {hp2 : p ≠ 2}
    (l m : ℕ) (τ : ℝ) :
    (syrColdSet p hp2 ((2 : ℝ) ^ (-α)) (l + 1) τ).image
        (fun u => twoUnit p (l + 2) hp2 ^ m * u) ⊆
      syrColdSet p hp2 ((2 : ℝ) ^ (-α)) (l + 1) ((2 : ℝ) ^ ((m : ℝ) * α) * τ) := by
  have hq0 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hinv : ((2 : ℝ) ^ (-α))⁻¹ ^ m = (2 : ℝ) ^ ((m : ℝ) * α) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
      ← Real.rpow_natCast ((2 : ℝ) ^ α) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [← hinv]
  exact syrColdSet_mul_twoPow_subset p hq0 hq1 l m τ

end HalvingAndColdSet

/-! ## 2. Top-of-Window Single-Speed Pullback & Exact Bijection Cardinality -/

section TopOfWindowPullback
variable (p : ℕ) [hp_fact : Fact p.Prime]

/-- Top-of-window pulled-back bad carry set `E_a = {a - 2^{-S_top} u : u ∈ B} ⊆ ZMod (p^M)`. -/
noncomputable def singleSpeedBadSet (M : ℕ) (hp2 : p ≠ 2)
    (a : ZMod (p ^ M)) (sTop : ℕ) (B : Finset (ZMod (p ^ M))ˣ) : Finset (ZMod (p ^ M)) :=
  by classical exact B.image fun u => a - (((twoUnit p M hp2 ^ sTop)⁻¹ * u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))

/-- Exact bijection cardinality: `|E_a| = |B|`. -/
theorem singleSpeedBadSet_card_eq (M : ℕ) (hp2 : p ≠ 2)
    (a : ZMod (p ^ M)) (sTop : ℕ) (B : Finset (ZMod (p ^ M))ˣ) :
    (singleSpeedBadSet p M hp2 a sTop B).card = B.card := by
  classical
  unfold singleSpeedBadSet
  refine Finset.card_image_of_injective B fun u₁ u₂ h => ?_
  have hval : (((twoUnit p M hp2 ^ sTop)⁻¹ * u₁ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) =
      (((twoUnit p M hp2 ^ sTop)⁻¹ * u₂ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) := by
    have := congrArg (fun z => a - z) h
    simpa [sub_sub_cancel] using this
  exact mul_left_cancel (Units.ext hval)

/-- **Top-of-window single-speed pullback containment (Theorem 6.1, Steps 1–2):**
For any `S_w ∈ [S_ref, S_top]` with `S_top = S_ref + J`, if `2^{S_w}(a - c) = u ∈ B_d(τ)`,
then `c ∈ E_a := a - 2^{-S_top} B_d(q⁻¹ ^ J * τ)` (independent of `S_w`!). -/
theorem singleSpeed_window_pullback_mem {l : ℕ} {hp2 : p ≠ 2} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (a c : ZMod (p ^ (l + 2))) {sRef sW J : ℕ} (hlo : sRef ≤ sW) (hhi : sW ≤ sRef + J)
    {u : (ZMod (p ^ (l + 2)))ˣ}
    (hu_eq : (u : ZMod (p ^ (l + 2))) = ((twoUnit p (l + 2) hp2 ^ sW : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - c))
    (hu_cold : u ∈ syrColdSet p hp2 q (l + 1) τ) :
    c ∈ singleSpeedBadSet p (l + 2) hp2 a (sRef + J)
      (syrColdSet p hp2 q (l + 1) (q⁻¹ ^ J * τ)) := by
  classical
  set sTop := sRef + J
  set m := sTop - sW
  have hm_le : m ≤ J := by omega
  have hsum : m + sW = sTop := by omega
  let v : (ZMod (p ^ (l + 2)))ˣ := twoUnit p (l + 2) hp2 ^ m * u
  have hv_cold : v ∈ syrColdSet p hp2 q (l + 1) (q⁻¹ ^ J * τ) := by
    have h1 : v ∈ syrColdSet p hp2 q (l + 1) (q⁻¹ ^ m * τ) :=
      syrColdSet_mul_twoPow_subset p hq0 hq1 l m τ (Finset.mem_image_of_mem _ hu_cold)
    have hqinv_ge : 1 ≤ q⁻¹ := one_le_inv₀ hq0 |>.mpr hq1.le
    exact syrColdSet_mono p (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hqinv_ge hm_le) hτ) h1
  have hc_eq : a - (((twoUnit p (l + 2) hp2 ^ sTop)⁻¹ * v : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) = c := by
    have hv_val : (v : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sTop : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - c) := by
      dsimp only [v]
      rw [Units.val_mul, hu_eq, ← mul_assoc, ← Units.val_mul, ← pow_add, hsum]
    rw [Units.val_mul, hv_val, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      sub_sub_cancel]
  exact Finset.mem_image.mpr ⟨v, hv_cold, hc_eq⟩

/-- Window-width exponential conversion: `J log 2 ≤ (ε / 2) d log p ⇒ 2^J ≤ p^{ε d / 2}`. -/
theorem two_pow_J_le_p_rpow {p J : ℕ} {ε d : ℝ} (hp : 0 < p)
    (hJ : (J : ℝ) * Real.log 2 ≤ (ε * d / 2) * Real.log p) :
    (2 : ℝ) ^ J ≤ (p : ℝ) ^ (ε * d / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) J), Real.log_pow,
    Real.rpow_def_of_pos hp_pos, mul_comm (Real.log p) (ε * d / 2)]
  exact Real.exp_le_exp.mpr hJ

/-- Window-adjusted cold-set threshold bound: `2^{α J} * p^{-ε d} ≤ p^{-ε d / 2}` at `α = 1`. -/
theorem threshold_mul_two_pow_le {p J : ℕ} {ε d : ℝ} (hp : 0 < p)
    (hJ : (J : ℝ) * Real.log 2 ≤ (ε * d / 2) * Real.log p) :
    (2 : ℝ) ^ J * (p : ℝ) ^ (-(ε * d)) ≤ (p : ℝ) ^ (-(ε * d / 2)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  calc (2 : ℝ) ^ J * (p : ℝ) ^ (-(ε * d))
      ≤ (p : ℝ) ^ (ε * d / 2) * (p : ℝ) ^ (-(ε * d)) :=
          mul_le_mul_of_nonneg_right (two_pow_J_le_p_rpow hp hJ) (Real.rpow_nonneg hp_pos.le _)
    _ = (p : ℝ) ^ (ε * d / 2 + -(ε * d)) := (Real.rpow_add hp_pos _ _).symm
    _ = (p : ℝ) ^ (-(ε * d / 2)) := by congr 1; ring

end TopOfWindowPullback

/-! ## 3. Tree-Doubling Non-Zero-Carry Mass Floor (Lemma 4.1) -/

/-- From `H_{b+1} = pref * H_b * ∑_{c ∈ good} π(c) * H_1(u_c)` (with exact `d = 1` density factor
`pref = φ(p^{b+1}) / (φ(p^b) φ(p)) = p / (p - 1)`), `H_1 ≤ M_1`, and `H_{b+1} ≥ c_td * H_b`,
deduce the non-zero-carry mass floor `∑_{c ∈ good} π(c) ≥ c_td / (pref * M_1)`. -/
theorem nonzero_carry_mass_floor {ι : Type*} (good : Finset ι)
    {π h1 : ι → ℝ} {hb hchild pref ctd m1 : ℝ}
    (hπ_nn : ∀ c ∈ good, 0 ≤ π c) (hh1_le : ∀ c ∈ good, h1 c ≤ m1)
    (hhb_pos : 0 < hb) (hpref_pos : 0 < pref) (hm1_pos : 0 < m1)
    (hsplit : hchild = pref * hb * ∑ c ∈ good, π c * h1 c)
    (htd : ctd * hb ≤ hchild) :
    ctd / (pref * m1) ≤ ∑ c ∈ good, π c := by
  have hsum_le : ∑ c ∈ good, π c * h1 c ≤ m1 * ∑ c ∈ good, π c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => by
      have := mul_le_mul_of_nonneg_left (hh1_le c hc) (hπ_nn c hc)
      linarith
  have h1 : ctd ≤ pref * m1 * ∑ c ∈ good, π c := by
    have hmul : ctd * hb ≤ pref * hb * (m1 * ∑ c ∈ good, π c) := by
      calc ctd * hb ≤ hchild := htd
        _ = pref * hb * ∑ c ∈ good, π c * h1 c := hsplit
        _ ≤ pref * hb * (m1 * ∑ c ∈ good, π c) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_pos hpref_pos hhb_pos).le
    nlinarith
  exact (div_le_iff₀ (mul_pos hpref_pos hm1_pos)).mpr (by linarith)

/-- Concrete `p = 3, α = 1` constant check: with exact `d = 1` normalisation factor
`φ(3^{b+1}) / (φ(3^b) φ(3)) = 3/2`, Tree-Doubling `2/7`, and seed bound `H_1 ≤ 4/3`,
the non-zero-carry mass floor is `(2/7) / ((3/2) * (4/3)) = 1/7` exact (`1/28 < 1/7`). -/
theorem p3_one_carry_floor_const :
    (2 / 7 : ℝ) / ((3 / 2 : ℝ) * (4 / 3 : ℝ)) = 1 / 7 ∧ (1 / 28 : ℝ) < 1 / 7 := by
  norm_num

/-! ## 4. Lemma 4.2 (Top-Digit Uniform Averaging) & Lemma 4.3 (Fibre-Atom Lower Bound) -/

/-- **Lemma 4.2 (group form):** For any finite abelian group `G`, normalised density `H`
(`(1/|G|) ∑ H = 1`), carry `c`, and unit shift `s`, the top-digit average of `H(s * (a - c))`
equals `1` identically. -/
theorem top_digit_avg_eq_one {G : Type*} [Fintype G] [AddCommGroup G]
    {H : G → ℝ} (hH : ((Fintype.card G : ℝ)⁻¹) * ∑ u : G, H u = 1)
    (c : G) (s : G ≃ G) :
    ((Fintype.card G : ℝ)⁻¹) * ∑ a : G, H (s (a - c)) = 1 := by
  have heq : (∑ a : G, H (s (a - c))) = ∑ u : G, H u := by
    let e : G ≃ G := (Equiv.subRight c).trans s
    exact Fintype.sum_equiv e (fun a => H (s (a - c))) H (fun _ => rfl)
  rw [heq, hH]

/-- **Lemma 4.2 (weighted kernel form):** Averaging `∑_w π(w) * H(s_w(a - c_w))` over top digit
`a ∈ G` yields `1` identically for any probability law `π`. -/
theorem top_digit_kernel_avg_eq_one {G ι : Type*} [Fintype G] [AddCommGroup G]
    (W : Finset ι) {π : ι → ℝ} (hπ : ∑ w ∈ W, π w = 1)
    {H : G → ℝ} (hH : ((Fintype.card G : ℝ)⁻¹) * ∑ u : G, H u = 1)
    (c : ι → G) (s : ι → G ≃ G) :
    ((Fintype.card G : ℝ)⁻¹) * ∑ a : G, ∑ w ∈ W, π w * H (s w (a - c w)) = 1 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ w ∈ W, ((Fintype.card G : ℝ)⁻¹) * ∑ a : G, π w * H (s w (a - c w))
      = ∑ w ∈ W, π w * (((Fintype.card G : ℝ)⁻¹) * ∑ a : G, H (s w (a - c w))) :=
          Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]; ring
    _ = ∑ w ∈ W, π w := by simp_rw [top_digit_avg_eq_one hH, mul_one]
    _ = 1 := hπ

/-- **Lemma 4.2 (exact `syrH` instantiation on `ZMod (p ^ M)`):** Extending `syrH` by `0` on
non-units, its top-digit average over all `a : ZMod (p ^ M)` equals `1` identically. -/
theorem syrH_top_digit_avg_eq_one (p : ℕ) [Fact p.Prime] {l : ℕ} {hp2 : p ≠ 2}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c : ZMod (p ^ (l + 1))) (s : (ZMod (p ^ (l + 1)))ˣ) :
    let Hext : ZMod (p ^ (l + 1)) → ℝ := fun z =>
      if hz : IsUnit z then syrH p hp2 q l hz.unit else 0
    ((syrD p (l + 1) : ℝ)⁻¹) * ∑ a : ZMod (p ^ (l + 1)), Hext ((s : ZMod (p ^ (l + 1))) * (a - c)) = 1 := by
  classical
  intro Hext
  have hcard : Fintype.card (ZMod (p ^ (l + 1)))ˣ = syrD p (l + 1) := rfl
  let mulS : ZMod (p ^ (l + 1)) ≃ ZMod (p ^ (l + 1)) :=
    { toFun := fun z => (s : ZMod (p ^ (l + 1))) * z
      invFun := fun z => ((s⁻¹ : (ZMod (p ^ (l + 1)))ˣ) : ZMod (p ^ (l + 1))) * z
      left_inv := fun z => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun z => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  let e : ZMod (p ^ (l + 1)) ≃ ZMod (p ^ (l + 1)) := (Equiv.subRight c).trans mulS
  have hsum_eq : (∑ a : ZMod (p ^ (l + 1)), Hext ((s : ZMod (p ^ (l + 1))) * (a - c))) =
      ∑ z : ZMod (p ^ (l + 1)), Hext z :=
    Fintype.sum_equiv e (fun a => Hext ((s : ZMod (p ^ (l + 1))) * (a - c))) Hext (fun _ => rfl)
  rw [hsum_eq]
  have hunit_sum : (∑ z : ZMod (p ^ (l + 1)), Hext z) =
      ∑ u : (ZMod (p ^ (l + 1)))ˣ, syrH p hp2 q l u := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : ZMod (p ^ (l + 1)) => IsUnit z)]
    have hnon : ∑ z ∈ Finset.univ.filter (fun z : ZMod (p ^ (l + 1)) => ¬ IsUnit z), Hext z = 0 :=
      Finset.sum_eq_zero fun z hz => by simp [Hext, (Finset.mem_filter.mp hz).2]
    rw [hnon, add_zero]
    symm
    exact Finset.sum_bij (fun u _ => (u : ZMod (p ^ (l + 1))))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun z hz => ⟨(Finset.mem_filter.mp hz).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
      (fun u _ => by simp [Hext, u.isUnit])
  rw [hunit_sum]
  exact syrH_mean_eq_one p hq0 hq1

/-- **Lemma 4.3 (Fibre-atom lower bound):** Pushing a non-negative prefix-word law `π` forward
along any map `φ : W → A × V` gives `max_{a, v} κ(a, v) ≥ max_w π(w)`. -/
theorem fibre_atom_ge_max_pi {W A V : Type*} [DecidableEq A] [DecidableEq V]
    [Fintype A] [Fintype V] [Nonempty A] [Nonempty V]
    (s : Finset W) (hs : s.Nonempty) (π : W → ℝ) (hπ_nn : ∀ w ∈ s, 0 ≤ π w)
    (φ : W → A × V) :
    let κ : A × V → ℝ := fun av => ∑ w ∈ s.filter (fun w => φ w = av), π w
    s.sup' hs π ≤ Finset.univ.sup' Finset.univ_nonempty κ := by
  intro κ
  refine Finset.sup'_le hs π fun w hw => ?_
  have hle_k : π w ≤ κ (φ w) :=
    Finset.single_le_sum (fun w' hw' => hπ_nn w' (Finset.mem_filter.mp hw').1)
      (Finset.mem_filter.mpr ⟨hw, rfl⟩)
  exact hle_k.trans (Finset.le_sup' κ (Finset.mem_univ (φ w)))

/-! ## 5. Exact Rényi-`q` Capacity Formula `s_q(p, α)` (`E3`) -/

/-- Exact Rényi-`q` capacity of the self-similar Syracuse IFS:
`s_q(p, α) = (log(1 - 2^{-α q}) - q log(1 - 2^{-α})) / ((q - 1) log p)`. -/
noncomputable def renyiCap (p : ℕ) (α q : ℝ) : ℝ :=
  (Real.log (1 - (2 : ℝ) ^ (-α * q)) - q * Real.log (1 - (2 : ℝ) ^ (-α))) /
    ((q - 1) * Real.log p)

/-- Closed-form rewrite at `α = 1`: `s_q(p, 1) = log(2^q - 1) / ((q - 1) log p)`. -/
theorem renyiCap_alpha_one_eq (p : ℕ) {q : ℝ} (hq : 0 < q) :
    renyiCap p 1 q = Real.log ((2 : ℝ) ^ q - 1) / ((q - 1) * Real.log p) := by
  unfold renyiCap
  congr 1
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have h2qm : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
  have hrew : (1 - (2 : ℝ) ^ (-(1 : ℝ) * q)) = ((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q := by
    rw [neg_one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2q.ne']
  rw [hrew, Real.log_div (by linarith) h2q.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hhalf : (1 - (2 : ℝ) ^ (-(1 : ℝ))) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv]
  ring

/-- `s_2(p, α) = log((1 - 2^{-2α}) / (1 - 2^{-α})^2) / log p`. -/
lemma renyiCap_two_eq (p : ℕ) {α : ℝ} (hα : 0 < α) :
    renyiCap p α 2 = Real.log ((1 - (2 : ℝ) ^ (-2 * α)) / (1 - (2 : ℝ) ^ (-α)) ^ 2) / Real.log p := by
  unfold renyiCap
  have hq1 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hq2 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-2 * α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  rw [show -α * 2 = -2 * α by ring, Real.log_div hq2.ne' (pow_pos hq1 2).ne', Real.log_pow]
  norm_num

/-- **Exact `L^2` boundary at `p = 3, α = 1`:** `s_2(3, 1) = 1` (zero `L^2` slack!). -/
theorem renyiCap_three_one_two : renyiCap 3 1 2 = 1 := by
  rw [renyiCap_alpha_one_eq 3 (by norm_num)]
  have hnum : (2 : ℝ) ^ (2 : ℝ) - 1 = 3 := by norm_num
  rw [hnum]
  have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [hlog3]

/-- **Positive slack in `(1, 2)` at `p = 3, α = 1`:** `s_{3/2}(3, 1) > 1`. -/
theorem renyiCap_three_one_three_halves_gt_one : 1 < renyiCap 3 1 (3 / 2) := by
  rw [renyiCap_alpha_one_eq 3 (by norm_num)]
  push_cast
  have hden : 0 < ((3 / 2 : ℝ) - 1) * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  rw [one_lt_div hden]
  have hsqrt : (3 : ℝ) < ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) ^ 2 := by
    have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  have hlog_lt : Real.log 3 < 2 * Real.log ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) := by
    have hpos : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) - 1 := by
      linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [show 2 * Real.log ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) = Real.log (((2 : ℝ) ^ (3 / 2 : ℝ) - 1) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) hsqrt
  linarith

/-- **Frozen control `p = 3, α = 2`:** `s_2(3, 2) < 1`. -/
theorem renyiCap_three_two_two_lt_one : renyiCap 3 2 2 < 1 := by
  rw [renyiCap_two_eq 3 (by norm_num)]
  push_cast
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_one hlog3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Frozen control `p = 5, α = 1`:** `s_2(5, 1) < 1`. -/
theorem renyiCap_five_one_two_lt_one : renyiCap 5 1 2 < 1 := by
  rw [renyiCap_two_eq 5 (by norm_num)]
  push_cast
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [div_lt_one hlog5]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase

/- APAF Bioinformatics | KrasikovSingleSpeedHolderReductionBase.lean | Approved | 2026-12-28 -/
