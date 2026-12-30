/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase
import CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase

/-!
# Universal `k`-Step Lag Pullback Projection Identity and `p = 5, M = 4` Witnesses (`SB-741` Module M3 of 4)

Unconditional finite-ring theorems for all odd primes `p ≥ 3`, `c : ℤ` with `p ∤ c`, `w ∈ (0, 1)`,
and levels `M = m₀ + k + 1 ≥ k + 1` (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`;
zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689`/`ChernoffExpTail` hubs,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Note on indexing: following `SB-739` (`statH`, `primShell`), `m₀ : ℕ` is zero-based so level `m₀`
lives on `(ZMod (p ^ (m₀ + 1)))ˣ` (`m₀ = 0` is level `1`, `m₀ = 1` is level `2`, etc.).
Note on `SB-739` private helpers: projection orthogonality is proved directly from public
`haarInner`, `kpOp`, `kpAdjOp`, `haarInner_kpOp_eq_kpAdjOp`, `fibreAvg`, `fibrePullback`, and `inVM`.
-/

namespace CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase
open CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase

/-! ## 1. Iterated Transfer, Adjoint, Orthogonal Projection `projVM`, and `qLagPullbackOp` -/

/-- `k`-fold iterate `K_p^k : L²((ZMod (p^{m₀ + 1}))ˣ) → L²((ZMod (p^{m₀ + k + 1}))ˣ)`. -/
def kpIterOp (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    (m₀ : ℕ) : (k : ℕ) → ((ZMod (p ^ (m₀ + 1)))ˣ → ℂ) → ((ZMod (p ^ (m₀ + k + 1)))ˣ → ℂ)
  | 0, f => f
  | k + 1, f =>
      let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (m₀ + k + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      kpOp p c (m₀ + k + 1) hp hp_odd hc w (kpIterOp p c hp hp_odd hc w m₀ k f)

/-- `k`-fold adjoint iterate `(K_p^*)^k : L²((ZMod (p^{m₀ + k + 1}))ˣ) → L²((ZMod (p^{m₀ + 1}))ˣ)`. -/
def kpAdjIterOp (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    (m₀ : ℕ) : (k : ℕ) → ((ZMod (p ^ (m₀ + k + 1)))ˣ → ℂ) → ((ZMod (p ^ (m₀ + 1)))ˣ → ℂ)
  | 0, g => g
  | k + 1, g =>
      let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; let _ : NeZero (p ^ (m₀ + k + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      kpAdjIterOp p c hp hp_odd hc w m₀ k (kpAdjOp p c (m₀ + k + 1) hp hp_odd hc w g)

/-- Orthogonal projection `P_{V_{m + 1}}` onto the fibre-zero-mean subspace `V_{m + 1}`. -/
def projVM (p : ℕ) : (m : ℕ) → [NeZero (p ^ (m + 1))] →
    ((ZMod (p ^ (m + 1)))ˣ → ℂ) → ((ZMod (p ^ (m + 1)))ˣ → ℂ)
  | 0, _, g => fun z => g z - (((p ^ 1).totient : ℂ)⁻¹) * ∑ u : (ZMod (p ^ 1))ˣ, g u
  | m' + 1, hnz, g =>
      let _ : NeZero (p ^ (m' + 1)) := ⟨fun h0 => hnz.out (by rw [(pow_eq_zero_iff (Nat.succ_ne_zero m')).mp h0, zero_pow (Nat.succ_ne_zero (m' + 1))])⟩
      fun z => g z - fibrePullback p (m' + 1) (fibreAvg p (m' + 1) g) z

/-- Exact `k`-step projected lag pullback operator
    `Q_{m₀ + k + 1, r}^{(k)}(f) = P_{V_{m₀ + 1}} (K_p^*)^k T_{r d₁} K_p^k f`. -/
def qLagPullbackOp (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    (m₀ k r : ℕ) (f : (ZMod (p ^ (m₀ + 1)))ˣ → ℂ) : (ZMod (p ^ (m₀ + 1)))ˣ → ℂ :=
  let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; let _ : NeZero (p ^ (m₀ + 1)) := ⟨pow_ne_zero (m₀ + 1) hp.pos.ne'⟩
  let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero (m₀ + k + 1) hp.pos.ne'⟩
  projVM p m₀ (kpAdjIterOp p c hp hp_odd hc w m₀ k (shiftedTildeOp p c (m₀ + k + 1) (r * ordTwoModPow p 1 hp_odd) (kpIterOp p c hp hp_odd hc w m₀ k f)))

/-- Exact adjointness `⟨K_p^k f, g⟩ = ⟨f, (K_p^*)^k g⟩` for all `m₀, k : ℕ`. -/
theorem haarInner_kpIterOp_eq_kpAdjIterOp {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) (m₀ : ℕ) :
    ∀ (k : ℕ),
      let _ : NeZero (p ^ (m₀ + 1)) := ⟨pow_ne_zero (m₀ + 1) hp.pos.ne'⟩
      let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero (m₀ + k + 1) hp.pos.ne'⟩
      ∀ (f : (ZMod (p ^ (m₀ + 1)))ˣ → ℂ) (g : (ZMod (p ^ (m₀ + k + 1)))ˣ → ℂ),
        haarInner (kpIterOp p c hp hp_odd hc w m₀ k f) g =
          haarInner f (kpAdjIterOp p c hp hp_odd hc w m₀ k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
      let _ : NeZero (p ^ (m₀ + 1)) := ⟨pow_ne_zero (m₀ + 1) hp.pos.ne'⟩; let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero (m₀ + k + 1) hp.pos.ne'⟩
      let _ : NeZero (p ^ (m₀ + k + 2)) := ⟨pow_ne_zero (m₀ + k + 2) hp.pos.ne'⟩
      calc haarInner (kpOp p c (m₀ + k + 1) hp hp_odd hc w (kpIterOp p c hp hp_odd hc w m₀ k f)) g
          = haarInner (kpIterOp p c hp hp_odd hc w m₀ k f) (kpAdjOp p c (m₀ + k + 1) hp hp_odd hc w g) :=
            haarInner_kpOp_eq_kpAdjOp hp hp_odd (Nat.succ_pos _) hc w _ _
        _ = haarInner f (kpAdjIterOp p c hp hp_odd hc w m₀ k (kpAdjOp p c (m₀ + k + 1) hp hp_odd hc w g)) :=
            haarInner_kpIterOp_eq_kpAdjIterOp hp hp_odd hc w m₀ k _ _

/-- **Left self-adjoint projection cancellation on `V_{m + 1}`:**
    for all `m : ℕ`, `f ∈ V_{m + 1}`, and arbitrary `g`, `⟨f, P_{V_{m + 1}} g⟩ = ⟨f, g⟩`. -/
theorem haarInner_projVM_left_of_inVM {p : ℕ} (hp : p.Prime) :
    ∀ {m : ℕ} [NeZero (p ^ (m + 1))] {f g : (ZMod (p ^ (m + 1)))ˣ → ℂ},
      inVM p (m + 1) f → haarInner f (projVM p m g) = haarInner f g
  | 0, _, f, g, hf => by
      have hf0 : ∑ y : (ZMod (p ^ 1))ˣ, f y = 0 := by simpa [inVM] using hf
      unfold haarInner projVM; dsimp only; congr 1
      have hsub : ∑ r : (ZMod (p ^ 1))ˣ, f r * star (g r - (((p ^ 1).totient : ℂ)⁻¹) * ∑ u : (ZMod (p ^ 1))ˣ, g u) =
          (∑ r : (ZMod (p ^ 1))ˣ, f r * star (g r)) - (∑ r : (ZMod (p ^ 1))ˣ, f r) * star ((((p ^ 1).totient : ℂ)⁻¹) * ∑ u : (ZMod (p ^ 1))ˣ, g u) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [star_sub, mul_sub]
      rw [hsub, hf0, zero_mul, sub_zero]
  | m' + 1, _, f, g, hf => by
      let _ : NeZero (p ^ (m' + 1)) := ⟨pow_ne_zero (m' + 1) hp.pos.ne'⟩
      have hf_fib : ∀ y₀ : (ZMod (p ^ (m' + 1)))ˣ, ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ (m' + 2)))ˣ => unitCastDown p (m' + 1) y = y₀), f y = 0 := fun y₀ => by
        have hf' := (by simpa [inVM, show 2 ≤ m' + 2 by omega] using hf : ∀ u₀ : (ZMod (p ^ (m' + 1)))ˣ,
            ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ (m' + 2)))ˣ => (ZMod.cast (y : ZMod (p ^ (m' + 2))) : ZMod (p ^ (m' + 1))) = (u₀ : ZMod (p ^ (m' + 1)))), f y = 0) y₀
        have heq_f : Finset.univ.filter (fun y : (ZMod (p ^ (m' + 2)))ˣ => unitCastDown p (m' + 1) y = y₀) =
            Finset.univ.filter (fun y : (ZMod (p ^ (m' + 2)))ˣ => (ZMod.cast (y : ZMod (p ^ (m' + 2))) : ZMod (p ^ (m' + 1))) = (y₀ : ZMod (p ^ (m' + 1)))) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.ext_iff]
          change (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m' + 1))) (ZMod (p ^ (m' + 1))) (y : ZMod (p ^ (m' + 2))) = (y₀ : ZMod (p ^ (m' + 1)))) ↔ _; rw [ZMod.castHom_apply]
        rw [heq_f]; exact hf'
      unfold haarInner projVM; dsimp only; congr 1
      have horth : ∑ z : (ZMod (p ^ (m' + 2)))ˣ, f z * star (fibrePullback p (m' + 1) (fibreAvg p (m' + 1) g) z) = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := unitCastDown p (m' + 1)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_eq_zero fun y₀ _ => ?_
        have hconst : ∑ z ∈ Finset.univ.filter (fun z : (ZMod (p ^ (m' + 2)))ˣ => unitCastDown p (m' + 1) z = y₀),
            f z * star (fibrePullback p (m' + 1) (fibreAvg p (m' + 1) g) z) =
          (∑ z ∈ Finset.univ.filter (fun z : (ZMod (p ^ (m' + 2)))ˣ => unitCastDown p (m' + 1) z = y₀), f z) * star (fibreAvg p (m' + 1) g y₀) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z hz => by unfold fibrePullback; rw [(Finset.mem_filter.mp hz).2]
        rw [hconst, hf_fib y₀, zero_mul]
      have hsub : ∑ z : (ZMod (p ^ (m' + 2)))ˣ, f z * star (g z - fibrePullback p (m' + 1) (fibreAvg p (m' + 1) g) z) =
          (∑ z : (ZMod (p ^ (m' + 2)))ˣ, f z * star (g z)) - ∑ z : (ZMod (p ^ (m' + 2)))ˣ, f z * star (fibrePullback p (m' + 1) (fibreAvg p (m' + 1) g) z) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [star_sub, mul_sub]
      rw [hsub, horth, sub_zero]

/-- **Universal `k`-step lag pullback projection identity:**
    for all odd primes `p`, `p ∤ c`, `w : ℝ`, `m₀, k, r : ℕ` (target level `M = m₀ + k + 1 ≥ k + 1`),
    and `f ∈ V_{m₀ + 1}`, `⟨K_p^k f, T_{r d₁} K_p^k f⟩ = ⟨f, Q_{m₀ + k + 1, r}^{(k)} f⟩`. -/
theorem haarInner_kpIter_shift_eq_qLagPullback {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    (m₀ k r : ℕ) :
    let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩
    let _ : NeZero (p ^ (m₀ + 1)) := ⟨pow_ne_zero (m₀ + 1) hp.pos.ne'⟩
    let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero (m₀ + k + 1) hp.pos.ne'⟩
    ∀ {f : (ZMod (p ^ (m₀ + 1)))ˣ → ℂ}, inVM p (m₀ + 1) f →
      haarInner (kpIterOp p c hp hp_odd hc w m₀ k f)
        (shiftedTildeOp p c (m₀ + k + 1) (r * ordTwoModPow p 1 hp_odd)
          (kpIterOp p c hp hp_odd hc w m₀ k f)) =
      haarInner f (qLagPullbackOp p c hp hp_odd hc w m₀ k r f) := by
  intro _ _ _ f hf
  unfold qLagPullbackOp
  rw [haarInner_kpIterOp_eq_kpAdjIterOp hp hp_odd hc w m₀ k f _,
    haarInner_projVM_left_of_inVM hp hf]

/-- **Exact primitive-shell iteration `g_{j + k + 2} = K_p^k g_{j + 2}` for all `j, k : ℕ`.** -/
theorem statH_primShell_eq_kpIter_of_ge_two {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (j : ℕ) :
    ∀ (k : ℕ),
      primShell p c hp hp_odd hc w (j + 1 + k) =
        kpIterOp p c hp hp_odd hc w (j + 1) k (primShell p c hp hp_odd hc w (j + 1))
  | 0 => rfl
  | k + 1 => by
      have hrec : ∀ (n : ℕ), 1 ≤ n →
          let _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
          let _ : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
          primShell p c hp hp_odd hc w (n + 1) =
            kpOp p c (n + 1) hp hp_odd hc w (primShell p c hp hp_odd hc w n) := fun n hn => by
        cases n with
        | zero => omega
        | succ m => exact primShell_recursion_eq_kpOp_of_ge_three hp hp_odd hc hw0 hw1 m
      let _ : NeZero (p ^ (j + 1 + k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      let _ : NeZero (p ^ (j + 1 + k + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      have hstep := hrec (j + 1 + k) (by omega)
      change primShell p c hp hp_odd hc w (j + 1 + k + 1) =
        kpOp p c (j + 1 + k + 1) hp hp_odd hc w
          (kpIterOp p c hp hp_odd hc w (j + 1) k (primShell p c hp hp_odd hc w (j + 1)))
      rw [← statH_primShell_eq_kpIter_of_ge_two hp hp_odd hc hw0 hw1 j k]
      exact hstep

/-! ## 2. Exact `p = 5, M = 4, w = 1/2` Witnesses (Zero 500-Unit Kernel Evaluation) -/

private lemma p5_ord_one : ordTwoModPow 5 1 (by decide) = 4 := by
  have hle : ordTwoModPow 5 1 (by decide) ≤ 4 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one
    (Units.ext (by decide : (2 : ZMod (5 ^ 1)) ^ 4 = 1) : (twoUnit 5 1 (by decide)) ^ 4 = 1))
  have hpos := ordTwoModPow_pos 5 1 (by decide)
  have hval : (2 : ZMod (5 ^ 1)) ^ ordTwoModPow 5 1 (by decide) = 1 := by
    rw [show (2 : ZMod (5 ^ 1)) = (twoUnit 5 1 (by decide) : ZMod (5 ^ 1)) from rfl,
      ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (pow_orderOf_eq_one (twoUnit 5 1 (by decide)))
  generalize ordTwoModPow 5 1 (by decide) = o at hle hpos hval ⊢
  interval_cases o <;> first | rfl | exact absurd hval (by decide)

private lemma p5_ord_two : ordTwoModPow 5 2 (by decide) = 20 := by
  have hdiv : ordTwoModPow 5 2 (by decide) ∣ 20 := orderOf_dvd_of_pow_eq_one
    (Units.ext (by decide : (2 : ZMod (5 ^ 2)) ^ 20 = 1) : (twoUnit 5 2 (by decide)) ^ 20 = 1)
  have hle : ordTwoModPow 5 2 (by decide) ≤ 20 := Nat.le_of_dvd (by decide) hdiv
  have hpos := ordTwoModPow_pos 5 2 (by decide)
  have hd4 : 4 ∣ ordTwoModPow 5 2 (by decide) :=
    Nat.dvd_trans (by rw [p5_ord_one]) (ordTwoModPow_one_dvd_succ (p := 5) (m := 1) (by decide))
  have hval : (2 : ZMod (5 ^ 2)) ^ ordTwoModPow 5 2 (by decide) = 1 := by
    rw [show (2 : ZMod (5 ^ 2)) = (twoUnit 5 2 (by decide) : ZMod (5 ^ 2)) from rfl,
      ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (pow_orderOf_eq_one (twoUnit 5 2 (by decide)))
  generalize ordTwoModPow 5 2 (by decide) = o at hdiv hle hpos hd4 hval ⊢
  interval_cases o <;> first | rfl | omega | exact absurd hval (by decide)

private lemma p5_pow_two_inj {m o a b : ℕ} [NeZero (5 ^ m)]
    (hord : ordTwoModPow 5 m (by decide) = o) (ha : a < o) (hb : b < o)
    (heq : twoUnit 5 m (by decide) ^ (a + 1) = twoUnit 5 m (by decide) ^ (b + 1)) : a = b := by
  have hstep : ∀ x y : ℕ, x ≤ y → y - x < o →
      twoUnit 5 m (by decide) ^ x = twoUnit 5 m (by decide) ^ y → x = y := fun x y hxy hlt he => by
    by_contra hne
    have hpow1 : twoUnit 5 m (by decide) ^ (y - x) = 1 :=
      mul_left_cancel (a := twoUnit 5 m (by decide) ^ x) (by rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, he])
    exact absurd (Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hpow1)) (not_le_of_gt hlt)
  rcases le_total a b with hle | hle
  · exact Nat.succ.inj (hstep _ _ (by omega) (by omega) heq)
  · exact (Nat.succ.inj (hstep _ _ (by omega) (by omega) heq.symm)).symm

private lemma sum_range20_split {α : Type*} [AddCommMonoid α] (F : ℕ → α) :
    ∑ k ∈ Finset.range 20, F k = ∑ j ∈ Finset.range 5, ∑ t ∈ Finset.range 4, F (j * 4 + t) := by
  symm; rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun q => q.1 * 4 + q.2) (fun k => (k / 4, k % 4))
    (fun q hq => Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_product.mp hq).1; have := Finset.mem_range.mp (Finset.mem_product.mp hq).2; omega))
    (fun k hk => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), Finset.mem_range.mpr (Nat.mod_lt k (by decide))⟩)
    (fun q hq => by have := Finset.mem_range.mp (Finset.mem_product.mp hq).2; exact Prod.ext (by omega) (by omega))
    (fun k _ => by omega) (fun _ _ => rfl)

private lemma p5_sum_units_eq_range {m o : ℕ} [NeZero (5 ^ m)]
    (hord : ordTwoModPow 5 m (by decide) = o) (hcard_eq : (5 ^ m).totient = o)
    {α : Type*} [AddCommMonoid α] (F : (ZMod (5 ^ m))ˣ → α) :
    ∑ u : (ZMod (5 ^ m))ˣ, F u = ∑ k ∈ Finset.range o, F ((twoUnit 5 m (by decide) ^ (k + 1))⁻¹) := by
  let rOf : ℕ → (ZMod (5 ^ m))ˣ := fun k => (twoUnit 5 m (by decide) ^ (k + 1))⁻¹
  have hsurj : ∀ u : (ZMod (5 ^ m))ˣ, ∃ k < o, u = rOf k := fun u => by
    have hc : (Finset.univ.image (fun i : Fin o => rOf i.val)).card = o := by
      rw [Finset.card_image_of_injective _ fun i j heq => Fin.ext (p5_pow_two_inj hord i.isLt j.isLt (inv_injective heq)), Finset.card_univ, Fintype.card_fin]
    rcases Finset.mem_image.mp (Finset.eq_univ_of_card _ (by rw [hc, ZMod.card_units_eq_totient, hcard_eq]) ▸ Finset.mem_univ u) with ⟨i, _, hi⟩
    exact ⟨i.val, i.isLt, hi.symm⟩
  let invF : (ZMod (5 ^ m))ˣ → ℕ := fun u => if h : ∃ k < o, u = rOf k then Classical.choose h else 0
  symm; refine Finset.sum_nbij' rOf invF (fun _ _ => Finset.mem_univ _)
    (fun u _ => by have h := hsurj u; dsimp [invF]; rw [dite_eq_left h]; exact Finset.mem_range.mpr (Classical.choose_spec h).1)
    (fun k hk => by
      have h : ∃ l < o, rOf k = rOf l := ⟨k, Finset.mem_range.mp hk, rfl⟩; dsimp [invF]; rw [dite_eq_left h]
      exact (p5_pow_two_inj hord (Finset.mem_range.mp hk) (Classical.choose_spec h).1 (inv_injective (Classical.choose_spec h).2)).symm)
    (fun u _ => by have h := hsurj u; dsimp [invF]; rw [dite_eq_left h]; exact (Classical.choose_spec h).2.symm) (fun _ _ => rfl)

private def p5G2Coeff : ℕ → ℝ
  | 0 => -25120 / 13981 | 1 => -32672 / 41943 | 2 => 8640 / 13981 | 3 => -54304 / 41943 | _ => 45472 / 13981

private def p5H1Val : ℕ → ℝ
  | 3 => 32 / 15 | 4 => 16 / 15 | 2 => 8 / 15 | _ => 4 / 15

private lemma p5_statH1_on_inv (t : ℕ) (ht : t < 4) :
    statH1 5 1 (by decide) (by decide) (by decide) (1 / 2) ((twoUnit 5 1 (by decide) ^ (t + 1))⁻¹) =
      (((32 / 15 : ℝ) * (1 / 2) ^ t : ℝ) : ℂ) := by
  have hd1 := p5_ord_one
  have hc1 : ((isUnit_intCast_prime_pow (p := 5) (m := 1) (c := 1) (by decide) (by decide)).unit : (ZMod (5 ^ 1))ˣ) = 1 :=
    Units.ext (by change ((1 : ℤ) : ZMod (5 ^ 1)) = 1; norm_num)
  unfold statH1; simp only [hd1, hc1]
  rw [Finset.sum_eq_single t
    (fun k hk hne => ite_eq_right fun heq => hne <|
      p5_pow_two_inj hd1 (Finset.mem_range.mp hk) ht (eq_of_mul_inv_eq_one heq))
    (fun h => absurd (Finset.mem_range.mpr ht) h), ite_eq_left (mul_inv_cancel _), ← Complex.ofReal_mul]
  congr 1; norm_num

private lemma p5_inv_pow_val (t : ℕ) (ht : t < 4) :
    ((twoUnit 5 1 (by decide) ^ (t + 1))⁻¹ : (ZMod (5 ^ 1))ˣ).val.val =
      match t with | 0 => 3 | 1 => 4 | 2 => 2 | _ => 1 := by
  have mk : ∀ (e v : ℕ) (hv : v.Coprime (5 ^ 1)) (_hlt : v < 5 ^ 1),
      (2 : ZMod (5 ^ 1)) ^ e * (v : ZMod (5 ^ 1)) = 1 →
      ((twoUnit 5 1 (by decide) ^ e)⁻¹ : (ZMod (5 ^ 1))ˣ).val.val = v := fun e v hv hlt heq => by
    have hmul : twoUnit 5 1 (by decide) ^ e * (twoUnit 5 1 (by decide) ^ e)⁻¹ = 1 := mul_inv_cancel _
    have h1 : twoUnit 5 1 (by decide) ^ e * ZMod.unitOfCoprime v hv = 1 :=
      Units.ext (by rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]; exact heq)
    rw [mul_left_cancel (hmul.trans h1.symm)]
    exact ZMod.val_natCast_of_lt hlt
  interval_cases t
  · exact mk 1 3 (by decide) (by decide) (by decide)
  · exact mk 2 4 (by decide) (by decide) (by decide)
  · exact mk 3 2 (by decide) (by decide) (by decide)
  · exact mk 4 1 (by decide) (by decide) (by decide)

private lemma p5_statH1_on_val (x : (ZMod (5 ^ 1))ˣ) :
    statH1 5 1 (by decide) (by decide) (by decide) (1 / 2) x = ((p5H1Val x.val.val : ℝ) : ℂ) := by
  have hcard : (Finset.univ.image (fun t : Fin 4 => (twoUnit 5 1 (by decide) ^ (t.val + 1))⁻¹)).card = 4 := by
    rw [Finset.card_image_of_injective _ fun i j heq =>
      Fin.ext (p5_pow_two_inj p5_ord_one i.isLt j.isLt (inv_injective heq)),
      Finset.card_univ, Fintype.card_fin]
  have hall := Finset.eq_univ_of_card
    (Finset.univ.image (fun t : Fin 4 => (twoUnit 5 1 (by decide) ^ (t.val + 1))⁻¹))
    (by rw [hcard, ZMod.card_units_eq_totient, Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1)]; norm_num)
  rcases Finset.mem_image.mp (hall ▸ Finset.mem_univ x) with ⟨t, _, rfl⟩
  rw [p5_statH1_on_inv t.val t.isLt, p5_inv_pow_val t.val t.isLt]
  congr 1; fin_cases t <;> simp only [p5H1Val] <;> norm_num

private lemma p5_g2_closed_form (j t : ℕ) (hj : j < 5) (ht : t < 4) :
    primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
      ((twoUnit 5 2 (by decide) ^ (j * 4 + t + 1))⁻¹) =
      ((p5G2Coeff j * (1 / 2 : ℝ) ^ t : ℝ) : ℂ) := by
  have hd2 := p5_ord_two
  set r : (ZMod (5 ^ 2))ˣ := (twoUnit 5 2 (by decide) ^ (j * 4 + t + 1))⁻¹
  have hhom : unitCastDown 5 1 (twoUnit 5 2 (by decide)) = twoUnit 5 1 (by decide) :=
    Units.ext (map_ofNat (ZMod.castHom (pow_dvd_pow 5 (by decide)) (ZMod (5 ^ 1))) 2)
  have h2_4 : twoUnit 5 1 (by decide) ^ 4 = 1 := Units.ext (by decide : (2 : ZMod (5 ^ 1)) ^ 4 = 1)
  have h2_20 : twoUnit 5 2 (by decide) ^ 20 = 1 := Units.ext (by decide : (2 : ZMod 25) ^ 20 = 1)
  have hcast : unitCastDown 5 1 r = (twoUnit 5 1 (by decide) ^ (t + 1))⁻¹ := by
    dsimp [r]; rw [map_inv, map_pow, hhom, show j * 4 + t + 1 = 4 * j + (t + 1) by ring,
      pow_add, pow_mul, h2_4, one_pow, one_mul]
  have hh1_r : fibrePullback 5 1 (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) r =
      (((32 / 15 : ℝ) * (1 / 2) ^ t : ℝ) : ℂ) := by
    unfold fibrePullback; rw [hcast, p5_statH1_on_inv t ht]
  have h2_4_25 : ∀ d : ℕ, ((twoUnit 5 2 (by decide) ^ 4) ^ d : (ZMod 25)ˣ).val =
      ((1 + 5 * ((3 * d) % 5) : ℕ) : ZMod 25) := fun d => by
    have hred : (twoUnit 5 2 (by decide) ^ 4) ^ d = (twoUnit 5 2 (by decide) ^ 4) ^ (d % 5) := by
      conv_lhs => rw [show d = 5 * (d / 5) + d % 5 by omega, pow_add, pow_mul,
        show (twoUnit 5 2 (by decide) ^ 4) ^ 5 = 1 by rw [← pow_mul]; exact h2_20, one_pow, one_mul]
    rw [hred, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      show (3 * d) % 5 = (3 * (d % 5)) % 5 by omega]
    have hd5 := Nat.mod_lt d (by decide : 0 < 5)
    change ((2 : ZMod 25) ^ 4) ^ (d % 5) = ((1 + 5 * ((3 * (d % 5)) % 5) : ℕ) : ZMod 25)
    interval_cases (d % 5) <;> decide
  have hec_val : ∀ (j' t' : ℕ), j' < 5 → t' < 4 →
      ecOp 5 1 1 (by decide) (by decide)
        (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2))
        (twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1) * r) =
      if t' = t ∧ j' ≠ j then (Real.sqrt 5 : ℂ) * ((p5H1Val ((3 * (j' + 5 - j)) % 5) : ℝ) : ℂ)
      else 0 := fun j' t' hj' ht' => by
    by_cases hc : t' = t ∧ j' ≠ j
    · rcases hc with ⟨htt, hne⟩; subst htt
      rw [ite_eq_left ⟨rfl, hne⟩]
      set d := j' + 5 - j
      have hx_pos : 1 ≤ (3 * d) % 5 := by omega
      have hx_lt : (3 * d) % 5 < 5 := Nat.mod_lt _ (by decide)
      set x : (ZMod (5 ^ 1))ˣ := ZMod.unitOfCoprime ((3 * d) % 5) (by interval_cases ((3 * d) % 5) <;> decide)
      have hxv : x.val.val = (3 * d) % 5 := ZMod.val_natCast_of_lt (by rw [pow_one]; exact hx_lt)
      have hmul : twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1) * r = (twoUnit 5 2 (by decide) ^ 4) ^ d := by
        refine mul_right_cancel (b := twoUnit 5 2 (by decide) ^ (j * 4 + t' + 1)) ?_
        dsimp [r]; rw [mul_assoc, inv_mul_cancel, mul_one, ← pow_mul, ← pow_add,
          show 4 * d + (j * 4 + t' + 1) = (j' * 4 + t' + 1) + 20 by dsimp [d]; omega]
        exact (by rw [pow_add, h2_20, mul_one] : _ = twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1)).symm
      have hu_eq : twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1) * r =
          ecEmbed 5 1 1 (by decide) (by decide) x := Units.ext <| by
        rw [hmul, h2_4_25 d, ecEmbed_val, hxv]; push_cast; rfl
      rw [hu_eq, ecOp_apply_embed, p5_statH1_on_val, hxv]; push_cast; rfl
    · rw [ite_eq_right hc]
      refine ecOp_eq_zero_of_not_mem (by decide) (by decide) _ fun him => ?_
      rcases Finset.mem_image.mp him with ⟨x, _, hx⟩
      by_cases htt : t' = t
      · have hjj : j' = j := by by_contra hne; exact hc ⟨htt, hne⟩
        subst htt; subst hjj
        have hv : ((ecEmbed 5 1 1 (by decide) (by decide) x : (ZMod 25)ˣ) : ZMod 25) = 1 := by
          rw [hx]; change ((twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1) *
            (twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1))⁻¹ : (ZMod 25)ˣ) : ZMod 25) = 1
          rw [mul_inv_cancel, Units.val_one]
        rw [ecEmbed_val] at hv
        obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((5 : ℤ) * x.val.val) (5 ^ 2)).mp
          (by rw [Int.cast_mul]; push_cast at hv ⊢; linear_combination hv)
        have hlt : x.val.val < 5 := ZMod.val_lt x.val
        have hx0 : x.val.val = 0 := by omega
        have : Nontrivial (ZMod (5 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
        exact not_isUnit_zero (ZMod.val_injective (5 ^ 1) (hx0.trans (ZMod.val_zero (n := 5 ^ 1)).symm) ▸ x.isUnit)
      · have hmod := congrArg (fun u : (ZMod (5 ^ 2))ˣ => unitCastDown 5 1 u) hx
        have h1 : unitCastDown 5 1 (ecEmbed 5 1 1 (by decide) (by decide) x) = 1 := Units.ext <| by
          change ZMod.castHom (pow_dvd_pow 5 (by decide)) (ZMod (5 ^ 1))
            ((1 + (5 : ℤ) * x.val.val : ℤ) : ZMod (5 ^ 2)) = 1
          rw [map_intCast, Int.cast_add, Int.cast_one, Int.cast_mul,
            show ((5 : ℤ) : ZMod (5 ^ 1)) = 0 by decide, zero_mul, add_zero]
        have h2 : unitCastDown 5 1 (twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1) * r) =
            twoUnit 5 1 (by decide) ^ (t' + 1) * (twoUnit 5 1 (by decide) ^ (t + 1))⁻¹ := by
          rw [map_mul, map_pow, hhom, hcast, show j' * 4 + t' + 1 = 4 * j' + (t' + 1) by ring,
            pow_add, pow_mul, h2_4, one_pow, one_mul]
        rw [h1, h2] at hmod
        exact htt (p5_pow_two_inj p5_ord_one ht' ht (eq_of_mul_inv_eq_one hmod.symm))
  have hsum20 : ∑ k ∈ Finset.range 20, (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * ecOp 5 1 1 (by decide) (by decide) (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) (twoUnit 5 2 (by decide) ^ (k + 1) * r) =
      (Real.sqrt 5 : ℂ) * (((1 / 2 : ℝ) ^ t * ∑ j' ∈ Finset.range 5, if j' ≠ j then (1 / 16 : ℝ) ^ j' * p5H1Val ((3 * (j' + 5 - j)) % 5) else 0 : ℝ) : ℂ) := by
    rw [sum_range20_split]
    have hinner : ∀ j' ∈ Finset.range 5,
        ∑ t' ∈ Finset.range 4, (((1 / 2 : ℝ) ^ (j' * 4 + t') : ℝ) : ℂ) * ecOp 5 1 1 (by decide) (by decide) (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) (twoUnit 5 2 (by decide) ^ (j' * 4 + t' + 1) * r) =
        (Real.sqrt 5 : ℂ) * (((1 / 2 : ℝ) ^ t * if j' ≠ j then (1 / 16 : ℝ) ^ j' * p5H1Val ((3 * (j' + 5 - j)) % 5) else 0 : ℝ) : ℂ) := by
      intro j' hj'
      rw [Finset.sum_congr rfl fun t' ht' => by rw [hec_val j' t' (Finset.mem_range.mp hj') (Finset.mem_range.mp ht')],
        Finset.sum_eq_single t (fun t' _ hne => by simp [hne]) (fun h => absurd (Finset.mem_range.mpr ht) h)]
      by_cases hne : j' ≠ j
      · have h16 : (1 / 2 : ℝ) ^ (j' * 4 + t) = (1 / 2 : ℝ) ^ t * (1 / 16 : ℝ) ^ j' := by
          rw [pow_add, mul_comm j' 4, pow_mul]; norm_num; ring
        simp only [true_and, ite_eq_left hne]; rw [h16]; push_cast; ring
      · simp [hne]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hsq5 : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = (5 : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  change kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) r -
    fibrePullback 5 1 (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) r = _
  rw [hh1_r]; unfold kpOp mwOp; rw [hd2]; dsimp only
  rw [hsum20, ← mul_assoc, mul_comm _ (Real.sqrt 5 : ℂ)]
  have hpref : (Real.sqrt 5 : ℂ) * ((Real.sqrt (5 : ℝ) * (1 - 1 / 2) / (1 - (1 / 2) ^ 20) : ℝ) : ℂ) = (((5 * (1 - 1 / 2) / (1 - (1 / 2) ^ 20) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, ← mul_div_assoc, ← mul_assoc, hsq5]; push_cast; rfl
  rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, hpref, ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1
  have hcj : (5 * (1 - 1 / 2) / (1 - (1 / 2) ^ 20)) * (∑ j' ∈ Finset.range 5, if j' ≠ j then (1 / 16 : ℝ) ^ j' * p5H1Val ((3 * (j' + 5 - j)) % 5) else 0) - (32 / 15 : ℝ) = p5G2Coeff j := by
    interval_cases j <;> simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, p5G2Coeff, p5H1Val] <;> norm_num
  linear_combination (1 / 2 : ℝ) ^ t * hcj

/-- **Exact `p = 5, M = 2, w = 1/2` level-0 discrepancy witness (`DE-0643(b)`):**
    direct reuse of public `SB-739` theorem `m2_discrepancy_p5_whalf_c1_exact`. -/
theorem p5_m2_kp_g1_ne_g2_witness :
    let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0
    let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
    let diff : (ZMod (5 ^ 2))ˣ → ℂ := fun z =>
      g2 z - kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 z
    (∃ r : (ZMod (5 ^ 2))ˣ, r.val.val = 13 ∧ diff r = (-(27496 / 13981 : ℝ) : ℂ) ∧
      ‖diff r‖ = 27496 / 13981) ∧
    (∀ r : (ZMod (5 ^ 2))ˣ, ‖diff r‖ ≤ 27496 / 13981) ∧
    haarNormSq diff = 4505 / 13981 ∧
    kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 ≠ g2 := by
  intro g1 g2 diff
  have h := m2_discrepancy_p5_whalf_c1_exact
  have hdiff_eq : diff = fun z =>
      kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (fun _ => 1) z -
        fibrePullback 5 1 (statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)) z :=
    funext h.1
  rcases h.2.1 with ⟨r, hr13, hval, hnorm⟩
  refine ⟨⟨r, hr13, by rwa [hdiff_eq], by rwa [hdiff_eq]⟩,
    fun z => by rw [hdiff_eq]; exact h.2.2.1 z,
    by rw [hdiff_eq]; exact h.2.2.2,
    fun heq => by
      have h0 : diff r = 0 := by change g2 r - kpOp 5 1 1 _ _ _ (1 / 2) g1 r = 0; rw [heq, sub_self]
      rw [hdiff_eq] at h0; rw [h0] at hval
      have : (0 : ℝ) = -(27496 / 13981 : ℝ) := Complex.ofReal_injective hval
      norm_num at this⟩

/-- **Exact `p = 5, M = 4, w = 1/2` seed norms and subspace membership:**
    `g_1 ∈ V_1` with `‖g_1‖² = 23/45` (`4` units) and `g_2 ∈ V_2` with `‖g_2‖² = 12512/11439`
    (`20 = 5 * 4` units via `Finset.range 20` split). -/
theorem p5_m4_whalf_exact_g1_g2_norm2_witness :
    let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0
    let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
    inVM 5 1 g1 ∧ haarNormSq g1 = 23 / 45 ∧
    inVM 5 2 g2 ∧ haarNormSq g2 = 12512 / 11439 := by
  intro g1 g2
  have hd1 := p5_ord_one; have hd2 := p5_ord_two
  have htot1 : (5 ^ 1).totient = 4 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1)]; norm_num
  have htot2 : (5 ^ 2).totient = 20 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 2)]; norm_num
  have hg1_val : ∀ t < 4, g1 ((twoUnit 5 1 (by decide) ^ (t + 1))⁻¹) =
      (((32 / 15 : ℝ) * (1 / 2) ^ t - 1 : ℝ) : ℂ) := fun t ht => by
    change statH1 5 1 (by decide) (by decide) (by decide) (1 / 2) _ - 1 = _
    rw [p5_statH1_on_inv t ht]; push_cast; rfl
  have hg1_vm : inVM 5 1 g1 := by
    simp only [inVM, show ¬ (2 ≤ 1) by omega, ↓reduceDIte]
    rw [p5_sum_units_eq_range hd1 htot1,
      Finset.sum_congr rfl fun t ht => hg1_val t (Finset.mem_range.mp ht), ← Complex.ofReal_sum]
    have h0 : ∑ t ∈ Finset.range 4, ((32 / 15 : ℝ) * (1 / 2) ^ t - 1) = 0 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    rw [h0, Complex.ofReal_zero]
  have hg1_norm : haarNormSq g1 = 23 / 45 := by
    unfold haarNormSq
    rw [p5_sum_units_eq_range hd1 htot1,
      Finset.sum_congr rfl fun t ht => by
        rw [hg1_val t (Finset.mem_range.mp ht), Complex.norm_real, Real.norm_eq_abs, sq_abs],
      htot1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hg2_vm : inVM 5 2 g2 := by
    let rOf1 : ℕ → (ZMod (5 ^ 1))ˣ := fun t => (twoUnit 5 1 (by decide) ^ (t + 1))⁻¹
    let rOf2 : ℕ → (ZMod (5 ^ 2))ˣ := fun n => (twoUnit 5 2 (by decide) ^ (n + 1))⁻¹
    have hhom : unitCastDown 5 1 (twoUnit 5 2 (by decide)) = twoUnit 5 1 (by decide) :=
      Units.ext (map_ofNat (ZMod.castHom (pow_dvd_pow 5 (by decide)) (ZMod (5 ^ 1))) 2)
    have h2_4 : twoUnit 5 1 (by decide) ^ 4 = 1 := Units.ext (by decide : (2 : ZMod (5 ^ 1)) ^ 4 = 1)
    simp only [inVM, show 2 ≤ 2 by omega, ↓reduceDIte]
    intro y₀
    have hsurj1 : ∃ t < 4, y₀ = rOf1 t := by
      have hc : (Finset.univ.image (fun i : Fin 4 => rOf1 i.val)).card = 4 := by
        rw [Finset.card_image_of_injective _ fun i j heq => Fin.ext (p5_pow_two_inj hd1 i.isLt j.isLt (inv_injective heq)), Finset.card_univ, Fintype.card_fin]
      rcases Finset.mem_image.mp (Finset.eq_univ_of_card _ (by rw [hc, ZMod.card_units_eq_totient, htot1]) ▸ Finset.mem_univ y₀) with ⟨i, _, hi⟩
      exact ⟨i.val, i.isLt, hi.symm⟩
    obtain ⟨t, ht, rfl⟩ := hsurj1
    rw [Finset.sum_filter, p5_sum_units_eq_range hd2 htot2, sum_range20_split]
    have hrow : ∀ j ∈ Finset.range 5,
        ∑ t' ∈ Finset.range 4, (if (ZMod.cast (rOf2 (j * 4 + t') : ZMod (5 ^ 2)) : ZMod (5 ^ 1)) = (rOf1 t : ZMod (5 ^ 1)) then g2 (rOf2 (j * 4 + t')) else 0) =
        ((p5G2Coeff j * (1 / 2 : ℝ) ^ t : ℝ) : ℂ) := fun j hj => by
      have hcond : ∀ t' < 4, ((ZMod.cast (rOf2 (j * 4 + t') : ZMod (5 ^ 2)) : ZMod (5 ^ 1)) = (rOf1 t : ZMod (5 ^ 1))) ↔ t' = t := fun t' ht' => by
        have hcz : unitCastDown 5 1 (rOf2 (j * 4 + t')) = rOf1 t' := by
          dsimp [rOf2, rOf1]; rw [map_inv, map_pow, hhom, show j * 4 + t' + 1 = 4 * j + (t' + 1) by ring, pow_add, pow_mul, h2_4, one_pow, one_mul]
        have hci : ((ZMod.cast (rOf2 (j * 4 + t') : ZMod (5 ^ 2)) : ZMod (5 ^ 1)) = (rOf1 t : ZMod (5 ^ 1))) ↔ unitCastDown 5 1 (rOf2 (j * 4 + t')) = rOf1 t := by
          rw [Units.ext_iff]; change _ ↔ ZMod.castHom (pow_dvd_pow 5 (by decide)) (ZMod (5 ^ 1)) _ = _; rw [ZMod.castHom_apply]
        rw [hci, hcz]; exact ⟨fun h => p5_pow_two_inj hd1 ht' ht (inv_injective h), fun h => h ▸ rfl⟩
      rw [Finset.sum_congr rfl fun t' ht' => by rw [ite_congr (propext (hcond t' (Finset.mem_range.mp ht'))) (fun _ => rfl) (fun _ => rfl)],
        Finset.sum_ite_eq' _ t, ite_eq_left (Finset.mem_range.mpr ht)]
      exact p5_g2_closed_form j t (Finset.mem_range.mp hj) ht
    rw [Finset.sum_congr rfl hrow, ← Complex.ofReal_sum, ← Finset.sum_mul]
    have hc0 : ∑ j ∈ Finset.range 5, p5G2Coeff j = 0 := by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, p5G2Coeff]; norm_num
    rw [hc0, zero_mul, Complex.ofReal_zero]
  have hg2_norm : haarNormSq g2 = 12512 / 11439 := by
    unfold haarNormSq
    rw [p5_sum_units_eq_range hd2 htot2, sum_range20_split, htot2]
    have hsplit : ∑ j ∈ Finset.range 5, ∑ t ∈ Finset.range 4,
          ‖g2 ((twoUnit 5 2 (by decide) ^ (j * 4 + t + 1))⁻¹)‖ ^ 2 =
        (∑ j ∈ Finset.range 5, (p5G2Coeff j) ^ 2) * ∑ t ∈ Finset.range 4, ((1 / 2 : ℝ) ^ t) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by
        dsimp [g2]; rw [p5_g2_closed_form j t (Finset.mem_range.mp hj) (Finset.mem_range.mp ht),
          Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [hsplit]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, p5G2Coeff]; norm_num
  exact ⟨hg1_vm, hg1_norm, hg2_vm, hg2_norm⟩

/-- **Exact `p = 5, M = 4, w = 1/2, r = 1` pullback witnesses (zero 500-unit kernel evaluation):**
    `g_3 = K_5 g_2`, `g_4 = K_5^2 g_2`, `⟨g_4, T_4 g_4⟩ = ⟨g_2, Q_{4,1}^{(2)} g_2⟩`, and
    `⟨K_5^3 g_1, T_4 K_5^3 g_1⟩ = ⟨g_1, Q_{4,1}^{(3)} g_1⟩`. -/
theorem p5_m4_whalf_exact_q2_q3_pullback_witnesses :
    let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0
    let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
    let g3 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 2
    let g4 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 3
    let k3g1 := kpIterOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 0 3 g1
    g3 = kpOp 5 1 2 (by decide) (by decide) (by decide) (1 / 2) g2 ∧
    g4 = kpIterOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 1 2 g2 ∧
    haarInner g4 (shiftedTildeOp 5 1 4 (1 * ordTwoModPow 5 1 (by decide)) g4) =
      haarInner g2 (qLagPullbackOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 1 2 1 g2) ∧
    haarInner k3g1 (shiftedTildeOp 5 1 4 (1 * ordTwoModPow 5 1 (by decide)) k3g1) =
      haarInner g1 (qLagPullbackOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 0 3 1 g1) := by
  intro g1 g2 g3 g4 k3g1
  have hg_vm := p5_m4_whalf_exact_g1_g2_norm2_witness
  have hg3 : g3 = kpOp 5 1 2 (by decide) (by decide) (by decide) (1 / 2) g2 :=
    statH_primShell_eq_kpIter_of_ge_two (p := 5) (c := 1) (w := 1 / 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) 0 1
  have hg4 : g4 = kpIterOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 1 2 g2 :=
    statH_primShell_eq_kpIter_of_ge_two (p := 5) (c := 1) (w := 1 / 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) 0 2
  have hq2 := haarInner_kpIter_shift_eq_qLagPullback (p := 5) (c := 1) (w := 1 / 2)
    (by decide) (by decide) (by decide) 1 2 1 hg_vm.2.2.1
  have hq3 := haarInner_kpIter_shift_eq_qLagPullback (p := 5) (c := 1) (w := 1 / 2)
    (by decide) (by decide) (by decide) 0 3 1 hg_vm.1
  exact ⟨hg3, hg4, by rw [hg4]; exact hq2, hq3⟩

/-! ## 3. Multi-Lag Tail Budget Formula and `DE-0647(b)` `p = 7, 23` Framing -/

/-- Combined multi-lag tail budget `∑_{r=1}^{rMin} η_r + trivTailBound rMin d₁ dCod w`. -/
def multiLagTailBudget (rMin d₁ dCod : ℕ) (w : ℝ) (etaR : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.Icc 1 rMin, etaR r) + trivTailBound rMin d₁ dCod w

/-- **Multi-lag tail budget framing (`DE-0647(b)`):**
    universal slack rearrangement, direct linkage with `SB-740` `r_min_mu` brackets for `p = 7`
    (`r_min_mu = 4`) and `p = 23` (`r_min_mu = 3`), and the 5/5 Wave 80 exceedance ratios
    (`p = 7, M ∈ {4, 5, 6, 7}` and `p = 23, M = 4`). -/
theorem de0647b_multilag_tail_budget_formula_and_p7_p23_framing :
    (∀ (p rMin d₁ dCod : ℕ) (w : ℝ) (etaR : ℕ → ℝ),
      multiLagTailBudget rMin d₁ dCod w etaR < muMargin p w ↔
        ∑ r ∈ Finset.Icc 1 rMin, etaR r < muMargin p w - trivTailBound rMin d₁ dCod w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((76 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((74 : ℝ) / 200)) →
      0 < muMargin 7 w - trivTailBound 4 (orderOf (2 : ZMod 7)) (orderOf (2 : ZMod (7 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((79 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) →
      0 < muMargin 23 w - trivTailBound 3 (orderOf (2 : ZMod 23)) (orderOf (2 : ZMod (23 ^ 3))) w) ∧
    (let mu7 : ℝ := 1097648089262264 / 10000000000000000
     let mu23 : ℝ := 6098176573552943 / 10000000000000000
     (mu7 < 33851868247065319 / 100000000000000000 ∧
      mu7 < 42818124373242063 / 100000000000000000) ∧
     (mu7 < 47586852815132860 / 100000000000000000 ∧
      mu7 < 56636904961759167 / 100000000000000000) ∧
     (mu7 < 59822216319684849 / 100000000000000000 ∧
      mu7 < 68326165652244497 / 100000000000000000) ∧
     (mu7 < 69537462167740110 / 100000000000000000 ∧
      mu7 < 77357937017623339 / 100000000000000000) ∧
     (mu23 < 62349417856602549 / 100000000000000000 ∧
      mu23 < 68361217266709079 / 100000000000000000)) :=
  ⟨fun _ _ _ _ _ _ => by unfold multiLagTailBudget; constructor <;> intro h <;> linarith,
    fun w hwl hwh => sub_pos.mpr (r_min_mu_triv4_lt_mu_p7 w hwl hwh),
    fun w hwl hwh => sub_pos.mpr (r_min_mu_triv3_lt_mu_p23 w hwl hwh),
    by norm_num⟩

end

end CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase

/- APAF Bioinformatics | PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.lean | Approved | 2026-12-29 -/
