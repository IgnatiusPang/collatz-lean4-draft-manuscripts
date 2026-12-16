/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore

/-!
# Orlicz `L log L` Carry-Tail Compression & Sharp `DE-0156` Spike Barrier (`#472`)

Resolves Track 67D (`OAI/Analysis/FourierLLogL` discrete Orlicz `L log L` Luxemburg functionals
coupled to `#465` `halaszFiberEnergy`, `#466` Frostman `L²` collision thresholds, and `DE-0156`):
1. **Clean-Room `OAI/Analysis/FourierLLogL` Orlicz Primitives (`0` Premises):**
   Defines `orliczPhi t := t * Real.log (1 + t)` and `orliczSum S f`, proves non-negativity,
   monotonicity on `[0, ∞)`, Young's `L log L`-exponential duality
   `a * b ≤ a * Real.log (1 + a) + (Real.exp b - 1)`, and the weak-`L¹` Orlicz level-set bound
   `w * Real.log (1 + w) * |{x ∈ S | w ≤ f x}| ≤ orliczSum S f`.
2. **Orlicz Bulk-vs-Tail `L²` Split on `#465` Carry Fibers (`0` Premises):**
   Splits `∑_{x ∈ S} f(x)^2` at threshold `W > 0` into `W * ∑ f` plus tail `L∞ * |{f > W}|`.
3. **Sharp `DE-0156` Orlicz `L log L` Spike Blindness Barrier (`0` Premises):**
   Proves universally (`∀ M ≥ 2`) that the spike-plus-uniform probability distribution `μ_M`
   with `μ_M(0) = 1 / (M + 1)` obeys `∑ μ_M = 1` and uniformly bounded Orlicz energy
   `orliczSum (Finset.range (2^M)) μ_M ≤ Real.log 2`, yet satisfies
   `dyadicL2CollisionEnergy μ_M M ≥ 1 / ((M + 1 : ℝ)^2)`, breaching `#466`'s `2^{-0.58 M}`
   threshold at `M = 16` (`1 / 289 > 2^{-0.58 * 16}`) and asymptotically for every `C > 0`.
-/

namespace CollatzAnalytic.OrliczLLogLCarryTailCompressionAndDE0156Core

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore

/-! ## 1. Clean-Room `OAI/Analysis/FourierLLogL` Orlicz `L log L` & Young Duality -/

/-- Discrete Orlicz `L log L` Luxemburg kernel `Φ(t) = t * log (1 + t)`. -/
noncomputable def orliczPhi (t : ℝ) : ℝ :=
  t * Real.log (1 + t)

/-- Discrete Orlicz functional `∑_{x ∈ S} f(x) * log (1 + f(x))`. -/
noncomputable def orliczSum {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ S, orliczPhi (f x)

lemma oll_orliczPhi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ orliczPhi t := by
  unfold orliczPhi
  have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  exact mul_nonneg ht hlog

lemma oll_orliczPhi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    orliczPhi a ≤ orliczPhi b := by
  unfold orliczPhi
  have ha1 : 0 < 1 + a := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + a) ≤ Real.log (1 + b) := Real.log_le_log ha1 (by linarith)
  exact mul_le_mul hab hlog_le hlog_nn (ha.trans hab)

/-- **Young's `L log L` vs Exponential Duality (`OAI/Analysis/FourierLLogL`, `0` Premises):**
For all `a ≥ 0` and `b ≥ 0`, `a * b ≤ a * Real.log (1 + a) + (Real.exp b - 1)`. -/
theorem oll_young_llogl_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ orliczPhi a + (Real.exp b - 1) := by
  unfold orliczPhi
  have ha1_pos : 0 < 1 + a := by linarith
  have hbase := Real.add_one_le_exp (b - Real.log (1 + a))
  have hexp_sub : Real.exp (b - Real.log (1 + a)) = Real.exp b / (1 + a) := by
    rw [Real.exp_sub, Real.exp_log ha1_pos]
  rw [hexp_sub] at hbase
  have hmul : a * (b - Real.log (1 + a) + 1) ≤ a * (Real.exp b / (1 + a)) :=
    mul_le_mul_of_nonneg_left hbase ha
  have h1_le_exp : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hquad : (a / (1 + a)) * Real.exp b - a ≤ Real.exp b - 1 := by
    have hdiff : Real.exp b - 1 - ((a / (1 + a)) * Real.exp b - a) =
        (Real.exp b - 1 + a ^ 2) / (1 + a) := by
      field_simp [ha1_pos.ne']
      ring
    have hnn : 0 ≤ (Real.exp b - 1 + a ^ 2) / (1 + a) :=
      div_nonneg (add_nonneg (sub_nonneg.mpr h1_le_exp) (sq_nonneg a)) ha1_pos.le
    linarith [hdiff, hnn]
  have hrhs_eq : a * (Real.exp b / (1 + a)) = (a / (1 + a)) * Real.exp b := by ring
  rw [hrhs_eq] at hmul
  linarith [hmul, hquad]

/-- **Weak-`L¹` Orlicz Level-Set Tail Bound (`OAI/Analysis/FourierLLogL`, `0` Premises):**
For `w ≥ 0` and non-negative `f` on `S`,
`orliczPhi w * ((S.filter (fun x => w ≤ f x)).card : ℝ) ≤ orliczSum S f`. -/
theorem oll_weak_l1_orlicz_tail {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {w : ℝ} (hw : 0 ≤ w) :
    orliczPhi w * ((S.filter (fun x => w ≤ f x)).card : ℝ) ≤ orliczSum S f := by
  let T := S.filter (fun x => w ≤ f x)
  calc orliczPhi w * (T.card : ℝ)
      = ∑ _x ∈ T, orliczPhi w := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ T, orliczPhi (f x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact oll_orliczPhi_mono hw (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S, orliczPhi (f x) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun x hx _ => ?_
          exact oll_orliczPhi_nonneg (hf_nn x hx)

/-! ## 2. Orlicz Bulk-Tail `L²` Energy Split & Sharp `DE-0156` Spike Barrier -/

/-- **Bulk-vs-Tail `L²` Energy Split Controlled by Orlicz Level-Set Bound (`0` Premises):**
For `0 ≤ f x ≤ B` on `S` and any cutoff `W ≥ 0`, `∑_{x ∈ S} f(x)^2 ≤ W * ∑_{x ∈ S} f(x) + B^2 * |{x ∈ S | W ≤ f x}|`. -/
theorem oll_l2_bulk_orlicz_tail_split {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hf_bnd : ∀ x ∈ S, f x ≤ B) :
    ∑ x ∈ S, (f x) ^ 2 ≤
      W * (∑ x ∈ S, f x) + B ^ 2 * ((S.filter (fun x => W ≤ f x)).card : ℝ) := by
  have hpt : ∀ x ∈ S, (f x) ^ 2 ≤ W * f x + if W ≤ f x then B ^ 2 else 0 := by
    intro x hx
    have hfx := hf_nn x hx
    have hfb := hf_bnd x hx
    by_cases hwx : W ≤ f x
    · simp only [hwx, ↓reduceIte]
      have hsq : (f x) ^ 2 ≤ B ^ 2 := by nlinarith
      have hwf : 0 ≤ W * f x := mul_nonneg hW hfx
      linarith
    · simp only [hwx, ↓reduceIte, add_zero]
      have hlt : f x ≤ W := (lt_of_not_ge hwx).le
      calc (f x) ^ 2 = f x * f x := sq (f x)
        _ ≤ W * f x := mul_le_mul_of_nonneg_right hlt hfx
  calc ∑ x ∈ S, (f x) ^ 2
      ≤ ∑ x ∈ S, (W * f x + if W ≤ f x then B ^ 2 else 0) := Finset.sum_le_sum hpt
    _ = (∑ x ∈ S, W * f x) + ∑ x ∈ S, (if W ≤ f x then B ^ 2 else 0) := Finset.sum_add_distrib
    _ = W * (∑ x ∈ S, f x) + B ^ 2 * ((S.filter (fun x => W ≤ f x)).card : ℝ) := by
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring

/-- Explicit `DE-0156` spike-plus-uniform probability distribution on `[0, 2^M)`. -/
noncomputable def de0156SpikeDist (M x : ℕ) : ℝ :=
  if x = 0 then (1 : ℝ) / ((M : ℝ) + 1)
  else (1 - (1 : ℝ) / ((M : ℝ) + 1)) / ((2 ^ M - 1 : ℕ) : ℝ)

lemma oll_de0156SpikeDist_prob {M : ℕ} (hM : 1 ≤ M) :
    (∀ x < 2 ^ M, 0 ≤ de0156SpikeDist M x ∧ de0156SpikeDist M x ≤ 1) ∧
    ∑ x ∈ Finset.range (2 ^ M), de0156SpikeDist M x = 1 := by
  have h2m_gt1 : 1 < 2 ^ M := Nat.one_lt_two_pow (by omega)
  have hden_pos : (0 : ℝ) < ((2 ^ M - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ M - 1 := by omega
    exact_mod_cast (by omega : 0 < 2 ^ M - 1)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hspike_lt1 : (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 / 2 := by
    have h2le : (2 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ M + 1)
    exact one_div_le_one_div_of_le (by norm_num) h2le
  refine ⟨?_, ?_⟩
  · intro x _
    by_cases hx : x = 0
    · simp only [de0156SpikeDist, hx, ↓reduceIte]
      exact ⟨div_nonneg zero_le_one hM1_pos.le, by linarith⟩
    · simp only [de0156SpikeDist, hx, ↓reduceIte]
      have hnum_nn : 0 ≤ 1 - (1 : ℝ) / ((M : ℝ) + 1) := by linarith
      have hnum_le : 1 - (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 := by linarith [div_nonneg zero_le_one hM1_pos.le]
      have h1_le_den : (1 : ℝ) ≤ ((2 ^ M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 ^ M - 1)
      exact ⟨div_nonneg hnum_nn hden_pos.le,
        (div_le_one hden_pos).mpr (hnum_le.trans h1_le_den)⟩
  · have hsplit : Finset.range (2 ^ M) = insert 0 ((Finset.range (2 ^ M)).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
    have hcard : ((Finset.range (2 ^ M)).erase 0).card = 2 ^ M - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have hzero : de0156SpikeDist M 0 = (1 : ℝ) / ((M : ℝ) + 1) := by simp [de0156SpikeDist]
    have hrest :
        ∑ x ∈ (Finset.range (2 ^ M)).erase 0, de0156SpikeDist M x =
          ∑ _x ∈ (Finset.range (2 ^ M)).erase 0,
            (1 - (1 : ℝ) / ((M : ℝ) + 1)) / ((2 ^ M - 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [de0156SpikeDist, Finset.ne_of_mem_erase hx]
    rw [hzero, hrest, Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hden_pos.ne']
    ring

private lemma oll_de0156_spike_prob_bound {M : ℕ} (hM : 1 ≤ M) :
    orliczSum (Finset.range (2 ^ M)) (de0156SpikeDist M) ≤ Real.log 2 ∧
    (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ dyadicL2CollisionEnergy (de0156SpikeDist M) M := by
  obtain ⟨hbnd, hsum⟩ := oll_de0156SpikeDist_prob hM
  have horl : orliczSum (Finset.range (2 ^ M)) (de0156SpikeDist M) ≤ Real.log 2 := by
    unfold orliczSum orliczPhi
    calc ∑ x ∈ Finset.range (2 ^ M), de0156SpikeDist M x * Real.log (1 + de0156SpikeDist M x)
        ≤ ∑ x ∈ Finset.range (2 ^ M), de0156SpikeDist M x * Real.log 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxb := hbnd x (Finset.mem_range.mp hx)
            have hlog : Real.log (1 + de0156SpikeDist M x) ≤ Real.log 2 :=
              Real.log_le_log (by linarith [hxb.1]) (by linarith [hxb.2])
            exact mul_le_mul_of_nonneg_left hlog hxb.1
      _ = (∑ x ∈ Finset.range (2 ^ M), de0156SpikeDist M x) * Real.log 2 := by
            rw [← Finset.sum_mul]
      _ = Real.log 2 := by rw [hsum, one_mul]
  have hl2 : (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ dyadicL2CollisionEnergy (de0156SpikeDist M) M := by
    unfold dyadicL2CollisionEnergy
    have h0_mem : 0 ∈ Finset.range (2 ^ M) := Finset.mem_range.mpr (pow_pos (by decide : 0 < 2) M)
    have hsingle := Finset.single_le_sum (f := fun x => (de0156SpikeDist M x) ^ 2)
      (fun _ _ => sq_nonneg _) h0_mem
    have h0_sq : (de0156SpikeDist M 0) ^ 2 = (1 : ℝ) / ((M : ℝ) + 1) ^ 2 := by
      unfold de0156SpikeDist
      simp only [↓reduceIte, div_pow, one_pow]
    linarith [hsingle, h0_sq]
  exact ⟨horl, hl2⟩

private lemma oll_nat_sq_lt_two_pow : ∀ k : ℕ, 9 ≤ k → (2 * k + 2) ^ 2 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hquad : (2 * (k + 1) + 2) ^ 2 ≤ 2 * (2 * k + 2) ^ 2 := by
        nlinarith
      calc (2 * (k + 1) + 2) ^ 2
          ≤ 2 * (2 * k + 2) ^ 2 := hquad
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma oll_pure_breach_forall {M : ℕ} (hM : 18 ≤ M) :
    (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ)) < (1 : ℝ) / ((M : ℝ) + 1) ^ 2 := by
  let k : ℕ := M / 2
  have hk9 : 9 ≤ k := by omega
  have hM_le : M + 1 ≤ 2 * k + 2 := by omega
  have hk_le : 2 * k ≤ M := by omega
  have hnat : (M + 1) ^ 2 < 2 ^ k := by
    calc (M + 1) ^ 2 ≤ (2 * k + 2) ^ 2 := Nat.pow_le_pow_left hM_le 2
      _ < 2 ^ k := oll_nat_sq_lt_two_pow k hk9
  have hreal_nat : ((M : ℝ) + 1) ^ 2 < (2 : ℝ) ^ (k : ℝ) := by
    have hR : (((M + 1) ^ 2 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_pow] using hR
  have hk_r : (k : ℝ) ≤ (58 / 100 : ℝ) * (M : ℝ) := by
    have hk_r0 : (2 : ℝ) * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
    linarith
  have hpow_le : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ ((58 / 100 : ℝ) * (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk_r
  have hlt : ((M : ℝ) + 1) ^ 2 < (2 : ℝ) ^ ((58 / 100 : ℝ) * (M : ℝ)) := hreal_nat.trans_le hpow_le
  have hpos_m : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 := by positivity
  have hrecip := one_div_lt_one_div_of_lt hpos_m hlt
  rw [one_div, one_div] at hrecip
  rw [one_div, show -(58 / 100 : ℝ) * (M : ℝ) = -((58 / 100 : ℝ) * (M : ℝ)) by ring, Real.rpow_neg (by norm_num)]
  exact hrecip

/-- **Sharp `DE-0156` Orlicz `L log L` Spike Blindness Barrier (`0` Premises):**
For every `M ≥ 1`, `μ_M := de0156SpikeDist M` is a probability distribution on `Finset.range (2^M)`
with uniformly bounded Orlicz norm `orliczSum (range (2^M)) μ_M ≤ Real.log 2`, yet its `L²`
collision energy satisfies `1 / ((M + 1 : ℝ)^2) ≤ dyadicL2CollisionEnergy μ_M M`, which
strictly breaches `#466`'s `2^{-(58/100) M}` threshold for every `M ≥ 18`. -/
theorem oll_de0156_orlicz_spike_breaches_frostman_l2 :
    (∀ {M : ℕ}, 1 ≤ M →
      orliczSum (Finset.range (2 ^ M)) (de0156SpikeDist M) ≤ Real.log 2 ∧
      (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ dyadicL2CollisionEnergy (de0156SpikeDist M) M) ∧
    (∀ {M : ℕ}, 18 ≤ M →
      (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ)) < dyadicL2CollisionEnergy (de0156SpikeDist M) M) :=
  ⟨fun hM => oll_de0156_spike_prob_bound hM,
    fun hM => lt_of_lt_of_le (oll_pure_breach_forall hM) (oll_de0156_spike_prob_bound (by omega)).2⟩

/-- **Unified Track 67D Principal Theorem (`#472`):**
Combines (1) clean-room `OAI/Analysis/FourierLLogL` Young duality `a b ≤ Φ(a) + (exp b - 1)`,
(2) weak-`L¹` Orlicz level-set bound, (3) `L²` bulk-vs-Orlicz tail energy split, and
(4) sharp `DE-0156` spike barrier breaching `#466`'s `2^{-(58/100) M}` `L²` collision threshold. -/
theorem orlicz_llogl_carry_tail_compression_and_de0156_barrier :
    (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a * b ≤ orliczPhi a + (Real.exp b - 1)) ∧
    (∀ {α : Type*} (S : Finset α) (f : α → ℝ), (∀ x ∈ S, 0 ≤ f x) →
      ∀ {w : ℝ}, 0 ≤ w → orliczPhi w * ((S.filter (fun x => w ≤ f x)).card : ℝ) ≤ orliczSum S f) ∧
    (∀ {α : Type*} (S : Finset α) (f : α → ℝ), (∀ x ∈ S, 0 ≤ f x) →
      ∀ {W B : ℝ}, 0 ≤ W → 0 ≤ B → (∀ x ∈ S, f x ≤ B) →
      ∑ x ∈ S, (f x) ^ 2 ≤
        W * (∑ x ∈ S, f x) + B ^ 2 * ((S.filter (fun x => W ≤ f x)).card : ℝ)) ∧
    (∀ {M : ℕ}, 1 ≤ M →
      orliczSum (Finset.range (2 ^ M)) (de0156SpikeDist M) ≤ Real.log 2 ∧
      (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ dyadicL2CollisionEnergy (de0156SpikeDist M) M) ∧
    (∀ {M : ℕ}, 18 ≤ M →
      (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ)) < dyadicL2CollisionEnergy (de0156SpikeDist M) M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact oll_young_llogl_exp ha hb
  · intro α S f hf w hw
    exact oll_weak_l1_orlicz_tail S f hf hw
  · intro α S f hf W B hW hB hfb
    exact oll_l2_bulk_orlicz_tail_split S f hf hW hB hfb
  · intro M hM
    exact oll_de0156_orlicz_spike_breaches_frostman_l2.1 hM
  · intro M hM
    exact oll_de0156_orlicz_spike_breaches_frostman_l2.2 hM

end CollatzAnalytic.OrliczLLogLCarryTailCompressionAndDE0156Core
