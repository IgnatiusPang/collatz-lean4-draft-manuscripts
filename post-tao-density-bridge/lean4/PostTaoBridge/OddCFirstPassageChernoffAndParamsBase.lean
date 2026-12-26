/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.TwistedRealGeomChernoff
import PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore

/-!
# Odd-`c` First-Passage Cylinder Chernoff & Stabilisation Parameters (`1A-ii` Phase 2 / `#251`)

Ports `FirstPassageCylinderChernoff.lean` and the Chernoff/parameter core of
`FirstPassageStabParams.lean` into `PostTaoBridge` for arbitrary odd `c ≥ 1`, reusing
`TwoThreeAdicResonanceDecoupling`, `TwistedPrefixGoodInjectivity`, `TwistedSection6StepDecay`,
`OddCHalvingTupleTransferBase`, and `OddCLogAveragingOddShellsAndBijectionCore`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageChernoffAndParamsBase

open scoped BigOperators
open Filter
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore

noncomputable section

/-! ## 1. Odd-`c` Syracuse Tuple & Valuation-Cylinder Helpers -/

theorem two_pow_dvd_iff_le_v2 {n d : ℕ} (hn : 0 < n) : 2 ^ d ∣ n ↔ d ≤ v2 n := by
  constructor
  · rintro ⟨q, hq⟩
    have hq0 : 0 < q := by by_contra h; rw [show q = 0 by omega, mul_zero] at hq; omega
    rw [hq]
    have hmul : ∀ k m : ℕ, 0 < m → v2 (2 ^ k * m) = k + v2 m := by
      intro k; induction k with
      | zero => intro m _; simp
      | succ k ih =>
        intro m hm; rw [pow_succ', mul_assoc, v2_two_mul (by positivity), ih m hm]; omega
    rw [hmul d q hq0]; omega
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) (two_pow_v2_dvd hn)

theorem syracuseTupleC_eq_syracIterScaledNat_reverse (l : List ℕ) :
    syracuseTupleC l = syracIterScaledNat l.sum l.reverse := by
  induction l with
  | nil => simp [syracuseTupleC, syracIterScaledNat]
  | cons a rest ih =>
    have hrev : rest.sum = rest.reverse.sum := (List.sum_reverse rest).symm
    rw [syracuseTupleC, List.sum_cons, List.reverse_cons,
      show a + rest.sum = rest.reverse.sum + a by omega, syracIterScaledNat_snoc,
      ← hrev, ← ih]
    simp only [List.length_reverse]
    ring

theorem syracuseTupleCC_eq_mul_syracIterScaledNat_reverse (c : ℕ) (l : List ℕ) :
    syracuseTupleCC c l = c * syracIterScaledNat l.sum l.reverse := by
  rw [syracuseTupleCC, syracuseTupleC_eq_syracIterScaledNat_reverse]

theorem syrHalvingTupleC_add (c a b n : ℕ) :
    syrHalvingTupleC c (a + b) n =
      syrHalvingTupleC c a n ++ syrHalvingTupleC c b ((syrOddStepC c)^[a] n) := by
  induction a generalizing n with
  | zero => simp [syrHalvingTupleC]
  | succ a ih =>
    rw [Nat.succ_add, syrHalvingTupleC, syrHalvingTupleC, List.cons_append,
      Function.iterate_succ_apply, ih (syrOddStepC c n)]

theorem syrHalvingTupleC_take (c i k n : ℕ) (hik : i ≤ k) :
    (syrHalvingTupleC c k n).take i = syrHalvingTupleC c i n := by
  induction i generalizing k n with
  | zero => simp [syrHalvingTupleC]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k => simp [syrHalvingTupleC, ih k (syrOddStepC c n) (Nat.le_of_succ_le_succ hik)]

theorem syrHalvingTupleC_snoc (c i n : ℕ) :
    syrHalvingTupleC c (i + 1) n =
      syrHalvingTupleC c i n ++ [v2 (3 * (syrOddStepC c)^[i] n + c)] := by
  rw [syrHalvingTupleC_add c i 1 n]; simp [syrHalvingTupleC]

/-- Odd-`c` iterated parity preservation. -/
theorem syrOddStepC_iter_odd {c x k : ℕ} (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    ((syrOddStepC c)^[k] x) % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hodd
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (syrOddStepC_pos hx) (syrOddStepC_odd hx)

theorem exists_unique_syracuse_cylinder_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    ∃ r₀ : ℕ, (r₀ < 2 ^ (l.sum + 1) ∧ r₀ % 2 = 1 ∧ syrHalvingTupleC c l.length r₀ = l) ∧
      ∀ r : ℕ, (r < 2 ^ (l.sum + 1) ∧ r % 2 = 1 ∧ syrHalvingTupleC c l.length r = l) → r = r₀ := by
  let m := l.length; let S := l.sum; let Q := 2 ^ (S + 1)
  have hQ_pos : 0 < Q := Nat.pow_pos (by decide)
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have hcop : Nat.Coprime (3 ^ m) Q := Nat.Coprime.pow _ _ (by decide)
  let t : ZMod Q := ((2 ^ S : ℕ) : ZMod Q) - ((syracuseTupleCC c l : ℕ) : ZMod Q)
  let inv3 : ZMod Q := ((3 ^ m : ℕ) : ZMod Q)⁻¹
  have hinv_mul : ((3 ^ m : ℕ) : ZMod Q) * inv3 = 1 :=
    ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime (3 ^ m) hcop).isUnit
  let r₀ : ℕ := (inv3 * t).val
  have hr₀_lt : r₀ < Q := ZMod.val_lt _
  have hcongr_r₀ : ((3 ^ m * r₀ + syracuseTupleCC c l : ℕ) : ZMod Q) = ((2 ^ S : ℕ) : ZMod Q) := by
    rw [Nat.cast_add, Nat.cast_mul, show (r₀ : ZMod Q) = inv3 * t from ZMod.natCast_zmod_val _,
      ← mul_assoc, hinv_mul, one_mul]
    simp [t]
  have hr₀_odd : r₀ % 2 = 1 := by
    cases l with
    | nil =>
      have hlt : r₀ < 2 := by simpa [Q, S] using hr₀_lt
      have hmod2 := (ZMod.natCast_eq_natCast_iff _ _ Q).mp hcongr_r₀
      simp only [m, S, Q, List.length_nil, List.sum_nil, pow_zero, syracuseTupleCC, syracuseTupleC,
        mul_zero, add_zero, one_mul, Nat.ModEq] at hmod2; omega
    | cons a rest =>
      have hS_pos : 1 ≤ S := by have := hl a (by simp); change 1 ≤ (a :: rest).sum; simp; omega
      have hmod2 : (3 ^ m * r₀ + syracuseTupleCC c (a :: rest)) % 2 = 2 ^ S % 2 :=
        Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega : S + 1 ≠ 0))
          ((ZMod.natCast_eq_natCast_iff _ _ Q).mp hcongr_r₀)
      have h2S0 : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      have hC_odd : syracuseTupleCC c (a :: rest) % 2 = 1 := by
        rw [syracuseTupleCC, Nat.mul_mod, hc_odd, one_mul, Nat.mod_mod]
        exact syracuseTupleC_odd_of_ne_nil (by simp) hl
      have h3_odd : 3 ^ m % 2 = 1 := by
        induction m with | zero => decide | succ k ih => rw [pow_succ]; omega
      rw [Nat.add_mod, Nat.mul_mod, h3_odd, one_mul, Nat.mod_mod, hC_odd, h2S0] at hmod2; omega
  have hr₀_pos : 1 ≤ r₀ := by omega
  have hr₀_tup : syrHalvingTupleC c m r₀ = l := by
    have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by decide)
    have hlt2S : 2 ^ S < Q := by dsimp [Q]; rw [pow_succ]; omega
    have hmod_nat : (3 ^ m * r₀ + syracuseTupleCC c l) % Q = 2 ^ S := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ Q).mp hcongr_r₀
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2S] at h1; exact h1
    let z := (3 ^ m * r₀ + syracuseTupleCC c l) / 2 ^ S
    have hdv : 2 ^ S ∣ 3 ^ m * r₀ + syracuseTupleCC c l := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : S ≤ S + 1))
        (show (3 ^ m * r₀ + syracuseTupleCC c l) ≡ 2 ^ S [MOD Q] by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2S]; exact hmod_nat)
      simpa [Nat.ModEq] using hsub
    have hdiv_eq : 3 ^ m * r₀ + syracuseTupleCC c l = 2 ^ S * z := (Nat.mul_div_cancel' hdv).symm
    have hz_odd : z % 2 = 1 := by
      rw [hdiv_eq, show Q = 2 ^ S * 2 by dsimp [Q]; rw [pow_succ], Nat.mul_mod_mul_left] at hmod_nat
      exact Nat.eq_of_mul_eq_mul_left h2S_pos (by rw [hmod_nat, mul_one])
    exact (backward_syracuse_converse_odd_c hc_odd l r₀ z hr₀_pos hr₀_odd
      (by have := Nat.pos_of_ne_zero (show z ≠ 0 by intro h0; simp [h0] at hz_odd); omega)
      hz_odd hl hdiv_eq).1
  refine ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, fun r ⟨hr_lt, hr_odd, hr_tup⟩ => ?_⟩
  have hsc := forward_syracuse_scaled_eq_odd_c c m r (by omega)
  rw [hr_tup] at hsc
  have hz_odd := syrOddStepC_iter_odd (c := c) (k := m) (by omega) hr_odd
  have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by decide)
  have hmod_r : ((3 ^ m * r + syracuseTupleCC c l : ℕ) : ZMod Q) = ((2 ^ S : ℕ) : ZMod Q) := by
    rw [← hsc, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      show Q = 2 ^ S * 2 by dsimp [Q]; rw [pow_succ], Nat.mul_mod_mul_left,
      hz_odd, mul_one, Nat.mod_eq_of_lt (by omega : 2 ^ S < 2 ^ S * 2)]
  have hmul_eq : ((3 ^ m : ℕ) : ZMod Q) * (r : ZMod Q) = ((3 ^ m : ℕ) : ZMod Q) * (r₀ : ZMod Q) := by
    have h1 := hmod_r.trans hcongr_r₀.symm
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1
    exact add_right_cancel h1
  have hr_zmod : (r : ZMod Q) = (r₀ : ZMod Q) := by
    have h1 := congrArg (inv3 * ·) hmul_eq
    change inv3 * (((3 ^ m : ℕ) : ZMod Q) * (r : ZMod Q)) =
      inv3 * (((3 ^ m : ℕ) : ZMod Q) * (r₀ : ZMod Q)) at h1
    rw [← mul_assoc, ← mul_assoc, mul_comm inv3, hinv_mul, one_mul, one_mul] at h1
    exact h1
  have hmod_eq := (ZMod.natCast_eq_natCast_iff r r₀ Q).mp hr_zmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hr₀_lt] at hmod_eq; exact hmod_eq

theorem iterSyracuseC_le_affine (c m n : ℕ) (hn : 1 ≤ n) :
    2 ^ (syrHalvingTupleC c m n).sum * (syrOddStepC c)^[m] n ≤
      3 ^ m * n + c * 3 ^ m * 2 ^ (syrHalvingTupleC c m n).sum := by
  rw [forward_syracuse_scaled_eq_odd_c c m n hn]
  refine Nat.add_le_add_left ?_ _
  have hlt : syracuseTupleC (syrHalvingTupleC c m n) ≤ 3 ^ m * 2 ^ (syrHalvingTupleC c m n).sum := by
    rw [syracuseTupleC_eq_syracIterScaledNat_reverse, syracIterScaledNat_eq_sum]
    set l := (syrHalvingTupleC c m n).reverse
    rw [show (syrHalvingTupleC c m n).sum = l.sum from (List.sum_reverse _).symm]
    have hsum_le : ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum) ≤
        (∑ r ∈ Finset.range l.length, 3 ^ r) * 2 ^ l.sum := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have h3 : ∀ k : ℕ, ∑ r ∈ Finset.range k, 3 ^ r ≤ 3 ^ k := fun k => by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact le_trans hsum_le (by rw [show l.length = m by simp [l]]; exact Nat.mul_le_mul_right _ (h3 m))
  rw [syracuseTupleCC]
  calc c * syracuseTupleC (syrHalvingTupleC c m n)
      ≤ c * (3 ^ m * 2 ^ (syrHalvingTupleC c m n).sum) := Nat.mul_le_mul_left c hlt
    _ = c * 3 ^ m * 2 ^ (syrHalvingTupleC c m n).sum := by ring

/-! ## 2. Cylinder Weight Bounds, Prefix-Sum Encoding, & Overflow Tail -/

theorem oddShell_cylinder_weight_le_odd_c {c a b : ℕ} (hc_odd : c % 2 = 1)
    (ha : 1 ≤ a) (hab : a ≤ b) (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syrHalvingTupleC c l.length n = l),
        (n : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
  classical
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, hr₀_uniq⟩ := exists_unique_syracuse_cylinder_odd_c hc_odd l hl
  let Q := 2 ^ (l.sum + 1)
  have hQ : 1 ≤ Q := Nat.one_le_pow _ 2 (by decide)
  have hsub : (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syrHalvingTupleC c l.length n = l) ⊆
      (Finset.Ico a b).filter (fun n => n % Q = r₀ % Q) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, hn_tup⟩
    have hn_pos : 1 ≤ n := le_trans ha (Finset.mem_Ico.mp hn_ico).1
    have hr_lt : n % Q < Q := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hr_odd : n % Q % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd n (dvd_pow_self 2 (by omega : l.sum + 1 ≠ 0)), hn_odd]
    have hr_tup : syrHalvingTupleC c l.length (n % Q) = l :=
      (syrHalvingTupleC_iff_of_mod_eq l hn_pos (by omega)
        (by simp [Q, Nat.mod_eq_of_lt hr_lt])).mp hn_tup
    exact Finset.mem_filter.mpr ⟨hn_ico, by rw [hr₀_uniq _ ⟨hr_lt, hr_odd, hr_tup⟩, Nat.mod_eq_of_lt hr₀_lt]⟩
  have hle_sum :
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syrHalvingTupleC c l.length n = l), (n : ℝ)⁻¹ ≤
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r₀ % Q), (n : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmod := sum_mod_step_inv_le ha hab hQ r₀
  have hQ_cast : (Q : ℝ) = 2 * (2 : ℝ) ^ l.sum := by dsimp [Q]; rw [pow_succ']; push_cast; ring
  have h2 : (2 : ℝ) ^ l.sum * (1 / 2 : ℝ) ^ l.sum = 1 := by rw [← mul_pow]; norm_num
  have hrhs : (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
    rw [hQ_cast]
    have hinv : (1 : ℝ) / (2 * (2 : ℝ) ^ l.sum) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l.sum := by
      field_simp [show (2 : ℝ) ^ l.sum ≠ 0 by positivity]; rw [h2]
    rw [hinv, mul_add]
    have h2' : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l.sum * (2 * (2 * (2 : ℝ) ^ l.sum) / (a : ℝ)) =
        (2 * ((2 : ℝ) ^ l.sum * (1 / 2 : ℝ) ^ l.sum)) / (a : ℝ) := by ring
    rw [h2', h2, mul_one]
  exact le_trans hle_sum (hmod.trans_eq hrhs)

def prefixSumSet : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | off, a :: l => insert (off + a - 1) (prefixSumSet (off + a) l)
theorem prefixSumSet_spec (off : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    (prefixSumSet off l).card = l.length ∧
      ∀ y ∈ prefixSumSet off l, off ≤ y ∧ y < off + l.sum := by
  induction l generalizing off with
  | nil => simp [prefixSumSet]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨hc, hm⟩ := ih (off + a) (fun x hx => hl x (by simp [hx]))
    have hnot : off + a - 1 ∉ prefixSumSet (off + a) l := fun hy => by have := (hm _ hy).1; omega
    refine ⟨by simp [prefixSumSet, Finset.card_insert_of_notMem hnot, hc], fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy' <;>
      [exact ⟨by omega, by simp; omega⟩; exact ⟨by have := (hm y hy').1; omega, by have := (hm y hy').2; simp; omega⟩]

theorem prefixSumSet_injOn (off : ℕ) :
    ∀ l₁ l₂ : List ℕ, (∀ x ∈ l₁, 1 ≤ x) → (∀ x ∈ l₂, 1 ≤ x) →
      prefixSumSet off l₁ = prefixSumSet off l₂ → l₁ = l₂ := by
  intro l₁; induction l₁ generalizing off with
  | nil =>
    intro l₂ _ hl₂ heq; cases l₂ with
    | nil => rfl
    | cons b t₂ => have h := (prefixSumSet_spec off (b :: t₂) hl₂).1; rw [← heq] at h; simp [prefixSumSet] at h
  | cons a t₁ ih =>
    intro l₂ hl₁ hl₂ heq; cases l₂ with
    | nil => have h := (prefixSumSet_spec off (a :: t₁) hl₁).1; rw [heq] at h; simp [prefixSumSet] at h
    | cons b t₂ =>
      have ha := hl₁ a (by simp); have hb := hl₂ b (by simp)
      have ht₁ : ∀ x ∈ t₁, 1 ≤ x := fun x hx => hl₁ x (by simp [hx])
      have ht₂ : ∀ x ∈ t₂, 1 ≤ x := fun x hx => hl₂ x (by simp [hx])
      have ha_m : off + a - 1 ∈ prefixSumSet off (b :: t₂) := by rw [← heq]; simp [prefixSumSet]
      have hb_m : off + b - 1 ∈ prefixSumSet off (a :: t₁) := by rw [heq]; simp [prefixSumSet]
      have ha_le : a ≤ b := by
        rcases Finset.mem_insert.mp hb_m with h | h
        · omega
        · have := (prefixSumSet_spec (off + a) t₁ ht₁).2 _ h; omega
      have hb_le : b ≤ a := by
        rcases Finset.mem_insert.mp ha_m with h | h
        · omega
        · have := (prefixSumSet_spec (off + b) t₂ ht₂).2 _ h; omega
      have hab : a = b := by omega
      subst hab
      have hnot1 : off + a - 1 ∉ prefixSumSet (off + a) t₁ := fun hy => by
        have := (prefixSumSet_spec (off + a) t₁ ht₁).2 _ hy; omega
      have hnot2 : off + a - 1 ∉ prefixSumSet (off + a) t₂ := fun hy => by
        have := (prefixSumSet_spec (off + a) t₂ ht₂).2 _ hy; omega
      have htail : prefixSumSet (off + a) t₁ = prefixSumSet (off + a) t₂ := by
        ext z; by_cases hz : z = off + a - 1
        · subst hz; simp [hnot1, hnot2]
        · simpa [prefixSumSet, hz] using Finset.ext_iff.mp heq z
      rw [ih (off + a) t₂ ht₁ ht₂ htail]

private theorem sum_choose_three_mul_le (M : ℕ) :
    ((∑ i ∈ Finset.range (M + 1), Nat.choose (3 * M) i : ℕ) : ℝ) ≤
      (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by
  have hbin := (add_pow (1 / 2 : ℝ) (1 : ℝ) (3 * M)).symm
  rw [show ((1 / 2 : ℝ) + 1) ^ (3 * M) = (3 / 2 : ℝ) ^ (3 * M) by ring] at hbin
  have hle : (∑ i ∈ Finset.range (M + 1), ((Nat.choose (3 * M) i : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ M ≤
      (3 / 2 : ℝ) ^ (3 * M) := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ Finset.range (M + 1), ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M
        ≤ ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
            ((Nat.choose (3 * M) i : ℕ) : ℝ) := Finset.sum_le_sum fun i hi => by
          have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          rw [one_pow, mul_one, mul_comm ((1 / 2 : ℝ) ^ i)]
          exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (3 * M + 1), (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
            ((Nat.choose (3 * M) i : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      _ = (3 / 2 : ℝ) ^ (3 * M) := hbin
  have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ M)).mpr hle
  push_cast at hdiv ⊢
  refine le_trans hdiv (le_of_eq ?_)
  calc (3 / 2 : ℝ) ^ (3 * M) / (1 / 2 : ℝ) ^ M = (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M) := by
        rw [div_eq_mul_inv, one_div, inv_pow, inv_inv]; ring
    _ = (2 : ℝ) ^ M * (((3 : ℝ) ^ 3 / (2 : ℝ) ^ 3) ^ M) := by rw [← div_pow, pow_mul]
    _ = ((2 : ℝ) * ((27 : ℝ) / (8 : ℝ))) ^ M := by rw [← mul_pow]; norm_num
    _ = ((27 : ℝ) / (32 : ℝ)) ^ M * (8 : ℝ) ^ M := by rw [← mul_pow]; norm_num
    _ = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]

private theorem syracuse_overflow_mod_residue_odd_c {c i K : ℕ} (hc_odd : c % 2 = 1)
    (l₀ : List ℕ) (hl₀ : ∀ x ∈ l₀, 1 ≤ x) (hsum : l₀.sum ≤ K) :
    ∃ r₀ : ℕ, ∀ n : ℕ, 1 ≤ n → n % 2 = 1 → syrHalvingTupleC c i n = l₀ →
      K + 1 ≤ l₀.sum + v2 (3 * (syrOddStepC c)^[i] n + c) →
      n % 2 ^ (K + 1) = r₀ % 2 ^ (K + 1) := by
  let d := K + 1 - l₀.sum
  let l' := l₀ ++ [d]
  have hl' : ∀ x ∈ l', 1 ≤ x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hl₀ x h
    · simp only [List.mem_singleton] at h; omega
  obtain ⟨r₀, ⟨_, hr₀_odd, hr₀_tup⟩, _⟩ := exists_unique_syracuse_cylinder_odd_c hc_odd l' hl'
  refine ⟨r₀, fun n hn_pos _ hn_tup hge => ?_⟩
  have hn_len : l₀.length = i := by rw [← hn_tup, syrHalvingTupleC_length]
  have hr₀_l0 : syrHalvingTupleC c i r₀ = l₀ := by
    rw [← syrHalvingTupleC_take c i l'.length r₀ (by simp [l', hn_len]), hr₀_tup]; simp [l', hn_len]
  have hval_r₀ : v2 (3 * (syrOddStepC c)^[i] r₀ + c) = d := by
    have hlast := syrHalvingTupleC_snoc c i r₀
    rw [show l'.length = i + 1 by simp [l', hn_len]] at hr₀_tup
    rw [hr₀_tup, hr₀_l0] at hlast
    exact (List.cons.inj (List.append_cancel_left hlast.symm)).1
  obtain ⟨kn, hkn⟩ := (two_pow_dvd_iff_le_v2 (by omega : 0 < 3 * (syrOddStepC c)^[i] n + c)).mpr (by omega : d ≤ _)
  obtain ⟨kr, hkr⟩ := (two_pow_dvd_iff_le_v2 (by omega : 0 < 3 * (syrOddStepC c)^[i] r₀ + c)).mpr (by omega : d ≤ _)
  have hsc_n := forward_syracuse_scaled_eq_odd_c c i n hn_pos
  have hsc_r₀ := forward_syracuse_scaled_eq_odd_c c i r₀ (by omega)
  rw [hn_tup] at hsc_n; rw [hr₀_l0] at hsc_r₀
  have hcongr_int : (2 ^ (K + 1) : ℤ) ∣ (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ)) := by
    have hpow_split : (2 : ℤ) ^ (K + 1) = (2 : ℤ) ^ l₀.sum * (2 : ℤ) ^ d := by
      rw [← pow_add, show l₀.sum + d = K + 1 by dsimp [d]; omega]
    have ha_n : (2 : ℤ) ^ l₀.sum * ((syrOddStepC c)^[i] n : ℤ) =
        (3 : ℤ) ^ i * (n : ℤ) + (syracuseTupleCC c l₀ : ℤ) := by exact_mod_cast hsc_n
    have ha_r : (2 : ℤ) ^ l₀.sum * ((syrOddStepC c)^[i] r₀ : ℤ) =
        (3 : ℤ) ^ i * (r₀ : ℤ) + (syracuseTupleCC c l₀ : ℤ) := by exact_mod_cast hsc_r₀
    have hkn_z : 3 * ((syrOddStepC c)^[i] n : ℤ) + (c : ℤ) = (2 : ℤ) ^ d * (kn : ℤ) := by exact_mod_cast hkn
    have hkr_z : 3 * ((syrOddStepC c)^[i] r₀ : ℤ) + (c : ℤ) = (2 : ℤ) ^ d * (kr : ℤ) := by exact_mod_cast hkr
    refine ⟨(kn : ℤ) - (kr : ℤ), ?_⟩
    rw [pow_succ', hpow_split]
    calc (3 * (3 : ℤ) ^ i) * ((n : ℤ) - (r₀ : ℤ))
        = (2 : ℤ) ^ l₀.sum * ((3 * ((syrOddStepC c)^[i] n : ℤ) + (c : ℤ)) -
            (3 * ((syrOddStepC c)^[i] r₀ : ℤ) + (c : ℤ))) := by linarith
      _ = (2 : ℤ) ^ l₀.sum * (2 : ℤ) ^ d * ((kn : ℤ) - (kr : ℤ)) := by rw [hkn_z, hkr_z]; ring
  have hcop : IsCoprime ((2 : ℤ) ^ (K + 1)) ((3 : ℤ) ^ (i + 1)) := by
    exact_mod_cast (Nat.Coprime.pow (K + 1) (i + 1) (by decide : Nat.Coprime 2 3))
  exact Int.natCast_inj.mp (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hcongr_int)))

theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha,
      (Finset.union_sdiff_self_eq_union (s := t a) (t := s.biUnion t)).symm,
      Finset.sum_union disjoint_sdiff_self_right]
    have hsdiff : ∑ x ∈ (s.biUnion t) \ t a, f x ≤ ∑ x ∈ s.biUnion t, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => hf _)
    linarith

theorem oddShell_sumSyracuseVal_gt_le_odd_c {c a b m M_max : ℕ} (hc_odd : c % 2 = 1)
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : m ≤ M_max) :
    ∑ n ∈ (Finset.Ico a b).filter
        (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ (syrHalvingTupleC c m n).sum), (n : ℝ)⁻¹ ≤
      (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
        ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  let K := 3 * M_max
  let GoodSub (i : ℕ) : Finset (Finset ℕ) := (Finset.range K).powersetCard i
  let rOfSub (i : ℕ) (S : Finset ℕ) : ℕ :=
    if h : ∃ l₀ : List ℕ, l₀.length = i ∧ (∀ x ∈ l₀, 1 ≤ x) ∧ l₀.sum ≤ K ∧ prefixSumSet 0 l₀ = S
    then Classical.choose (@syracuse_overflow_mod_residue_odd_c c i K hc_odd
      (Classical.choose h) (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2.1)
    else 0
  let targetSet := (Finset.range m).sigma GoodSub
  let fib (p : (i : ℕ) × Finset ℕ) :=
    (Finset.Ico a b).filter (fun n => n % 2 ^ (K + 1) = rOfSub p.1 p.2 % 2 ^ (K + 1))
  have hcover : (Finset.Ico a b).filter
      (fun n => n % 2 = 1 ∧ K + 1 ≤ (syrHalvingTupleC c m n).sum) ⊆ targetSet.biUnion fib := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, hn_gt⟩
    have hn_pos : 1 ≤ n := le_trans ha (Finset.mem_Ico.mp hn_ico).1
    have hex : ∃ t : ℕ, t ≤ m ∧ K + 1 ≤ (syrHalvingTupleC c t n).sum := ⟨m, le_rfl, hn_gt⟩
    set t₀ := Nat.find hex
    have ht₀_spec := Nat.find_spec hex
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra h0
      have ht0 : Nat.find hex = 0 := Nat.eq_zero_of_not_pos h0
      have h2 := ht₀_spec.2
      change K + 1 ≤ (syrHalvingTupleC c (Nat.find hex) n).sum at h2
      rw [ht0] at h2; simp [syrHalvingTupleC] at h2
    let i := t₀ - 1
    have hi_le_K : (syrHalvingTupleC c i n).sum ≤ K := by
      by_contra hgt; exact Nat.find_min hex (show i < t₀ by omega) ⟨by omega, by omega⟩
    let l₀ := syrHalvingTupleC c i n
    have hl₀_len : l₀.length = i := syrHalvingTupleC_length c i n
    have hl₀_pos : ∀ x ∈ l₀, 1 ≤ x := syrHalvingTupleC_pos hc_odd hn_pos hn_odd
    have ht₀_sum : (syrHalvingTupleC c t₀ n).sum = l₀.sum + v2 (3 * (syrOddStepC c)^[i] n + c) := by
      rw [show t₀ = i + 1 by omega, syrHalvingTupleC_snoc, List.sum_append, List.sum_singleton]
    have hmem_S : prefixSumSet 0 l₀ ∈ GoodSub i := by
      obtain ⟨hc, hm'⟩ := prefixSumSet_spec 0 l₀ hl₀_pos
      exact Finset.mem_powersetCard.mpr
        ⟨fun y hy => Finset.mem_range.mpr (by have h := (hm' y hy).2; have hk : l₀.sum ≤ K := hi_le_K; omega),
          by rw [hc, hl₀_len]⟩
    have hex_S : ∃ l' : List ℕ, l'.length = i ∧ (∀ x ∈ l', 1 ≤ x) ∧ l'.sum ≤ K ∧
        prefixSumSet 0 l' = prefixSumSet 0 l₀ := ⟨l₀, hl₀_len, hl₀_pos, hi_le_K, rfl⟩
    have hl'_eq : Classical.choose hex_S = l₀ :=
      prefixSumSet_injOn 0 _ _ (Classical.choose_spec hex_S).2.1 hl₀_pos (Classical.choose_spec hex_S).2.2.2
    have hr_spec := Classical.choose_spec (@syracuse_overflow_mod_residue_odd_c c i K hc_odd
      (Classical.choose hex_S) (Classical.choose_spec hex_S).2.1 (Classical.choose_spec hex_S).2.2.1)
    have hhi_lt : i < m := by have h1 := ht₀_spec.1; dsimp [i]; omega
    exact Finset.mem_biUnion.mpr ⟨⟨i, prefixSumSet 0 l₀⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hhi_lt, hmem_S⟩,
      Finset.mem_filter.mpr ⟨hn_ico, by
        rw [show rOfSub i (prefixSumSet 0 l₀) = _ from dite_eq_left hex_S]
        exact hr_spec n hn_pos hn_odd (by rw [hl'_eq]) (by rw [hl'_eq, ← ht₀_sum]; exact ht₀_spec.2)⟩⟩
  have hcard_bd : (targetSet.card : ℝ) ≤ (m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K := by
    have hsub_le : targetSet.card ≤ m * ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
      rw [show targetSet.card = ∑ i ∈ Finset.range m, Nat.choose K i by simp [targetSet, GoodSub]]
      have hsum_le_i : ∀ i ∈ Finset.range m, Nat.choose K i ≤ ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j :=
        fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      exact le_trans (Finset.sum_le_sum hsum_le_i) (by simp)
    have hcast : (targetSet.card : ℝ) ≤
        (m : ℝ) * ((∑ j ∈ Finset.range (M_max + 1), Nat.choose (3 * M_max) j : ℕ) : ℝ) := by
      exact_mod_cast hsub_le
    calc (targetSet.card : ℝ)
        ≤ (m : ℝ) * ((∑ j ∈ Finset.range (M_max + 1), Nat.choose (3 * M_max) j : ℕ) : ℝ) := hcast
      _ ≤ (m : ℝ) * ((27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ (3 * M_max)) :=
          mul_le_mul_of_nonneg_left (sum_choose_three_mul_le M_max) (Nat.cast_nonneg m)
      _ = (m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K := by rw [← mul_assoc]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast hab))
  calc ∑ n ∈ (Finset.Ico a b).filter
          (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ (syrHalvingTupleC c m n).sum), (n : ℝ)⁻¹
      ≤ ∑ n ∈ targetSet.biUnion fib, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ p ∈ targetSet, ∑ n ∈ fib p, (n : ℝ)⁻¹ :=
        sum_biUnion_le_of_nonneg targetSet fib _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ _p ∈ targetSet, (1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) :=
        Finset.sum_le_sum fun p _ => by
          have hstep := sum_mod_step_inv_le ha hab (Nat.one_le_pow (K + 1) 2 (by decide)) (rOfSub p.1 p.2)
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hstep
    _ ≤ ((m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K) * ((1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_bd (by positivity)
    _ = (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
        rw [show (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K by rw [pow_succ'], show K = 3 * M_max from rfl]
        field_simp [show (2 : ℝ) ^ (3 * M_max) ≠ 0 by positivity, ha_pos.ne']

/-! ## 3. Geometric Chernoff Deviation, `boundedLists`, & Stabilisation Parameters -/

theorem one_add_inv_le_exp_neg_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 + ε)⁻¹ ≤ Real.exp (-(ε / 2)) := by
  have hh : 0 < 1 - ε / 2 := by linarith
  have hi : Real.exp (ε / 2) ≤ (1 - ε / 2)⁻¹ := by
    have := inv_anti₀ hh (show 1 - ε / 2 ≤ Real.exp (-(ε / 2)) by linarith [Real.add_one_le_exp (-(ε / 2))])
    rwa [Real.exp_neg, inv_inv] at this
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_trans hi (by rw [inv_le_iff_one_le_mul₀ hh]; nlinarith))

theorem geomRealExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) ∧
      geomRealExpect (fun a => t ^ a) = t / (2 - t) := by
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (t / 2) * (t / 2) ^ k := funext fun k => by rw [pow_succ']; ring
  refine ⟨by rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _, ?_⟩
  unfold geomRealExpect; rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  field_simp [show (2 - t : ℝ) ≠ 0 by linarith]

theorem geomRealTupleExpect_dev_two_mul_le (m Δ : ℕ) (hm : 1 ≤ m) :
    geomRealTupleExpect m
        (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
      2 * Real.exp (-(min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let ε : ℝ := min ((Δ : ℝ) / (8 * (m : ℝ))) (1 / 2)
  have hε_nn : 0 ≤ ε := le_min (by positivity) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  let eff : ℝ := min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8)
  have heff_bd : 2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ) ≤ -eff := by
    by_cases hc : (Δ : ℝ) / (8 * (m : ℝ)) ≤ 1 / 2
    · rw [show ε = (Δ : ℝ) / (8 * (m : ℝ)) from min_eq_left hc]
      linarith [show eff ≤ (Δ : ℝ) ^ 2 / (32 * (m : ℝ)) from min_le_left _ _,
        show 2 * (m : ℝ) * ((Δ : ℝ) / (8 * (m : ℝ))) ^ 2 - (((Δ : ℝ) / (8 * (m : ℝ))) / 2) * (Δ : ℝ) =
          -((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) by field_simp [hm_pos.ne']; ring]
    · have hgt : 1 / 2 < (Δ : ℝ) / (8 * (m : ℝ)) := lt_of_not_ge hc
      rw [show ε = 1 / 2 from min_eq_right hgt.le]
      have hm_lt : 4 * (m : ℝ) < (Δ : ℝ) := by
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))).mp hgt]
      linarith [show eff ≤ (Δ : ℝ) / 8 from min_le_right _ _]
  have hbase_nn : 0 ≤ (1 / ((1 - ε) * (1 + ε))) ^ m :=
    pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))) m
  have hpow_base_le : (1 / ((1 - ε) * (1 + ε))) ^ m ≤ Real.exp (2 * (m : ℝ) * ε ^ 2) := by
    have hpos1 : 0 < 1 - ε ^ 2 := by nlinarith
    have hinv : (1 - ε ^ 2)⁻¹ ≤ Real.exp (2 * ε ^ 2) :=
      le_trans (by rw [inv_le_iff_one_le_mul₀ hpos1]; nlinarith [show ε ^ 2 ≤ 1 / 4 by nlinarith])
        (show 1 + 2 * ε ^ 2 ≤ Real.exp (2 * ε ^ 2) by linarith [Real.add_one_le_exp (2 * ε ^ 2)])
    rw [show 1 / ((1 - ε) * (1 + ε)) = (1 - ε ^ 2)⁻¹ by rw [one_div]; ring_nf]
    have hnat : ((1 - ε ^ 2)⁻¹) ^ m ≤ (Real.exp (2 * ε ^ 2)) ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr hpos1.le) hinv m
    rw [← Real.exp_nat_mul] at hnat
    exact hnat.trans_eq (by congr 1; ring)
  have hprod_pow : ∀ (r : ℝ) (xs : List ℕ), (xs.map (fun a => r ^ a)).prod = r ^ xs.sum := fun r xs => by
    induction xs with | nil => simp | cons a t iht => simp [iht, pow_add]
  have hup : geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum then 1 else 0) ≤ Real.exp (-eff) := by
    let r := 1 + ε; have hr : 0 < r := by dsimp [r]; linarith
    obtain ⟨hf_sum, hE_f⟩ := geomRealExpect_pow_ratio (t := r) hr.le (by dsimp [r]; linarith)
    refine le_trans (geomRealTupleExpect_indicator_le_prod (f := fun a => r ^ a)
      (C := r⁻¹ ^ (2 * m + Δ)) (by positivity) (fun _ => by positivity) hf_sum
      (fun l _ _ hs => by
        rw [hprod_pow]
        calc (1 : ℝ) = r⁻¹ ^ (2 * m + Δ) * r ^ (2 * m + Δ) := by
              rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
          _ ≤ r⁻¹ ^ (2 * m + Δ) * r ^ l.sum :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by dsimp [r]; linarith) hs) (by positivity))) ?_
    rw [hE_f, show r⁻¹ ^ (2 * m + Δ) * (r / (2 - r)) ^ m = r⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m by
      dsimp [r]; rw [show 2 - (1 + ε) = 1 - ε by ring, pow_add (1 + ε)⁻¹ (2 * m) Δ]
      have h1 : ((1 + ε)⁻¹) ^ 2 * ((1 + ε) / (1 - ε)) = 1 / ((1 - ε) * (1 + ε)) := by
        field_simp [hr.ne', show 1 - ε ≠ 0 by linarith]
      calc (1 + ε)⁻¹ ^ (2 * m) * (1 + ε)⁻¹ ^ Δ * ((1 + ε) / (1 - ε)) ^ m
          = (1 + ε)⁻¹ ^ Δ * (((1 + ε)⁻¹ ^ 2 * ((1 + ε) / (1 - ε))) ^ m) := by rw [mul_pow, ← pow_mul]; ring
        _ = (1 + ε)⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by rw [h1]]
    have hre : r⁻¹ ^ Δ ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) (one_add_inv_le_exp_neg_half hε_nn (by linarith)) Δ).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    exact (mul_le_mul hre hpow_base_le hbase_nn (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
  have hlo : geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) ≤ Real.exp (-eff) := by
    by_cases hΔ : Δ ≤ 2 * m
    · let r := 1 - ε; have hr : 0 < r := by dsimp [r]; linarith
      obtain ⟨hf_sum, hE_f⟩ := geomRealExpect_pow_ratio (t := r) hr.le (by dsimp [r]; linarith)
      refine le_trans (geomRealTupleExpect_indicator_le_prod (f := fun a => r ^ a)
        (C := r⁻¹ ^ (2 * m - Δ)) (by positivity) (fun _ => by positivity) hf_sum
        (fun l _ _ hs => by
          rw [hprod_pow]
          calc (1 : ℝ) = r⁻¹ ^ (2 * m - Δ) * r ^ (2 * m - Δ) := by
                rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
            _ ≤ r⁻¹ ^ (2 * m - Δ) * r ^ l.sum :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hr.le (by dsimp [r]; linarith) (by omega)) (by positivity))) ?_
      rw [hE_f, show r⁻¹ ^ (2 * m - Δ) * (r / (2 - r)) ^ m = r ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m by
        dsimp [r]; rw [show 2 - (1 - ε) = 1 + ε by ring]
        have h1 : ((1 - ε)⁻¹) ^ 2 * ((1 - ε) / (1 + ε)) = 1 / ((1 - ε) * (1 + ε)) := by
          field_simp [hr.ne', show 1 + ε ≠ 0 by linarith]
        have hr_eq : (1 - ε)⁻¹ ^ (2 * m - Δ) = (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) := by
          calc (1 - ε)⁻¹ ^ (2 * m - Δ)
              = (1 - ε) ^ Δ * ((1 - ε)⁻¹ ^ Δ * (1 - ε)⁻¹ ^ (2 * m - Δ)) := by
                rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
            _ = (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) := by
                rw [← pow_add, show Δ + (2 * m - Δ) = 2 * m by omega]
        rw [hr_eq]
        calc (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) * ((1 - ε) / (1 + ε)) ^ m
            = (1 - ε) ^ Δ * (((1 - ε)⁻¹ ^ 2 * ((1 - ε) / (1 + ε))) ^ m) := by rw [mul_pow, ← pow_mul]; ring
          _ = (1 - ε) ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by rw [h1]]
      have hre : r ^ Δ ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) :=
        (pow_le_pow_left₀ hr.le (show r ≤ Real.exp (-(ε / 2)) by
            dsimp [r]; linarith [Real.add_one_le_exp (-(ε / 2))]) Δ).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      exact (mul_le_mul hre hpow_base_le hbase_nn (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
    · exact le_trans (geomRealTupleExpect_le_const m 0 le_rfl _ fun l _ _ => by
        rw [ite_eq_right (show ¬ (l.sum + Δ ≤ 2 * m) by omega)]; exact ⟨le_rfl, le_rfl⟩) (Real.exp_pos _).le
  have hcomb : geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
      geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum then 1 else 0) +
        geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) := by
    rw [← geomRealTupleExpect_add_of_bd m 1 (by norm_num) _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)]
    exact geomRealTupleExpect_mono_of_bd m 2 (by norm_num) _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
      fun l _ _ => by by_cases h1 : 2 * m + Δ ≤ l.sum <;> by_cases h2 : l.sum + Δ ≤ 2 * m <;> simp [h1, h2]
  linarith

def boundedLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, K => (Finset.Icc 1 K).biUnion fun a => (boundedLists m K).image (fun t => a :: t)

theorem boundedLists_mem_iff (m K : ℕ) (l : List ℕ) :
    l ∈ boundedLists m K ↔ l.length = m ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ K := by
  induction m generalizing l with
  | zero =>
    simp only [boundedLists, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, by rintro ⟨rfl, _⟩; rfl⟩
  | succ m ih =>
    simp only [boundedLists, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hm⟩ := (ih t).mp ht
      exact ⟨by simp [hlen], fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [exact ha; exact hm x h]⟩
    · rintro ⟨hlen, hm⟩; cases l with
      | nil => simp at hlen
      | cons a t =>
        exact ⟨a, hm a (by simp), t, (ih t).mpr ⟨by simpa using hlen, fun x hx => hm x (by simp [hx])⟩, rfl⟩

private theorem boundedLists_sum_eq (m K : ℕ) (G : List ℕ → ℝ) :
    ∑ l ∈ boundedLists (m + 1) K, (1 / 2 : ℝ) ^ l.sum * G l =
      ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
        ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l) := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
      (fun a => (boundedLists m K).image (fun t => a :: t)) := fun a _ b _ hab =>
    Finset.disjoint_left.mpr fun _ ha hb => by
      rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hb with ⟨_, _, h⟩
      exact hab (List.cons.inj h).1.symm
  rw [boundedLists, Finset.sum_biUnion hdisj]
  refine Finset.sum_bij (fun a _ => a - 1)
    (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
    (fun _ ha₁ _ ha₂ h => by have := Finset.mem_Icc.mp ha₁; have := Finset.mem_Icc.mp ha₂; omega)
    (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
    (fun a ha => by
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ha).1,
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [List.sum_cons, pow_add]; ring)

theorem sum_boundedLists_le_geomRealTupleExpect (m K : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l ≤ geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => simp [boundedLists, geomRealTupleExpect]
  | succ m ih =>
    rw [boundedLists_sum_eq]
    have hGk : ∀ k : ℕ, ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) →
        0 ≤ G ((k + 1) :: l) ∧ G ((k + 1) :: l) ≤ 1 := fun k l hl hp =>
      hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hp x h]
    let seq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))
    have hsum : Summable seq :=
      summable_geomRealExpect_of_bounded (g := fun a => geomRealTupleExpect m (fun l => G (a :: l)))
        1 fun a ha => by
          have hGa : ∀ l, l.length = m → (∀ x ∈ l, 1 ≤ x) → 0 ≤ G (a :: l) ∧ G (a :: l) ≤ 1 := fun l hl hp =>
            hG (a :: l) (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hp x h]
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l hl hp => (hGa l hl hp).1)]
          exact geomRealTupleExpect_le_const m 1 (by norm_num) _ hGa
    exact le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih _ (hGk k)) (by positivity))
      (hsum.sum_le_tsum (Finset.range K) fun k _ =>
        mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun l hl hp => (hGk k l hl hp).1))

theorem abs_geomRealTupleExpect_sub_boundedLists (m K : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    |geomRealTupleExpect m G - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l| ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ K := by
  rw [abs_of_nonneg (sub_nonneg.mpr (sum_boundedLists_le_geomRealTupleExpect m K G hG))]
  induction m generalizing G with
  | zero => simp [boundedLists, geomRealTupleExpect]
  | succ m ih =>
    rw [boundedLists_sum_eq]
    have hGk : ∀ k : ℕ, ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) →
        0 ≤ G ((k + 1) :: l) ∧ G ((k + 1) :: l) ≤ 1 := fun k l hl hp =>
      hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hp x h]
    let seq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))
    have hsum : Summable seq :=
      summable_geomRealExpect_of_bounded (g := fun a => geomRealTupleExpect m (fun l => G (a :: l)))
        1 fun a ha => by
          have hGa : ∀ l, l.length = m → (∀ x ∈ l, 1 ≤ x) → 0 ≤ G (a :: l) ∧ G (a :: l) ≤ 1 := fun l hl hp =>
            hG (a :: l) (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hp x h]
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l hl hp => (hGa l hl hp).1)]
          exact geomRealTupleExpect_le_const m 1 (by norm_num) _ hGa
    change (∑' k : ℕ, seq k) - _ ≤ _; rw [(hsum.sum_add_tsum_nat_add K).symm]
    have hhead : (∑ k ∈ Finset.range K, seq k) - ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
          ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l) ≤ (m : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.range K, (seq k - (1 / 2 : ℝ) ^ (k + 1) *
              ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l))
          ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) * ((m : ℝ) * (1 / 2 : ℝ) ^ K) :=
            Finset.sum_le_sum fun k _ => by
              dsimp [seq]; rw [← mul_sub]
              exact mul_le_mul_of_nonneg_left (ih _ (hGk k)) (by positivity)
        _ = (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1)) * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := (Finset.sum_mul ..).symm
        _ ≤ 1 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
            have ht : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
            have hle_sum := hg.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
            rw [ht] at hle_sum
            simpa only [pow_succ', mul_comm] using hle_sum
        _ = (m : ℝ) * (1 / 2 : ℝ) ^ K := one_mul _
    have htail : ∑' k : ℕ, seq (k + K) ≤ (1 / 2 : ℝ) ^ K := by
      have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsub := (hsum.comp_injective (add_left_injective K)).tsum_le_tsum (fun k => by
        dsimp [seq]
        have hb : geomRealTupleExpect m (fun l => G ((k + K + 1) :: l)) ≤ 1 :=
          geomRealTupleExpect_le_const m 1 (by norm_num) _ (by
            simpa only [show k + K + 1 = (k + K) + 1 by omega] using hGk (k + K))
        have hw : (1 / 2 : ℝ) ^ (k + K + 1) = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := by
          rw [show k + K + 1 = (K + 1) + k by omega, pow_add]
        rw [hw]
        exact (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k)).trans_eq (mul_one _)) hg
      exact hsub.trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']; ring)
    push_cast; linarith

theorem finset_sum_geomRealWeight_le_expect (m K : ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (S : Finset (List ℕ)) (hS : ∀ l ∈ S, l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K ∧ P l) :
    ∑ l ∈ S, (1 / 2 : ℝ) ^ l.sum ≤ geomRealTupleExpect m (fun l => if P l then 1 else 0) := by
  classical
  have hsub : S ⊆ (boundedLists m K).filter P := fun l hl => by
    obtain ⟨hl1, hp, hs, hP⟩ := hS l hl
    exact Finset.mem_filter.mpr ⟨(boundedLists_mem_iff m K l).mpr
      ⟨hl1, fun x hx => ⟨hp x hx, le_trans (List.le_sum_of_mem hx) hs⟩⟩, hP⟩
  calc ∑ l ∈ S, (1 / 2 : ℝ) ^ l.sum
      ≤ ∑ l ∈ (boundedLists m K).filter P, (1 / 2 : ℝ) ^ l.sum :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * (if P l then 1 else 0) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ ≤ geomRealTupleExpect m (fun l => if P l then 1 else 0) :=
        sum_boundedLists_le_geomRealTupleExpect m K _ fun _ _ _ => by split_ifs <;> norm_num

theorem geomRealTupleExpect_reverse (m : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    geomRealTupleExpect m (fun l => G l.reverse) = geomRealTupleExpect m G := by
  have hbij : ∀ K, ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l.reverse =
      ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l := fun K =>
    Finset.sum_bij (fun l _ => l.reverse)
      (fun l hl => (boundedLists_mem_iff m K l.reverse).mpr
        ⟨by simp [((boundedLists_mem_iff m K l).mp hl).1],
          fun a ha => ((boundedLists_mem_iff m K l).mp hl).2 a (List.mem_reverse.mp ha)⟩)
      (fun _ _ _ _ h => by simpa using congrArg List.reverse h)
      (fun l hl => ⟨l.reverse, (boundedLists_mem_iff m K l.reverse).mpr
        ⟨by simp [((boundedLists_mem_iff m K l).mp hl).1],
          fun a ha => ((boundedLists_mem_iff m K l).mp hl).2 a (List.mem_reverse.mp ha)⟩,
        List.reverse_reverse l⟩)
      (fun _ _ => by rw [List.sum_reverse])
  by_contra hne
  have hpos : 0 < |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| /
      (2 * ((m : ℝ) + 1)) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := abs_geomRealTupleExpect_sub_boundedLists m K (fun l => G l.reverse)
    (fun l hl hp => hG l.reverse (by rw [List.length_reverse, hl]) fun a ha => hp a (List.mem_reverse.mp ha))
  rw [hbij K] at h1
  have h2 := abs_geomRealTupleExpect_sub_boundedLists m K G hG
  have htri := abs_sub_le (geomRealTupleExpect m (fun l => G l.reverse))
    (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l) (geomRealTupleExpect m G)
  rw [abs_sub_comm (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l)] at htri
  have hm := mul_lt_mul_of_pos_left hK (by positivity : 0 < 2 * ((m : ℝ) + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at hm
  nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]

theorem lists_sum_le_card_le_two_pow (K : ℕ) (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ K := by
  have hcard : S.card ≤ (Finset.range K).powerset.card :=
    Finset.card_le_card_of_injOn (prefixSumSet 0)
      (fun l hl => Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun y hy =>
        Finset.mem_range.mpr (by have h := hS l (Finset.mem_coe.mp hl); have := (prefixSumSet_spec 0 l h.1).2 y hy; omega)))
      (fun l₁ hl₁ l₂ hl₂ heq =>
        prefixSumSet_injOn 0 l₁ l₂ (hS l₁ (Finset.mem_coe.mp hl₁)).1 (hS l₂ (Finset.mem_coe.mp hl₂)).1 heq)
  rw [Finset.card_powerset, Finset.card_range] at hcard; exact_mod_cast hcard

/-! ## 4. Exact `c`-Independent & `c`-Scaled First-Passage Stabilisation Parameters -/
def α_stab : ℝ := 51 / 50
def c_stab : ℝ := 1 / 8
def X₀_stab : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ 33)
/-- Exact `c`-scaled threshold removing all upper bounds on odd `c ≥ 1`. -/
def X₀_stab_c (c : ℕ) : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ 33 + 5000 * ((Nat.log 2 c + 1 : ℕ) : ℝ))
theorem X₀_stab_le_X₀_stab_c (c : ℕ) : X₀_stab ≤ X₀_stab_c c :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 c + 1)])
def tM_max (L : ℕ) : ℕ := 10 * (L / 33)
def tK_sum (L : ℕ) : ℕ := 3 * tM_max L
def tk_coarse (L : ℕ) : ℕ := L / 200
def tt_log (L : ℕ) : ℕ := Nat.log 2 (L + 2) + 2
def tD_jump (L : ℕ) : ℕ := 20 * tt_log L
def tD0 (L : ℕ) : ℕ := 96 * tt_log L
def tq_sqrt (L : ℕ) : ℕ := Nat.sqrt L
def tDelta_S (L : ℕ) : ℕ := 8 * tt_log L * tq_sqrt L
def tDelta_1 (L : ℕ) : ℕ := tt_log L * tq_sqrt L
end
end PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
/- APAF Bioinformatics | OddCFirstPassageChernoffAndParamsBase.lean | Approved | 2026-12-26 -/
