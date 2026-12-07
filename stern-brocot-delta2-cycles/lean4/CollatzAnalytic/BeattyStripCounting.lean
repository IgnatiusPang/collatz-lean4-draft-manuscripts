/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzLean.ChristoffelCycles

/-!
# 1D Beatty Strip Word Counting & Coprime Rational Grid (`BeattyStripCounting`)

Establishes the subshift-free, matrix-free 1D Beatty strip word-counting bound for
`α = Real.log 2 / Real.log 3` and strip widths `1 + δ'` (`0 ≤ δ' < 1`):

1. **`dirichlet_coprime_approx_log2_div_log3`:**
   By Dirichlet `Q`-bin pigeonhole and `{2, 3}`-parity irrationality of `Real.log 2 / Real.log 3`,
   for every `Q_min : ℕ` there exist coprime `p, q : ℕ` with `Q_min < q` and
   `|(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≤ 1 / (q : ℝ)`.
2. **`beatty_strip_word_finset_card_bound`:**
   For any shift `a : ℝ`, width excess `0 ≤ δ' < 1`, coprime `(p, q)` (`1 ≤ q`) with
   `|(q : ℝ) * α - (p : ℝ)| ≤ 1 / (q : ℝ)`, and length `n : ℕ`, all binary words `u` of length `n`
   whose prefix discrepancies `shortcutOnes (u.take j) - j * α` stay in `[a, a + 1 + δ']` belong to
   a `Finset (List Bool)` of cardinality `≤ 2 ^ ((n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3))`.
-/

namespace CollatzAnalytic.StripEntropySpreadThreshold

open scoped BigOperators
open CollatzLean

/-- Prefix trajectory confinement in the 1D Beatty strip `[a, a + 1 + δ']` of slope `α`. -/
def inBeattyStrip (α a δ' : ℝ) (u : List Bool) : Prop :=
  ∀ j ≤ u.length,
    a ≤ (shortcutOnes (u.take j) : ℝ) - (j : ℝ) * α ∧
      (shortcutOnes (u.take j) : ℝ) - (j : ℝ) * α ≤ a + 1 + δ'

/-! ## 1. Irrationality & Arbitrarily Fine Coprime Dirichlet Approximations -/

private lemma beattyStrip_irrational_gap (q p : ℕ) (hq : 1 ≤ q) :
    |(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≠ 0 := by
  intro hz
  have heq : (q : ℝ) * (Real.log 2 / Real.log 3) = (p : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hz)
  have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmul : (q : ℝ) * Real.log 2 = (p : ℝ) * Real.log 3 := by
    calc (q : ℝ) * Real.log 2
        = (q : ℝ) * (Real.log 2 / Real.log 3) * Real.log 3 := by field_simp [hlog3_ne]
      _ = (p : ℝ) * Real.log 3 := by rw [heq]
  have hexp := congrArg Real.exp hmul
  rw [Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
  have hnat : 2 ^ q = 3 ^ p := by exact_mod_cast hexp
  have h2_mod : 2 ^ q % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have h3_mod : 3 ^ p % 2 = 1 := by simp [Nat.pow_mod]
  omega

private lemma beattyStrip_dirichlet_pair_of_Q (α : ℝ) (hα0 : 0 < α) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime p q ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := by
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let bin : ℕ → ℕ := fun k => ⌊(Q : ℝ) * Int.fract ((k : ℝ) * α)⌋₊
  have hmaps : ∀ k ∈ Finset.range (Q + 1), bin k ∈ Finset.range Q := by
    intro k _
    refine Finset.mem_range.mpr ?_
    dsimp [bin]
    rw [Nat.floor_lt (mul_nonneg hQR.le (Int.fract_nonneg _))]
    calc (Q : ℝ) * Int.fract ((k : ℝ) * α)
        < (Q : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hQR
      _ = (Q : ℝ) := mul_one _
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨k₁, hk1, k₂, hk2, hne, hbin_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hordered : ∃ i j : ℕ, i < j ∧ j ≤ Q ∧ bin i = bin j := by
    have hk1_lt := Finset.mem_range.mp hk1
    have hk2_lt := Finset.mem_range.mp hk2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact ⟨k₁, k₂, hlt, by omega, hbin_eq⟩
    · exact absurd rfl hne
    · exact ⟨k₂, k₁, hgt, by omega, hbin_eq.symm⟩
  obtain ⟨i, j, hij, hjQ, hb_eq⟩ := hordered
  set q₀ := j - i
  have hq0_pos : 1 ≤ q₀ := by omega
  have hq0_le : q₀ ≤ Q := by omega
  have hijR : (i : ℝ) * α ≤ (j : ℝ) * α :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij.le) hα0.le
  set p_z : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hpz_nn : 0 ≤ p_z := sub_nonneg.mpr (Int.floor_mono hijR)
  set p₀ : ℕ := p_z.toNat
  have hp0_R : (p₀ : ℝ) = (⌊(j : ℝ) * α⌋ : ℝ) - (⌊(i : ℝ) * α⌋ : ℝ) := by
    have hZ : (p₀ : ℤ) = p_z := Int.toNat_of_nonneg hpz_nn
    have hR : (p₀ : ℝ) = (p_z : ℝ) := by exact_mod_cast hZ
    rw [hR]; dsimp [p_z]; push_cast; ring
  have hq0_R : (q₀ : ℝ) = (j : ℝ) - (i : ℝ) := by
    dsimp [q₀]; rw [Nat.cast_sub hij.le]
  have hdiff_fract : (q₀ : ℝ) * α - (p₀ : ℝ) =
      Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
    rw [hq0_R, hp0_R, Int.fract, Int.fract]; ring
  have hQ_abs : (Q : ℝ) * |(q₀ : ℝ) * α - (p₀ : ℝ)| < 1 := by
    have h1_lo : (bin i : ℝ) ≤ (Q : ℝ) * Int.fract ((i : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQR.le (Int.fract_nonneg _))
    have h1_hi : (Q : ℝ) * Int.fract ((i : ℝ) * α) < (bin i : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : (bin i : ℝ) ≤ (Q : ℝ) * Int.fract ((j : ℝ) * α) := by
      rw [hb_eq]; exact Nat.floor_le (mul_nonneg hQR.le (Int.fract_nonneg _))
    have h2_hi : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (bin i : ℝ) + 1 := by
      rw [hb_eq]; exact Nat.lt_floor_add_one _
    rw [← abs_of_pos hQR, ← abs_mul, hdiff_fract, mul_sub, abs_lt]
    constructor <;> linarith
  set g := Nat.gcd p₀ q₀
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega))
  set p := p₀ / g
  set q := q₀ / g
  have hgp : g * p = p₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₀ q₀)
  have hgq : g * q = q₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₀ q₀)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.gcd_le_right p₀ (by omega)) hg_pos
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q₀ g) hq0_le
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨p, q, hq_pos, hq_le, hcop, ?_⟩
  rw [lt_div_iff₀ hQR]
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hscale : (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| = |(q₀ : ℝ) * α - (p₀ : ℝ)| := by
    have hgpR : (g : ℝ) * (p : ℝ) = (p₀ : ℝ) := by exact_mod_cast hgp
    have hgqR : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by exact_mod_cast hgq
    rw [← abs_of_pos (by linarith : (0 : ℝ) < (g : ℝ)), ← abs_mul]
    congr 1
    calc (g : ℝ) * ((q : ℝ) * α - (p : ℝ))
        = ((g : ℝ) * (q : ℝ)) * α - (g : ℝ) * (p : ℝ) := by ring
      _ = (q₀ : ℝ) * α - (p₀ : ℝ) := by rw [hgqR, hgpR]
  have hle_g : |(q : ℝ) * α - (p : ℝ)| ≤ (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| := by
    have hnn : 0 ≤ |(q : ℝ) * α - (p : ℝ)| := abs_nonneg _
    nlinarith
  rw [hscale] at hle_g
  calc |(q : ℝ) * α - (p : ℝ)| * (Q : ℝ)
      ≤ |(q₀ : ℝ) * α - (p₀ : ℝ)| * (Q : ℝ) := mul_le_mul_of_nonneg_right hle_g hQR.le
    _ = (Q : ℝ) * |(q₀ : ℝ) * α - (p₀ : ℝ)| := mul_comm _ _
    _ < 1 := hQ_abs

/-- Arbitrarily fine coprime Dirichlet approximations to `α = Real.log 2 / Real.log 3`. -/
theorem dirichlet_coprime_approx_log2_div_log3 (Q_min : ℕ) :
    ∃ p q : ℕ, Q_min < q ∧ Nat.Coprime p q ∧
      |(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≤ 1 / (q : ℝ) := by
  set α : ℝ := Real.log 2 / Real.log 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα0 : 0 < α := div_pos hlog2 hlog3
  have hα1 : α < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  let F_pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 (Q_min + 1)) ×ˢ (Finset.range (Q_min + 2))
  have hne_F : F_pairs.Nonempty :=
    ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_range.mpr (by omega)⟩⟩
  obtain ⟨qp_min, hqp_mem, hqp_min⟩ :=
    F_pairs.exists_min_image (fun qp => |(qp.1 : ℝ) * α - (qp.2 : ℝ)|) hne_F
  have hq_min_ge1 : 1 ≤ qp_min.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hqp_mem).1).1
  set μ : ℝ := min 1 |(qp_min.1 : ℝ) * α - (qp_min.2 : ℝ)|
  have hμ_pos : 0 < μ :=
    lt_min zero_lt_one (lt_of_le_of_ne (abs_nonneg _)
      (Ne.symm (beattyStrip_irrational_gap qp_min.1 qp_min.2 hq_min_ge1)))
  have hμ_lb : ∀ q' p' : ℕ, 1 ≤ q' → q' ≤ Q_min → μ ≤ |(q' : ℝ) * α - (p' : ℝ)| := by
    intro q' p' hq1 hq_le
    by_cases hp_le : p' ≤ Q_min + 1
    · have hmem : (q', p') ∈ F_pairs := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq1, by omega⟩, Finset.mem_range.mpr (by omega)⟩
      exact le_trans (min_le_right _ _) (hqp_min (q', p') hmem)
    · have h1 : (q' : ℝ) * α ≤ (Q_min : ℝ) := by
        have hqR : (q' : ℝ) ≤ (Q_min : ℝ) := by exact_mod_cast hq_le
        calc (q' : ℝ) * α ≤ (q' : ℝ) * 1 := mul_le_mul_of_nonneg_left hα1.le (Nat.cast_nonneg _)
          _ ≤ (Q_min : ℝ) := by linarith
      have h2 : (Q_min : ℝ) + 2 ≤ (p' : ℝ) := by exact_mod_cast (by omega : Q_min + 2 ≤ p')
      have habs : 1 ≤ |(q' : ℝ) * α - (p' : ℝ)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      exact le_trans (min_le_left _ _) habs
  obtain ⟨Q_0, hQ0_ge⟩ := exists_nat_ge (1 / μ + 2)
  set Q := max Q_0 1
  have hQ_pos : 1 ≤ Q := le_max_right _ _
  have hQ_gt : 1 / μ < (Q : ℝ) := by
    have h1 : 1 / μ + 2 ≤ (Q : ℝ) := le_trans hQ0_ge (by exact_mod_cast le_max_left _ _)
    linarith
  obtain ⟨p, q, hq1, hqQ, hcop, hlt_Q⟩ := beattyStrip_dirichlet_pair_of_Q α hα0 Q hQ_pos
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have h1Q_lt_μ : 1 / (Q : ℝ) < μ := (div_lt_iff₀ hQR).mpr ((div_lt_iff₀ hμ_pos).mp hQ_gt |>.trans_eq (mul_comm _ _))
  have hq_gt : Q_min < q := by
    by_contra hle
    have hlb := hμ_lb q p hq1 (Nat.not_lt.mp hle)
    linarith
  have h1Q_le_1q : 1 / (Q : ℝ) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le hqR_pos (by exact_mod_cast hqQ)
  exact ⟨p, q, hq_gt, hcop, le_trans hlt_Q.le h1Q_le_1q⟩

/-! ## 2. Ambiguous Index Counting & Strip Word Cardinality Bound -/

private def beattyAllBoolLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (beattyAllBoolLists n).biUnion (fun l => {false :: l, true :: l})

private lemma beatty_mem_allBoolLists :
    ∀ (n : ℕ) (u : List Bool), u.length = n → u ∈ beattyAllBoolLists n
  | 0, u, hu => by simp [List.eq_nil_of_length_eq_zero hu, beattyAllBoolLists]
  | n + 1, [], hu => by simp at hu
  | n + 1, b :: us, hu => by
      simp only [List.length_cons, add_left_inj] at hu
      rw [beattyAllBoolLists, Finset.mem_biUnion]
      refine ⟨us, beatty_mem_allBoolLists n us hu, ?_⟩
      cases b <;> simp

private lemma beatty_length_of_mem_allBoolLists :
    ∀ (n : ℕ) (u : List Bool), u ∈ beattyAllBoolLists n → u.length = n
  | 0, u, hm => by simp [beattyAllBoolLists] at hm; simp [hm]
  | n + 1, u, hm => by
      simp only [beattyAllBoolLists, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with ⟨l, hl, rfl | rfl⟩ <;> simp [beatty_length_of_mem_allBoolLists n l hl]

private lemma beatty_eq_of_take_shortcutOnes :
    ∀ (n : ℕ) (u v : List Bool), u.length = n → v.length = n →
      (∀ j ∈ Finset.Icc 1 n, shortcutOnes (u.take j) = shortcutOnes (v.take j)) → u = v
  | 0, u, v, hu, hv, _ => by
      rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
  | n + 1, [], _, hu, _, _ => by simp at hu
  | n + 1, _ :: _, [], _, hv, _ => by simp at hv
  | n + 1, bu :: us, bv :: vs, hu, hv, h => by
      simp only [List.length_cons, add_left_inj] at hu hv
      have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      simp only [List.take_succ_cons, List.take_zero, shortcutOnes] at h1
      have hhead : bu = bv := by cases bu <;> cases bv <;> simp_all
      subst hhead
      congr 1
      refine beatty_eq_of_take_shortcutOnes n us vs hu hv fun k hk => ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hsucc := h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [List.take_succ_cons, shortcutOnes] at hsucc
      omega

private lemma beatty_int_in_strip_dichotomy (L δ' : ℝ) (m : ℤ)
    (_hδ0 : 0 ≤ δ') (hδ1 : δ' < 1)
    (hlo : L ≤ (m : ℝ)) (hhi : (m : ℝ) ≤ L + 1 + δ') :
    let k₀ : ℤ := -⌊-L⌋
    (m = k₀ ∨ m = k₀ + 1) ∧ (m = k₀ + 1 → Int.fract (-L) ≤ δ') := by
  intro k₀
  have hk0_R : (k₀ : ℝ) = -(⌊-L⌋ : ℝ) := by dsimp [k₀]; push_cast; rfl
  have hfl_le : (⌊-L⌋ : ℝ) ≤ -L := Int.floor_le (-L)
  have hlt_fl : -L < (⌊-L⌋ : ℝ) + 1 := Int.lt_floor_add_one (-L)
  have hk0_sub1_lt : ((k₀ - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
  have hk0_le_m : k₀ ≤ m := by
    have hlt_z : k₀ - 1 < m := by exact_mod_cast hk0_sub1_lt
    omega
  have hm_lt_k0_2 : (m : ℝ) < ((k₀ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hm_le_k0_1 : m < k₀ + 2 := by exact_mod_cast hm_lt_k0_2
  refine ⟨by omega, fun hm_eq => ?_⟩
  have hmR : (m : ℝ) = -(⌊-L⌋ : ℝ) + 1 := by rw [hm_eq]; push_cast; linarith
  rw [Int.fract]
  linarith

private lemma beatty_block_ambig_card_le (α θ₀ δ' : ℝ) (p q : ℕ)
    (_hδ0 : 0 ≤ δ') (hq1 : 1 ≤ q) (hcop : Nat.Coprime p q)
    (happrox : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / (q : ℝ)) :
    ((Finset.range q).filter (fun r : ℕ => Int.fract (θ₀ - (r : ℝ) * α) ≤ δ')).card ≤
      ⌊(q : ℝ) * δ'⌋₊ + 3 := by
  classical
  set R_set := (Finset.range q).filter (fun r : ℕ => Int.fract (θ₀ - (r : ℝ) * α) ≤ δ')
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let kFn : ℕ → ℤ := fun r => ⌊θ₀ - (r : ℝ) * α⌋
  let NFn : ℕ → ℤ := fun r => (q : ℤ) * kFn r + (r : ℤ) * (p : ℤ)
  set A_blk : ℝ := (q : ℝ) * θ₀ - (q : ℝ) * δ' - 1
  set m_base : ℤ := ⌈A_blk⌉
  let idxFn : ℕ → ℕ := fun r => (NFn r - m_base).toNat
  have hN_bounds : ∀ r ∈ R_set, A_blk ≤ (NFn r : ℝ) ∧ (NFn r : ℝ) ≤ A_blk + ((q : ℝ) * δ' + 2) := by
    intro r hr
    have hrf := Finset.mem_filter.mp hr
    have hr_lt : r < q := Finset.mem_range.mp hrf.1
    have hfr_nn : 0 ≤ (θ₀ - (r : ℝ) * α) - (kFn r : ℝ) := Int.fract_nonneg _
    have hfr_le : (θ₀ - (r : ℝ) * α) - (kFn r : ℝ) ≤ δ' := hrf.2
    have hmul_lo : (q : ℝ) * (kFn r : ℝ) ≤ (q : ℝ) * θ₀ - (r : ℝ) * ((q : ℝ) * α) := by nlinarith
    have hmul_hi : (q : ℝ) * θ₀ - (r : ℝ) * ((q : ℝ) * α) ≤
        (q : ℝ) * (kFn r : ℝ) + (q : ℝ) * δ' := by nlinarith
    have herr_abs : |(r : ℝ) * ((q : ℝ) * α - (p : ℝ))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_lt.le
      calc (r : ℝ) * |(q : ℝ) * α - (p : ℝ)|
          ≤ (q : ℝ) * (1 / (q : ℝ)) := mul_le_mul hr_le happrox (abs_nonneg _) hqR_pos.le
        _ = 1 := mul_one_div_cancel hqR_pos.ne'
    have herr_lo := (abs_le.mp herr_abs).1
    have herr_hi := (abs_le.mp herr_abs).2
    have hNR : (NFn r : ℝ) = (q : ℝ) * (kFn r : ℝ) + (r : ℝ) * (p : ℝ) := by
      dsimp [NFn]; push_cast; ring
    have hsplit : (r : ℝ) * ((q : ℝ) * α) =
        (r : ℝ) * (p : ℝ) + (r : ℝ) * ((q : ℝ) * α - (p : ℝ)) := by ring
    dsimp [A_blk]
    constructor <;> linarith
  have hmaps : Set.MapsTo idxFn (R_set : Set ℕ) (Finset.range (⌊(q : ℝ) * δ'⌋₊ + 3) : Set ℕ) := by
    intro r hr
    obtain ⟨hlo, hhi⟩ := hN_bounds r hr
    have hm_le : m_base ≤ NFn r := Int.ceil_le.mpr hlo
    have hsub_nn : 0 ≤ NFn r - m_base := sub_nonneg.mpr hm_le
    have hbase_ge : A_blk ≤ (m_base : ℝ) := Int.le_ceil A_blk
    have hidx_R : (idxFn r : ℝ) ≤ (q : ℝ) * δ' + 2 := by
      have hZ : (idxFn r : ℤ) = NFn r - m_base := Int.toNat_of_nonneg hsub_nn
      have hR : (idxFn r : ℝ) = (NFn r : ℝ) - (m_base : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hZ; push_cast at this; exact this
      linarith
    have hlt_fl : (q : ℝ) * δ' < (⌊(q : ℝ) * δ'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_R : (idxFn r : ℝ) < ((⌊(q : ℝ) * δ'⌋₊ + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact Finset.mem_range.mpr (by exact_mod_cast hlt_R)
  have hinj : Set.InjOn idxFn (R_set : Set ℕ) := by
    intro r₁ hr1 r₂ hr2 heq_idx
    have hm1 : m_base ≤ NFn r₁ := Int.ceil_le.mpr (hN_bounds r₁ hr1).1
    have hm2 : m_base ≤ NFn r₂ := Int.ceil_le.mpr (hN_bounds r₂ hr2).1
    have hN_eq : NFn r₁ = NFn r₂ := by
      have h1 : (idxFn r₁ : ℤ) = NFn r₁ - m_base := Int.toNat_of_nonneg (sub_nonneg.mpr hm1)
      have h2 : (idxFn r₂ : ℤ) = NFn r₂ - m_base := Int.toNat_of_nonneg (sub_nonneg.mpr hm2)
      omega
    have hdvd_prod : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (p : ℤ) := by
      refine ⟨kFn r₂ - kFn r₁, ?_⟩
      dsimp [NFn] at hN_eq; linarith
    have hdvd_diff : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) :=
      (hcop.symm.isCoprime).dvd_of_dvd_mul_right hdvd_prod
    have hr1_lt : r₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
    have hr2_lt : r₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
    rcases hdvd_diff with ⟨c_q, hcq⟩
    rcases lt_trichotomy c_q 0 with hneg | rfl | hpos
    · have : (q : ℤ) * c_q ≤ -(q : ℤ) := by nlinarith
      omega
    · omega
    · have : (q : ℤ) ≤ (q : ℤ) * c_q := by nlinarith
      omega
  simpa using Finset.card_le_card_of_injOn idxFn hmaps hinj

/-- **1D Beatty Strip Word Counting Theorem:**
For any shift `a : ℝ`, `0 ≤ δ' < 1`, coprime `(p, q)` (`1 ≤ q`) with
`|(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≤ 1 / (q : ℝ)`, and `n : ℕ`, there exists
`F_strip : Finset (List Bool)` containing every length-`n` binary word in `inBeattyStrip` with
`F_strip.card ≤ 2 ^ ((n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3))`. -/
theorem beatty_strip_word_finset_card_bound (a δ' : ℝ) (p q n : ℕ)
    (hδ0 : 0 ≤ δ') (hδ1 : δ' < 1) (hq1 : 1 ≤ q) (hcop : Nat.Coprime p q)
    (happrox : |(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≤ 1 / (q : ℝ)) :
    ∃ F_strip : Finset (List Bool),
      (∀ u : List Bool, u.length = n →
        inBeattyStrip (Real.log 2 / Real.log 3) a δ' u → u ∈ F_strip) ∧
      F_strip.card ≤ 2 ^ ((n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3)) := by
  classical
  set α : ℝ := Real.log 2 / Real.log 3
  let F_strip := (beattyAllBoolLists n).filter (fun u => inBeattyStrip α a δ' u)
  let J_ambig : Finset ℕ := (Finset.Icc 1 n).filter (fun j : ℕ => Int.fract (-(a + (j : ℝ) * α)) ≤ δ')
  let toSub : List Bool → Finset ℕ := fun u =>
    J_ambig.filter (fun j : ℕ => (shortcutOnes (u.take j) : ℤ) = -⌊-(a + (j : ℝ) * α)⌋ + 1)
  have hmaps_pow : Set.MapsTo toSub (F_strip : Set (List Bool)) (J_ambig.powerset : Set (Finset ℕ)) := by
    intro u _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hinj_pow : Set.InjOn toSub (F_strip : Set (List Bool)) := by
    intro u hu v hv heq_sub
    have huf := Finset.mem_filter.mp hu
    have hvf := Finset.mem_filter.mp hv
    have hu_len : u.length = n := beatty_length_of_mem_allBoolLists n u huf.1
    have hv_len : v.length = n := beatty_length_of_mem_allBoolLists n v hvf.1
    refine beatty_eq_of_take_shortcutOnes n u v hu_len hv_len fun j hj => ?_
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hu_j := huf.2 j (by rw [hu_len]; exact hj_le)
    have hv_j := hvf.2 j (by rw [hv_len]; exact hj_le)
    set L := a + (j : ℝ) * α
    have hdu := beatty_int_in_strip_dichotomy L δ' (shortcutOnes (u.take j)) hδ0 hδ1
      (by push_cast; linarith [hu_j.1]) (by push_cast; linarith [hu_j.2])
    have hdv := beatty_int_in_strip_dichotomy L δ' (shortcutOnes (v.take j)) hδ0 hδ1
      (by push_cast; linarith [hv_j.1]) (by push_cast; linarith [hv_j.2])
    dsimp only at hdu hdv
    by_cases hj_amb : j ∈ J_ambig
    · have hiff : j ∈ toSub u ↔ j ∈ toSub v := by rw [heq_sub]
      simp only [toSub, Finset.mem_filter] at hiff
      have hiff' : (shortcutOnes (u.take j) : ℤ) = -⌊-L⌋ + 1 ↔
          (shortcutOnes (v.take j) : ℤ) = -⌊-L⌋ + 1 :=
        ⟨fun h => (hiff.mp ⟨hj_amb, h⟩).2, fun h => (hiff.mpr ⟨hj_amb, h⟩).2⟩
      omega
    · have hnu : (shortcutOnes (u.take j) : ℤ) ≠ -⌊-L⌋ + 1 := fun h1 =>
        hj_amb (Finset.mem_filter.mpr ⟨hj, hdu.2 h1⟩)
      have hnv : (shortcutOnes (v.take j) : ℤ) ≠ -⌊-L⌋ + 1 := fun h1 =>
        hj_amb (Finset.mem_filter.mpr ⟨hj, hdv.2 h1⟩)
      omega
  have hcard_F : F_strip.card ≤ 2 ^ J_ambig.card := by
    calc F_strip.card ≤ J_ambig.powerset.card :=
          Finset.card_le_card_of_injOn toSub hmaps_pow hinj_pow
      _ = 2 ^ J_ambig.card := Finset.card_powerset J_ambig
  have hJ_cov : J_ambig ⊆ (Finset.range (n / q + 1)).biUnion
      (fun b : ℕ => (Finset.range q).image (fun r : ℕ => b * q + 1 + r) ∩ J_ambig) := by
    intro j hj
    have hj_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    set b := (j - 1) / q
    have hb_lt : b < n / q + 1 := by
      have hle : (j - 1) / q ≤ n / q := Nat.div_le_div_right (c := q) (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb_lt, Finset.mem_inter.mpr ⟨?_, hj⟩⟩
    refine Finset.mem_image.mpr ⟨(j - 1) % q, Finset.mem_range.mpr (Nat.mod_lt _ hq1), ?_⟩
    have hdm := Nat.div_add_mod (j - 1) q
    dsimp only [b]
    have : q * ((j - 1) / q) = ((j - 1) / q) * q := mul_comm _ _
    omega
  have hblk_le : ∀ b ∈ Finset.range (n / q + 1),
      ((Finset.range q).image (fun r : ℕ => b * q + 1 + r) ∩ J_ambig).card ≤
        ⌊(q : ℝ) * δ'⌋₊ + 3 := by
    intro b _
    set S_b := (Finset.range q).image (fun r : ℕ => b * q + 1 + r) ∩ J_ambig
    set R_b := (Finset.range q).filter
      (fun r : ℕ => Int.fract (-(a + ((b * q + 1 : ℕ) : ℝ) * α) - (r : ℝ) * α) ≤ δ')
    have hsub_img : S_b ⊆ R_b.image (fun r : ℕ => b * q + 1 + r) := by
      intro j hj
      rcases Finset.mem_inter.mp hj with ⟨himg, hjJ⟩
      rcases Finset.mem_image.mp himg with ⟨r, hrq, rfl⟩
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrq, ?_⟩, rfl⟩
      have hfr := (Finset.mem_filter.mp hjJ).2
      have heq_arg : -(a + ((b * q + 1 + r : ℕ) : ℝ) * α) =
          -(a + ((b * q + 1 : ℕ) : ℝ) * α) - (r : ℝ) * α := by push_cast; ring
      rwa [← heq_arg]
    calc S_b.card ≤ (R_b.image (fun r : ℕ => b * q + 1 + r)).card := Finset.card_le_card hsub_img
      _ ≤ R_b.card := Finset.card_image_le
      _ ≤ ⌊(q : ℝ) * δ'⌋₊ + 3 :=
          beatty_block_ambig_card_le α (-(a + ((b * q + 1 : ℕ) : ℝ) * α)) δ' p q hδ0 hq1 hcop happrox
  have hJ_card : J_ambig.card ≤ (n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3) := by
    calc J_ambig.card
        ≤ ((Finset.range (n / q + 1)).biUnion
            (fun b : ℕ => (Finset.range q).image (fun r : ℕ => b * q + 1 + r) ∩ J_ambig)).card :=
          Finset.card_le_card hJ_cov
      _ ≤ ∑ b ∈ Finset.range (n / q + 1),
            ((Finset.range q).image (fun r : ℕ => b * q + 1 + r) ∩ J_ambig).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Finset.range (n / q + 1), (⌊(q : ℝ) * δ'⌋₊ + 3) := Finset.sum_le_sum hblk_le
      _ = (n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3) := by simp
  refine ⟨F_strip, ?_, le_trans hcard_F (Nat.pow_le_pow_right (by decide) hJ_card)⟩
  intro u hu hstrip
  exact Finset.mem_filter.mpr ⟨beatty_mem_allBoolLists n u hu, hstrip⟩

end CollatzAnalytic.StripEntropySpreadThreshold

/- APAF Bioinformatics | BeattyStripCounting.lean | Approved | 2026-12-07 -/
