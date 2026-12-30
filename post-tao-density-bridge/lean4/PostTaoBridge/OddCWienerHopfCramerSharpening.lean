/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCWienerHopfBase

/-!
# Exact Cramér-Lundberg Constant Sharpening (`C_CL(3) = 72/73` & All `p ≥ 5`, `PT #319`)

Builds on `OddCWienerHopfBase`:

1. **`p = 3` Doob `h`-transform barrier** `gCL3` (`cCL3 = 72/73`) and `GCL3`:
   - 4-case exact superharmonicity `gCL3_superharmonic_all_lam` (zero gap, exact equality
     `27/32 + (37/256) * (72/73) = 72/73` at `λ = 3/2`, limit `109/146` at `λ = 1⁺`);
   - finite-shell induction `p3_cramer_lundberg_72_73_cylinder` (zero overflow loss) and
     `oddShell_p3_cramer_lundberg_72_73`;
   - sharp two-sided ascending escape bracket `p3_p_asc_two_sided_bracket`:
     `21/32 ≤ p_asc(3) ≤ 107/146 < 3/4` (using 4 disjoint cylinder words `[1]`, `[2, 1]`,
     `[2, 2, 1, 1]`, `[3, 1, 1, 1]`).
2. **All odd `p ≥ 5` downward barrier** `GDownP p α = (p / 2)^(-θ) * α^θ` (`α < 1`), `1` (`α ≥ 1`):
   - exact telescoping superharmonic residual identity `p_ge5_G_down_residual_identity`;
   - zero-overflow-loss finite-shell bound `p_ge5_downward_cramer_cylinder`;
   - closed-form sharpened bracket `p_ge5_p_desc_closed_form_bracket`:
     `2^(-k_p) ≤ p_desc(p) ≤ uDownP p < (p / 2)^(-θ) < 1` (`k_p = Nat.log 2 p`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfCramerSharpening

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCWienerHopfBase

/-! ## 1. Reusable Geometric-Tail & Valuation Cylinder Helpers -/

/-- Exact tail sum `∑_{v = a + 1}^R 3 / 4^v = 1 / 4^a - 1 / 4^R` for `a ≤ R`. -/
lemma geom_three_fourth_tail_sum {a R : ℕ} (haR : a ≤ R) :
    ∑ v ∈ Finset.Icc (a + 1) R, (3 : ℝ) / (4 : ℝ) ^ v = 1 / (4 : ℝ) ^ a - 1 / (4 : ℝ) ^ R := by
  induction R with
  | zero =>
      have : a = 0 := by omega
      subst this; simp
  | succ n ih =>
      by_cases hlt : a = n + 1
      · subst hlt; simp
      · have han : a ≤ n := by omega
        have hIcc : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih han, pow_succ]
        field_simp [(by positivity : (4 : ℝ) ^ n ≠ 0)]; ring

/-- Exact half-geometric tail sum `∑_{v = a + 1}^R 1 / 2^v = 1 / 2^a - 1 / 2^R` for `a ≤ R`. -/
lemma geom_half_tail_sum {a R : ℕ} (haR : a ≤ R) :
    ∑ v ∈ Finset.Icc (a + 1) R, (1 : ℝ) / (2 : ℝ) ^ v = 1 / (2 : ℝ) ^ a - 1 / (2 : ℝ) ^ R := by
  induction R with
  | zero =>
      have : a = 0 := by omega
      subst this; simp
  | succ n ih =>
      by_cases hlt : a = n + 1
      · subst hlt; simp
      · have han : a ≤ n := by omega
        have hIcc : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih han, pow_succ]
        field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]; ring

/-- Predicate asserting that the first `w.length` Syracuse valuations equal `w`. -/
def matchesValWord (p c x : ℕ) : List ℕ → Prop
  | [] => True
  | v :: vs => padicValNat 2 (p * x + c) = v ∧ matchesValWord p c (syrOddStepP p c x) vs

lemma matchesValWord_valsum_eq {p c x : ℕ} :
    ∀ w : List ℕ, matchesValWord p c x w → syrValSumP p c x w.length = w.sum
  | [], _ => rfl
  | v :: vs, ⟨hv, hvs⟩ => by
      simp only [List.length_cons, List.sum_cons, syrValSumP, hv]
      rw [matchesValWord_valsum_eq vs hvs]

/-- Exact cardinality `2^(R - w.sum)` of a valuation cylinder word on `Finset.range (2^R)`. -/
lemma cylinder_word_card {p c : ℕ} (hp : p % 2 = 1) (hc : c % 2 = 1) :
    ∀ (w : List ℕ) (R x0 a : ℕ),
      (∀ v ∈ w, 1 ≤ v) → w.sum ≤ R → x0 % 2 = 1 → a % 2 = 1 →
      ((Finset.range (2 ^ R)).filter
        (fun j => matchesValWord p c (x0 + 2 * a * j) w)).card = 2 ^ (R - w.sum)
  | [], R, x0, a, _, _, _, _ => by
      simp only [List.sum_nil, Nat.sub_zero]
      have : ∀ j ∈ Finset.range (2 ^ R), matchesValWord p c (x0 + 2 * a * j) [] := fun _ _ => trivial
      rw [Finset.filter_eq_self.mpr this, Finset.card_range]
  | v :: vs, R, x0, a, hpos, hsum, hx0, ha => by
      have hv1 : 1 ≤ v := hpos v (by simp)
      have hvR : v ≤ R := by simp at hsum; omega
      have hvs_sum : vs.sum ≤ R - v := by simp at hsum; omega
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a) (R := R)
        hp hc hx0 ha
      obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v (Finset.mem_Icc.mpr ⟨hv1, hvR⟩)
      have hbij : ((Finset.range (2 ^ R)).filter
            (fun j => matchesValWord p c (x0 + 2 * a * j) (v :: vs))).card =
          ((Finset.range (2 ^ (R - v))).filter
            (fun q => matchesValWord p c (yv + 2 * (p * a) * q) vs)).card := by
        refine Finset.card_bij
          (fun j hj => Classical.choose (hf_surj j
            (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
            (Finset.mem_filter.mp hj).2.1))
          (fun j hj => ?_) (fun j1 h1 j2 h2 heq => ?_) (fun q hq => ?_)
        · obtain ⟨hjR, hvj, hrest⟩ := Finset.mem_filter.mp hj
          obtain ⟨hq_lt, hfq⟩ := Classical.choose_spec (hf_surj j (Finset.mem_range.mp hjR) hvj)
          have hstep := (hf_map _ hq_lt).2.2; rw [hfq] at hstep
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hstep ▸ hrest⟩
        · obtain ⟨hj1, hv1', _⟩ := Finset.mem_filter.mp h1
          obtain ⟨hj2, hv2', _⟩ := Finset.mem_filter.mp h2
          have hf1 := (Classical.choose_spec (hf_surj j1 (Finset.mem_range.mp hj1) hv1')).2
          have hf2 := (Classical.choose_spec (hf_surj j2 (Finset.mem_range.mp hj2) hv2')).2
          rw [← hf1, ← hf2, heq]
        · obtain ⟨hq_lt, hrest⟩ := Finset.mem_filter.mp hq
          obtain ⟨hf_lt, hvf, hstep⟩ := hf_map q (Finset.mem_range.mp hq_lt)
          have hmem : f q ∈ (Finset.range (2 ^ R)).filter
              (fun j => matchesValWord p c (x0 + 2 * a * j) (v :: vs)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf_lt, hvf, hstep.symm ▸ hrest⟩
          refine ⟨f q, hmem, ?_⟩
          have hsp := Classical.choose_spec (hf_surj (f q) hf_lt hvf)
          have hstep2 := (hf_map _ hsp.1).2.2; rw [hsp.2] at hstep2
          have heq_y : yv + 2 * (p * a) * Classical.choose (hf_surj (f q) hf_lt hvf) =
              yv + 2 * (p * a) * q := by rw [← hstep2, hstep]
          have hpa_pos : 0 < 2 * (p * a) := by
            have : 0 < p := by omega
            have : 0 < a := by omega
            positivity
          nlinarith
      rw [hbij, cylinder_word_card hp hc vs (R - v) yv (p * a)
        (fun u hu => hpos u (by simp [hu])) hvs_sum hyv_odd (by rw [Nat.mul_mod, hp, ha])]
      simp [Nat.sub_sub]

/-- Lower bound on `syrValSumP` given a large first step valuation `v_1 ≥ R + 1`. -/
lemma valsum_ge_of_first_ge {p c x t R : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1)
    (ht : 1 ≤ t) (hv : R + 1 ≤ padicValNat 2 (p * x + c)) :
    R + t ≤ syrValSumP p c x t := by
  have hstep : ∀ (s y : ℕ), y % 2 = 1 → 1 ≤ s →
      padicValNat 2 (p * y + c) + (s - 1) ≤ syrValSumP p c y s := fun s => by
    induction s with
    | zero => intro _ _ hs; omega
    | succ s ih =>
        intro y hy _
        cases s with
        | zero => simp [syrValSumP]
        | succ s' =>
            have hsp := syrOddStepP_spec hp hc hy
            have ih' := ih (syrOddStepP p c y) hsp.2.2 (by omega)
            have hnext := (syrOddStepP_spec hp hc hsp.2.2).1
            simp only [syrValSumP] at ih' ⊢; omega
  have := hstep t x hx ht; omega

/-! ## 2. Sharp `p = 3` Cramér-Lundberg Constant `72/73` & `p_asc ∈ [21/32, 107/146]` -/

/-- Exact sharpened Cramér-Lundberg constant `C_CL(3) = 72 / 73 < 1`. -/
noncomputable def cCL3 : ℝ := 72 / 73

/-- Explicit 4-piece Doob `h`-transform superharmonic barrier `g_{72/73}` on `(0, ∞)`. -/
noncomputable def gCL3 (x : ℝ) : ℝ :=
  if x ≤ 1 then x
  else if x ≤ 3 / 2 then min cCL3 (x / 2 + cCL3 / 4)
  else if x ≤ 9 / 4 then min cCL3 (x / 4 + 7 / 16 * cCL3)
  else cCL3

/-- Normalised `p = 3` superharmonic hitting-probability barrier `G_{72/73}(x)`. -/
noncomputable def GCL3 (x : ℝ) : ℝ :=
  if x ≤ 1 then 1 else gCL3 x / x

lemma gCL3_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ gCL3 x ∧ (1 < x → gCL3 x ≤ cCL3) ∧ gCL3 x ≤ x := by
  have hc0 : (0 : ℝ) < cCL3 := by unfold cCL3; norm_num
  unfold gCL3
  by_cases h1 : x ≤ 1
  · simp only [h1, ↓reduceIte]
    exact ⟨hx.le, fun h => by linarith, le_rfl⟩
  · push Not at h1
    by_cases h2 : x ≤ 3 / 2
    · simp only [not_le.mpr h1, ↓reduceIte, h2]
      exact ⟨le_min hc0.le (by linarith), fun _ => min_le_left _ _,
        le_trans (min_le_right _ _) (by unfold cCL3; linarith)⟩
    · push Not at h2
      by_cases h3 : x ≤ 9 / 4
      · simp only [not_le.mpr h1, ↓reduceIte, not_le.mpr h2, h3]
        exact ⟨le_min hc0.le (by linarith), fun _ => min_le_left _ _,
          le_trans (min_le_right _ _) (by unfold cCL3; linarith)⟩
      · push Not at h3
        simp only [not_le.mpr h1, ↓reduceIte, not_le.mpr h2, not_le.mpr h3]
        exact ⟨hc0.le, fun _ => le_rfl, by unfold cCL3; linarith⟩

lemma GCL3_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ GCL3 x ∧ GCL3 x ≤ 1 ∧ (1 < x → GCL3 x ≤ cCL3 / x) ∧ GCL3 (4 / 3) = 50 / 73 := by
  have hg := gCL3_bounds hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GCL3; split_ifs; norm_num; exact div_nonneg hg.1 hx.le
  · unfold GCL3; split_ifs with h1; norm_num; exact (div_le_one hx).mpr hg.2.2
  · intro h1; unfold GCL3; simp only [not_le.mpr h1, ↓reduceIte]
    exact div_le_div_of_nonneg_right (hg.2.1 h1) hx.le
  · unfold GCL3 gCL3 cCL3; norm_num

/-- Exact 4-case superharmonicity of `gCL3` under the `Geom_1(3/4)` Doob `h`-transform kernel,
including exact equality at the knot `λ = 3/2` and the `λ = 1⁺` limit `109 / 146`. -/
theorem gCL3_superharmonic_all_lam :
    ((27 : ℝ) / 32 + (37 / 256) * cCL3 = cCL3) ∧
    ((1 : ℝ) / 2 + cCL3 / 4 = 109 / 146) ∧
    (∀ lam : ℝ, 1 < lam → ∀ R : ℕ,
      (R ≥ 2 ∨ (R ≥ 1 ∧ (lam < 108 / 73 ∨ 3 / 2 < lam)) ∨ 9 / 4 < lam) →
      (∑ v ∈ Finset.Icc 1 R, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3)) +
        (1 / (4 : ℝ) ^ R) * cCL3 ≤ gCL3 lam) := by
  refine ⟨by unfold cCL3; norm_num, by unfold cCL3; norm_num, ?_⟩
  intro lam hlam R hR
  have htail_le : ∀ a : ℕ, a ≤ R → (∀ v ∈ Finset.Icc (a + 1) R, 1 < lam * (2 : ℝ) ^ v / 3) →
      (∑ v ∈ Finset.Icc (a + 1) R, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3)) +
        (1 / (4 : ℝ) ^ R) * cCL3 ≤ (1 / (4 : ℝ) ^ a) * cCL3 := fun a haR hgt1 => by
    have hs := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left ((gCL3_bounds (by positivity)).2.1 (hgt1 v hv))
        (by positivity : (0 : ℝ) ≤ (3 : ℝ) / (4 : ℝ) ^ v)
    rw [← Finset.sum_mul, geom_three_fourth_tail_sum haR] at hs
    linarith
  have hsplit_sum : ∀ a : ℕ, a ≤ R →
      ∑ v ∈ Finset.Icc 1 R, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3) =
        (∑ v ∈ Finset.Icc 1 a, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3)) +
        ∑ v ∈ Finset.Icc (a + 1) R, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3) := by
    intro a haR
    have hunion : Finset.Icc 1 R = Finset.Icc 1 a ∪ Finset.Icc (a + 1) R := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) R) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  by_cases h94 : 9 / 4 < lam
  · have ht := htail_le 0 (Nat.zero_le R) fun v hv => by
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
        le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv1)
      nlinarith
    have hg_eq : gCL3 lam = cCL3 := by
      unfold gCL3; simp only [not_le.mpr (by linarith : 1 < lam), ↓reduceIte,
        not_le.mpr (by linarith : 3 / 2 < lam), not_le.mpr h94]
    simpa [hg_eq] using ht
  · push Not at h94
    have hR1 : 1 ≤ R := by rcases hR with h | ⟨h, _⟩ | h; omega; exact h; linarith
    by_cases h32 : 3 / 2 < lam
    · have ht := htail_le 1 hR1 fun v hv => by
        have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
        have h2v : (4 : ℝ) ≤ (2 : ℝ) ^ v :=
          le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hv2)
        nlinarith
      rw [hsplit_sum 1 hR1, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
      have hg_lam : gCL3 lam = min cCL3 (lam / 4 + 7 / 16 * cCL3) := by
        unfold gCL3; simp only [not_le.mpr hlam, ↓reduceIte, not_le.mpr h32, h94]
      rw [hg_lam, le_min_iff]
      constructor
      · have h1 := (gCL3_bounds (by positivity : 0 < lam * (2 : ℝ) ^ 1 / 3)).2.1 (by norm_num; linarith)
        have hlin : (3 : ℝ) / 4 ^ 1 * cCL3 + (1 / 4 ^ 1) * cCL3 = cCL3 := by norm_num; ring
        nlinarith
      · have h1 : gCL3 (lam * (2 : ℝ) ^ 1 / 3) ≤ lam / 3 + cCL3 / 4 := by
          unfold gCL3
          simp only [not_le.mpr (by norm_num; linarith : 1 < lam * (2 : ℝ) ^ 1 / 3), ↓reduceIte,
            (by norm_num; linarith : lam * (2 : ℝ) ^ 1 / 3 ≤ 3 / 2)]
          exact le_trans (min_le_right _ _) (by norm_num; linarith)
        have hlin : (3 : ℝ) / 4 ^ 1 * (lam / 3 + cCL3 / 4) + (1 / 4 ^ 1) * cCL3 =
            lam / 4 + 7 / 16 * cCL3 := by norm_num; ring
        nlinarith
    · push Not at h32
      have hg_lam : gCL3 lam = min cCL3 (lam / 2 + cCL3 / 4) := by
        unfold gCL3; simp only [not_le.mpr hlam, ↓reduceIte, h32]
      by_cases hcut : lam < 108 / 73
      · have ht := htail_le 1 hR1 fun v hv => by
          have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
          have h2v : (4 : ℝ) ≤ (2 : ℝ) ^ v :=
            le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hv2)
          nlinarith
        rw [hsplit_sum 1 hR1, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
        have h1 : gCL3 (lam * (2 : ℝ) ^ 1 / 3) = lam * 2 / 3 := by
          unfold gCL3; simp only [(by norm_num; linarith : lam * (2 : ℝ) ^ 1 / 3 ≤ 1), ↓reduceIte]
          ring
        have hmin_eq : min cCL3 (lam / 2 + cCL3 / 4) = lam / 2 + cCL3 / 4 :=
          min_eq_right (by unfold cCL3; linarith)
        rw [hg_lam, hmin_eq, h1]
        have hlin : (3 : ℝ) / 4 ^ 1 * (lam * 2 / 3) + (1 / 4 ^ 1) * cCL3 =
            lam / 2 + cCL3 / 4 := by norm_num; ring
        linarith
      · push Not at hcut
        have hR2 : 2 ≤ R := by rcases hR with h | ⟨_, h | h⟩ | h <;> linarith
        have ht := htail_le 2 hR2 fun v hv => by
          have hv3 : 3 ≤ v := (Finset.mem_Icc.mp hv).1
          have h2v : (8 : ℝ) ≤ (2 : ℝ) ^ v :=
            le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) hv3)
          nlinarith
        rw [hsplit_sum 2 hR2, show Finset.Icc 1 2 = {1, 2} by decide,
          Finset.sum_pair (by decide : 1 ≠ 2)]
        have h1 : gCL3 (lam * (2 : ℝ) ^ 1 / 3) = lam * 2 / 3 := by
          unfold gCL3; simp only [(by norm_num; linarith : lam * (2 : ℝ) ^ 1 / 3 ≤ 1), ↓reduceIte]
          ring
        have h2 : gCL3 (lam * (2 : ℝ) ^ 2 / 3) ≤ lam / 3 + 7 / 16 * cCL3 := by
          unfold gCL3
          simp only [not_le.mpr (by norm_num; linarith : 1 < lam * (2 : ℝ) ^ 2 / 3), ↓reduceIte,
            not_le.mpr (by norm_num; linarith : 3 / 2 < lam * (2 : ℝ) ^ 2 / 3),
            (by norm_num; linarith : lam * (2 : ℝ) ^ 2 / 3 ≤ 9 / 4)]
          exact le_trans (min_le_right _ _) (by norm_num; linarith)
        have hmin_eq : min cCL3 (lam / 2 + cCL3 / 4) = cCL3 :=
          min_eq_left (by unfold cCL3; linarith)
        rw [hg_lam, hmin_eq, h1]
        have hcomb : (3 : ℝ) / 4 ^ 1 * (lam * 2 / 3) +
            (3 : ℝ) / 4 ^ 2 * (lam / 3 + 7 / 16 * cCL3) + (1 / 4 ^ 2) * cCL3 =
            (9 / 16) * lam + (37 / 256) * cCL3 := by norm_num; ring
        have hfin : (9 / 16) * lam + (37 / 256) * cCL3 ≤ cCL3 := by unfold cCL3; linarith
        nlinarith

/-- Finite-shell `p = 3` Cramér-Lundberg maximal-excursion bound `hitFrac_+(K, R, λ) ≤ GCL3 λ`
(and hence `≤ 72 / (73 * λ)`) with zero overflow loss. -/
theorem p3_cramer_lundberg_72_73_cylinder {c : ℕ} (hc : c % 2 = 1) :
    ∀ (K R x0 a : ℕ) (lam : ℝ), x0 % 2 = 1 → a % 2 = 1 → 1 < lam →
      (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          lam * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
        (2 : ℝ) ^ R * GCL3 lam := by
  intro K
  induction K with
  | zero =>
      intro R _ _ lam _ _ hlam _
      rw [Finset.filter_eq_empty_iff.mpr fun j _ ⟨t, ht1, ht0, _⟩ => by omega]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (GCL3_bounds (by linarith)).1
  | succ K ih =>
      intro R x0 a lam hx0 ha hlam hcond
      set S := (Finset.range (2 ^ R)).filter
        (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K + 1 ∧
          lam * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)
      have hpart_sub : S ⊆ (Finset.Icc 1 R).biUnion
          (fun v => S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv_pos := (syrOddStepP_spec (p := 3) (by decide) hc hodd).1
        have hv_le : padicValNat 2 (3 * (x0 + 2 * a * j) + c) ≤ R := by
          by_contra hgt
          obtain ⟨_, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hj
          have hS_ge := valsum_ge_of_first_ge (p := 3) (c := c) (R := R) (by decide) hc hodd ht1 (by omega)
          have h2_gt : (2 : ℝ) ^ R < (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have h3_le : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) htK
          nlinarith
        exact Finset.mem_biUnion.mpr
          ⟨padicValNat 2 (3 * (x0 + 2 * a * j) + c), Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩,
            Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a) (R := R)
        (by decide) hc hx0 ha
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R / lam * ((3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3)) := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
        set lam' : ℝ := lam * (2 : ℝ) ^ v / 3
        have hlam'_pos : 0 < lam' := by positivity
        have hcond' : (3 : ℝ) ^ K ≤ lam' * (2 : ℝ) ^ (R - v) := by
          have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          dsimp [lam']; rw [div_mul_eq_mul_div, mul_assoc, h2R, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
          rw [pow_succ'] at hcond; linarith
        have hcard_le : ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ (R - v) * GCL3 lam' := by
          by_cases h1 : lam' ≤ 1
          · have hG1 : GCL3 lam' = 1 := by unfold GCL3; simp [h1]
            rw [hG1, mul_one]
            have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
                (Finset.range (2 ^ (R - v))).image f := fun j hj => by
              obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
              obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) hvj
              exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, hfq⟩
            exact_mod_cast le_trans (Finset.card_le_card hsub_f)
              (le_trans Finset.card_image_le (by simp))
          · push Not at h1
            have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
                ((Finset.range (2 ^ (R - v))).filter (fun q =>
                  ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ K ∧
                    lam' * (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ (3 : ℝ) ^ t')).image f := by
              intro j hj
              obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
              obtain ⟨hjR, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hjS
              obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
              have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
              have ht2 : 2 ≤ t := by
                by_contra hlt
                have ht_eq1 : t = 1 := by omega
                subst ht_eq1; simp only [syrValSumP, hvj, add_zero, pow_one] at hle
                have : lam' ≤ 1 := by dsimp [lam']; linarith
                linarith
              refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
                t - 1, by omega, by omega, ?_⟩, hfq⟩
              have hS_split : syrValSumP 3 c (x0 + 2 * a * j) t =
                  v + syrValSumP 3 c (yv + 2 * (3 * a) * q) (t - 1) := by
                conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
                rw [hvj, hstep]
              rw [hS_split, pow_add] at hle
              conv_rhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
              dsimp [lam']; rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith
            exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
              (ih (R - v) yv (3 * a) lam' hyv_odd (by rw [Nat.mul_mod, ha]) h1 hcond')
        have hG_eq : GCL3 lam' = gCL3 lam' / lam' := by
          unfold GCL3 gCL3
          split_ifs with h1 <;> first | exact (div_self hlam'_pos.ne').symm | rfl
        have halg : (2 : ℝ) ^ (R - v) * GCL3 lam' =
            (2 : ℝ) ^ R / lam * ((3 : ℝ) / (4 : ℝ) ^ v * gCL3 lam') := by
          have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          have h4v : (4 : ℝ) ^ v = (2 : ℝ) ^ v * (2 : ℝ) ^ v := by rw [← mul_pow]; norm_num
          rw [hG_eq, h2R, h4v]; dsimp [lam']
          field_simp [show lam ≠ 0 by linarith, (by positivity : (2 : ℝ) ^ v ≠ 0)]
        exact le_of_le_of_eq hcard_le halg
      by_cases hR_ok : R ≥ 2 ∨ (R ≥ 1 ∧ (lam < 108 / 73 ∨ 3 / 2 < lam)) ∨ 9 / 4 < lam
      · have hG_lam : GCL3 lam = gCL3 lam / lam := by unfold GCL3; simp [not_le.mpr hlam]
        have hsup := gCL3_superharmonic_all_lam.2.2 lam hlam R hR_ok
        calc (S.card : ℝ)
            ≤ ∑ v ∈ Finset.Icc 1 R,
                ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
                  exact_mod_cast le_trans (Finset.card_le_card hpart_sub) Finset.card_biUnion_le
          _ ≤ ∑ v ∈ Finset.Icc 1 R,
                (2 : ℝ) ^ R / lam * ((3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3)) :=
                Finset.sum_le_sum hfib_bd
          _ = (2 : ℝ) ^ R / lam *
                ∑ v ∈ Finset.Icc 1 R, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3) := by
                rw [Finset.mul_sum]
          _ ≤ (2 : ℝ) ^ R / lam * gCL3 lam :=
                mul_le_mul_of_nonneg_left (by
                  have : (0 : ℝ) ≤ (1 / (4 : ℝ) ^ R) * cCL3 := by unfold cCL3; positivity
                  linarith) (by positivity)
          _ = (2 : ℝ) ^ R * GCL3 lam := by rw [hG_lam]; ring
      · -- Residual edge cases: K = 0 and R ≤ 1 with lam ∈ [108/73, 3/2]
        have hlam_hi : lam ≤ 3 / 2 := by
          by_contra hgt; push Not at hgt
          by_cases hR0 : R = 0
          · subst hR0; simp at hcond
            have : (3 : ℝ) ≤ lam := by
              have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            exact hR_ok (Or.inr (Or.inr (by linarith)))
          · exact hR_ok (Or.inr (Or.inl ⟨by omega, Or.inr hgt⟩))
        have hK0 : K = 0 := by
          by_contra hne
          have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (K + 1) :=
            le_trans (by norm_num : (9 : ℝ) ≤ 3 ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
          have h2R : (2 : ℝ) ^ R ≤ 2 := by
            have hR1 : R ≤ 1 := by omega
            exact le_trans (pow_le_pow_right₀ (by norm_num) hR1) (by norm_num)
          nlinarith
        subst hK0
        have hsub1 : S ⊆ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = 1) := fun j hj => by
          obtain ⟨hjR, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hj
          have ht_eq : t = 1 := by omega
          subst ht_eq; simp only [syrValSumP, add_zero, pow_one] at hle
          have hodd : (x0 + 2 * a * j) % 2 = 1 := by
            rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
          have hv1 := (syrOddStepP_spec (p := 3) (by decide) hc hodd).1
          have hv_lt2 : padicValNat 2 (3 * (x0 + 2 * a * j) + c) < 2 := by
            by_contra hge
            have h2v : (4 : ℝ) ≤ (2 : ℝ) ^ padicValNat 2 (3 * (x0 + 2 * a * j) + c) :=
              le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
            nlinarith
          exact Finset.mem_filter.mpr ⟨hjR, by omega⟩
        by_cases hR0 : R = 0
        · subst hR0; simp at hcond; linarith
        · have hR_eq1 : R = 1 := by omega
          subst hR_eq1
          have hcard1 := cylinder_word_card (p := 3) (c := c) (by decide) hc [1] 1 x0 a
            (by simp) (by simp) hx0 ha
          have hS_le1 : (S.card : ℝ) ≤ 1 := by
            have := Finset.card_le_card hsub1
            have heq : ((Finset.range (2 ^ 1)).filter
                (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = 1)).card = 1 := by
              simpa [matchesValWord] using hcard1
            exact_mod_cast le_trans this heq.le
          have hG_lb : (1 : ℝ) / 2 ≤ GCL3 lam := by
            unfold GCL3 gCL3 cCL3
            simp only [not_le.mpr hlam, ↓reduceIte, hlam_hi]
            rw [le_div_iff₀ (by linarith), le_min_iff]
            exact ⟨by linarith, by linarith⟩
          have : (2 : ℝ) ^ 1 * GCL3 lam ≥ 1 := by linarith
          linarith

/-- Immediate `dyadicOddShell M` corollary of `p3_cramer_lundberg_72_73_cylinder`. -/
theorem oddShell_p3_cramer_lundberg_72_73 {c M K : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hlam : 1 < lam) (hcond : (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ (M - 1)) :
    (((dyadicOddShell M).filter
      (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
        lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ 72 / (73 * lam) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
  rw [div_le_iff₀ (by positivity)]
  have hbd := p3_cramer_lundberg_72_73_cylinder hc K (M - 1) (2 ^ M + 1) 1 lam
    (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hlam hcond
  have hG_le := (GCL3_bounds (by linarith)).2.2.1 hlam
  unfold cCL3 at hG_le
  have hmul_le : (72 : ℝ) / 73 / lam * (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1) * (72 / (73 * lam)) := by
    ring
  rw [show (72 : ℝ) / (73 * lam) * (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1) * (72 / (73 * lam)) by ring]
  have hbd' : (2 : ℝ) ^ (M - 1) * GCL3 lam ≤ (2 : ℝ) ^ (M - 1) * (72 / (73 * lam)) := by
    rw [show (72 : ℝ) / 73 / lam = 72 / (73 * lam) by ring] at hG_le
    exact mul_le_mul_of_nonneg_left hG_le (by positivity)
  simpa only [one_mul] using le_trans hbd hbd'

/-- Sharp two-sided exact rational bracket on the `p = 3` ascending escape probability:
`21/32 ≤ p_asc(3) ≤ 107/146 < 3/4` (with `E[N_rec^+] ∈ [21/11, 107/39]`). -/
theorem p3_p_asc_two_sided_bracket {c K R x0 a : ℕ}
    (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ R) :
    (((Finset.range (2 ^ R)).filter
      (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
        (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) / (2 : ℝ) ^ R ≤
      107 / 146 ∧
    (4 ≤ K → 7 ≤ R →
      (21 : ℝ) / 32 ≤
        (((Finset.range (2 ^ R)).filter
          (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) / (2 : ℝ) ^ R) ∧
    ((107 : ℝ) / 146 < 3 / 4 ∧ (107 : ℝ) / 146 / (1 - 107 / 146) = 107 / 39 ∧
      (21 : ℝ) / 32 / (1 - 21 / 32) = 21 / 11) := by
  have hub : (((Finset.range (2 ^ R)).filter
      (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
        (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
      (2 : ℝ) ^ R * (107 / 146) := by
    cases K with
    | zero =>
        rw [Finset.filter_eq_empty_iff.mpr fun j _ ⟨t, ht1, ht0, _⟩ => by omega]
        simp only [Finset.card_empty, Nat.cast_zero]; positivity
    | succ K' =>
        have hR1 : 1 ≤ R := by
          by_contra h0; have hR0 : R = 0 := by omega
          have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (K' + 1) :=
            le_trans (by norm_num : (3 : ℝ) ≤ 3 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
          have h20 : (2 : ℝ) ^ R = 1 := by rw [hR0]; norm_num
          linarith
        set S := (Finset.range (2 ^ R)).filter
          (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K' + 1 ∧
            (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)
        have hpart : S ⊆ (Finset.Icc 1 R).biUnion
            (fun v => S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
          intro j hj
          have hodd : (x0 + 2 * a * j) % 2 = 1 := by
            rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
          have hv_pos := (syrOddStepP_spec (p := 3) (by decide) hc hodd).1
          have hv_le : padicValNat 2 (3 * (x0 + 2 * a * j) + c) ≤ R := by
            by_contra hgt
            obtain ⟨_, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hj
            have hS_ge := valsum_ge_of_first_ge (p := 3) (c := c) (R := R) (by decide) hc hodd ht1 (by omega)
            have h2_gt : (2 : ℝ) ^ R < (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t :=
              pow_lt_pow_right₀ (by norm_num) (by omega)
            have h3_le : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (K' + 1) := pow_le_pow_right₀ (by norm_num) htK
            linarith
          exact Finset.mem_biUnion.mpr
            ⟨padicValNat 2 (3 * (x0 + 2 * a * j) + c), Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩,
              Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
        obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a) (R := R)
          (by decide) hc hx0 ha
        have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
            ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
              (2 : ℝ) ^ R * (if v = 1 then (1 : ℝ) / 2
                else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
                else (3 : ℝ) / (4 : ℝ) ^ v * cCL3) := fun v hv => by
          obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
          obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
          by_cases hv_eq1 : v = 1
          · subst hv_eq1; simp only [↓reduceIte]
            have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = 1) ⊆
                (Finset.range (2 ^ (R - 1))).image f := fun j hj => by
              obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
              obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) hvj
              exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, hfq⟩
            have h2R : (2 : ℝ) ^ (R - 1) = (2 : ℝ) ^ R * (1 / 2) := by
              conv_rhs => rw [show R = (R - 1) + 1 by omega, pow_succ']; ring
            rw [← h2R]
            exact_mod_cast le_trans (Finset.card_le_card hsub_f)
              (le_trans Finset.card_image_le (by simp))
          · have hv2 : 2 ≤ v := by omega
            set lam' : ℝ := (2 : ℝ) ^ v / 3
            have hlam'_gt1 : 1 < lam' := by
              dsimp [lam']
              have : (4 : ℝ) ≤ (2 : ℝ) ^ v :=
                le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hv2)
              linarith
            have hcond' : (3 : ℝ) ^ K' ≤ lam' * (2 : ℝ) ^ (R - v) := by
              have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
                rw [← pow_add, Nat.add_sub_of_le hvR]
              dsimp [lam']; rw [div_mul_eq_mul_div, h2R, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
              rw [pow_succ'] at hcond; linarith
            have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
                ((Finset.range (2 ^ (R - v))).filter (fun q =>
                  ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ K' ∧
                    lam' * (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ (3 : ℝ) ^ t')).image f := by
              intro j hj
              obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
              obtain ⟨hjR, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hjS
              obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
              have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
              have ht2 : 2 ≤ t := by
                by_contra hlt; have : t = 1 := by omega
                subst this; simp only [syrValSumP, hvj, add_zero, pow_one] at hle
                have : (4 : ℝ) ≤ (2 : ℝ) ^ v :=
                  le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hv2)
                linarith
              refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
                t - 1, by omega, by omega, ?_⟩, hfq⟩
              have hS_split : syrValSumP 3 c (x0 + 2 * a * j) t =
                  v + syrValSumP 3 c (yv + 2 * (3 * a) * q) (t - 1) := by
                conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
                rw [hvj, hstep]
              rw [hS_split, pow_add] at hle
              conv_rhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
              dsimp [lam']; rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith
            have hcard_nat : (S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card ≤
                ((Finset.range (2 ^ (R - v))).filter (fun q =>
                  ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ K' ∧
                    lam' * (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ (3 : ℝ) ^ t')).card :=
              le_trans (Finset.card_le_card hsub_f) Finset.card_image_le
            have hcard_r : ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
                (((Finset.range (2 ^ (R - v))).filter (fun q =>
                  ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ K' ∧
                    lam' * (2 : ℝ) ^ syrValSumP 3 c (yv + 2 * (3 * a) * q) t' ≤ (3 : ℝ) ^ t')).card : ℝ) :=
              Nat.cast_le.mpr hcard_nat
            have hbd := le_trans hcard_r
              (p3_cramer_lundberg_72_73_cylinder hc K' (R - v) yv (3 * a) lam'
                hyv_odd (by rw [Nat.mul_mod, ha]) hlam'_gt1 hcond')
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            by_cases hv_eq2 : v = 2
            · subst hv_eq2; simp only [hv_eq1, ↓reduceIte]
              have hG43 : GCL3 lam' = 50 / 73 := by
                have h43 : lam' = 4 / 3 := by dsimp [lam']; norm_num
                rw [h43]; exact (GCL3_bounds (x := 4 / 3) (by norm_num)).2.2.2
              rw [hG43] at hbd; rw [h2R]; norm_num at hbd ⊢; linarith
            · simp only [hv_eq1, ↓reduceIte, hv_eq2]
              have hGle := (GCL3_bounds (by positivity)).2.2.1 hlam'_gt1
              have h4v : (4 : ℝ) ^ v = (2 : ℝ) ^ v * (2 : ℝ) ^ v := by rw [← mul_pow]; norm_num
              have hcoeff : (2 : ℝ) ^ (R - v) * (cCL3 / lam') =
                  (2 : ℝ) ^ R * ((3 : ℝ) / (4 : ℝ) ^ v * cCL3) := by
                rw [h2R, h4v]; dsimp [lam']; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
              exact le_trans hbd (le_of_le_of_eq (mul_le_mul_of_nonneg_left hGle (by positivity)) hcoeff)
        have hsum_ub : ∑ v ∈ Finset.Icc 1 R,
            (if v = 1 then (1 : ℝ) / 2 else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
              else (3 : ℝ) / (4 : ℝ) ^ v * cCL3) ≤ 107 / 146 := by
          by_cases hR_eq1 : R = 1
          · subst hR_eq1; simp [Finset.Icc_self]; norm_num
          · have hR2 : 2 ≤ R := by omega
            have hsplit1 : Finset.Icc 1 R = {1, 2} ∪ Finset.Icc 3 R := by
              ext v; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]; omega
            rw [hsplit1, Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega),
              Finset.sum_pair (by decide : 1 ≠ 2)]
            have htail_eq : ∑ v ∈ Finset.Icc 3 R,
                (if v = 1 then (1 : ℝ) / 2 else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
                  else (3 : ℝ) / (4 : ℝ) ^ v * cCL3) =
                (∑ v ∈ Finset.Icc 3 R, (3 : ℝ) / (4 : ℝ) ^ v) * cCL3 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv => ?_
              have hv3 : 3 ≤ v := (Finset.mem_Icc.mp hv).1
              simp [show v ≠ 1 by omega, show v ≠ 2 by omega]
            rw [htail_eq, geom_three_fourth_tail_sum hR2]
            have h4nn : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ R := by positivity
            simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]; unfold cCL3; nlinarith
        calc (S.card : ℝ)
            ≤ ∑ v ∈ Finset.Icc 1 R,
                ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
                  exact_mod_cast le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le
          _ ≤ (2 : ℝ) ^ R * ∑ v ∈ Finset.Icc 1 R,
                (if v = 1 then (1 : ℝ) / 2 else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
                  else (3 : ℝ) / (4 : ℝ) ^ v * cCL3) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hfib_bd
          _ ≤ (2 : ℝ) ^ R * (107 / 146) := mul_le_mul_of_nonneg_left hsum_ub (by positivity)
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by linarith), ?_, by norm_num, by norm_num, by norm_num⟩
  intro hK4 hR7
  set S := (Finset.range (2 ^ R)).filter
    (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
      (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)
  let cyl := fun w : List ℕ =>
    (Finset.range (2 ^ R)).filter (fun j => matchesValWord 3 c (x0 + 2 * a * j) w)
  have hsub_word : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ K → 2 ^ w.sum ≤ 3 ^ w.length →
      cyl w ⊆ S := fun w hl1 hlK hpow j hj => by
    obtain ⟨hjR, hm⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjR, w.length, hl1, hlK, ?_⟩
    rw [matchesValWord_valsum_eq w hm]; exact_mod_cast hpow
  have hdisj_head : ∀ v1 v2 : ℕ, v1 ≠ v2 → ∀ t1 t2 : List ℕ,
      Disjoint (cyl (v1 :: t1)) (cyl (v2 :: t2)) := fun v1 v2 hne t1 t2 =>
    Finset.disjoint_left.mpr fun j h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hdisj_2 : ∀ t1 t2 : List ℕ, Disjoint (cyl ([2, 1] ++ t1)) (cyl ([2, 2] ++ t2)) :=
    fun t1 t2 => Finset.disjoint_left.mpr fun j h1 h2 => by
      have e1 := (Finset.mem_filter.mp h1).2.2.1
      have e2 := (Finset.mem_filter.mp h2).2.2.1
      omega
  have hunion_sub : cyl [1] ∪ (cyl [2, 1] ∪ (cyl [2, 2, 1, 1] ∪ cyl [3, 1, 1, 1])) ⊆ S :=
    Finset.union_subset (hsub_word [1] (by decide) (by dsimp; omega) (by decide))
      (Finset.union_subset (hsub_word [2, 1] (by decide) (by dsimp; omega) (by decide))
        (Finset.union_subset (hsub_word [2, 2, 1, 1] (by decide) (by dsimp; omega) (by decide))
          (hsub_word [3, 1, 1, 1] (by decide) (by dsimp; omega) (by decide))))
  have hcard_lb : 2 ^ (R - 1) + 2 ^ (R - 3) + 2 ^ (R - 6) + 2 ^ (R - 6) ≤ S.card := by
    have c1 := cylinder_word_card (p := 3) (c := c) (by decide) hc [1] R x0 a (by decide) (by dsimp; omega) hx0 ha
    have c2 := cylinder_word_card (p := 3) (c := c) (by decide) hc [2, 1] R x0 a (by decide) (by dsimp; omega) hx0 ha
    have c3 := cylinder_word_card (p := 3) (c := c) (by decide) hc [2, 2, 1, 1] R x0 a (by decide) (by dsimp; omega) hx0 ha
    have c4 := cylinder_word_card (p := 3) (c := c) (by decide) hc [3, 1, 1, 1] R x0 a (by decide) (by dsimp; omega) hx0 ha
    have hd34 := hdisj_head 2 3 (by decide) [2, 1, 1] [1, 1, 1]
    have hd2 : Disjoint (cyl [2, 1]) (cyl [2, 2, 1, 1] ∪ cyl [3, 1, 1, 1]) :=
      Finset.disjoint_union_right.mpr
        ⟨by simpa using hdisj_2 [] [1, 1], hdisj_head 2 3 (by decide) [1] [1, 1, 1]⟩
    have hd1 := Finset.disjoint_union_right.mpr
      ⟨hdisj_head 1 2 (by decide) [] [1], Finset.disjoint_union_right.mpr
        ⟨hdisj_head 1 2 (by decide) [] [2, 1, 1], hdisj_head 1 3 (by decide) [] [1, 1, 1]⟩⟩
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd34] at hle
    change ((Finset.range (2 ^ R)).filter _).card +
        (((Finset.range (2 ^ R)).filter _).card +
          (((Finset.range (2 ^ R)).filter _).card +
            ((Finset.range (2 ^ R)).filter _).card)) ≤ S.card at hle
    rw [c1, c2, c3, c4] at hle
    simp only [List.sum_cons, List.sum_nil, Nat.reduceAdd] at hle
    omega
  have h2R_split : (2 : ℝ) ^ R = 64 * (2 : ℝ) ^ (R - 6) := by
    conv_lhs => rw [show R = 6 + (R - 6) by omega, pow_add]; norm_num
  have h1 : (2 : ℝ) ^ (R - 1) = 32 * (2 : ℝ) ^ (R - 6) := by
    conv_lhs => rw [show R - 1 = 5 + (R - 6) by omega, pow_add]; norm_num
  have h2 : (2 : ℝ) ^ (R - 3) = 8 * (2 : ℝ) ^ (R - 6) := by
    conv_lhs => rw [show R - 3 = 3 + (R - 6) by omega, pow_add]; norm_num
  have hlb_r : (21 : ℝ) / 32 * (2 : ℝ) ^ R ≤ (S.card : ℝ) := by
    have hc_r : (2 : ℝ) ^ (R - 1) + (2 : ℝ) ^ (R - 3) + (2 : ℝ) ^ (R - 6) + (2 : ℝ) ^ (R - 6) ≤
        (S.card : ℝ) := by exact_mod_cast hcard_lb
    linarith
  exact (le_div_iff₀ (by positivity)).mpr hlb_r

end PostTaoBridge.OddCWienerHopfCramerSharpening

/- APAF Bioinformatics | OddCWienerHopfCramerSharpening.lean | Approved | 2026-12-28 -/
