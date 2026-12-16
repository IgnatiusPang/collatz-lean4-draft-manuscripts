/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ShellBohrWaveletPlancherelDualityAndBijectiveAPCore
import CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase

/-!
# Active-Carry Cauchy-Schwarz Factorisation & OpenAI Family 148 `WordTypes` / `DigitSumset` (`#460`)

Resolves Tier 3A Open Question from Campaign 64 (`#454`) and bridges OpenAI Family 148
(`WordTypes.lean`, `FiniteEntropy.lean`, `DigitSumset.lean`):
1. **Cell-by-Cell Active-Carry Cauchy-Schwarz Factorisation (`0` Premises, `K ≥ 24`):**
   On `#454`'s admissible strip at `M = (58 * K) / 100`, proves:
   - Cell-wise Cauchy-Schwarz: `|F_mod(x)|^2 ≤ N_act(x) * ∑_{r ≤ R_max} |F_r(x)|^2` and
     `N_act(x) ≤ min (R_max + 1) |F_mod(x)|`;
   - Global factorisation eliminating one full `(27 K + 1)` factor from `#454`:
     `E_{mod 2^M}(U) ≤ (max_x N_act(x)) * E_exact(U)` and `E_exact(U) ≤ (27 K + 1) * |U|`.
2. **OpenAI Family 148 `WordTypes` Parikh `blockType` Conditioning (`0` Premises):**
   Defines `oaiParikhType` (`(ι → Fin (b + 1))` of cardinality `(b + 1)^|ι|`), proves exact Parikh
   slope factorisation `(S.completeMap w).1 = ∏ i, S.ratio i ^ (oaiParikhType w i).val`,
   observable/conditional Shannon entropy chain rule `0 ≤ oaiCondEntropy`, and
   `S.walkEntropy b - |ι| * log (b + 1) ≤ oaiCondEntropy S.wordWeight (Prod.snd ∘ S.completeMap) oaiParikhType`.
3. **OpenAI Family 148 `DigitSumset` Polynomial Type-Sumset Bound (`0` Premises):**
   For any `D : Finset A` in an additive commutative monoid, proves the `k`-fold ordered-tuple
   sumset has cardinality `≤ (k + 1) ^ D.card`.
-/

namespace CollatzAnalytic.ActiveCarryCauchySchwarzAndOpenAIWordTypesParikhCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ShellBohrWaveletPlancherelDualityAndBijectiveAPCore
open CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore
open CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase
open OAISelfSimilarSystem

noncomputable section

/-! ## 1. Cell-by-Cell Active-Carry Cauchy-Schwarz Factorisation (`0` Premises, `K ≥ 24`) -/

private lemma acs_finset_sq_sum_le_card_pos_mul_sum_sq {α : Type*} (s : Finset α) (c : α → ℕ) :
    ((∑ r ∈ s, c r : ℕ) : ℝ) ^ 2 ≤
      ((s.filter (fun r => 0 < c r)).card : ℝ) * ∑ r ∈ s, ((c r : ℝ) ^ 2) := by
  classical
  let t := s.filter (fun r => 0 < c r)
  have hsum_eq : (∑ r ∈ s, (c r : ℝ)) = ∑ r ∈ t, (1 : ℝ) * (c r : ℝ) := by
    symm
    calc ∑ r ∈ t, (1 : ℝ) * (c r : ℝ)
        = ∑ r ∈ t, (c r : ℝ) := Finset.sum_congr rfl fun _ _ => one_mul _
      _ = ∑ r ∈ s, (c r : ℝ) := Finset.sum_subset (Finset.filter_subset _ _) fun r hrs hnt => by
          have hc0 : ¬ (0 < c r) := fun hpos => hnt (Finset.mem_filter.mpr ⟨hrs, hpos⟩)
          have hcz : c r = 0 := by omega
          simp [hcz]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun r => (c r : ℝ))
  have h1sq : ∑ _r ∈ t, (1 : ℝ) ^ 2 = (t.card : ℝ) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub_sq : ∑ r ∈ t, (c r : ℝ) ^ 2 ≤ ∑ r ∈ s, (c r : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hcast : ((∑ r ∈ s, c r : ℕ) : ℝ) = ∑ r ∈ t, (1 : ℝ) * (c r : ℝ) := by
    rw [Nat.cast_sum]; exact hsum_eq
  rw [hcast]
  calc (∑ r ∈ t, (1 : ℝ) * (c r : ℝ)) ^ 2
      ≤ (∑ _r ∈ t, (1 : ℝ) ^ 2) * ∑ r ∈ t, (c r : ℝ) ^ 2 := hcs
    _ = (t.card : ℝ) * ∑ r ∈ t, (c r : ℝ) ^ 2 := by rw [h1sq]
    _ ≤ (t.card : ℝ) * ∑ r ∈ s, (c r : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg _)

private lemma acs_card_filter_pos_le_min_sum {α : Type*} (s : Finset α) (c : α → ℕ) :
    (s.filter (fun r => 0 < c r)).card ≤ min s.card (∑ r ∈ s, c r) := by
  classical
  refine le_min (Finset.card_le_card (Finset.filter_subset _ _)) ?_
  calc (s.filter (fun r => 0 < c r)).card
      = ∑ _r ∈ s.filter (fun r => 0 < c r), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ r ∈ s.filter (fun r => 0 < c r), c r :=
        Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
    _ ≤ ∑ r ∈ s, c r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private lemma acs_sum_mul_le_sup'_mul_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a b : α → ℝ) (hb : ∀ x ∈ s, 0 ≤ b x) :
    ∑ x ∈ s, a x * b x ≤ s.sup' hs a * (∑ x ∈ s, b x) := by
  calc ∑ x ∈ s, a x * b x
      ≤ ∑ x ∈ s, s.sup' hs a * b x :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (Finset.le_sup' a hx) (hb x hx)
    _ = s.sup' hs a * ∑ x ∈ s, b x := by rw [← Finset.mul_sum]

/-- **Active-Carry Cauchy-Schwarz Mod-`2^M` Collision Factorisation (`0` Premises, `K ≥ 24`):**
Eliminates one full `(27 K + 1)` factor from `#454`:
`E_{mod 2^M}(U) ≤ (max_x N_act(x)) * E_exact(U)` with `E_exact(U) ≤ (27 K + 1) * |U|`. -/
theorem active_carry_cauchy_schwarz_mod_collision_factorisation
    (a_base W_strip : ℝ) (ha_lo : -1 ≤ a_base) (ha_hi : a_base ≤ 0) (hW_nn : 0 ≤ W_strip)
    (hfit : (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114)
    (K A : ℕ) (hK24 : 24 ≤ K) :
    let M : ℕ := (58 * K) / 100
    let R_max : ℕ := (3 ^ A + 9 * K + 1) / 2 ^ M
    let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
      onesTotal K (extendWord K u) = A}
    let F_mod : ZMod (2 ^ M) → Finset (Fin K → Bool) := fun x =>
      {u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x}
    let F_r : ZMod (2 ^ M) → ℕ → Finset (Fin K → Bool) := fun x r =>
      {u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}
    let N_act : ZMod (2 ^ M) → ℕ := fun x =>
      ((Finset.range (R_max + 1)).filter (fun r => (F_r x r).Nonempty)).card
    let E_exact : ℝ := ∑ x : ZMod (2 ^ M), ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) ^ 2
    let E_mod : ℝ := ∑ x : ZMod (2 ^ M), ((F_mod x).card : ℝ) ^ 2
    have : NeZero (2 ^ M) := ⟨by positivity⟩
    (∀ x : ZMod (2 ^ M),
      ((F_mod x).card : ℝ) ^ 2 ≤ (N_act x : ℝ) * ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) ^ 2 ∧
      N_act x ≤ min (R_max + 1) (F_mod x).card) ∧
    E_mod ≤ (Finset.univ.sup' Finset.univ_nonempty (fun x : ZMod (2 ^ M) => (N_act x : ℝ))) * E_exact ∧
    E_exact ≤ (27 * (K : ℝ) + 1) * (U.card : ℝ) := by
  intro M R_max U F_mod F_r N_act E_exact E_mod
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have hdec := subhalf_minimax_disjoint_apShortWindow_carry_fibre_decomposition
    a_base W_strip ha_lo ha_hi hW_nn hfit K A hK24
  have hcap_props := exact_wordShortcutOut_tube_fibre_linear_cap a_base W_strip hW_nn K A
  have hW_lt2 : W_strip < 2 := by
    have habs : 0 ≤ (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| := by positivity
    linarith
  have h3diff_le27 : (3 : ℝ) ^ (W_strip - a_base) ≤ 27 := by
    calc (3 : ℝ) ^ (W_strip - a_base) ≤ (3 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 27 := by norm_num
  have hcell : ∀ x : ZMod (2 ^ M),
      ((F_mod x).card : ℝ) ^ 2 ≤ (N_act x : ℝ) * ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) ^ 2 ∧
      N_act x ≤ min (R_max + 1) (F_mod x).card := by
    intro x
    have hcard_eq : (F_mod x).card = ∑ r ∈ Finset.range (R_max + 1), (F_r x r).card := (hdec x).1
    have hfilt_eq :
        (Finset.range (R_max + 1)).filter (fun r => (F_r x r).Nonempty) =
          (Finset.range (R_max + 1)).filter (fun r => 0 < (F_r x r).card) := by
      ext r; simp only [Finset.mem_filter, Finset.card_pos]
    have h1 := acs_finset_sq_sum_le_card_pos_mul_sum_sq (Finset.range (R_max + 1)) (fun r => (F_r x r).card)
    have h2 := acs_card_filter_pos_le_min_sum (Finset.range (R_max + 1)) (fun r => (F_r x r).card)
    rw [← hcard_eq, ← hfilt_eq] at h1 h2
    rw [Finset.card_range] at h2
    exact ⟨h1, h2⟩
  refine ⟨hcell, ?_, ?_⟩
  · have hsum1 : E_mod ≤ ∑ x : ZMod (2 ^ M),
        (N_act x : ℝ) * ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) ^ 2 :=
      Finset.sum_le_sum fun x _ => (hcell x).1
    have hsum2 := acs_sum_mul_le_sup'_mul_sum (Finset.univ : Finset (ZMod (2 ^ M))) Finset.univ_nonempty
      (fun x => (N_act x : ℝ)) (fun x => ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    exact hsum1.trans hsum2
  · have hfib_bd : ∀ (x : ZMod (2 ^ M)) (r : ℕ),
        ((F_r x r).card : ℝ) ≤ 27 * (K : ℝ) + 1 := fun x r => by
      have h1 := hcap_props.2.1 (r * 2 ^ M + x.val)
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have hm : (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) ≤ 27 * (K : ℝ) :=
        mul_le_mul_of_nonneg_right h3diff_le27 hK_nn
      exact h1.trans (by linarith)
    have hsq_le : E_exact ≤ (27 * (K : ℝ) + 1) * ∑ x : ZMod (2 ^ M),
        ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) := by
      unfold E_exact
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hnon : 0 ≤ ((F_r x r).card : ℝ) := Nat.cast_nonneg _
      have hbd := hfib_bd x r
      calc ((F_r x r).card : ℝ) ^ 2 = ((F_r x r).card : ℝ) * ((F_r x r).card : ℝ) := by ring
        _ ≤ (27 * (K : ℝ) + 1) * ((F_r x r).card : ℝ) := mul_le_mul_of_nonneg_right hbd hnon
    have hmod_sum : (∑ x : ZMod (2 ^ M), ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ)) =
        (U.card : ℝ) := by
      have h1 : ∀ x : ZMod (2 ^ M),
          ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) = ((F_mod x).card : ℝ) := fun x => by
        exact_mod_cast ((hdec x).1).symm
      simp_rw [h1]
      have hfib_U : ∑ x : ZMod (2 ^ M), (F_mod x).card = U.card := by
        simpa only [F_mod] using (Finset.card_eq_sum_card_fiberwise
          (f := fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)))
          (s := U) (t := (Finset.univ : Finset (ZMod (2 ^ M))))
          (fun _ _ => Finset.mem_univ _)).symm
      exact_mod_cast hfib_U
    calc E_exact ≤ (27 * (K : ℝ) + 1) * ∑ x : ZMod (2 ^ M),
          ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) := hsq_le
      _ = (27 * (K : ℝ) + 1) * (U.card : ℝ) := by rw [hmod_sum]

/-! ## 2. OpenAI Family 148 `WordTypes` Parikh Conditioning & `FiniteEntropy` Chain Rule (`0` Premises) -/

/-- Parikh letter-count histogram `oaiParikhType w : ι → Fin (b + 1)` on words `w : Fin b → ι`. -/
def oaiParikhType {ι : Type*} [DecidableEq ι] {b : ℕ} (w : Fin b → ι) (i : ι) : Fin (b + 1) :=
  ⟨(Finset.univ.filter (fun k : Fin b => w k = i)).card,
    Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Fintype.card_fin b))⟩

lemma oaiParikhType_card (ι : Type*) [Fintype ι] [DecidableEq ι] (b : ℕ) :
    Fintype.card (ι → Fin (b + 1)) = (b + 1) ^ Fintype.card ι := by
  simp [Fintype.card_fin]

private lemma oai_completeMap_fst_eq_prod {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) :
    ∀ {b : ℕ} (w : Fin b → ι), (S.completeMap w).1 = ∏ k : Fin b, S.ratio (w k)
  | 0, _ => by simp [completeMap]
  | _ + 1, w => by
      simp only [completeMap, oai_completeMap_fst_eq_prod S (fun k => w k.succ), Fin.prod_univ_succ]

/-- **Exact Parikh Slope Factorisation (`0` Premises):**
`(S.completeMap w).1` depends solely on `oaiParikhType w` via `∏ i, S.ratio i ^ (oaiParikhType w i).val`. -/
theorem oai_completeMap_slope_parikh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : OAISelfSimilarSystem ι) {b : ℕ} (w : Fin b → ι) :
    (S.completeMap w).1 = ∏ i : ι, S.ratio i ^ (oaiParikhType w i).val := by
  rw [oai_completeMap_fst_eq_prod, ← Finset.prod_fiberwise (Finset.univ : Finset (Fin b)) w]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc ∏ k ∈ Finset.univ.filter (fun k : Fin b => w k = i), S.ratio (w k)
      = ∏ _k ∈ Finset.univ.filter (fun k : Fin b => w k = i), S.ratio i :=
        Finset.prod_congr rfl fun k hk => congrArg S.ratio (Finset.mem_filter.mp hk).2
    _ = S.ratio i ^ (oaiParikhType w i).val := by
        simp [oaiParikhType, Finset.prod_const]

/-- Finite-space observable probability mass. -/
def oaiObsMass {Ω α : Type*} [Fintype Ω] [DecidableEq α] (p : Ω → ℝ) (f : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), p ω

/-- Finite-space observable Shannon entropy (in nats), defined without `[Fintype α]`. -/
def oaiObsEntropy {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (f : Ω → α) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset Ω).image f, (oaiObsMass p f a).negMulLog

/-- Conditional Shannon entropy `H(f | g) = H(f, g) - H(g)` (in nats). -/
def oaiCondEntropy {Ω α β : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) : ℝ :=
  oaiObsEntropy p (fun ω => (f ω, g ω)) - oaiObsEntropy p g

private lemma oai_negMulLog_sum_le {γ : Type*} (s : Finset γ) (p : γ → ℝ) (hp : ∀ x ∈ s, 0 ≤ p x) :
    (∑ x ∈ s, p x).negMulLog ≤ ∑ x ∈ s, (p x).negMulLog := by
  have hterm : ∀ x ∈ s, -(p x * Real.log (∑ y ∈ s, p y)) ≤ (p x).negMulLog := by
    intro x hx
    rcases eq_or_lt_of_le (hp x hx) with h0 | hpos
    · simp [← h0]
    · have hle : p x ≤ ∑ y ∈ s, p y := Finset.single_le_sum hp hx
      have hlog := Real.log_le_log hpos hle
      rw [Real.negMulLog_eq_neg]
      linarith [mul_le_mul_of_nonneg_left hlog hpos.le]
  have heq : (∑ x ∈ s, -(p x * Real.log (∑ y ∈ s, p y))) = (∑ x ∈ s, p x).negMulLog := by
    rw [Real.negMulLog_eq_neg, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [← heq]
  exact Finset.sum_le_sum hterm

private lemma oai_obsEntropy_le_of_factor {Ω α β : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → β) (hfac : ∃ φ : β → α, ∀ ω, f ω = φ (g ω)) :
    oaiObsEntropy p f ≤ oaiObsEntropy p g := by
  rcases hfac with ⟨φ, hφ⟩
  have hsplit : ∀ a : α, oaiObsMass p f a =
      ∑ b ∈ ((Finset.univ : Finset Ω).image g).filter (fun b : β => φ b = a), oaiObsMass p g b := by
    intro a
    unfold oaiObsMass
    have hdisj : ∀ b ∈ ((Finset.univ : Finset Ω).image g).filter (fun b : β => φ b = a),
        ∀ c ∈ ((Finset.univ : Finset Ω).image g).filter (fun b : β => φ b = a), b ≠ c →
          Disjoint (Finset.univ.filter (fun ω => g ω = b)) (Finset.univ.filter (fun ω => g ω = c)) := by
      intro b _ c _ hbc
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hbc (h1.2.symm.trans h2.2)
    have hunion : Finset.univ.filter (fun ω => f ω = a) =
        (((Finset.univ : Finset Ω).image g).filter (fun b : β => φ b = a)).biUnion
          (fun b => Finset.univ.filter (fun ω => g ω = b)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro hfa; exact ⟨g ω, ⟨⟨ω, rfl⟩, by rw [← hφ ω, hfa]⟩, rfl⟩
      · rintro ⟨b, ⟨_, hba⟩, hgb⟩; rw [hφ ω, hgb, hba]
    rw [hunion, Finset.sum_biUnion (fun b hb c hc hbc => hdisj b hb c hc hbc)]
  unfold oaiObsEntropy
  calc ∑ a ∈ (Finset.univ : Finset Ω).image f, (oaiObsMass p f a).negMulLog
      ≤ ∑ a ∈ (Finset.univ : Finset Ω).image f,
          ∑ b ∈ ((Finset.univ : Finset Ω).image g).filter (fun b : β => φ b = a), (oaiObsMass p g b).negMulLog := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hsplit a]
        exact oai_negMulLog_sum_le _ _ (fun b _ => Finset.sum_nonneg fun ω _ => hp ω)
    _ = ∑ b ∈ (Finset.univ : Finset Ω).image g, (oaiObsMass p g b).negMulLog :=
        Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Ω).image g)
          (t := (Finset.univ : Finset Ω).image f) (g := φ)
          (fun b hb => by
            rcases Finset.mem_image.mp hb with ⟨ω, _, rfl⟩
            exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, hφ ω⟩)
          (fun b => (oaiObsMass p g b).negMulLog)

private lemma oai_obsEntropy_le_log_card {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    [Nonempty Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω : Ω, p ω = 1) (g : Ω → β) :
    oaiObsEntropy p g ≤ Real.log (Fintype.card β : ℝ) := by
  let q : β → ℝ := oaiObsMass p g
  let S_img : Finset β := (Finset.univ : Finset Ω).image g
  have hS_ne : S_img.Nonempty := (Finset.univ_nonempty : (Finset.univ : Finset Ω).Nonempty).image g
  have hq : ∀ b : β, 0 ≤ q b := fun b => Finset.sum_nonneg fun ω _ => hp ω
  have hq1 : ∑ b ∈ S_img, q b = 1 := by
    calc ∑ b ∈ S_img, q b = ∑ ω : Ω, p ω :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S_img) (g := g)
            (fun ω _ => Finset.mem_image_of_mem g (Finset.mem_univ ω)) p
      _ = 1 := hsum
  have hn : (0 : ℝ) < (S_img.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hterm : ∀ b ∈ S_img,
      (S_img.card : ℝ) * (q b).negMulLog ≤
        1 - (S_img.card : ℝ) * q b - q b * Real.negMulLog (S_img.card : ℝ) := by
    intro b _
    have h := Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (hq b))
    rw [Real.negMulLog_mul] at h
    linarith
  have hsum_bd := Finset.sum_le_sum hterm
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq1, mul_one,
    Finset.sum_const, nsmul_eq_mul] at hsum_bd
  have hneg : Real.negMulLog (S_img.card : ℝ) = -(S_img.card : ℝ) * Real.log (S_img.card : ℝ) := by
    rw [Real.negMulLog_eq_neg]; ring
  have hcard_le : (S_img.card : ℝ) ≤ (Fintype.card β : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S_img)
  change (S_img.card : ℝ) * oaiObsEntropy p g ≤ _ at hsum_bd
  rw [hneg] at hsum_bd
  have hle_img : oaiObsEntropy p g ≤ Real.log (S_img.card : ℝ) :=
    (mul_le_mul_iff_right₀ hn).mp (by linarith)
  exact hle_img.trans (Real.log_le_log hn hcard_le)

private lemma oai_walkEntropy_eq_obsEntropy {ι : Type*} [Fintype ι]
    (S : OAISelfSimilarSystem ι) (b : ℕ) :
    S.walkEntropy b = oaiObsEntropy (fun w : Fin b → ι => S.wordWeight w) S.completeMap := rfl

/-- **Nonnegativity of Conditional Observable Entropy (`0` Premises):**
`0 ≤ oaiCondEntropy p f g` unconditionally for any finite distribution `p ≥ 0`. -/
theorem oai_condEntropy_nonneg {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (f : Ω → α) (g : Ω → β) :
    0 ≤ oaiCondEntropy p f g := by
  unfold oaiCondEntropy
  have hle := oai_obsEntropy_le_of_factor p hp g (fun ω => (f ω, g ω)) ⟨Prod.snd, fun _ => rfl⟩
  linarith

/-- **OpenAI Family 148 `WordTypes` Conditional Entropy Lower Bound (`0` Premises):**
For any system `S : OAISelfSimilarSystem ι` (`[Nonempty ι]`) and block length `b : ℕ`:
`S.walkEntropy b - (Fintype.card ι : ℝ) * Real.log (b + 1) ≤ oaiCondEntropy S.wordWeight (fun w => (S.completeMap w).2) oaiParikhType`. -/
theorem oai_wordTypes_parikh_conditional_entropy_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : OAISelfSimilarSystem ι) (b : ℕ) :
    S.walkEntropy b - (Fintype.card ι : ℝ) * Real.log ((b : ℝ) + 1) ≤
      oaiCondEntropy (fun w : Fin b → ι => S.wordWeight w)
        (fun w => (S.completeMap w).2) oaiParikhType := by
  have hp : ∀ w : Fin b → ι, 0 ≤ S.wordWeight w := fun w => (S.wordWeight_pos w).le
  have hsum : ∑ w : Fin b → ι, S.wordWeight w = 1 := S.oai_wordWeight_sum_one b
  let φ : ℝ × (ι → Fin (b + 1)) → ℝ × ℝ := fun p =>
    (∏ i : ι, S.ratio i ^ (p.2 i).val, p.1)
  have hfac : ∃ φ' : ℝ × (ι → Fin (b + 1)) → ℝ × ℝ,
      ∀ w : Fin b → ι, S.completeMap w = φ' ((S.completeMap w).2, oaiParikhType w) :=
    ⟨φ, fun w => Prod.ext (oai_completeMap_slope_parikh S w) rfl⟩
  have hwalk : S.walkEntropy b ≤
      oaiObsEntropy (fun w : Fin b → ι => S.wordWeight w) (fun w => ((S.completeMap w).2, oaiParikhType w)) := by
    rw [oai_walkEntropy_eq_obsEntropy]
    exact oai_obsEntropy_le_of_factor _ hp _ _ hfac
  have hpar : oaiObsEntropy (fun w : Fin b → ι => S.wordWeight w) oaiParikhType ≤
      (Fintype.card ι : ℝ) * Real.log ((b : ℝ) + 1) := by
    have h1 := oai_obsEntropy_le_log_card _ hp hsum (oaiParikhType (ι := ι) (b := b))
    rw [oaiParikhType_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow] at h1
    exact h1
  unfold oaiCondEntropy
  linarith

/-! ## 3. OpenAI Family 148 `DigitSumset` Polynomial Type-Sumset Bound (`0` Premises) -/

/-- **OpenAI Family 148 `DigitSumset` Polynomial Sumset Collapse (`0` Premises):**
In any additive commutative monoid `A`, for any finite digit dictionary `D : Finset A` and word
length `k : ℕ`, the `k`-fold ordered sumset `image (∑ j, w j)` over `Fin k → D` has at most
`(k + 1) ^ D.card` elements. -/
theorem oai_digitSumset_poly_card_le {A : Type*} [AddCommMonoid A] [DecidableEq A]
    (D : Finset A) (k : ℕ) :
    ((Finset.univ : Finset (Fin k → D)).image (fun w => ∑ j : Fin k, (w j : A))).card ≤
      (k + 1) ^ D.card := by
  let F : (D → Fin (k + 1)) → A := fun h => ∑ d : D, (h d).val • (d : A)
  have hsub : (Finset.univ : Finset (Fin k → D)).image (fun w => ∑ j : Fin k, (w j : A)) ⊆
      (Finset.univ : Finset (D → Fin (k + 1))).image F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
    refine Finset.mem_image.mpr ⟨oaiParikhType w, Finset.mem_univ _, ?_⟩
    dsimp [F]
    calc ∑ d : D, (oaiParikhType w d).val • (d : A)
        = ∑ d : D, ∑ j ∈ Finset.univ.filter (fun j : Fin k => w j = d), (w j : A) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            calc (oaiParikhType w d).val • (d : A)
                = ∑ _j ∈ Finset.univ.filter (fun j : Fin k => w j = d), (d : A) := by
                    simp [oaiParikhType, Finset.sum_const]
              _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => w j = d), (w j : A) :=
                    Finset.sum_congr rfl fun j hj =>
                      congrArg Subtype.val (Finset.mem_filter.mp hj).2.symm
      _ = ∑ j : Fin k, (w j : A) := Finset.sum_fiberwise (Finset.univ : Finset (Fin k)) w _
  calc ((Finset.univ : Finset (Fin k → D)).image (fun w => ∑ j : Fin k, (w j : A))).card
      ≤ ((Finset.univ : Finset (D → Fin (k + 1))).image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (D → Fin (k + 1))).card := Finset.card_image_le
    _ = (k + 1) ^ D.card := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- **Principal Declaration `#460`:**
Cell-by-cell & global active-carry Cauchy-Schwarz mod-`2^M` collision factorisation (`K ≥ 24`,
`M = (58 * K) / 100`) eliminating one full `(27 K + 1)` factor from `#454`, OpenAI Family 148
`WordTypes` Parikh `blockType` slope invariance and conditional entropy lower bound, and
`DigitSumset` `(k + 1)^|D|` polynomial sumset collapse. -/
theorem active_carry_cauchy_schwarz_factorisation_and_openai_wordtypes_parikh_sumset :
    (∀ (a_base W_strip : ℝ), -1 ≤ a_base → a_base ≤ 0 → 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∀ (K A : ℕ), 24 ≤ K →
      let M : ℕ := (58 * K) / 100
      let R_max : ℕ := (3 ^ A + 9 * K + 1) / 2 ^ M
      let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
        onesTotal K (extendWord K u) = A}
      let F_mod : ZMod (2 ^ M) → Finset (Fin K → Bool) := fun x =>
        {u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x}
      let F_r : ZMod (2 ^ M) → ℕ → Finset (Fin K → Bool) := fun x r =>
        {u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}
      let N_act : ZMod (2 ^ M) → ℕ := fun x =>
        ((Finset.range (R_max + 1)).filter (fun r => (F_r x r).Nonempty)).card
      let E_exact : ℝ := ∑ x : ZMod (2 ^ M), ∑ r ∈ Finset.range (R_max + 1), ((F_r x r).card : ℝ) ^ 2
      let E_mod : ℝ := ∑ x : ZMod (2 ^ M), ((F_mod x).card : ℝ) ^ 2
      have : NeZero (2 ^ M) := ⟨by positivity⟩
      E_mod ≤ (Finset.univ.sup' Finset.univ_nonempty (fun x : ZMod (2 ^ M) => (N_act x : ℝ))) * E_exact ∧
      E_exact ≤ (27 * (K : ℝ) + 1) * (U.card : ℝ)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (S : OAISelfSimilarSystem ι) (b : ℕ),
      (∀ w : Fin b → ι, (S.completeMap w).1 = ∏ i : ι, S.ratio i ^ (oaiParikhType w i).val) ∧
      S.walkEntropy b - (Fintype.card ι : ℝ) * Real.log ((b : ℝ) + 1) ≤
        oaiCondEntropy (fun w : Fin b → ι => S.wordWeight w)
          (fun w => (S.completeMap w).2) oaiParikhType) ∧
    (∀ {A : Type*} [AddCommMonoid A] [DecidableEq A] (D : Finset A) (k : ℕ),
      ((Finset.univ : Finset (Fin k → D)).image (fun w => ∑ j : Fin k, (w j : A))).card ≤
        (k + 1) ^ D.card) :=
  ⟨fun a_base W_strip ha_lo ha_hi hW_nn hfit K A hK24 =>
    (active_carry_cauchy_schwarz_mod_collision_factorisation a_base W_strip ha_lo ha_hi hW_nn hfit K A hK24).2,
   fun {_ι _ _ _} S b =>
    ⟨fun w => oai_completeMap_slope_parikh S w,
     oai_wordTypes_parikh_conditional_entropy_lower S b⟩,
   fun {_A _ _} D k => oai_digitSumset_poly_card_le D k⟩

end

end CollatzAnalytic.ActiveCarryCauchySchwarzAndOpenAIWordTypesParikhCore

-- APAF Bioinformatics | ActiveCarryCauchySchwarzAndOpenAIWordTypesParikhCore.lean | Approved | 2026-12-16