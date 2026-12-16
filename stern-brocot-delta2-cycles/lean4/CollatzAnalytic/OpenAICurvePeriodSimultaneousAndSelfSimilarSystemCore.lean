import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CollatzAnalytic.OpenAICurvePeriodSimultaneousBase

/-!
# Verbatim OpenAI `SelfSimilar.System` Entropy-Rate & Simultaneous Curve-Period Core (`#450`)

This module formalises clean-room counterparts to the OpenAI `EntropyRateDimension.SelfSimilar.System`
framework and unifies them with the simultaneous/polynomial curve-period bridge proved in
`CollatzAnalytic.OpenAICurvePeriodSimultaneousBase`:
1. **`OAISelfSimilarSystem`:** Finite IFS with contraction ratios `0 < |r_i| < 1`, positive weights
   `∑ w_i = 1`, finite-word affine composition `completeMap`, projected map support and mass,
   walk entropy `walkEntropy`, entropy rate `entropyRate`, and Lyapunov exponent `lyapunov`.
2. **Unconditional Positivity & Sub-Additivity:** `0 < S.lyapunov`, `0 ≤ S.walkEntropy n`,
   `0 ≤ S.entropyRate`, and the exact fibre-merging inequality `S.walkEntropy n ≤ n * H(weight)`
   (yielding `S.entropyRate ≤ H(weight)`), proved solely via log monotonicity and `Real.negMulLog_mul`.
3. **Binary-Carry Instantiation & `#450` Synthesis:** Evaluates `completeMap` and `lyapunov` on the
   binary-carry IFS and combines them with the Dirichlet simultaneous bound (`#450`).
-/

namespace CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore

open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.OpenAICurvePeriodSimultaneousBase

noncomputable section

/-- Clean-room formalisation of OpenAI's self-similar iterated function system `SelfSimilar.System`. -/
structure OAISelfSimilarSystem (ι : Type*) [Fintype ι] where
  ratio : ι → ℝ
  offset : ι → ℝ
  weight : ι → ℝ
  ratio_pos : ∀ i, 0 < |ratio i|
  ratio_lt_one : ∀ i, |ratio i| < 1
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1

namespace OAISelfSimilarSystem

variable {ι : Type*} [Fintype ι]

/-- Single-symbol affine generator `(r_i, t_i)`. -/
def affine (S : OAISelfSimilarSystem ι) (i : ι) : ℝ × ℝ :=
  (S.ratio i, S.offset i)

/-- Length-`n` affine composition `completeMap` sending a word `w : Fin n → ι` to `(∏ r, ∑ prefix*offset)`. -/
def completeMap (S : OAISelfSimilarSystem ι) : {n : ℕ} → (Fin n → ι) → ℝ × ℝ
  | 0, _ => (1, 0)
  | _ + 1, w =>
      let tail := S.completeMap (fun k => w k.succ)
      (S.ratio (w 0) * tail.1, S.ratio (w 0) * tail.2 + S.offset (w 0))

/-- Product probability weight `wordWeight` of a finite symbol word `w : Fin n → ι`. -/
def wordWeight (S : OAISelfSimilarSystem ι) : {n : ℕ} → (Fin n → ι) → ℝ
  | 0, _ => 1
  | _ + 1, w => S.weight (w 0) * S.wordWeight (fun k => w k.succ)

open Classical in
/-- Finite set of distinct affine maps realised at word length `n`. -/
def mapSupport (S : OAISelfSimilarSystem ι) (n : ℕ) : Finset (ℝ × ℝ) :=
  Finset.univ.image (fun w : Fin n → ι => S.completeMap w)

open Classical in
/-- Projected walk mass `mapMass` on a realised affine map `g : ℝ × ℝ` at length `n`. -/
def mapMass (S : OAISelfSimilarSystem ι) (n : ℕ) (g : ℝ × ℝ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → ι => S.completeMap w = g), S.wordWeight w

/-- Base-`e` Shannon entropy of a finite weight vector (in nats). -/
def shannonEntropy (p : ι → ℝ) : ℝ :=
  ∑ i, (p i).negMulLog

/-- Walk entropy `H_n` of the projected semigroup law at length `n`. -/
def walkEntropy (S : OAISelfSimilarSystem ι) (n : ℕ) : ℝ :=
  ∑ g ∈ S.mapSupport n, (S.mapMass n g).negMulLog

/-- Infimum entropy rate `⨅ n : ℕ+, H_n / n` of the self-similar system. -/
def entropyRate (S : OAISelfSimilarSystem ι) : ℝ :=
  ⨅ n : ℕ+, S.walkEntropy n / (n : ℝ)

/-- Base-`2` Lyapunov contraction exponent `- (∑ w_i log |r_i|) / log 2`. -/
def lyapunov (S : OAISelfSimilarSystem ι) : ℝ :=
  -(∑ i, S.weight i * Real.log |S.ratio i|) / Real.log 2

/-- Splitting equivalence between `(Fin (n + 1) → ι)` and `ι × (Fin n → ι)`. -/
def wordSuccEquiv (n : ℕ) : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) where
  toFun w := (w 0, fun k => w k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    ext j
    refine Fin.cases rfl (fun _ => rfl) j
  right_inv p := by
    ext <;> rfl

lemma completeMap_fst_binary_eq {n : ℕ} (S : OAISelfSimilarSystem ι) (r : ℝ)
    (hr : ∀ i, S.ratio i = r) (w : Fin n → ι) :
    (S.completeMap w).1 = r ^ n := by
  induction n with
  | zero => simp [completeMap]
  | succ m ih =>
      simp only [completeMap, hr (w 0), ih (fun k => w k.succ)]
      ring

lemma wordWeight_pos (S : OAISelfSimilarSystem ι) : ∀ {n : ℕ} (w : Fin n → ι), 0 < S.wordWeight w
  | 0, _ => by simp [wordWeight]
  | _ + 1, w => mul_pos (S.weight_pos (w 0)) (S.wordWeight_pos (fun k => w k.succ))

lemma oai_wordWeight_sum_one (S : OAISelfSimilarSystem ι) (n : ℕ) :
    ∑ w : Fin n → ι, S.wordWeight w = 1 := by
  induction n with
  | zero => simp [wordWeight]
  | succ m ih =>
      calc ∑ w : Fin (m + 1) → ι, S.wordWeight w
          = ∑ p : ι × (Fin m → ι), S.wordWeight (Fin.cons p.1 p.2) :=
              Fintype.sum_equiv (wordSuccEquiv m) _
                (fun p => S.wordWeight (Fin.cons p.1 p.2)) (fun _ => rfl)
        _ = ∑ i : ι, ∑ u : Fin m → ι, S.weight i * S.wordWeight u := by
              rw [Fintype.sum_prod_type]; rfl
        _ = ∑ i : ι, S.weight i * (∑ u : Fin m → ι, S.wordWeight u) := by
              refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        _ = 1 := by simp [ih, S.weight_sum]

lemma mapMass_nonneg (S : OAISelfSimilarSystem ι) (n : ℕ) (g : ℝ × ℝ) : 0 ≤ S.mapMass n g :=
  Finset.sum_nonneg (fun w _ => (S.wordWeight_pos w).le)

lemma mapMass_le_one (S : OAISelfSimilarSystem ι) (n : ℕ) (g : ℝ × ℝ) : S.mapMass n g ≤ 1 := by
  unfold mapMass
  calc ∑ w ∈ Finset.univ.filter (fun w : Fin n → ι => S.completeMap w = g), S.wordWeight w
      ≤ ∑ w ∈ Finset.univ, S.wordWeight w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun w _ _ => (S.wordWeight_pos w).le)
    _ = 1 := S.oai_wordWeight_sum_one n

lemma mapMass_pos_of_mem (S : OAISelfSimilarSystem ι) {n : ℕ} {g : ℝ × ℝ}
    (hg : g ∈ S.mapSupport n) : 0 < S.mapMass n g := by
  rcases Finset.mem_image.mp hg with ⟨w, _, rfl⟩
  unfold mapMass
  refine lt_of_lt_of_le (S.wordWeight_pos w) ?_
  exact Finset.single_le_sum (fun u _ => (S.wordWeight_pos u).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Unconditional positivity of the base-`2` Lyapunov exponent on any nonempty system. -/
theorem oai_lyapunov_pos [Nonempty ι] (S : OAISelfSimilarSystem ι) : 0 < S.lyapunov := by
  unfold lyapunov
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i : ι, S.weight i * Real.log |S.ratio i| < 0 := fun i =>
    mul_neg_of_pos_of_neg (S.weight_pos i) (Real.log_neg (S.ratio_pos i) (S.ratio_lt_one i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsum_neg : ∑ i : ι, S.weight i * Real.log |S.ratio i| < 0 := by
    have h := Finset.sum_lt_sum (fun i _ => (hterm i).le) ⟨i₀, Finset.mem_univ _, hterm i₀⟩
    simpa using h
  exact div_pos (neg_pos.mpr hsum_neg) hlog2

/-- Walk entropy `H_n` is unconditionally nonnegative. -/
theorem oai_walkEntropy_nonneg (S : OAISelfSimilarSystem ι) (n : ℕ) : 0 ≤ S.walkEntropy n := by
  unfold walkEntropy
  refine Finset.sum_nonneg (fun g _ => ?_)
  exact Real.negMulLog_nonneg (S.mapMass_nonneg n g) (S.mapMass_le_one n g)

/-- Infimum entropy rate is unconditionally nonnegative. -/
theorem oai_entropyRate_nonneg (S : OAISelfSimilarSystem ι) : 0 ≤ S.entropyRate := by
  unfold entropyRate
  exact Real.iInf_nonneg (fun n => div_nonneg (S.oai_walkEntropy_nonneg n) (by positivity))

private lemma wordWeight_negMulLog_sum (S : OAISelfSimilarSystem ι) (n : ℕ) :
    ∑ w : Fin n → ι, (S.wordWeight w).negMulLog = (n : ℝ) * shannonEntropy S.weight := by
  induction n with
  | zero => simp [wordWeight]
  | succ m ih =>
      calc ∑ w : Fin (m + 1) → ι, (S.wordWeight w).negMulLog
          = ∑ p : ι × (Fin m → ι), (S.wordWeight (Fin.cons p.1 p.2)).negMulLog :=
              Fintype.sum_equiv (wordSuccEquiv m) _
                (fun p => (S.wordWeight (Fin.cons p.1 p.2)).negMulLog) (fun _ => rfl)
        _ = ∑ i : ι, ∑ u : Fin m → ι, (S.weight i * S.wordWeight u).negMulLog := by
              rw [Fintype.sum_prod_type]; rfl
        _ = ∑ i : ι, ∑ u : Fin m → ι,
              (S.wordWeight u * (S.weight i).negMulLog + S.weight i * (S.wordWeight u).negMulLog) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => ?_))
              exact Real.negMulLog_mul (S.weight i) (S.wordWeight u)
        _ = (∑ i : ι, (∑ u : Fin m → ι, S.wordWeight u) * (S.weight i).negMulLog) +
              (∑ i : ι, S.weight i * (∑ u : Fin m → ι, (S.wordWeight u).negMulLog)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ = shannonEntropy S.weight + ((m : ℝ) * shannonEntropy S.weight) := by
              rw [S.oai_wordWeight_sum_one m, ih, ← Finset.sum_mul, S.weight_sum]
              simp [shannonEntropy]
        _ = ((m + 1 : ℕ) : ℝ) * shannonEntropy S.weight := by push_cast; ring

open Classical in
/-- Walk entropy is always bounded above by `n` times the single-step Shannon entropy. -/
theorem oai_walkEntropy_le_n_mul_shannon (S : OAISelfSimilarSystem ι) (n : ℕ) :
    S.walkEntropy n ≤ (n : ℝ) * shannonEntropy S.weight := by
  unfold walkEntropy
  let F : (ℝ × ℝ) → Finset (Fin n → ι) := fun g =>
    Finset.univ.filter (fun w : Fin n → ι => S.completeMap w = g)
  have hfiber_le : ∀ g ∈ S.mapSupport n,
      (S.mapMass n g).negMulLog ≤ ∑ w ∈ F g, (S.wordWeight w).negMulLog := by
    intro g hg
    have hg_pos : 0 < S.mapMass n g := S.mapMass_pos_of_mem hg
    have hsplit : (S.mapMass n g).negMulLog =
        ∑ w ∈ F g, -(S.wordWeight w * Real.log (S.mapMass n g)) := by
      rw [Real.negMulLog_eq_neg]; dsimp only
      rw [show S.mapMass n g = ∑ w ∈ F g, S.wordWeight w from rfl]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum (fun w hw => ?_)
    have hw_pos : 0 < S.wordWeight w := S.wordWeight_pos w
    have hw_le_mass : S.wordWeight w ≤ S.mapMass n g :=
      Finset.single_le_sum (fun u _ => (S.wordWeight_pos u).le) hw
    have hlog_le : Real.log (S.wordWeight w) ≤ Real.log (S.mapMass n g) :=
      Real.log_le_log hw_pos hw_le_mass
    rw [Real.negMulLog_eq_neg]; dsimp only
    exact neg_le_neg (mul_le_mul_of_nonneg_left hlog_le hw_pos.le)
  calc ∑ g ∈ S.mapSupport n, (S.mapMass n g).negMulLog
      ≤ ∑ g ∈ S.mapSupport n, ∑ w ∈ F g, (S.wordWeight w).negMulLog :=
        Finset.sum_le_sum hfiber_le
    _ = ∑ w : Fin n → ι, (S.wordWeight w).negMulLog :=
        Finset.sum_fiberwise_of_maps_to
          (fun w _ => Finset.mem_image_of_mem _ (Finset.mem_univ w))
          (fun w => (S.wordWeight w).negMulLog)
    _ = (n : ℝ) * shannonEntropy S.weight := S.wordWeight_negMulLog_sum n

/-- Infimum entropy rate never exceeds single-step Shannon entropy on any nonempty system. -/
theorem oai_entropyRate_le_shannon [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    S.entropyRate ≤ shannonEntropy S.weight := by
  unfold entropyRate
  have hbdd : BddBelow (Set.range fun n : ℕ+ => S.walkEntropy n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    exact div_nonneg (S.oai_walkEntropy_nonneg n) (by positivity)
  calc ⨅ n : ℕ+, S.walkEntropy n / (n : ℝ)
      ≤ S.walkEntropy 1 / ((1 : ℕ+) : ℝ) := ciInf_le hbdd (1 : ℕ+)
    _ = S.walkEntropy 1 := by simp
    _ ≤ shannonEntropy S.weight := by simpa using S.oai_walkEntropy_le_n_mul_shannon 1

end OAISelfSimilarSystem

/-- Binary-carry iterated function system `(r x, r x + 1)` with uniform weights `1/2`. -/
def binaryCarrySystem (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : OAISelfSimilarSystem (Fin 2) where
  ratio := fun _ => r
  offset := fun b => if b.val = 0 then 0 else 1
  weight := fun _ => 1 / 2
  ratio_pos := fun _ => by rw [abs_of_pos hr0]; exact hr0
  ratio_lt_one := fun _ => by rw [abs_of_pos hr0]; exact hr1
  weight_pos := fun _ => by norm_num
  weight_sum := by norm_num [Fin.sum_univ_two]

lemma binaryCarrySystem_completeMap_fst {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ}
    (w : Fin n → Fin 2) : ((binaryCarrySystem r hr0 hr1).completeMap w).1 = r ^ n :=
  OAISelfSimilarSystem.completeMap_fst_binary_eq (binaryCarrySystem r hr0 hr1) r (fun _ => rfl) w

lemma binaryCarrySystem_lyapunov {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (binaryCarrySystem r hr0 hr1).lyapunov = -Real.log r / Real.log 2 := by
  unfold OAISelfSimilarSystem.lyapunov binaryCarrySystem
  simp only [abs_of_pos hr0, Fin.sum_univ_two]
  ring

/-- **#450 Synthesis: Verbatim OpenAI Simultaneous Curve-Period Bounds & Self-Similar Entropy Rate.**
Unifies:
1. Unconditional Dirichlet simultaneous upper bound `oaiSimultaneousApproxUpper ξ d` (`∀ ξ, d ≥ 1`).
2. `0`-premise `d = 1` equivalence `oaiSimultaneousApproxLower ξ 1 ↔ oaiPolynomialApproxLower ξ 1`
   on `[0, 1]`.
3. `0`-premise `d = 1` equivalence between `oaiSimultaneousApproxLower (log 2 / log 3) 1` and
   `TwoThreeLogIrrationalityExponentTwo`.
4. Unconditional `OAISelfSimilarSystem` positivity (`0 < lyapunov`), walk-entropy sandwich
   `0 ≤ walkEntropy n ≤ n * shannonEntropy weight`, `0 ≤ entropyRate ≤ shannonEntropy weight`,
   and binary-carry Lyapunov identity `-log r / log 2`. -/
theorem openai_curve_period_simultaneous_and_self_similar_system_synthesis :
    (∀ (ξ : ℝ) (d : ℕ), 1 ≤ d → oaiSimultaneousApproxUpper ξ d) ∧
    (∀ {ξ : ℝ}, 0 ≤ ξ → ξ ≤ 1 →
      (oaiSimultaneousApproxLower ξ 1 ↔ oaiPolynomialApproxLower ξ 1)) ∧
    (oaiSimultaneousApproxLower (Real.log 2 / Real.log 3) 1 ↔
      TwoThreeLogIrrationalityExponentTwo) ∧
    (∀ (ι : Type*) [Fintype ι] [Nonempty ι] (S : OAISelfSimilarSystem ι) (n : ℕ),
      0 < S.lyapunov ∧
      0 ≤ S.walkEntropy n ∧
      S.walkEntropy n ≤ (n : ℝ) * OAISelfSimilarSystem.shannonEntropy S.weight ∧
      0 ≤ S.entropyRate ∧
      S.entropyRate ≤ OAISelfSimilarSystem.shannonEntropy S.weight) ∧
    (∀ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1),
      (binaryCarrySystem r hr0 hr1).lyapunov = -Real.log r / Real.log 2) := by
  refine ⟨fun ξ d hd => openai_simultaneous_dirichlet_upper_bound ξ d hd,
    fun h0 h1 => openai_d1_simultaneous_iff_polynomial_lower h0 h1,
    openai_d1_log2_div_log3_iff_two_three_irrationality_exponent_two,
    fun ι _ _ S n => ⟨S.oai_lyapunov_pos, S.oai_walkEntropy_nonneg n,
      S.oai_walkEntropy_le_n_mul_shannon n, S.oai_entropyRate_nonneg,
      S.oai_entropyRate_le_shannon⟩,
    fun hr0 hr1 => binaryCarrySystem_lyapunov hr0 hr1⟩

end

end CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore

-- APAF Bioinformatics | OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore.lean | Approved | 2026-12-16
