/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Subadditive
import CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore

/-!
# OpenAI Family 148 Fekete Walk-Entropy Subadditivity, `S.blocks`, & `NoExactOverlaps` (`#455` Part 1)

Clean-room formalisation extending `OAISelfSimilarSystem` (from `#450`) to OpenAI Family 148
(`BlockWords.lean` & `NoOverlaps.lean`):
1. **Two-Parameter Subadditivity (`0` Premises):** `S.walkEntropy (m + n) ≤ S.walkEntropy m + S.walkEntropy n`
   on arbitrary (even overlapping) systems.
2. **Fekete Limit (`0` Premises):** `Tendsto (fun n : ℕ => S.walkEntropy n / n) atTop (nhds S.entropyRate)`.
3. **`b`-Fold Block System `S.blocks`:** Exact `lyapunov = b * S.lyapunov`, `walkEntropy n = walkEntropy (n * b)`,
   and **exact equality** `(S.blocks hb).entropyRate = b * S.entropyRate` (upgrading `BlockWords.lean`).
4. **Word-Level Overlap Equivalence:** `NoExactOverlaps S ↔ SameLengthNoExactOverlaps S` and
   `SameLengthNoExactOverlaps S → S.walkEntropy n = n * shannonEntropy S.weight` / `S.entropyRate = shannonEntropy S.weight`.
-/

namespace CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase

open scoped BigOperators
open Filter
open CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore
open OAISelfSimilarSystem

noncomputable section

/-- Affine composition `(r₁, t₁) ∘ (r₂, t₂) = (r₁ r₂, r₁ t₂ + t₁)`. -/
def affineComp (g₁ g₂ : ℝ × ℝ) : ℝ × ℝ :=
  (g₁.1 * g₂.1, g₁.1 * g₂.2 + g₁.2)

/-- List-word affine composition matching `OAI.EntropyRateDimension.System.wordAffine`. -/
def wordAffine {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) : List ι → ℝ × ℝ
  | [] => (1, 0)
  | i :: u => affineComp (S.affine i) (wordAffine S u)

lemma wordAffine_append {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) (u v : List ι) :
    wordAffine S (u ++ v) = affineComp (wordAffine S u) (wordAffine S v) := by
  induction u with
  | nil =>
      change wordAffine S v = affineComp (1, 0) (wordAffine S v)
      simp [affineComp]
  | cons i u ih =>
      simp only [List.cons_append, wordAffine, ih]
      simp [affineComp, mul_assoc, mul_add, add_assoc]

lemma wordAffine_ofFn_eq_completeMap {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) :
    ∀ {n : ℕ} (w : Fin n → ι), wordAffine S (List.ofFn w) = S.completeMap w
  | 0, w => by simp [wordAffine, completeMap]
  | m + 1, w => by
      simp only [List.ofFn_succ, wordAffine, affineComp, completeMap, affine]
      have ih := wordAffine_ofFn_eq_completeMap S (fun k => w k.succ)
      rw [ih]

/-- Append equivalence splitting `(Fin (m + n) → ι)` into `(Fin m → ι) × (Fin n → ι)`. -/
def wordAppendEquiv (ι : Type*) (m n : ℕ) : (Fin m → ι) × (Fin n → ι) ≃ (Fin (m + n) → ι) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j))
  left_inv p := by
    ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

lemma completeMap_append {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) {m n : ℕ}
    (u : Fin m → ι) (v : Fin n → ι) :
    S.completeMap (Fin.append u v) = affineComp (S.completeMap u) (S.completeMap v) := by
  rw [← wordAffine_ofFn_eq_completeMap S, ← wordAffine_ofFn_eq_completeMap S u,
    ← wordAffine_ofFn_eq_completeMap S v, List.ofFn_add, wordAffine_append]
  congr 2 <;> ext i <;> simp [Fin.append_left, Fin.append_right]

lemma wordWeight_eq_prod {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) :
    ∀ {m : ℕ} (w : Fin m → ι), S.wordWeight w = ∏ j : Fin m, S.weight (w j)
  | 0, _ => by simp [wordWeight]
  | _ + 1, w => by
      rw [wordWeight, wordWeight_eq_prod S (fun j => w j.succ), Fin.prod_univ_succ]

lemma wordWeight_append {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) {m n : ℕ}
    (u : Fin m → ι) (v : Fin n → ι) :
    S.wordWeight (Fin.append u v) = S.wordWeight u * S.wordWeight v := by
  simp_rw [wordWeight_eq_prod S]
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => by simp

private lemma mapMass_sum_eq_one {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) (n : ℕ) :
    ∑ g ∈ S.mapSupport n, S.mapMass n g = 1 := by
  classical
  unfold mapMass
  calc ∑ g ∈ S.mapSupport n,
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → ι => S.completeMap w = g), S.wordWeight w
      = ∑ w : Fin n → ι, S.wordWeight w :=
        Finset.sum_fiberwise_of_maps_to
          (fun w _ => Finset.mem_image_of_mem _ (Finset.mem_univ w))
          (fun w => S.wordWeight w)
    _ = 1 := S.oai_wordWeight_sum_one n

private lemma mapMass_append_sum {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι)
    (m n : ℕ) (h : ℝ × ℝ) :
    S.mapMass (m + n) h =
      ∑ p ∈ (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h),
        S.mapMass m p.1 * S.mapMass n p.2 := by
  classical
  let F_m : (ℝ × ℝ) → Finset (Fin m → ι) := fun g₁ =>
    Finset.univ.filter (fun u : Fin m → ι => S.completeMap u = g₁)
  let F_n : (ℝ × ℝ) → Finset (Fin n → ι) := fun g₂ =>
    Finset.univ.filter (fun v : Fin n → ι => S.completeMap v = g₂)
  have hprod_sum :
      ∑ p ∈ (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h),
          S.mapMass m p.1 * S.mapMass n p.2 =
        ∑ p ∈ (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h),
          ∑ uv ∈ F_m p.1 ×ˢ F_n p.2, S.wordWeight (Fin.append uv.1 uv.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold mapMass
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact (wordWeight_append S u v).symm
  rw [hprod_sum]
  let Φ : (Fin m → ι) × (Fin n → ι) → (ℝ × ℝ) × (ℝ × ℝ) := fun uv =>
    (S.completeMap uv.1, S.completeMap uv.2)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset ((Fin m → ι) × (Fin n → ι))).filter
      (fun uv => affineComp (S.completeMap uv.1) (S.completeMap uv.2) = h))
    (t := (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h))
    (g := Φ)
    (fun uv huv => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, mapSupport,
        Finset.mem_image] at huv ⊢
      exact ⟨⟨⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩, huv⟩)
    (fun uv => S.wordWeight (Fin.append uv.1 uv.2))
  have hcongr_in : ∀ p ∈ (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h),
      ∑ uv ∈ ((Finset.univ : Finset ((Fin m → ι) × (Fin n → ι))).filter
          (fun uv => affineComp (S.completeMap uv.1) (S.completeMap uv.2) = h)).filter
          (fun uv => Φ uv = p),
        S.wordWeight (Fin.append uv.1 uv.2) =
      ∑ uv ∈ F_m p.1 ×ˢ F_n p.2, S.wordWeight (Fin.append uv.1 uv.2) := by
    intro p hp
    congr 1
    ext uv
    have hp_eq : affineComp p.1 p.2 = h := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, F_m, F_n, Φ]
    constructor
    · rintro ⟨_, hΦ⟩; exact ⟨congrArg Prod.fst hΦ, congrArg Prod.snd hΦ⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2, hp_eq], Prod.ext h1 h2⟩
  have hL : S.mapMass (m + n) h =
      ∑ uv ∈ (Finset.univ : Finset ((Fin m → ι) × (Fin n → ι))).filter
          (fun uv => affineComp (S.completeMap uv.1) (S.completeMap uv.2) = h),
        S.wordWeight (Fin.append uv.1 uv.2) := by
    unfold mapMass
    symm
    refine Finset.sum_bij (fun uv _ => Fin.append uv.1 uv.2)
      (fun uv huv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rw [completeMap_append, huv])
      (fun uv₁ _ uv₂ _ heq => (wordAppendEquiv ι m n).injective heq)
      (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨(wordAppendEquiv ι m n).symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (wordAppendEquiv ι m n).apply_symm_apply w⟩
        have hre : Fin.append ((wordAppendEquiv ι m n).symm w).1
            ((wordAppendEquiv ι m n).symm w).2 = w := (wordAppendEquiv ι m n).apply_symm_apply w
        rw [← completeMap_append, hre, hw])
      (fun _ _ => rfl)
  rw [hL, ← hfib]
  exact Finset.sum_congr rfl hcongr_in

/-- **General Two-Parameter Subadditivity (`0` Premises):**
`S.walkEntropy (m + n) ≤ S.walkEntropy m + S.walkEntropy n` on every `OAISelfSimilarSystem ι`. -/
theorem oai_walkEntropy_add_le {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) (m n : ℕ) :
    S.walkEntropy (m + n) ≤ S.walkEntropy m + S.walkEntropy n := by
  classical
  let q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => S.mapMass m p.1 * S.mapMass n p.2
  have hq_pos : ∀ p ∈ S.mapSupport m ×ˢ S.mapSupport n, 0 < q p := fun p hp => by
    have hm := Finset.mem_product.mp hp
    exact mul_pos (S.mapMass_pos_of_mem hm.1) (S.mapMass_pos_of_mem hm.2)
  have hq_sum_prod :
      ∑ p ∈ S.mapSupport m ×ˢ S.mapSupport n, (q p).negMulLog =
        S.walkEntropy m + S.walkEntropy n := by
    calc ∑ p ∈ S.mapSupport m ×ˢ S.mapSupport n, (q p).negMulLog
        = ∑ g₁ ∈ S.mapSupport m, ∑ g₂ ∈ S.mapSupport n,
            (S.mapMass m g₁ * S.mapMass n g₂).negMulLog := by
          rw [Finset.sum_product]
      _ = ∑ g₁ ∈ S.mapSupport m, ∑ g₂ ∈ S.mapSupport n,
            (S.mapMass n g₂ * (S.mapMass m g₁).negMulLog +
             S.mapMass m g₁ * (S.mapMass n g₂).negMulLog) := by
          refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
          exact Real.negMulLog_mul (S.mapMass m g₁) (S.mapMass n g₂)
      _ = (∑ g₁ ∈ S.mapSupport m, (∑ g₂ ∈ S.mapSupport n, S.mapMass n g₂) * (S.mapMass m g₁).negMulLog) +
            (∑ g₁ ∈ S.mapSupport m, S.mapMass m g₁ * (∑ g₂ ∈ S.mapSupport n, (S.mapMass n g₂).negMulLog)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = S.walkEntropy m + S.walkEntropy n := by
          rw [mapMass_sum_eq_one S n, ← Finset.sum_mul, mapMass_sum_eq_one S m]
          simp [walkEntropy]
  have hfib_le : ∀ h ∈ S.mapSupport (m + n),
      (S.mapMass (m + n) h).negMulLog ≤
        ∑ p ∈ (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h),
          (q p).negMulLog := by
    intro h hh
    rw [mapMass_append_sum S m n h]
    let B := (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h)
    have hM_pos : 0 < ∑ p ∈ B, q p := by
      have hm := S.mapMass_pos_of_mem hh
      rw [mapMass_append_sum S m n h] at hm
      exact hm
    have hsplit : (∑ p ∈ B, q p).negMulLog = ∑ p ∈ B, -(q p * Real.log (∑ p' ∈ B, q p')) := by
      rw [Real.negMulLog_eq_neg]; dsimp only
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_mem : p ∈ S.mapSupport m ×ˢ S.mapSupport n := (Finset.mem_filter.mp hp).1
    have hp_pos : 0 < q p := hq_pos p hp_mem
    have hp_le : q p ≤ ∑ p' ∈ B, q p' :=
      Finset.single_le_sum (fun p' hp' => (hq_pos p' (Finset.mem_filter.mp hp').1).le) hp
    have hlog := Real.log_le_log hp_pos hp_le
    rw [Real.negMulLog_eq_neg]; dsimp only
    exact neg_le_neg (mul_le_mul_of_nonneg_left hlog hp_pos.le)
  calc S.walkEntropy (m + n)
      = ∑ h ∈ S.mapSupport (m + n), (S.mapMass (m + n) h).negMulLog := rfl
    _ ≤ ∑ h ∈ S.mapSupport (m + n),
          ∑ p ∈ (S.mapSupport m ×ˢ S.mapSupport n).filter (fun p => affineComp p.1 p.2 = h),
            (q p).negMulLog := Finset.sum_le_sum hfib_le
    _ = ∑ p ∈ S.mapSupport m ×ˢ S.mapSupport n, (q p).negMulLog := by
        exact Finset.sum_fiberwise_of_maps_to
          (s := S.mapSupport m ×ˢ S.mapSupport n)
          (t := S.mapSupport (m + n))
          (g := fun p => affineComp p.1 p.2)
          (fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            rcases Finset.mem_image.mp h1 with ⟨u, _, hu⟩
            rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
            exact Finset.mem_image.mpr
              ⟨Fin.append u v, Finset.mem_univ _, by rw [completeMap_append, hu, hv]⟩)
          (fun p => (q p).negMulLog)
    _ = S.walkEntropy m + S.walkEntropy n := hq_sum_prod

/-- **Fekete Convergence (`0` Premises):**
`S.walkEntropy n / n` converges to `S.entropyRate = ⨅ n : ℕ+, S.walkEntropy n / n`. -/
theorem oai_walkEntropy_div_tendsto_entropyRate {ι : Type*} [Fintype ι]
    (S : OAISelfSimilarSystem ι) :
    Tendsto (fun n : ℕ => S.walkEntropy n / (n : ℝ)) atTop (nhds S.entropyRate) := by
  have hsub : Subadditive S.walkEntropy := fun m n => oai_walkEntropy_add_le S m n
  have hbdd : BddBelow (Set.range fun n : ℕ => S.walkEntropy n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (S.oai_walkEntropy_nonneg n) (Nat.cast_nonneg n)
  have hlim := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = S.entropyRate := by
    apply le_antisymm
    · refine le_ciInf fun n => ?_
      exact hsub.lim_le_div hbdd n.pos.ne'
    · rw [Subadditive.lim]
      refine le_csInf ⟨S.walkEntropy 1 / ((1 : ℕ) : ℝ), ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
      rintro x ⟨n, hn, rfl⟩
      have hbdd_pos : BddBelow (Set.range fun m : ℕ+ => S.walkEntropy m / (m : ℝ)) := by
        refine ⟨0, ?_⟩; rintro _ ⟨m, rfl⟩
        exact div_nonneg (S.oai_walkEntropy_nonneg m) (by positivity)
      exact ciInf_le hbdd_pos ⟨n, hn⟩
  rwa [hlim_eq] at hlim

/-- `b`-fold block iterated function system `S.blocks b hb` (`1 ≤ b`). -/
def oaiBlocks {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) (b : ℕ) (hb : 1 ≤ b) :
    OAISelfSimilarSystem (Fin b → ι) where
  ratio w := (S.completeMap w).1
  offset w := (S.completeMap w).2
  weight w := S.wordWeight w
  ratio_pos w := by
    have hr : ∀ {k : ℕ} (u : Fin k → ι), 0 < |(S.completeMap u).1| := fun {k} u => by
      induction k with
      | zero => simp [completeMap]
      | succ k' ih =>
          simp only [completeMap, abs_mul]
          exact mul_pos (S.ratio_pos (u 0)) (ih (fun j => u j.succ))
    exact hr w
  ratio_lt_one w := by
    have hr_le : ∀ {k : ℕ} (u : Fin k → ι), |(S.completeMap u).1| ≤ 1 := fun {k} u => by
      induction k with
      | zero => simp [completeMap]
      | succ k' ih =>
          simp only [completeMap, abs_mul]
          calc |S.ratio (u 0)| * |(S.completeMap (fun j => u j.succ)).1|
              ≤ 1 * 1 := mul_le_mul (S.ratio_lt_one _).le (ih _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    simp only [completeMap, abs_mul]
    calc |S.ratio (w 0)| * |(S.completeMap (fun j => w j.succ)).1|
        ≤ |S.ratio (w 0)| * 1 := mul_le_mul_of_nonneg_left (hr_le _) (abs_nonneg _)
      _ < 1 := by simpa using S.ratio_lt_one (w 0)
  weight_pos w := S.wordWeight_pos w
  weight_sum := S.oai_wordWeight_sum_one b

/-- Recursive flattening equivalence `(Fin n → Fin b → ι) ≃ (Fin (n * b) → ι)` preserving
left-to-right `Fin.append` order. -/
def oaiBlockFlattenEquiv (ι : Type*) (b : ℕ) :
    ∀ n : ℕ, (Fin n → Fin b → ι) ≃ (Fin (n * b) → ι)
  | 0 =>
      { toFun := fun _ k => Fin.elim0 (Fin.cast (Nat.zero_mul b) k)
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun _ => funext (fun i => Fin.elim0 i)
        right_inv := fun _ => funext (fun k => Fin.elim0 (Fin.cast (Nat.zero_mul b) k)) }
  | k + 1 =>
      let ih := oaiBlockFlattenEquiv ι b k
      let split1 : (Fin (k + 1) → Fin b → ι) ≃ (Fin b → ι) × (Fin k → Fin b → ι) :=
        wordSuccEquiv k
      let join2 : (Fin b → ι) × (Fin (k * b) → ι) ≃ (Fin ((k + 1) * b) → ι) :=
        (wordAppendEquiv ι b (k * b)).trans
          (Equiv.piCongrLeft (fun _ => ι) (finCongr (by rw [Nat.succ_mul, Nat.add_comm])))
      split1.trans ((Equiv.prodCongr (Equiv.refl _) ih).trans join2)

private lemma completeMap_eq_one_zero_of_len_zero {ι : Type*} [Fintype ι]
    (S : OAISelfSimilarSystem ι) {m : ℕ} (hm : m = 0) (f : Fin m → ι) :
    S.completeMap f = (1, 0) := by
  subst hm; rfl

private lemma wordWeight_eq_one_of_len_zero {ι : Type*} [Fintype ι]
    (S : OAISelfSimilarSystem ι) {m : ℕ} (hm : m = 0) (f : Fin m → ι) :
    S.wordWeight f = 1 := by
  subst hm; rfl

private lemma oaiBlocks_flatten_props {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι)
    (b : ℕ) (hb : 1 ≤ b) : ∀ (n : ℕ) (w : Fin n → Fin b → ι),
      (oaiBlocks S b hb).completeMap w = S.completeMap (oaiBlockFlattenEquiv ι b n w) ∧
      (oaiBlocks S b hb).wordWeight w = S.wordWeight (oaiBlockFlattenEquiv ι b n w)
  | 0, w => by
      have hmap0 := completeMap_eq_one_zero_of_len_zero S (Nat.zero_mul b) (oaiBlockFlattenEquiv ι b 0 w)
      have hwt0 := wordWeight_eq_one_of_len_zero S (Nat.zero_mul b) (oaiBlockFlattenEquiv ι b 0 w)
      simp [completeMap, wordWeight, hmap0, hwt0]
  | k + 1, w => by
      have ih := oaiBlocks_flatten_props S b hb k (fun j => w j.succ)
      have hflat : oaiBlockFlattenEquiv ι b (k + 1) w =
          (fun idx : Fin ((k + 1) * b) =>
            Fin.append (w 0) (oaiBlockFlattenEquiv ι b k (fun j => w j.succ))
              (Fin.cast (by rw [Nat.succ_mul, Nat.add_comm]) idx)) := rfl
      have hcast_map : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : Fin m₁ → ι),
          S.completeMap (fun j : Fin m₂ => f (Fin.cast hm.symm j)) = S.completeMap f := by
        rintro m₁ _ rfl f; rfl
      have hcast_wt : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : Fin m₁ → ι),
          S.wordWeight (fun j : Fin m₂ => f (Fin.cast hm.symm j)) = S.wordWeight f := by
        rintro m₁ _ rfl f; rfl
      have hm_eq : b + k * b = (k + 1) * b := by rw [Nat.succ_mul, Nat.add_comm]
      have hmap_R : S.completeMap (oaiBlockFlattenEquiv ι b (k + 1) w) =
          S.completeMap (Fin.append (w 0) (oaiBlockFlattenEquiv ι b k (fun j => w j.succ))) := by
        rw [hflat]; exact hcast_map hm_eq _
      have hwt_R : S.wordWeight (oaiBlockFlattenEquiv ι b (k + 1) w) =
          S.wordWeight (Fin.append (w 0) (oaiBlockFlattenEquiv ι b k (fun j => w j.succ))) := by
        rw [hflat]; exact hcast_wt hm_eq _
      rw [hmap_R, hwt_R, completeMap_append, wordWeight_append, ← ih.1, ← ih.2]
      refine ⟨?_, ?_⟩ <;> rfl

/-- **`S.blocks` Exact Lyapunov, Walk-Entropy, & Entropy-Rate Scaling (`0` Premises):**
For every `1 ≤ b`:
1. `(oaiBlocks S b hb).lyapunov = b * S.lyapunov`,
2. `(oaiBlocks S b hb).walkEntropy n = S.walkEntropy (n * b)`, and
3. `(oaiBlocks S b hb).entropyRate = b * S.entropyRate` (exact equality via Fekete convergence). -/
theorem oaiBlocks_lyapunov_walkEntropy_and_exact_entropyRate {ι : Type*} [Fintype ι]
    (S : OAISelfSimilarSystem ι) (b : ℕ) (hb : 1 ≤ b) :
    (oaiBlocks S b hb).lyapunov = (b : ℝ) * S.lyapunov ∧
    (∀ n : ℕ, (oaiBlocks S b hb).walkEntropy n = S.walkEntropy (n * b)) ∧
    (oaiBlocks S b hb).entropyRate = (b : ℝ) * S.entropyRate := by
  classical
  have hlyap : (oaiBlocks S b hb).lyapunov = (b : ℝ) * S.lyapunov := by
    have hlog_slope : ∀ {k : ℕ} (w : Fin k → ι),
        Real.log |(S.completeMap w).1| = ∑ j : Fin k, Real.log |S.ratio (w j)| := fun {k} w => by
      induction k with
      | zero => simp [completeMap]
      | succ m ih =>
          simp only [completeMap, abs_mul, Fin.sum_univ_succ]
          rw [Real.log_mul (S.ratio_pos _).ne' (by
            have : ∀ {k'} (u : Fin k' → ι), |(S.completeMap u).1| ≠ 0 := by
              intro k' u; induction k' with
              | zero => simp [completeMap]
              | succ r ih' => simp only [completeMap, abs_mul]; exact mul_ne_zero (S.ratio_pos _).ne' (ih' _)
            exact this _), ih]
    have hsum_wt : ∀ (k : ℕ) (f : ι → ℝ),
        ∑ w : Fin k → ι, S.wordWeight w * ∑ j : Fin k, f (w j) =
          (k : ℝ) * ∑ i : ι, S.weight i * f i := by
      intro k f
      induction k with
      | zero => simp
      | succ m ih =>
          calc ∑ w : Fin (m + 1) → ι, S.wordWeight w * ∑ j : Fin (m + 1), f (w j)
              = ∑ p : ι × (Fin m → ι), (S.weight p.1 * S.wordWeight p.2) *
                  (f p.1 + ∑ j : Fin m, f (p.2 j)) := by
                refine Fintype.sum_equiv (wordSuccEquiv m) _ _ fun w => ?_
                simp [wordWeight, wordSuccEquiv, Fin.sum_univ_succ]
            _ = ∑ i : ι, ∑ u : Fin m → ι, (S.weight i * S.wordWeight u * f i +
                  S.weight i * (S.wordWeight u * ∑ j : Fin m, f (u j))) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
            _ = ∑ i : ι, (S.weight i * f i * (∑ u : Fin m → ι, S.wordWeight u) +
                  S.weight i * (∑ u : Fin m → ι, S.wordWeight u * ∑ j : Fin m, f (u j))) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                congr 1
                simp_rw [mul_right_comm (S.weight i) _ (f i)]
                rw [← Finset.mul_sum]
            _ = (∑ i : ι, S.weight i * f i) + (m : ℝ) * ∑ i : ι, S.weight i * f i := by
                rw [Finset.sum_add_distrib]
                congr 1
                · refine Finset.sum_congr rfl fun i _ => by rw [S.oai_wordWeight_sum_one m, mul_one]
                · rw [ih, ← Finset.sum_mul, S.weight_sum, one_mul]
            _ = ((m + 1 : ℕ) : ℝ) * ∑ i : ι, S.weight i * f i := by push_cast; ring
    unfold lyapunov oaiBlocks
    dsimp only
    simp_rw [hlog_slope, hsum_wt b (fun i => Real.log |S.ratio i|)]
    ring
  have hwalk : ∀ n : ℕ, (oaiBlocks S b hb).walkEntropy n = S.walkEntropy (n * b) := by
    intro n
    let e := oaiBlockFlattenEquiv ι b n
    have hprops := oaiBlocks_flatten_props S b hb n
    have hsupp : (oaiBlocks S b hb).mapSupport n = S.mapSupport (n * b) := by
      ext g
      simp only [mapSupport, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨e w, (hprops w).1.symm⟩
      · rintro ⟨u, rfl⟩; exact ⟨e.symm u, by rw [(hprops (e.symm u)).1, e.apply_symm_apply]⟩
    have hmass : ∀ g, (oaiBlocks S b hb).mapMass n g = S.mapMass (n * b) g := fun g => by
      unfold mapMass
      refine Finset.sum_bij (fun w _ => e w)
        (fun w hw => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rw [← (hprops w).1, hw])
        (fun w₁ _ w₂ _ heq => e.injective heq)
        (fun u hu => ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [(hprops (e.symm u)).1, e.apply_symm_apply]
          exact (Finset.mem_filter.mp hu).2⟩, e.apply_symm_apply u⟩)
        (fun w _ => (hprops w).2)
    unfold walkEntropy
    rw [hsupp]
    refine Finset.sum_congr rfl fun g _ => by rw [hmass g]
  have hrate : (oaiBlocks S b hb).entropyRate = (b : ℝ) * S.entropyRate := by
    have ht_blocks := oai_walkEntropy_div_tendsto_entropyRate (oaiBlocks S b hb)
    have ht_S := oai_walkEntropy_div_tendsto_entropyRate S
    have hmul_tend : Tendsto (fun n : ℕ => n * b) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨M, fun n hn => le_trans hn (Nat.le_mul_of_pos_right n hb)⟩
    have ht_sub := (ht_S.comp hmul_tend).const_mul (b : ℝ)
    have heq_fn : ∀ᶠ n : ℕ in atTop,
        (b : ℝ) * (S.walkEntropy (n * b) / ((n * b : ℕ) : ℝ)) =
          (oaiBlocks S b hb).walkEntropy n / (n : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun n hn => ?_
      have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hwalk n]
      push_cast
      field_simp [hbR, hnR]
    exact tendsto_nhds_unique (ht_blocks.congr' (heq_fn.mono fun _ h => h.symm)) ht_sub
  exact ⟨hlyap, hwalk, hrate⟩

/-- Absence of overlaps across all finite words (`NoExactOverlaps`). -/
def OAINoExactOverlaps {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) : Prop :=
  Function.Injective (wordAffine S)

/-- Absence of overlaps at every fixed word length (`SameLengthNoExactOverlaps`). -/
def OAISameLengthNoExactOverlaps {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι) : Prop :=
  ∀ n : ℕ, Function.Injective (fun w : Fin n → ι => S.completeMap w)

private lemma wordAffine_slope_pos {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι)
    (u : List ι) : 0 < |(wordAffine S u).1| := by
  induction u with
  | nil => simp [wordAffine]
  | cons i u ih => simpa only [wordAffine, affineComp, affine, abs_mul] using mul_pos (S.ratio_pos i) ih

private lemma wordAffine_slope_lt_one {ι : Type*} [Fintype ι] (S : OAISelfSimilarSystem ι)
    {u : List ι} (hu : u ≠ []) : |(wordAffine S u).1| < 1 := by
  have hle : ∀ v : List ι, |(wordAffine S v).1| ≤ 1 := fun v => by
    induction v with
    | nil => simp [wordAffine]
    | cons i v ih =>
        simp only [wordAffine, affineComp, affine, abs_mul]
        calc |S.ratio i| * |(wordAffine S v).1| ≤ 1 * 1 := mul_le_mul (S.ratio_lt_one i).le ih (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
  cases u with
  | nil => exact absurd rfl hu
  | cons i u =>
      simp only [wordAffine, affineComp, affine, abs_mul]
      calc |S.ratio i| * |(wordAffine S u).1| ≤ |S.ratio i| * 1 := mul_le_mul_of_nonneg_left (hle u) (abs_nonneg _)
        _ < 1 := by simpa using S.ratio_lt_one i

private lemma prefix_comparison_list {α : Type*} (u v x y : List α) (h : u ++ x = v ++ y) :
    (∃ w, v = u ++ w) ∨ (∃ w, u = v ++ w) := by
  induction u generalizing v with
  | nil => exact Or.inl ⟨v, rfl⟩
  | cons a u ih =>
      cases v with
      | nil => exact Or.inr ⟨a :: u, rfl⟩
      | cons b v =>
          simp only [List.cons_append, List.cons.injEq] at h
          rcases h with ⟨rfl, ht⟩
          rcases ih v ht with ⟨w, hw⟩ | ⟨w, hw⟩
          · exact Or.inl ⟨w, by simp [hw]⟩
          · exact Or.inr ⟨w, by simp [hw]⟩

/-- **Verbatim OpenAI `NoExactOverlaps ↔ SameLengthNoExactOverlaps` & Shannon-Entropy Collapse (`0` Premises):** -/
theorem oai_noExactOverlaps_iff_sameLength_and_shannon {ι : Type*} [Fintype ι]
    (S : OAISelfSimilarSystem ι) :
    (OAINoExactOverlaps S ↔ OAISameLengthNoExactOverlaps S) ∧
    (OAISameLengthNoExactOverlaps S →
      (∀ n : ℕ, S.walkEntropy n = (n : ℝ) * shannonEntropy S.weight) ∧
      ([Nonempty ι] → S.entropyRate = shannonEntropy S.weight)) := by
  classical
  have hiff : OAINoExactOverlaps S ↔ OAISameLengthNoExactOverlaps S := by
    constructor
    · intro h n u v heq
      have heq' : S.completeMap u = S.completeMap v := heq
      have he : wordAffine S (List.ofFn u) = wordAffine S (List.ofFn v) := by
        rw [wordAffine_ofFn_eq_completeMap, wordAffine_ofFn_eq_completeMap, heq']
      exact List.ofFn_injective (h he)
    · intro h u v heq
      by_cases hu : u = []
      · subst hu
        by_contra hv0
        have hs := congrArg Prod.fst heq
        simp only [wordAffine] at hs
        have hlt := wordAffine_slope_lt_one S (Ne.symm hv0)
        rw [← hs, abs_one] at hlt
        exact lt_irrefl 1 hlt
      by_cases hv : v = []
      · subst hv
        by_contra hu0
        have hs := congrArg Prod.fst heq
        simp only [wordAffine] at hs
        have hlt := wordAffine_slope_lt_one S hu0
        rw [hs, abs_one] at hlt
        exact lt_irrefl 1 hlt
      by_contra hne
      have he_uv : wordAffine S (u ++ v) = wordAffine S (v ++ u) := by
        rw [wordAffine_append, wordAffine_append, heq]
      have hlen : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
      have hlist : ∀ (a b : List ι), a.length = b.length → wordAffine S a = wordAffine S b → a = b := by
        intro a b hl hab
        have hmap : S.completeMap (fun i : Fin a.length => a[i]) =
            S.completeMap (fun i : Fin a.length => b[i.val]'(hl ▸ i.isLt)) := by
          rw [← wordAffine_ofFn_eq_completeMap, ← wordAffine_ofFn_eq_completeMap]
          have ha_ofFn : List.ofFn (fun i : Fin a.length => a[i]) = a := by simp
          have hb_ofFn : List.ofFn (fun i : Fin a.length => b[i.val]'(hl ▸ i.isLt)) = b :=
            List.ext_getElem (by simp [hl]) (fun _ _ _ => by simp)
          rw [ha_ofFn, hb_ofFn, hab]
        have hfn := h a.length hmap
        exact List.ext_getElem hl fun i hi1 _ => by
          simpa using congrArg (fun f : Fin a.length → ι => f ⟨i, hi1⟩) hfn
      have heq_concat := hlist (u ++ v) (v ++ u) hlen he_uv
      have heq_pref : ∀ p q : List ι, wordAffine S p = wordAffine S (p ++ q) → q = [] := by
        intro p q hpq
        have hs := congrArg Prod.fst hpq
        rw [wordAffine_append] at hs
        have hpos : (wordAffine S p).1 ≠ 0 := abs_pos.mp (wordAffine_slope_pos S p)
        have h1 : (wordAffine S q).1 = 1 := mul_left_cancel₀ hpos (by simpa [affineComp] using hs.symm)
        by_contra hq0
        have hlt := wordAffine_slope_lt_one S hq0
        rw [h1, abs_one] at hlt
        exact lt_irrefl 1 hlt
      rcases prefix_comparison_list u v v u heq_concat with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hw0 := heq_pref u w (hw ▸ heq)
        exact hne (by simpa [hw0] using hw.symm)
      · have hw0 := heq_pref v w (hw ▸ heq.symm)
        exact hne (by simpa [hw0] using hw)
  refine ⟨hiff, fun hinj => ?_⟩
  have hwalk : ∀ n : ℕ, S.walkEntropy n = (n : ℝ) * shannonEntropy S.weight := fun n => by
    have heq_sum :
        ∑ g ∈ S.mapSupport n, (S.mapMass n g).negMulLog =
          ∑ w : Fin n → ι, (S.wordWeight w).negMulLog := by
      unfold mapSupport
      rw [Finset.sum_image (fun u _ v _ h => hinj n h)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hfilt : Finset.univ.filter (fun u : Fin n → ι => S.completeMap u = S.completeMap w) = {w} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hinj n h, fun h => h ▸ rfl⟩
      unfold mapMass
      rw [hfilt, Finset.sum_singleton]
    have hneg_sum : ∀ m : ℕ, ∑ w : Fin m → ι, (S.wordWeight w).negMulLog = (m : ℝ) * shannonEntropy S.weight := by
      intro m
      induction m with
      | zero => simp [wordWeight]
      | succ m ih =>
          calc ∑ w : Fin (m + 1) → ι, (S.wordWeight w).negMulLog
              = ∑ p : ι × (Fin m → ι), (S.wordWeight (Fin.cons p.1 p.2)).negMulLog :=
                  Fintype.sum_equiv (wordSuccEquiv m) _ _ fun _ => rfl
            _ = ∑ i : ι, ∑ u : Fin m → ι, (S.weight i * S.wordWeight u).negMulLog := by
                  rw [Fintype.sum_prod_type]; rfl
            _ = ∑ i : ι, ∑ u : Fin m → ι,
                  (S.wordWeight u * (S.weight i).negMulLog + S.weight i * (S.wordWeight u).negMulLog) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
                    Real.negMulLog_mul _ _
            _ = (∑ i : ι, (∑ u : Fin m → ι, S.wordWeight u) * (S.weight i).negMulLog) +
                  (∑ i : ι, S.weight i * ∑ u : Fin m → ι, (S.wordWeight u).negMulLog) := by
                  simp_rw [Finset.sum_add_distrib]
                  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
                  · rw [← Finset.sum_mul]
                  · rw [← Finset.mul_sum]
            _ = shannonEntropy S.weight + (m : ℝ) * shannonEntropy S.weight := by
                  rw [S.oai_wordWeight_sum_one m, ih, ← Finset.sum_mul, S.weight_sum]
                  simp [shannonEntropy]
            _ = ((m + 1 : ℕ) : ℝ) * shannonEntropy S.weight := by push_cast; ring
    exact heq_sum.trans (hneg_sum n)
  refine ⟨hwalk, fun {_inst} => ?_⟩
  have heq_const : ∀ n : ℕ+, S.walkEntropy n / (n : ℝ) = shannonEntropy S.weight := fun n => by
    rw [hwalk n]
    have hnR : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnR]
  unfold entropyRate
  simp_rw [heq_const]
  exact ciInf_const

end

end CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase

-- APAF Bioinformatics | OpenAISelfSimilarSubadditivityBlocksBase.lean | Approved | 2026-12-16
