/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.OddCShaikEnvelopeBase
import PostTaoBridge.SuperOrliczStepDecay
import PostTaoBridge.OddCFirstPassageCoarseCouplingCore

/-!
# Twisted Fixed-Sum Finite DFT Decoupling & Strong-Markov Renewal Base (`PT #329`)

Zero-`MeasureTheory`, zero-Rhin, parameterised engine feeding `OddCUnconditionalTopTransferCore`
(PT #330), assuming only `hdec_all : AllLevelTwistedFourierDecay`.
Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`, `ProofAtlas` / `Erdos1135`),
Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`),
and Terence Tao (`arXiv:1909.03562`).
Honest scope: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCTwistedFixedSumDFTBase

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSyracuseCharacteristic PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SuperOrliczStepDecay PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase

noncomputable section

/-! ## 1. Finite DFT Orthogonality Indicator & Characteristic Norm -/

/-- Finite discrete Fourier orthogonality indicator detecting `v ≡ S (mod Q)`. -/
def discreteDFTIndicator (Q S v : ℕ) : ℂ :=
  (1 / (Q : ℂ)) * ∑ j : Fin Q,
    Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((v : ℂ) - (S : ℂ)) / (Q : ℂ)))

private lemma norm_exp_dft_diff (Q j v S : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * ((v : ℂ) - (S : ℂ)) / (Q : ℂ)))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * ((j : ℂ) * ((v : ℂ) - (S : ℂ)) / (Q : ℂ)) =
      ((2 * Real.pi * ((j : ℝ) * ((v : ℝ) - (S : ℝ)) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem discreteDFTIndicator_eq_mod_ite {Q S v : ℕ} (hQ : 1 ≤ Q) (hS : S < Q) :
    discreteDFTIndicator Q S v = if v % Q = S then 1 else 0 := by
  unfold discreteDFTIndicator
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hmod : v % Q = S
  · simp only [hmod, ↓reduceIte]
    have ht : ∀ j : Fin Q, Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((v : ℂ) - (S : ℂ)) / (Q : ℂ))) = 1 := fun j => by
      obtain ⟨k, hk⟩ : (Q : ℤ) ∣ (v : ℤ) - (S : ℤ) := ⟨((v / Q : ℕ) : ℤ), by
        linarith [show (v : ℤ) = (Q : ℤ) * ((v / Q : ℕ) : ℤ) + (S : ℤ) by exact_mod_cast (by rw [← hmod]; exact (Nat.div_add_mod v Q).symm : v = Q * (v / Q) + S)]⟩
      rw [show (v : ℂ) - (S : ℂ) = (Q : ℂ) * (k : ℂ) by exact_mod_cast hk, show 2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((Q : ℂ) * (k : ℂ)) / (Q : ℂ)) =
          (((j.1 : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hQ_ne]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((j.1 : ℤ) * k)
    simp_rw [ht]; simp [hQ_ne]
  · simp only [hmod, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((v : ℂ) - (S : ℂ)) / (Q : ℂ)))
    have hsum : ∑ j : Fin Q, Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((v : ℂ) - (S : ℂ)) / (Q : ℂ))) = ∑ j ∈ Finset.range Q, ζ ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) Q]; exact Finset.sum_congr rfl fun j _ => by dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hζ_ne : ζ ≠ 1 := fun h1 => by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hdiv := mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0)
        (show (2 * Real.pi * Complex.I) * (((v : ℂ) - (S : ℂ)) / (Q : ℂ)) = (2 * Real.pi * Complex.I) * (k : ℂ) by linear_combination hk)
      have hz : (v : ℤ) - (S : ℤ) = k * (Q : ℤ) := by exact_mod_cast (show ((v : ℤ) - (S : ℤ) : ℂ) = (k : ℂ) * (Q : ℂ) by push_cast; field_simp [hQ_ne] at hdiv; linear_combination hdiv)
      exact hmod (by exact_mod_cast (show (v : ℤ) % (Q : ℤ) = (S : ℤ) by rw [show (v : ℤ) = (S : ℤ) + (Q : ℤ) * k by linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hS)]))
    have hζ_pow : ζ ^ Q = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul, show (Q : ℂ) * (2 * Real.pi * Complex.I * (((v : ℂ) - (S : ℂ)) / (Q : ℂ))) = (((v : ℤ) - (S : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hQ_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I ((v : ℤ) - (S : ℤ))
    rw [hsum, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

theorem discreteDFTIndicator_eq_ite {Q S v : ℕ} (hQ : 1 ≤ Q) (hS : S < Q) (hv : v < Q) :
    discreteDFTIndicator Q S v = if v = S then 1 else 0 := by
  rw [discreteDFTIndicator_eq_mod_ite hQ hS, Nat.mod_eq_of_lt hv]

theorem norm_discreteDFTIndicator_le_one (Q S v : ℕ) : ‖discreteDFTIndicator Q S v‖ ≤ 1 := by
  unfold discreteDFTIndicator
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (norm_exp_dft_diff Q j.1 v S).le)) (by positivity)).trans_eq
      (by simp [Nat.cast_ne_zero.mpr hQ])

theorem norm_twistedStepChar_le_one (θ : ℝ) : ‖twistedStepChar θ‖ ≤ 1 := by
  have hsq : ‖twistedStepChar θ‖ ^ 2 ≤ 1 := by
    rw [twisted_geometric_characteristic_modulus_and_gaussian_decay.2.1 θ]
    exact div_le_one_of_le₀ (by linarith [Real.cos_le_one θ]) (by linarith [Real.cos_le_one θ])
  nlinarith [norm_nonneg (twistedStepChar θ)]

/-! ## 2. Fixed-Sum Offset Probability, Negative-Binomial Law, & Tail Chernoff -/

/-- Exact probability that an i.i.d. `Geom(1/2)^m` tuple sums to `S` and has offset `w` mod `3^m`. -/
def geomPairProb (m S : ℕ) (w : ZMod (3 ^ m)) : ℝ :=
  geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow m) l = w ∧ l.sum = S then (1 : ℝ) else 0)

/-- Exact probability that an i.i.d. `Geom(1/2)^k` tuple sums to `d`.
    Equals `C(d - 1, k - 1) * 2^(-d)` for `1 ≤ k ≤ d` and vanishes for `d < k`. -/
def negBinProb (k d : ℕ) : ℝ := geomRealTupleExpect k (fun l => if l.sum = d then (1 : ℝ) else 0)

theorem geomPairProb_nonneg (m S : ℕ) (w : ZMod (3 ^ m)) : 0 ≤ geomPairProb m S w := geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
theorem negBinProb_nonneg (k d : ℕ) : 0 ≤ negBinProb k d := geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
theorem negBinProb_zero_left (d : ℕ) : negBinProb 0 d = if d = 0 then 1 else 0 := by simp [negBinProb, geomRealTupleExpect, eq_comm]

theorem negBinProb_eq_zero_of_lt {k d : ℕ} (h : d < k) : negBinProb k d = 0 := by
  have hlen : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := fun l hl => by
    induction l with | nil => simp | cons a r ih =>
      have := hl a (by simp); have := ih fun x hx => hl x (by simp [hx]); simp; omega
  exact (geomRealTupleExpect_congr_len k _ (fun _ => 0) fun l hl hp => by
    have := hlen l hp; simp [show l.sum ≠ d by omega]).trans
    (by rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, zero_mul])

private lemma sum_boundedLists_eq_expect_of_sum_le {m K : ℕ} (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1)
    (hsupp : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → K < l.sum → G l = 0) :
    ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l = geomRealTupleExpect m G := by
  have hbd : ∀ n : ℕ, |geomRealTupleExpect m G - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l| ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ (K + n) := fun n => by
    rw [Finset.sum_subset (fun l hl => by
        rcases (boundedLists_mem_iff m K l).mp hl with ⟨h1, h2⟩
        exact (boundedLists_mem_iff m (K + n) l).mpr ⟨h1, fun a ha => ⟨(h2 a ha).1, by have := (h2 a ha).2; omega⟩⟩)
      fun l hl hnot => by
        rcases (boundedLists_mem_iff m (K + n) l).mp hl with ⟨hlen, hbd⟩
        rw [hsupp l hlen (fun a ha => (hbd a ha).1) (by
          by_contra hle; exact hnot ((boundedLists_mem_iff m K l).mpr
            ⟨hlen, fun a ha => ⟨(hbd a ha).1, le_trans (nat_le_list_sum ha) (by omega)⟩⟩)), mul_zero]]
    exact abs_geomRealTupleExpect_sub_boundedLists m (K + n) G hG
  have htend : Filter.Tendsto (fun n : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ (K + n)) Filter.atTop (nhds 0) := by
    simpa [pow_add, mul_assoc] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((m : ℝ) * (1 / 2 : ℝ) ^ K)
  linarith [abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbd)]

theorem sum_boundedLists_eq_geomPairProb {m K S : ℕ} (hSK : S ≤ K) (w : ZMod (3 ^ m)) :
    have := neZero_three_pow m
    ∑ l ∈ (boundedLists m K).filter (fun l => syracIterOffset (halfMod3Pow m) l = w ∧ l.sum = S),
      (1 / 2 : ℝ) ^ l.sum = geomPairProb m S w := by
  unfold geomPairProb; rw [Finset.sum_filter]
  simp_rw [show ∀ l : List ℕ, (if syracIterOffset (halfMod3Pow m) l = w ∧ l.sum = S then (1 / 2 : ℝ) ^ l.sum else 0) =
      (1 / 2 : ℝ) ^ l.sum * (if syracIterOffset (halfMod3Pow m) l = w ∧ l.sum = S then (1 : ℝ) else 0)
    from fun _ => by split_ifs <;> ring]
  exact sum_boundedLists_eq_expect_of_sum_le _ (fun _ _ _ => by split_ifs <;> norm_num)
    (fun l _ _ hgt => ite_eq_right fun h => by omega)

private lemma sum_zmod_ind_eq_expect {m k : ℕ} (g : List ℕ → ZMod (3 ^ k)) (P : List ℕ → Prop) [DecidablePred P] :
    ∑ w : ZMod (3 ^ k), geomRealTupleExpect m (fun l => if g l = w ∧ P l then (1 : ℝ) else 0) =
      geomRealTupleExpect m (fun l => if P l then (1 : ℝ) else 0) := by
  rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
    (fun w l => if g l = w ∧ P l then (1 : ℝ) else 0) (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  exact geomRealTupleExpect_congr_len m _ _ fun l _ _ => by
    rw [show (∑ w : ZMod (3 ^ k), if g l = w ∧ P l then (1 : ℝ) else 0) =
        ∑ w : ZMod (3 ^ k), if w = g l then (if P l then (1 : ℝ) else 0) else 0 from
      Finset.sum_congr rfl fun w _ => by by_cases hw : w = g l <;> [subst hw; skip] <;> simp [*, Ne.symm],
      Finset.sum_ite_eq' Finset.univ]; simp

theorem sum_geomPairProb_eq_negBinProb (m S : ℕ) :
    have := neZero_three_pow m
    ∑ w : ZMod (3 ^ m), geomPairProb m S w = negBinProb m S :=
  sum_zmod_ind_eq_expect (fun l => syracIterOffset (halfMod3Pow m) l) (fun l => l.sum = S)

private lemma geomRealExpect_pow_eq {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) ∧ geomRealExpect (fun a => t ^ a) = t / (2 - t) := by
  have hr : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) = fun k => (t / 2) * (t / 2) ^ k :=
    funext fun k => by rw [pow_succ']; ring
  exact ⟨by rw [hr]; exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _,
    by unfold geomRealExpect; rw [hr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]; field_simp [show (2 - t : ℝ) ≠ 0 by linarith]⟩

private lemma list_map_pow_prod_eq (t : ℝ) (l : List ℕ) : (l.map fun a => t ^ a).prod = t ^ l.sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, pow_add]

theorem geomRealTupleExpect_ge_chernoff_nine_tenths {m Q : ℕ} (hQ : 4 * m ≤ Q) :
    geomRealTupleExpect m (fun l => if Q ≤ l.sum then (1 : ℝ) else 0) ≤ (9 / 10 : ℝ) ^ Q := by
  obtain ⟨hsum, hval⟩ := geomRealExpect_pow_eq (t := 3 / 2) (by norm_num) (by norm_num)
  have hind := geomRealTupleExpect_indicator_le_prod (m := m) (P := fun l => Q ≤ l.sum)
    (f := fun a => (3 / 2 : ℝ) ^ a) (C := (2 / 3 : ℝ) ^ Q) (by positivity) (fun _ => by positivity) hsum
    fun l _ _ hle => by rw [list_map_pow_prod_eq]; exact (show (1 : ℝ) = (2 / 3 : ℝ) ^ Q * (3 / 2 : ℝ) ^ Q by
      rw [← mul_pow]; norm_num).trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle) (by positivity))
  rw [hval, show ((3 / 2 : ℝ) / (2 - 3 / 2) : ℝ) = 3 by norm_num] at hind
  refine hind.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_)
  calc ((2 / 3 : ℝ) ^ Q * (3 : ℝ) ^ m) ^ 4 = ((2 / 3 : ℝ) ^ 4) ^ Q * ((3 : ℝ) ^ m) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm Q 4, pow_mul]
    _ ≤ ((2 / 3 : ℝ) ^ 4) ^ Q * (3 : ℝ) ^ Q := mul_le_mul_of_nonneg_left
        (by rw [← pow_mul, mul_comm m 4]; exact pow_le_pow_right₀ (by norm_num) hQ) (by positivity)
    _ = (16 / 27 : ℝ) ^ Q := by rw [← mul_pow]; norm_num
    _ ≤ ((9 / 10 : ℝ) ^ 4) ^ Q := pow_le_pow_left₀ (by norm_num) (by norm_num) Q
    _ = ((9 / 10 : ℝ) ^ Q) ^ 4 := by rw [← pow_mul, mul_comm 4 Q, pow_mul]

theorem sum_negBinProb_range_le_one (k Q : ℕ) : ∑ d ∈ Finset.range Q, negBinProb k d ≤ 1 := by
  unfold negBinProb
  rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range Q) k 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun _ _ _ => by rw [Finset.sum_ite_eq]; split_ifs <;> norm_num

theorem negBinProb_eq_choose {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    negBinProb k d = (Nat.choose (d - 1) (k - 1) : ℝ) * (1 / 2 : ℝ) ^ d := by
  induction k, hk using Nat.le_induction generalizing d with
  | base =>
    simp only [negBinProb, geomRealTupleExpect, List.sum_cons, List.sum_nil, add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    unfold geomRealExpect; rw [tsum_eq_single (d - 1) fun j hj => by simp [show j + 1 ≠ d by omega]]; simp [Nat.sub_add_cancel hkd]
  | succ k hk ih =>
    let g : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if a + l.sum = d then (1 : ℝ) else 0)
    have hstep : negBinProb (k + 1) d = ∑ j ∈ Finset.range (d - k), (1 / 2 : ℝ) ^ (j + 1) * negBinProb k (d - (j + 1)) := by
      change (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * geomRealTupleExpect k (fun l => if ((j + 1) :: l).sum = d then (1 : ℝ) else 0)) = _
      simp_rw [show ∀ j : ℕ, geomRealTupleExpect k (fun l => if ((j + 1) :: l).sum = d then (1 : ℝ) else 0) = g (j + 1) from
        fun j => geomRealTupleExpect_congr_len k _ _ fun l _ _ => by by_cases h : j + 1 + l.sum = d <;> simp [List.sum_cons, h]]
      rw [tsum_eq_sum (s := Finset.range (d - k)) fun j hj => by
        have hjk : d - k ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj)
        have h0 : g (j + 1) = 0 := by
          dsimp only [g]; by_cases hgt : d < j + 1
          · exact (geomRealTupleExpect_congr_len k _ (fun _ => 0) fun l _ _ => ite_eq_right (by omega : j + 1 + l.sum ≠ d)).trans
              (by rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring, geomRealTupleExpect_mul_left, zero_mul])
          · exact (geomRealTupleExpect_congr_len k _ (fun l => if l.sum = d - (j + 1) then (1 : ℝ) else 0)
              fun l _ _ => by congr 1; exact propext (by omega)).trans (negBinProb_eq_zero_of_lt (by omega))
        rw [h0, mul_zero]]
      exact Finset.sum_congr rfl fun j hj => by congr 1; exact geomRealTupleExpect_congr_len k _ _ fun l _ _ => by congr 1; exact propext (by have := Finset.mem_range.mp hj; omega)
    rw [hstep, Finset.sum_congr rfl (fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [ih (by omega), show d - (j + 1) - 1 = d - j - 2 by omega,
        show (1 / 2 : ℝ) ^ (j + 1) * ((Nat.choose (d - j - 2) (k - 1) : ℝ) * (1 / 2 : ℝ) ^ (d - (j + 1))) =
          (Nat.choose (d - j - 2) (k - 1) : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (d - (j + 1))) by ring, ← pow_add, Nat.add_sub_cancel' (by omega)]), ← Finset.sum_mul]
    congr 1; exact_mod_cast (by
      have hhs : ∀ m q : ℕ, ∑ i ∈ Finset.range m, Nat.choose (i + q) q = Nat.choose (m + q) (q + 1) := fun m q => by
        induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, ihm, Nat.add_right_comm m 1 q, Nat.choose_succ_succ, add_comm]
      have hrev : ∑ j ∈ Finset.range (d - k), Nat.choose (d - j - 2) (k - 1) = ∑ i ∈ Finset.range (d - k), Nat.choose (i + (k - 1)) (k - 1) :=
        Finset.sum_nbij' (fun j => d - k - 1 - j) (fun i => d - k - 1 - i)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
          (fun j hj => by have := Finset.mem_range.mp hj; omega) (fun i hi => by have := Finset.mem_range.mp hi; omega) (fun j hj => by congr 1; have := Finset.mem_range.mp hj; omega)
      rw [hrev, hhs (d - k) (k - 1), show d - k + (k - 1) = d - 1 by omega, show k - 1 + 1 = k by omega]; simp :
      ∑ j ∈ Finset.range (d - k), Nat.choose (d - j - 2) (k - 1) = Nat.choose (d - 1) (k + 1 - 1))

private lemma sum_projMod3Pow_fibre_dft {a b : ℕ} (hab : a ≤ b) (f : ZMod (3 ^ a) → ℝ) :
    ∑ w : ZMod (3 ^ b), f (projMod3Pow b a hab w) = (3 : ℝ) ^ (b - a) * ∑ u : ZMod (3 ^ a), f u := by
  induction b with
  | zero => have : a = 0 := Nat.eq_zero_of_le_zero hab; subst this; simp [projMod3Pow]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp [projMod3Pow]
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt
      simp_rw [show ∀ w : ZMod (3 ^ (k + 1)), projMod3Pow (k + 1) a hab w = projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w) from fun w =>
        (RingHom.congr_fun (ZMod.castHom_comp (Nat.pow_dvd_pow 3 hak) (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm]
      have hstep : ∑ w : ZMod (3 ^ (k + 1)), f (projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w)) = 3 * ∑ v : ZMod (3 ^ k), f (projMod3Pow k a hak v) := by
        calc _ = ∑ w : ZMod (3 ^ (k + 1)), ∑ v : ZMod (3 ^ k), if projMod3Pow (k + 1) k (Nat.le_succ k) w = v then f (projMod3Pow k a hak v) else 0 := Finset.sum_congr rfl fun _ _ => by simp
          _ = ∑ v : ZMod (3 ^ k), 3 * f (projMod3Pow k a hak v) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
              set w0 : ZMod (3 ^ (k + 1)) := (v.val : ZMod (3 ^ (k + 1)))
              have hp0 : projMod3Pow (k + 1) k (Nat.le_succ k) w0 = v := by unfold projMod3Pow; simp [w0]
              have hsc := congrArg Complex.re (sum_fiber_eq_marginal3C k (fun x => if projMod3Pow (k + 1) k (Nat.le_succ k) x = v then (f (projMod3Pow k a hak v) : ℂ) else 0) w0)
              unfold marginal3C at hsc; rw [hp0] at hsc
              have hL : (∑ r ∈ Finset.range 3, if projMod3Pow (k + 1) k (Nat.le_succ k) (w0 + ((3 ^ k * r : ℕ) : ZMod (3 ^ (k + 1)))) = v then (f (projMod3Pow k a hak v) : ℂ) else 0).re = 3 * f (projMod3Pow k a hak v) := by simp_rw [projMod3Pow_add_kernel, hp0]; simp
              have hR : (∑ x : ZMod (3 ^ (k + 1)), if projMod3Pow (k + 1) k (Nat.le_succ k) x = v then (if projMod3Pow (k + 1) k (Nat.le_succ k) x = v then (f (projMod3Pow k a hak v) : ℂ) else 0) else 0).re = ∑ x : ZMod (3 ^ (k + 1)), if projMod3Pow (k + 1) k (Nat.le_succ k) x = v then f (projMod3Pow k a hak v) else 0 := by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp_all
              linarith
          _ = 3 * ∑ v : ZMod (3 ^ k), f (projMod3Pow k a hak v) := (Finset.mul_sum ..).symm
      rw [hstep, ih hak, show k + 1 - a = (k - a) + 1 by omega, pow_succ']; ring

/-! ## 3. All-`θ` Fine-Scale Oscillation Decay -/

/-- Uniform-in-`θ` telescoping `ℓ¹` fine-scale oscillation decay from
    `SuperOrliczStepDecay.twisted_liftDiffC_l1_inv_pow_decay`. -/
theorem syrTwistedDist_fine_scale_osc_decay_all_theta (hdec_all : AllLevelTwistedFourierDecay) (p_deg : ℕ) :
    ∃ C_osc : ℝ, 0 < C_osc ∧ ∀ (θ : ℝ) (k_c m' : ℕ) (hkm : k_c ≤ m'),
      (have := neZero_three_pow m'; have := neZero_three_pow k_c
       ∑ w : ZMod (3 ^ m'), ‖syrTwistedDist m' θ w - (1 / 3 : ℂ) ^ (m' - k_c) * (twistedStepChar θ) ^ (m' - k_c) *
             syrTwistedDist k_c θ (projMod3Pow m' k_c hkm w)‖ ≤ C_osc * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg)) := by
  obtain ⟨C_step, hC_pos, hstep⟩ := twisted_liftDiffC_l1_inv_pow_decay hdec_all p_deg
  refine ⟨C_step, hC_pos, fun θ k_c m' hkm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [projMod3Pow]
  | succ d ih =>
    set k := k_c + d
    have hcomp : ∀ w : ZMod (3 ^ (k + 1)), projMod3Pow (k + 1) k_c (Nat.le_trans (Nat.le_add_right k_c d) (Nat.le_succ k)) w = projMod3Pow k k_c (Nat.le_add_right k_c d) (projMod3Pow (k + 1) k (Nat.le_succ k) w) :=
      fun w => (RingHom.congr_fun (ZMod.castHom_comp (Nat.pow_dvd_pow 3 (Nat.le_add_right k_c d)) (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm
    have htri : ∀ w : ZMod (3 ^ (k + 1)), ‖syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) ^ (d + 1) * (twistedStepChar θ) ^ (d + 1) * syrTwistedDist k_c θ (projMod3Pow (k + 1) k_c (Nat.le_trans (Nat.le_add_right k_c d) (Nat.le_succ k)) w)‖ ≤
        ‖syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist k θ (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ +
        (1 / 3 : ℝ) * ‖syrTwistedDist k θ (projMod3Pow (k + 1) k (Nat.le_succ k) w) - (1 / 3 : ℂ) ^ d * (twistedStepChar θ) ^ d * syrTwistedDist k_c θ (projMod3Pow k k_c (Nat.le_add_right k_c d) (projMod3Pow (k + 1) k (Nat.le_succ k) w))‖ := fun w => by
      rw [show syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) ^ (d + 1) * (twistedStepChar θ) ^ (d + 1) * syrTwistedDist k_c θ (projMod3Pow (k + 1) k_c (Nat.le_trans (Nat.le_add_right k_c d) (Nat.le_succ k)) w) =
          (syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist k θ (projMod3Pow (k + 1) k (Nat.le_succ k) w)) +
          ((1 / 3 : ℂ) * twistedStepChar θ) * (syrTwistedDist k θ (projMod3Pow (k + 1) k (Nat.le_succ k) w) - (1 / 3 : ℂ) ^ d * (twistedStepChar θ) ^ d * syrTwistedDist k_c θ (projMod3Pow k k_c (Nat.le_add_right k_c d) (projMod3Pow (k + 1) k (Nat.le_succ k) w))) by rw [hcomp w, pow_succ', pow_succ']; ring]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_); rw [norm_mul, norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (norm_twistedStepChar_le_one θ)) (norm_nonneg _)
    have htop : ∑ w : ZMod (3 ^ (k + 1)), ‖syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist k θ (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ ≤ C_step / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) :=
      (hstep θ k).trans (div_le_div_of_nonneg_left hC_pos.le (by positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k_c + 1 ≤ k + 1)) p_deg))
    have htail : (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (k + 1)), ‖syrTwistedDist k θ (projMod3Pow (k + 1) k (Nat.le_succ k) w) - (1 / 3 : ℂ) ^ d * (twistedStepChar θ) ^ d * syrTwistedDist k_c θ (projMod3Pow k k_c (Nat.le_add_right k_c d) (projMod3Pow (k + 1) k (Nat.le_succ k) w))‖ ≤ C_step * (d : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) := by
      have hf := sum_projMod3Pow_fibre_dft (a := k) (b := k + 1) (Nat.le_succ k) (fun u : ZMod (3 ^ k) => ‖syrTwistedDist k θ u - (1 / 3 : ℂ) ^ d * (twistedStepChar θ) ^ d * syrTwistedDist k_c θ (projMod3Pow k k_c (Nat.le_add_right k_c d) u)‖)
      rw [hf, show k + 1 - k = 1 by omega, pow_one, ← mul_assoc]; norm_num; have hih := ih (Nat.le_add_right k_c d); convert hih using 2; push_cast; ring
    exact ((Finset.sum_le_sum fun w _ => htri w).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])).trans ((add_le_add htop htail).trans_eq (by push_cast; ring))

/-! ## 4. Fixed-Sum Offset Decoupling via Finite DFT -/

private lemma geomTupleExpect_mul_right_c (m : ℕ) (G : List ℕ → ℂ) (c : ℂ) : geomTupleExpect m (fun l => G l * c) = geomTupleExpect m G * c := by
  rw [show (fun l => G l * c) = fun l => c * G l from funext fun _ => mul_comm _ _, geomTupleExpect_mul_left, mul_comm]
private lemma geomRealTupleExpect_mul_right_r (m : ℕ) (G : List ℕ → ℝ) (c : ℝ) : geomRealTupleExpect m (fun l => G l * c) = geomRealTupleExpect m G * c := by
  rw [show (fun l => G l * c) = fun l => c * G l from funext fun _ => mul_comm _ _, geomRealTupleExpect_mul_left, mul_comm]
private lemma tsum_half_pow_exp_eq_twistedStepChar (θ : ℝ) : (∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1) * Complex.exp (((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) = twistedStepChar θ := by
  rw [← twisted_geometric_characteristic_modulus_and_gaussian_decay.1 θ]; exact tsum_congr fun k => by rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring

private lemma geomTupleExpect_exp_sum_eq_pow (r : ℕ) (θ : ℝ) :
    geomTupleExpect r (fun l => Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)) = (twistedStepChar θ) ^ r := by
  induction r with
  | zero => simp [geomTupleExpect]
  | succ r ih =>
    change (∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect r (fun l =>
      Complex.exp (((θ * (((k + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I))) = (twistedStepChar θ) ^ (r + 1)
    have hsp : ∀ k : ℕ, geomTupleExpect r (fun l => Complex.exp (((θ * (((k + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (twistedStepChar θ) ^ r := fun k => by
      rw [show (fun l : List ℕ => Complex.exp (((θ * (((k + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
          fun l => Complex.exp (((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) from
        funext fun _ => by rw [← Complex.exp_add]; congr 1; simp only [List.sum_cons]; push_cast; ring,
        geomTupleExpect_mul_left, ih]
    simp_rw [hsp, ← mul_assoc]; rw [tsum_mul_right, tsum_half_pow_exp_eq_twistedStepChar, pow_succ']

private lemma dft_avg_indicator_eq {m Q S : ℕ} (hQ : 1 ≤ Q) (hS : S < Q) (P : List ℕ → Prop) [DecidablePred P] :
    (1 / (Q : ℂ)) * ∑ j : Fin Q, geomTupleExpect m (fun l =>
      if P l then Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((l.sum : ℂ) - (S : ℂ)) / (Q : ℂ))) else 0) =
      ((geomRealTupleExpect m (fun l => if P l ∧ l.sum % Q = S then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  let F : Fin Q → List ℕ → ℂ := fun j l =>
    if P l then Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((l.sum : ℂ) - (S : ℂ)) / (Q : ℂ))) else 0
  have hbd : ∀ j ∈ (Finset.univ : Finset (Fin Q)), ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) → ‖F j l‖ ≤ 1 :=
    fun j _ l _ _ => by dsimp only [F]; split_ifs; exact (norm_exp_dft_diff Q j.1 l.sum S).le; exact by norm_num
  have hsum : ∑ j ∈ Finset.univ, geomTupleExpect m (F j) = geomTupleExpect m (fun l => ∑ j ∈ Finset.univ, F j l) :=
    (geomTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num) F hbd).symm
  change (1 / (Q : ℂ)) * ∑ j ∈ Finset.univ, geomTupleExpect m (F j) = _
  rw [hsum, ← geomTupleExpect_mul_left]
  refine (geomTupleExpect_congr_len m (fun l => (1 / (Q : ℂ)) * ∑ j ∈ Finset.univ, F j l)
    (fun l => ((if P l ∧ l.sum % Q = S then (1 : ℝ) else 0 : ℝ) : ℂ)) fun l _ _ => ?_).trans
    (geomTupleExpect_ofReal m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num)
  by_cases hp : P l
  · simp only [F, hp, true_and, ↓reduceIte]; change discreteDFTIndicator Q S l.sum = _
    rw [discreteDFTIndicator_eq_mod_ite hQ hS]; split_ifs <;> simp
  · simp [F, hp]

private lemma dft_exp_combine (Q j v S : ℕ) :
    Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℂ) * (S : ℂ) / (Q : ℂ)))) * Complex.exp ((((2 * Real.pi * (j : ℝ) / (Q : ℝ)) * (v : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * ((v : ℂ) - (S : ℂ)) / (Q : ℂ))) := by
  rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring

private lemma dft_avg_syrTwistedDist {m Q S : ℕ} (hQ : 1 ≤ Q) (hS : S < Q) (w : ZMod (3 ^ m)) :
    (1 / (Q : ℂ)) * ∑ j : Fin Q, Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) * syrTwistedDist m (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) w =
      ((geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow m) l = w ∧ l.sum % Q = S then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  simp_rw [show ∀ j : Fin Q, Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) * syrTwistedDist m (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) w =
      geomTupleExpect m (fun l => if syracIterOffset (halfMod3Pow m) l = w then Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((l.sum : ℂ) - (S : ℂ)) / (Q : ℂ))) else 0) from fun j => by
    unfold syrTwistedDist; rw [← geomTupleExpect_mul_left]; exact geomTupleExpect_congr_len m _ _ fun l _ _ => by
      by_cases h : syracIterOffset (halfMod3Pow m) l = w
      · rw [ite_eq_left h, ite_eq_left h]; exact dft_exp_combine Q j.1 l.sum S
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]]
  exact dft_avg_indicator_eq (m := m) hQ hS (fun l => syracIterOffset (halfMod3Pow m) l = w)

private lemma dft_avg_conv_term {k_c r Q S : ℕ} (hQ : 1 ≤ Q) (hS : S < Q) (u : ZMod (3 ^ k_c)) :
    (1 / (Q : ℂ)) * ∑ j : Fin Q, Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) *
        ((twistedStepChar (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ))) ^ r * syrTwistedDist k_c (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) u) =
      ((geomRealTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = u ∧ l.sum % Q = S then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  simp_rw [show ∀ j : Fin Q, Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) *
        ((twistedStepChar (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ))) ^ r * syrTwistedDist k_c (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) u) =
      geomTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = u then
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * ((l.sum : ℂ) - (S : ℂ)) / (Q : ℂ))) else 0) from fun j => by
    set θ := 2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)
    have hsp := geomTupleExpect_append_mul r k_c
      (fun l₁ => Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) * Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I))
      (fun _ l₂ => if syracIterOffset (halfMod3Pow k_c) l₂ = u then Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
    have hL : geomTupleExpect r (fun l₁ => (Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) *
        Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I)) * syrTwistedDist k_c θ u) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) * ((twistedStepChar θ) ^ r * syrTwistedDist k_c θ u) := by
      rw [geomTupleExpect_mul_right_c, geomTupleExpect_mul_left, geomTupleExpect_exp_sum_eq_pow]; ring
    rw [← hL]; change _ = geomTupleExpect (r + k_c) _
    exact hsp.symm.trans (geomTupleExpect_congr_len (r + k_c) _ _ fun l _ _ => by
      have hs : (l.take r).sum + (l.drop r).sum = l.sum := by rw [← List.sum_append, List.take_append_drop]
      by_cases h : syracIterOffset (halfMod3Pow k_c) (l.drop r) = u
      · rw [ite_eq_left h, ite_eq_left h, mul_assoc, ← Complex.exp_add, show (((θ * ((l.take r).sum : ℝ) : ℝ) : ℂ) * Complex.I) + (((θ * ((l.drop r).sum : ℝ) : ℝ) : ℂ) * Complex.I) = ((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I by rw [← hs]; push_cast; ring]
        exact dft_exp_combine Q j.1 l.sum S
      · rw [ite_eq_right h, ite_eq_right h, mul_zero])]
  exact dft_avg_indicator_eq (m := r + k_c) hQ hS (fun l => syracIterOffset (halfMod3Pow k_c) (l.drop r) = u)

private lemma conv_exact_eq_expect {k_c r S : ℕ} (u : ZMod (3 ^ k_c)) :
    ∑ t ∈ Finset.range (S + 1), negBinProb r (S - t) * geomPairProb k_c t u =
      geomRealTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = u ∧ l.sum = S then (1 : ℝ) else 0) := by
  have h1 : ∀ t : ℕ, negBinProb r (S - t) * geomPairProb k_c t u = geomRealTupleExpect r (fun l₁ => geomRealTupleExpect k_c (fun l₂ =>
        if syracIterOffset (halfMod3Pow k_c) l₂ = u ∧ l₁.sum = S - t ∧ l₂.sum = t then (1 : ℝ) else 0)) := fun t => by
    unfold negBinProb geomPairProb; rw [← geomRealTupleExpect_mul_right_r]
    exact geomRealTupleExpect_congr_len r _ _ fun l₁ _ _ => by
      by_cases h1 : l₁.sum = S - t <;> simp only [h1, ite_true, ite_false, one_mul, zero_mul, true_and, false_and, and_false]
      rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring, geomRealTupleExpect_mul_left, zero_mul]
  have hR : geomRealTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = u ∧ l.sum = S then (1 : ℝ) else 0) =
      geomRealTupleExpect r (fun l₁ => geomRealTupleExpect k_c (fun l₂ => if syracIterOffset (halfMod3Pow k_c) l₂ = u ∧ l₁.sum + l₂.sum = S then (1 : ℝ) else 0)) := by
    rw [← geomRealTupleExpect_append_split r k_c (fun l₁ l₂ => if syracIterOffset (halfMod3Pow k_c) l₂ = u ∧ l₁.sum + l₂.sum = S then (1 : ℝ) else 0)]
    exact geomRealTupleExpect_congr_len (r + k_c) _ _ fun l _ _ => by rw [show (l.take r).sum + (l.drop r).sum = l.sum by rw [← List.sum_append, List.take_append_drop]]
  rw [hR]; simp_rw [h1]; rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (S + 1)) r 1 (by norm_num) _
    (fun _ _ _ _ _ => ⟨geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num, geomRealTupleExpect_le_const k_c 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num⟩)]
  refine geomRealTupleExpect_congr_len r _ _ fun l₁ _ _ => ?_
  rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (S + 1)) k_c 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  refine geomRealTupleExpect_congr_len k_c _ _ fun l₂ _ _ => ?_
  by_cases hw : syracIterOffset (halfMod3Pow k_c) l₂ = u
  · by_cases hs : l₁.sum + l₂.sum = S
    · simp only [hw, hs, and_self, ↓reduceIte, true_and]; rw [Finset.sum_eq_single l₂.sum (fun _ _ hne => by simp [Ne.symm hne]) (fun hn => absurd (Finset.mem_range.mpr (by omega)) hn)]; simp [show l₁.sum = S - l₂.sum by omega]
    · simp only [hw, hs, and_false, ↓reduceIte, true_and]; exact Finset.sum_eq_zero fun t ht => by have := Finset.mem_range.mp ht; simp [show ¬ (l₁.sum = S - t ∧ l₂.sum = t) by omega]
  · simp [hw]

private lemma abs_mod_sub_eq_le_ge {m Q S : ℕ} (hS : S < Q) (P : List ℕ → Prop) [DecidablePred P] :
    |geomRealTupleExpect m (fun l => if P l ∧ l.sum = S then (1 : ℝ) else 0) - geomRealTupleExpect m (fun l => if P l ∧ l.sum % Q = S then (1 : ℝ) else 0)| ≤
      geomRealTupleExpect m (fun l => if P l ∧ Q ≤ l.sum then (1 : ℝ) else 0) := by
  have hle := geomRealTupleExpect_mono_of_bd m 1 (by norm_num) (fun l => if P l ∧ l.sum = S then (1 : ℝ) else 0) (fun l => if P l ∧ l.sum % Q = S then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    (fun l _ _ => by
      by_cases h1 : P l ∧ l.sum = S
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by rw [h1.2, Nat.mod_eq_of_lt hS]⟩]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hadd := geomRealTupleExpect_add_of_bd m 2 (by norm_num) (fun l => if P l ∧ l.sum = S then (1 : ℝ) else 0) (fun l => if P l ∧ Q ≤ l.sum then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
  have hmono := geomRealTupleExpect_mono_of_bd m 2 (by norm_num) (fun l => if P l ∧ l.sum % Q = S then (1 : ℝ) else 0)
    (fun l => (if P l ∧ l.sum = S then (1 : ℝ) else 0) + if P l ∧ Q ≤ l.sum then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun l _ _ => by
      by_cases hp : P l
      · simp only [hp, true_and]
        by_cases hlt : l.sum < Q
        · rw [Nat.mod_eq_of_lt hlt]; split_ifs <;> norm_num
        · simp only [show Q ≤ l.sum by omega, ↓reduceIte]; split_ifs <;> norm_num
      · simp [hp])
  linarith

/-- Fixed-length, fixed-sum, fixed-offset decoupling via finite DFT over `Q ≥ 4 * m' + 1`. -/
theorem geomPairProb_fixed_sum_offset_decouple_l1 (hdec_all : AllLevelTwistedFourierDecay) (p_deg : ℕ) :
    ∃ C_osc : ℝ, 0 < C_osc ∧ ∀ (k_c m' Q S : ℕ) (hkm : k_c ≤ m'), 4 * m' + 1 ≤ Q → S < Q →
      (have := neZero_three_pow m'; have := neZero_three_pow k_c
       ∑ w : ZMod (3 ^ m'), |geomPairProb m' S w - (1 / 3 : ℝ) ^ (m' - k_c) *
           ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) * geomPairProb k_c u (projMod3Pow m' k_c hkm w)| ≤
         C_osc * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) + 2 * (9 / 10 : ℝ) ^ Q) := by
  obtain ⟨C_osc, hC_pos, hosc⟩ := syrTwistedDist_fine_scale_osc_decay_all_theta hdec_all p_deg
  refine ⟨C_osc, hC_pos, fun k_c m' Q S hkm hQ hS => ?_⟩
  set r := m' - k_c; have hm_eq : r + k_c = m' := Nat.sub_add_cancel hkm; have hQ1 : 1 ≤ Q := by omega
  let A_mod : ZMod (3 ^ m') → ℝ := fun w => geomRealTupleExpect m' (fun l => if syracIterOffset (halfMod3Pow m') l = w ∧ l.sum % Q = S then (1 : ℝ) else 0)
  let B_mod : ZMod (3 ^ m') → ℝ := fun w => (1 / 3 : ℝ) ^ r * geomRealTupleExpect (r + k_c) (fun l =>
    if syracIterOffset (halfMod3Pow k_c) (l.drop r) = projMod3Pow m' k_c hkm w ∧ l.sum % Q = S then (1 : ℝ) else 0)
  let B_ex : ZMod (3 ^ m') → ℝ := fun w => (1 / 3 : ℝ) ^ r * ∑ u ∈ Finset.range (S + 1),
    negBinProb r (S - u) * geomPairProb k_c u (projMod3Pow m' k_c hkm w)
  have htail_A : ∑ w : ZMod (3 ^ m'), |geomPairProb m' S w - A_mod w| ≤ (9 / 10 : ℝ) ^ Q :=
    ((Finset.sum_le_sum fun w _ => abs_mod_sub_eq_le_ge (m := m') hS (fun l => syracIterOffset (halfMod3Pow m') l = w)).trans_eq
      (sum_zmod_ind_eq_expect (fun l => syracIterOffset (halfMod3Pow m') l) (fun l => Q ≤ l.sum))).trans (geomRealTupleExpect_ge_chernoff_nine_tenths (by omega))
  have htail_B : ∑ w : ZMod (3 ^ m'), |B_mod w - B_ex w| ≤ (9 / 10 : ℝ) ^ Q := by
    have h1 : ∑ w : ZMod (3 ^ m'), |B_mod w - B_ex w| ≤ (1 / 3 : ℝ) ^ r * ∑ w : ZMod (3 ^ m'), geomRealTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = projMod3Pow m' k_c hkm w ∧ Q ≤ l.sum then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
      dsimp only [B_mod, B_ex]; rw [conv_exact_eq_expect, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_mod_sub_eq_le_ge (m := r + k_c) hS (fun l => syracIterOffset (halfMod3Pow k_c) (l.drop r) = projMod3Pow m' k_c hkm w)) (by positivity)
    have h2 := sum_projMod3Pow_fibre_dft hkm (fun u : ZMod (3 ^ k_c) => geomRealTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = u ∧ Q ≤ l.sum then (1 : ℝ) else 0))
    have h4 : ∑ u : ZMod (3 ^ k_c), geomRealTupleExpect (r + k_c) (fun l => if syracIterOffset (halfMod3Pow k_c) (l.drop r) = u ∧ Q ≤ l.sum then (1 : ℝ) else 0) = geomRealTupleExpect (r + k_c) (fun l => if Q ≤ l.sum then (1 : ℝ) else 0) := sum_zmod_ind_eq_expect (fun l => syracIterOffset (halfMod3Pow k_c) (l.drop r)) (fun l => Q ≤ l.sum)
    have hcancel : (1 / 3 : ℝ) ^ r * (3 : ℝ) ^ (m' - k_c) = 1 := by change (1 / 3 : ℝ) ^ r * (3 : ℝ) ^ r = 1; rw [← mul_pow]; norm_num
    rw [h2, ← mul_assoc, hcancel, one_mul, h4] at h1; exact h1.trans (geomRealTupleExpect_ge_chernoff_nine_tenths (m := r + k_c) (by omega))
  have hmid : ∑ w : ZMod (3 ^ m'), |A_mod w - B_mod w| ≤ C_osc * (r : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) := by
    let errC : Fin Q → ZMod (3 ^ m') → ℂ := fun j w => Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) *
      (syrTwistedDist m' (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) w - (1 / 3 : ℂ) ^ r * (twistedStepChar (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ))) ^ r * syrTwistedDist k_c (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) (projMod3Pow m' k_c hkm w))
    let term : Fin Q → ZMod (3 ^ m') → ℝ := fun j w => ‖syrTwistedDist m' (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) w - (1 / 3 : ℂ) ^ r * (twistedStepChar (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ))) ^ r * syrTwistedDist k_c (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) (projMod3Pow m' k_c hkm w)‖
    have hpt : ∀ w : ZMod (3 ^ m'), |A_mod w - B_mod w| ≤ (1 / (Q : ℝ)) * ∑ j : Fin Q, term j w := fun w => by
      have hc : ((A_mod w - B_mod w : ℝ) : ℂ) = (1 / (Q : ℂ)) * ∑ j : Fin Q, errC j w := by
        rw [Complex.ofReal_sub, ← dft_avg_syrTwistedDist hQ1 hS w, show (B_mod w : ℂ) = (1 / (Q : ℂ)) * ∑ j : Fin Q, Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ)))) * ((1 / 3 : ℂ) ^ r * (twistedStepChar (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ))) ^ r * syrTwistedDist k_c (2 * Real.pi * (j.1 : ℝ) / (Q : ℝ)) (projMod3Pow m' k_c hkm w)) by
          dsimp only [B_mod]; rw [Complex.ofReal_mul, Complex.ofReal_pow, ← dft_avg_conv_term hQ1 hS]; push_cast; rw [← mul_assoc, mul_comm ((1 / 3 : ℂ) ^ r), mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring,
          ← mul_sub, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only [errC]; ring
      have hn := congrArg norm hc; rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, one_div, norm_inv, Complex.norm_natCast] at hn; rw [hn, one_div]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ (fun j => errC j w)).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
      dsimp only [errC, term]; rw [norm_mul, show ‖Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ))))‖ = 1 by rw [show -(2 * Real.pi * Complex.I * ((j.1 : ℂ) * (S : ℂ) / (Q : ℂ))) = ((-(2 * Real.pi * ((j.1 : ℝ) * (S : ℝ) / (Q : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _, one_mul]
    calc ∑ w : ZMod (3 ^ m'), |A_mod w - B_mod w| ≤ (1 / (Q : ℝ)) * ∑ j : Fin Q, ∑ w : ZMod (3 ^ m'), term j w := by rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun w _ => hpt w
      _ ≤ (1 / (Q : ℝ)) * ∑ _j : Fin Q, C_osc * (r : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hosc _ k_c m' hkm) (by positivity)
      _ = C_osc * (r : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) := by simp [(Nat.cast_pos.mpr hQ1 : (0 : ℝ) < Q).ne']
  have htri : ∑ w : ZMod (3 ^ m'), |geomPairProb m' S w - B_ex w| ≤ (∑ w : ZMod (3 ^ m'), |geomPairProb m' S w - A_mod w|) + (∑ w : ZMod (3 ^ m'), |A_mod w - B_mod w|) + (∑ w : ZMod (3 ^ m'), |B_mod w - B_ex w|) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun w _ => by linarith [abs_sub_le (geomPairProb m' S w) (A_mod w) (B_ex w), abs_sub_le (A_mod w) (B_mod w) (B_ex w)]
  linarith

/-! ## 5. Uniform Strong-Markov Chernoff Renewal Upper Bound (`≤ 48`) -/

theorem logTwoThree_lt_eight_fifths : logTwoThree < 8 / 5 := by
  unfold logTwoThree; rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hlt := Real.strictMonoOn_log (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 ^ 5))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2 ^ 8)) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith

private lemma geom_walk_return_prob_le (j : ℕ) :
    geomRealTupleExpect j (fun l => if (l.sum : ℝ) ≤ (j : ℝ) * logTwoThree + 3 then (1 : ℝ) else 0) ≤ (125 / 64 : ℝ) * (24 / 25 : ℝ) ^ j := by
  obtain ⟨hsum45, hval45⟩ := geomRealExpect_pow_eq (t := 4 / 5) (by norm_num) (by norm_num)
  set E : ℕ := (8 * j + 15) / 5
  have hind := geomRealTupleExpect_indicator_le_prod (m := j) (P := fun l => (l.sum : ℝ) ≤ (j : ℝ) * logTwoThree + 3)
    (f := fun a => (4 / 5 : ℝ) ^ a) (C := (5 / 4 : ℝ) ^ E) (by positivity) (fun _ => by positivity) hsum45 fun l _ _ hle => by
      have hl : 5 * l.sum ≤ 8 * j + 15 := by exact_mod_cast (by nlinarith [logTwoThree_lt_eight_fifths, Nat.cast_nonneg (α := ℝ) j] : (5 : ℝ) * (l.sum : ℝ) ≤ (8 * j + 15 : ℝ))
      rw [list_map_pow_prod_eq]; exact (show (1 : ℝ) = (5 / 4 : ℝ) ^ E * (4 / 5 : ℝ) ^ E by rw [← mul_pow]; norm_num).trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [E]; omega)) (by positivity))
  rw [hval45, show ((4 / 5 : ℝ) / (2 - 4 / 5) : ℝ) = 2 / 3 by norm_num, show E = 3 + (8 * j) / 5 by dsimp [E]; omega, pow_add, show (5 / 4 : ℝ) ^ 3 = 125 / 64 by norm_num, mul_assoc] at hind
  refine hind.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp ?_) (by norm_num))
  calc ((5 / 4 : ℝ) ^ ((8 * j) / 5) * (2 / 3 : ℝ) ^ j) ^ 5 = ((5 / 4 : ℝ) ^ ((8 * j) / 5)) ^ 5 * ((2 / 3 : ℝ) ^ 5) ^ j := by rw [mul_pow, ← pow_mul (2 / 3 : ℝ) j 5, mul_comm j 5, pow_mul]
    _ ≤ ((5 / 4 : ℝ) ^ 8) ^ j * ((2 / 3 : ℝ) ^ 5) ^ j := by rw [← pow_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [← pow_mul, mul_comm ((8 * j) / 5) 5]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le (8 * j) 5)
    _ = ((5 / 4 : ℝ) ^ 8 * (2 / 3 : ℝ) ^ 5) ^ j := by rw [← mul_pow]
    _ ≤ ((24 / 25 : ℝ) ^ 5) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    _ = ((24 / 25 : ℝ) ^ j) ^ 5 := by rw [← pow_mul, mul_comm 5 j, pow_mul]

private lemma geom_walk_renewal_closed_le_48 (M : ℕ) (D : ℝ) :
    ∑ m0 ∈ Finset.Icc 1 M, geomRealTupleExpect m0 (fun l =>
      if D - 2 ≤ (l.sum : ℝ) - (m0 : ℝ) * logTwoThree ∧ (l.sum : ℝ) - (m0 : ℝ) * logTwoThree ≤ D + 1 then (1 : ℝ) else 0) ≤ 48 := by
  let inI : List ℕ → Prop := fun u => D - 2 ≤ (u.sum : ℝ) - (u.length : ℝ) * logTwoThree ∧ (u.sum : ℝ) - (u.length : ℝ) * logTwoThree ≤ D + 1
  let hitFirst : ℕ → List ℕ → Prop := fun t l => inI (l.take t) ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI (l.take s)
  let p_t : ℕ → ℝ := fun t => geomRealTupleExpect M (fun l => if hitFirst t l then (1 : ℝ) else 0)
  let P_ret : ℕ → ℝ := fun j => geomRealTupleExpect j (fun l => if (l.sum : ℝ) ≤ (j : ℝ) * logTwoThree + 3 then (1 : ℝ) else 0)
  have hP_nn : ∀ j, 0 ≤ P_ret j := fun _ => geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
  have hp_nn : ∀ t, 0 ≤ p_t t := fun _ => geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
  have hdisj : ∑ t ∈ Finset.Icc 1 M, p_t t ≤ 1 := by
    rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc 1 M) M 1 (by norm_num) (fun t l => if hitFirst t l then (1 : ℝ) else 0) (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    refine geomRealTupleExpect_le_const M 1 (by norm_num) _ fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
    by_cases hex : ∃ t ∈ Finset.Icc 1 M, hitFirst t l
    · obtain ⟨t0, ht0, hf0⟩ := hex
      rw [Finset.sum_eq_single t0 (fun t ht hne => by simp [show ¬ hitFirst t l from fun hf => by
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> [exact hf0.2 t (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ht).1, hlt⟩) hf.1; exact hf.2 t0 (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ht0).1, hgt⟩) hf0.1]]) (fun hn => absurd ht0 hn)]; simp [hf0]
    · push Not at hex; rw [Finset.sum_eq_zero fun t ht => by simp [hex t ht]]; norm_num
  have hsplit_m0 : ∀ m0 ∈ Finset.Icc 1 M, geomRealTupleExpect m0 (fun l => if inI l then (1 : ℝ) else 0) ≤ ∑ t ∈ Finset.Icc 1 m0, p_t t * P_ret (m0 - t) := fun m0 hm0 => by
    have hm0_le : m0 ≤ M := (Finset.mem_Icc.mp hm0).2
    let rhsF : ℕ → List ℕ → ℝ := fun t l => if hitFirst t l ∧ ((l.drop t).sum : ℝ) ≤ ((m0 - t : ℕ) : ℝ) * logTwoThree + 3 then (1 : ℝ) else 0
    have hrhs_bd : ∀ t l, 0 ≤ rhsF t l ∧ rhsF t l ≤ 1 := fun _ _ => by dsimp only [rhsF]; split_ifs <;> norm_num
    have hpt : ∀ l : List ℕ, l.length = m0 → (∀ a ∈ l, 1 ≤ a) → (if inI l then (1 : ℝ) else 0) ≤ ∑ t ∈ Finset.Icc 1 m0, rhsF t l := fun l hlen _ => by
      by_cases hi : inI l
      · simp only [hi, ↓reduceIte]
        have hex : ∃ t, 1 ≤ t ∧ t ≤ m0 ∧ inI (l.take t) := ⟨m0, (Finset.mem_Icc.mp hm0).1, le_rfl, by rwa [← hlen, List.take_length]⟩
        set t0 := Nat.find hex; have ht0 : 1 ≤ t0 ∧ t0 ≤ m0 ∧ inI (l.take t0) := Nat.find_spec hex
        have hmin : ∀ s ∈ Finset.Ico 1 t0, ¬ inI (l.take s) := fun s hs hsi => Nat.find_min hex (Finset.mem_Ico.mp hs).2 ⟨(Finset.mem_Ico.mp hs).1, le_trans (Finset.mem_Ico.mp hs).2.le ht0.2.1, hsi⟩
        have hdrop : ((l.drop t0).sum : ℝ) ≤ ((m0 - t0 : ℕ) : ℝ) * logTwoThree + 3 := by
          have hs : ((l.take t0).sum : ℝ) + ((l.drop t0).sum : ℝ) = (l.sum : ℝ) := by exact_mod_cast (by rw [← List.sum_append, List.take_append_drop] : (l.take t0).sum + (l.drop t0).sum = l.sum)
          have h1 : D - 2 ≤ ((l.take t0).sum : ℝ) - (t0 : ℝ) * logTwoThree := by have := ht0.2.2.1; rw [show (l.take t0).length = t0 by rw [List.length_take, hlen]; omega] at this; exact this
          have h2 : (l.sum : ℝ) - (m0 : ℝ) * logTwoThree ≤ D + 1 := by have := hi.2; rwa [hlen] at this
          rw [show ((m0 - t0 : ℕ) : ℝ) = (m0 : ℝ) - (t0 : ℝ) from Nat.cast_sub ht0.2.1]; linarith
        rw [← (ite_eq_left ⟨⟨ht0.2.2, hmin⟩, hdrop⟩ : rhsF t0 l = 1)]
        exact Finset.single_le_sum (f := fun t => rhsF t l) (fun t _ => (hrhs_bd t l).1) (Finset.mem_Icc.mpr ⟨ht0.1, ht0.2.1⟩)
      · simp only [hi, ↓reduceIte]; exact Finset.sum_nonneg fun t _ => (hrhs_bd t l).1
    have hmono := geomRealTupleExpect_mono_of_bd m0 (max 1 (m0 : ℝ)) (by positivity) (fun l => if inI l then (1 : ℝ) else 0) (fun l => ∑ t ∈ Finset.Icc 1 m0, rhsF t l)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, (by split_ifs <;> norm_num : _ ≤ (1 : ℝ)).trans (le_max_left _ _)⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun t _ => (hrhs_bd t l).1, (Finset.sum_le_sum fun t _ => (hrhs_bd t l).2).trans ((by simp [Nat.card_Icc] : ∑ _t ∈ Finset.Icc 1 m0, (1 : ℝ) ≤ (m0 : ℝ)).trans (le_max_right _ _))⟩) hpt
    rw [geomRealTupleExpect_finset_sum_of_bd (Finset.Icc 1 m0) m0 1 (by norm_num) rhsF (fun t _ l _ _ => hrhs_bd t l)] at hmono
    refine hmono.trans (Finset.sum_le_sum fun t ht => le_of_eq ?_)
    have htm : t ≤ m0 := (Finset.mem_Icc.mp ht).2
    have ht_c : ∀ l : List ℕ, hitFirst t l ↔ inI (l.take t) ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI ((l.take t).take s) :=
      fun l => and_congr_right fun _ => forall₂_congr fun s hs => by rw [List.take_take, min_eq_left (Finset.mem_Ico.mp hs).2.le]
    have hpt_eq : p_t t = geomRealTupleExpect t (fun l1 => if inI l1 ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI (l1.take s) then (1 : ℝ) else 0) := by
      dsimp only [p_t]; conv_lhs => rw [show M = t + (M - t) by omega]
      refine (geomRealTupleExpect_congr_len (t + (M - t)) _ (fun l => if inI (l.take t) ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI ((l.take t).take s) then (1 : ℝ) else 0) (fun l _ _ => by simp only [ht_c l]; convert rfl)).trans ?_
      rw [geomRealTupleExpect_append_split t (M - t) (fun l1 _ => if inI l1 ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI (l1.take s) then (1 : ℝ) else 0)]
      exact geomRealTupleExpect_congr_len t _ _ fun _ _ _ => by rw [show (fun _ : List ℕ => _) = fun _ => _ * (1 : ℝ) from funext fun _ => (mul_one _).symm, geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    rw [hpt_eq]; dsimp only [rhsF]; conv_lhs => rw [show m0 = t + (m0 - t) by omega]
    refine (geomRealTupleExpect_congr_len (t + (m0 - t)) _ (fun l => if (inI (l.take t) ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI ((l.take t).take s)) ∧ ((l.drop t).sum : ℝ) ≤ ((m0 - t : ℕ) : ℝ) * logTwoThree + 3 then (1 : ℝ) else 0)
        (fun l _ _ => by simp only [ht_c l, Nat.add_sub_cancel_left]; convert rfl)).trans ?_
    rw [geomRealTupleExpect_append_split t (m0 - t) (fun l1 l2 => if (inI l1 ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI (l1.take s)) ∧ (l2.sum : ℝ) ≤ ((m0 - t : ℕ) : ℝ) * logTwoThree + 3 then (1 : ℝ) else 0)]
    exact (geomRealTupleExpect_congr_len t _ _ fun l1 _ _ => by
      rw [← geomRealTupleExpect_mul_left]; refine geomRealTupleExpect_congr_len (m0 - t) _ _ fun l2 _ _ => ?_
      by_cases h1 : inI l1 ∧ ∀ s ∈ Finset.Ico 1 t, ¬ inI (l1.take s)
      · rw [ite_eq_left h1, one_mul]; by_cases h2 : (l2.sum : ℝ) ≤ ((m0 - t : ℕ) : ℝ) * logTwoThree + 3 <;> [rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]).trans (geomRealTupleExpect_mul_right_r _ _ _)
  have hsum_P : ∑ j ∈ Finset.range (M + 1), P_ret j ≤ 48 := by
    have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (24 / 25 : ℝ) ^ j ≤ 25 := fun n => by
      have hid : ∑ j ∈ Finset.range n, (24 / 25 : ℝ) ^ j = 25 * (1 - (24 / 25 : ℝ) ^ n) := by induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
      rw [hid]; linarith [show (0 : ℝ) ≤ (24 / 25 : ℝ) ^ n by positivity]
    cases M with
    | zero => dsimp only [P_ret]; simp only [zero_add, Finset.range_one, Finset.sum_singleton]; exact (geomRealTupleExpect_le_const 0 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num).trans (by norm_num)
    | succ M' =>
      rw [Finset.sum_range_succ' P_ret (M' + 1)]
      have h0 : P_ret 0 ≤ 1 := geomRealTupleExpect_le_const 0 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
      have htail : ∑ j ∈ Finset.range (M' + 1), P_ret (j + 1) ≤ (125 / 64 : ℝ) * 24 :=
        calc _ ≤ ∑ j ∈ Finset.range (M' + 1), (125 / 64 : ℝ) * (24 / 25 : ℝ) ^ (j + 1) := Finset.sum_le_sum fun j _ => geom_walk_return_prob_le (j + 1)
          _ = (125 / 64 : ℝ) * (24 / 25 : ℝ) * ∑ j ∈ Finset.range (M' + 1), (24 / 25 : ℝ) ^ j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ']; ring
          _ ≤ (125 / 64 : ℝ) * (24 / 25 : ℝ) * 25 := mul_le_mul_of_nonneg_left (hgeom (M' + 1)) (by norm_num)
          _ = (125 / 64 : ℝ) * 24 := by ring
      linarith
  have hswap : ∑ m0 ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 m0, p_t t * P_ret (m0 - t) ≤ (∑ t ∈ Finset.Icc 1 M, p_t t) * (∑ j ∈ Finset.range (M + 1), P_ret j) := by
    rw [show ∑ m0 ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 m0, p_t t * P_ret (m0 - t) = ∑ m0 ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 M, if t ≤ m0 then p_t t * P_ret (m0 - t) else 0 from
      Finset.sum_congr rfl fun m0 hm0 => by rw [← Finset.sum_filter]; congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hm0).2; omega, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => ?_
    have hbij : ∑ m0 ∈ (Finset.Icc 1 M).filter (fun m0 => t ≤ m0), P_ret (m0 - t) = ∑ j ∈ Finset.range (M - t + 1), P_ret j :=
      Finset.sum_nbij' (fun m0 => m0 - t) (fun j => j + t)
        (fun m0 hm0 => by simp only [Finset.mem_filter, Finset.mem_Icc] at hm0; exact Finset.mem_range.mpr (by omega))
        (fun j hj => by rw [Finset.mem_range] at hj; have := Finset.mem_Icc.mp ht; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun m0 hm0 => by simp only [Finset.mem_filter] at hm0; omega) (fun _ _ => by omega) (fun _ _ => rfl)
    rw [← Finset.sum_filter, ← Finset.mul_sum, hbij]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => hP_nn j) (hp_nn t)
  exact ((Finset.sum_le_sum fun m0 hm0 => (geomRealTupleExpect_congr_len m0 _ (fun l => if inI l then (1 : ℝ) else 0) fun l hl _ => by dsimp only [inI]; rw [hl]).le.trans (hsplit_m0 m0 hm0)).trans hswap).trans
    ((mul_le_mul hdisj hsum_P (Finset.sum_nonneg fun j _ => hP_nn j) (by norm_num)).trans_eq (one_mul 48))

/-- Uniform strong-Markov Chernoff renewal bound on closed intervals `[D - 2, D + 1]`. -/
theorem negBinRenewalSum_closed_le_48 (M Q : ℕ) (D : ℝ) :
    ∑ m0 ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.range Q).filter (fun d : ℕ => D - 2 ≤ (d : ℝ) - (m0 : ℝ) * logTwoThree ∧ (d : ℝ) - (m0 : ℝ) * logTwoThree ≤ D + 1), negBinProb m0 d ≤ 48 := by
  refine (Finset.sum_le_sum fun m0 _ => ?_).trans (geom_walk_renewal_closed_le_48 M D)
  let S_f := (Finset.range Q).filter (fun d : ℕ => D - 2 ≤ (d : ℝ) - (m0 : ℝ) * logTwoThree ∧ (d : ℝ) - (m0 : ℝ) * logTwoThree ≤ D + 1)
  change ∑ d ∈ S_f, negBinProb m0 d ≤ _; unfold negBinProb
  rw [← geomRealTupleExpect_finset_sum_of_bd S_f m0 1 (by norm_num) (fun d l => if l.sum = d then (1 : ℝ) else 0) (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  exact geomRealTupleExpect_mono_of_bd m0 1 (by norm_num) _ _ (fun _ _ _ => by rw [Finset.sum_ite_eq]; split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    (fun l _ _ => by
      rw [Finset.sum_ite_eq]
      by_cases h1 : l.sum ∈ S_f
      · rw [ite_eq_left h1, ite_eq_left (Finset.mem_filter.mp h1).2]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num)

/-- Uniform strong-Markov Chernoff renewal bound on half-open intervals `[D - 2, D + 1)`. -/
theorem negBinRenewalSum_le_C_ren (M : ℕ) (D : ℝ) :
    ∑ m0 ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.range (4 * M + 1)).filter (fun d : ℕ => D - 2 ≤ (d : ℝ) - (m0 : ℝ) * logTwoThree ∧ (d : ℝ) - (m0 : ℝ) * logTwoThree < D + 1), negBinProb m0 d ≤ 48 :=
  (Finset.sum_le_sum fun m0 _ => Finset.sum_le_sum_of_subset_of_nonneg (fun _ hd => by rcases Finset.mem_filter.mp hd with ⟨hr, hlo, hhi⟩; exact Finset.mem_filter.mpr ⟨hr, hlo, hhi.le⟩) (fun d _ _ => negBinProb_nonneg m0 d)).trans (negBinRenewalSum_closed_le_48 M (4 * M + 1) D)

/-- Width-3 integer pinning corollary `{⌊m0 * log₂ 3 + D⌋ - 1, ⌊·⌋, ⌊·⌋ + 1}` with zero `ℕ` subtraction. -/
theorem negBinRenewalSum_width3_le_48 (M Q : ℕ) (D : ℝ) :
    ∑ m0 ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.range Q).filter (fun d : ℕ => Int.floor ((m0 : ℝ) * logTwoThree + D) - 1 ≤ (d : ℤ) ∧ (d : ℤ) ≤ Int.floor ((m0 : ℝ) * logTwoThree + D) + 1), negBinProb m0 d ≤ 48 :=
  (Finset.sum_le_sum fun m0 _ => Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hr, hlo, hhi⟩
      have h1 : (Int.floor ((m0 : ℝ) * logTwoThree + D) : ℝ) - 1 ≤ (d : ℝ) := by exact_mod_cast hlo
      have h2 : (d : ℝ) ≤ (Int.floor ((m0 : ℝ) * logTwoThree + D) : ℝ) + 1 := by exact_mod_cast hhi
      exact Finset.mem_filter.mpr ⟨hr, by linarith [Int.lt_floor_add_one ((m0 : ℝ) * logTwoThree + D)], by linarith [Int.floor_le ((m0 : ℝ) * logTwoThree + D)]⟩)
    (fun d _ _ => negBinProb_nonneg m0 d)).trans (negBinRenewalSum_closed_le_48 M Q D)

/-! ## 6. Principal Declaration (`PT #329`) & Non-Vacuity Witness -/

/-- **Principal Declaration (`PT #329`):** bundles finite DFT orthogonality, uniform-in-`θ`
    oscillation decay, fixed-sum offset decoupling, renewal bound `≤ 48`, and non-vacuity witness. -/
theorem odd_c_twisted_fixed_sum_dft_base (hdec_all : AllLevelTwistedFourierDecay) (p_deg : ℕ) :
    (∀ Q S v : ℕ, 1 ≤ Q → S < Q → v < Q → discreteDFTIndicator Q S v = if v = S then 1 else 0) ∧
    (∃ C_osc : ℝ, 0 < C_osc ∧
      (∀ (θ : ℝ) (k_c m' : ℕ) (hkm : k_c ≤ m'),
        (have := neZero_three_pow m'; have := neZero_three_pow k_c
         ∑ w : ZMod (3 ^ m'), ‖syrTwistedDist m' θ w - (1 / 3 : ℂ) ^ (m' - k_c) * (twistedStepChar θ) ^ (m' - k_c) *
             syrTwistedDist k_c θ (projMod3Pow m' k_c hkm w)‖ ≤ C_osc * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg))) ∧
      (∀ (k_c m' Q S : ℕ) (hkm : k_c ≤ m'), 4 * m' + 1 ≤ Q → S < Q →
        (have := neZero_three_pow m'; have := neZero_three_pow k_c
         ∑ w : ZMod (3 ^ m'), |geomPairProb m' S w - (1 / 3 : ℝ) ^ (m' - k_c) *
             ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) * geomPairProb k_c u (projMod3Pow m' k_c hkm w)| ≤
           C_osc * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ p_deg) + 2 * (9 / 10 : ℝ) ^ Q))) ∧
    (∀ (M : ℕ) (D : ℝ), ∑ m0 ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.range (4 * M + 1)).filter (fun d : ℕ =>
        D - 2 ≤ (d : ℝ) - (m0 : ℝ) * logTwoThree ∧ (d : ℝ) - (m0 : ℝ) * logTwoThree < D + 1), negBinProb m0 d ≤ 48) ∧
    (discreteDFTIndicator 5 2 2 = 1 ∧ discreteDFTIndicator 5 2 3 = 0 ∧ negBinProb 1 1 = 1 / 2) := by
  obtain ⟨C_osc, hC_pos, hosc⟩ := syrTwistedDist_fine_scale_osc_decay_all_theta hdec_all p_deg
  obtain ⟨C_osc', _, hdec'⟩ := geomPairProb_fixed_sum_offset_decouple_l1 hdec_all p_deg
  exact ⟨fun _ _ _ hQ hS hv => discreteDFTIndicator_eq_ite hQ hS hv,
    ⟨max C_osc C_osc', lt_of_lt_of_le hC_pos (le_max_left _ _),
      fun θ k_c m' hkm => (hosc θ k_c m' hkm).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (by positivity)),
      fun k_c m' Q S hkm hQ hS => (hdec' k_c m' Q S hkm hQ hS).trans (add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (by positivity)) le_rfl)⟩,
    negBinRenewalSum_le_C_ren,
    by simpa using discreteDFTIndicator_eq_ite (Q := 5) (S := 2) (v := 2) (by decide) (by decide) (by decide),
    by simpa using discreteDFTIndicator_eq_ite (Q := 5) (S := 2) (v := 3) (by decide) (by decide) (by decide),
    by rw [negBinProb_eq_choose (by decide) (by decide)]; norm_num⟩

end
end PostTaoBridge.OddCTwistedFixedSumDFTBase

/- APAF Bioinformatics | OddCTwistedFixedSumDFTBase.lean | Approved | 2026-12-30 -/
