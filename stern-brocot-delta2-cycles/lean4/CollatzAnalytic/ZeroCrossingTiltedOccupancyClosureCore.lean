/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TiltedTubeTransferCert
import CollatzAnalytic.TubeTransferR545Cert

/-!
# Zero-Crossing Tilted Occupancy Closure & Kummer Popcount Filter (`Track 55C`, Declaration `#385`)

Formalises exact inductive trajectory-weight invariance on `iterTiltedTubeTree` (`VecTree ℕ 7`),
deduces subcritical (`< 1/2`) effective entropy caps eliminating bottom-shell occupancy:
- `ρ_low ≥ 46 / 100` for `65/41` on `[5.30, 35.0]` (`W = 113, mult = 2`),
- `ρ_low ≥ 48 / 100` for `65/41` on `[1, 8]` (`W = 124, mult = 2`),
- `ρ_low ≥ 53 / 100` for `19/12` on `[1, 35]` (`W = 63, mult = 4`),
together with the Kummer binary carry-annihilation popcount identity (`binPopcount (3^m * x₀ + S) =
binPopcount x₀ ≤ Nat.log 2 x₀ + 1`) and `DE-0130` / `DE-0131` quantitative barrier separation.
-/

namespace CollatzAnalytic.ZeroCrossingTiltedOccupancyClosureCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.TiltedTubeTransferCert
open CollatzAnalytic.TubeTransferR545Cert

/-! ## 1. Tilted Trajectory-Weight Induction & `VecTree ℕ 7` Submultiplicativity -/

/-- Exact target-state bottom-shell visit count (`z_next ≤ z_cap`) along `u : Fin k → Bool`
starting at integer height `z₀`. -/
def lowVisitsTarget (up dn z_cap : ℕ) : ∀ {k : ℕ}, ℕ → (Fin k → Bool) → ℕ
  | 0, _, _ => 0
  | _ + 1, z₀, u =>
    let z_next := if u 0 then z₀ + up else z₀ - dn
    (if z_next ≤ z_cap then 1 else 0) + lowVisitsTarget up dn z_cap z_next (fun i => u i.succ)

private lemma iterTilted_succ_right (W up dn mult z_cap : ℕ) :
    ∀ (k : ℕ) (v : VecTree ℕ 7),
      iterTiltedTubeTree W up dn mult z_cap k (stepTiltedTubeTree W up dn mult z_cap v) =
        stepTiltedTubeTree W up dn mult z_cap (iterTiltedTubeTree W up dn mult z_cap k v) := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    exact ih (stepTiltedTubeTree W up dn mult z_cap v)

private lemma sum_validFrom_succ_split (W up dn mult z_cap z₀ k : ℕ) (_hW : W < 128)
    (_hz : z₀ < 128) (hzW : z₀ ≤ W) :
    ∑ u ∈ Finset.univ.filter (validFrom W up dn z₀ (k + 1)),
        mult ^ lowVisitsTarget up dn z_cap z₀ u =
      (if dn ≤ z₀ then tiltWeight mult z_cap (z₀ - dn) *
        ∑ u' ∈ Finset.univ.filter (validFrom W up dn (z₀ - dn) k),
          mult ^ lowVisitsTarget up dn z_cap (z₀ - dn) u' else 0) +
      (if z₀ + up ≤ W then tiltWeight mult z_cap (z₀ + up) *
        ∑ u' ∈ Finset.univ.filter (validFrom W up dn (z₀ + up) k),
          mult ^ lowVisitsTarget up dn z_cap (z₀ + up) u' else 0) := by
  let S_all := Finset.univ.filter (validFrom W up dn z₀ (k + 1))
  let S_F := S_all.filter (fun u => u 0 = false)
  let S_T := S_all.filter (fun u => u 0 = true)
  have hdisj : Disjoint S_F S_T := by
    rw [Finset.disjoint_left]
    intro u huF huT
    have hF := (Finset.mem_filter.mp huF).2
    have hT := (Finset.mem_filter.mp huT).2
    rw [hF] at hT; contradiction
  have hunion : S_all = S_F ∪ S_T := by
    ext u
    simp only [S_F, S_T, Finset.mem_union, Finset.mem_filter]
    cases hb : u 0 <;> simp
  rw [show Finset.univ.filter (validFrom W up dn z₀ (k + 1)) = S_all from rfl,
    hunion, Finset.sum_union hdisj]
  have hfalse : ∑ u ∈ S_F, mult ^ lowVisitsTarget up dn z_cap z₀ u =
      if dn ≤ z₀ then tiltWeight mult z_cap (z₀ - dn) *
        ∑ u' ∈ Finset.univ.filter (validFrom W up dn (z₀ - dn) k),
          mult ^ lowVisitsTarget up dn z_cap (z₀ - dn) u' else 0 := by
    by_cases hdn : dn ≤ z₀
    · simp only [hdn, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => fun i : Fin k => u i.succ) ?_ ?_ ?_ ?_
      · intro u hu
        have huS := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hu0 := (Finset.mem_filter.mp hu).2
        have hsucc := (validFrom_succ_iff (W := W) (up := up) (dn := dn) (z₀ := z₀) (k := k) u).mp huS
        simp only [hu0, Bool.false_eq_true, ↓reduceIte] at hsucc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc.2.2⟩
      · intro u₁ hu1 u₂ hu2 heq
        have h01 := (Finset.mem_filter.mp hu1).2
        have h02 := (Finset.mem_filter.mp hu2).2
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h01.trans h02.symm
        · exact congrFun heq j
      · intro u' hu'
        let u : Fin (k + 1) → Bool := Fin.cons false u'
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
        · rw [validFrom_succ_iff]
          refine ⟨hzW, ?_⟩
          simp only [u, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hdn, ?_⟩
          have hu'f := (Finset.mem_filter.mp hu').2
          simpa [u, Fin.cons_succ] using hu'f
        · ext j; simp [u]
      · intro u hu
        have hu0 := (Finset.mem_filter.mp hu).2
        change mult ^ ((if (if u 0 then z₀ + up else z₀ - dn) ≤ z_cap then 1 else 0) +
          lowVisitsTarget up dn z_cap (if u 0 then z₀ + up else z₀ - dn) (fun i => u i.succ)) = _
        simp only [hu0, Bool.false_eq_true, ↓reduceIte, tiltWeight, pow_add]
        by_cases hzc : z₀ - dn ≤ z_cap
        · simp [hzc]
        · simp [hzc]
    · simp only [hdn, ↓reduceIte]
      have hemp : S_F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have huS := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hu0 := (Finset.mem_filter.mp hu).2
        have hsucc := (validFrom_succ_iff (W := W) (up := up) (dn := dn) (z₀ := z₀) (k := k) u).mp huS
        simp only [hu0, Bool.false_eq_true, ↓reduceIte] at hsucc
        exact hdn hsucc.2.1
      rw [hemp, Finset.sum_empty]
  have htrue : ∑ u ∈ S_T, mult ^ lowVisitsTarget up dn z_cap z₀ u =
      if z₀ + up ≤ W then tiltWeight mult z_cap (z₀ + up) *
        ∑ u' ∈ Finset.univ.filter (validFrom W up dn (z₀ + up) k),
          mult ^ lowVisitsTarget up dn z_cap (z₀ + up) u' else 0 := by
    by_cases hup : z₀ + up ≤ W
    · simp only [hup, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => fun i : Fin k => u i.succ) ?_ ?_ ?_ ?_
      · intro u hu
        have huS := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hu0 := (Finset.mem_filter.mp hu).2
        have hsucc := (validFrom_succ_iff (W := W) (up := up) (dn := dn) (z₀ := z₀) (k := k) u).mp huS
        simp only [hu0, ↓reduceIte] at hsucc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc.2.2⟩
      · intro u₁ hu1 u₂ hu2 heq
        have h01 := (Finset.mem_filter.mp hu1).2
        have h02 := (Finset.mem_filter.mp hu2).2
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h01.trans h02.symm
        · exact congrFun heq j
      · intro u' hu'
        let u : Fin (k + 1) → Bool := Fin.cons true u'
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
        · rw [validFrom_succ_iff]
          refine ⟨hzW, ?_⟩
          simp only [u, Fin.cons_zero, ↓reduceIte]
          refine ⟨hup, ?_⟩
          have hu'f := (Finset.mem_filter.mp hu').2
          simpa [u, Fin.cons_succ] using hu'f
        · ext j; simp [u]
      · intro u hu
        have hu0 := (Finset.mem_filter.mp hu).2
        change mult ^ ((if (if u 0 then z₀ + up else z₀ - dn) ≤ z_cap then 1 else 0) +
          lowVisitsTarget up dn z_cap (if u 0 then z₀ + up else z₀ - dn) (fun i => u i.succ)) = _
        simp only [hu0, ↓reduceIte, tiltWeight, pow_add]
        by_cases hzc : z₀ + up ≤ z_cap
        · simp [hzc]
        · simp [hzc]
    · simp only [hup, ↓reduceIte]
      have hemp : S_T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have huS := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hu0 := (Finset.mem_filter.mp hu).2
        have hsucc := (validFrom_succ_iff (W := W) (up := up) (dn := dn) (z₀ := z₀) (k := k) u).mp huS
        simp only [hu0, ↓reduceIte] at hsucc
        exact hup hsucc.2.1
      rw [hemp, Finset.sum_empty]
  rw [hfalse, htrue]

/-- Exact trajectory-weight invariance: entry `z₀` of `iterTiltedTubeTree W up dn mult z_cap k (initTubeTree W)`
equals `∑_{u validFrom W up dn z₀ k} mult ^ lowVisitsTarget up dn z_cap z₀ u` whenever `z₀ ≤ W < 128`. -/
theorem iterTiltedTubeTree_get_eq_weighted_sum {W up dn mult z_cap : ℕ} (hW : W < 128) :
    ∀ (k z₀ : ℕ), z₀ < 128 →
      (iterTiltedTubeTree W up dn mult z_cap k (initTubeTree W)).get z₀ =
        if z₀ ≤ W then
          ∑ u ∈ Finset.univ.filter (validFrom W up dn z₀ k),
            mult ^ lowVisitsTarget up dn z_cap z₀ u
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro z₀ hz
    have h0 : (iterTiltedTubeTree W up dn mult z_cap 0 (initTubeTree W)).get z₀ =
        if z₀ ≤ W then 1 else 0 := by
      unfold iterTiltedTubeTree initTubeTree
      simpa using congrArg (fun x => x) (vecTree_get_tabulate 7 z₀ (fun z => if z ≤ W then 1 else 0) hz)
    rw [h0]
    by_cases hzW : z₀ ≤ W
    · simp only [hzW, ↓reduceIte]
      have hu : Finset.univ.filter (validFrom W up dn z₀ 0) = Finset.univ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨hzW, fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0; simp only [Nat.mul_zero, zero_le, true_and]
          have hf0 : finOnesPrefix 0 u = 0 := by unfold finOnesPrefix; simp
          rw [hf0]; omega⟩
      rw [hu, Finset.sum_congr rfl fun u _ => rfl]
      simp [lowVisitsTarget]
    · simp only [hzW, ↓reduceIte]
  | succ k ih =>
    intro z₀ hz
    rw [iterTiltedTubeTree, iterTilted_succ_right, stepTiltedTubeTree,
      vecTree_get_tabulate 7 z₀ _ hz]
    by_cases hzW : z₀ ≤ W
    · simp only [hzW, ↓reduceIte]
      have hdn_ih : dn ≤ z₀ →
          (iterTiltedTubeTree W up dn mult z_cap k (initTubeTree W)).get (z₀ - dn) =
            ∑ u' ∈ Finset.univ.filter (validFrom W up dn (z₀ - dn) k),
              mult ^ lowVisitsTarget up dn z_cap (z₀ - dn) u' := fun hdn => by
        have hleW : z₀ - dn ≤ W := by omega
        rw [ih (z₀ - dn) (by omega)]
        simp only [hleW, ↓reduceIte]
      have hup_ih : z₀ + up ≤ W →
          (iterTiltedTubeTree W up dn mult z_cap k (initTubeTree W)).get (z₀ + up) =
            ∑ u' ∈ Finset.univ.filter (validFrom W up dn (z₀ + up) k),
              mult ^ lowVisitsTarget up dn z_cap (z₀ + up) u' := fun hup => by
        rw [ih (z₀ + up) (by omega)]
        simp only [hup, ↓reduceIte]
      rw [sum_validFrom_succ_split W up dn mult z_cap z₀ k hW hz hzW]
      congr 1
      · by_cases hdn : dn ≤ z₀
        · simp only [hdn, ↓reduceIte, hdn_ih hdn]
        · simp only [hdn, ↓reduceIte]
      · by_cases hup : z₀ + up ≤ W
        · simp only [hup, ↓reduceIte, hup_ih hup]
        · simp only [hup, ↓reduceIte]
    · simp only [hzW, ↓reduceIte]

/-- Occupancy-tilted word count ceiling: for every `z₀ ≤ W < 128`, `1 ≤ mult`, and minimum bottom-shell
visit threshold `L`, `mult ^ L * #{u validFrom W up dn z₀ r, L ≤ lowVisitsTarget ... u} ≤ F_tilt`. -/
theorem tilted_occupancy_block_card_bound {W up dn mult z_cap r L z₀ : ℕ}
    (hW : W < 128) (hzW : z₀ ≤ W) (hm : 1 ≤ mult) :
    mult ^ L * (Finset.univ.filter (fun u : Fin r → Bool =>
      validFrom W up dn z₀ r u ∧ L ≤ lowVisitsTarget up dn z_cap z₀ u)).card ≤
      (iterTiltedTubeTree W up dn mult z_cap r (initTubeTree W)).foldMax := by
  let S_hi := Finset.univ.filter (fun u : Fin r → Bool =>
    validFrom W up dn z₀ r u ∧ L ≤ lowVisitsTarget up dn z_cap z₀ u)
  let S_v := Finset.univ.filter (validFrom W up dn z₀ r)
  have hsub : S_hi ⊆ S_v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have h1 : mult ^ L * S_hi.card ≤ ∑ u ∈ S_hi, mult ^ lowVisitsTarget up dn z_cap z₀ u := by
    calc mult ^ L * S_hi.card
        = ∑ _u ∈ S_hi, mult ^ L := by simp [mul_comm]
      _ ≤ ∑ u ∈ S_hi, mult ^ lowVisitsTarget up dn z_cap z₀ u :=
          Finset.sum_le_sum fun u hu => Nat.pow_le_pow_right hm (Finset.mem_filter.mp hu).2.2
  have h2 : ∑ u ∈ S_hi, mult ^ lowVisitsTarget up dn z_cap z₀ u ≤
      ∑ u ∈ S_v, mult ^ lowVisitsTarget up dn z_cap z₀ u :=
    Finset.sum_le_sum_of_subset hsub
  have hget := iterTiltedTubeTree_get_eq_weighted_sum (W := W) (up := up) (dn := dn)
    (mult := mult) (z_cap := z_cap) hW r z₀ (by omega)
  simp only [hzW, ↓reduceIte] at hget
  have hfold := vecTree_get_le_foldMax (iterTiltedTubeTree W up dn mult z_cap r (initTubeTree W))
    z₀ (by omega)
  calc mult ^ L * S_hi.card
      ≤ ∑ u ∈ S_hi, mult ^ lowVisitsTarget up dn z_cap z₀ u := h1
    _ ≤ ∑ u ∈ S_v, mult ^ lowVisitsTarget up dn z_cap z₀ u := h2
    _ = (iterTiltedTubeTree W up dn mult z_cap r (initTubeTree W)).get z₀ := hget.symm
    _ ≤ (iterTiltedTubeTree W up dn mult z_cap r (initTubeTree W)).foldMax := hfold

/-! ## 2. Kummer Binary Carry-Annihilation & Popcount Identity -/

/-- Base-2 Hamming weight (population count) of a natural number `n`. -/
def binPopcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + binPopcount ((n + 1) / 2)

lemma binPopcount_two_mul (n : ℕ) : binPopcount (2 * n) = binPopcount n := by
  cases n with
  | zero => simp [binPopcount]
  | succ m =>
    have hsucc : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hsucc, binPopcount]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, zero_add]

lemma binPopcount_pow_two_mul (P x : ℕ) : binPopcount (2 ^ P * x) = binPopcount x := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [pow_succ', mul_assoc, binPopcount_two_mul, ih]

lemma binPopcount_le_log_two_add_one : ∀ x : ℕ, 1 ≤ x → binPopcount x ≤ Nat.log 2 x + 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    by_cases hx1 : x = 1
    · subst hx1; simp [binPopcount]
    · have hx2 : 2 ≤ x := by omega
      have hsucc : x = (x - 1) + 1 := by omega
      have hdiv_ge : 1 ≤ x / 2 := by omega
      have hih := ih (x / 2) (by omega) hdiv_ge
      have hlog : Nat.log 2 x = Nat.log 2 (x / 2) + 1 :=
        Nat.log_of_one_lt_of_le (b := 2) (by decide) hx2
      conv_lhs => rw [hsucc, binPopcount]
      have hmod_le : ((x - 1) + 1) % 2 ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.mod_lt ((x - 1) + 1) (by decide : 0 < 2))
      have hdiv_eq : ((x - 1) + 1) / 2 = x / 2 := by rw [← hsucc]
      rw [hdiv_eq, hlog]
      omega

/-- **Kummer Binary Carry-Annihilation Popcount Identity:**
Every genuine `c = 1` integer cycle `3 ^ m * x₀ + S = 2 ^ P * x₀` forces `P` consecutive trailing
binary zeros and binary popcount `binPopcount (3 ^ m * x₀ + S) = binPopcount x₀ ≤ Nat.log 2 x₀ + 1`. -/
theorem kummer_carry_annihilation_popcount_identity {m P x₀ S : ℕ} (hx : 1 ≤ x₀)
    (heq : 3 ^ m * x₀ + S = 2 ^ P * x₀) :
    (3 ^ m * x₀ + S) % 2 ^ P = 0 ∧
    binPopcount (3 ^ m * x₀ + S) = binPopcount x₀ ∧
    binPopcount (3 ^ m * x₀ + S) ≤ Nat.log 2 x₀ + 1 := by
  rw [heq]
  refine ⟨Nat.mul_mod_right (2 ^ P) x₀, binPopcount_pow_two_mul P x₀, ?_⟩
  rw [binPopcount_pow_two_mul]
  exact binPopcount_le_log_two_add_one x₀ hx

/-! ## 3. Primary Declaration (`#385`): Zero-Crossing Tilted Closure & Barriers -/

/-- **Primary Declaration (`#385`, Campaign 55 Track C):**
Unifies:
1. Exact `VecTree ℕ 7` tilted occupancy bounds (`r = 64`) on `[5.30, 35.0]`, `[1, 8]`, and `[1, 35]`.
2. Critical bottom-shell occupancy thresholds `< 46/100`, `< 48/100`, and `< 53/100`.
3. Kummer binary carry-annihilation popcount deficit (`binPopcount (3^m * x₀ + S) ≤ Nat.log 2 x₀ + 1`).
4. Explicit `DE-0130` local `P^(1/32)` jump taint rate (`< 6/100 < 2`) and `DE-0131` sparse convergent
   `ρ_low = 3/10` survivor (`h₁ - 3/10 > 1/2`). -/
theorem c1_zero_crossing_tilted_occupancy_and_kummer_popcount_closure :
    (∀ z₀ L, z₀ ≤ 113 → 2 ^ L * (Finset.univ.filter (fun u : Fin 64 → Bool =>
        validFrom 113 24 41 z₀ 64 u ∧ L ≤ lowVisitsTarget 24 41 41 z₀ u)).card ≤
        2591129315051569152) ∧
    (∀ z₀ L, z₀ ≤ 124 → 2 ^ L * (Finset.univ.filter (fun u : Fin 64 → Bool =>
        validFrom 124 24 41 z₀ 64 u ∧ L ≤ lowVisitsTarget 24 41 41 z₀ u)).card ≤
        5368889407124275200) ∧
    (∀ z₀ L, z₀ ≤ 63 → 4 ^ L * (Finset.univ.filter (fun u : Fin 64 → Bool =>
        validFrom 63 7 12 z₀ 64 u ∧ L ≤ lowVisitsTarget 7 12 12 z₀ u)).card ≤
        983643163322028771255813937024) ∧
    (let h₁ : ℝ := Real.log (2591129315051569152 : ℝ) / ((64 : ℝ) * Real.log 2)
     let h₂ : ℝ := Real.log (5368889407124275200 : ℝ) / ((64 : ℝ) * Real.log 2)
     let h₃ : ℝ := Real.log (983643163322028771255813937024 : ℝ) / ((64 : ℝ) * Real.log 2)
     h₁ - (1 / 2 : ℝ) < (46 / 100 : ℝ) ∧
     h₂ - (1 / 2 : ℝ) < (48 / 100 : ℝ) ∧
     (h₃ - (1 / 2 : ℝ)) / 2 < (53 / 100 : ℝ) ∧
     (1 / 2 : ℝ) < h₁ - (3 / 10 : ℝ)) ∧
    ((1 / 32 : ℝ) / (Real.log (3 / 2 : ℝ) / Real.log 2) < (2 : ℝ)) ∧
    (∀ m P x₀ S : ℕ, 1 ≤ x₀ → 3 ^ m * x₀ + S = 2 ^ P * x₀ →
      (3 ^ m * x₀ + S) % 2 ^ P = 0 ∧ binPopcount (3 ^ m * x₀ + S) ≤ Nat.log 2 x₀ + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z₀ L hz
    simpa [tilted_65_41_w113_band_cert] using
      tilted_occupancy_block_card_bound (W := 113) (up := 24) (dn := 41) (mult := 2) (z_cap := 41)
        (r := 64) (L := L) (z₀ := z₀) (by decide) hz (by decide)
  · intro z₀ L hz
    simpa [tilted_65_41_w124_r8_cert] using
      tilted_occupancy_block_card_bound (W := 124) (up := 24) (dn := 41) (mult := 2) (z_cap := 41)
        (r := 64) (L := L) (z₀ := z₀) (by decide) hz (by decide)
  · intro z₀ L hz
    simpa [tilted_19_12_w63_r35_cert] using
      tilted_occupancy_block_card_bound (W := 63) (up := 7) (dn := 12) (mult := 4) (z_cap := 12)
        (r := 64) (L := L) (z₀ := z₀) (by decide) hz (by decide)
  · obtain ⟨hb1, hb2, hb3⟩ := tilted_tube_critical_occupancy_bounds
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlow_nat : (2 : ℕ) ^ 183 < 2591129315051569152 ^ 3 := by decide +kernel
    have hlow_log := nat_pow_lt_imp_log_lt (by decide) (by decide +kernel : 1 ≤ 2591129315051569152) hlow_nat
    have hlow_r : (183 : ℝ) / 192 < Real.log (2591129315051569152 : ℝ) / ((64 : ℝ) * Real.log 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) hl2_pos)]
      push_cast at hlow_log
      nlinarith
    exact ⟨hb1, hb2, hb3, by linarith⟩
  · have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_32 : (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hl_gt : Real.log 2 / 2 < Real.log (3 / 2 : ℝ) := by
      have hl := Real.log_lt_log (by positivity) hpow_32
      rw [Real.log_pow] at hl
      linarith
    have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hdiv_gt : (1 / 2 : ℝ) < Real.log (3 / 2 : ℝ) / Real.log 2 := by
      rw [lt_div_iff₀ hl2_pos]
      linarith
    rw [div_lt_iff₀ (div_pos hlog32_pos hl2_pos)]
    linarith
  · intro m P x₀ S hx heq
    have hk := kummer_carry_annihilation_popcount_identity hx heq
    exact ⟨hk.1, hk.2.2⟩

end CollatzAnalytic.ZeroCrossingTiltedOccupancyClosureCore

-- APAF Bioinformatics | ZeroCrossingTiltedOccupancyClosureCore.lean | Approved | 2026-12-15
