/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.OddCAboveMinBackwardTreeBase

/-!
# Symmetric Strictly-Increasing Backward Trees & Exact Mod-`5` Certificates (`PT #311` Cert)

Foundational definitions, modular normalisations, exact period-`4` geometric tail bounds, and
exact `10^6`-scaled integer certificates backing `PostTaoBridge.OddCIncTreeSlopeSeparationCore`:

1. `IsIncStepP`, `ReachesIncP`, and `incTreeP p c b N` (symmetric strictly-increasing backward
   tree for `p * x + c`), plus bridge `reachesIncP3_imp_reachesStrictlyAboveC` into `PT #308`.
2. `mod4_geom_sum_le`: exact finite period-`4` geometric tail bound via `ord_5(2) = 4`.
3. `exists_norm_lift25`, `normState5`, `child5_mod25_props`, and `child5_step_props`:
   uniform `c`-independent mod-`5` / mod-`25` normalisation for all `5 ∤ c`.
4. `inc5_shift_ratio_le`: exact zero-error shift scaling for `5 * y + c = 2 ^ a * u`, `a ≥ 3`.
5. Exact `4`-state mod-`5` / `20`-lift mod-`25` certificates for `α = 7/20` (`C = 209`,
   `a_cap = 22`) and `α = 2/5` (`C = 29`, `a_cap = 22`), kernel-verified via `norm_num`/`decide`.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCIncTreeSlopeSeparationCert

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCAboveMinBackwardTreeBase

/-! ## 1. Symmetric Strictly-Increasing `p * x + c` Backward Tree -/

/-- Single strictly-increasing backward step in the `p * x + c` tree:
    `x < y`, both odd and coprime to `p`, with `p * y + c = 2 ^ a * x` for some `a ≥ 1`. -/
def IsIncStepP (p c x y : ℕ) : Prop :=
  x % 2 = 1 ∧ x % p ≠ 0 ∧ y % 2 = 1 ∧ y % p ≠ 0 ∧ x < y ∧ ∃ a ≥ 1, p * y + c = 2 ^ a * x

/-- Reflexive-transitive closure: `y` is reachable from `b` via a finite strictly-increasing
    chain `b = x₀ < x₁ < ... < xₖ = y` of valid `p * x + c` backward steps. -/
inductive ReachesIncP (p c b : ℕ) : ℕ → Prop
  | refl : ReachesIncP p c b b
  | step {x y : ℕ} : ReachesIncP p c b x → IsIncStepP p c x y → ReachesIncP p c b y

/-- Finite strictly-increasing `p * x + c` backward tree rooted at `b`, truncated at `N`. -/
noncomputable def incTreeP (p c b N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ ReachesIncP p c b y)

lemma mem_incTreeP {p c b N y : ℕ} :
    y ∈ incTreeP p c b N ↔
      y ∈ Finset.Ico 1 (N + 1) ∧ y % 2 = 1 ∧ ReachesIncP p c b y := by
  simp [incTreeP]

lemma reachesIncP_le {p c b z : ℕ} (h : ReachesIncP p c b z) : b ≤ z := by
  induction h with
  | refl => exact le_rfl
  | step _ hs ih => exact le_trans ih hs.2.2.2.2.1.le

lemma reachesIncP_head_step {p c b z : ℕ} (h : ReachesIncP p c b z) :
    z = b ∨ ∃ y, IsIncStepP p c b y ∧ ReachesIncP p c y z := by
  induction h with
  | refl => exact Or.inl rfl
  | @step x y _ hxy ih =>
    rcases ih with rfl | ⟨w, hbw, hwx⟩
    · exact Or.inr ⟨y, hxy, ReachesIncP.refl⟩
    · exact Or.inr ⟨w, hbw, ReachesIncP.step hwx hxy⟩

lemma reachesIncP_prepend {p c u y z : ℕ} (huy : IsIncStepP p c u y) (hyz : ReachesIncP p c y z) :
    ReachesIncP p c u z := by
  induction hyz with
  | refl => exact ReachesIncP.step ReachesIncP.refl huy
  | step _ hs ih => exact ReachesIncP.step ih hs

lemma isIncStep5_exp_ge_three {c x y a : ℕ} (hc_pos : 1 ≤ c) (hxy : x < y)
    (heq : 5 * y + c = 2 ^ a * x) : 3 ≤ a := by
  have hx_lt : 5 * x < 2 ^ a * x := by omega
  have h5_lt : 5 < 2 ^ a := lt_of_mul_lt_mul_right hx_lt (Nat.zero_le x)
  by_contra ha
  interval_cases a <;> norm_num at h5_lt

lemma isIncStep3_imp_syrOddStepC {c x y : ℕ} (h : IsIncStepP 3 c x y) :
    syrOddStepC c y = x := by
  obtain ⟨hx_odd, _, _, _, _, a, _, heq⟩ := h
  have hv_zero : v2 x = 0 := by
    by_contra hne
    have h2x : 2 ∣ x := dvd_trans (dvd_pow_self 2 hne) (two_pow_v2_dvd (by omega))
    omega
  have hv_eq : ∀ k, v2 (2 ^ k * x) = k := fun k => by
    induction k with
    | zero => simpa using hv_zero
    | succ k ih =>
      rw [pow_succ', mul_assoc, v2_two_mul (Nat.mul_pos (Nat.two_pow_pos k) (by omega)), ih]
      omega
  unfold syrOddStepC
  simp only [show y ≠ 0 by omega, ↓reduceIte, heq, hv_eq a,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

lemma reachesIncP3_imp_reachesStrictlyAboveC {c u z : ℕ} (h : ReachesIncP 3 c u z) :
    ReachesStrictlyAboveC c u z := by
  induction h with
  | refl => exact reachesStrictlyAboveC_self c u
  | @step x y hux hxy ih =>
    obtain ⟨j, hj, hgt⟩ := ih
    have hsyr : syrOddStepC c y = x := isIncStep3_imp_syrOddStepC hxy
    have hlt : u < y := lt_of_le_of_lt (reachesIncP_le hux) hxy.2.2.2.2.1
    refine ⟨j + 1, ?_, fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply, hsyr, hj]
    · cases i with
      | zero => simpa using hlt
      | succ i' =>
        rw [Function.iterate_succ_apply, hsyr]
        exact hgt i' (Nat.lt_of_succ_lt_succ hi)

/-! ## 2. Exact Period-`4` Geometric Tail & Mod-`5` / Mod-`25` Normalisation -/

private lemma ord5_two_dvd_sub {a b : ℕ} (h1 : (2 ^ a) % 5 = 1) (h2 : (2 ^ b) % 5 = 1)
    (hle : a ≤ b) : 4 ∣ b - a := by
  have hd_mod : (2 ^ (b - a)) % 5 = 1 := by
    have hmul : (2 ^ a * 2 ^ (b - a)) % 5 = (2 ^ b) % 5 := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [h2, Nat.mul_mod, h1, one_mul, Nat.mod_mod] at hmul
    exact hmul
  have hrem : (2 ^ ((b - a) % 4)) % 5 = 1 := by
    have hdiv : b - a = 4 * ((b - a) / 4) + (b - a) % 4 := (Nat.div_add_mod (b - a) 4).symm
    rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 4)] at hd_mod
    norm_num at hd_mod
    exact hd_mod
  have hlt : (b - a) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hzero : (b - a) % 4 = 0 := by
    set r := (b - a) % 4
    interval_cases r <;> simp_all
  exact Nat.dvd_of_mod_eq_zero hzero

private lemma two_pow_same_mod5_imp_dvd4 {u a b : ℕ}
    (ha : (2 ^ a * u) % 5 = 1) (hb : (2 ^ b * u) % 5 = 1) (hle : a ≤ b) :
    4 ∣ b - a := by
  have h1 : (2 ^ a * 2 ^ (b - a) * u) % 5 = (2 ^ b * u) % 5 := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have heq : (2 ^ (b - a) * (2 ^ a * u)) % 5 = (2 ^ a * u) % 5 := by
    calc (2 ^ (b - a) * (2 ^ a * u)) % 5 = (2 ^ a * 2 ^ (b - a) * u) % 5 := by ring_nf
      _ = (2 ^ b * u) % 5 := h1
      _ = 1 := hb
      _ = (2 ^ a * u) % 5 := ha.symm
  rw [Nat.mul_mod, ha, mul_one, Nat.mod_mod] at heq
  simpa using ord5_two_dvd_sub (a := 0) (b := b - a) (by norm_num) heq (Nat.zero_le _)

/-- Period-`4` geometric tail bound: for any finite `F : Finset ℕ` whose elements satisfy
    `a_min ≤ a` and `(2 ^ a * u) % 5 = 1`, and any `0 < α`:
    `∑ a ∈ F, (5 / 2^a)^α ≤ (5 / 2^a_min)^α / (1 - (1/16)^α)`. -/
lemma mod4_geom_sum_le {F : Finset ℕ} {a_min u : ℕ} {α : ℝ} (hα : 0 < α)
    (hmin : ∀ a ∈ F, a_min ≤ a) (hcong : ∀ a ∈ F, (2 ^ a * u) % 5 = 1) :
    ∑ a ∈ F, ((5 : ℝ) / (2 : ℝ) ^ a) ^ α ≤
      ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α / (1 - ((1 : ℝ) / 16) ^ α) := by
  set r : ℝ := ((1 : ℝ) / 16) ^ α
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) α
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hden_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  by_cases hne : F.Nonempty
  · set a0 := F.min' hne
    have ha0_mem : a0 ∈ F := Finset.min'_mem F hne
    have ha0_ge : a_min ≤ a0 := hmin a0 ha0_mem
    have ha0_c : (2 ^ a0 * u) % 5 = 1 := hcong a0 ha0_mem
    let kFn : ℕ → ℕ := fun a => (a - a0) / 4
    have hstep : ∀ a ∈ F, a_min + 4 * kFn a ≤ a := fun a ha => by
      have ha_ge : a0 ≤ a := Finset.min'_le F a ha
      have : 4 * kFn a = a - a0 :=
        Nat.mul_div_cancel' (two_pow_same_mod5_imp_dvd4 ha0_c (hcong a ha) ha_ge)
      omega
    have hinj : Set.InjOn kFn (F : Set ℕ) := fun a ha b hb hab => by
      have ha_ge : a0 ≤ a := Finset.min'_le F a ha
      have hb_ge : a0 ≤ b := Finset.min'_le F b hb
      have hda : 4 * kFn a = a - a0 :=
        Nat.mul_div_cancel' (two_pow_same_mod5_imp_dvd4 ha0_c (hcong a ha) ha_ge)
      have hdb : 4 * kFn b = b - a0 :=
        Nat.mul_div_cancel' (two_pow_same_mod5_imp_dvd4 ha0_c (hcong b hb) hb_ge)
      omega
    let K : ℕ := (F.image kFn).sup id + 1
    have himg_sub : F.image kFn ⊆ Finset.range K := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hterm : ∀ a ∈ F, ((5 : ℝ) / (2 : ℝ) ^ a) ^ α ≤
        ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * r ^ kFn a := fun a ha => by
      have h2le : (2 : ℝ) ^ (a_min + 4 * kFn a) ≤ (2 : ℝ) ^ a := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hstep a ha)
      have hdiv : (5 : ℝ) / (2 : ℝ) ^ a ≤ (5 : ℝ) / (2 : ℝ) ^ (a_min + 4 * kFn a) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2le
      have hsplit : (5 : ℝ) / (2 : ℝ) ^ (a_min + 4 * kFn a) =
          ((5 : ℝ) / (2 : ℝ) ^ a_min) * ((1 : ℝ) / 16) ^ kFn a := by
        rw [pow_add, pow_mul, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num, div_pow, one_pow]
        ring
      calc ((5 : ℝ) / (2 : ℝ) ^ a) ^ α
          ≤ (((5 : ℝ) / (2 : ℝ) ^ a_min) * ((1 : ℝ) / 16) ^ kFn a) ^ α :=
            Real.rpow_le_rpow (by positivity) (hdiv.trans_eq hsplit) hα.le
        _ = ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * (((1 : ℝ) / 16) ^ kFn a) ^ α :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * r ^ kFn a := by
            congr 1
            rw [← Real.rpow_natCast ((1 : ℝ) / 16), ← Real.rpow_mul (by norm_num),
              mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc ∑ a ∈ F, ((5 : ℝ) / (2 : ℝ) ^ a) ^ α
        ≤ ∑ a ∈ F, ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * r ^ kFn a := Finset.sum_le_sum hterm
      _ = ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * ∑ a ∈ F, r ^ kFn a := (Finset.mul_sum _ _ _).symm
      _ = ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * ∑ k ∈ F.image kFn, r ^ k := by
          rw [Finset.sum_image hinj]
      _ ≤ ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * ∑ k ∈ Finset.range K, r ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => pow_nonneg hr_nn _
      _ = ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * ((1 - r ^ K) / (1 - r)) := by
          rw [geom_sum_eq hr_lt1.ne]
          congr 1
          have : r - 1 ≠ 0 := by linarith
          field_simp; ring
      _ ≤ ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α * (1 / (1 - r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) hden_pos.le
      _ = ((5 : ℝ) / (2 : ℝ) ^ a_min) ^ α / (1 - r) := by ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact div_nonneg (by positivity) hden_pos.le

private lemma exists_inv_mod25 {c : ℕ} (hc5 : c % 5 ≠ 0) :
    ∃ inv : ℕ, inv < 25 ∧ (inv * c) % 25 = 1 := by
  have hmod_ne : (c % 25) % 5 ≠ 0 := by omega
  have hlt : c % 25 < 25 := Nat.mod_lt c (by decide)
  have hinv_small : ∀ r : ℕ, r < 25 → r % 5 ≠ 0 → ∃ inv < 25, (inv * r) % 25 = 1 := by
    decide
  obtain ⟨inv, hinv_lt, hinv_eq⟩ := hinv_small (c % 25) hlt hmod_ne
  refine ⟨inv, hinv_lt, ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod] at hinv_eq
  rw [Nat.mul_mod]
  exact hinv_eq

/-- Normalised mod-`25` state `u25 < 25` such that `(u25 * c) % 25 = u % 25`. -/
lemma exists_norm_lift25 {c u : ℕ} (hc5 : c % 5 ≠ 0) (hu5 : u % 5 ≠ 0) :
    ∃ u25 : ℕ, u25 < 25 ∧ u25 % 5 ≠ 0 ∧ (u25 * c) % 25 = u % 25 := by
  obtain ⟨inv, _, hinv⟩ := exists_inv_mod25 hc5
  let u25 := (u * inv) % 25
  have h1 : (u25 * c) % 25 = u % 25 := by
    dsimp only [u25]
    calc (u * inv % 25 * c) % 25 = (u * inv * c) % 25 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (u * (inv * c)) % 25 := by rw [mul_assoc]
      _ = (u * ((inv * c) % 25)) % 25 := by rw [Nat.mul_mod_mod]
      _ = u % 25 := by rw [hinv, mul_one]
  refine ⟨u25, Nat.mod_lt _ (by decide), ?_, h1⟩
  intro hdiv
  have h5 : (u25 * c) % 5 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) c)
  have hmod5 : (u25 * c) % 5 = u % 5 := by
    have := congrArg (· % 5) h1
    simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using this
  exact hu5 (hmod5 ▸ h5)

/-- Canonical mod-`5` state `s ∈ {1, 2, 3, 4}` satisfying `(s * c) % 5 = u % 5`. -/
noncomputable def normState5 (c u : ℕ) : ℕ :=
  if h : ∃ s < 5, (s * c) % 5 = u % 5 then Classical.choose h else 0

lemma normState5_spec {c u : ℕ} (hc5 : c % 5 ≠ 0) (hu5 : u % 5 ≠ 0) :
    normState5 c u < 5 ∧ normState5 c u % 5 ≠ 0 ∧ (normState5 c u * c) % 5 = u % 5 := by
  obtain ⟨u25, _, _, hu25⟩ := exists_norm_lift25 hc5 hu5
  have hex : ∃ s < 5, (s * c) % 5 = u % 5 := by
    refine ⟨u25 % 5, Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have := congrArg (· % 5) hu25
    simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using this
  have hspec := Classical.choose_spec hex
  have heq : normState5 c u = Classical.choose hex := by
    unfold normState5; exact dite_eq_left hex
  rw [heq]
  refine ⟨hspec.1, ?_, hspec.2⟩
  intro hdiv
  have h5 : (Classical.choose hex * c) % 5 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) c)
  exact hu5 (hspec.2.symm.trans h5)

lemma normState5_eq_of_mul_mod5 {c u s : ℕ} (hc5 : c % 5 ≠ 0) (hu5 : u % 5 ≠ 0)
    (hs : s < 5) (hmod : (s * c) % 5 = u % 5) : normState5 c u = s := by
  have ⟨hlt, _, hsp⟩ := normState5_spec hc5 hu5
  have hdiff : ((normState5 c u : ℤ) - (s : ℤ)) * (c : ℤ) % 5 = 0 := by
    have h1 : (normState5 c u * c : ℕ) % 5 = (s * c : ℕ) % 5 := hsp.trans hmod.symm
    have h1z : ((normState5 c u : ℤ) * (c : ℤ)) % 5 = ((s : ℤ) * (c : ℤ)) % 5 := by
      exact_mod_cast h1
    rw [sub_mul, Int.sub_emod, h1z, sub_self, Int.zero_emod]
  have hdvd : (5 : ℤ) ∣ ((normState5 c u : ℤ) - (s : ℤ)) * (c : ℤ) :=
    Int.dvd_of_emod_eq_zero hdiff
  have hcop : IsCoprime (5 : ℤ) (c : ℤ) := by
    have h5 : Nat.Coprime 5 c := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd =>
      hc5 (Nat.mod_eq_zero_of_dvd hd)
    exact_mod_cast h5
  have hd5 : (5 : ℤ) ∣ ((normState5 c u : ℤ) - (s : ℤ)) := hcop.dvd_of_dvd_mul_right hdvd
  omega

/-- Congruence bridge connecting `5 * y + c = 2 ^ a * u` directly to the `c`-independent
    mod-`25` lift `u25` satisfying `(u25 * c) % 25 = u % 25`. -/
lemma child5_mod25_props {c u y u25 a : ℕ} (hc5 : c % 5 ≠ 0) (hu5 : u % 5 ≠ 0)
    (hy5 : y % 5 ≠ 0) (hu25_eq : (u25 * c) % 25 = u % 25) (ha3 : 3 ≤ a)
    (heq : 5 * y + c = 2 ^ a * u) :
    (2 ^ a * u25) % 5 = 1 ∧
      (2 ^ a * u25 - 1) % 5 = 0 ∧
      ((2 ^ a * u25 - 1) / 5) % 5 ≠ 0 ∧
      normState5 c y = ((2 ^ a * u25 - 1) / 5) % 5 := by
  have hu25_pos : 1 ≤ u25 := by
    by_contra h0
    have hz : u25 = 0 := by omega
    rw [hz, zero_mul, Nat.zero_mod] at hu25_eq
    have : u % 5 = 0 := by
      have := congrArg (· % 5) hu25_eq
      simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using this.symm
    exact hu5 this
  have h2a_ge8 : 8 ≤ 2 ^ a := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
  have h5y : 5 * y = 2 ^ a * u - c := by omega
  have hcong : (5 * y) % 25 = ((2 ^ a * u25 - 1) * c) % 25 := by
    have hmul : (2 ^ a * u) % 25 = (2 ^ a * u25 * c) % 25 := by
      calc (2 ^ a * u) % 25 = (2 ^ a * (u % 25)) % 25 := by rw [Nat.mul_mod_mod]
        _ = (2 ^ a * ((u25 * c) % 25)) % 25 := by rw [← hu25_eq]
        _ = (2 ^ a * u25 * c) % 25 := by rw [Nat.mul_mod_mod, mul_assoc]
    have hle1 : c ≤ 2 ^ a * u := by omega
    have hle2 : 1 ≤ 2 ^ a * u25 := by nlinarith
    have hm_z : ((2 ^ a * u : ℕ) : ℤ) % 25 = ((2 ^ a * u25 * c : ℕ) : ℤ) % 25 := by
      exact_mod_cast hmul
    have hz : ((2 ^ a * u - c : ℕ) : ℤ) % 25 = (((2 ^ a * u25 - 1) * c : ℕ) : ℤ) % 25 := by
      have hL : ((2 ^ a * u - c : ℕ) : ℤ) = ((2 ^ a * u : ℕ) : ℤ) - (c : ℤ) := Nat.cast_sub hle1
      have hR : (((2 ^ a * u25 - 1) * c : ℕ) : ℤ) = ((2 ^ a * u25 * c : ℕ) : ℤ) - (c : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle2, Nat.cast_one, sub_mul, one_mul]; push_cast; rfl
      rw [hL, hR, Int.sub_emod, hm_z, ← Int.sub_emod]
    rw [h5y]
    exact_mod_cast hz
  have h5_dvd_prod : 5 ∣ (2 ^ a * u25 - 1) * c := by
    have hm5 : (5 * y) % 5 = ((2 ^ a * u25 - 1) * c) % 5 := by
      have := congrArg (· % 5) hcong
      simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using this
    exact Nat.dvd_of_mod_eq_zero (by rw [← hm5]; exact Nat.mul_mod_right 5 y)
  have hcop : Nat.Coprime 5 c := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd =>
    hc5 (Nat.mod_eq_zero_of_dvd hd)
  have h5_dvd_num : 5 ∣ 2 ^ a * u25 - 1 := hcop.dvd_of_dvd_mul_right h5_dvd_prod
  set q := (2 ^ a * u25 - 1) / 5
  have h5q : 5 * q = 2 ^ a * u25 - 1 := Nat.mul_div_cancel' h5_dvd_num
  have hmod_add : 2 ^ a * u25 = 5 * q + 1 := by
    have : 1 ≤ 2 ^ a * u25 := by nlinarith
    omega
  have hmod1 : (2 ^ a * u25) % 5 = 1 := by rw [hmod_add]; omega
  have hsub0 : (2 ^ a * u25 - 1) % 5 = 0 := by rw [← h5q]; exact Nat.mul_mod_right 5 q
  have hy_mod5 : (q % 5 * c) % 5 = y % 5 := by
    have h5eq : (5 * y) % 25 = (5 * (q * c)) % 25 := by rw [hcong, ← h5q, mul_assoc]
    have h5z : ((5 * y : ℕ) : ℤ) % 25 = ((5 * (q * c) : ℕ) : ℤ) % 25 := by exact_mod_cast h5eq
    have hd25 : (25 : ℤ) ∣ 5 * ((y : ℤ) - (q * c : ℕ)) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have : 5 * ((y : ℤ) - (q * c : ℕ)) = ((5 * y : ℕ) : ℤ) - ((5 * (q * c) : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.sub_emod, h5z, sub_self, Int.zero_emod]
    have hd5 : (5 : ℤ) ∣ (y : ℤ) - (q * c : ℕ) := by
      obtain ⟨k, hk⟩ := hd25; exact ⟨k, by omega⟩
    have hm : y % 5 = (q * c) % 5 := by
      obtain ⟨k, hk⟩ := hd5
      exact_mod_cast (show (y : ℤ) % 5 = ((q * c : ℕ) : ℤ) % 5 by omega)
    calc (q % 5 * c) % 5 = (q * c) % 5 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = y % 5 := hm.symm
  have hq5 : q % 5 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, Nat.zero_mod] at hy_mod5
    exact hy5 hy_mod5.symm
  have hns : normState5 c y = q % 5 :=
    normState5_eq_of_mul_mod5 hc5 hy5 (Nat.mod_lt _ (by decide)) hy_mod5
  exact ⟨hmod1, hsub0, hq5, hns⟩

/-- Shared child-step arithmetic for `5 * y + c = 2 ^ a * u` given a valid exponent `a ≥ 3`. -/
lemma child5_step_props {c u u25 a : ℕ} (hc_odd : c % 2 = 1) (hc5 : c % 5 ≠ 0)
    (hu5 : u % 5 ≠ 0) (huc : c < 3 * u) (hu25_5 : u25 % 5 ≠ 0)
    (hu25_eq : (u25 * c) % 25 = u % 25) (ha3 : 3 ≤ a)
    (hmod1 : (2 ^ a * u25) % 5 = 1) (hq5 : ((2 ^ a * u25 - 1) / 5) % 5 ≠ 0) :
    let y := (2 ^ a * u - c) / 5
    5 * y + c = 2 ^ a * u ∧ u < y ∧ y % 2 = 1 ∧ y % 5 ≠ 0 ∧
      normState5 c y = ((2 ^ a * u25 - 1) / 5) % 5 := by
  intro y
  have hu25_pos : 1 ≤ u25 := by
    by_contra h0
    have hz : u25 = 0 := by omega
    rw [hz] at hu25_5
    exact hu25_5 rfl
  have h2a_ge8 : 8 ≤ 2 ^ a := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
  have h5dvd : 5 ∣ 2 ^ a * u - c := by
    have hmul : (2 ^ a * u) % 5 = (2 ^ a * u25 * c) % 5 := by
      calc (2 ^ a * u) % 5 = (2 ^ a * (u % 5)) % 5 := by rw [Nat.mul_mod_mod]
        _ = (2 ^ a * ((u25 * c) % 5)) % 5 := by
            have := congrArg (· % 5) hu25_eq
            simp only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] at this
            rw [← this]
        _ = (2 ^ a * u25 * c) % 5 := by rw [Nat.mul_mod_mod, mul_assoc]
    have : (2 ^ a * u) % 5 = c % 5 := by
      rw [hmul, Nat.mul_mod, hmod1, one_mul, Nat.mod_mod]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have heq : 5 * y + c = 2 ^ a * u := by
    have h5y : 5 * y = 2 ^ a * u - c := Nat.mul_div_cancel' h5dvd
    have : c ≤ 2 ^ a * u := by nlinarith
    omega
  have huy : u < y := by nlinarith
  have hy_odd : y % 2 = 1 := by
    have h2e : (2 ^ a) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have hpe : (2 ^ a * u) % 2 = 0 := by rw [Nat.mul_mod, h2e, zero_mul, Nat.zero_mod]
    omega
  have hy5 : y % 5 ≠ 0 := by
    intro h0
    have h5c : (2 ^ a * u - c) % 25 = 0 := by
      have : 5 * y = 2 ^ a * u - c := by omega
      omega
    have hmul25 : (2 ^ a * u) % 25 = (2 ^ a * u25 * c) % 25 := by
      calc (2 ^ a * u) % 25 = (2 ^ a * (u % 25)) % 25 := by rw [Nat.mul_mod_mod]
        _ = (2 ^ a * ((u25 * c) % 25)) % 25 := by rw [← hu25_eq]
        _ = (2 ^ a * u25 * c) % 25 := by rw [Nat.mul_mod_mod, mul_assoc]
    have hle1 : c ≤ 2 ^ a * u := by omega
    have hle2 : 1 ≤ 2 ^ a * u25 := by nlinarith
    have hz : ((2 ^ a * u25 - 1) * c : ℕ) % 25 = 0 := by
      have hm_z : ((2 ^ a * u : ℕ) : ℤ) % 25 = ((2 ^ a * u25 * c : ℕ) : ℤ) % 25 := by
        exact_mod_cast hmul25
      have h0z : ((2 ^ a * u - c : ℕ) : ℤ) % 25 = 0 := by exact_mod_cast h5c
      have hL : ((2 ^ a * u - c : ℕ) : ℤ) = ((2 ^ a * u : ℕ) : ℤ) - (c : ℤ) :=
        Nat.cast_sub hle1
      have hR : (((2 ^ a * u25 - 1) * c : ℕ) : ℤ) =
          ((2 ^ a * u25 * c : ℕ) : ℤ) - (c : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle2, Nat.cast_one, sub_mul, one_mul]; push_cast; rfl
      have hz' : (((2 ^ a * u25 - 1) * c : ℕ) : ℤ) % 25 = 0 := by
        rw [hR, Int.sub_emod, ← hm_z, ← Int.sub_emod, ← hL]
        exact h0z
      exact_mod_cast hz'
    have hcop : Nat.Coprime 25 c := by
      have h5p : Nat.Coprime 5 c := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
        fun hd => hc5 (Nat.mod_eq_zero_of_dvd hd)
      simpa using h5p.pow_left 2
    have hd25 : 25 ∣ 2 ^ a * u25 - 1 := hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hns := (child5_mod25_props hc5 hu5 hy5 hu25_eq ha3 heq).2.2.2
  exact ⟨heq, huy, hy_odd, hy5, hns⟩

/-! ## 3. Exact Rational-Power Helpers & Mod-`5` / Mod-`25` Certificates -/

/-- Exact rational-power ceiling helper for `ℝ` bounds from integer inequalities. -/
lemma rpow_le_div_of_pow_le {p q num den w S : ℕ} (hq : 0 < q) (hden : 0 < den)
    (hS : 0 < S) (hint : num ^ p * S ^ q ≤ w ^ q * den ^ p) :
    ((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤ (w : ℝ) / (S : ℝ) := by
  have hreal : ((num : ℝ) / (den : ℝ)) ^ p ≤ ((w : ℝ) / (S : ℝ)) ^ q := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hint
  have hroot := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ (1 : ℝ) / q)
  have hl : (((num : ℝ) / (den : ℝ)) ^ p) ^ ((1 : ℝ) / q) =
      ((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hr : (((w : ℝ) / (S : ℝ)) ^ q) ^ ((1 : ℝ) / q) = (w : ℝ) / (S : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [show (q : ℝ) * ((1 : ℝ) / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  rwa [hl, hr] at hroot

/-- Exact zero-error shift scaling inequality for `5 * y + c = 2 ^ a * u`, `a ≥ 3`, `c < 3 * u`. -/
lemma inc5_shift_ratio_le {c u y N a : ℕ} (hbc : c < 3 * u)
    (huy : u < y) (hyN : y ≤ N) (ha3 : 3 ≤ a) (heq : 5 * y + c = 2 ^ a * u) :
    ((N : ℝ) - (c : ℝ) / 3) / ((y : ℝ) - (c : ℝ) / 3) ≤
      (5 : ℝ) / (2 : ℝ) ^ a * (((N : ℝ) - (c : ℝ) / 3) / ((u : ℝ) - (c : ℝ) / 3)) := by
  have hu_pos : 0 < (u : ℝ) - (c : ℝ) / 3 := by
    have : (c : ℝ) < 3 * (u : ℝ) := by exact_mod_cast hbc
    linarith
  have hy_pos : 0 < (y : ℝ) - (c : ℝ) / 3 := by
    have : (u : ℝ) < (y : ℝ) := by exact_mod_cast huy
    linarith
  have hN_nn : 0 ≤ (N : ℝ) - (c : ℝ) / 3 := by
    have : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hyN
    linarith
  have h2a_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ a := by
    exact_mod_cast (calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3)
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Nat.zero_le c)
  have h5y_eq : (5 : ℝ) * (y : ℝ) + (c : ℝ) = (2 : ℝ) ^ a * (u : ℝ) := by exact_mod_cast heq
  have hshift : (2 : ℝ) ^ a * ((u : ℝ) - (c : ℝ) / 3) ≤ (5 : ℝ) * ((y : ℝ) - (c : ℝ) / 3) := by
    have hdiff : (5 : ℝ) * ((y : ℝ) - (c : ℝ) / 3) - (2 : ℝ) ^ a * ((u : ℝ) - (c : ℝ) / 3) =
        ((2 : ℝ) ^ a - 8) * (c : ℝ) / 3 := by linarith
    have hge0 : 0 ≤ ((2 : ℝ) ^ a - 8) * (c : ℝ) / 3 := by
      have := mul_nonneg (sub_nonneg.mpr h2a_ge8) hc_nn
      linarith
    linarith
  rw [div_mul_div_comm, div_le_div_iff₀ hy_pos (by positivity)]
  calc ((N : ℝ) - (c : ℝ) / 3) * ((2 : ℝ) ^ a * ((u : ℝ) - (c : ℝ) / 3))
      ≤ ((N : ℝ) - (c : ℝ) / 3) * (5 * ((y : ℝ) - (c : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hshift hN_nn
    _ = 5 * ((N : ℝ) - (c : ℝ) / 3) * ((y : ℝ) - (c : ℝ) / 3) := by ring

/-- Exact `4`-state mod-`5` weights for `α = 7/20`. -/
def certLam720 : ℕ → ℕ
  | 1 => 785 | 2 => 1000 | 3 => 616 | 4 => 483 | _ => 0

/-- Exact `10^6`-scaled ceiling upper bounds for `(5 / 2^a)^(7/20)` (`a ∈ [3, 22]`). -/
def certW720 : ℕ → ℕ
  | 3 => 848317 | 4 => 665576 | 5 => 522201 | 6 => 409710 | 7 => 321452
  | 8 => 252207 | 9 => 197877 | 10 => 155252 | 11 => 121808 | 12 => 95569
  | 13 => 74982 | 14 => 58830 | 15 => 46157 | 16 => 36214 | 17 => 28413
  | 18 => 22293 | 19 => 17491 | 20 => 13723 | 21 => 10767 | 22 => 8448
  | _ => 0

/-- Exact `4`-state mod-`5` weights for `α = 2/5`. -/
def certLam25 : ℕ → ℕ
  | 1 => 758 | 2 => 1000 | 3 => 574 | 4 => 435 | _ => 0

/-- Exact `10^6`-scaled ceiling upper bounds for `(5 / 2^a)^(2/5)` (`a ∈ [3, 22]`). -/
def certW25 : ℕ → ℕ
  | 3 => 828614 | 4 => 627972 | 5 => 475914 | 6 => 360675 | 7 => 273341
  | 8 => 207154 | 9 => 156993 | 10 => 118979 | 11 => 90169 | 12 => 68336
  | 13 => 51789 | 14 => 39249 | 15 => 29745 | 16 => 22543 | 17 => 17084
  | 18 => 12948 | 19 => 9813 | 20 => 7437 | 21 => 5636 | 22 => 4271
  | _ => 0

/-- Exponent list `[3, ..., 22]` (`a_cap = 22`). -/
def certExpList5 : List ℕ :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

/-- Valid `5 ∤ y` child exponent predicate for mod-`25` lift `u25`. -/
def certValidExp5 (u25 a : ℕ) : Bool :=
  decide ((2 ^ a * u25 - 1) % 5 = 0 ∧ ((2 ^ a * u25 - 1) / 5) % 5 ≠ 0)

/-- Exact child-weight sum across `a ∈ certExpList5` for lift `u25 mod 25`. -/
def certChildSum5 (lam w : ℕ → ℕ) (u25 : ℕ) : ℕ :=
  (certExpList5.filter (certValidExp5 u25)).foldl
    (fun acc a => acc + w a * lam (((2 ^ a * u25 - 1) / 5) % 5)) 0

lemma foldl_add_eq_sum_pt (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc a => acc + f a) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, add_assoc]

lemma certChildSum5_eq_finset_sum (lam w : ℕ → ℕ) (u25 : ℕ) :
    certChildSum5 lam w u25 =
      ∑ a ∈ certExpList5.toFinset.filter (fun a => certValidExp5 u25 a = true),
        w a * lam (((2 ^ a * u25 - 1) / 5) % 5) := by
  unfold certChildSum5
  rw [foldl_add_eq_sum_pt, zero_add]
  have hnd : (certExpList5.filter (certValidExp5 u25)).Nodup :=
    List.Nodup.filter _ (by decide)
  rw [← List.sum_toFinset _ hnd, List.toFinset_filter]

lemma certW720_rpow_ge (a : ℕ) (ha3 : 3 ≤ a) (ha22 : a ≤ 22) :
    ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((7 : ℝ) / 20) ≤ (certW720 a : ℝ) / 1000000 := by
  have hint : 5 ^ 7 * 1000000 ^ 20 ≤ certW720 a ^ 20 * (2 ^ a) ^ 7 := by
    interval_cases a <;> norm_num [certW720]
  have h := rpow_le_div_of_pow_le (p := 7) (q := 20) (num := 5) (den := 2 ^ a)
    (w := certW720 a) (S := 1000000) (by decide) (by positivity) (by decide) hint
  simpa using h

lemma certW25_rpow_ge (a : ℕ) (ha3 : 3 ≤ a) (ha22 : a ≤ 22) :
    ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) ≤ (certW25 a : ℝ) / 1000000 := by
  have hint : 5 ^ 2 * 1000000 ^ 5 ≤ certW25 a ^ 5 * (2 ^ a) ^ 2 := by
    interval_cases a <;> norm_num [certW25]
  have h := rpow_le_div_of_pow_le (p := 2) (q := 5) (num := 5) (den := 2 ^ a)
    (w := certW25 a) (S := 1000000) (by decide) (by positivity) (by decide) hint
  simpa using h

lemma cert720_tail_le :
    ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ ((7 : ℝ) / 20) / (1 - ((1 : ℝ) / 16) ^ ((7 : ℝ) / 20)) ≤
      (10672 : ℝ) / 1000000 := by
  have hnum : ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ ((7 : ℝ) / 20) ≤ (6628 : ℝ) / 1000000 := by
    have h := rpow_le_div_of_pow_le (p := 7) (q := 20) (num := 5) (den := 2 ^ 23)
      (w := 6628) (S := 1000000) (by decide) (by positivity) (by decide) (by norm_num)
    have hcast : ((2 : ℝ) ^ (23 : ℕ)) = ((2 ^ 23 : ℕ) : ℝ) := by norm_num
    rw [hcast]; norm_num at h ⊢; exact h
  have h16 : ((1 : ℝ) / 16) ^ ((7 : ℝ) / 20) ≤ (378930 : ℝ) / 1000000 := by
    have h := rpow_le_div_of_pow_le (p := 7) (q := 20) (num := 1) (den := 16)
      (w := 378930) (S := 1000000) (by decide) (by decide) (by decide) (by norm_num)
    simpa using h
  have hden : (621070 : ℝ) / 1000000 ≤ 1 - ((1 : ℝ) / 16) ^ ((7 : ℝ) / 20) := by linarith
  calc ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ ((7 : ℝ) / 20) / (1 - ((1 : ℝ) / 16) ^ ((7 : ℝ) / 20))
      ≤ ((6628 : ℝ) / 1000000) / ((621070 : ℝ) / 1000000) :=
        div_le_div₀ (by norm_num) hnum (by norm_num) hden
    _ ≤ (10672 : ℝ) / 1000000 := by norm_num

lemma cert25_tail_le :
    ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ ((2 : ℝ) / 5) / (1 - ((1 : ℝ) / 16) ^ ((2 : ℝ) / 5)) ≤
      (4831 : ℝ) / 1000000 := by
  have hnum : ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ ((2 : ℝ) / 5) ≤ (3237 : ℝ) / 1000000 := by
    have h := rpow_le_div_of_pow_le (p := 2) (q := 5) (num := 5) (den := 2 ^ 23)
      (w := 3237) (S := 1000000) (by decide) (by positivity) (by decide) (by norm_num)
    have hcast : ((2 : ℝ) ^ (23 : ℕ)) = ((2 ^ 23 : ℕ) : ℝ) := by norm_num
    rw [hcast]; norm_num at h ⊢; exact h
  have h16 : ((1 : ℝ) / 16) ^ ((2 : ℝ) / 5) ≤ (329877 : ℝ) / 1000000 := by
    have h := rpow_le_div_of_pow_le (p := 2) (q := 5) (num := 1) (den := 16)
      (w := 329877) (S := 1000000) (by decide) (by decide) (by decide) (by norm_num)
    simpa using h
  have hden : (670123 : ℝ) / 1000000 ≤ 1 - ((1 : ℝ) / 16) ^ ((2 : ℝ) / 5) := by linarith
  calc ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ ((2 : ℝ) / 5) / (1 - ((1 : ℝ) / 16) ^ ((2 : ℝ) / 5))
      ≤ ((3237 : ℝ) / 1000000) / ((670123 : ℝ) / 1000000) :=
        div_le_div₀ (by norm_num) hnum (by norm_num) hden
    _ ≤ (4831 : ℝ) / 1000000 := by norm_num

/-- Exact `20`-lift mod-`25` verification for `α = 7/20`, `C = 209` (`max_ratio ≤ 0.99007`). -/
theorem cert720_lift_ineq (u25 : ℕ) (h25 : u25 < 25) (h5 : u25 % 5 ≠ 0) :
    1000 * 1000000 + 209 * (certChildSum5 certLam720 certW720 u25 + 10672 * 1000) ≤
      209 * (certLam720 (u25 % 5) * 1000000) := by
  interval_cases u25 <;> first | exact (h5 (by decide)).elim | decide

/-- Exact `20`-lift mod-`25` verification for `α = 2/5`, `C = 29` (`max_ratio ≤ 0.91887`). -/
theorem cert25_lift_ineq (u25 : ℕ) (h25 : u25 < 25) (h5 : u25 % 5 ≠ 0) :
    1000 * 1000000 + 29 * (certChildSum5 certLam25 certW25 u25 + 4831 * 1000) ≤
      29 * (certLam25 (u25 % 5) * 1000000) := by
  interval_cases u25 <;> first | exact (h5 (by decide)).elim | decide

end PostTaoBridge.OddCIncTreeSlopeSeparationCert

/- APAF Bioinformatics | OddCIncTreeSlopeSeparationCert.lean | Approved | 2026-12-28 -/
