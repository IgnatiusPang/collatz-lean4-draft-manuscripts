/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeCore

/-!
# Odd-`c` `3 ∤ b` Entry-Atom Fix & Unconditional `2/5`-Power Backward Tree (`PT #308` Base)

Zero-`PT #298`, zero-legacy-hub foundations extending `PT #307`:

1. **Sharpness fix for `PT #307`'s `OddCEntryAtom`:**
   When `3 ∤ c`, every `syrOddStepC c` output is coprime to `3`, so any Syracuse bottom
   with `3 ∣ b` has basin cardinality strictly `1` for all `N ≥ b` (refuting the
   unconstrained `OddCEntryAtom`). Passing forward by one Syracuse step guarantees
   `b % 3 ≠ 0` with zero loss of generality.
2. **Refined entry-atom interfaces:**
   `OddCEntryAtomCoprime3` (`α = 1`, `b % 3 ≠ 0`) and `OddCEntryAtomPow c α K_pos C_scale`
   (`b % 3 ≠ 0`, `c ≤ b`, arbitrary real exponent `α`).
3. **Exact `c`-independent `6`-state mod-`9` / `18`-lift mod-`27` certificate (`α = 2/5`):**
   `lam = {1: 1000, 2: 527, 4: 696, 5: 758, 7: 567, 8: 429}`, `J = 8`, `a ∈ [2, 17]`,
   exact `10^6`-scaled floor weights `certWNum` (kernel-verified via `decide`/`norm_num`,
   minimum lift ratio `59835737 / 58000000 ≥ 1`).
4. **Unconditional strictly-above-bottom backward-tree theorem:**
   `aboveMin_tree_card_ge_two_fifths` and
   `odd_c_entry_atom_pow_two_fifths_unconditional : OddCEntryAtomPow c (2/5) 600 1`
   for every odd `c ≥ 1` with `3 ∤ c`.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCAboveMinBackwardTreeBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeCore

/-! ## 1. Sharpness of `3 ∣ b` Bottoms & Refined Entry-Atom Interfaces -/

/-- Every output of `syrOddStepC c` on `x ≥ 1` is coprime to `3` whenever `3 ∤ c`. -/
theorem syrOddStepC_not_dvd_three {c x : ℕ} (hc3 : c % 3 ≠ 0) (hx : 1 ≤ x) :
    syrOddStepC c x % 3 ≠ 0 := by
  intro hdiv
  have hmul : 2 ^ v2 (3 * x + c) * syrOddStepC c x = 3 * x + c := two_pow_v2_mul_syrOddStepC hx
  have h3s : 3 ∣ syrOddStepC c x := Nat.dvd_of_mod_eq_zero hdiv
  have h3sum : 3 ∣ 3 * x + c := hmul ▸ dvd_mul_of_dvd_right h3s _
  have h3c : 3 ∣ c := (Nat.dvd_add_right (dvd_mul_right 3 x)).mp h3sum
  exact hc3 (Nat.mod_eq_zero_of_dvd h3c)

/-- Applying `exists_future_bottom_of_odd` after one Syracuse step yields a `3 ∤ b` bottom. -/
theorem exists_future_bottom_coprime3_of_odd {c x : ℕ} (hc3 : c % 3 ≠ 0)
    (_hx_odd : x % 2 = 1) (hx : 1 ≤ x) :
    ∃ b, IsSyrBottomC c b ∧ b % 3 ≠ 0 ∧ SyrReachesAsMinC c b (syrOddStepC c x) := by
  let x₁ := syrOddStepC c x
  have hx₁_odd : x₁ % 2 = 1 := syrOddStepC_odd hx
  have hx₁_pos : 1 ≤ x₁ := syrOddStepC_pos hx
  obtain ⟨b, _, hb_bot, hb_min⟩ := exists_future_bottom_of_odd hx₁_odd hx₁_pos
  obtain ⟨j₀, hj₀⟩ := hb_min.1
  have hb3 : b % 3 ≠ 0 := by
    cases j₀ with
    | zero =>
      dsimp only [Function.iterate_zero, id] at hj₀
      rw [← hj₀]
      exact syrOddStepC_not_dvd_three hc3 hx
    | succ j' =>
      rw [Function.iterate_succ_apply'] at hj₀
      rw [← hj₀]
      exact syrOddStepC_not_dvd_three hc3 (syrOddStepC_iterate_pos hx₁_pos j')
  exact ⟨b, hb_bot, hb3, hb_min⟩

/-- When `3 ∤ c`, any bottom `b` divisible by `3` has basin cardinality strictly `1`. -/
theorem odd_c_div3_bottom_basin_card_eq_one {c b N : ℕ} (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : 3 ∣ b) (hN : b ≤ N) :
    ((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card = 1 := by
  have heq : (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y) = {b} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hy1, _⟩, _, ⟨⟨j, hj⟩, _⟩⟩
      cases j with
      | zero => simpa using hj
      | succ j' =>
        rw [Function.iterate_succ_apply'] at hj
        have hnot3 := syrOddStepC_not_dvd_three hc3 (syrOddStepC_iterate_pos (c := c) hy1 j')
        rw [hj] at hnot3
        exact (hnot3 (Nat.mod_eq_zero_of_dvd hb3)).elim
    · rintro rfl
      exact ⟨⟨hb_bot.2.1, by omega⟩, hb_bot.1, ⟨⟨0, rfl⟩, hb_bot.2.2⟩⟩
  rw [heq, Finset.card_singleton]

/-- Sharpness refutation of `PT #307`'s unconstrained `OddCEntryAtom` whenever a `3 ∣ b` bottom exists. -/
theorem not_odd_c_entry_atom_of_div3_bottom {c K_pos C_scale b : ℕ} (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : 3 ∣ b) :
    ¬ OddCEntryAtom c K_pos C_scale := by
  intro hatom
  let N := max (C_scale * b) (K_pos * b + 1)
  have hb_le_N : b ≤ N := by
    have hK1 : 1 ≤ K_pos := hatom.k_pos
    have : b ≤ K_pos * b := Nat.le_mul_of_pos_left b hK1
    exact le_trans (by omega : b ≤ K_pos * b + 1) (le_max_right _ _)
  have hlb := hatom.density_lb b hb_bot N (le_max_left _ _)
  rw [odd_c_div3_bottom_basin_card_eq_one hc3 hb_bot hb3 hb_le_N, mul_one] at hlb
  have hgt : K_pos * b < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  omega

/-- Linear-cost entry-atom interface restricted to `3 ∤ b` Syracuse bottoms. -/
structure OddCEntryAtomCoprime3 (c K_pos C_scale : ℕ) : Prop where
  k_pos : 1 ≤ K_pos
  density_lb : ∀ b : ℕ, IsSyrBottomC c b → b % 3 ≠ 0 → ∀ N : ℕ, C_scale * b ≤ N →
    N ≤ K_pos * b *
      ((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card

/-- Power-law `α`-exponent entry-atom interface on `3 ∤ b`, `c ≤ b` Syracuse bottoms. -/
structure OddCEntryAtomPow (c : ℕ) (α : ℝ) (K_pos C_scale : ℕ) : Prop where
  k_pos : 1 ≤ K_pos
  density_lb : ∀ b : ℕ, IsSyrBottomC c b → b % 3 ≠ 0 → c ≤ b → ∀ N : ℕ, C_scale * b ≤ N →
    (N : ℝ) ^ α ≤ (K_pos : ℝ) * (b : ℝ) ^ α *
      (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ)

/-! ## 2. Exact `6`-State Mod-`9` / `18`-Lift Mod-`27` Certificate (`α = 2/5`) -/

/-- Exact `6`-state eigenfunction weights on `s ∈ {1, 2, 4, 5, 7, 8}` (`mod 9`). -/
def certLam : ℕ → ℕ
  | 1 => 1000
  | 2 => 527
  | 4 => 696
  | 5 => 758
  | 7 => 567
  | 8 => 429
  | _ => 0

/-- Exact `10^6`-scaled integer floor lower bounds for `(3 / 2^a)^(2/5)` (`a ∈ [2, 17]`). -/
def certWNum : ℕ → ℕ
  | 2 => 891301
  | 3 => 675480
  | 4 => 511918
  | 5 => 387961
  | 6 => 294019
  | 7 => 222825
  | 8 => 168870
  | 9 => 127979
  | 10 => 96990
  | 11 => 73504
  | 12 => 55706
  | 13 => 42217
  | 14 => 31994
  | 15 => 24247
  | 16 => 18376
  | 17 => 13926
  | _ => 0

/-- Valid backward exponent list `[2, ..., 17]` (`J = 8`, `a_max = 17`). -/
def certExpList : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

/-- Exact predicate selecting valid `3 ∤ y` child exponents `a` for lift `u27 mod 27`. -/
def certValidExp (u27 a : ℕ) : Bool :=
  decide ((2 ^ a * u27 - 1) % 3 = 0 ∧ ((2 ^ a * u27 - 1) / 3) % 3 ≠ 0)

/-- Exact child-weight sum across `a ∈ certExpList` for lift `u27 mod 27`. -/
def certChildSumList (u27 : ℕ) : ℕ :=
  (certExpList.filter (certValidExp u27)).foldl
    (fun acc a => acc + certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9)) 0

lemma certLam_bounds {s : ℕ} (hs : s % 3 ≠ 0) (hlt : s < 9) :
    429 ≤ certLam s ∧ certLam s ≤ 1000 := by
  interval_cases s <;> simp_all [certLam]

/-- Exact kernel check: `(certWNum a)^5 * 2^(2*a) ≤ 9 * 10^30` for all `a ∈ [2, 17]`. -/
lemma certWNum_pow5_le (a : ℕ) (ha2 : 2 ≤ a) (ha17 : a ≤ 17) :
    certWNum a ^ 5 * 2 ^ (2 * a) ≤ 9 * 10 ^ 30 := by
  interval_cases a <;> decide

/-- Soundness over `ℝ`: `certWNum a / 10^6 ≤ (3 / 2^a)^(2/5)` for all `a ∈ [2, 17]`. -/
theorem certWNum_rpow_le (a : ℕ) (ha2 : 2 ≤ a) (ha17 : a ≤ 17) :
    (certWNum a : ℝ) / 1000000 ≤ ((3 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) := by
  have hint := certWNum_pow5_le a ha2 ha17
  have hreal : ((certWNum a : ℝ) / 1000000) ^ (5 : ℕ) ≤ ((3 : ℝ) / (2 : ℝ) ^ a) ^ (2 : ℕ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
    rw [div_pow, div_pow, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000 ^ 5)
      (by positivity : (0 : ℝ) < ((2 : ℝ) ^ a) ^ 2)]
    have hcast : (certWNum a : ℝ) ^ 5 * (2 : ℝ) ^ (2 * a) ≤ 9 * 10 ^ 30 := by exact_mod_cast hint
    have hpow2 : ((2 : ℝ) ^ a) ^ 2 = (2 : ℝ) ^ (2 * a) := by rw [← pow_mul, mul_comm]
    rw [hpow2]
    linarith [show (3 : ℝ) ^ 2 * (1000000 : ℝ) ^ 5 = 9 * 10 ^ 30 by norm_num]
  have hroot := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hl : (((certWNum a : ℝ) / 1000000) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = (certWNum a : ℝ) / 1000000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr : (((3 : ℝ) / (2 : ℝ) ^ a) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) = ((3 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hl, hr] at hroot

/-- Exact `18`-lift mod-`27` verification (`min_ratio = 59835737 / 58000000 ≥ 1`). -/
theorem cert_lift_ineq (u27 : ℕ) (h27 : u27 < 27) (h3 : u27 % 3 ≠ 0) :
    certLam (u27 % 9) * 1000000 ≤ certChildSumList u27 := by
  interval_cases u27 <;> first | exact (h3 (by decide)).elim | decide

lemma cert_lift_min_ratio_witness :
    certChildSumList 13 = 718028844 ∧ certLam (13 % 9) * 1000000 = 696000000 := by
  decide

/-! ## 3. Modular Lift Inversion & Child Arithmetic (Uniform in Odd `c` with `3 ∤ c`) -/

private lemma exists_inv_mod27 {c : ℕ} (hc3 : c % 3 ≠ 0) :
    ∃ inv : ℕ, inv < 27 ∧ (inv * c) % 27 = 1 := by
  have hmod_ne : (c % 27) % 3 ≠ 0 := by omega
  have hlt : c % 27 < 27 := Nat.mod_lt c (by decide)
  have hinv_small : ∀ r : ℕ, r < 27 → r % 3 ≠ 0 → ∃ inv < 27, (inv * r) % 27 = 1 := by
    decide
  obtain ⟨inv, hinv_lt, hinv_eq⟩ := hinv_small (c % 27) hlt hmod_ne
  refine ⟨inv, hinv_lt, ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod] at hinv_eq
  rw [Nat.mul_mod]
  exact hinv_eq

/-- Normalised mod-`27` state `u27 < 27` such that `(u27 * c) % 27 = u % 27`. -/
lemma exists_norm_lift27 {c u : ℕ} (hc3 : c % 3 ≠ 0) (hu3 : u % 3 ≠ 0) :
    ∃ u27 : ℕ, u27 < 27 ∧ u27 % 3 ≠ 0 ∧ (u27 * c) % 27 = u % 27 := by
  obtain ⟨inv, _, hinv⟩ := exists_inv_mod27 hc3
  let u27 := (u * inv) % 27
  have h1 : (u27 * c) % 27 = u % 27 := by
    dsimp only [u27]
    calc (u * inv % 27 * c) % 27 = (u * inv * c) % 27 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (u * (inv * c)) % 27 := by rw [mul_assoc]
      _ = (u * ((inv * c) % 27)) % 27 := by rw [Nat.mul_mod_mod]
      _ = u % 27 := by rw [hinv, mul_one]
  refine ⟨u27, Nat.mod_lt _ (by decide), ?_, h1⟩
  intro hdiv
  have h3 : (u27 * c) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) c)
  have hmod3 : (u27 * c) % 3 = u % 3 := by
    have := congrArg (· % 3) h1
    simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)] using this
  exact hu3 (hmod3 ▸ h3)

/-- Canonical mod-`9` state `s < 9` with `(s * c) % 9 = u % 9` (for `3 ∤ c`). -/
noncomputable def normStateC (c u : ℕ) : ℕ :=
  if h : ∃ s < 9, (s * c) % 9 = u % 9 then Classical.choose h else 0

lemma normStateC_spec {c u : ℕ} (hc3 : c % 3 ≠ 0) (hu3 : u % 3 ≠ 0) :
    normStateC c u < 9 ∧ normStateC c u % 3 ≠ 0 ∧ (normStateC c u * c) % 9 = u % 9 := by
  obtain ⟨u27, _, _, hu27⟩ := exists_norm_lift27 hc3 hu3
  have hex : ∃ s < 9, (s * c) % 9 = u % 9 := by
    refine ⟨u27 % 9, Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have := congrArg (· % 9) hu27
    simpa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] using this
  have hspec := Classical.choose_spec hex
  have heq : normStateC c u = Classical.choose hex := by
    unfold normStateC; exact dite_eq_left hex
  rw [heq]
  refine ⟨hspec.1, ?_, hspec.2⟩
  intro hdiv
  have h3 : (Classical.choose hex * c) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) c)
  have hmod3 : (Classical.choose hex * c) % 3 = u % 3 := by
    have := congrArg (· % 3) hspec.2
    simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using this
  exact hu3 (hmod3 ▸ h3)

lemma normStateC_eq_of_mul_mod9 {c u s : ℕ} (hc3 : c % 3 ≠ 0) (hu3 : u % 3 ≠ 0)
    (hs : s < 9) (hmod : (s * c) % 9 = u % 9) : normStateC c u = s := by
  have ⟨hlt, _, hsp⟩ := normStateC_spec hc3 hu3
  have hdiff : ((normStateC c u : ℤ) - (s : ℤ)) * (c : ℤ) % 9 = 0 := by
    have h1 : (normStateC c u * c : ℕ) % 9 = (s * c : ℕ) % 9 := hsp.trans hmod.symm
    have h1z : ((normStateC c u : ℤ) * (c : ℤ)) % 9 = ((s : ℤ) * (c : ℤ)) % 9 := by exact_mod_cast h1
    rw [sub_mul, Int.sub_emod, h1z, sub_self, Int.zero_emod]
  have hdvd : (9 : ℤ) ∣ ((normStateC c u : ℤ) - (s : ℤ)) * (c : ℤ) :=
    Int.dvd_of_emod_eq_zero hdiff
  have hcop : IsCoprime (9 : ℤ) (c : ℤ) := by
    have h3 : Nat.Coprime 3 c := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd =>
      hc3 (Nat.mod_eq_zero_of_dvd hd)
    have h9 : Nat.Coprime 9 c := by simpa using h3.pow_left 2
    exact_mod_cast h9
  have hd9 : (9 : ℤ) ∣ ((normStateC c u : ℤ) - (s : ℤ)) := hcop.dvd_of_dvd_mul_right hdvd
  omega

/-- Single exact backward-child step `(2^a * u - c) / 3` properties for `u > c`, `a ≥ 2`. -/
lemma backward_child_props {c u u27 a : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hcu : c < u)
    (hu27_eq : (u27 * c) % 27 = u % 27) (ha2 : 2 ≤ a)
    (hvalid : certValidExp u27 a = true) :
    let y := (2 ^ a * u - c) / 3
    u < y ∧ 3 * y ≤ 2 ^ a * u ∧ 3 * y + c = 2 ^ a * u ∧ y % 2 = 1 ∧ y % 3 ≠ 0 ∧
      syrOddStepC c y = u ∧ normStateC c y = ((2 ^ a * u27 - 1) / 3) % 9 := by
  have hv : (2 ^ a * u27 - 1) % 3 = 0 ∧ ((2 ^ a * u27 - 1) / 3) % 3 ≠ 0 := by
    simpa [certValidExp] using hvalid
  have hu27_pos : 1 ≤ u27 := by
    by_contra h0
    have hz : u27 = 0 := by omega
    rw [hz, zero_mul, Nat.zero_mod] at hu27_eq
    have : u % 3 = 0 := by
      have := congrArg (· % 3) hu27_eq
      simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)] using this.symm
    exact hu3 this
  have h2a_ge4 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
  have hcong_diff : (2 ^ a * u - c) % 27 = ((2 ^ a * u27 - 1) * c) % 27 := by
    have hmul : (2 ^ a * u) % 27 = (2 ^ a * u27 * c) % 27 := by
      calc (2 ^ a * u) % 27 = (2 ^ a * (u % 27)) % 27 := by rw [Nat.mul_mod_mod]
        _ = (2 ^ a * ((u27 * c) % 27)) % 27 := by rw [← hu27_eq]
        _ = (2 ^ a * u27 * c) % 27 := by rw [Nat.mul_mod_mod, mul_assoc]
    have hle1 : c ≤ 2 ^ a * u := by nlinarith
    have hle2 : 1 ≤ 2 ^ a * u27 := by nlinarith
    have hm_z : ((2 ^ a * u : ℕ) : ℤ) % 27 = ((2 ^ a * u27 * c : ℕ) : ℤ) % 27 := by
      exact_mod_cast hmul
    have hz : ((2 ^ a * u - c : ℕ) : ℤ) % 27 = (((2 ^ a * u27 - 1) * c : ℕ) : ℤ) % 27 := by
      have hL : ((2 ^ a * u - c : ℕ) : ℤ) = ((2 ^ a * u : ℕ) : ℤ) - (c : ℤ) := Nat.cast_sub hle1
      have hR : (((2 ^ a * u27 - 1) * c : ℕ) : ℤ) = ((2 ^ a * u27 * c : ℕ) : ℤ) - (c : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle2, Nat.cast_one, sub_mul, one_mul]; push_cast; rfl
      rw [hL, hR, Int.sub_emod, hm_z, ← Int.sub_emod]
    exact_mod_cast hz
  set q := (2 ^ a * u27 - 1) / 3
  have hq_mul : 3 * q = 2 ^ a * u27 - 1 := by omega
  have h3dvd : 3 ∣ 2 ^ a * u - c := by
    have hm3 : (2 ^ a * u - c) % 3 = ((2 ^ a * u27 - 1) * c) % 3 := by
      have := congrArg (· % 3) hcong_diff
      simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)] using this
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [hm3, ← hq_mul, mul_assoc]
    exact Nat.mul_mod_right 3 _
  set y := (2 ^ a * u - c) / 3
  have h3y : 3 * y = 2 ^ a * u - c := Nat.mul_div_cancel' h3dvd
  have h3y_add : 3 * y + c = 2 ^ a * u := by
    have : c ≤ 2 ^ a * u := by nlinarith
    omega
  have hu_lt_y : u < y := by nlinarith
  have h3y_le : 3 * y ≤ 2 ^ a * u := by omega
  have hy_odd : y % 2 = 1 := by
    have h2a_even : (2 ^ a) % 2 = 0 := by
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd this
    have hprod_even : (2 ^ a * u) % 2 = 0 := by rw [Nat.mul_mod, h2a_even, zero_mul, Nat.zero_mod]
    omega
  have hy_mod9 : (q % 9 * c) % 9 = y % 9 := by
    have h3eq : (3 * y) % 27 = (3 * (q * c)) % 27 := by
      rw [h3y, hcong_diff, ← hq_mul, mul_assoc]
    have hdiv3 : 3 * y ≡ 3 * (q * c) [MOD 27] := h3eq
    have h9 : y % 9 = (q * c) % 9 := by
      have h1 : (3 * y) % 27 = (3 * (q * c)) % 27 := h3eq
      have h1z : ((3 * y : ℕ) : ℤ) % 27 = ((3 * (q * c) : ℕ) : ℤ) % 27 := by exact_mod_cast h1
      have hd27 : (27 : ℤ) ∣ 3 * ((y : ℤ) - (q * c : ℕ)) := by
        refine Int.dvd_of_emod_eq_zero ?_
        have : 3 * ((y : ℤ) - (q * c : ℕ)) = ((3 * y : ℕ) : ℤ) - ((3 * (q * c) : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, Int.sub_emod, h1z, sub_self, Int.zero_emod]
      have hd9 : (9 : ℤ) ∣ (y : ℤ) - (q * c : ℕ) := by
        obtain ⟨k, hk⟩ := hd27
        exact ⟨k, by omega⟩
      have hmodz : (y : ℤ) % 9 = ((q * c : ℕ) : ℤ) % 9 := by
        obtain ⟨k, hk⟩ := hd9
        omega
      exact_mod_cast hmodz
    calc (q % 9 * c) % 9 = (q * c) % 9 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = y % 9 := h9.symm
  have hy3 : y % 3 ≠ 0 := by
    intro hdiv
    have hqc3 : (q * c) % 3 = 0 := by
      have := congrArg (· % 3) hy_mod9
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at this
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), ← Nat.mul_mod] at this
      omega
    have h3qc : 3 ∣ q * c := Nat.dvd_of_mod_eq_zero hqc3
    rcases Nat.prime_three.dvd_mul.mp h3qc with h3q | h3c
    · exact hv.2 (Nat.mod_eq_zero_of_dvd h3q)
    · exact hc3 (Nat.mod_eq_zero_of_dvd h3c)
  have hsyr : syrOddStepC c y = u := by
    have hv_zero : v2 u = 0 := by
      by_contra hne
      have h2u : 2 ∣ u := dvd_trans (dvd_pow_self 2 hne) (two_pow_v2_dvd (by omega))
      omega
    have hv_eq : ∀ k, v2 (2 ^ k * u) = k := fun k => by
      induction k with
      | zero => simpa using hv_zero
      | succ k ih =>
        rw [pow_succ', mul_assoc, v2_two_mul (Nat.mul_pos (Nat.two_pow_pos k) (by omega)), ih]
        omega
    unfold syrOddStepC
    simp only [show y ≠ 0 by omega, ↓reduceIte, h3y_add, hv_eq a,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
  have hns : normStateC c y = q % 9 :=
    normStateC_eq_of_mul_mod9 hc3 hy3 (Nat.mod_lt _ (by decide)) hy_mod9
  exact ⟨hu_lt_y, h3y_le, h3y_add, hy_odd, hy3, hsyr, hns⟩

/-! ## 4. Strictly-Above-Bottom Backward Tree & Unconditional `α = 2/5` Entry Atom -/

/-- `y` reaches `u` under `syrOddStepC c` while remaining strictly above `u` at every prior step. -/
def ReachesStrictlyAboveC (c u y : ℕ) : Prop :=
  ∃ j : ℕ, Nat.iterate (syrOddStepC c) j y = u ∧ ∀ i < j, u < Nat.iterate (syrOddStepC c) i y

/-- Finite set of odd `y ∈ [1, N]` in the strictly-above-`u` backward tree of `u`. -/
noncomputable def strictAboveTreeC (c u N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ ReachesStrictlyAboveC c u y)

lemma mem_strictAboveTreeC {c u N y : ℕ} :
    y ∈ strictAboveTreeC c u N ↔
      y ∈ Finset.Ico 1 (N + 1) ∧ y % 2 = 1 ∧ ReachesStrictlyAboveC c u y := by
  simp [strictAboveTreeC]

lemma reachesStrictlyAboveC_self (c u : ℕ) : ReachesStrictlyAboveC c u u :=
  ⟨0, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

lemma reachesStrictlyAboveC_imp_reachesAsMinC {c b y : ℕ}
    (hb_bot : IsSyrBottomC c b) (hr : ReachesStrictlyAboveC c b y) :
    SyrReachesAsMinC c b y := by
  obtain ⟨j, hj, hgt⟩ := hr
  refine ⟨⟨j, hj⟩, fun i => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hgt i hij).le
  · exact hj.symm.le
  · have h := hb_bot.2.2 (i - j)
    have hstep : Nat.iterate (syrOddStepC c) (i - j) b = Nat.iterate (syrOddStepC c) i y := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji.le]
    exact hstep ▸ h

lemma strictAboveTreeC_subset_basin {c b N : ℕ} (hb_bot : IsSyrBottomC c b) :
    strictAboveTreeC c b N ⊆
      (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y) := by
  intro y hy
  simp only [strictAboveTreeC, Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.1, reachesStrictlyAboveC_imp_reachesAsMinC hb_bot hy.2.2⟩

lemma reachesStrictlyAboveC_step_up {c u y z : ℕ}
    (hstep : syrOddStepC c y = u) (huy : u < y) (hr : ReachesStrictlyAboveC c y z) :
    ReachesStrictlyAboveC c u z := by
  obtain ⟨j, hj, hgt⟩ := hr
  refine ⟨j + 1, ?_, fun i hi => ?_⟩
  · rw [Function.iterate_succ_apply', hj, hstep]
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact lt_trans huy (hgt i hlt)
    · rwa [hj]

lemma reachesStrictlyAboveC_children_disjoint {c u y₁ y₂ z : ℕ}
    (h1 : syrOddStepC c y₁ = u) (h2 : syrOddStepC c y₂ = u)
    (huy₁ : u < y₁) (huy₂ : u < y₂)
    (hr1 : ReachesStrictlyAboveC c y₁ z) (hr2 : ReachesStrictlyAboveC c y₂ z) : y₁ = y₂ := by
  obtain ⟨j₁, hj₁, hgt₁⟩ := hr1
  obtain ⟨j₂, hj₂, hgt₂⟩ := hr2
  have heq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hlt' := hgt₂ j₁ hlt
      rw [hj₁] at hlt'
      have hs1 : Nat.iterate (syrOddStepC c) (j₁ + 1) z = u := by
        rw [Function.iterate_succ_apply', hj₁, h1]
      have hne : j₁ + 1 ≤ j₂ := hlt
      rcases eq_or_lt_of_le hne with he | hlt2
      · rw [he] at hs1; rw [hs1] at hj₂; omega
      · have := hgt₂ (j₁ + 1) hlt2
        rw [hs1] at this; omega
    · rfl
    · have hs2 : Nat.iterate (syrOddStepC c) (j₂ + 1) z = u := by
        rw [Function.iterate_succ_apply', hj₂, h2]
      have hne : j₂ + 1 ≤ j₁ := hgt
      rcases eq_or_lt_of_le hne with he | hlt2
      · rw [he] at hs2; rw [hs2] at hj₁; omega
      · have := hgt₁ (j₂ + 1) hlt2
        rw [hs2] at this; omega
  rw [← hj₁, heq, hj₂]

private lemma foldl_add_eq_sum (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc a => acc + f a) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, add_assoc]

private lemma certChildSumList_eq_finset_sum (u27 : ℕ) :
    certChildSumList u27 =
      ∑ a ∈ (certExpList.toFinset.filter (fun a => certValidExp u27 a = true)),
        certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) := by
  unfold certChildSumList
  rw [foldl_add_eq_sum, zero_add]
  have hnd : (certExpList.filter (certValidExp u27)).Nodup := by
    refine List.Nodup.filter _ ?_
    decide
  rw [← List.sum_toFinset _ hnd, List.toFinset_filter]

private lemma two_pow_17_div_3_rpow_le_128 :
    ((2 : ℝ) ^ (17 : ℕ) / 3) ^ ((2 : ℝ) / 5) ≤ 128 := by
  have hsq : ((2 : ℝ) ^ (17 : ℕ) / 3) ^ (2 : ℕ) ≤ (128 : ℝ) ^ (5 : ℕ) := by norm_num
  have hroot := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hl : (((2 : ℝ) ^ (17 : ℕ) / 3) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) =
      ((2 : ℝ) ^ (17 : ℕ) / 3) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr : ((128 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 128 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128)]; norm_num
  rwa [hl, hr] at hroot

private lemma five_rpow_two_fifths_le_two : (5 : ℝ) ^ ((2 : ℝ) / 5) ≤ 2 := by
  have hsq : (5 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have hroot := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hl : ((5 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) = (5 : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hr : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rwa [hl, hr] at hroot

/-- Strong-induction strictly-above-bottom backward-tree lower bound for every odd `u > c`, `3 ∤ u`. -/
theorem aboveMin_strict_tree_card_lb {c u N : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hcu : c < u) (hN : u ≤ N) :
    ((certLam (normStateC c u) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤
      ((strictAboveTreeC c u N).card : ℝ) := by
  suffices hmain : ∀ d u : ℕ, u % 2 = 1 → u % 3 ≠ 0 → c < u → u ≤ N → N - u = d →
      ((certLam (normStateC c u) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤
        ((strictAboveTreeC c u N).card : ℝ) from
    hmain (N - u) u hu_odd hu3 hcu hN rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u hu_odd hu3 hcu huN hd
    have hns := normStateC_spec hc3 hu3
    have hlam_bd := certLam_bounds hns.2.1 hns.1
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    by_cases hbase : 3 * N < 2 ^ 17 * u
    · have hmem : u ∈ strictAboveTreeC c u N :=
        mem_strictAboveTreeC.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu_odd, reachesStrictlyAboveC_self c u⟩
      have hcard1 : (1 : ℝ) ≤ ((strictAboveTreeC c u N).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨u, hmem⟩
      have hratio_le : (N : ℝ) / (u : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) / 3 := by
        rw [div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 3)]
        have : (3 * N : ℝ) ≤ (2 ^ 17 * u : ℝ) := by exact_mod_cast hbase.le
        linarith
      have hpow_le : ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤ 128 :=
        (Real.rpow_le_rpow (div_nonneg hN_pos.le hu_pos.le) hratio_le
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)).trans two_pow_17_div_3_rpow_le_128
      have hlam_le : (certLam (normStateC c u) : ℝ) ≤ 1000 := by exact_mod_cast hlam_bd.2
      have hprod_le : ((certLam (normStateC c u) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤ 1 := by
        have h1 : (certLam (normStateC c u) : ℝ) / (1000 * 128) ≤ 1 / 128 := by linarith
        calc ((certLam (normStateC c u) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)
            ≤ (1 / 128) * 128 := mul_le_mul h1 hpow_le
                (Real.rpow_nonneg (div_nonneg hN_pos.le hu_pos.le) _) (by norm_num)
          _ = 1 := by norm_num
      linarith
    · have hbig : 2 ^ 17 * u ≤ 3 * N := by omega
      obtain ⟨u27, hu27_lt, hu27_3, hu27_eq⟩ := exists_norm_lift27 hc3 hu3
      have hu27_mod9 : normStateC c u = u27 % 9 := by
        refine normStateC_eq_of_mul_mod9 hc3 hu3 (Nat.mod_lt _ (by decide)) ?_
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have := congrArg (· % 9) hu27_eq
        simpa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] using this
      let A := certExpList.toFinset.filter (fun a => certValidExp u27 a = true)
      let child : ℕ → ℕ := fun a => (2 ^ a * u - c) / 3
      let sub : ℕ → Finset ℕ := fun a => strictAboveTreeC c (child a) N
      have hA_bd : ∀ a ∈ A, 2 ≤ a ∧ a ≤ 17 := by
        intro a ha
        have hmem : a ∈ certExpList := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
        simp only [certExpList, List.mem_cons, List.not_mem_nil, or_false] at hmem
        omega
      have hdisj : (A : Set ℕ).PairwiseDisjoint sub := by
        intro a₁ ha₁ a₂ ha₂ hne
        have hp₁ := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq (hA_bd a₁ ha₁).1
          (Finset.mem_filter.mp ha₁).2
        have hp₂ := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq (hA_bd a₂ ha₂).1
          (Finset.mem_filter.mp ha₂).2
        refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
        have hr₁ := (mem_strictAboveTreeC.mp hz₁).2.2
        have hr₂ := (mem_strictAboveTreeC.mp hz₂).2.2
        have hy_eq : child a₁ = child a₂ :=
          reachesStrictlyAboveC_children_disjoint hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1 hp₁.1 hp₂.1 hr₁ hr₂
        have h2eq : 2 ^ a₁ * u = 2 ^ a₂ * u := by
          dsimp only [child] at hy_eq
          exact hp₁.2.2.1.symm.trans (by rw [hy_eq]; exact hp₂.2.2.1)
        exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2)
          (Nat.eq_of_mul_eq_mul_right (by omega) h2eq))
      have hsub_all : A.biUnion sub ⊆ strictAboveTreeC c u N :=
        Finset.biUnion_subset.mpr fun a ha z haz => by
          have hp := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq (hA_bd a ha).1
            (Finset.mem_filter.mp ha).2
          have hz' := mem_strictAboveTreeC.mp haz
          exact mem_strictAboveTreeC.mpr
            ⟨hz'.1, hz'.2.1, reachesStrictlyAboveC_step_up hp.2.2.2.2.2.1 hp.1 hz'.2.2⟩
      have hcard_ge : ∑ a ∈ A, ((sub a).card : ℝ) ≤ ((strictAboveTreeC c u N).card : ℝ) := by
        have hdisj' : (A : Set ℕ).PairwiseDisjoint sub := hdisj
        have hsub' : A.biUnion sub ⊆ strictAboveTreeC c u N := hsub_all
        have hc : ∑ a ∈ A, (sub a).card ≤ (strictAboveTreeC c u N).card := by
          calc ∑ a ∈ A, (sub a).card = (A.biUnion sub).card := (Finset.card_biUnion hdisj').symm
            _ ≤ (strictAboveTreeC c u N).card := Finset.card_le_card hsub'
        exact_mod_cast hc
      have hchild_sum : ∀ a ∈ A,
          ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) /
            (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤ ((sub a).card : ℝ) := by
        intro a ha
        have ⟨ha2, ha17⟩ := hA_bd a ha
        have hv := (Finset.mem_filter.mp ha).2
        have hp := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq ha2 hv
        have hy_le_N : child a ≤ N := by
          have hpow_le : 2 ^ a ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) ha17
          have : 3 * child a ≤ 3 * N :=
            calc 3 * child a ≤ 2 ^ a * u := hp.2.1
              _ ≤ 2 ^ 17 * u := Nat.mul_le_mul_right u hpow_le
              _ ≤ 3 * N := hbig
          omega
        have hu_lt_y : u < child a := hp.1
        have hih := ih (N - child a) (by omega) (child a) hp.2.2.2.1 hp.2.2.2.2.1 (by omega) hy_le_N rfl
        have hy_pos : (0 : ℝ) < (child a : ℝ) := by exact_mod_cast (show 0 < child a by omega)
        have hratio_ge : (3 : ℝ) / (2 : ℝ) ^ a * ((N : ℝ) / (u : ℝ)) ≤ (N : ℝ) / (child a : ℝ) := by
          have h3y_r : (3 : ℝ) * (child a : ℝ) ≤ (2 : ℝ) ^ a * (u : ℝ) := by exact_mod_cast hp.2.1
          have hden : (0 : ℝ) < (2 : ℝ) ^ a * (u : ℝ) := by positivity
          rw [div_mul_div_comm, div_le_div_iff₀ hden hy_pos]
          have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
          calc 3 * (N : ℝ) * (child a : ℝ) = (N : ℝ) * (3 * (child a : ℝ)) := by ring
            _ ≤ (N : ℝ) * ((2 : ℝ) ^ a * (u : ℝ)) := mul_le_mul_of_nonneg_left h3y_r hN_nn
        have hpow_ge : ((3 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤
            ((N : ℝ) / (child a : ℝ)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.mul_rpow (by positivity) (div_nonneg hN_pos.le hu_pos.le)]
          exact Real.rpow_le_rpow (mul_nonneg (by positivity) (div_nonneg hN_pos.le hu_pos.le))
            hratio_ge (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)
        have hw := certWNum_rpow_le a ha2 ha17
        have hlam_nn : (0 : ℝ) ≤ (certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128) := by
          positivity
        have hNu_nn : (0 : ℝ) ≤ ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) :=
          Real.rpow_nonneg (div_nonneg hN_pos.le hu_pos.le) _
        rw [hp.2.2.2.2.2.2] at hih
        calc ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) /
                (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)
            = ((certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128)) *
                (((certWNum a : ℝ) / 1000000) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)) := by
              push_cast; ring
          _ ≤ ((certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128)) *
                (((3 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hNu_nn) hlam_nn
          _ ≤ ((certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128)) *
                ((N : ℝ) / (child a : ℝ)) ^ ((2 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left hpow_ge hlam_nn
          _ ≤ ((sub a).card : ℝ) := hih
      have hcert := cert_lift_ineq u27 hu27_lt hu27_3
      rw [certChildSumList_eq_finset_sum] at hcert
      have hcert_r : (certLam (u27 % 9) : ℝ) * 1000000 ≤
          ∑ a ∈ A, ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) := by
        exact_mod_cast hcert
      rw [hu27_mod9]
      calc ((certLam (u27 % 9) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)
          = ((certLam (u27 % 9) : ℝ) * 1000000) / (1000000 * (1000 * 128)) *
              ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) := by ring
        _ ≤ (∑ a ∈ A, ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ)) /
              (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hcert_r (by norm_num)) (by positivity)
        _ = ∑ a ∈ A, ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) /
              (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) := by
            rw [Finset.sum_div, Finset.sum_mul]
        _ ≤ ∑ a ∈ A, ((sub a).card : ℝ) := Finset.sum_le_sum hchild_sum
        _ ≤ ((strictAboveTreeC c u N).card : ℝ) := hcard_ge

/-- **Unconditional `2/5`-power strictly-above-bottom backward-tree theorem (`K_inc = 600`):**
    for all odd `c ≥ 1` with `3 ∤ c`, all bottoms `b ≥ c` with `3 ∤ b`, and all `N ≥ b`. -/
theorem aboveMin_tree_card_ge_two_fifths {c b N : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : b % 3 ≠ 0) (hcb : c ≤ b) (hN : b ≤ N) :
    (N : ℝ) ^ ((2 : ℝ) / 5) ≤
      600 * (b : ℝ) ^ ((2 : ℝ) / 5) *
        (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) := by
  let basin := (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_bot.2.1
  have hgoal_equiv : ((N : ℝ) / (b : ℝ)) ^ ((2 : ℝ) / 5) ≤ 600 * (basin.card : ℝ) →
      (N : ℝ) ^ ((2 : ℝ) / 5) ≤ 600 * (b : ℝ) ^ ((2 : ℝ) / 5) * (basin.card : ℝ) := by
    intro h
    rw [Real.div_rpow (by positivity) hb_pos.le, div_le_iff₀ (by positivity)] at h
    linarith
  apply hgoal_equiv
  rcases lt_or_eq_of_le hcb with hlt | rfl
  · have hlb := aboveMin_strict_tree_card_lb hc_odd hc3 hb_bot.1 hb3 hlt hN
    have hns := normStateC_spec hc3 hb3
    have hlam_ge : (429 : ℝ) ≤ (certLam (normStateC c b) : ℝ) := by
      exact_mod_cast (certLam_bounds hns.2.1 hns.1).1
    have hcard_le : ((strictAboveTreeC c b N).card : ℝ) ≤ (basin.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (strictAboveTreeC_subset_basin hb_bot)
    have hfac : (1 : ℝ) / 600 ≤ (certLam (normStateC c b) : ℝ) / (1000 * 128) := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (b : ℝ)) ((2 : ℝ) / 5))
    linarith
  · -- Root edge case `b = c`: step once via `y₀ = 5 * c` (`3 * (5c) + c = 2^4 * c`).
    by_cases hN5 : N < 5 * c
    · have hmem : c ∈ basin :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb_bot.2.1, by omega⟩, hb_bot.1, ⟨⟨0, rfl⟩, hb_bot.2.2⟩⟩
      have hcard1 : (1 : ℝ) ≤ (basin.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨c, hmem⟩
      have hratio : (N : ℝ) / (c : ℝ) ≤ 5 := by
        rw [div_le_iff₀ hb_pos]; exact_mod_cast hN5.le
      have hpow := (Real.rpow_le_rpow (by positivity) hratio (by norm_num)).trans five_rpow_two_fifths_le_two
      linarith
    · have h5leN : 5 * c ≤ N := by omega
      have h5odd : (5 * c) % 2 = 1 := by omega
      have h53 : (5 * c) % 3 ≠ 0 := by omega
      have hstep5 : syrOddStepC c (5 * c) = c := by
        have hv_zero : v2 c = 0 := by
          by_contra hne
          have h2c : 2 ∣ c := dvd_trans (dvd_pow_self 2 hne) (two_pow_v2_dvd (by have := hb_bot.2.1; omega))
          omega
        have hv4 : v2 (16 * c) = 4 := by
          have : 16 * c = 2 * (2 * (2 * (2 * c))) := by ring
          rw [this, v2_two_mul (by have := hb_bot.2.1; omega),
            v2_two_mul (by have := hb_bot.2.1; omega),
            v2_two_mul (by have := hb_bot.2.1; omega),
            v2_two_mul (by have := hb_bot.2.1; omega), hv_zero]
        unfold syrOddStepC
        have hcpos : 1 ≤ c := hb_bot.2.1
        simp only [show 5 * c ≠ 0 by omega, ↓reduceIte,
          show 3 * (5 * c) + c = 16 * c by ring, hv4]
        omega
      have hlb := aboveMin_strict_tree_card_lb hc_odd hc3 h5odd h53 (by have := hb_bot.2.1; omega) h5leN
      have hns := normStateC_spec hc3 h53
      have hlam_ge : (429 : ℝ) ≤ (certLam (normStateC c (5 * c)) : ℝ) := by
        exact_mod_cast (certLam_bounds hns.2.1 hns.1).1
      have hsub : strictAboveTreeC c (5 * c) N ⊆ basin := fun z hz => by
        have hz' := mem_strictAboveTreeC.mp hz
        have hr := reachesStrictlyAboveC_step_up hstep5 (by have := hb_bot.2.1; omega) hz'.2.2
        exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.1, reachesStrictlyAboveC_imp_reachesAsMinC hb_bot hr⟩
      have hcard_le : ((strictAboveTreeC c (5 * c) N).card : ℝ) ≤ (basin.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hratio_split : (N : ℝ) / (c : ℝ) = 5 * ((N : ℝ) / ((5 * c : ℕ) : ℝ)) := by
        push_cast; field_simp
      have hpow_split : ((N : ℝ) / (c : ℝ)) ^ ((2 : ℝ) / 5) ≤
          2 * ((N : ℝ) / ((5 * c : ℕ) : ℝ)) ^ ((2 : ℝ) / 5) := by
        rw [hratio_split, Real.mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right five_rpow_two_fifths_le_two (by positivity)
      have hfac : (2 : ℝ) / 600 ≤ (certLam (normStateC c (5 * c)) : ℝ) / (1000 * 128) := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
      have hmul := mul_le_mul_of_nonneg_right hfac
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / ((5 * c : ℕ) : ℝ)) ((2 : ℝ) / 5))
      linarith

/-- Zero-hypothesis unconditional `OddCEntryAtomPow c (2/5) 600 1` for every odd `c ≥ 1`, `3 ∤ c`. -/
theorem odd_c_entry_atom_pow_two_fifths_unconditional {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    OddCEntryAtomPow c ((2 : ℝ) / 5) 600 1 :=
  ⟨by decide, fun _ hb_bot hb3 hcb _ hN =>
    aboveMin_tree_card_ge_two_fifths hc_odd hc3 hb_bot hb3 hcb (by simpa using hN)⟩

end PostTaoBridge.OddCAboveMinBackwardTreeBase

/- APAF Bioinformatics | OddCAboveMinBackwardTreeBase.lean | Approved | 2026-12-28 -/
