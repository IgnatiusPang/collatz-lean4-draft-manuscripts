/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin
import PostTaoBridge.ConditionalCycleFiniteness
import CollatzAnalytic.TwoLogPadeBeukersSharp

/-!
# Dirichlet `κ ≥ 1` Barrier, `p`-Adic Elimination, Multi-Prime CRT Sieve, & Cramér Open-Glide Probes

Implements Module 5 (Declarations 22–27):
22. **`dirichlet_box_forbids_sublinear_two_log_kappa`:**
    Dirichlet pigeonhole barrier proving NO `HasTwoLogMeasure κ C` can hold with `0 < κ < 1`.
23. **`orbit_return_divisibility_eliminates_padic_valuation`:**
    Direct `ℕ` Böhm–Sontacchi orbit-return elimination needing zero archimedean or `p`-adic
    approximation once the shortcut itinerary closes.
24. **`convergent_denom_65_485_prime_obstruction`:**
    Exact prime factorisation `2^65 - 3^41 = 19 * 29 * 17021 * 44835377399` (with kernel Lucas
    primality proof for `44835377399`) and `929 ∣ (2^485 - 3^306)` with strictly composite cofactor.
25. **`multi_prime_crt_sieve_implies_cycle_exclusion`:**
    Short-interval multi-prime CRT uniqueness & divisibility exclusion across `[1, X]`.
26. **`cramer_record_glide_witness_and_delta_gt_one_barrier`:**
    Explicit open-glide witness `x₀ = 35655 ∈ [2^15, 2^16)` staying `≥ x₀` for all `t ≤ 128` and
    converging to `1` at `t = 204`, paired with the sharp `δ ≤ 1` dyadic-shell survival barrier.
27. **`power_saving_horner_equidistribution_implies_stopping_tail`:**
    Power-saving `L²` collision energy `collisionEnergy p ≤ (1 + 3^(-η * N)) / 3^N` on
    `ZMod (3^N)` bridging to `condEntropy3` flattening, `HasNatDensityOne`, and finite minimal periods.
-/

namespace PostTaoBridge.DirichletOrbitMultiPrimeProbe

open scoped Classical BigOperators
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness

/-! ## 1. Dirichlet Sublinear Barrier & Direct Orbit-Return Elimination -/

/-- **Theorem 22 (`dirichlet_box_forbids_sublinear_two_log_kappa`):**
By Dirichlet's pigeonhole principle on `{j * (log 2 / log 3)}`, no sublinear two-log
irrationality measure `HasTwoLogMeasure κ C_κ` (`0 < κ < 1`) can exist. -/
theorem dirichlet_box_forbids_sublinear_two_log_kappa (κ C_κ : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) : ¬ HasTwoLogMeasure κ C_κ := by
  intro ⟨_, hC_pos, hmeas⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let θ : ℝ := Real.log 2 / Real.log 3
  have hθ_pos : 0 < θ := div_pos hlog2_pos hlog3_pos
  have hθ_lt_one : θ < 1 := by
    rw [div_lt_one hlog3_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hdiff_pos : 0 < 1 - κ := sub_pos.mpr hκ1
  have htend : Filter.Tendsto (fun Q : ℕ => (Q : ℝ) ^ (1 - κ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨Q₁, hQ₁⟩ := htend (C_κ * Real.log 3 + 1)
  let Q : ℕ := max Q₁ 2
  have hQ_ge2 : 2 ≤ Q := le_max_right _ _
  have hQ_geQ1 : Q₁ ≤ Q := le_max_left _ _
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hQ_ge2
  let bucket : Fin (Q + 1) → Fin Q := fun j =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((j.1 : ℝ) * θ)), by
      have hf0 : 0 ≤ Int.fract ((j.1 : ℝ) * θ) := Int.fract_nonneg _
      have hf1 : Int.fract ((j.1 : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul_lt : (Q : ℝ) * Int.fract ((j.1 : ℝ) * θ) < (Q : ℝ) := by
        nlinarith
      exact Nat.floor_lt (mul_nonneg hQ_posR.le hf0) |>.mpr hmul_lt⟩
  have hlt_card : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by
    simp
  obtain ⟨i₁, i₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hlt_card
  wlog hlt_i : i₁.1 < i₂.1 generalizing i₁ i₂
  · have hlt_rev : i₂.1 < i₁.1 := by
      have : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
      omega
    exact this i₂ i₁ hne.symm hbeq.symm hlt_rev
  let S : ℕ := i₂.1 - i₁.1
  have hS_pos : 1 ≤ S := by omega
  have hS_le_Q : S ≤ Q := by omega
  let k : ℕ := (bucket i₁).1
  have hk1 : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i₁.1 : ℝ) * θ) ∧
      (Q : ℝ) * Int.fract ((i₁.1 : ℝ) * θ) < (k : ℝ) + 1 := by
    have hf0 : 0 ≤ Int.fract ((i₁.1 : ℝ) * θ) := Int.fract_nonneg _
    exact ⟨Nat.floor_le (mul_nonneg hQ_posR.le hf0), Nat.lt_floor_add_one _⟩
  have hk2 : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ) ∧
      (Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ) < (k : ℝ) + 1 := by
    have hk_eq : k = Nat.floor ((Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ)) := by
      exact congrArg Fin.val hbeq
    rw [hk_eq]
    have hf0 : 0 ≤ Int.fract ((i₂.1 : ℝ) * θ) := Int.fract_nonneg _
    exact ⟨Nat.floor_le (mul_nonneg hQ_posR.le hf0), Nat.lt_floor_add_one _⟩
  have hdiff_fract : |Int.fract ((i₂.1 : ℝ) * θ) - Int.fract ((i₁.1 : ℝ) * θ)| < 1 / (Q : ℝ) := by
    rw [abs_lt]
    have hmul_lt : |(Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ) - (Q : ℝ) * Int.fract ((i₁.1 : ℝ) * θ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hk1.1, hk1.2, hk2.1, hk2.2]
    rw [abs_lt] at hmul_lt
    constructor
    · rw [neg_lt, lt_div_iff₀ hQ_posR]; linarith [hmul_lt.1]
    · rw [lt_div_iff₀ hQ_posR]; linarith [hmul_lt.2]
  let n₁ : ℤ := Int.floor ((i₁.1 : ℝ) * θ)
  let n₂ : ℤ := Int.floor ((i₂.1 : ℝ) * θ)
  have hn_le : n₁ ≤ n₂ := by
    refine Int.floor_mono ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt_i.le) hθ_pos.le
  have hSθ_eq : (S : ℝ) * θ - ((n₂ - n₁ : ℤ) : ℝ) =
      Int.fract ((i₂.1 : ℝ) * θ) - Int.fract ((i₁.1 : ℝ) * θ) := by
    have hS_R : (S : ℝ) = (i₂.1 : ℝ) - (i₁.1 : ℝ) := by exact_mod_cast Nat.cast_sub hlt_i.le
    have hf1 := Int.self_sub_floor ((i₁.1 : ℝ) * θ)
    have hf2 := Int.self_sub_floor ((i₂.1 : ℝ) * θ)
    change Int.fract ((i₁.1 : ℝ) * θ) = (i₁.1 : ℝ) * θ - (n₁ : ℝ) at hf1
    change Int.fract ((i₂.1 : ℝ) * θ) = (i₂.1 : ℝ) * θ - (n₂ : ℝ) at hf2
    push_cast
    rw [hS_R, hf1, hf2]
    ring
  let A : ℕ := (n₂ - n₁).toNat
  have hA_Z : (A : ℤ) = n₂ - n₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hn_le)
  have hA_R : (A : ℝ) = ((n₂ - n₁ : ℤ) : ℝ) := by exact_mod_cast hA_Z
  have hSA_abs : |(S : ℝ) * θ - (A : ℝ)| < 1 / (Q : ℝ) := by
    rw [hA_R, hSθ_eq]
    exact hdiff_fract
  have hA_le_S : A ≤ S := by
    have hlt_S1 : (A : ℝ) < (S : ℝ) + 1 := by
      have h1 : (A : ℝ) < (S : ℝ) * θ + 1 / (Q : ℝ) := by linarith [(abs_lt.mp hSA_abs).1]
      have h2 : (S : ℝ) * θ ≤ (S : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hθ_lt_one.le
      have h3 : 1 / (Q : ℝ) < 1 := by rw [div_lt_one hQ_posR]; exact_mod_cast hQ_ge2
      linarith
    have hltN : A < S + 1 := by exact_mod_cast hlt_S1
    omega
  have hlin_lt : |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| < Real.log 3 / (Q : ℝ) := by
    have heq : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 =
        Real.log 3 * ((S : ℝ) * θ - (A : ℝ)) := by
      dsimp [θ]; field_simp
    rw [heq, abs_mul, abs_of_pos hlog3_pos]
    calc Real.log 3 * |(S : ℝ) * θ - (A : ℝ)|
        < Real.log 3 * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left hSA_abs hlog3_pos
      _ = Real.log 3 / (Q : ℝ) := by ring
  have hmeas_SA := hmeas S A hS_pos hA_le_S
  have hS_le_QR : (S : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hS_le_Q
  have hSk_le : (S : ℝ) ^ κ ≤ (Q : ℝ) ^ κ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hS_le_QR hκ0.le
  have hprod_lt : |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * (C_κ * (S : ℝ) ^ κ) <
      (Real.log 3 / (Q : ℝ)) * (C_κ * (Q : ℝ) ^ κ) := by
    have hm1 := mul_lt_mul_of_pos_right hlin_lt
      (mul_pos hC_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < S)) κ))
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSk_le hC_pos.le)
      (div_nonneg hlog3_pos.le hQ_posR.le)
    exact lt_of_lt_of_le hm1 hm2
  have hrhs_eq : (Real.log 3 / (Q : ℝ)) * (C_κ * (Q : ℝ) ^ κ) =
      (C_κ * Real.log 3) / (Q : ℝ) ^ (1 - κ) := by
    have hqpow : (Q : ℝ) ^ (1 : ℝ) / (Q : ℝ) ^ κ = (Q : ℝ) ^ (1 - κ) :=
      (Real.rpow_sub hQ_posR 1 κ).symm
    rw [← hqpow, Real.rpow_one]
    field_simp
  have hQ_gt : C_κ * Real.log 3 < (Q : ℝ) ^ (1 - κ) := by
    have := hQ₁ Q hQ_geQ1
    linarith
  have hrhs_lt1 : (C_κ * Real.log 3) / (Q : ℝ) ^ (1 - κ) < 1 := by
    rw [div_lt_one (Real.rpow_pos_of_pos hQ_posR _)]
    exact hQ_gt
  linarith

/-- **Theorem 23 (`orbit_return_divisibility_eliminates_padic_valuation`):**
Once an orbit itinerary returns (`Nat.iterate collatzShortcut S x₀ = x₀`), direct `ℕ` Böhm–Sontacchi
divisibility `(2^S - 3^m) ∣ bohmShortNum w` determines `x₀` exactly in `ℕ` without any archimedean
or `p`-adic valuation truncation. -/
theorem orbit_return_divisibility_eliminates_padic_valuation (S x₀ : ℕ) (hS : 1 ≤ S) (_hx₀ : 1 ≤ x₀)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀)
    (hlt : 3 ^ wordOnes (shortcutItinerary S x₀) < 2 ^ S) :
    (2 ^ S - 3 ^ wordOnes (shortcutItinerary S x₀)) ∣ bohmShortNum (shortcutItinerary S x₀) ∧
      x₀ = bohmShortNum (shortcutItinerary S x₀) /
        (2 ^ S - 3 ^ wordOnes (shortcutItinerary S x₀)) := by
  let w := shortcutItinerary S x₀
  have hlen : w.length = S := shortcutItinerary_length S x₀
  have hS_w : 1 ≤ w.length := by omega
  have hlt_w : 3 ^ wordOnes w < 2 ^ w.length := by simpa [hlen] using hlt
  have hbs := (shortcut_bohm_sontacchi_iff_collatz_cycle w x₀ hS_w hlt_w).mp
    ⟨by simp [w, hlen], by simpa [w, hlen] using hper⟩
  have hD_pos : 0 < 2 ^ S - 3 ^ wordOnes w := Nat.sub_pos_of_lt hlt
  have hmul : x₀ * (2 ^ S - 3 ^ wordOnes w) = bohmShortNum w := by simpa [hlen] using hbs.2
  refine ⟨by simpa [hlen] using hbs.1, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ hD_pos]

/-! ## 2. `2^65 - 3^41` Lucas Primality & `2^485 - 3^306` Composite Cofactor CRT -/

private def modStep1 (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (b, e, acc) := s
  let acc' := if e % 2 = 0 then acc else (acc * b) % m
  ((b * b) % m, e / 2, acc')

private def modStep5 (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let s1 := modStep1 m s
  let s2 := modStep1 m s1
  let s3 := modStep1 m s2
  let s4 := modStep1 m s3
  modStep1 m s4

private def modStep25 (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let t1 := modStep5 m s
  let t2 := modStep5 m t1
  let t3 := modStep5 m t2
  let t4 := modStep5 m t3
  modStep5 m t4

private def powModLoop (chunks m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  match chunks with
  | 0 => s.2.2 % m
  | k + 1 =>
    if s.2.1 = 0 then s.2.2 % m
    else powModLoop k m (modStep25 m s)

/-- 25-bit-chunked modular exponentiation `b^e % m` for fast kernel `decide`. -/
def powModChunk (chunks b e m : ℕ) : ℕ :=
  powModLoop chunks m (b, e, 1 % m)

private def invVal (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ := (s.2.2 * s.1 ^ s.2.1) % m

private lemma modStep1_inv (m : ℕ) (s : ℕ × ℕ × ℕ) : invVal m (modStep1 m s) = invVal m s := by
  rcases s with ⟨b, e, acc⟩
  unfold invVal modStep1
  dsimp only
  by_cases he : e % 2 = 0
  · simp only [he, ↓reduceIte]
    have h1 : ((b * b) % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
      (Nat.mod_modEq (b * b) m).pow (e / 2)
    have h2 : (b * b) ^ (e / 2) = b ^ e := by
      rw [← pow_two, ← pow_mul, show 2 * (e / 2) = e by omega]
    simpa only [Nat.ModEq, h2] using Nat.ModEq.mul_left acc h1
  · simp only [he, ↓reduceIte]
    have h0 : ((acc * b) % m) ≡ acc * b [MOD m] := Nat.mod_modEq (acc * b) m
    have h1 : ((b * b) % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
      (Nat.mod_modEq (b * b) m).pow (e / 2)
    have h2 : (acc * b) * (b * b) ^ (e / 2) = acc * b ^ e := by
      rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    simpa only [Nat.ModEq, h2] using Nat.ModEq.mul h0 h1

private lemma modStep5_inv (m : ℕ) (s : ℕ × ℕ × ℕ) : invVal m (modStep5 m s) = invVal m s := by
  simp only [modStep5, modStep1_inv]

private lemma modStep25_inv (m : ℕ) (s : ℕ × ℕ × ℕ) : invVal m (modStep25 m s) = invVal m s := by
  simp only [modStep25, modStep5_inv]

private lemma modStep1_snd_fst (m : ℕ) (s : ℕ × ℕ × ℕ) : (modStep1 m s).2.1 = s.2.1 / 2 := rfl

private lemma modStep5_snd_fst (m : ℕ) (s : ℕ × ℕ × ℕ) : (modStep5 m s).2.1 = s.2.1 / 32 := by
  simp only [modStep5, modStep1_snd_fst, Nat.div_div_eq_div_mul]

private lemma modStep25_snd_fst (m : ℕ) (s : ℕ × ℕ × ℕ) :
    (modStep25 m s).2.1 = s.2.1 / 33554432 := by
  simp only [modStep25, modStep5_snd_fst, Nat.div_div_eq_div_mul]

private lemma modStep25_exp_lt {j : ℕ} (m : ℕ) (s : ℕ × ℕ × ℕ) (hs : s.2.1 < 2 ^ (j + 25)) :
    (modStep25 m s).2.1 < 2 ^ j := by
  rw [modStep25_snd_fst]
  rw [pow_add, show (2 : ℕ) ^ 25 = 33554432 by decide] at hs
  exact Nat.div_lt_of_lt_mul (by linarith)

private lemma powModLoop_eq (chunks m : ℕ) (s : ℕ × ℕ × ℕ) (hs : s.2.1 < 2 ^ (25 * chunks)) :
    powModLoop chunks m s = invVal m s := by
  induction chunks generalizing s with
  | zero =>
    have hs0 : s.2.1 = 0 := by simp at hs; omega
    simp [powModLoop, invVal, hs0]
  | succ k ih =>
    unfold powModLoop
    by_cases hs0 : s.2.1 = 0
    · simp [invVal, hs0]
    · simp only [hs0, ↓reduceIte]
      have hlt : (modStep25 m s).2.1 < 2 ^ (25 * k) :=
        modStep25_exp_lt m s (by simpa [Nat.mul_succ] using hs)
      rw [ih (modStep25 m s) hlt, modStep25_inv]

private lemma powModChunk_eq (chunks b e m : ℕ) (he : e < 2 ^ (25 * chunks)) :
    powModChunk chunks b e m = b ^ e % m := by
  rw [powModChunk, powModLoop_eq chunks m (b, e, 1 % m) he, invVal]
  dsimp only
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul]

private lemma nat_prime_of_lucas (chunks p a : ℕ) (hp2 : 2 ≤ p) (hpf : p - 1 < 2 ^ (25 * chunks))
    (ha_top : powModChunk chunks a (p - 1) p = 1)
    (qs : List ℕ)
    (_hqs_prime : ∀ q ∈ qs, Nat.Prime q ∧ q ∣ p - 1)
    (hqs_cover : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ qs)
    (ha_sub : ∀ q ∈ qs, powModChunk chunks a ((p - 1) / q) p ≠ 1) :
    Nat.Prime p := by
  have hp_gt1 : 1 < p := by omega
  have ha_pow_eq : a ^ (p - 1) % p = 1 := by rwa [← powModChunk_eq chunks a (p - 1) p hpf]
  have hcop : Nat.Coprime a p := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hgd : Nat.gcd a p ∣ a ^ (p - 1) :=
      dvd_trans (Nat.gcd_dvd_left a p) (dvd_pow_self a (by omega))
    have hgp : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    have hmod : Nat.gcd a p ∣ a ^ (p - 1) % p := (Nat.dvd_mod_iff hgp).mpr hgd
    rw [ha_pow_eq] at hmod
    exact Nat.eq_one_of_dvd_one hmod
  have : NeZero p := ⟨by omega⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_top : u ^ (p - 1) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    dsimp only [u]
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
    have heq : a ^ (p - 1) = p * (a ^ (p - 1) / p) + 1 := by
      have hdm := Nat.div_add_mod (a ^ (p - 1)) p
      rw [ha_pow_eq] at hdm
      exact hdm.symm
    rw [heq]
    push_cast
    simp
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_top
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 0 ∨ m = 1 := by omega
      rcases hm1 with rfl | rfl <;> omega
    let q := m.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_dvd_p1 : q ∣ p - 1 := dvd_trans hq_dvd_m ⟨orderOf u, by rw [hm, mul_comm]⟩
    have hq_mem := hqs_cover q hq_prime hq_dvd_p1
    have hord_dvd_quot : orderOf u ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hq_dvd_m
      have hr_eq : p - 1 = q * (orderOf u * r) := by rw [hm, hr]; ring
      rw [hr_eq, Nat.mul_div_cancel_left _ hq_prime.pos]
      exact ⟨r, rfl⟩
    have hu_sub : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot
    have ha_sub_1 : a ^ ((p - 1) / q) % p = 1 := by
      have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = (1 : ZMod p) := by
        have hv := congrArg Units.val hu_sub
        simpa [u] using hv
      have hdiff : ((a ^ ((p - 1) / q) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [← ZMod.natCast_mod] at hcast
        exact hcast
      have hltp : a ^ ((p - 1) / q) % p < p := Nat.mod_lt _ (by omega)
      have heq_val : ZMod.val (((a ^ ((p - 1) / q) % p : ℕ) : ZMod p)) = ZMod.val (1 : ZMod p) :=
        congrArg ZMod.val hdiff
      have : Fact (1 < p) := ⟨hp_gt1⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltp, ZMod.val_one] at heq_val
      exact heq_val
    have hqf : (p - 1) / q < 2 ^ (25 * chunks) := lt_of_le_of_lt (Nat.div_le_self _ _) hpf
    exact (ha_sub q hq_mem) (by rwa [powModChunk_eq chunks a ((p - 1) / q) p hqf])
  have hord_dvd_tot : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, hord_eq] at hord_dvd_tot
  have htot_ge : p - 1 ≤ Nat.totient p := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hord_dvd_tot
  by_contra hnotp
  let d := p.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun heq => by
    rw [← heq] at hnotp
    exact hnotp hd_prime)
  have hd_ne0 : d ≠ 0 := hd_prime.ne_zero
  have hcop_sub : (Finset.range p).filter (Nat.Coprime p) ⊆ (Finset.range p \ {0, d}) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hx.1, ?_⟩
    rintro (rfl | rfl)
    · have h0 := Nat.coprime_zero_right p |>.mp hx.2
      omega
    · have hg : d ∣ Nat.gcd p d := Nat.dvd_gcd hd_dvd dvd_rfl
      rw [hx.2.gcd_eq_one] at hg
      exact hd_prime.ne_one (Nat.eq_one_of_dvd_one hg)
  have hcard_le : Nat.totient p ≤ ((Finset.range p) \ {0, d}).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hcop_sub
  have hsub_card : ((Finset.range p) \ {0, d}).card = p - 2 := by
    have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hdmem : d ∈ Finset.range p := Finset.mem_range.mpr hd_lt
    have hsub2 : ({0, d} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, Finset.card_range,
      Finset.card_pair hd_ne0.symm]
  omega

private theorem powMod_44835377399_top : powModChunk 2 7 44835377398 44835377399 = 1 := by decide
private theorem powMod_44835377399_2 : powModChunk 2 7 22417688699 44835377399 ≠ 1 := by decide
private theorem powMod_44835377399_7 : powModChunk 2 7 6405053914 44835377399 ≠ 1 := by decide
private theorem powMod_44835377399_953 : powModChunk 2 7 47046566 44835377399 ≠ 1 := by decide
private theorem powMod_44835377399_68581 : powModChunk 2 7 653758 44835377399 ≠ 1 := by decide

private theorem prime_44835377399 : Nat.Prime 44835377399 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h953 : Nat.Prime 953 := by norm_num
  have h68581 : Nat.Prime 68581 := by norm_num
  have hfac : 44835377399 - 1 = 2 * 7 ^ 3 * 953 * 68581 := by decide
  refine nat_prime_of_lucas 2 44835377399 7 (by decide) (by decide) powMod_44835377399_top
    [2, 7, 953, 68581] ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> refine ⟨by assumption, by decide⟩
  · intro q hqp hqd
    rw [hfac] at hqd
    rcases hqp.dvd_mul.mp hqd with h1 | h68581d
    · rcases hqp.dvd_mul.mp h1 with h27 | h953d
      · rcases hqp.dvd_mul.mp h27 with h2d | h7d
        · rw [(Nat.dvd_prime h2).mp h2d |>.resolve_left hqp.ne_one]; simp
        · have h7p := hqp.dvd_of_dvd_pow h7d
          rw [(Nat.dvd_prime h7).mp h7p |>.resolve_left hqp.ne_one]; simp
      · rw [(Nat.dvd_prime h953).mp h953d |>.resolve_left hqp.ne_one]; simp
    · rw [(Nat.dvd_prime h68581).mp h68581d |>.resolve_left hqp.ne_one]; simp
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact powMod_44835377399_2
    · exact powMod_44835377399_7
    · exact powMod_44835377399_953
    · exact powMod_44835377399_68581

private lemma not_prime_of_fermat_witness (p a : ℕ) (hp : 2 < p) (ha_pos : 0 < a) (hap : a < p)
    (hw : a ^ (p - 1) % p ≠ 1) : ¬ Nat.Prime p := by
  intro hprime
  have hne : (a : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    have := Nat.le_of_dvd ha_pos hdvd
    omega
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hmod : a ^ (p - 1) % p = 1 := by
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = (1 : ZMod p) := by
      simpa [Nat.cast_pow] using hflt
    rw [← ZMod.natCast_mod] at hcast
    have heq := congrArg ZMod.val hcast
    have : NeZero p := ⟨by omega⟩
    have : Fact (1 < p) := ⟨by omega⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one] at heq
    exact heq
  exact hw hmod

private def verifyPowChain (m b prodAcc eRest : ℕ) (steps : List (ℕ × ℕ × ℕ)) : Bool :=
  match steps with
  | [] => (eRest == 0) && (prodAcc % m != 1)
  | (d, bNext, v) :: rest =>
    (d < 16777216) &&
    (eRest % 16777216 == d) &&
    (powModChunk 1 b 16777216 m == bNext) &&
    (powModChunk 1 b d m == v) &&
    verifyPowChain m bNext ((prodAcc * v) % m) (eRest / 16777216) rest

private lemma verifyPowChain_sound (steps : List (ℕ × ℕ × ℕ)) (m b prodAcc eRest : ℕ)
    (h : verifyPowChain m b prodAcc eRest steps = true) :
    (prodAcc * b ^ eRest) % m ≠ 1 := by
  induction steps generalizing b prodAcc eRest with
  | nil =>
    simp only [verifyPowChain, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    simpa [h.1] using h.2
  | cons hd rest ih =>
    rcases hd with ⟨d, bNext, v⟩
    simp only [verifyPowChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hd_lt, he_mod⟩, hb_next⟩, hv⟩, hrest⟩
    have hih := ih bNext ((prodAcc * v) % m) (eRest / 16777216) hrest
    have h16_lt : 16777216 < 2 ^ (25 * 1) := by decide
    have hd25 : d < 2 ^ (25 * 1) := lt_trans hd_lt h16_lt
    have hb_eq : b ^ 16777216 % m = bNext := by
      rw [← powModChunk_eq 1 b 16777216 m h16_lt, hb_next]
    have hv_eq : b ^ d % m = v := by
      rw [← powModChunk_eq 1 b d m hd25, hv]
    have heq : (prodAcc * v) % m * bNext ^ (eRest / 16777216) % m = (prodAcc * b ^ eRest) % m := by
      have h0 : (prodAcc * v) % m ≡ prodAcc * b ^ d [MOD m] :=
        (Nat.mod_modEq _ m).trans
          (Nat.ModEq.mul_left prodAcc (show v ≡ b ^ d [MOD m] from by rw [Nat.ModEq, ← hv_eq, Nat.mod_mod]))
      have h1 : bNext ^ (eRest / 16777216) ≡ (b ^ 16777216) ^ (eRest / 16777216) [MOD m] :=
        Nat.ModEq.pow (eRest / 16777216)
          (show bNext ≡ b ^ 16777216 [MOD m] from by rw [Nat.ModEq, ← hb_eq, Nat.mod_mod])
      have h2 : (prodAcc * b ^ d) * (b ^ 16777216) ^ (eRest / 16777216) = prodAcc * b ^ eRest := by
        rw [← pow_mul, mul_assoc, ← pow_add, add_comm, ← he_mod, Nat.div_add_mod]
      exact (Nat.ModEq.mul h0 h1).trans (by rw [Nat.ModEq, h2])
    rwa [← heq]

private def cof485Val : ℕ :=
  109865851884634345031687181742668939077617281386529213976280022476745640296741665198541453750812492012764950149703202845300796072155985083607

private def cof485Steps : List (ℕ × ℕ × ℕ) :=
  [ (6421718, 108125814786854902453384368857142448746722717181119420501454535086508636567072884878662930886307245718918698659522548013844340475650488547693, 24994798993138206134960535322166522943581830105980439991362777276386887124075996387943015091951885435473220145028634168967598281045419126348),
    (8717786, 67432526167533496953644982132580512056308472594243174515375050728193681343648519519023657569147334375046692182920361262457047980905544947233, 37411318197433232137992525526668336231540585949557726650089487434808522380369188866377231667161512864128988183643180710196973815195802424190),
    (15663011, 39888397304014882809949624948255034070352759505052826276548919918755764215894270304785948282227385871528490119042302469951977555905928356897, 52382790025153455546802101775822535303791404997443794664352772412120953702464867783725140197023793613276721712707982600265092451875411073654),
    (16023803, 109694637352695990130505852559433914126760467205935904535134440739401223846606708301786860404170670794614889176076749475496108650899977177449, 91102311065761132841287447279319853068906400403108057268282842148765772422169115414464722634223693746160701452621847345680679516069388658691),
    (1971389, 1837251543637295895918297757135722188217943919497959634659179850358384744275393820040015940946093798840785150521925288438631363326493475246, 89803182771204206488565549852822535197223710187118449010652723818406005939605526055496314451272279866371081897922166386500071672458822927414),
    (2522638, 54967775973954482262012019853735179555088163995016726352645960569270328553185620290265149072419292828990157238679653501211542208055085128678, 103759671939626531701109182357543305299703297164019029900668543239909989354148858482932591141546291940980811203208778780713325037897517171997),
    (5702515, 7688289988553953990491550622649582780997315078585575919050914005013423416103425384759959210094965863166562595924698954635067814759990609427, 82179091366978878074259668503773628018664109841048303158085485184969284250732106205683175586038748273769663816836738181550337439720667620822),
    (4118815, 58701536054936971204286808121737256878398398951864957363942170081198346239049327039286859383057982743305415483418911763618640585141248055785, 71420699999004277646411472074925874499800413512894235322340775260363462185519839234503490177434209091547835497983750788628031205419636759260),
    (9768190, 100943011348364169850213952447300792595948399213500142998791360012348850813233066776949189709642845208439624829135352570500137460196359002592, 184026080341865294061614660879396258558123598441774562535548080353038959969069119770518160293872969741341113205870630262695684919062913321),
    (11050748, 22802610885141751545741738249418146053107162841871908251824925574854601950165310541352347649577531907191330976712636140525199140505915132122, 33587672599765381555952759261869161665881287281713767623915328785908455283021637428100602303274488272391487086499119214671601664177917975904),
    (1500884, 54330421664425689869791191626406167123839380935417257033108622247626987031751379672590090679148926957487819120453701532269717173017286313955, 26958236913840314769404518750340877510926862747613173295778903007214447234390048144644827250840665189629643781416167041998078626333790532698),
    (4113791, 92583305703238819135142578926872761041885993433387530889990933797809309028755768383546746947067871465108241105011594739592161921340507071940, 97877484498313895687461439445859732406329831783807187250839742142027765211464206931503092325642597513915030819357293163330976584180069193504),
    (3223679, 65343336677368105357226897168870740996863003840653628021248119285225456353098855956405443678473723751157043639664874275361588986487254514824, 86721612153184010208761235653648778893812796132476580825564638200720490210264492925280874056812754981845680991731670846756553439146972778542),
    (16320424, 76608333323795526764201960874174863143108365619252394450148386033629987184870002074366125080966182979606695539284782201897793273967260307212, 98488747174743315849934581431044275745067222425664086808203859497447365759470983792134401179761268720790179587941470002446597831391343271599),
    (9683155, 76106601439169419012566506348621388857031443550437505677872427574203018479971137649784705476078700086137435239310737535907096861466649352209, 83118660818870419347988010734273702443867118779957760964673270675376525287713113053745292172167267661087177273720406063508924154612615100101),
    (7911017, 102876883461841923909612954538782415327495045516085151551764275358316552007447429636849802940612817452340305227394388051706492502943597012514, 6998033070682949489954331303865514606866045381591768890373287948830893542715700513879969269482980580347648936425748831072747523197378205507),
    (11670238, 31137415093078538992556580262194698569958117439860214647400544439172616313538355704436632000039510842794680697344378371678832430018442326477, 44950904174312942334957940664240092712501508931909855634302847210487450948815158019138113279165434221036183844265763046930898821174602196844),
    (8723429, 82296049602675539971299557913947550899697992502097128034933455634705613392301364690415862926718494561714092792690609859562360510046782497265, 12290829710917423856524339753971780813245394155094703145829060960255734711570855129806258720398403372743332087430369756467768013769098340715),
    (7585736, 48827878842520499059881907613942812419221500966256260078954760488909380037785556711389869597671246162310060606519467691993205588964467318918, 6630775427007059076627619891964232327574563183842799404826744327819911847955332726025423708394821181058345466343670037550818089218485292910),
    (590, 64354448871997738462853574425391719241435631400667307838032405735186640434976924071672995859008140079218915045617221576051218927152898749076, 76329930976557466125051476444703022117682969138875511433541527280965904346926393566900146921788711597715577354437446212145757978843487360681) ]

private theorem cof485_eq_chk :
    2 ^ 65 - 3 ^ 41 = 19 * 29 * 17021 * 44835377399 ∧
      cof485Val * 929 + 3 ^ 153 * 3 ^ 153 = 2 ^ 245 * 2 ^ 240 ∧
      3 ^ 153 * 3 ^ 153 < 2 ^ 245 * 2 ^ 240 ∧
      2 < cof485Val := by
  decide

private theorem cof485_chain_chk :
    verifyPowChain cof485Val 2 1 (cof485Val - 1) cof485Steps = true := by
  decide

private lemma not_prime_of_verifyPowChain (steps : List (ℕ × ℕ × ℕ)) (p : ℕ)
    (hp : 2 < p) (h : verifyPowChain p 2 1 (p - 1) steps = true) : ¬ Nat.Prime p :=
  not_prime_of_fermat_witness p 2 hp (by decide) hp (by
    have hres := verifyPowChain_sound steps p 2 1 (p - 1) h
    rwa [one_mul] at hres)

private lemma sub_eq_of_add_eq {a b c : ℕ} (h : c + b = a) : a - b = c := by omega

/-- **Theorem 24 (`convergent_denom_65_485_prime_obstruction`):**
Certifies the complete prime factorisation `2^65 - 3^41 = 19 * 29 * 17021 * 44835377399`
(`Nat.Prime` on every factor) and proves `929 ∣ (2^485 - 3^306)` with `Nat.Prime 929` and a
strictly composite cofactor `(2^485 - 3^306) / 929` (via Fermat base-2 witness). -/
theorem convergent_denom_65_485_prime_obstruction :
    2 ^ 65 - 3 ^ 41 = 19 * 29 * 17021 * 44835377399 ∧
      Nat.Prime 19 ∧ Nat.Prime 29 ∧ Nat.Prime 17021 ∧ Nat.Prime 44835377399 ∧
      929 ∣ (2 ^ 485 - 3 ^ 306) ∧ Nat.Prime 929 ∧
      1 < (2 ^ 485 - 3 ^ 306) / 929 ∧ ¬ Nat.Prime ((2 ^ 485 - 3 ^ 306) / 929) := by
  obtain ⟨h65, hmul, _, hgt2⟩ := cof485_eq_chk
  have h2_485 : 2 ^ 485 = 2 ^ 245 * 2 ^ 240 := by rw [← pow_add]
  have h3_306 : 3 ^ 306 = 3 ^ 153 * 3 ^ 153 := by rw [← pow_add]
  have hsub_eq : 2 ^ 485 - 3 ^ 306 = 929 * cof485Val := by
    rw [h2_485, h3_306]
    exact sub_eq_of_add_eq (by rw [mul_comm]; exact hmul)
  have hdvd : 929 ∣ 2 ^ 485 - 3 ^ 306 := ⟨cof485Val, hsub_eq⟩
  have hcof_eq : (2 ^ 485 - 3 ^ 306) / 929 = cof485Val := by
    rw [hsub_eq, Nat.mul_div_cancel_left _ (by decide)]
  rw [hcof_eq]
  refine ⟨h65, by norm_num, by norm_num, by norm_num, prime_44835377399,
    hdvd, by norm_num, lt_trans (by decide) hgt2,
    not_prime_of_verifyPowChain cof485Steps cof485Val hgt2 cof485_chain_chk⟩

/-- **Theorem 25 (`multi_prime_crt_sieve_implies_cycle_exclusion`):**
Multi-prime CRT short-interval sieve on `[1, X]`:
(a) If pairwise coprime moduli `P` satisfy `X < ∏ p ∈ P, p`, any two candidates in `[1, X]`
    agreeing modulo every `p ∈ P` must be equal (`x₀ = x₁`).
(b) If every `p ∈ P` divides `D = 2^S - 3^m` and `(∏ p ∈ P, p) ∤ bohmShortNum w`, then NO seed
    `x₀` can solve `x₀ * D = bohmShortNum w`. -/
theorem multi_prime_crt_sieve_implies_cycle_exclusion
    (P : Finset ℕ) (hcop : (P : Set ℕ).Pairwise Nat.Coprime) (X : ℕ)
    (hX : X < ∏ p ∈ P, p) :
    (∀ x₀ x₁ : ℕ, x₀ ∈ Finset.Icc 1 X → x₁ ∈ Finset.Icc 1 X →
      (∀ p ∈ P, x₀ ≡ x₁ [MOD p]) → x₀ = x₁) ∧
    (∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, p ∣ D) →
      ¬ ((∏ p ∈ P, p) ∣ bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, x₀ * D = bohmShortNum w) := by
  have hprod_dvd : ∀ (S : Finset ℕ), (S : Set ℕ).Pairwise Nat.Coprime →
      ∀ z : ℕ, (∀ p ∈ S, p ∣ z) → (∏ p ∈ S, p) ∣ z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert a s has ih =>
      intro hcopS z hz
      rw [Finset.prod_insert has]
      have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
        hcopS.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hs_dvd : (∏ p ∈ s, p) ∣ z := ih hcop_s z (fun p hp => hz p (Finset.mem_insert_of_mem hp))
      have ha_dvd : a ∣ z := hz a (Finset.mem_insert_self a s)
      have ha_cop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
        exact hcopS (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp)) (fun h => has (h ▸ hp))
      exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  constructor
  · intro x₀ x₁ hx₀ hx₁ hmod
    rw [Finset.mem_Icc] at hx₀ hx₁
    let M := ∏ p ∈ P, p
    wlog hle : x₀ ≤ x₁ generalizing x₀ x₁
    · exact (this x₁ x₀ hx₁ hx₀ (fun p hp => (hmod p hp).symm) (Nat.le_of_not_ge hle)).symm
    have hdvd_diff : ∀ p ∈ P, p ∣ x₁ - x₀ := by
      intro p hp
      exact (Nat.modEq_iff_dvd' hle).mp (hmod p hp)
    have hM_dvd : M ∣ x₁ - x₀ := hprod_dvd P hcop (x₁ - x₀) hdvd_diff
    have hdiff_lt : x₁ - x₀ < M := by omega
    have hzero : x₁ - x₀ = 0 := Nat.eq_zero_of_dvd_of_lt hM_dvd hdiff_lt
    omega
  · rintro w D hD hndvd ⟨x₀, hx⟩
    apply hndvd
    rw [← hx]
    exact dvd_mul_of_dvd_right (hprod_dvd P hcop D hD) x₀

/-! ## 3. Cramér Open-Glide Witness `x₀ = 35655` & Power-Saving Horner Equidistribution -/

private def checkNonDropping (n steps : ℕ) : Bool :=
  (List.range (steps + 1)).all fun t => decide (n ≤ Nat.iterate collatzShortcut t n)

private lemma checkNonDropping_sound (n steps : ℕ) (h : checkNonDropping n steps = true) :
    ∀ t ≤ steps, n ≤ Nat.iterate collatzShortcut t n := by
  intro t ht
  simp only [checkNonDropping, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h t (Nat.lt_succ_of_le ht)

private theorem cramer35655_nondrop128 : checkNonDropping 35655 128 = true := by decide
private theorem cramer_s1 : Nat.iterate collatzShortcut 17 35655 = 144575 := by decide
private theorem cramer_s2 : Nat.iterate collatzShortcut 17 144575 = 1758590 := by decide
private theorem cramer_s3 : Nat.iterate collatzShortcut 17 1758590 = 7130342 := by decide
private theorem cramer_s4 : Nat.iterate collatzShortcut 17 7130342 = 1070761 := by decide
private theorem cramer_s5 : Nat.iterate collatzShortcut 17 1070761 = 1447163 := by decide
private theorem cramer_s6 : Nat.iterate collatzShortcut 17 1447163 = 5867639 := by decide
private theorem cramer_s7 : Nat.iterate collatzShortcut 17 5867639 = 293714 := by decide
private theorem cramer_s8 : Nat.iterate collatzShortcut 17 293714 = 44108 := by decide
private theorem cramer_s9 : Nat.iterate collatzShortcut 17 44108 = 2209 := by decide
private theorem cramer_s10 : Nat.iterate collatzShortcut 17 2209 = 998 := by decide
private theorem cramer_s11 : Nat.iterate collatzShortcut 17 998 = 152 := by decide
private theorem cramer_s12 : Nat.iterate collatzShortcut 17 152 = 1 := by decide

private theorem cramer35655_reaches_1 : Nat.iterate collatzShortcut 204 35655 = 1 := by
  change collatzShortcut^[17 + (17 + (17 + (17 + (17 + (17 + (17 + (17 + (17 + (17 + (17 + 17))))))))))] 35655 = 1
  simp only [Function.iterate_add_apply, cramer_s1, cramer_s2, cramer_s3, cramer_s4,
    cramer_s5, cramer_s6, cramer_s7, cramer_s8, cramer_s9, cramer_s10, cramer_s11, cramer_s12]

/-- **Theorem 26 (`cramer_record_glide_witness_and_delta_gt_one_barrier`):**
Certifies the explicit Cramér open-glide witness `x₀ = 35655 ∈ [2^15, 2^16)` obeying
`35655 ≤ T^t(35655)` for all `t ≤ 128` before reaching `1` at step `204`, alongside the sharp
`δ ≤ 1` barrier demonstrating why a single survivor per dyadic shell already defeats any tail
rate `2^((1 - δ) k)` with `δ ≤ 1`. -/
theorem cramer_record_glide_witness_and_delta_gt_one_barrier :
    (2 ^ 15 ≤ 35655 ∧ 35655 < 2 ^ 16 ∧
      (∀ t ≤ 128, 35655 ≤ Nat.iterate collatzShortcut t 35655) ∧
      Nat.iterate collatzShortcut 204 35655 = 1) ∧
    (∀ δ : ℝ, δ ≤ 1 → ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) := by
  refine ⟨⟨by decide, by decide, checkNonDropping_sound 35655 128 cramer35655_nondrop128,
    cramer35655_reaches_1⟩, fun δ hδ k => ?_⟩
  have hexp_nn : 0 ≤ (1 - δ) * (k : ℝ) := mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg k)
  exact Real.one_le_rpow (by norm_num) hexp_nn

/-- **Theorem 27 (`power_saving_horner_equidistribution_implies_stopping_tail`):**
A power-saving `L²` collision energy `collisionEnergy p ≤ (1 + 3^(-η * N)) / 3^N` (`0 < η`)
on `ZMod (3^N)` yields explicit `condEntropy3` flattening `((N - k : ℝ) * log 3 - 3^(-η * N))`;
coupled with a dyadic-shell transfer rate `δ > 1`, this gives `HasNatDensityOne` and bounded
minimal Collatz cycle periods `S ≤ S_max`. -/
theorem power_saving_horner_equidistribution_implies_stopping_tail
    (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (η : ℝ) (hE : collisionEnergy p ≤ (1 + (3 : ℝ) ^ (-η * (N : ℝ))) / (3 : ℝ) ^ N)
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (hflat : ∀ m ≥ k₁,
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (m : ℝ))) :
    ((N - k : ℕ) : ℝ) * Real.log 3 - (3 : ℝ) ^ (-η * (N : ℝ)) ≤ condEntropy3 N k hk p ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max := by
  have hε0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-η * (N : ℝ)) := by positivity
  have htriad := horner_fibre_entropy_threshold_implies_cycle_finiteness N k hk p hnonneg hsum
    hε0 hE k₁ δ hδ hflat
  have hlog_le : Real.log (1 + (3 : ℝ) ^ (-η * (N : ℝ))) ≤ (3 : ℝ) ^ (-η * (N : ℝ)) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  exact ⟨by linarith [htriad.1], htriad.2.1, htriad.2.2⟩

end PostTaoBridge.DirichletOrbitMultiPrimeProbe