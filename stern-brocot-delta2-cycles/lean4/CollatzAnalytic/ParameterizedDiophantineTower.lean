/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ParameterizedDiophantineCore

namespace CollatzAnalytic.ParameterizedDiophantineTower

open CollatzLean
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

/-! ## 4. Parameterized `(a, b, κ, C)` Stern–Brocot Tower Exclusion -/

private def genGeomZ (a b : ℤ) (P Q : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => b ^ (Q * n) + a ^ P * genGeomZ a b P Q n

private theorem genGeomZ_pos {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (P Q n : ℕ) (hn : 1 ≤ n) :
    0 < genGeomZ a b P Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [genGeomZ]
    | succ n =>
      have ih' := ih (by omega)
      simp only [genGeomZ]
      have h1 : 0 < b ^ (Q * (n + 1)) := pow_pos (by omega) _
      have h2 : 0 ≤ a ^ P * genGeomZ a b P Q (n + 1) := mul_nonneg (pow_nonneg (by omega) _) ih'.le
      exact add_pos_of_pos_of_nonneg h1 h2

private theorem genHornerDrift_replicate_false (a b : ℤ) (U V : List Bool) (n : ℕ) :
    genHornerDrift a b (asyncBlocksWord U V (List.replicate n false)) =
      genHornerDrift a b U * genGeomZ a b U.length (shortcutOnes U) n := by
  induction n with
  | zero => simp [asyncBlocksWord, genBlocksWord, genHornerDrift, genGeomZ]
  | succ n ih =>
    have hrep : asyncBlocksWord U V (List.replicate (n + 1) false) =
        U ++ asyncBlocksWord U V (List.replicate n false) := rfl
    have hones : shortcutOnes (asyncBlocksWord U V (List.replicate n false)) =
        shortcutOnes U * n := by
      rw [asyncBlocksWord_shortcutOnes]
      simp [List.count_replicate]
    rw [hrep, genHornerDrift_append, hones, ih, genGeomZ]
    ring

private theorem pow_sub_pow_mul_geom {a b : ℤ} (P Q n : ℕ) :
    a ^ (P * n) - b ^ (Q * n) = (a ^ P - b ^ Q) * genGeomZ a b P Q n := by
  induction n with
  | zero => simp [genGeomZ]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add, genGeomZ]
    calc a ^ (P * n) * a ^ P - b ^ (Q * n) * b ^ Q
        = a ^ P * (a ^ (P * n) - b ^ (Q * n)) + b ^ (Q * n) * (a ^ P - b ^ Q) := by ring
      _ = a ^ P * ((a ^ P - b ^ Q) * genGeomZ a b P Q n) + b ^ (Q * n) * (a ^ P - b ^ Q) := by
          rw [ih]
      _ = (a ^ P - b ^ Q) * (b ^ (Q * n) + a ^ P * genGeomZ a b P Q n) := by ring

private theorem true_not_mem_eq_replicate_false : ∀ l : List Bool, true ∉ l →
    l = List.replicate l.length false
  | [], _ => rfl
  | x :: xs, hx => by
    cases x
    · have hx' : true ∉ xs := fun h => hx (List.mem_cons_of_mem false h)
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (true_not_mem_eq_replicate_false xs hx')
    · exact absurd (List.Mem.head xs) hx

private theorem abs_sub_le_add_of_int (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (Int.natAbs (A - B) : ℤ) ≤ A + B := by
  rcases le_or_gt B A with h | h
  · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · have hlt : A - B < 0 := sub_neg.mpr h
    rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -(A - B))]; omega

/-- **Parameterized `(a, b, κ, C)` Stern–Brocot Tower Exclusion Theorem:**
for any coprime integers `a ≥ 2, b ≥ 2`, any effective two-logarithm measure `HasLogMeasure a b C κ`
with `0 < C ≤ K`, and any lower Stern–Brocot convergent pair `(U, V)` obeying straddling slopes,
base non-divisibility, and `GenSuffixBounded`, **every** asynchronous selector `s ≠ []` whose word
`w = asyncBlocksWord U V s` satisfies `b ^ |w|₁ < a ^ |w|` and
`((a - 1) * a * K + (2 * a - 1) * a * b) * |w| ^ (κ + 1) < a ^ (|V| - 1)`
admits **no** positive `|w|`-periodic `IsGenAffineStep a b 1` trajectory. -/
theorem gen_measure_stern_brocot_tower_no_cycle
    (a b K κ : ℕ) (C : ℝ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure a b C κ)
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : b ^ shortcutOnes U < a ^ U.length)
    (hU_two : a ^ U.length ≤ a * b ^ shortcutOnes U)
    (_hV_sup : a ^ V.length ≤ b ^ shortcutOnes V)
    (hnd_U : ¬ (((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) ∣ genHornerDrift (a : ℤ) (b : ℤ) U))
    (hsuf_U : GenSuffixBounded a b U) (hsuf_V : GenSuffixBounded a b V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : b ^ shortcutOnes (asyncBlocksWord U V s) < a ^ (asyncBlocksWord U V s).length)
    (hS_cap : ((a - 1) * a * K + (2 * a - 1) * a * b) *
      (asyncBlocksWord U V s).length ^ (κ + 1) < a ^ (V.length - 1)) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsGenAffineStep a b 1
        (wordAt (asyncBlocksWord U V s) (k % (asyncBlocksWord U V s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  set w := asyncBlocksWord U V s
  intro x hx_pos hx_per hstep
  by_cases htrue : true ∈ s
  · have hU_len_pos : 1 ≤ U.length := by
      have h1 : 1 ≤ b ^ shortcutOnes U := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 < a ^ U.length := lt_of_le_of_lt h1 hU_sub
      by_contra h0
      have hlen0 : U.length = 0 := by omega
      rw [hlen0] at h2; simp at h2
    have hV_len_pos : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
    have hs_len_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
    have hcnt_pos : 1 ≤ s.count true := List.count_pos_iff.mpr htrue
    have hw_ones : 1 ≤ shortcutOnes w := by
      dsimp [w]; rw [asyncBlocksWord_shortcutOnes]; nlinarith
    have hU_le_w : U.length ≤ w.length := by
      dsimp [w]; rw [asyncBlocksWord_length]
      by_cases hf : 1 ≤ s.count false
      · nlinarith
      · have hcf0 : s.count false = 0 := by omega
        -- Actually if `a^U ≤ a*b^|U|₁` we only need `U.length ≤ w.length` when scaling `U.length` by `w.length`, wait:
        -- Let's avoid assuming `false ∈ s` if `s = [true]`! Wait: if `false ∉ s`, `s = replicate N true`,
        -- then `a^|V| ≤ b^|V|₁` -> `a^(|V|N) ≤ b^(|V|₁N)`, wait `hratio` says `b^|w|₁ < a^|w|`!
        have hbV : a ^ (V.length * s.count true) ≤ b ^ (shortcutOnes V * s.count true) := by
          rw [Nat.pow_mul, Nat.pow_mul]
          exact Nat.pow_le_pow_left _hV_sup (s.count true)
        have hw_len_f : w.length = V.length * s.count true := by
          dsimp [w]; rw [asyncBlocksWord_length, hcf0]; ring
        have hw_ones_f : shortcutOnes w = shortcutOnes V * s.count true := by
          dsimp [w]; rw [asyncBlocksWord_shortcutOnes, hcf0]; ring
        rw [← hw_len_f, ← hw_ones_f] at hbV
        omega
    obtain ⟨r₀, hr₀_lt, _, hr₀_poly⟩ :=
      gen_log_measure_cycle_min_poly_bound ha (by omega : 1 ≤ b) hC_pos hC_le hmeas
        w hw_ones hratio x hx_pos hx_per hstep
    obtain ⟨j, pref, u, suf, _, hu_suf, hu_pos, hw_split, hpref_len, hbdry⟩ :=
      asyncBlocksWord_split_at U V s r₀ hr₀_lt
    have hsuf_u : GenSuffixBounded a b u := by
      rcases hu_suf with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · intro v hv; exact hsuf_U v (hv.trans ⟨p, rfl⟩)
      · intro v hv; exact hsuf_V v (hv.trans ⟨p, rfl⟩)
    have hw_len_split : w.length = pref.length + u.length + suf.length := by
      change (asyncBlocksWord U V s).length = pref.length + u.length + suf.length
      rw [hw_split, List.length_append, List.length_append]
    have hu_le_w : u.length ≤ w.length := by omega
    have hu_steps : ∀ k < u.length,
        IsGenAffineStep a b 1 (wordAt u k) (x (r₀ + k) : ℤ) (x (r₀ + k + 1) : ℤ) := by
      intro k hk
      have hlt_w : r₀ + k < w.length := by omega
      have hmod : (r₀ + k) % w.length = r₀ + k := Nat.mod_eq_of_lt hlt_w
      have hwat : wordAt w (r₀ + k) = wordAt u k := by
        dsimp [w]; rw [hw_split, ← hpref_len]; exact wordAt_append_middle pref u suf hk
      have hs := hstep (r₀ + k)
      rw [hmod, hwat] at hs
      simpa [Int.natCast_add] using hs
    have hblk_u := isGenAffineStep_block_eq u (fun k => (x (r₀ + k) : ℤ))
      (fun k hk => by simpa [Nat.add_assoc] using hu_steps k hk)
    have hb_u : b ^ shortcutOnes u ≤ a * b * a ^ u.length := hsuf_u u ⟨[], rfl⟩
    have hdr_u : genHornerDrift (a : ℤ) (b : ℤ) u ≤ ((a * b * u.length * a ^ u.length : ℕ) : ℤ) :=
      genDrift_le_of_genSuffixBounded (by omega) (by omega) hsuf_u
    have hnext_le : x (r₀ + u.length) ≤ a * (b * x r₀) + a * b * u.length := by
      have ha_posZ : (0 : ℤ) < (a : ℤ) ^ u.length := by positivity
      have hb_uZ : (b : ℤ) ^ shortcutOnes u ≤ ((a * b * a ^ u.length : ℕ) : ℤ) := by exact_mod_cast hb_u
      have hxr₀_nn : (0 : ℤ) ≤ (x r₀ : ℤ) := by omega
      have hmulZ : (a : ℤ) ^ u.length * (x (r₀ + u.length) : ℤ) ≤
          (a : ℤ) ^ u.length * ((a * (b * x r₀) + a * b * u.length : ℕ) : ℤ) := by
        calc (a : ℤ) ^ u.length * (x (r₀ + u.length) : ℤ)
            = (b : ℤ) ^ shortcutOnes u * (x r₀ : ℤ) + 1 * genHornerDrift (a : ℤ) (b : ℤ) u := hblk_u
          _ ≤ ((a * b * a ^ u.length : ℕ) : ℤ) * (x r₀ : ℤ) +
                ((a * b * u.length * a ^ u.length : ℕ) : ℤ) := by
              have h1 := mul_le_mul_of_nonneg_right hb_uZ hxr₀_nn
              linarith
          _ = (a : ℤ) ^ u.length * ((a * (b * x r₀) + a * b * u.length : ℕ) : ℤ) := by
              push_cast; ring
      have hlt_Z := le_of_mul_le_mul_left hmulZ ha_posZ
      exact_mod_cast hlt_Z
    have hbdry_bound : ∃ j', x (asyncBlockOffset U V j' s) ≤ a * (b * x r₀) + a * b * u.length := by
      rcases hbdry with ⟨_, hsum_eq⟩ | ⟨_, hsuf_nil⟩
      · refine ⟨j, ?_⟩; rw [← hsum_eq, hpref_len]; exact hnext_le
      · refine ⟨0, ?_⟩
        have hlen_w : r₀ + u.length = w.length := by
          rw [hsuf_nil, List.length_nil, hpref_len] at hw_len_split; omega
        have hper0 : x (r₀ + u.length) = x 0 := by rw [hlen_w]; simpa using hx_per 0
        simpa [asyncBlockOffset, hper0] using hnext_le
    obtain ⟨j', hx_bdry⟩ := hbdry_bound
    have hfloor := gen_async_sternBrocot_divisibility_floor (a : ℤ) (b : ℤ) 1
      (by exact_mod_cast ha) (by omega) (by decide) hcop U V hsb
      s hs_ne htrue j' (x (asyncBlockOffset U V j' s) : ℤ)
      (by
        have hcyc := periodic_genAffineStep_cycle_eq w (fun k => (x k : ℤ))
          (fun k => by exact_mod_cast hx_per k) hstep (asyncBlockOffset U V j' s)
        dsimp [w] at hcyc
        rwa [rotateWordLeft_asyncBlockOffset U V j' s] at hcyc)
      (by
        have hltZ : ((b : ℤ) ^ shortcutOnes w) < (a : ℤ) ^ w.length := by exact_mod_cast hratio
        exact sub_ne_zero.mpr hltZ.ne')
    have hfl_abs := hfloor.2
    have hDU_nn : (0 : ℤ) ≤ (a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U := by
      have : (b : ℤ) ^ shortcutOnes U < (a : ℤ) ^ U.length := by exact_mod_cast hU_sub
      omega
    have hdr_U_pos : 0 ≤ genHornerDrift (a : ℤ) (b : ℤ) U := by
      have hs : ∀ l : List Bool, 0 ≤ genHornerDrift (a : ℤ) (b : ℤ) l := by
        intro l; induction l with
        | nil => simp [genHornerDrift]
        | cons b bs ih =>
          cases b
          · simp only [genHornerDrift]; exact mul_nonneg (by omega) ih
          · simp only [genHornerDrift]
            exact add_nonneg (by positivity) (mul_nonneg (by omega) ih)
      exact hs U
    have habs_le : (Int.natAbs (((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
          (x (asyncBlockOffset U V j' s) : ℤ) - 1 * genHornerDrift (a : ℤ) (b : ℤ) U) : ℤ) ≤
        ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) * (x (asyncBlockOffset U V j' s) : ℤ) +
          genHornerDrift (a : ℤ) (b : ℤ) U := by
      have h1 : 0 ≤ ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
          (x (asyncBlockOffset U V j' s) : ℤ) := mul_nonneg hDU_nn (by omega)
      simpa using abs_sub_le_add_of_int _ (genHornerDrift (a : ℤ) (b : ℤ) U) h1 hdr_U_pos
    have hflZ : (a : ℤ) ^ (V.length - 1) * (b : ℤ) ^ shortcutOnes U ≤
        ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) * (x (asyncBlockOffset U V j' s) : ℤ) +
          genHornerDrift (a : ℤ) (b : ℤ) U :=
      le_trans hfl_abs habs_le
    have hU_diff_le : (a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U ≤
        ((a : ℤ) - 1) * (b : ℤ) ^ shortcutOnes U := by
      have hU_twoZ : (a : ℤ) ^ U.length ≤ (a : ℤ) * (b : ℤ) ^ shortcutOnes U := by exact_mod_cast hU_two
      linarith
    have hdr_U_Z : genHornerDrift (a : ℤ) (b : ℤ) U ≤
        (a : ℤ) ^ 2 * (b : ℤ) * (w.length : ℤ) * (b : ℤ) ^ shortcutOnes U := by
      have hdr_U0 := genDrift_le_of_genSuffixBounded (by omega : 1 ≤ a) (by omega : 1 ≤ b) hsuf_U
      have hU_twoZ : (a : ℤ) ^ U.length ≤ (a : ℤ) * (b : ℤ) ^ shortcutOnes U := by exact_mod_cast hU_two
      have hU_le_wZ : (U.length : ℤ) ≤ (w.length : ℤ) := by exact_mod_cast hU_le_w
      have hpow_b : 0 ≤ (a : ℤ) * (b : ℤ) * (U.length : ℤ) := by positivity
      calc genHornerDrift (a : ℤ) (b : ℤ) U
          ≤ ((a * b * U.length * a ^ U.length : ℕ) : ℤ) := hdr_U0
        _ = (a : ℤ) * (b : ℤ) * (U.length : ℤ) * (a : ℤ) ^ U.length := by push_cast; ring
        _ ≤ (a : ℤ) * (b : ℤ) * (U.length : ℤ) * ((a : ℤ) * (b : ℤ) ^ shortcutOnes U) :=
            mul_le_mul_of_nonneg_left hU_twoZ hpow_b
        _ = (a : ℤ) ^ 2 * (b : ℤ) * (U.length : ℤ) * (b : ℤ) ^ shortcutOnes U := by ring
        _ ≤ (a : ℤ) ^ 2 * (b : ℤ) * (w.length : ℤ) * (b : ℤ) ^ shortcutOnes U := by
            have hn : 0 ≤ (a : ℤ) ^ 2 * (b : ℤ) := by positivity
            have hn2 : 0 ≤ (b : ℤ) ^ shortcutOnes U := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le_wZ hn) hn2
    have hw_pos : 1 ≤ w.length := le_trans hU_len_pos hU_le_w
    have hw_le_pow : w.length ≤ w.length ^ (κ + 1) :=
      Nat.le_self_pow (by omega : κ + 1 ≠ 0) w.length
    have hx_bdry_poly : (x (asyncBlockOffset U V j' s) : ℤ) ≤
        ((a * K + a * b : ℕ) : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ) := by
      have hmul1 : a * (b * x r₀) ≤ a * K * w.length ^ (κ + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left a hr₀_poly
      have hmul2 : a * b * u.length ≤ a * b * w.length ^ (κ + 1) :=
        Nat.mul_le_mul_left (a * b) (le_trans hu_le_w hw_le_pow)
      have h1 : x (asyncBlockOffset U V j' s) ≤ (a * K + a * b) * w.length ^ (κ + 1) := by
        calc x (asyncBlockOffset U V j' s)
            ≤ a * (b * x r₀) + a * b * u.length := hx_bdry
          _ ≤ a * K * w.length ^ (κ + 1) + a * b * w.length ^ (κ + 1) :=
              Nat.add_le_add hmul1 hmul2
          _ = (a * K + a * b) * w.length ^ (κ + 1) := by rw [← Nat.add_mul]
      exact_mod_cast h1
    have hw_le_powZ : (w.length : ℤ) ≤ ((w.length ^ (κ + 1) : ℕ) : ℤ) := by exact_mod_cast hw_le_pow
    have hV_mul_le : (a : ℤ) ^ (V.length - 1) * (b : ℤ) ^ shortcutOnes U ≤
        (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) *
          ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by
      have hx_nn : 0 ≤ (x (asyncBlockOffset U V j' s) : ℤ) := by omega
      have hbU_nn : 0 ≤ (b : ℤ) ^ shortcutOnes U := by positivity
      have ha1_nn : 0 ≤ (a : ℤ) - 1 := by omega
      have hterm1 : ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
          (x (asyncBlockOffset U V j' s) : ℤ) ≤
          ((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) *
            ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by
        calc ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
              (x (asyncBlockOffset U V j' s) : ℤ)
            ≤ (((a : ℤ) - 1) * (b : ℤ) ^ shortcutOnes U) *
                (x (asyncBlockOffset U V j' s) : ℤ) := mul_le_mul_of_nonneg_right hU_diff_le hx_nn
          _ ≤ (((a : ℤ) - 1) * (b : ℤ) ^ shortcutOnes U) *
                (((a * K + a * b : ℕ) : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hx_bdry_poly (mul_nonneg ha1_nn hbU_nn)
          _ = ((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) *
                ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by ring
      have hterm2 : genHornerDrift (a : ℤ) (b : ℤ) U ≤
          (a : ℤ) ^ 2 * (b : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by
        refine le_trans hdr_U_Z ?_
        have hn : 0 ≤ (a : ℤ) ^ 2 * (b : ℤ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le_powZ hn) hbU_nn
      have hcoeff : ((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) + (a : ℤ) ^ 2 * (b : ℤ) =
          (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) := by
        have h1 : 1 ≤ a := by omega
        have h2 : 1 ≤ 2 * a := by omega
        zify [h1, h2]
        ring
      calc (a : ℤ) ^ (V.length - 1) * (b : ℤ) ^ shortcutOnes U
          ≤ ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
              (x (asyncBlockOffset U V j' s) : ℤ) + genHornerDrift (a : ℤ) (b : ℤ) U := hflZ
        _ ≤ (((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) + (a : ℤ) ^ 2 * (b : ℤ)) *
              ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by linarith
        _ = (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) *
              ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by rw [hcoeff]
    have hbU_posZ : (0 : ℤ) < (b : ℤ) ^ shortcutOnes U := by positivity
    have hV_ltZ : (a : ℤ) ^ (V.length - 1) ≤
        (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ) :=
      le_of_mul_le_mul_right hV_mul_le hbU_posZ
    have hV_ltZ' : ((a ^ (V.length - 1) : ℕ) : ℤ) ≤
        ((((a - 1) * a * K + (2 * a - 1) * a * b) * w.length ^ (κ + 1) : ℕ) : ℤ) := by
      push_cast; exact hV_ltZ
    have hV_le : a ^ (V.length - 1) ≤
        ((a - 1) * a * K + (2 * a - 1) * a * b) * w.length ^ (κ + 1) :=
      Int.ofNat_le.mp hV_ltZ'
    exact absurd hV_le (not_le_of_gt hS_cap)
  · have hs_rep : s = List.replicate s.length false := true_not_mem_eq_replicate_false s htrue
    have hcyc0 := periodic_genAffineStep_cycle_eq w (fun k => (x k : ℤ))
      (fun k => by exact_mod_cast hx_per k) hstep 0
    simp only [rotateWordLeft] at hcyc0
    have hw_rep : w = asyncBlocksWord U V (List.replicate s.length false) := by
      dsimp [w]
      conv_lhs => rw [hs_rep]
    have hw_len_rep : w.length = U.length * s.length := by
      rw [hw_rep, asyncBlocksWord_length]; simp [List.count_replicate]
    have hw_ones_rep : shortcutOnes w = shortcutOnes U * s.length := by
      rw [hw_rep, asyncBlocksWord_shortcutOnes]; simp [List.count_replicate]
    rw [hw_len_rep, hw_ones_rep, hw_rep, pow_sub_pow_mul_geom, genHornerDrift_replicate_false] at hcyc0
    have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
    have hG_pos : 0 < genGeomZ (a : ℤ) (b : ℤ) U.length (shortcutOnes U) s.length :=
      genGeomZ_pos (by omega) (by omega) U.length (shortcutOnes U) s.length hs_pos
    have heq_cancel :
        (((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          genHornerDrift (a : ℤ) (b : ℤ) U) *
          genGeomZ (a : ℤ) (b : ℤ) U.length (shortcutOnes U) s.length = 0 := by
      linarith
    rcases mul_eq_zero.mp heq_cancel with hzero | hGz
    · apply hnd_U
      refine ⟨(x 0 : ℤ), ?_⟩
      linarith
    · omega

/-! ## 5. Level-4 Stern–Brocot `(c485, c1054)` Instantiations Across `κ ∈ {14, 2, 1}` -/

private theorem c485_c1054_tower_hypotheses :
    IsLowerSternBrocotPair c485List c1054List ∧
    c485List.length = 485 ∧ shortcutOnes c485List = 306 ∧
    c1054List.length = 1054 ∧ shortcutOnes c1054List = 665 ∧
    3 ^ 306 < 2 ^ 485 ∧ 2 ^ 485 ≤ 2 * 3 ^ 306 ∧
    2 ^ 1054 ≤ 3 ^ 665 ∧ 3 ^ 665 ≤ 2 ^ 1055 ∧
    ¬ (((2 : ℤ) ^ 485 - (3 : ℤ) ^ 306) ∣ genHornerDrift (2 : ℤ) (3 : ℤ) c485List) := by
  set_option exponentiation.threshold 2048 in
  have hml485 : c485List = mechList 485 306 := rfl
  have hml1054 : c1054List = mechList 1054 665 := rfl
  have hlen485 : c485List.length = 485 := by simp [c485List]
  have hlen1054 : c1054List.length = 1054 := by simp [c1054List, mechList]
  have hones485 : shortcutOnes c485List = 306 := by
    rw [← fastOnesDrift_fst c485List]; exact (c485_c84_fast_specs).2.1
  have hones1054 : shortcutOnes c1054List = 665 := by
    have : (fastOnesDrift c1054List).1 = 665 := by set_option maxRecDepth 8192 in decide
    rwa [← fastOnesDrift_fst c1054List]
  have happ : c485List ++ (c485List ++ c84List) = c1054List := by
    set_option maxRecDepth 8192 in decide
  have hsb : IsLowerSternBrocotPair c485List c1054List := by
    rw [← happ]; exact .right (.right cf_tower_levels_sternBrocot_witnesses.2.2)
  have hnd : ¬ (((2 : ℤ) ^ 485 - (3 : ℤ) ^ 306) ∣ genHornerDrift (2 : ℤ) (3 : ℤ) c485List) := by
    rw [genHornerDrift_two_three, ← fastOnesDrift_snd c485List]
    have hndN := (c485_c84_fast_specs).2.2.2.2.2.2.2.1
    intro ⟨k, hk⟩
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ 485 - (3 : ℤ) ^ 306 := by
      have : 3 ^ 306 < 2 ^ 485 := by decide
      omega
    have hdr_nn : (0 : ℤ) ≤ ((fastOnesDrift c485List).2 : ℤ) := by omega
    have hk_nn : 0 ≤ k := by nlinarith
    apply hndN
    refine ⟨k.natAbs, ?_⟩
    have hnat : ((2 ^ 485 - 3 ^ 306 : ℕ) : ℤ) = (2 : ℤ) ^ 485 - (3 : ℤ) ^ 306 := by
      have : 3 ^ 306 ≤ 2 ^ 485 := by decide
      rw [Nat.cast_sub this]; push_cast
    have heqZ : ((fastOnesDrift c485List).2 : ℤ) =
        ((2 ^ 485 - 3 ^ 306 : ℕ) : ℤ) * (k.natAbs : ℤ) := by
      rw [hnat, Int.natAbs_of_nonneg hk_nn]; exact hk
    exact_mod_cast heqZ
  refine ⟨hsb, hlen485, hones485, hlen1054, hones1054,
    by decide, by decide, by decide, by decide, hnd⟩

/-- **Unconditional Padé Instantiation (`κ = 14`, `K = 15 * 10^55`):**
closes every positive periodic trajectory in `{c485, c1054}^*` with `3^|w|₁ < 2^|w|`
up to `S ≤ 2^57`. -/
theorem c485_c1054_unconditional_pade_no_cycle
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 57) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsGenAffineStep 2 3 1
        (wordAt (asyncBlocksWord c485List c1054List s)
          (k % (asyncBlocksWord c485List c1054List s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  have h := c485_c1054_tower_hypotheses
  rcases h with ⟨hsb, hl485, ho485, hl1054, ho1054, hsub, htwo, hsup, hbd1054, hnd⟩
  have hsuf485 : GenSuffixBounded 2 3 c485List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by
        set_option exponentiation.threshold 2048 in
        exact le_trans hsub.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ 485)))
  have hsuf1054 : GenSuffixBounded 2 3 c1054List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by set_option exponentiation.threshold 2048 in exact hbd1054)
  have hS_cap : ((2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3) *
      (asyncBlocksWord c485List c1054List s).length ^ (14 + 1) < 2 ^ (c1054List.length - 1) := by
    rw [hl1054]
    have hconst : (2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3 < 2 ^ 189 := by norm_num
    have hpow : (asyncBlocksWord c485List c1054List s).length ^ 15 ≤ (2 ^ 57) ^ 15 :=
      Nat.pow_le_pow_left hS_le 15
    have hpow_pos : 0 < (2 ^ 57) ^ 15 := by positivity
    set_option exponentiation.threshold 2048 in
    calc ((2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3) *
          (asyncBlocksWord c485List c1054List s).length ^ 15
        ≤ ((2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3) * (2 ^ 57) ^ 15 :=
          Nat.mul_le_mul_left _ hpow
      _ < 2 ^ 189 * (2 ^ 57) ^ 15 := Nat.mul_lt_mul_of_pos_right hconst hpow_pos
      _ = 2 ^ 1044 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (1054 - 1) := Nat.pow_le_pow_right (by decide) (by decide)
  exact gen_measure_stern_brocot_tower_no_cycle 2 3 (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by decide) (by decide) (by decide) (by positivity)
    (by exact_mod_cast le_refl (15 * 10 ^ 55)) pade_kappa14_hasLogMeasure
    c485List c1054List hsb (by rw [ho485]; decide) (by rw [ho1054]; decide)
    (by rw [hl485, ho485]; exact hsub) (by rw [hl485, ho485]; exact htwo)
    (by rw [hl1054, ho1054]; exact hsup) (by rw [hl485, ho485]; exact hnd)
    hsuf485 hsuf1054 s hs_ne hratio hS_cap

/-- **Conditional Laurent-Type Instantiation (`κ = 2`, `K = 10^6`):**
any effective `κ = 2` measure `HasLogMeasure 2 3 C 2` (`0 < C ≤ 10^6`) closes `{c485, c1054}^*`
all the way up to `S ≤ 2^344`. -/
theorem c485_c1054_kappa2_no_cycle
    (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (10 ^ 6 : ℝ))
    (hmeas : HasLogMeasure 2 3 C 2)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 344) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsGenAffineStep 2 3 1
        (wordAt (asyncBlocksWord c485List c1054List s)
          (k % (asyncBlocksWord c485List c1054List s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  have h := c485_c1054_tower_hypotheses
  rcases h with ⟨hsb, hl485, ho485, hl1054, ho1054, hsub, htwo, hsup, hbd1054, hnd⟩
  have hsuf485 : GenSuffixBounded 2 3 c485List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by
        set_option exponentiation.threshold 2048 in
        exact le_trans hsub.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ 485)))
  have hsuf1054 : GenSuffixBounded 2 3 c1054List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by set_option exponentiation.threshold 2048 in exact hbd1054)
  have hS_cap : ((2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3) *
      (asyncBlocksWord c485List c1054List s).length ^ (2 + 1) < 2 ^ (c1054List.length - 1) := by
    rw [hl1054]
    have hconst : (2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3 < 2 ^ 21 := by norm_num
    have hpow : (asyncBlocksWord c485List c1054List s).length ^ 3 ≤ (2 ^ 344) ^ 3 :=
      Nat.pow_le_pow_left hS_le 3
    have hpow_pos : 0 < (2 ^ 344) ^ 3 := by positivity
    set_option exponentiation.threshold 2048 in
    calc ((2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3) *
          (asyncBlocksWord c485List c1054List s).length ^ 3
        ≤ ((2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3) * (2 ^ 344) ^ 3 :=
          Nat.mul_le_mul_left _ hpow
      _ < 2 ^ 21 * (2 ^ 344) ^ 3 := Nat.mul_lt_mul_of_pos_right hconst hpow_pos
      _ = 2 ^ 1053 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (1054 - 1) := by rfl
  exact gen_measure_stern_brocot_tower_no_cycle 2 3 (10 ^ 6) 2 C
    (by decide) (by decide) (by decide) hC_pos (le_trans hC_le (by norm_num)) hmeas
    c485List c1054List hsb (by rw [ho485]; decide) (by rw [ho1054]; decide)
    (by rw [hl485, ho485]; exact hsub) (by rw [hl485, ho485]; exact htwo)
    (by rw [hl1054, ho1054]; exact hsup) (by rw [hl485, ho485]; exact hnd)
    hsuf485 hsuf1054 s hs_ne hratio hS_cap

/-- **Conditional Optimal Roth/`abc`-Type Instantiation (`κ = 1`, `K = 10^3`):**
any effective `κ = 1` measure `HasLogMeasure 2 3 C 1` (`0 < C ≤ 10^3`) closes `{c485, c1054}^*`
all the way up to `S ≤ 2^521`. -/
theorem c485_c1054_kappa1_no_cycle
    (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (10 ^ 3 : ℝ))
    (hmeas : HasLogMeasure 2 3 C 1)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 521) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsGenAffineStep 2 3 1
        (wordAt (asyncBlocksWord c485List c1054List s)
          (k % (asyncBlocksWord c485List c1054List s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  have h := c485_c1054_tower_hypotheses
  rcases h with ⟨hsb, hl485, ho485, hl1054, ho1054, hsub, htwo, hsup, hbd1054, hnd⟩
  have hsuf485 : GenSuffixBounded 2 3 c485List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by
        set_option exponentiation.threshold 2048 in
        exact le_trans hsub.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ 485)))
  have hsuf1054 : GenSuffixBounded 2 3 c1054List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by set_option exponentiation.threshold 2048 in exact hbd1054)
  have hS_cap : ((2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3) *
      (asyncBlocksWord c485List c1054List s).length ^ (1 + 1) < 2 ^ (c1054List.length - 1) := by
    rw [hl1054]
    have hconst : (2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3 < 2 ^ 11 := by norm_num
    have hpow : (asyncBlocksWord c485List c1054List s).length ^ 2 ≤ (2 ^ 521) ^ 2 :=
      Nat.pow_le_pow_left hS_le 2
    have hpow_pos : 0 < (2 ^ 521) ^ 2 := by positivity
    set_option exponentiation.threshold 2048 in
    calc ((2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3) *
          (asyncBlocksWord c485List c1054List s).length ^ 2
        ≤ ((2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3) * (2 ^ 521) ^ 2 :=
          Nat.mul_le_mul_left _ hpow
      _ < 2 ^ 11 * (2 ^ 521) ^ 2 := Nat.mul_lt_mul_of_pos_right hconst hpow_pos
      _ = 2 ^ 1053 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (1054 - 1) := by rfl
  exact gen_measure_stern_brocot_tower_no_cycle 2 3 (10 ^ 3) 1 C
    (by decide) (by decide) (by decide) hC_pos (le_trans hC_le (by norm_num)) hmeas
    c485List c1054List hsb (by rw [ho485]; decide) (by rw [ho1054]; decide)
    (by rw [hl485, ho485]; exact hsub) (by rw [hl485, ho485]; exact htwo)
    (by rw [hl1054, ho1054]; exact hsup) (by rw [hl485, ho485]; exact hnd)
    hsuf485 hsuf1054 s hs_ne hratio hS_cap

end CollatzAnalytic.ParameterizedDiophantineTower
