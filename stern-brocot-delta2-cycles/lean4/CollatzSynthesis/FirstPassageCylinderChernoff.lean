/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzSynthesis.FirstPassageBijection

/-!
# `CollatzSynthesis.FirstPassageCylinderChernoff`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

theorem oddShell_cylinder_weight_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple l.length n = l), (n : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
  classical
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, hr₀_uniq⟩ := exists_unique_syracuse_cylinder l hl
  let Q : ℕ := 2 ^ (l.sum + 1)
  have hQ : 1 ≤ Q := Nat.one_le_pow _ 2 (by decide)
  have hsub :
      (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple l.length n = l) ⊆
        (Finset.Ico a b).filter (fun n => n % Q = r₀ % Q) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, _, hn_tup⟩
    refine Finset.mem_filter.mpr ⟨hn_ico, ?_⟩
    have hsum_lt : sumSyracuseVal l.length n < l.sum + 1 := by
      rw [← syracuseValTuple_sum, hn_tup]
      omega
    have hr_mod : r₀ % Q = r₀ := Nat.mod_eq_of_lt hr₀_lt
    set r : ℕ := n % Q
    have hr_lt : r < Q := Nat.mod_lt _ (by positivity)
    have hr_odd : r % 2 = 1 := by
      have h2div : 2 ∣ Q := dvd_pow_self 2 (by omega : l.sum + 1 ≠ 0)
      have hmod2 : r % 2 = n % 2 := Nat.mod_mod_of_dvd n h2div
      rw [hmod2]
      exact (Finset.mem_filter.mp hn).2.1
    have hr_tup : syracuseValTuple l.length r = l := by
      have hmod_eq : n % Q = r % Q := by simp [r, Nat.mod_eq_of_lt hr_lt]
      rw [← syracuseValTuple_eq_of_mod_eq hsum_lt hmod_eq, hn_tup]
    have hr_eq : r = r₀ := hr₀_uniq r ⟨hr_lt, hr_odd, hr_tup⟩
    change r = r₀ % Q
    rw [hr_eq, hr_mod]
  have hle_sum :
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple l.length n = l), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r₀ % Q), (n : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hmod := sum_mod_step_inv_le ha hab hQ r₀
  have hQ_cast : (Q : ℝ) = 2 * (2 : ℝ) ^ l.sum := by
    dsimp [Q]; rw [pow_succ']; push_cast; ring
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hrhs : (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
    rw [hQ_cast]
    have h2 : (2 : ℝ) ^ l.sum * ((1 / 2 : ℝ) ^ l.sum) = 1 := by rw [← mul_pow]; norm_num
    have hpow2 : (2 : ℝ) ^ l.sum ≠ 0 := by positivity
    have hinv_eq : (1 / (2 * (2 : ℝ) ^ l.sum)) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) := by
      field_simp [hpow2]
      rw [h2]
    rw [hinv_eq, mul_add]
    calc
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum)) * Real.log ((b : ℝ) / (a : ℝ)) +
          ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum)) * (2 * (2 * (2 : ℝ) ^ l.sum) / (a : ℝ))
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) +
              (2 * ((2 : ℝ) ^ l.sum * ((1 / 2 : ℝ) ^ l.sum))) / (a : ℝ) := by ring
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
          rw [h2, mul_one]
  exact le_trans hle_sum (hmod.trans_eq hrhs)

def prefixSumSet : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | off, a :: l => insert (off + a - 1) (prefixSumSet (off + a) l)

theorem prefixSumSet_spec (off : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    (prefixSumSet off l).card = l.length ∧
      ∀ y ∈ prefixSumSet off l, off ≤ y ∧ y < off + l.sum := by
  induction l generalizing off with
  | nil => simp [prefixSumSet]
  | cons a l ih =>
    have ha : 1 ≤ a := hl a (by simp)
    have hl' : ∀ x ∈ l, 1 ≤ x := fun x hx => hl x (by simp [hx])
    obtain ⟨hcard, hmem⟩ := ih (off + a) hl'
    have hnot : off + a - 1 ∉ prefixSumSet (off + a) l := by
      intro hy
      have := (hmem _ hy).1
      omega
    refine ⟨?_, ?_⟩
    · simp only [prefixSumSet, Finset.card_insert_of_notMem hnot, hcard, List.length_cons]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp only [List.sum_cons]; omega
      · have := hmem y hy'
        simp only [List.sum_cons]; omega

theorem prefixSumSet_injOn (off : ℕ) :
    ∀ l₁ l₂ : List ℕ, (∀ x ∈ l₁, 1 ≤ x) → (∀ x ∈ l₂, 1 ≤ x) →
      prefixSumSet off l₁ = prefixSumSet off l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ generalizing off with
  | nil =>
    intro l₂ _ hl₂ heq
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have hcard := (prefixSumSet_spec off (b :: t₂) hl₂).1
      rw [← heq] at hcard
      simp [prefixSumSet] at hcard
  | cons a t₁ ih =>
    intro l₂ hl₁ hl₂ heq
    cases l₂ with
    | nil =>
      have hcard := (prefixSumSet_spec off (a :: t₁) hl₁).1
      rw [heq] at hcard
      simp [prefixSumSet] at hcard
    | cons b t₂ =>
      have ha : 1 ≤ a := hl₁ a (by simp)
      have hb : 1 ≤ b := hl₂ b (by simp)
      have ht₁ : ∀ x ∈ t₁, 1 ≤ x := fun x hx => hl₁ x (by simp [hx])
      have ht₂ : ∀ x ∈ t₂, 1 ≤ x := fun x hx => hl₂ x (by simp [hx])
      have ha_mem : off + a - 1 ∈ prefixSumSet off (b :: t₂) := by
        rw [← heq]; simp [prefixSumSet]
      have hb_mem : off + b - 1 ∈ prefixSumSet off (a :: t₁) := by
        rw [heq]; simp [prefixSumSet]
      have ha_le : a ≤ b := by
        rcases Finset.mem_insert.mp hb_mem with h | h
        · omega
        · have := (prefixSumSet_spec (off + a) t₁ ht₁).2 _ h
          omega
      have hb_le : b ≤ a := by
        rcases Finset.mem_insert.mp ha_mem with h | h
        · omega
        · have := (prefixSumSet_spec (off + b) t₂ ht₂).2 _ h
          omega
      have hab : a = b := by omega
      subst hab
      have hnot1 : off + a - 1 ∉ prefixSumSet (off + a) t₁ := by
        intro hy; have := (prefixSumSet_spec (off + a) t₁ ht₁).2 _ hy; omega
      have hnot2 : off + a - 1 ∉ prefixSumSet (off + a) t₂ := by
        intro hy; have := (prefixSumSet_spec (off + a) t₂ ht₂).2 _ hy; omega
      have htail_eq : prefixSumSet (off + a) t₁ = prefixSumSet (off + a) t₂ := by
        ext z
        by_cases hz : z = off + a - 1
        · subst hz; simp [hnot1, hnot2]
        · have := Finset.ext_iff.mp heq z
          simp only [prefixSumSet, Finset.mem_insert, hz, false_or] at this
          exact this
      rw [ih (off + a) t₂ ht₁ ht₂ htail_eq]

private theorem sum_choose_three_mul_le (M : ℕ) :
    ((∑ i ∈ Finset.range (M + 1), Nat.choose (3 * M) i : ℕ) : ℝ) ≤
      (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by
  have hbin := (add_pow (1 / 2 : ℝ) (1 : ℝ) (3 * M)).symm
  have h1 : ((1 / 2 : ℝ) + 1) ^ (3 * M) = (3 / 2 : ℝ) ^ (3 * M) := by ring
  rw [h1] at hbin
  have hle_sum :
      (∑ i ∈ Finset.range (M + 1), ((Nat.choose (3 * M) i : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ M ≤
        (3 / 2 : ℝ) ^ (3 * M) := by
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ Finset.range (M + 1), ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M
          ≤ ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
              ((Nat.choose (3 * M) i : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow_le : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ i :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hi_le
            calc
              ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M
                  ≤ ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i :=
                    mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
              _ = (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
                    ((Nat.choose (3 * M) i : ℕ) : ℝ) := by rw [one_pow]; ring
      _ ≤ ∑ i ∈ Finset.range (3 * M + 1), (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
              ((Nat.choose (3 * M) i : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : M + 1 ≤ 3 * M + 1)) (fun _ _ _ => by positivity)
      _ = (3 / 2 : ℝ) ^ (3 * M) := hbin
  have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ M)).mpr hle_sum
  push_cast at hdiv ⊢
  refine le_trans hdiv ?_
  have hpow2 : (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M) = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by
    calc
      (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M)
          = (2 : ℝ) ^ M * (((3 : ℝ) ^ 3 / (2 : ℝ) ^ 3) ^ M) := by rw [← div_pow, pow_mul]
      _ = ((2 : ℝ) * ((27 : ℝ) / (8 : ℝ))) ^ M := by rw [← mul_pow]; norm_num
      _ = ((27 : ℝ) / (32 : ℝ)) ^ M * (8 : ℝ) ^ M := by rw [← mul_pow]; norm_num
      _ = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
  calc
    (3 / 2 : ℝ) ^ (3 * M) / (1 / 2 : ℝ) ^ M = (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M) := by
      rw [div_eq_mul_inv, one_div, inv_pow, inv_inv]; ring
    _ = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := hpow2
    _ ≤ (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := le_rfl

private theorem syracuseValTuple_take (i k n : ℕ) (hik : i ≤ k) :
    (syracuseValTuple k n).take i = syracuseValTuple i n := by
  induction i generalizing k n with
  | zero => simp [syracuseValTuple]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [syracuseValTuple, List.take_succ_cons]
      congr 1
      exact ih k (syracuseStep n) (Nat.le_of_succ_le_succ hik)

private theorem syracuseValTuple_snoc_val2 (i n : ℕ) :
    syracuseValTuple (i + 1) n = syracuseValTuple i n ++ [val2 (3 * iterSyracuse i n + 1)] := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    change syracuseVal n :: syracuseValTuple (i + 1) (syracuseStep n) =
      syracuseVal n :: syracuseValTuple i (syracuseStep n) ++ [val2 (3 * iterSyracuse i (syracuseStep n) + 1)]
    rw [ih (syracuseStep n)]
    rfl

private theorem syracuse_overflow_mod_residue {i K : ℕ} (l₀ : List ℕ) (hl₀ : ∀ x ∈ l₀, 1 ≤ x)
    (hsum : l₀.sum ≤ K) :
    ∃ r₀ : ℕ, ∀ n : ℕ, n % 2 = 1 → syracuseValTuple i n = l₀ →
      K + 1 ≤ l₀.sum + val2 (3 * iterSyracuse i n + 1) →
      n % 2 ^ (K + 1) = r₀ % 2 ^ (K + 1) := by
  let d : ℕ := K + 1 - l₀.sum
  have hd : 1 ≤ d := by omega
  let l' : List ℕ := l₀ ++ [d]
  have hl' : ∀ x ∈ l', 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl₀ x h
    · simp only [List.mem_singleton] at h; subst h; exact hd
  obtain ⟨r₀, ⟨_, hr₀_odd, hr₀_tup⟩, _⟩ := exists_unique_syracuse_cylinder l' hl'
  refine ⟨r₀, fun n hn_odd hn_tup hge => ?_⟩
  have hn_len : l₀.length = i := by rw [← hn_tup, syracuseValTuple_length]
  have hr₀_l0 : syracuseValTuple i r₀ = l₀ := by
    have hi_le : i ≤ l'.length := by simp [l', hn_len]
    have htake := syracuseValTuple_take i l'.length r₀ hi_le
    rw [← htake, hr₀_tup]
    simp [l', hn_len]
  have hval_r₀ : val2 (3 * iterSyracuse i r₀ + 1) = d := by
    have hlast := syracuseValTuple_snoc_val2 i r₀
    have hlen' : l'.length = i + 1 := by simp [l', hn_len]
    rw [hlen'] at hr₀_tup
    rw [hr₀_tup, hr₀_l0] at hlast
    have hcons := List.append_cancel_left hlast.symm
    exact (List.cons.inj hcons).1
  have hd_dvd_r₀ : 2 ^ d ∣ 3 * iterSyracuse i r₀ + 1 := by
    rw [← hval_r₀]
    exact ⟨oddPart (3 * iterSyracuse i r₀ + 1), (two_pow_val2_mul_oddPart (3 * iterSyracuse i r₀ + 1) (by omega)).symm⟩
  have hd_dvd_n : 2 ^ d ∣ 3 * iterSyracuse i n + 1 := by
    have hd_le : d ≤ val2 (3 * iterSyracuse i n + 1) := by omega
    exact dvd_trans (Nat.pow_dvd_pow 2 hd_le)
      ⟨oddPart (3 * iterSyracuse i n + 1), (two_pow_val2_mul_oddPart (3 * iterSyracuse i n + 1) (by omega)).symm⟩
  have hsc_n := forward_syracuse_scaled_eq i n
  have hsc_r₀ := forward_syracuse_scaled_eq i r₀
  have hsum_r₀ : sumSyracuseVal i r₀ = l₀.sum := by rw [← syracuseValTuple_sum, hr₀_l0]
  have hsum_n : sumSyracuseVal i n = l₀.sum := by rw [← syracuseValTuple_sum, hn_tup]
  have hcongr_int : (2 ^ (K + 1) : ℤ) ∣
      (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ)) := by
    have hK_eq : l₀.sum + d = K + 1 := by dsimp [d]; omega
    have hpow_split : (2 : ℤ) ^ (K + 1) = (2 : ℤ) ^ l₀.sum * (2 : ℤ) ^ d := by
      rw [← pow_add, hK_eq]
    obtain ⟨kn, hkn⟩ := hd_dvd_n
    obtain ⟨kr, hkr⟩ := hd_dvd_r₀
    have hn_z : (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i n : ℤ) + 1) =
        (3 : ℤ) ^ (i + 1) * (n : ℤ) +
          3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
      have ha_z : (2 : ℤ) ^ l₀.sum * (iterSyracuse i n : ℤ) =
          (3 : ℤ) ^ i * (n : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ) := by
        exact_mod_cast (by rw [← hsum_n, ← hn_tup]; exact hsc_n)
      calc
        (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i n : ℤ) + 1)
            = 3 * ((2 : ℤ) ^ l₀.sum * (iterSyracuse i n : ℤ)) + (2 : ℤ) ^ l₀.sum := by ring
        _ = 3 * ((3 : ℤ) ^ i * (n : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ)) +
              (2 : ℤ) ^ l₀.sum := by rw [ha_z]
        _ = (3 : ℤ) ^ (i + 1) * (n : ℤ) +
              3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
          rw [pow_succ']; ring
    have hr_z : (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i r₀ : ℤ) + 1) =
        (3 : ℤ) ^ (i + 1) * (r₀ : ℤ) +
          3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
      have ha_z : (2 : ℤ) ^ l₀.sum * (iterSyracuse i r₀ : ℤ) =
          (3 : ℤ) ^ i * (r₀ : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ) := by
        exact_mod_cast (by rw [← hsum_r₀, ← hr₀_l0]; exact hsc_r₀)
      calc
        (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i r₀ : ℤ) + 1)
            = 3 * ((2 : ℤ) ^ l₀.sum * (iterSyracuse i r₀ : ℤ)) + (2 : ℤ) ^ l₀.sum := by ring
        _ = 3 * ((3 : ℤ) ^ i * (r₀ : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ)) +
              (2 : ℤ) ^ l₀.sum := by rw [ha_z]
        _ = (3 : ℤ) ^ (i + 1) * (r₀ : ℤ) +
              3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
          rw [pow_succ']; ring
    have hdiff : (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ)) =
        (2 : ℤ) ^ (K + 1) * ((kn : ℤ) - (kr : ℤ)) := by
      have hkn_z : (3 * (iterSyracuse i n : ℤ) + 1) = (2 : ℤ) ^ d * (kn : ℤ) := by exact_mod_cast hkn
      have hkr_z : (3 * (iterSyracuse i r₀ : ℤ) + 1) = (2 : ℤ) ^ d * (kr : ℤ) := by exact_mod_cast hkr
      calc
        (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ))
            = (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i n : ℤ) + 1) -
                (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i r₀ : ℤ) + 1) := by linarith
        _ = (2 : ℤ) ^ l₀.sum * ((2 : ℤ) ^ d * (kn : ℤ)) -
              (2 : ℤ) ^ l₀.sum * ((2 : ℤ) ^ d * (kr : ℤ)) := by rw [hkn_z, hkr_z]
        _ = (2 : ℤ) ^ (K + 1) * ((kn : ℤ) - (kr : ℤ)) := by rw [hpow_split]; ring
    exact ⟨(kn : ℤ) - (kr : ℤ), hdiff⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (K + 1)) ((3 : ℤ) ^ (i + 1)) := by
    exact_mod_cast (show Nat.Coprime (2 ^ (K + 1)) (3 ^ (i + 1)) from
      Nat.Coprime.pow _ _ (by decide))
  have hdvd_diff : (2 ^ (K + 1) : ℤ) ∣ (n : ℤ) - (r₀ : ℤ) :=
    hcop.dvd_of_dvd_mul_left hcongr_int
  exact Int.natCast_inj.mp (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_diff))

theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t a) ((s.biUnion t) \ t a) := disjoint_sdiff_self_right
    have hunion : t a ∪ s.biUnion t = t a ∪ ((s.biUnion t) \ t a) :=
      (Finset.union_sdiff_self_eq_union).symm
    have hsdiff : ∑ x ∈ (s.biUnion t) \ t a, f x ≤ ∑ x ∈ s.biUnion t, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => hf _)
    rw [hunion, Finset.sum_union hdisj]
    linarith

theorem oddShell_sumSyracuseVal_gt_le {a b m M_max : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : m ≤ M_max) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ sumSyracuseVal m n), (n : ℝ)⁻¹ ≤
      (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
        ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  let K : ℕ := 3 * M_max
  let GoodSub (i : ℕ) : Finset (Finset ℕ) := (Finset.range K).powersetCard i
  have hsurj : ∀ i ∈ Finset.range m, ∀ l₀ : List ℕ,
      l₀.length = i → (∀ x ∈ l₀, 1 ≤ x) → l₀.sum ≤ K →
      prefixSumSet 0 l₀ ∈ GoodSub i := by
    intro i _ l₀ hlen hl₀ hsum
    obtain ⟨hcard, hmem⟩ := prefixSumSet_spec 0 l₀ hl₀
    refine Finset.mem_powersetCard.mpr ⟨fun y hy => Finset.mem_range.mpr ?_, by rw [hcard, hlen]⟩
    have := (hmem y hy).2
    omega
  let rOfSub (i : ℕ) (S : Finset ℕ) : ℕ :=
    if h : ∃ l₀ : List ℕ, l₀.length = i ∧ (∀ x ∈ l₀, 1 ≤ x) ∧ l₀.sum ≤ K ∧ prefixSumSet 0 l₀ = S
    then Classical.choose (@syracuse_overflow_mod_residue i K
      (Classical.choose h) (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2.1)
    else 0
  let targetSet := (Finset.range m).sigma GoodSub
  let fib (p : (i : ℕ) × Finset ℕ) : Finset ℕ :=
    (Finset.Ico a b).filter (fun n => n % 2 ^ (K + 1) = rOfSub p.1 p.2 % 2 ^ (K + 1))
  have hcover :
      (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ K + 1 ≤ sumSyracuseVal m n) ⊆
        targetSet.biUnion fib := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, hn_gt⟩
    have hex : ∃ t : ℕ, t ≤ m ∧ K + 1 ≤ sumSyracuseVal t n := ⟨m, le_rfl, hn_gt⟩
    set t₀ : ℕ := Nat.find hex
    have ht₀_spec : t₀ ≤ m ∧ K + 1 ≤ sumSyracuseVal t₀ n := Nat.find_spec hex
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra h0
      have ht0 : t₀ = 0 := by omega
      have h0_sum : sumSyracuseVal 0 n = 0 := by rw [← syracuseValTuple_sum]; rfl
      have := ht₀_spec.2
      rw [ht0, h0_sum] at this
      omega
    let i : ℕ := t₀ - 1
    have hi_lt : i < m := by omega
    have hi_le_K : sumSyracuseVal i n ≤ K := by
      by_contra hgt
      have hmin := Nat.find_min hex (show i < t₀ by omega)
      exact hmin ⟨by omega, by omega⟩
    let l₀ : List ℕ := syracuseValTuple i n
    have hl₀_len : l₀.length = i := syracuseValTuple_length i n
    have hl₀_pos : ∀ x ∈ l₀, 1 ≤ x := syracuseValTuple_pos hn_odd
    have hl₀_sum : l₀.sum ≤ K := by dsimp [l₀]; rw [syracuseValTuple_sum]; exact hi_le_K
    have ht₀_sum : sumSyracuseVal t₀ n = l₀.sum + val2 (3 * iterSyracuse i n + 1) := by
      have ht_eq : t₀ = i + 1 := by omega
      rw [ht_eq, ← syracuseValTuple_sum, syracuseValTuple_succ_right, List.sum_append, List.sum_singleton]
      rfl
    have hmem_S : prefixSumSet 0 l₀ ∈ GoodSub i :=
      hsurj i (Finset.mem_range.mpr hi_lt) l₀ hl₀_len hl₀_pos hl₀_sum
    have hex_S : ∃ l' : List ℕ, l'.length = i ∧ (∀ x ∈ l', 1 ≤ x) ∧ l'.sum ≤ K ∧
        prefixSumSet 0 l' = prefixSumSet 0 l₀ := ⟨l₀, hl₀_len, hl₀_pos, hl₀_sum, rfl⟩
    have hl'_eq : Classical.choose hex_S = l₀ := by
      have hsp := Classical.choose_spec hex_S
      exact prefixSumSet_injOn 0 _ _ hsp.2.1 hl₀_pos hsp.2.2.2
    have hr_spec := Classical.choose_spec (@syracuse_overflow_mod_residue i K
      (Classical.choose hex_S) (Classical.choose_spec hex_S).2.1 (Classical.choose_spec hex_S).2.2.1)
    have hmod_n : n % 2 ^ (K + 1) = rOfSub i (prefixSumSet 0 l₀) % 2 ^ (K + 1) := by
      have hr_eq : rOfSub i (prefixSumSet 0 l₀) =
          Classical.choose (@syracuse_overflow_mod_residue i K
            (Classical.choose hex_S) (Classical.choose_spec hex_S).2.1 (Classical.choose_spec hex_S).2.2.1) := by
        dsimp [rOfSub]; exact dite_eq_left_of_eq_true (eq_true hex_S)
      rw [hr_eq]
      refine hr_spec n hn_odd ?_ ?_
      · rw [hl'_eq]
      · rw [hl'_eq, ← ht₀_sum]; exact ht₀_spec.2
    exact Finset.mem_biUnion.mpr ⟨⟨i, prefixSumSet 0 l₀⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi_lt, hmem_S⟩,
      Finset.mem_filter.mpr ⟨hn_ico, hmod_n⟩⟩
  have hQ_pos : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow _ 2 (by decide)
  have hfib_le : ∀ p ∈ targetSet, ∑ n ∈ fib p, (n : ℝ)⁻¹ ≤
      (1 / (2 ^ (K + 1) : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) := by
    intro p _
    simpa using sum_mod_step_inv_le ha hab hQ_pos (rOfSub p.1 p.2)
  have hcard_bd : (targetSet.card : ℝ) ≤ (m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K := by
    have hcard_eq : targetSet.card = ∑ i ∈ Finset.range m, (GoodSub i).card := by
      simp [targetSet, Finset.card_sigma]
    have hsub_le : ∑ i ∈ Finset.range m, (GoodSub i).card ≤ m * ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
      calc
        ∑ i ∈ Finset.range m, (GoodSub i).card
            = ∑ i ∈ Finset.range m, Nat.choose K i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [GoodSub, Finset.card_powersetCard, Finset.card_range]
        _ ≤ ∑ _i ∈ Finset.range m, ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt := Finset.mem_range.mp hi
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = m * ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
              simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hcast : (targetSet.card : ℝ) ≤ (m : ℝ) * ((∑ j ∈ Finset.range (M_max + 1), Nat.choose (3 * M_max) j : ℕ) : ℝ) := by
      rw [hcard_eq]
      exact_mod_cast hsub_le
    refine le_trans hcast ?_
    calc
      (m : ℝ) * ((∑ j ∈ Finset.range (M_max + 1), Nat.choose (3 * M_max) j : ℕ) : ℝ)
          ≤ (m : ℝ) * ((27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ (3 * M_max)) :=
            mul_le_mul_of_nonneg_left (sum_choose_three_mul_le M_max) (Nat.cast_nonneg _)
      _ = (m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K := by rw [← mul_assoc]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast hab))
  have hterm_nn : 0 ≤ (1 / (2 ^ (K + 1) : ℝ)) *
      (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) := by positivity
  calc
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ sumSyracuseVal m n), (n : ℝ)⁻¹
        ≤ ∑ n ∈ targetSet.biUnion fib, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ p ∈ targetSet, ∑ n ∈ fib p, (n : ℝ)⁻¹ :=
          sum_biUnion_le_of_nonneg targetSet fib (fun n => (n : ℝ)⁻¹)
            (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ _p ∈ targetSet, (1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum hfib_le
    _ = (targetSet.card : ℝ) * ((1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K) * ((1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_bd hterm_nn
    _ = (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
          have hpowK1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ']
          have hne : (2 : ℝ) ^ K ≠ 0 := by positivity
          have hK_eq : K = 3 * M_max := rfl
          rw [← hK_eq, hpowK1]
          field_simp [hne, ha_pos.ne']

theorem one_add_inv_le_exp_neg_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 + ε)⁻¹ ≤ Real.exp (-(ε / 2)) := by
  have hpos_e : 0 < 1 + ε := by linarith
  have hhalf_pos : 0 < 1 - ε / 2 := by linarith
  have hexp_ge : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    have := Real.add_one_le_exp (-(ε / 2))
    linarith
  have hexp_inv : Real.exp (ε / 2) ≤ (1 - ε / 2)⁻¹ := by
    have hinv_le := inv_anti₀ hhalf_pos hexp_ge
    rwa [Real.exp_neg, inv_inv] at hinv_le
  have hpoly : (1 - ε / 2)⁻¹ ≤ 1 + ε := by
    rw [inv_le_iff_one_le_mul₀ hhalf_pos]
    nlinarith
  have hexp_le : Real.exp (ε / 2) ≤ 1 + ε := le_trans hexp_inv hpoly
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hexp_le

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageCylinderChernoff.lean | Approved | 2026-12-07 -/
