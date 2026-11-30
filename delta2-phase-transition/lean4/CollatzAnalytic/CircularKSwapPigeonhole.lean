import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import CollatzAnalytic.QuasiBalancedKSwap

/-!
# Circular Pigeonhole Cut-Rotation & Periodic Circular `k`-Swap Cycle Obstructions

Provides:
1. **`exists_gap_ge_ceil_div` & `sum_circularGap_eq_S`:** Discrete pigeonhole (`⌈S / k⌉`) and
   circular gap telescoping for `k ≥ 1` disjoint length-2 adjacent swaps on `ℤ / S ℤ` (`2 * k ≤ S`).
2. **`circular_k_swap_pigeonhole_rotation`:** Selects the circular starter immediately after a gap
   of size `≥ (S + k - 1) / k`, yielding linear swap positions `p 0 = 0 < p 1 < ... < p (k - 1) ≤ W`
   with `W := (k - 1) * S / k` and `W + 1 < S` for every `2 * k ≤ S`, `k ≥ 1` (including `S = 2 * k`).
3. **`onesTotal_shift_periodic` & `hasUpperDiscrepancy_shift_periodic`:** Periodicity invariance of
   weight (`onesTotal S`) and interval upper discrepancy (`HasUpperDiscrepancy S A (2 * D₀ + 1)`).
4. **`no_periodic_circular_k_swap_cycle` & `no_periodic_circular_k_swap_cycle_unconditional`:**
   End-to-end elimination of any periodic Collatz trajectory whose parity word differs from a
   cyclic shift by `k ≥ 1` disjoint circular swaps.
-/

namespace CollatzAnalytic.CircularKSwapPigeonhole

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.QuasiBalancedKSwap

/-!
## 1. Ceiling-Division Pigeonhole on `Fin k`
-/

/-- Exact `ℕ` identity connecting ceiling subtraction to `(k - 1) * S / k`:
for `1 ≤ k` and any `g ≤ S` with `(S + k - 1) / k ≤ g`, `S - g ≤ (k - 1) * S / k`. -/
lemma sub_le_mul_pred_div {S k g : ℕ} (hk : 1 ≤ k) (_hgS : g ≤ S)
    (hg_ceil : (S + k - 1) / k ≤ g) :
    S - g ≤ (k - 1) * S / k := by
  rw [Nat.le_div_iff_mul_le hk]
  have h_div_lt : S + k - 1 < (g + 1) * k := by
    by_contra h_ge
    push Not at h_ge
    have h_le : g + 1 ≤ (S + k - 1) / k := (Nat.le_div_iff_mul_le hk).mpr h_ge
    omega
  have hS_le_gk : S ≤ g * k := by
    rw [add_mul, one_mul] at h_div_lt
    omega
  calc
    (S - g) * k = k * S - g * k := by rw [Nat.sub_mul, mul_comm S k]
    _ ≤ k * S - S := Nat.sub_le_sub_left hS_le_gk (k * S)
    _ = (k - 1) * S := by rw [Nat.sub_mul, one_mul]

/-- **Discrete Pigeonhole Principle (`⌈S / k⌉`):**
if `1 ≤ k` and `∑ i : Fin k, g i = S`, there exists `iStar : Fin k` with `(S + k - 1) / k ≤ g iStar`. -/
theorem exists_gap_ge_ceil_div {k S : ℕ} (hk : 1 ≤ k) (g : Fin k → ℕ)
    (h_sum : ∑ i : Fin k, g i = S) :
    ∃ iStar : Fin k, (S + k - 1) / k ≤ g iStar := by
  by_contra h_all_lt
  push Not at h_all_lt
  set c := (S + k - 1) / k
  have i0 : Fin k := ⟨0, hk⟩
  have hc_pos : 1 ≤ c := by
    have := h_all_lt i0
    omega
  have h_each : ∀ i ∈ (Finset.univ : Finset (Fin k)), g i ≤ c - 1 := by
    intro i _
    have := h_all_lt i
    omega
  have h_sum_le : S ≤ k * (c - 1) := by
    calc
      S = ∑ i : Fin k, g i := h_sum.symm
      _ ≤ (Finset.univ : Finset (Fin k)).card • (c - 1) :=
          Finset.sum_le_card_nsmul Finset.univ _ _ h_each
      _ = k * (c - 1) := by simp
  have h_kc : k * c ≤ S + k - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_le_self (S + k - 1) k
  have hS_pos : 1 ≤ S := by
    by_contra hS0
    have hSz : S = 0 := by omega
    subst hSz
    have hc0 : c = 0 := by
      dsimp [c]
      rw [zero_add]
      exact Nat.div_eq_of_lt (by omega)
    omega
  have hmul_sub : k * (c - 1) = k * c - k := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-!
## 2. Sorted Circular Swap Starters & Exact Gap-Sum Telescoping
-/

/-- Package of `k ≥ 1` disjoint length-2 swap starters in sorted circular order on `0 .. S - 1`. -/
structure SortedCircularSwaps (k S : ℕ) (q : ℕ → ℕ) : Prop where
  hk : 1 ≤ k
  hq_lt_S : ∀ i < k, q i < S
  hq_sep : ∀ i, i + 1 < k → q i + 2 ≤ q (i + 1)
  hq_wrap : q (k - 1) + 2 ≤ S + q 0

/-- Forward circular gap following starter `i < k`. -/
def circularGap (k S : ℕ) (q : ℕ → ℕ) (i : Fin k) : ℕ :=
  if _ : i.val + 1 < k then q (i.val + 1) - q i.val
  else S + q 0 - q (k - 1)

lemma sorted_swaps_mono {k S : ℕ} {q : ℕ → ℕ} (h : SortedCircularSwaps k S q) :
    ∀ {i j : ℕ}, i ≤ j → j < k → q i + 2 * (j - i) ≤ q j := by
  intro i j hij hjk
  induction hij with
  | refl => simp
  | @step m hm ih =>
    have hm_lt : m < k := lt_trans (Nat.lt_succ_self m) hjk
    have h1 := ih hm_lt
    have h2 := h.hq_sep m hjk
    simp only [Nat.succ_eq_add_one] at h1 ⊢
    omega

/-- Disjointness of `k` length-2 blocks implies `2 * k ≤ S` and every gap is `≥ 2`. -/
lemma two_mul_k_le_S_and_gap_ge_two {k S : ℕ} {q : ℕ → ℕ} (h : SortedCircularSwaps k S q) :
    2 * k ≤ S ∧ ∀ i : Fin k, 2 ≤ circularGap k S q i := by
  have hk := h.hk
  have h_span := sorted_swaps_mono h (Nat.zero_le (k - 1)) (by omega : k - 1 < k)
  have h_wrap := h.hq_wrap
  constructor
  · omega
  · intro i
    unfold circularGap
    split_ifs with hi
    · have := h.hq_sep i.val hi
      omega
    · omega

/-- Telescoping sum of `circularGap` around `Fin k` equals `S`. -/
lemma sum_circularGap_eq_S {k S : ℕ} {q : ℕ → ℕ} (h : SortedCircularSwaps k S q) :
    ∑ i : Fin k, circularGap k S q i = S := by
  have hk := h.hk
  have hk_eq : k = (k - 1) + 1 := by omega
  let g_nat : ℕ → ℕ := fun j => if j + 1 < k then q (j + 1) - q j else S + q 0 - q (k - 1)
  have h_cg : ∀ i : Fin k, circularGap k S q i = g_nat i.val := fun i => by
    simp [circularGap, g_nat]
  simp_rw [h_cg, Fin.sum_univ_eq_sum_range]
  have h_pref : ∀ n ≤ k - 1, (∑ j ∈ Finset.range n, g_nat j) + q 0 = q n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n + 1 < k := by omega
      rw [Finset.sum_range_succ]
      have h_gn : g_nat n = q (n + 1) - q n := by simp [g_nat, hn_lt]
      have h_le : q n ≤ q (n + 1) := by
        have := h.hq_sep n hn_lt
        omega
      have ih_n := ih (by omega)
      omega
  conv_lhs => rw [hk_eq, Finset.sum_range_succ]
  have h_last : g_nat (k - 1) = S + q 0 - q (k - 1) := by
    have : ¬ ((k - 1) + 1 < k) := by omega
    simp [g_nat, this]
  have h_init := h_pref (k - 1) le_rfl
  have hq_le : q (k - 1) ≤ S + q 0 := by
    have := h.hq_wrap
    omega
  omega

/-!
## 3. Circular Pigeonhole Rotation Theorem (`W = (k - 1) * S / k`, `W + 1 < S`)
-/

/-- Rotating the circle by `t₀ := q ((iStar + 1) % k)` produces linear swap positions `p 0 .. p (k - 1)`
    satisfying `p 0 = 0`, `p j + 1 < p (j + 1)`, `p (k - 1) ≤ (k - 1) * S / k`, and `W + 1 < S`
    for ALL `S ≥ 2 * k`, `k ≥ 1` (including the `S = 2 * k` boundary case). -/
theorem circular_k_swap_pigeonhole_rotation
    {k S : ℕ} {q : ℕ → ℕ} (hsw : SortedCircularSwaps k S q) :
    let W := (k - 1) * S / k
    ∃ (t₀ : ℕ) (iStar : Fin k) (p : ℕ → ℕ),
      t₀ < S ∧
      W + 1 < S ∧
      p 0 = 0 ∧
      (∀ j, j + 1 < k → p j + 1 < p (j + 1)) ∧
      p (k - 1) ≤ W ∧
      (∀ j < k, (t₀ + p j) % S = q ((iStar.val + 1 + j) % k)) := by
  intro W
  have hk := hsw.hk
  obtain ⟨h2k_le_S, h_gap_ge2⟩ := two_mul_k_le_S_and_gap_ge_two hsw
  have h_sum := sum_circularGap_eq_S hsw
  obtain ⟨iStar, hiStar_ceil⟩ := exists_gap_ge_ceil_div hk (circularGap k S q) h_sum
  set gStar := circularGap k S q iStar
  have hgStar_ge2 : 2 ≤ gStar := h_gap_ge2 iStar
  have hgStar_le_S : gStar ≤ S := by
    rw [← h_sum]
    exact Finset.single_le_sum (f := circularGap k S q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ iStar)
  have hW_lt : W + 1 < S := by
    have hS2 : 2 ≤ S := by omega
    have hW_lt_S1 : (k - 1) * S / k < S - 1 := by
      rw [Nat.div_lt_iff_lt_mul hk]
      have h_lhs : (k - 1) * S = k * S - S := by rw [Nat.sub_mul, one_mul]
      have h_rhs : (S - 1) * k = k * S - k := by rw [Nat.sub_mul, one_mul, mul_comm S k]
      have hkS_ge_S : S ≤ k * S := Nat.le_mul_of_pos_left S hk
      have hkS_ge_k : k ≤ k * S := Nat.le_mul_of_pos_right k (by omega)
      omega
    omega
  set r₀ := (iStar.val + 1) % k
  have hr₀_lt : r₀ < k := Nat.mod_lt _ hk
  set t₀ := q r₀
  have ht₀_lt : t₀ < S := hsw.hq_lt_S r₀ hr₀_lt
  let p : ℕ → ℕ := fun j =>
    if r₀ + j < k then q (r₀ + j) - q r₀
    else S + q (r₀ + j - k) - q r₀
  have hp0 : p 0 = 0 := by simp [p, hr₀_lt]
  have hp_sep : ∀ j, j + 1 < k → p j + 1 < p (j + 1) := by
    intro j hj
    dsimp [p]
    split_ifs with h1 h2 h2
    · have h_le0 : q r₀ ≤ q (r₀ + j) := by
        have := sorted_swaps_mono hsw (Nat.le_add_right r₀ j) h1
        omega
      have h_s := hsw.hq_sep (r₀ + j) (by omega)
      rw [Nat.add_assoc] at h_s
      omega
    · have h_top : r₀ + j = k - 1 := by omega
      have h_bot : r₀ + (j + 1) - k = 0 := by omega
      rw [h_top, h_bot]
      have h_le0 : q r₀ ≤ q (k - 1) := by
        have := sorted_swaps_mono hsw (by omega : r₀ ≤ k - 1) (by omega)
        omega
      have h_w := hsw.hq_wrap
      omega
    · omega
    · have hm_lt : (r₀ + j - k) + 1 < k := by omega
      have h_eq_m1 : r₀ + (j + 1) - k = (r₀ + j - k) + 1 := by omega
      rw [h_eq_m1]
      have h_s := hsw.hq_sep (r₀ + j - k) hm_lt
      have hq_lt := hsw.hq_lt_S r₀ hr₀_lt
      omega
  have hp_last_eq : p (k - 1) = S - gStar := by
    dsimp [p, gStar, circularGap]
    by_cases hi_last : iStar.val + 1 < k
    · have hr₀_eq : r₀ = iStar.val + 1 := Nat.mod_eq_of_lt hi_last
      have h_not_lt : ¬ (r₀ + (k - 1) < k) := by omega
      have h_idx : r₀ + (k - 1) - k = iStar.val := by omega
      split_ifs
      rw [h_idx, hr₀_eq]
      have h_ord : q iStar.val ≤ q (iStar.val + 1) := by
        have := hsw.hq_sep iStar.val hi_last
        omega
      have hq_S : q (iStar.val + 1) < S := hsw.hq_lt_S _ hi_last
      omega
    · have hi_eq : iStar.val = k - 1 := by
        have := iStar.isLt
        omega
      have hr₀_zero : r₀ = 0 := by
        dsimp [r₀]
        rw [show iStar.val + 1 = k by omega, Nat.mod_self]
      have h_lt : r₀ + (k - 1) < k := by omega
      split_ifs
      rw [hr₀_zero, zero_add]
      have h_ord : q 0 ≤ q (k - 1) := by
        have := sorted_swaps_mono hsw (Nat.zero_le (k - 1)) (by omega)
        omega
      have h_w := hsw.hq_wrap
      omega
  have hp_top : p (k - 1) ≤ W := by
    rw [hp_last_eq]
    exact sub_le_mul_pred_div hk hgStar_le_S hiStar_ceil
  have hp_mod : ∀ j < k, (t₀ + p j) % S = q ((iStar.val + 1 + j) % k) := by
    intro j hj
    have h_mod_k : (iStar.val + 1 + j) % k = (r₀ + j) % k := by
      dsimp [r₀]
      rw [Nat.mod_add_mod]
    rw [h_mod_k]
    dsimp [t₀, p]
    split_ifs with h1
    · have h_le : q r₀ ≤ q (r₀ + j) := by
        have := sorted_swaps_mono hsw (Nat.le_add_right r₀ j) h1
        omega
      have hq_lt : q (r₀ + j) < S := hsw.hq_lt_S _ h1
      rw [Nat.mod_eq_of_lt h1, show q r₀ + (q (r₀ + j) - q r₀) = q (r₀ + j) by omega,
          Nat.mod_eq_of_lt hq_lt]
    · have h_sub_lt : r₀ + j - k < k := by omega
      have h_mod_eq : (r₀ + j) % k = r₀ + j - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h_sub_lt]
      have hq_m_lt : q (r₀ + j - k) < S := hsw.hq_lt_S _ h_sub_lt
      rw [h_mod_eq, show q r₀ + (S + q (r₀ + j - k) - q r₀) = q (r₀ + j - k) + S by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq_m_lt]
  exact ⟨t₀, iStar, p, ht₀_lt, hW_lt, hp0, hp_sep, hp_top, hp_mod⟩

/-!
## 4. Periodic Word Shift Invariance (`onesTotal` & `HasUpperDiscrepancy`)
-/

private lemma per_mod_eq {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ n, w (n + S) = w n) :
    ∀ n, w n = w (n % S) := by
  intro n
  have h_mul : ∀ c r, w (r + c * S) = w r := by
    intro c r
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, ← add_assoc, h_per, ih]
  conv_lhs => rw [← Nat.div_add_mod n S, mul_comm, add_comm]
  exact h_mul (n / S) (n % S)

/-- Shifting a periodic parity word by `t₀ < S` preserves `onesTotal S`. -/
lemma onesTotal_shift_periodic {S t₀ : ℕ} (ht₀ : t₀ < S) {w : ℕ → Bool}
    (h_per : ∀ n, w (n + S) = w n) :
    onesTotal S (fun n => w (t₀ + n)) = onesTotal S w := by
  unfold onesTotal
  have h_part_src : Finset.range S = Finset.range (S - t₀) ∪ Finset.Ico (S - t₀) S := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have h_disj_src : Disjoint (Finset.range (S - t₀)) (Finset.Ico (S - t₀) S) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
    omega
  have h_part_dst : Finset.range S = Finset.Ico t₀ S ∪ Finset.range t₀ := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have h_disj_dst : Disjoint (Finset.Ico t₀ S) (Finset.range t₀) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ico, Finset.mem_range] at hi1 hi2
    omega
  have h_img1 :
      ((Finset.range (S - t₀)).filter (fun i => w (t₀ + i) = true)).card =
      ((Finset.Ico t₀ S).filter (fun i => w i = true)).card := by
    have hinj : Function.Injective (fun i => t₀ + i) := fun _ _ h => Nat.add_left_cancel h
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨hi, hwi⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hwi⟩
    · rintro ⟨⟨hj1, hj2⟩, hwj⟩
      exact ⟨j - t₀, ⟨by omega, by rwa [show t₀ + (j - t₀) = j by omega]⟩, by omega⟩
  have h_img2 :
      ((Finset.Ico (S - t₀) S).filter (fun i => w (t₀ + i) = true)).card =
      ((Finset.range t₀).filter (fun i => w i = true)).card := by
    have hinj : Set.InjOn (fun i => t₀ + i - S)
        ↑((Finset.Ico (S - t₀) S).filter (fun i => w (t₀ + i) = true)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
      dsimp only at hxy
      omega
    rw [← Finset.card_image_of_injOn hinj]
    congr 1
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨⟨hi1, hi2⟩, hwi⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      rwa [show t₀ + i = (t₀ + i - S) + S by omega, h_per] at hwi
    · rintro ⟨hj, hwj⟩
      refine ⟨j + S - t₀, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rwa [show t₀ + (j + S - t₀) = j + S by omega, h_per]
  conv_lhs => rw [h_part_src, Finset.filter_union,
      Finset.card_union_of_disjoint (h_disj_src.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      h_img1, h_img2]
  conv_rhs => rw [h_part_dst, Finset.filter_union,
      Finset.card_union_of_disjoint (h_disj_dst.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- Shifting an `S`-periodic parity word by `t₀ < S` preserves `HasUpperDiscrepancy` up to
    `2 * D₀ + 1` (since any linear sub-interval splits across at most one period boundary). -/
lemma hasUpperDiscrepancy_shift_periodic {S A D₀ t₀ : ℕ} (ht₀ : t₀ < S) {w : ℕ → Bool}
    (h_per : ∀ n, w (n + S) = w n)
    (h_disc : HasUpperDiscrepancy S A D₀ w) :
    HasUpperDiscrepancy S A (2 * D₀ + 1) (fun n => w (t₀ + n)) := by
  intro a b hab hbS
  dsimp only
  rcases le_or_gt (t₀ + b) S with h_low | h_wrap
  · have h_eq : ((Finset.Ioo a b).filter (fun i => w (t₀ + i) = true)).card =
        ((Finset.Ioo (t₀ + a) (t₀ + b)).filter (fun i => w i = true)).card := by
      have hinj : Function.Injective (fun i => t₀ + i) := fun _ _ h => Nat.add_left_cancel h
      rw [← Finset.card_image_of_injective _ hinj]
      congr 1
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨i, ⟨⟨hi1, hi2⟩, hwi⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, hwi⟩
      · rintro ⟨⟨hj1, hj2⟩, hwj⟩
        exact ⟨j - t₀, ⟨⟨by omega, by omega⟩, by rwa [show t₀ + (j - t₀) = j by omega]⟩, by omega⟩
    have h_bd := h_disc (t₀ + a) (t₀ + b) (by omega) h_low
    rw [show t₀ + b - (t₀ + a) = b - a by omega] at h_bd
    rw [h_eq]
    have h_ext : D₀ * S ≤ (2 * D₀ + 1) * S := Nat.mul_le_mul_right S (by omega)
    omega
  · rcases le_or_gt S (t₀ + a) with h_hi | h_split
    · have h_eq : ((Finset.Ioo a b).filter (fun i => w (t₀ + i) = true)).card =
          ((Finset.Ioo (t₀ + a - S) (t₀ + b - S)).filter (fun i => w i = true)).card := by
        have hinj : Set.InjOn (fun i => t₀ + i - S)
            ↑((Finset.Ioo a b).filter (fun i => w (t₀ + i) = true)) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx hy
          dsimp only at hxy
          omega
        rw [← Finset.card_image_of_injOn hinj]
        congr 1
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨i, ⟨⟨hi1, hi2⟩, hwi⟩, rfl⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rwa [show t₀ + i = (t₀ + i - S) + S by omega, h_per] at hwi
        · rintro ⟨⟨hj1, hj2⟩, hwj⟩
          refine ⟨j + S - t₀, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          rwa [show t₀ + (j + S - t₀) = j + S by omega, h_per]
      have h_bd := h_disc (t₀ + a - S) (t₀ + b - S) (by omega) (by omega)
      rw [show t₀ + b - S - (t₀ + a - S) = b - a by omega] at h_bd
      rw [h_eq]
      have h_ext : D₀ * S ≤ (2 * D₀ + 1) * S := Nat.mul_le_mul_right S (by omega)
      omega
    · set m := S - t₀
      have hm_mem : a < m ∧ m < b := by omega
      have h_part : Finset.Ioo a b = Finset.Ioo a m ∪ insert m (Finset.Ioo m b) := by
        ext i
        simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_insert]
        omega
      have h_disj1 : Disjoint (Finset.Ioo a m) (insert m (Finset.Ioo m b)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Ioo, Finset.mem_insert] at hi1 hi2
        omega
      have h_disj2 : m ∉ (Finset.Ioo m b).filter (fun i => w (t₀ + i) = true) := by simp
      have h_card_split :
          ((Finset.Ioo a b).filter (fun i => w (t₀ + i) = true)).card ≤
            ((Finset.Ioo a m).filter (fun i => w (t₀ + i) = true)).card + 1 +
            ((Finset.Ioo m b).filter (fun i => w (t₀ + i) = true)).card := by
        rw [h_part, Finset.filter_union,
            Finset.card_union_of_disjoint (h_disj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem h_disj2]
          omega
        · omega
      have h_c1 : ((Finset.Ioo a m).filter (fun i => w (t₀ + i) = true)).card =
          ((Finset.Ioo (t₀ + a) S).filter (fun i => w i = true)).card := by
        have hinj : Function.Injective (fun i => t₀ + i) := fun _ _ h => Nat.add_left_cancel h
        rw [← Finset.card_image_of_injective _ hinj]
        congr 1
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨i, ⟨⟨hi1, hi2⟩, hwi⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, hwi⟩
        · rintro ⟨⟨hj1, hj2⟩, hwj⟩
          exact ⟨j - t₀, ⟨⟨by omega, by omega⟩, by rwa [show t₀ + (j - t₀) = j by omega]⟩, by omega⟩
      have h_c2 : ((Finset.Ioo m b).filter (fun i => w (t₀ + i) = true)).card =
          ((Finset.Ioo 0 (t₀ + b - S)).filter (fun i => w i = true)).card := by
        have hinj : Set.InjOn (fun i => t₀ + i - S)
            ↑((Finset.Ioo m b).filter (fun i => w (t₀ + i) = true)) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx hy
          dsimp only at hxy
          omega
        rw [← Finset.card_image_of_injOn hinj]
        congr 1
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨i, ⟨⟨hi1, hi2⟩, hwi⟩, rfl⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rwa [show t₀ + i = (t₀ + i - S) + S by omega, h_per] at hwi
        · rintro ⟨⟨hj1, hj2⟩, hwj⟩
          refine ⟨j + S - t₀, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          rwa [show t₀ + (j + S - t₀) = j + S by omega, h_per]
      have h_bd1 := h_disc (t₀ + a) S h_split le_rfl
      have h_bd2 := h_disc 0 (t₀ + b - S) (by omega) (by omega)
      rw [Nat.sub_zero] at h_bd2
      rw [h_c1] at h_card_split
      rw [h_c2] at h_card_split
      have h_mul_card := Nat.mul_le_mul_right S h_card_split
      rw [Nat.add_mul, Nat.add_mul, one_mul] at h_mul_card
      have h_len : (S - (t₀ + a)) * A + (t₀ + b - S) * A = (b - a) * A := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have h_S_dist : 2 * (D₀ * S) + S = (2 * D₀ + 1) * S := by ring
      omega

/-!
## 5. End-to-End Periodic Circular `k`-Swap Collatz Cycle Exclusion
-/

/-- Two `S`-periodic parity words `w, w' : ℕ → Bool` differ by `k ≥ 1` disjoint circular
adjacent swaps `10 ↔ 01` at sorted circular starters `q 0 < q 1 < ... < q (k - 1) < S`. -/
structure IsCircularKSwap (S k : ℕ) (q : ℕ → ℕ) (w w' : ℕ → Bool) : Prop where
  hsw : SortedCircularSwaps k S q
  h_per_w : ∀ n, w (n + S) = w n
  h_per_w' : ∀ n, w' (n + S) = w' n
  h_agree : ∀ n < S, (∀ i < k, n ≠ q i ∧ n ≠ (q i + 1) % S) → w' n = w n
  h_swap : ∀ i < k,
    (w (q i) = true ∧ w (q i + 1) = false ∧ w' (q i) = false ∧ w' (q i + 1) = true) ∨
    (w (q i) = false ∧ w (q i + 1) = true ∧ w' (q i) = true ∧ w' (q i + 1) = false)

private lemma add_one_mod_of_mod_eq {a b S : ℕ} (h : a % S = b) : (a + 1) % S = (b + 1) % S := by
  rw [Nat.add_mod a 1 S, h, Nat.add_mod_mod]

private lemma wordC_congr {S : ℕ} {u v : ℕ → Bool} (h_eq : ∀ n < S, u n = v n) :
    wordC S u = wordC S v := by
  unfold wordC
  apply Finset.sum_congr rfl
  intro n hn
  have hnS : n < S := Finset.mem_range.mp hn
  have h_oa : onesAfter S u n = onesAfter S v n := by
    unfold onesAfter
    congr 1
    apply Finset.filter_congr
    intro j hj
    have hjS : j < S := (Finset.mem_Ioo.mp hj).2
    rw [h_eq j hjS]
  rw [h_eq n hnS, h_oa]

private lemma periodic_circular_k_swap_reduction
    (S k r : ℕ) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r))) :
    let W := (k - 1) * S / k
    ∃ (A : ℕ) (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool)) (xu xv : ℕ),
      1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ W + 1 < S ∧
      A = onesTotal S (f 0) ∧
      A = onesTotal S w ∧
      p 0 = 0 ∧ (∀ j, j + 1 < k → p j + 1 < p (j + 1)) ∧ p (k - 1) ≤ W ∧
      (∀ j < k, IsSingleAdjSwapOn S (p j) (f j) (f (j + 1))) ∧
      ((2 ^ S - 3 ^ A) * xu = wordC S (f 0)) ∧
      ((2 ^ S - 3 ^ A) * xv = wordC S (f k)) ∧
      (∀ D₀, HasUpperDiscrepancy S A D₀ w → HasUpperDiscrepancy S A (2 * D₀ + 1) (f 0)) := by
  classical
  intro W
  set w' : ℕ → Bool := fun n => w (n + r)
  obtain ⟨t₀, iStar, p, ht₀_lt, hW_lt, hp0, hp_sep, hp_top, hp_mod⟩ :=
    circular_k_swap_pigeonhole_rotation hcsw.hsw
  have hk : 1 ≤ k := hcsw.hsw.hk
  have hS1 : 1 ≤ S := by omega
  have hp_mono : ∀ {a b : ℕ}, a < b → b < k → p a + 1 < p b := by
    intro a b hab hbk
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | ham
      · exact hp_sep a hbk
      · have hm_lt : m < k := lt_trans (Nat.lt_succ_self m) hbk
        have h1 := ih ham hm_lt
        have h2 := hp_sep m hbk
        omega
  have hp_lt_S : ∀ j < k, p j + 1 < S := by
    intro j hj
    rcases eq_or_lt_of_le (by omega : j ≤ k - 1) with rfl | hj_lt
    · omega
    · have := hp_mono hj_lt (by omega : k - 1 < k)
      omega
  let f : ℕ → (ℕ → Bool) := fun m n =>
    if ∃ j ∈ Finset.range (min m k), n = p j ∨ n = p j + 1 then w' (t₀ + n) else w (t₀ + n)
  have hf0 : f 0 = fun n => w (t₀ + n) := by
    ext n
    simp [f]
  have h_swaps : ∀ m < k, IsSingleAdjSwapOn S (p m) (f m) (f (m + 1)) := by
    intro m hm
    refine ⟨hp_lt_S m hm, ?_, ?_⟩
    · intro n _ hn_pm hn_pm1
      dsimp [f]
      have h_eq_cond :
          (∃ j ∈ Finset.range (min (m + 1) k), n = p j ∨ n = p j + 1) ↔
          (∃ j ∈ Finset.range (min m k), n = p j ∨ n = p j + 1) := by
        rw [Nat.min_eq_left (by omega : m + 1 ≤ k), Nat.min_eq_left (by omega : m ≤ k)]
        constructor
        · rintro ⟨j, hj, hjn⟩
          simp only [Finset.mem_range] at hj
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjm
          · rcases hjn with h | h <;> contradiction
          · exact ⟨j, Finset.mem_range.mpr hjm, hjn⟩
        · rintro ⟨j, hj, hjn⟩
          simp only [Finset.mem_range] at hj
          exact ⟨j, Finset.mem_range.mpr (by omega), hjn⟩
      simp only [h_eq_cond]
    · have h_not_before : ∀ e : ℕ, e = p m ∨ e = p m + 1 →
          ¬ (∃ j ∈ Finset.range (min m k), e = p j ∨ e = p j + 1) := by
        intro e he ⟨j, hj, hje⟩
        simp only [Finset.mem_range] at hj
        have hjm : j < m := by omega
        have h_ord := hp_mono hjm hm
        omega
      have hfm0 : f m (p m) = w (t₀ + p m) := by
        dsimp [f]
        simp only [h_not_before (p m) (Or.inl rfl), ↓reduceIte]
      have hfm1 : f m (p m + 1) = w (t₀ + (p m + 1)) := by
        dsimp [f]
        simp only [h_not_before (p m + 1) (Or.inr rfl), ↓reduceIte]
      have hfmp0 : f (m + 1) (p m) = w' (t₀ + p m) := by
        dsimp [f]
        simp only [ite_eq_left_iff]
        intro hnot
        exfalso
        exact hnot ⟨m, Finset.mem_range.mpr (by omega), Or.inl rfl⟩
      have hfmp1 : f (m + 1) (p m + 1) = w' (t₀ + (p m + 1)) := by
        dsimp [f]
        simp only [ite_eq_left_iff]
        intro hnot
        exfalso
        exact hnot ⟨m, Finset.mem_range.mpr (by omega), Or.inr rfl⟩
      set i := (iStar.val + 1 + m) % k
      have hi_lt : i < k := Nat.mod_lt _ hk
      have h_mod0 : (t₀ + p m) % S = q i := hp_mod m hm
      have h_pw0 : w (t₀ + p m) = w (q i) := by
        rw [per_mod_eq hS1 w hcsw.h_per_w (t₀ + p m), h_mod0]
      have h_pw'0 : w' (t₀ + p m) = w' (q i) := by
        rw [per_mod_eq hS1 w' hcsw.h_per_w' (t₀ + p m), h_mod0]
      have h_pw1 : w (t₀ + (p m + 1)) = w (q i + 1) := by
        have h_add : t₀ + (p m + 1) = (t₀ + p m) + 1 := by omega
        rw [h_add, per_mod_eq hS1 w hcsw.h_per_w ((t₀ + p m) + 1), add_one_mod_of_mod_eq h_mod0]
        symm
        exact per_mod_eq hS1 w hcsw.h_per_w (q i + 1)
      have h_pw'1 : w' (t₀ + (p m + 1)) = w' (q i + 1) := by
        have h_add : t₀ + (p m + 1) = (t₀ + p m) + 1 := by omega
        rw [h_add, per_mod_eq hS1 w' hcsw.h_per_w' ((t₀ + p m) + 1), add_one_mod_of_mod_eq h_mod0]
        symm
        exact per_mod_eq hS1 w' hcsw.h_per_w' (q i + 1)
      rw [hfm0, hfm1, hfmp0, hfmp1, h_pw0, h_pw1, h_pw'0, h_pw'1]
      exact hcsw.h_swap i hi_lt
  have hfk_eq : ∀ n < S, f k n = w' (t₀ + n) := by
    intro n hnS
    dsimp [f]
    split_ifs with h_hit
    · rfl
    · rw [per_mod_eq hS1 w' hcsw.h_per_w' (t₀ + n), per_mod_eq hS1 w hcsw.h_per_w (t₀ + n)]
      apply (hcsw.h_agree ((t₀ + n) % S) (Nat.mod_lt _ hS1) ?_).symm
      intro i hi
      set r₀ := (iStar.val + 1) % k
      set j := (i + k - r₀) % k
      have hj_lt : j < k := Nat.mod_lt _ hk
      have hr₀_lt : r₀ < k := Nat.mod_lt _ hk
      have hj_hit : (iStar.val + 1 + j) % k = i := by
        calc
          (iStar.val + 1 + j) % k = (r₀ + j) % k := by
            dsimp [r₀]; rw [Nat.mod_add_mod]
          _ = (r₀ + (i + k - r₀)) % k := by
            dsimp [j]; rw [Nat.add_mod_mod]
          _ = i := by
            rw [show r₀ + (i + k - r₀) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h_mod_j := hp_mod j hj_lt
      rw [hj_hit] at h_mod_j
      have hpj_S : p j + 1 < S := hp_lt_S j hj_lt
      constructor
      · intro h_eq
        rw [← h_mod_j] at h_eq
        rcases lt_or_ge (t₀ + n) S with h1 | h1 <;> rcases lt_or_ge (t₀ + p j) S with h2 | h2
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h_eq
          exact h_hit ⟨j, Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq
          omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h_eq
          omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq
          exact h_hit ⟨j, Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩
      · intro h_eq
        have h_mod_j1 : (t₀ + (p j + 1)) % S = (q i + 1) % S := by
          rw [show t₀ + (p j + 1) = (t₀ + p j) + 1 by omega]
          exact add_one_mod_of_mod_eq h_mod_j
        rw [← h_mod_j1] at h_eq
        rcases lt_or_ge (t₀ + n) S with h1 | h1 <;> rcases lt_or_ge (t₀ + (p j + 1)) S with h2 | h2
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h_eq
          exact h_hit ⟨j, Finset.mem_range.mpr (by omega), Or.inr (by omega)⟩
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq
          omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h_eq
          omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq
          exact h_hit ⟨j, Finset.mem_range.mpr (by omega), Or.inr (by omega)⟩
  set A := onesTotal S (f 0)
  have hA_eq_w : A = onesTotal S w := by
    dsimp [A]
    rw [hf0]
    exact onesTotal_shift_periodic ht₀_lt hcsw.h_per_w
  have h_tot_inv : ∀ m ≤ k, onesTotal S (f m) = A := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      exact (onesTotal_eq_of_swap (h_swaps m hm_lt)).trans (ih (le_of_lt hm_lt))
  have h_eq_u := collatz_block_eq_wordC S (f 0) (fun n => x (t₀ + n)) (fun n _ => by
    rw [hf0]
    simpa [add_assoc] using h_step (t₀ + n))
  have h_eq_v := collatz_block_eq_wordC S (fun n => w' (t₀ + n)) (fun n => x (t₀ + r + n)) (fun n _ => by
    change IsCollatzStep (w (t₀ + n + r)) (x (t₀ + r + n)) (x (t₀ + r + (n + 1)))
    rw [show t₀ + n + r = t₀ + r + n by omega, show t₀ + r + (n + 1) = (t₀ + r + n) + 1 by omega]
    exact h_step (t₀ + r + n))
  rw [h_per t₀] at h_eq_u
  rw [h_per (t₀ + r)] at h_eq_v
  have h_tot_v : onesTotal S (fun n => w' (t₀ + n)) = A := by
    unfold onesTotal
    have h_fcong :
        ((Finset.range S).filter (fun n => w' (t₀ + n) = true)).card =
        ((Finset.range S).filter (fun n => f k n = true)).card := by
      congr 1
      apply Finset.filter_congr
      intro n hn
      rw [hfk_eq n (Finset.mem_range.mp hn)]
    exact h_fcong.trans (h_tot_inv k le_rfl)
  rw [h_tot_v] at h_eq_v
  rw [← wordC_congr hfk_eq] at h_eq_v
  simp only [add_zero] at h_eq_u h_eq_v
  have hA_pos : 1 ≤ A := by
    have hsw0 := h_swaps 0 (by omega)
    unfold A onesTotal
    rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
    · exact Finset.card_pos.mpr ⟨p 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
    · exact Finset.card_pos.mpr ⟨p 0 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩⟩
  have hCf0_pos : 1 ≤ wordC S (f 0) := by
    have hsw0 := h_swaps 0 (by omega)
    unfold wordC
    rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : p 0 < S)))
      simp only [h0, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : p 0 + 1 < S)))
      simp only [h1, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
  have h_pow_lt : 3 ^ A < 2 ^ S := by
    have hxt_pos : 0 < x t₀ := hx_pos t₀
    have h_mul_lt : 3 ^ A * x t₀ < 2 ^ S * x t₀ := by
      calc
        3 ^ A * x t₀ < 3 ^ A * x t₀ + wordC S (f 0) := Nat.lt_add_of_pos_right hCf0_pos
        _ = 2 ^ S * x t₀ := h_eq_u.symm
    exact (Nat.mul_lt_mul_right hxt_pos).mp h_mul_lt
  have hDu : (2 ^ S - 3 ^ A) * x t₀ = wordC S (f 0) := by
    change 2 ^ S * x t₀ = 3 ^ A * x t₀ + wordC S (f 0) at h_eq_u
    rw [Nat.sub_mul]
    omega
  have hDv : (2 ^ S - 3 ^ A) * x (t₀ + r) = wordC S (f k) := by
    change 2 ^ S * x (t₀ + r) = 3 ^ A * x (t₀ + r) + wordC S (f k) at h_eq_v
    rw [Nat.sub_mul]
    omega
  refine ⟨A, p, f, x t₀, x (t₀ + r), hA_pos, h_pow_lt, hW_lt, rfl, hA_eq_w, hp0, hp_sep, hp_top, h_swaps,
    hDu, hDv, ?_⟩
  intro D₀ h_disc
  rw [hA_eq_w] at h_disc
  rw [hf0, hA_eq_w]
  exact hasUpperDiscrepancy_shift_periodic ht₀_lt hcsw.h_per_w h_disc

/-- **End-to-End Parameterized Circular `k`-Swap Cycle Exclusion:**
eliminates any `S`-periodic positive Collatz trajectory whose parity word `w` differs from a
cyclic shift `w (n + r)` by `k ≥ 1` disjoint circular swaps `IsCircularKSwap S k q w (fun n => w (n + r))`
with discrepancy `D₀` and gap `k * 3 ^ (2 * D₀ + 2) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A`. -/
theorem no_periodic_circular_k_swap_cycle
    (S k r D₀ : ℕ) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w)
    (h_rhin_gap : k * 3 ^ (2 * D₀ + 2) * 2 ^ ((k - 1) * S / k) <
      2 ^ S - 3 ^ (onesTotal S w)) :
    False := by
  obtain ⟨A, p, f, xu, xv, hA_pos, h_pow_lt, hW_lt, hA_def, hA_eq, hp0, hp_sep, hp_top, h_swaps,
    hDu, hDv, h_disc_shift⟩ :=
    periodic_circular_k_swap_reduction S k r q x hx_pos h_per w h_step hcsw
  exact no_quasi_balanced_k_swap_cycle hcsw.hsw.hk hW_lt hA_pos h_pow_lt p f hA_def
    (h_disc_shift D₀ (by rwa [hA_eq])) hp0 hp_sep hp_top h_swaps xu xv hDu hDv
    (by
      rw [show (2 * D₀ + 1) + 1 = 2 * D₀ + 2 by omega]
      rwa [hA_eq])

/-- **100% Unconditional End-to-End Circular `k`-Swap Cycle Exclusion (`ScaledRhinForm23`):**
eliminates any `S`-periodic positive Collatz trajectory whose parity word `w` differs from a
cyclic shift `w (n + r)` by `k ≥ 1` disjoint circular swaps when `24727 ≤ S` and
`(k - 1) * S / k + (86 * CollatzLean.bitLen S + 4 * D₀ + 397) ≤ S`. -/
theorem no_periodic_circular_k_swap_cycle_unconditional
    (S k r D₀ : ℕ) (hS : 24727 ≤ S) (q : ℕ → ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w)
    (hW_gap : (k - 1) * S / k + (86 * CollatzLean.bitLen S + 4 * D₀ + 397) ≤ S) :
    False := by
  obtain ⟨A, p, f, xu, xv, hA_pos, h_pow_lt, hW_lt, hA_def, hA_eq, hp0, hp_sep, hp_top, h_swaps,
    hDu, hDv, h_disc_shift⟩ :=
    periodic_circular_k_swap_reduction S k r q x hx_pos h_per w h_step hcsw
  have hW_gap' : (k - 1) * S / k + (86 * CollatzLean.bitLen S + 2 * (2 * D₀ + 1) + 395) ≤ S := by
    have h_eq : 86 * CollatzLean.bitLen S + 2 * (2 * D₀ + 1) + 395 =
        86 * CollatzLean.bitLen S + 4 * D₀ + 397 := by
      ring
    rwa [h_eq]
  exact @no_quasi_balanced_k_swap_cycle_unconditional S A (2 * D₀ + 1) k ((k - 1) * S / k)
    hS hcsw.hsw.hk hW_lt hA_pos h_pow_lt p f hA_def (h_disc_shift D₀ (by rwa [hA_eq]))
    hp0 hp_sep hp_top h_swaps xu xv hDu hDv hW_gap'

end CollatzAnalytic.CircularKSwapPigeonhole
