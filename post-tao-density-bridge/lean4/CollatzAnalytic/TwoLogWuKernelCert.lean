/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic

/-!
# Rational Subdivision & Growth Certificate for Wu's `κ = 9` Simultaneous Padé Kernel

Isolates the finite integer cell certificates (`G = 1536`, `M_K = 25 * 10^20`) covering
`[8, 12]` across its `5` monotone sign regions (`[8, 9]`, `[9, 10]`, `[10, 32/3]`,
`[32/3, 11]`, `[11, 12]`), together with the integer saddle growth bound at `r = 10`
(`K_Q`) and the step-`9` Padé dominance certificate `K_Q * 2848^310 ≤ M_K^9 * 1000^310`.
-/

namespace CollatzAnalytic.TwoLogWuKernelCert

/-- Verifies `a ≤ b` and `P a b = true` on consecutive pairs of a rational grid list. -/
def wuCheckGrid (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && P a b && wuCheckGrid P (b :: rest)

theorem wuCheckGrid_cover (P : ℕ → ℕ → Bool) :
    ∀ (a₀ : ℕ) (rest : List ℕ), rest ≠ [] →
      wuCheckGrid P (a₀ :: rest) = true →
      ∀ x : ℝ, (a₀ : ℝ) ≤ x → x ≤ ((a₀ :: rest).getLast (by simp) : ℝ) →
        ∃ a b : ℕ, a ≤ b ∧ P a b = true ∧ (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)
  | _, [], hne, _, _, _, _ => absurd rfl hne
  | a₀, [b], _, hck, x, ha, hb => by
    dsimp only [wuCheckGrid] at hck
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
    rw [List.getLast_cons_cons, List.getLast_singleton] at hb
    exact ⟨a₀, b, hck.1.1, hck.1.2, ha, hb⟩
  | a₀, b :: c :: rest, _, hck, x, ha, hc => by
    dsimp only [wuCheckGrid] at hck
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases le_or_gt x (b : ℝ) with hxb | hbx
    · exact ⟨a₀, b, hck.1.1, hck.1.2, ha, hxb⟩
    · exact wuCheckGrid_cover P b (c :: rest) (by simp) hck.2 x hbx.le (by simpa using hc)

/-! ## 1. Five Monotone-Sign Cell Predicates on `1536 * u ∈ [12288, 18432]` -/

def wuCell0B (a b : ℕ) : Bool :=
  decide (12288 ≤ a && b ≤ 13824 &&
    25 * 10 ^ 20 * (b - 12288) ^ 12 * (13824 - a) ^ 20 * (15360 - a) ^ 4 *
      (16896 - a) * (18432 - a) ^ 22 * (49152 - 3 * a) ^ 3 ≤ 1536 ^ 31 * a ^ 31)

def wuCell1B (a b : ℕ) : Bool :=
  decide (13824 ≤ a && b ≤ 15360 &&
    25 * 10 ^ 20 * (b - 12288) ^ 12 * (b - 13824) ^ 20 * (15360 - a) ^ 4 *
      (16896 - a) * (18432 - a) ^ 22 * (49152 - 3 * a) ^ 3 ≤ 1536 ^ 31 * a ^ 31)

def wuCell2B (a b : ℕ) : Bool :=
  decide (15360 ≤ a && b ≤ 16384 &&
    25 * 10 ^ 20 * (b - 12288) ^ 12 * (b - 13824) ^ 20 * (b - 15360) ^ 4 *
      (16896 - a) * (18432 - a) ^ 22 * (49152 - 3 * a) ^ 3 ≤ 1536 ^ 31 * a ^ 31)

def wuCell3B (a b : ℕ) : Bool :=
  decide (16384 ≤ a && b ≤ 16896 &&
    25 * 10 ^ 20 * (b - 12288) ^ 12 * (b - 13824) ^ 20 * (b - 15360) ^ 4 *
      (16896 - a) * (18432 - a) ^ 22 * (3 * b - 49152) ^ 3 ≤ 1536 ^ 31 * a ^ 31)

def wuCell4B (a b : ℕ) : Bool :=
  decide (16896 ≤ a && b ≤ 18432 &&
    25 * 10 ^ 20 * (b - 12288) ^ 12 * (b - 13824) ^ 20 * (b - 15360) ^ 4 *
      (b - 16896) * (18432 - a) ^ 22 * (3 * b - 49152) ^ 3 ≤ 1536 ^ 31 * a ^ 31)

/-! ## 2. Chunked Rational Subdivision Lists & Kernel `decide` Certificates -/

def wuPts0a : List ℕ := [12288, 12472, 12548, 12590, 12617, 12636, 12651, 12663, 12672, 12680, 12687]
def wuPts0b : List ℕ := [12687, 12693, 12699, 12704, 12709, 12713, 12717, 12721, 12725, 12729, 12733]
def wuPts0c : List ℕ := [12733, 12737, 12741, 12745, 12749, 12754, 12759, 12765, 12771, 12778, 12786]
def wuPts0d : List ℕ := [12786, 12796, 12808, 12823, 12842, 12869, 12909, 12975, 13107, 13491, 13824]
def wuPts1 : List ℕ := [13824, 14534, 14851, 15086, 15360]
def wuPts2a : List ℕ := [15360, 15602, 15719, 15792, 15844, 15885, 15920, 15952, 15983]
def wuPts2b : List ℕ := [15983, 16015, 16050, 16091, 16143, 16219, 16357, 16384]
def wuPts3 : List ℕ := [16384, 16536, 16616, 16671, 16715, 16756, 16800, 16855, 16896]
def wuPts4a : List ℕ := [16896, 16963, 17002, 17029, 17050, 17067, 17082, 17095, 17107, 17118]
def wuPts4b : List ℕ := [17118, 17128, 17138, 17148, 17158, 17169, 17181, 17194, 17208, 17224]
def wuPts4c : List ℕ := [17224, 17243, 17266, 17295, 17334, 17388, 17471, 17616, 17931, 18432]

private theorem wuPts0a_valid : wuCheckGrid wuCell0B wuPts0a = true := by decide
private theorem wuPts0b_valid : wuCheckGrid wuCell0B wuPts0b = true := by decide
private theorem wuPts0c_valid : wuCheckGrid wuCell0B wuPts0c = true := by decide
private theorem wuPts0d_valid : wuCheckGrid wuCell0B wuPts0d = true := by decide
private theorem wuPts1_valid : wuCheckGrid wuCell1B wuPts1 = true := by decide
private theorem wuPts2a_valid : wuCheckGrid wuCell2B wuPts2a = true := by decide
private theorem wuPts2b_valid : wuCheckGrid wuCell2B wuPts2b = true := by decide
private theorem wuPts3_valid : wuCheckGrid wuCell3B wuPts3 = true := by decide
private theorem wuPts4a_valid : wuCheckGrid wuCell4B wuPts4a = true := by decide
private theorem wuPts4b_valid : wuCheckGrid wuCell4B wuPts4b = true := by decide
private theorem wuPts4c_valid : wuCheckGrid wuCell4B wuPts4c = true := by decide

private theorem wu_cover_pair {P : ℕ → ℕ → Bool} {pts : List ℕ} {lo hi : ℕ}
    (hhead : pts = lo :: pts.tail) (htail : pts.tail ≠ [])
    (hvalid : wuCheckGrid P pts = true) (hlast : (lo :: pts.tail).getLast (by simp) = hi)
    (y : ℝ) (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ (hi : ℝ)) :
    ∃ a b : ℕ, a ≤ b ∧ P a b = true ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) := by
  have hvalid' : wuCheckGrid P (lo :: pts.tail) = true := hhead ▸ hvalid
  have hhi' : y ≤ ((lo :: pts.tail).getLast (by simp) : ℝ) := by rw [hlast]; exact hhi
  exact wuCheckGrid_cover P lo pts.tail htail hvalid' y hlo hhi'

theorem wu_region0_cell (y : ℝ) (hlo : (12288 : ℝ) ≤ y) (hhi : y ≤ (13824 : ℝ)) :
    ∃ a b : ℕ, a ≤ b ∧ wuCell0B a b = true ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) := by
  rcases le_or_gt y 12687 with h1 | h1
  · exact wu_cover_pair rfl (by decide) wuPts0a_valid (by decide) y hlo h1
  · rcases le_or_gt y 12733 with h2 | h2
    · exact wu_cover_pair rfl (by decide) wuPts0b_valid (by decide) y h1.le h2
    · rcases le_or_gt y 12786 with h3 | h3
      · exact wu_cover_pair rfl (by decide) wuPts0c_valid (by decide) y h2.le h3
      · exact wu_cover_pair rfl (by decide) wuPts0d_valid (by decide) y h3.le hhi

theorem wu_region1_cell (y : ℝ) (hlo : (13824 : ℝ) ≤ y) (hhi : y ≤ (15360 : ℝ)) :
    ∃ a b : ℕ, a ≤ b ∧ wuCell1B a b = true ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) :=
  wu_cover_pair rfl (by decide) wuPts1_valid (by decide) y hlo hhi

theorem wu_region2_cell (y : ℝ) (hlo : (15360 : ℝ) ≤ y) (hhi : y ≤ (16384 : ℝ)) :
    ∃ a b : ℕ, a ≤ b ∧ wuCell2B a b = true ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) := by
  rcases le_or_gt y 15983 with h1 | h1
  · exact wu_cover_pair rfl (by decide) wuPts2a_valid (by decide) y hlo h1
  · exact wu_cover_pair rfl (by decide) wuPts2b_valid (by decide) y h1.le hhi

theorem wu_region3_cell (y : ℝ) (hlo : (16384 : ℝ) ≤ y) (hhi : y ≤ (16896 : ℝ)) :
    ∃ a b : ℕ, a ≤ b ∧ wuCell3B a b = true ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) :=
  wu_cover_pair rfl (by decide) wuPts3_valid (by decide) y hlo hhi

theorem wu_region4_cell (y : ℝ) (hlo : (16896 : ℝ) ≤ y) (hhi : y ≤ (18432 : ℝ)) :
    ∃ a b : ℕ, a ≤ b ∧ wuCell4B a b = true ∧ (a : ℝ) ≤ y ∧ y ≤ (b : ℝ) := by
  rcases le_or_gt y 17118 with h1 | h1
  · exact wu_cover_pair rfl (by decide) wuPts4a_valid (by decide) y hlo h1
  · rcases le_or_gt y 17224 with h2 | h2
    · exact wu_cover_pair rfl (by decide) wuPts4b_valid (by decide) y h1.le h2
    · exact wu_cover_pair rfl (by decide) wuPts4c_valid (by decide) y h2.le hhi

/-! ## 3. Saddle Growth & `κ = 9` Padé Dominance Certificate -/

def wuK_Q : ℕ := 1188927587135131467155013789962413785944597088420191

theorem wuPolyQ_eval_10_le :
    18 ^ 12 * 19 ^ 20 * 20 ^ 4 * 21 * 22 ^ 22 * 62 ^ 3 ≤ wuK_Q * 10 ^ 31 := by
  norm_num [wuK_Q]

theorem wu_kappa9_nat_cert :
    wuK_Q * (2848 ^ 155) ^ 2 ≤ (25 * 10 ^ 20) ^ 9 * (1000 ^ 155) ^ 2 := by
  norm_num [wuK_Q]

end CollatzAnalytic.TwoLogWuKernelCert

/- APAF Bioinformatics | TwoLogWuKernelCert.lean | Approved | 2026-12-10 -/
