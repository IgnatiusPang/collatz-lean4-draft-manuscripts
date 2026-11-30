import CollatzLean.SyracuseLagAutomaton
import CollatzLean.SyracuseHeightLyapunov

namespace CollatzLean

/-!
# Phase 55 Track B (Part A): Variable-Horizon 2-Body Run-Gap Control-Lyapunov Certificate

Pure Mathlib-free (`Init`/`Std`) reflected kernel verifier proving strict decrease of the 2-body
run-gap integer potential

  `twoBodyPot n := 16 * bitLen n + 160 - 5 * min (popcount n) 16 - 2 * min (adj101Count n) 16`

within variable horizon `1 ≤ k ≤ 8` Syracuse steps for **every** odd `x > 134,217,728` with
`popcount x ≤ 6` (`odd_gt_134m_popcount_le_six_twoBody_drop`), while strictly decreasing on the
`B-07` killer seed `134,238,503` at both `k = 1` and `k = 5` (`twoBodyPot_drops_on_134238503`).
-/

/-- Fast kernel `bitLen` evaluator using fuel `64` below `2^64`. -/
def bitLenFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else bitLenFuel k (n / 2) + 1

def bitLenFast64 (n : Nat) : Nat :=
  if n < 2 ^ 64 then bitLenFuel 64 n else bitLen n

private theorem bitLenFuel_eq_bitLen_55b :
    ∀ (k n : Nat), n < 2 ^ k → bitLenFuel k n = bitLen n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hz : 2 ^ 0 = 1 := rfl
    rw [hz] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [bitLen]; rfl
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [bitLen]; rfl
    · have hne : n ≠ 0 := by omega
      simp only [bitLenFuel, hne, ↓reduceIte]
      have hdiv_lt : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [ih (n / 2) hdiv_lt]
      have hbl : bitLen n = bitLen (n / 2) + 1 := by
        rw [bitLen]
        simp only [hne, ↓reduceDIte]
      rw [hbl]

theorem bitLenFast64_eq_bitLen (n : Nat) : bitLenFast64 n = bitLen n := by
  unfold bitLenFast64
  split
  · rename_i hlt
    exact bitLenFuel_eq_bitLen_55b 64 n hlt
  · rfl

/-- Exact 2-body local `101_2` unit-zero-gap transition counter on `Nat`. -/
def adj101Count (n : Nat) : Nat :=
  if _h : n < 5 then 0
  else (if n % 8 == 5 then 1 else 0) + adj101Count (n / 2)
termination_by n
decreasing_by omega

def adj101Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if n < 5 then 0
    else (if n % 8 == 5 then 1 else 0) + adj101Fuel k (n / 2)

def adj101Fast64 (n : Nat) : Nat :=
  if n < 2 ^ 64 then adj101Fuel 64 n else adj101Count n

private theorem adj101Fuel_eq_adj101Count_55b :
    ∀ (k n : Nat), n < 2 ^ k → adj101Fuel k n = adj101Count n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hz : 2 ^ 0 = 1 := rfl
    rw [hz] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [adj101Count]; rfl
  | succ k ih =>
    intro n hn
    rcases Nat.lt_or_ge n 5 with hn5 | hn5
    · rw [adj101Fuel, adj101Count]
      simp [hn5]
    · have hge5 : ¬ (n < 5) := by omega
      have hdiv_lt : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [adj101Fuel, adj101Count]
      simp only [hge5, ↓reduceIte, ↓reduceDIte]
      rw [ih (n / 2) hdiv_lt]

theorem adj101Fast64_eq_adj101Count (n : Nat) : adj101Fast64 n = adj101Count n := by
  unfold adj101Fast64
  split
  · rename_i hlt
    exact adj101Fuel_eq_adj101Count_55b 64 n hlt
  · rfl

private theorem adj101Count_zero : adj101Count 0 = 0 := by
  rw [adj101Count]; simp

private theorem adj101Count_step {n : Nat} (hn : 5 ≤ n) :
    adj101Count n = (if n % 8 == 5 then 1 else 0) + adj101Count (n / 2) := by
  rw [adj101Count]
  have hnot : ¬ (n < 5) := by omega
  simp [hnot]

private theorem adj101Count_lt_five {n : Nat} (hn : n < 5) : adj101Count n = 0 := by
  rw [adj101Count]; simp [hn]

private theorem adj101Count_two_mul (m : Nat) : adj101Count (2 * m) = adj101Count m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · have h2m : 2 * m < 5 := by omega
    have hm5 : m < 5 := by omega
    rw [adj101Count_lt_five h2m, adj101Count_lt_five hm5]
  · have h2m : 5 ≤ 2 * m := by omega
    rw [adj101Count_step h2m]
    have hmod : (2 * m) % 8 ≠ 5 := by omega
    have hbeq : ((2 * m) % 8 == 5) = false := beq_false_of_ne hmod
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hbeq, hdiv]

private theorem adj101Count_two_pow_mul (g m : Nat) :
    adj101Count (2 ^ g * m) = adj101Count m := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ g) 2, Nat.mul_assoc, adj101Count_two_mul, ih]

private theorem adj101Count_div_two_le (n : Nat) : adj101Count (n / 2) ≤ adj101Count n := by
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · have hd : n / 2 < 5 := by omega
    rw [adj101Count_lt_five hd, adj101Count_lt_five hn5]
    exact Nat.le_refl 0
  · rw [adj101Count_step hn5]
    omega

private theorem adj101Count_shift_superadd :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj101Count c0 + adj101Count m ≤ adj101Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz
    simp [adj101Count_zero]
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj101Count_zero, Nat.zero_add, Nat.zero_add, adj101Count_two_pow_mul]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj101Count_zero, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have hg_eq : g = 1 := by omega
          subst hg_eq
          have hc0_eq : c0 = 1 := by omega
          subst hc0_eq
          rw [adj101Count_lt_five (by omega), Nat.zero_add]
          have h4m : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          have hle := adj101Count_div_two_le (1 + 2 ^ 2 * m)
          rw [h4m, adj101Count_two_mul] at hle
          exact hle
        · have hc0_lt_pow : c0 < 2 ^ g := by
            rw [Nat.pow_succ] at hc0
            omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hpow8 : 8 ≤ 2 ^ (g + 1) := by
            have hsp : g + 1 = 3 + (g - 2) := by omega
            rw [hsp, Nat.pow_add]
            have h1 := one_le_pow_pos 2 (g - 2) (by omega)
            have h23 : 2 ^ 3 = 8 := rfl
            omega
          have hsum_ge5 : 5 ≤ c0 + 2 ^ (g + 1) * m := by
            have h1 : 1 ≤ 2 ^ (g + 1) := one_le_pow_pos 2 _ (by decide)
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rw [adj101Count_step hsum_ge5, hhalf_eq]
          rcases Nat.lt_or_ge c0 5 with hc0_lt5 | hc0_ge5
          · rw [adj101Count_lt_five hc0_lt5, Nat.zero_add]
            omega
          · have hmod8 : (c0 + 2 ^ (g + 1) * m) % 8 = c0 % 8 := by
              have h8dvd : 8 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 3 + (g - 2) := by omega
                rw [hsp, Nat.pow_add]
                exact ⟨2 ^ (g - 2), by rfl⟩
              rcases h8dvd with ⟨q, hq⟩
              rw [hq, Nat.mul_assoc]
              omega
            rw [adj101Count_step hc0_ge5, hmod8]
            omega

/-- Strictly separated symbolic clusters (`2 * c0 < 2 ^ gmin` ensures at least one zero bit
    between every adjacent pair `(c_i, c_{i+1})`). -/
def isDisjointStrict : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | c0, (gmin, c1) :: rs => decide (2 * c0 < 2 ^ gmin) && isDisjointStrict c1 rs

/-- Overlap splitter enforcing strict zero-gap separation (`2 * c0 < 2 ^ gmin`). -/
def splitOverlapStrict : Nat → List (Nat × Nat) →
    Option ((Nat × List (Nat × Nat) × Nat) × (Nat × List (Nat × Nat)))
  | _, [] => none
  | c0, (gmin, c1) :: rs =>
    if 2 * c0 < 2 ^ gmin then
      match splitOverlapStrict c1 rs with
      | none => none
      | some ((c1A, rsA, dropA), (c1B, rsB)) =>
        some ((c0, (gmin, c1A) :: rsA, dropA), (c0, (gmin, c1B) :: rsB))
    else
      some ((c0 + 2 ^ gmin * c1, bumpHeadGap gmin rs, if rs.isEmpty then gmin else 0),
            (c0, (gmin + 1, c1) :: rs))

/-- Total internal `101_2` lower bound across a symbolic cluster chain. -/
def sumCluster101 : Nat → List (Nat × Nat) → Nat
  | c0, [] => adj101Fast64 c0
  | c0, (_, c1) :: rs => adj101Fast64 c0 + sumCluster101 c1 rs

/-- Top-most symbolic cluster in `evalClusters c0 rest gs`. -/
def lastCluster : Nat → List (Nat × Nat) → Nat
  | c0, [] => c0
  | _, (_, c1) :: rs => lastCluster c1 rs

/-- Exact 2-body run-gap potential over `Nat`:
    `twoBodyPot n := 16 * bitLen n + 160 - 5 * min (popcount n) 16 - 2 * min (adj101Count n) 16`. -/
def twoBodyPot (n : Nat) : Nat :=
  16 * bitLen n + 160 - 5 * Nat.min (popcount n) 16 - 2 * Nat.min (adj101Count n) 16

/-- Fast kernel-verified `twoBodyPot` evaluator below `2^64`. -/
def twoBodyPotFast64 (n : Nat) : Nat :=
  16 * bitLenFast64 n + 160 - 5 * Nat.min (popFast64 n) 16 - 2 * Nat.min (adj101Fast64 n) 16

theorem twoBodyPotFast64_eq (n : Nat) : twoBodyPotFast64 n = twoBodyPot n := by
  unfold twoBodyPotFast64 twoBodyPot
  rw [bitLenFast64_eq_bitLen, popFast64_eq_popcount, adj101Fast64_eq_adj101Count]

/-- Explicit kernel verification that `twoBodyPot` defeats the `B-07` killer seed `134,238,503`
    both in `1` step and in `5` Syracuse steps. -/
theorem twoBodyPot_drops_on_134238503 :
    twoBodyPot (iterSyracuse 1 134238503) < twoBodyPot 134238503 ∧
    twoBodyPot (iterSyracuse 5 134238503) < twoBodyPot 134238503 := by
  have hs0 : syracuseStep 134238503 = 201357755 := by
    unfold syracuseStep
    have hf : 3 * 134238503 + 1 = 2 ^ 1 * 201357755 := by decide
    have hmod : 201357755 % 2 = 1 := by decide
    rw [hf]
    have hodd : oddPart (2 ^ 1 * 201357755) = 201357755 := by
      have h2 : oddPart (2 * 201357755) = oddPart 201357755 := by
        rw [oddPart]; simp [show 0 < 2 * 201357755 ∧ (2 * 201357755) % 2 = 0 by omega]
      rw [Nat.pow_one, h2, oddPart]; simp [hmod]
    exact hodd
  have hs1 : syracuseStep 201357755 = 302036633 := by
    unfold syracuseStep
    have hf : 3 * 201357755 + 1 = 2 * 302036633 := by decide
    rw [hf, oddPart]; simp only [show 0 < 2 * 302036633 ∧ (2 * 302036633) % 2 = 0 by omega, and_self, ↓reduceDIte]
    have hd : (2 * 302036633) / 2 = 302036633 := by omega
    rw [hd, oddPart]
    have hnot : ¬ (0 < 302036633 ∧ 302036633 % 2 = 0) := by omega
    simp only [hnot, ↓reduceDIte]
  have hs2 : syracuseStep 302036633 = 226527475 := by
    unfold syracuseStep
    have hf : 3 * 302036633 + 1 = 2 * (2 * 226527475) := by decide
    rw [hf]
    have hmod2 : oddPart (2 * (2 * 226527475)) = oddPart (2 * 226527475) := by
      rw [oddPart]; simp [show 0 < 2 * (2 * 226527475) ∧ (2 * (2 * 226527475)) % 2 = 0 by omega]
    have hmod1 : oddPart (2 * 226527475) = oddPart 226527475 := by
      rw [oddPart]; simp [show 0 < 2 * 226527475 ∧ (2 * 226527475) % 2 = 0 by omega]
    have hodd0 : oddPart 226527475 = 226527475 := by
      rw [oddPart]
      have hnot : ¬ (0 < 226527475 ∧ 226527475 % 2 = 0) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hmod2, hmod1, hodd0]
  have hs3 : syracuseStep 226527475 = 339791213 := by
    unfold syracuseStep
    have hf : 3 * 226527475 + 1 = 2 * 339791213 := by decide
    rw [hf]
    have hmod1 : oddPart (2 * 339791213) = oddPart 339791213 := by
      rw [oddPart]; simp [show 0 < 2 * 339791213 ∧ (2 * 339791213) % 2 = 0 by omega]
    have hodd0 : oddPart 339791213 = 339791213 := by
      rw [oddPart]
      have hnot : ¬ (0 < 339791213 ∧ 339791213 % 2 = 0) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hmod1, hodd0]
  have hs4 : syracuseStep 339791213 = 127421705 := by
    unfold syracuseStep
    have hf : 3 * 339791213 + 1 = 2 * (2 * (2 * 127421705)) := by decide
    rw [hf]
    have hmod3 : oddPart (2 * (2 * (2 * 127421705))) = oddPart (2 * (2 * 127421705)) := by
      rw [oddPart]; simp [show 0 < 2 * (2 * (2 * 127421705)) ∧ (2 * (2 * (2 * 127421705))) % 2 = 0 by omega]
    have hmod2 : oddPart (2 * (2 * 127421705)) = oddPart (2 * 127421705) := by
      rw [oddPart]; simp [show 0 < 2 * (2 * 127421705) ∧ (2 * (2 * 127421705)) % 2 = 0 by omega]
    have hmod1 : oddPart (2 * 127421705) = oddPart 127421705 := by
      rw [oddPart]; simp [show 0 < 2 * 127421705 ∧ (2 * 127421705) % 2 = 0 by omega]
    have hodd0 : oddPart 127421705 = 127421705 := by
      rw [oddPart]
      have hnot : ¬ (0 < 127421705 ∧ 127421705 % 2 = 0) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hmod3, hmod2, hmod1, hodd0]
  have hit1 : iterSyracuse 1 134238503 = 201357755 := by simp [iterSyracuse, hs0]
  have hit5 : iterSyracuse 5 134238503 = 127421705 := by
    simp only [iterSyracuse, hs0, hs1, hs2, hs3, hs4]
  rw [hit1, hit5, ← twoBodyPotFast64_eq 201357755, ← twoBodyPotFast64_eq 127421705,
    ← twoBodyPotFast64_eq 134238503]
  constructor <;> decide

private theorem pow_le_pow_55b {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := one_le_pow_pos 2 _ (by decide)
  exact Nat.le_mul_of_pos_right (2 ^ a) hpos

private theorem isDisjointStrict_of_splitOverlapStrict_none :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat),
      splitOverlapStrict c0 rest = none → isDisjointStrict c0 rest = true
  | [], _, _ => rfl
  | (gmin, c1) :: rs, c0, hsp => by
    dsimp [splitOverlapStrict] at hsp
    split at hsp
    · rename_i hlt
      cases hsub : splitOverlapStrict c1 rs with
      | some _ => rw [hsub] at hsp; cases hsp
      | none =>
        have ih := isDisjointStrict_of_splitOverlapStrict_none rs c1 hsub
        simp [isDisjointStrict, hlt, ih]
    · cases hsp

private theorem evalClusters_merge_head_55b (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
    (gs' : List Nat) (hv : ValidGaps rs gs') (hlast : 1 ≤ lastCluster c1 rs) :
    ∃ gsA, ValidGaps (bumpHeadGap gmin rs) gsA ∧
      sumGaps (gmin :: gs') = sumGaps gsA + (if rs.isEmpty then gmin else 0) ∧
      evalClusters c0 ((gmin, c1) :: rs) (gmin :: gs') =
        evalClusters (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) gsA ∧
      1 ≤ lastCluster (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) := by
  cases rs with
  | nil =>
    cases gs' with
    | nil =>
      have h2g : 1 ≤ 2 ^ gmin := one_le_pow_pos 2 gmin (by decide)
      have hc1 : 1 ≤ c1 := hlast
      have hm1 : 1 ≤ 2 ^ gmin * c1 := Nat.mul_pos h2g hc1
      refine ⟨[], trivial, ?_, ?_, ?_⟩
      · simp [sumGaps]
      · simp [bumpHeadGap, evalClusters]
      · simp only [bumpHeadGap, lastCluster]
        omega
    | cons _ _ => cases hv
  | cons p2 rs2 =>
    rcases p2 with ⟨gmin2, c2⟩
    cases gs' with
    | nil => cases hv
    | cons g2 gs2 =>
      obtain ⟨hg2_pos, hg2_le, hv2⟩ := hv
      refine ⟨(gmin + g2) :: gs2, ⟨by omega, by omega, hv2⟩, ?_, ?_, hlast⟩
      · simp only [sumGaps, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [bumpHeadGap, evalClusters, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ gmin) (2 ^ g2) (evalClusters c2 rs2 gs2),
            Nat.mul_add (2 ^ gmin) c1 (2 ^ g2 * evalClusters c2 rs2 gs2),
            ← Nat.add_assoc]

private theorem splitOverlapStrict_sound :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat)
      (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat)),
      splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB)) →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      (∃ gsA, ValidGaps rsA gsA ∧ sumGaps gs = sumGaps gsA + dropA ∧
        evalClusters c0 rest gs = evalClusters cA rsA gsA ∧
        1 ≤ lastCluster cA rsA) ∨
      (∃ gsB, ValidGaps rsB gsB ∧ sumGaps gs = sumGaps gsB ∧
        evalClusters c0 rest gs = evalClusters cB rsB gsB ∧
        1 ≤ lastCluster cB rsB) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs cA rsA dropA cB rsB hs _ _
    cases hs
  | cons p rs ih =>
    intro c0 gs cA rsA dropA cB rsB hs hv hlast
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨hg_pos, hg_le, hv_rs⟩ := hv
      dsimp only [splitOverlapStrict] at hs
      by_cases hc0 : 2 * c0 < 2 ^ gmin
      · simp only [hc0, ↓reduceIte] at hs
        cases hsub : splitOverlapStrict c1 rs with
        | none => rw [hsub] at hs; cases hs
        | some pair =>
          rcases pair with ⟨⟨c1A, rs1A, drop1A⟩, ⟨c1B, rs1B⟩⟩
          rw [hsub] at hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
          rcases ih c1 gs' c1A rs1A drop1A c1B rs1B hsub hv_rs hlast with
            ⟨gsA, hvA, hgapA, heqA, hlastA⟩ | ⟨gsB, hvB, hgapB, heqB, hlastB⟩
          · refine Or.inl ⟨g :: gsA, ⟨hg_pos, hg_le, hvA⟩, ?_, ?_, hlastA⟩
            · simp only [sumGaps]; omega
            · simp only [evalClusters, heqA]
          · refine Or.inr ⟨g :: gsB, ⟨hg_pos, hg_le, hvB⟩, ?_, ?_, hlastB⟩
            · simp only [sumGaps, hgapB]
            · simp only [evalClusters, heqB]
      · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
        rcases Nat.lt_or_ge gmin g with hgt | hle
        · exact Or.inr ⟨g :: gs', ⟨by omega, by omega, hv_rs⟩, rfl, rfl, hlast⟩
        · have hgeq : g = gmin := by omega
          obtain ⟨gsA, hvA, hgapA, heqA, hlastA⟩ :=
            evalClusters_merge_head_55b c0 gmin c1 rs gs' hv_rs hlast
          rw [hgeq]
          exact Or.inl ⟨gsA, hvA, hgapA, heqA, hlastA⟩

private theorem strict_disjoint_invariants :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjointStrict c0 rest = true →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      popcount (evalClusters c0 rest gs) = sumClusterPop64 c0 rest ∧
      sumCluster101 c0 rest ≤ adj101Count (evalClusters c0 rest gs) ∧
      2 ^ (sumGaps gs) * lastCluster c0 rest ≤ evalClusters c0 rest gs ∧
      evalClusters c0 rest gs < 2 ^ (sumGaps gs) * (lastCluster c0 rest + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv hlast
    cases gs with
    | cons _ _ => cases hv
    | nil =>
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumGaps, lastCluster,
        Nat.pow_zero, Nat.one_mul, popFast64_eq_popcount, adj101Fast64_eq_adj101Count]
      exact ⟨trivial, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | cons p rs ih =>
    intro c0 gs hdisj hv hlast
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨_, hgmin, hv_rs⟩ := hv
      simp only [isDisjointStrict, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      have h2g : 2 ^ gmin ≤ 2 ^ g := pow_le_pow_55b hgmin
      have hc0_2g : 2 * c0 < 2 ^ g := Nat.lt_of_lt_of_le hdisj.1 h2g
      have hc0_g : c0 < 2 ^ g := by omega
      have hlast_rs : 1 ≤ lastCluster c1 rs := hlast
      obtain ⟨ih_pop, ih_101, ih_lo, ih_hi⟩ := ih c1 gs' hdisj.2 hv_rs hlast_rs
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumGaps, lastCluster]
      have hpop : popcount (c0 + 2 ^ g * evalClusters c1 rs gs') =
          popFast64 c0 + sumClusterPop64 c1 rs := by
        rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_g,
          ih_pop, popFast64_eq_popcount, Nat.add_comm]
      have h101 : adj101Fast64 c0 + sumCluster101 c1 rs ≤
          adj101Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj101Fast64_eq_adj101Count]
        have hs := adj101Count_shift_superadd g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have hlo : 2 ^ (g + sumGaps gs') * lastCluster c1 rs ≤
          c0 + 2 ^ g * evalClusters c1 rs gs' := by
        rw [Nat.pow_add, Nat.mul_assoc]
        have hm := Nat.mul_le_mul_left (2 ^ g) ih_lo
        omega
      have hhi : c0 + 2 ^ g * evalClusters c1 rs gs' <
          2 ^ (g + sumGaps gs') * (lastCluster c1 rs + 1) := by
        rw [Nat.pow_add, Nat.mul_assoc]
        have hm : 2 ^ g * (evalClusters c1 rs gs' + 1) ≤
            2 ^ g * (2 ^ sumGaps gs' * (lastCluster c1 rs + 1)) :=
          Nat.mul_le_mul_left (2 ^ g) ih_hi
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      exact ⟨hpop, h101, hlo, hhi⟩

private theorem bitLen_of_gap_bracket_55b (S_gap L m : Nat) (hL : 1 ≤ L)
    (hlo : 2 ^ S_gap * L ≤ m) (hhi : m < 2 ^ S_gap * (L + 1)) :
    bitLen m = S_gap + bitLen L := by
  have hL_lo : 2 ^ (bitLen L - 1) ≤ L := two_pow_bitLen_sub_one_le L hL
  have hL_hi : L < 2 ^ bitLen L := lt_two_pow_bitLen L
  have hm_lo : 2 ^ (S_gap + bitLen L - 1) ≤ m := by
    have hsp : S_gap + (bitLen L - 1) = S_gap + bitLen L - 1 := by
      have hbl1 : 1 ≤ bitLen L := by
        have hpos : 2 ^ 0 ≤ L := by simpa using hL
        rcases Nat.eq_zero_or_pos (bitLen L) with hz | hpos_bl
        · rw [hz, Nat.pow_zero] at hL_hi; omega
        · exact hpos_bl
      omega
    rw [← hsp, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S_gap) hL_lo) hlo
  have hm_hi : m < 2 ^ (S_gap + bitLen L) := by
    rw [Nat.pow_add]
    have hL1_le : L + 1 ≤ 2 ^ bitLen L := hL_hi
    have hm1 := Nat.mul_le_mul_left (2 ^ S_gap) hL1_le
    omega
  have hbl_m : bitLen m ≤ S_gap + bitLen L := by
    rcases Nat.lt_or_ge (S_gap + bitLen L) (bitLen m) with hgt | hle
    · exfalso
      have hm_pos : 1 ≤ m := by
        have hp : 1 ≤ 2 ^ (S_gap + bitLen L - 1) := one_le_pow_pos 2 _ (by omega)
        omega
      have hpow_le : 2 ^ (S_gap + bitLen L) ≤ 2 ^ (bitLen m - 1) := pow_le_pow_55b (by omega)
      have hlo_m := two_pow_bitLen_sub_one_le m hm_pos
      omega
    · exact hle
  have hbl_m_ge : S_gap + bitLen L ≤ bitLen m := by
    rcases Nat.lt_or_ge (bitLen m) (S_gap + bitLen L) with hlt | hge
    · exfalso
      have hm_lt := lt_two_pow_bitLen m
      have hpow_le : 2 ^ bitLen m ≤ 2 ^ (S_gap + bitLen L - 1) := pow_le_pow_55b (by omega)
      omega
    · exact hge
  omega

private theorem lastCluster_mul3 (rest : List (Nat × Nat)) (c0 : Nat) :
    lastCluster (3 * c0 + 1) (mul3Clusters rest) =
      if rest.isEmpty then 3 * c0 + 1 else 3 * lastCluster c0 rest := by
  induction rest generalizing c0 with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨_, c1⟩
    cases rs with
    | nil => simp [mul3Clusters, lastCluster]
    | cons p2 rs2 =>
      have ih' := ih c1
      simp only [mul3Clusters, List.isEmpty_cons] at ih' ⊢
      exact ih'

private theorem lastCluster_pos_mul3 (rest : List (Nat × Nat)) (c0 : Nat)
    (hl : 1 ≤ lastCluster c0 rest) :
    1 ≤ lastCluster (3 * c0 + 1) (mul3Clusters rest) := by
  rw [lastCluster_mul3]
  split <;> omega

private theorem evalClusters_mul3_55b :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs
  | [], _, [], _ => ⟨trivial, rfl⟩
  | [], _, _ :: _, hv => by cases hv
  | _ :: _, _, [], hv => by cases hv
  | (gmin, c1) :: rs, c, g :: gs', hv => by
    obtain ⟨hpos, hle, hv_rs⟩ := hv
    obtain ⟨ih_v, ih_eq⟩ := evalClusters_mul3_55b rs c1 gs' hv_rs
    refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
    simp only [mul3Clusters, evalClusters]
    rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_odd_step_55b (c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat)
    (_hc0_odd : c0 % 2 = 1) (hv : ValidGaps rest gs) :
    ValidGaps (mul3Clusters rest) gs ∧
    3 * evalClusters c0 rest gs + 1 = evalClusters (3 * c0 + 1) (mul3Clusters rest) gs := by
  cases rest with
  | nil =>
    cases gs with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => cases hv
  | cons p rs =>
    rcases p with ⟨gmin1, c1⟩
    cases gs with
    | nil => cases hv
    | cons g1 gs' =>
      obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
      obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_55b rs c1 gs' hv_rs
      refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
      simp only [evalClusters, mul3Clusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
      omega

private theorem evalClusters_even_halve_55b (c0 gmin1 c1 : Nat) (rs : List (Nat × Nat))
    (g1 : Nat) (gs' : List Nat) (_hc0_ev : c0 % 2 = 0) (hg1 : 1 ≤ g1) :
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 0 ∧
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) / 2 =
      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
  have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hq :
      evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') =
        c0 + 2 * (2 ^ (g1 - 1) * evalClusters c1 rs gs') := by
    simp only [evalClusters]
    rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
  rw [hq]
  constructor <;> omega

private theorem evalClusters_odd_of_c0_odd_55b (c0 : Nat) (rest : List (Nat × Nat))
    (gs : List Nat) (hc0 : c0 % 2 = 1) (hv : ValidGaps rest gs) :
    (evalClusters c0 rest gs) % 2 = 1 := by
  cases rest with
  | nil =>
    cases gs with
    | nil => simpa [evalClusters] using hc0
    | cons _ _ => cases hv
  | cons p rs =>
    rcases p with ⟨gmin1, c1⟩
    cases gs with
    | nil => cases hv
    | cons g1 gs' =>
      obtain ⟨hg1_pos, _, _⟩ := hv
      have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      simp only [evalClusters]
      rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
      omega

private theorem oddPart_half_of_even_55b (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    oddPart (m / 2) = oddPart m := by
  have h : oddPart m = oddPart (m / 2) := by
    rw [oddPart]
    split
    · rfl
    · omega
  exact h.symm

private theorem oddPart_of_odd_55b (m : Nat) (hodd : m % 2 = 1) :
    oddPart m = m := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_zero_eq_zero_55b : oddPart 0 = 0 := by
  rw [oddPart]
  split <;> omega

/-- Reflected Variable-Horizon (`1 ≤ step ≤ 8`) Symbolic `twoBodyPot` Drop Automaton. -/
def certifyTwoBodyDrop :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, step, remBits, gapLoss, rhsLB, c0, rest =>
    match splitOverlapStrict c0 rest with
    | some ((cA, rsA, dropA), (cB, rsB)) =>
      certifyTwoBodyDrop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
      certifyTwoBodyDrop fuel step remBits gapLoss rhsLB cB rsB
    | none =>
      match rest with
      | [] =>
        if 1 ≤ remBits then true
        else if c0 % 2 == 0 then
          if c0 == 0 then false
          else certifyTwoBodyDrop fuel step 0 gapLoss rhsLB (c0 / 2) []
        else
          let lhs := 16 * bitLenFast64 c0 + 160 - 5 * Nat.min (popFast64 c0) 16 -
            2 * Nat.min (adj101Fast64 c0) 16
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyTwoBodyDrop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
          else if 8 ≤ step then false
          else certifyTwoBodyDrop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
      | (gmin1, c1) :: rs =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyTwoBodyDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
              ((gmin1 - 1, c1) :: rs)
          else
            certifyTwoBodyDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
            certifyTwoBodyDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
        else
          let cLast := lastCluster c0 ((gmin1, c1) :: rs)
          let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
          let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
          let lhs := 16 * bitLenFast64 cLast + 160 - 5 * Nat.min curPop 16 - 2 * Nat.min cur101 16
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyTwoBodyDrop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs))
          else if 8 ≤ step then false
          else certifyTwoBodyDrop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
            (mul3Clusters ((gmin1, c1) :: rs))

/-- Soundness of `certifyTwoBodyDrop`: every certified configuration forces a strict decrease in
    `twoBodyPot (iterSyracuse k z0)` for some `1 ≤ k ≤ 8` whenever `sumGaps gs + gapLoss = initGaps`
    and `16 * initGaps + rhsLB ≤ twoBodyPot z0`. -/
theorem certifyTwoBodyDrop_sound :
    ∀ (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
      (gs : List Nat) (initGaps z0 : Nat),
      certifyTwoBodyDrop fuel step remBits gapLoss rhsLB c0 rest = true →
      step ≤ 8 →
      z0 % 2 = 1 →
      ValidGaps rest gs →
      remBits ≤ sumGaps gs →
      sumGaps gs + gapLoss = initGaps →
      1 ≤ lastCluster c0 rest →
      oddPart (evalClusters c0 rest gs) = iterSyracuse step z0 →
      16 * initGaps + rhsLB ≤ twoBodyPot z0 →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ twoBodyPot (iterSyracuse k z0) < twoBodyPot z0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ hcert
    cases hcert
  | succ fuel ih =>
    intro step remBits gapLoss rhsLB c0 rest gs initGaps z0
      hcert hstep8 hz0_odd hv hrem hsum_eq hlast hoddPart hpot_z0
    have hiter_odd : (iterSyracuse step z0) % 2 = 1 := iterSyracuse_odd step z0 hz0_odd
    have hm_pos : 1 ≤ evalClusters c0 rest gs := by
      rcases Nat.eq_zero_or_pos (evalClusters c0 rest gs) with h0 | hpos
      · rw [h0, oddPart_zero_eq_zero_55b] at hoddPart
        rw [← hoddPart] at hiter_odd
        omega
      · exact hpos
    unfold certifyTwoBodyDrop at hcert
    cases hsp : splitOverlapStrict c0 rest with
    | some pair =>
      rcases pair with ⟨⟨cA, rsA, dropA⟩, ⟨cB, rsB⟩⟩
      simp only [hsp, Bool.and_eq_true] at hcert
      rcases splitOverlapStrict_sound rest c0 gs cA rsA dropA cB rsB hsp hv hlast with
        ⟨gsA, hvA, hgapA, heqA, hlastA⟩ | ⟨gsB, hvB, hgapB, heqB, hlastB⟩
      · rw [heqA] at hoddPart
        exact ih step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA gsA initGaps z0
          hcert.1 hstep8 hz0_odd hvA (by omega) (by omega) hlastA hoddPart hpot_z0
      · rw [heqB] at hoddPart
        exact ih step remBits gapLoss rhsLB cB rsB gsB initGaps z0
          hcert.2 hstep8 hz0_odd hvB (by omega) (by omega) hlastB hoddPart hpot_z0
    | none =>
      simp only [hsp] at hcert
      have hdisj : isDisjointStrict c0 rest = true :=
        isDisjointStrict_of_splitOverlapStrict_none rest c0 hsp
      cases rest with
      | nil =>
        cases gs with
        | cons _ _ => cases hv
        | nil =>
          dsimp only at hcert
          by_cases hrem1 : 1 ≤ remBits
          · simp only [sumGaps] at hrem; omega
          · simp only [hrem1, ↓reduceIte] at hcert
            rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
            · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
              have hc0_ne : (c0 == 0) = false := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos
                exact beq_false_of_ne (by omega)
              simp only [hbeq, ↓reduceIte, hc0_ne, Bool.false_eq_true] at hcert
              have hhalf : oddPart (evalClusters (c0 / 2) [] []) = iterSyracuse step z0 := by
                change oddPart (c0 / 2) = iterSyracuse step z0
                rw [oddPart_half_of_even_55b c0 hm_pos hc0_ev]
                exact hoddPart
              have hdiv_pos : 1 ≤ c0 / 2 := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos
                omega
              exact ih step 0 gapLoss rhsLB (c0 / 2) [] [] initGaps z0
                hcert hstep8 hz0_odd trivial (by omega) hsum_eq hdiv_pos hhalf hpot_z0
            · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              have hev_eq : evalClusters c0 [] [] = c0 := rfl
              rw [hev_eq, oddPart_of_odd_55b c0 hc0_odd] at hoddPart
              have hpot_c0 : twoBodyPot c0 =
                  16 * bitLenFast64 c0 + 160 - 5 * Nat.min (popFast64 c0) 16 -
                    2 * Nat.min (adj101Fast64 c0) 16 := by
                rw [← twoBodyPotFast64_eq c0]; rfl
              have hsg0 : sumGaps [] = 0 := rfl
              rw [hsg0, Nat.zero_add] at hsum_eq
              by_cases h1s : 1 ≤ step
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases hlt :
                    16 * bitLenFast64 c0 + 160 - 5 * Nat.min (popFast64 c0) 16 -
                      2 * Nat.min (adj101Fast64 c0) 16 < rhsLB + 16 * gapLoss
                · refine ⟨step, h1s, hstep8, ?_⟩
                  rw [← hoddPart, hpot_c0]
                  rw [← hsum_eq] at hpot_z0
                  omega
                · simp only [hlt, ↓reduceIte] at hcert
                  by_cases h8 : 8 ≤ step
                  · simp only [h8, ↓reduceIte] at hcert; cases hcert
                  · simp only [h8, ↓reduceIte] at hcert
                    have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) =
                        iterSyracuse (step + 1) z0 := by
                      change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                      rw [hoddPart, iterSyracuse_add step 1 z0]
                      rfl
                    exact ih (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) [] [] initGaps z0
                      hcert (by omega) hz0_odd trivial (by omega) (by simpa [hsg0] using hsum_eq)
                      (by simp [lastCluster]) hnext hpot_z0
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases h8 : 8 ≤ step
                · simp only [h8, ↓reduceIte] at hcert; cases hcert
                · simp only [h8, ↓reduceIte] at hcert
                  have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) =
                      iterSyracuse (step + 1) z0 := by
                    change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                    rw [hoddPart, iterSyracuse_add step 1 z0]
                    rfl
                  exact ih (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) [] [] initGaps z0
                    hcert (by omega) hz0_odd trivial (by omega) (by simpa [hsg0] using hsum_eq)
                    (by simp [lastCluster]) hnext hpot_z0
      | cons p rs =>
        rcases p with ⟨gmin1, c1⟩
        cases gs with
        | nil => cases hv
        | cons g1 gs' =>
          obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
          rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
          · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
            simp only [hbeq, ↓reduceIte] at hcert
            obtain ⟨hev_tot, hhalf_tot⟩ :=
              evalClusters_even_halve_55b c0 gmin1 c1 rs g1 gs' hc0_ev (by omega)
            have hhalf_odd :
                oddPart (c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs') =
                  iterSyracuse step z0 := by
              rw [← hhalf_tot, oddPart_half_of_even_55b _ hm_pos hev_tot]
              exact hoddPart
            by_cases hg2 : 2 ≤ gmin1
            · simp only [hg2, ↓reduceIte] at hcert
              have hv_next : ValidGaps ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') :=
                ⟨by omega, by omega, hv_rs⟩
              have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                simp only [sumGaps] at hrem ⊢; omega
              have hsum_next : sumGaps ((g1 - 1) :: gs') + (gapLoss + 1) = initGaps := by
                simp only [sumGaps] at hsum_eq ⊢; omega
              exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') initGaps z0
                hcert hstep8 hz0_odd hv_next hrem_next hsum_next hlast hhalf_odd hpot_z0
            · simp only [hg2, ↓reduceIte, Bool.and_eq_true] at hcert
              rcases Nat.lt_or_ge g1 2 with hg1_lt | hg1_ge2
              · have hg1_eq : g1 = 1 := by omega
                have hsub0 : g1 - 1 = 0 := by omega
                have hnext_ev :
                    evalClusters (c0 / 2 + c1) rs gs' =
                      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
                  rw [hsub0, Nat.pow_zero, Nat.one_mul]
                  cases rs with
                  | nil =>
                    cases gs' with
                    | nil => rfl
                    | cons _ _ => cases hv_rs
                  | cons p2 rs2 =>
                    cases gs' with
                    | nil => cases hv_rs
                    | cons g2 gs2 =>
                      simp only [evalClusters]
                      omega
                have hrem_next : remBits - 1 ≤ sumGaps gs' := by
                  simp only [sumGaps, hg1_eq] at hrem; omega
                have hsum_next : sumGaps gs' + (gapLoss + 1) = initGaps := by
                  simp only [sumGaps, hg1_eq] at hsum_eq; omega
                have hlast_next : 1 ≤ lastCluster (c0 / 2 + c1) rs := by
                  cases rs with
                  | nil =>
                    have hc1_pos : 1 ≤ c1 := hlast
                    simp only [lastCluster]
                    omega
                  | cons p2 rs2 => exact hlast
                rw [← hnext_ev] at hhalf_odd
                exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs gs' initGaps z0
                  hcert.1 hstep8 hz0_odd hv_rs hrem_next hsum_next hlast_next hhalf_odd hpot_z0
              · have hv_next : ValidGaps ((1, c1) :: rs) ((g1 - 1) :: gs') :=
                  ⟨by omega, by omega, hv_rs⟩
                have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                  simp only [sumGaps] at hrem ⊢; omega
                have hsum_next : sumGaps ((g1 - 1) :: gs') + (gapLoss + 1) = initGaps := by
                  simp only [sumGaps] at hsum_eq ⊢; omega
                exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                  ((1, c1) :: rs) ((g1 - 1) :: gs') initGaps z0
                  hcert.2 hstep8 hz0_odd hv_next hrem_next hsum_next hlast hhalf_odd hpot_z0
          · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
            have hev_odd :
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 1 :=
              evalClusters_odd_of_c0_odd_55b c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                ⟨hg1_pos, hg1_le, hv_rs⟩
            have hev_eq :
                evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') = iterSyracuse step z0 := by
              rw [← oddPart_of_odd_55b _ hev_odd]
              exact hoddPart
            obtain ⟨hpop_eq, h101_le, hlo_ev, hhi_ev⟩ :=
              strict_disjoint_invariants ((gmin1, c1) :: rs) c0 (g1 :: gs') hdisj
                ⟨hg1_pos, hg1_le, hv_rs⟩ hlast
            have hbl_eq : bitLen (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                sumGaps (g1 :: gs') + bitLen (lastCluster c0 ((gmin1, c1) :: rs)) :=
              bitLen_of_gap_bracket_55b (sumGaps (g1 :: gs')) (lastCluster c0 ((gmin1, c1) :: rs))
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) hlast hlo_ev hhi_ev
            have hmin_pop : Nat.min (sumClusterPop64 c0 ((gmin1, c1) :: rs)) 16 ≤
                Nat.min (popcount (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs'))) 16 := by
              rw [hpop_eq]
              exact Nat.le_refl _
            have hmin_101 : Nat.min (sumCluster101 c0 ((gmin1, c1) :: rs)) 16 ≤
                Nat.min (adj101Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs'))) 16 :=
              Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h101_le, Nat.min_le_right _ _⟩
            have hpot_ub :
                twoBodyPot (iterSyracuse step z0) ≤
                  16 * sumGaps (g1 :: gs') +
                    (16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 160 -
                      5 * Nat.min (sumClusterPop64 c0 ((gmin1, c1) :: rs)) 16 -
                      2 * Nat.min (sumCluster101 c0 ((gmin1, c1) :: rs)) 16) := by
              rw [← hev_eq]
              unfold twoBodyPot
              rw [hbl_eq, bitLenFast64_eq_bitLen]
              omega
            have hdist : 16 * initGaps = 16 * sumGaps (g1 :: gs') + 16 * gapLoss := by
              rw [← hsum_eq, Nat.mul_add]
            by_cases h1s : 1 ≤ step
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases hlt :
                  16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 160 -
                    5 * Nat.min (sumClusterPop64 c0 ((gmin1, c1) :: rs)) 16 -
                    2 * Nat.min (sumCluster101 c0 ((gmin1, c1) :: rs)) 16 < rhsLB + 16 * gapLoss
              · refine ⟨step, h1s, hstep8, ?_⟩
                omega
              · simp only [hlt, ↓reduceIte] at hcert
                by_cases h8 : 8 ≤ step
                · simp only [h8, ↓reduceIte] at hcert; cases hcert
                · simp only [h8, ↓reduceIte] at hcert
                  obtain ⟨hv_next, hstep_eq⟩ :=
                    evalClusters_odd_step_55b c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                      ⟨hg1_pos, hg1_le, hv_rs⟩
                  have hoddPart' :
                      oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                        (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                    rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                    rfl
                  have hlast' := lastCluster_pos_mul3 ((gmin1, c1) :: rs) c0 hlast
                  exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                    (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                    hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases h8 : 8 ≤ step
              · simp only [h8, ↓reduceIte] at hcert; cases hcert
              · simp only [h8, ↓reduceIte] at hcert
                obtain ⟨hv_next, hstep_eq⟩ :=
                  evalClusters_odd_step_55b c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                    ⟨hg1_pos, hg1_le, hv_rs⟩
                have hoddPart' :
                    oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                      (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                  rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                  rfl
                have hlast' := lastCluster_pos_mul3 ((gmin1, c1) :: rs) c0 hlast
                exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                  (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                  hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0

private theorem adj101Count_add_one_le_popcount (n : Nat) (hn : 1 ≤ n) :
    adj101Count n + 1 ≤ popcount n := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → adj101Count m + 1 ≤ popcount m) n ?_ hn
  intro m ih hm
  rcases Nat.lt_or_ge m 5 with hm5 | hm5
  · rw [adj101Count_lt_five hm5]
    rcases Nat.eq_zero_or_pos (popcount m) with hp0 | hp_pos
    · have hz := (popcount_eq_zero_iff m).mp hp0
      omega
    · omega
  · have hdiv_pos : 1 ≤ m / 2 := by omega
    have ih' := ih (m / 2) (by omega) hdiv_pos
    rw [adj101Count_step hm5, popcount_step m hm]
    rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_odd
    · have hbeq : (m % 8 == 5) = false := beq_false_of_ne (by omega)
      simp [hbeq, hm_ev]
      omega
    · rw [hm_odd]
      by_cases h5 : m % 8 = 5
      · have hbeq : (m % 8 == 5) = true := beq_iff_eq.mpr h5
        simp [hbeq]
        omega
      · have hbeq : (m % 8 == 5) = false := beq_false_of_ne h5
        simp [hbeq]
        omega

private theorem two_pow_sumGaps_le_evalUnit :
    ∀ (k : Nat) (gs : List Nat),
      ValidGaps (List.replicate k (1, 1)) gs →
      2 ^ (sumGaps gs) ≤ evalClusters 1 (List.replicate k (1, 1)) gs ∧
      evalClusters 1 (List.replicate k (1, 1)) gs < 2 ^ (sumGaps gs + 1) ∧
      lastCluster 1 (List.replicate k (1, 1)) = 1
  | 0, [], _ => by simp [evalClusters, sumGaps, lastCluster]
  | 0, _ :: _, hv => by cases hv
  | _ + 1, [], hv => by cases hv
  | k + 1, g :: gs', hv => by
    obtain ⟨hg1, _, hv'⟩ := hv
    obtain ⟨ih_lo, ih_hi, ih_last⟩ := two_pow_sumGaps_le_evalUnit k gs' hv'
    simp only [List.replicate_succ, evalClusters, sumGaps, lastCluster]
    have h2g : 2 ≤ 2 ^ g := by
      have hsp : g = 1 + (g - 1) := by omega
      rw [hsp, Nat.pow_add, Nat.pow_one]
      have hpos := one_le_pow_pos 2 (g - 1) (by decide)
      omega
    have hmul_lo : 2 ^ g * 2 ^ sumGaps gs' ≤ 2 ^ g * evalClusters 1 (List.replicate k (1, 1)) gs' :=
      Nat.mul_le_mul_left (2 ^ g) ih_lo
    have hmul_hi : 2 ^ g * (evalClusters 1 (List.replicate k (1, 1)) gs' + 1) ≤
        2 ^ g * 2 ^ (sumGaps gs' + 1) :=
      Nat.mul_le_mul_left (2 ^ g) ih_hi
    rw [← Nat.pow_add] at hmul_lo
    have hexp : 2 ^ g * 2 ^ (sumGaps gs' + 1) = 2 ^ (g + sumGaps gs' + 1) := by
      rw [← Nat.pow_add, Nat.add_assoc]
    rw [Nat.mul_add, Nat.mul_one, hexp] at hmul_hi
    exact ⟨by omega, by omega, ih_last⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem twoBody_q2_cert_55b :
    certifyTwoBodyDrop 200 0 27 0 164 1 [(1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem twoBody_q3_cert_55b :
    certifyTwoBodyDrop 200 0 27 0 157 1 [(1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem twoBody_q4_cert_55b :
    certifyTwoBodyDrop 200 0 27 0 150 1 [(1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem twoBody_q5_cert_55b :
    certifyTwoBodyDrop 200 0 27 0 143 1 [(1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem twoBody_q6_cert_55b :
    certifyTwoBodyDrop 200 0 27 0 136 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

/-- **Track B Primal Theorem (Variable-Horizon 2-Body Drop on `popcount ≤ 6` Above `2^27`):**
    for **every** odd `x > 134,217,728` with `popcount x ≤ 6`, there exists a state-dependent
    Syracuse stopping time `1 ≤ k ≤ 8` strictly decreasing `twoBodyPot (iterSyracuse k x) < twoBodyPot x`. -/
theorem odd_gt_134m_popcount_le_six_twoBody_drop (x : Nat)
    (hx : 134217728 < x) (hx_odd : x % 2 = 1) (hpop : popcount x ≤ 6) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ twoBodyPot (iterSyracuse k x) < twoBodyPot x := by
  have hge2 : 2 ≤ popcount x := by
    rcases Nat.eq_zero_or_pos (x / 2) with h0 | _
    · omega
    · have hp_nz : popcount (x / 2) ≠ 0 := by
        intro hz
        have := (popcount_eq_zero_iff (x / 2)).mp hz
        omega
      rw [popcount_step x (by omega), hx_odd]
      omega
  have run_cert : ∀ (k rhsLB : Nat),
      popcount x = k + 1 →
      k ≤ 5 →
      rhsLB = 16 + 160 - 5 * (k + 1) - 2 * k →
      certifyTwoBodyDrop 200 0 27 0 rhsLB 1 (List.replicate k (1, 1)) = true →
      ∃ t : Nat, 1 ≤ t ∧ t ≤ 8 ∧ twoBodyPot (iterSyracuse t x) < twoBodyPot x := by
    intro k rhsLB hpk hk5 hrhs hcert
    obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp k x hx_odd hpk
    obtain ⟨hlo, hhi, hlast_eq⟩ := two_pow_sumGaps_le_evalUnit k gs hv
    rw [← heq] at hlo hhi
    have hpow27 : 2 ^ 27 < 2 ^ (sumGaps gs + 1) := by
      have h27 : 2 ^ 27 = 134217728 := by decide
      omega
    have hrem27 : 27 ≤ sumGaps gs := by
      rcases Nat.lt_or_ge (sumGaps gs) 27 with hbad | hok
      · have hle_exp : sumGaps gs + 1 ≤ 27 := hbad
        have hpow_le := pow_le_pow_55b hle_exp
        omega
      · exact hok
    have hodd_ev : oddPart (evalClusters 1 (List.replicate k (1, 1)) gs) = iterSyracuse 0 x := by
      rw [← heq]
      exact oddPart_of_odd_55b x hx_odd
    have hbl_x : bitLen x = sumGaps gs + 1 := by
      have hlo' : 2 ^ sumGaps gs * 1 ≤ x := by simpa using hlo
      have hhi' : x < 2 ^ sumGaps gs * (1 + 1) := by
        rw [Nat.pow_succ] at hhi
        omega
      have h1 : bitLen 1 = 1 := by
        rw [← bitLenFast64_eq_bitLen]
        decide
      simpa [h1] using bitLen_of_gap_bracket_55b (sumGaps gs) 1 x (by decide) hlo' hhi'
    have h101_le : adj101Count x ≤ k := by
      have h1 := adj101Count_add_one_le_popcount x (by omega)
      omega
    have hmin_101 : Nat.min (adj101Count x) 16 ≤ Nat.min k 16 :=
      Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h101_le, Nat.min_le_right _ _⟩
    have hmin_pop : Nat.min (k + 1) 16 = k + 1 := Nat.min_eq_left (by omega)
    have hmin_k : Nat.min k 16 = k := Nat.min_eq_left (by omega)
    have hpot_ge : 16 * sumGaps gs + rhsLB ≤ twoBodyPot x := by
      unfold twoBodyPot
      rw [hbl_x, hpk, hmin_pop]
      omega
    exact certifyTwoBodyDrop_sound 200 0 27 0 rhsLB 1 (List.replicate k (1, 1)) gs
      (sumGaps gs) x hcert (by decide) hx_odd hv hrem27 (Nat.add_zero _)
      (by rw [hlast_eq]; decide) hodd_ev hpot_ge
  rcases (show popcount x = 2 ∨ popcount x = 3 ∨ popcount x = 4 ∨ popcount x = 5 ∨ popcount x = 6 by omega) with
    hp | hp | hp | hp | hp
  · exact run_cert 1 164 hp (by omega) rfl twoBody_q2_cert_55b
  · exact run_cert 2 157 hp (by omega) rfl twoBody_q3_cert_55b
  · exact run_cert 3 150 hp (by omega) rfl twoBody_q4_cert_55b
  · exact run_cert 4 143 hp (by omega) rfl twoBody_q5_cert_55b
  · exact run_cert 5 136 hp (by omega) rfl twoBody_q6_cert_55b

/-- Explicit Non-Vacuity Witness for `odd_gt_134m_popcount_le_six_twoBody_drop` (`x = 2^27 + 31`). -/
example : ∃ n : Nat, 134217728 < n ∧ n % 2 = 1 ∧ popcount n ≤ 6 ∧
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ twoBodyPot (iterSyracuse k n) < twoBodyPot n) :=
  ⟨134217759, by decide, by decide, by decide,
    odd_gt_134m_popcount_le_six_twoBody_drop 134217759 (by decide) (by decide) (by decide)⟩

end CollatzLean

