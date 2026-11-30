import CollatzLean.InverseTreeLyapunov
import CollatzLean.HigherConvergents
import CollatzLean.PopcountEight

namespace CollatzLean

/-!
# Phase 16E: Inverse Syracuse Path Surjectivity, Arakelov Carry-Height (`bitLen`), & Cycle Synthesis

Connects the Phase 15 inverse Syracuse tree (`InverseTreeLyapunov.lean`), Kummer carry-valuation
dynamics (`CycleCarryLaw.lean`), `bitLen` height (`LaurentSimonsDeWeger.lean`), higher convergents
(`HigherConvergents.lean`), and `popcount ≤ 8` obstruction (`PopcountEight.lean`):

1. **`invSyracusePath_sound` & `odd_reaches_one_iff_in_inverse_tree`:**
   For any sequence of `2`-adic exponents `es = [e₁, ..., e_k]`, `invSyracusePath es = some n`
   iff every inverse Syracuse step stays odd in `ℕ≥1` and reaches `1` after `k` Syracuse steps
   along `es`, yielding **`collatz_iff_inverse_syracuse_surjective`**.
2. **`bitLen_oddPart_add_val2` & `syracuse_bitLen_carry_sandwich`:**
   Proves the exact two-sided Arakelov carry-height law for every odd `n ≥ 1`:
   `bitLen n + 1 ≤ bitLen (syracuseStep n) + addCarries (3 * n) 1 ≤ bitLen n + 2`,
   forcing **`carry_avalanche_ge_three_drops_bitLen`**: any `3 ≤ addCarries (3 * n) 1` strictly
   drops binary bit-length in one Syracuse step (`bitLen (syracuseStep n) < bitLen n`).
3. **`master_nontrivial_cycle_obstructions`:**
   Synthesizes the Phase 14–16 unconditional cycle constraints (`n ≥ 2,097,153`, `p ≥ 12,824`,
   odd `popcount ≥ 9`, `m ≤ 91 ⇒ p ≥ 40,328`, `m ≤ 22 ⇒ p ≥ 205,078`).
-/

/-- Checked inverse Syracuse step from `m` at exponent `e`: returns `(2^e * m - 1) / 3`
    when `1 ≤ e`, divisible by `3`, and resulting in a positive odd integer. -/
def invSyracuseStepChecked (e m : Nat) : Option Nat :=
  if 1 ≤ e ∧ (2 ^ e * m - 1) % 3 = 0 ∧ ((2 ^ e * m - 1) / 3) % 2 = 1 ∧
      1 ≤ (2 ^ e * m - 1) / 3 then
    some ((2 ^ e * m - 1) / 3)
  else
    none

/-- Reverse inverse Syracuse walk starting from target `m` along `2`-adic exponent list `es`. -/
def invSyracuseFrom : List Nat → Nat → Option Nat
  | [], m => some m
  | e :: es, m =>
    match invSyracuseFrom es m with
    | none => none
    | some prev => invSyracuseStepChecked e prev

/-- Inverse Syracuse walk rooted at `1` along `2`-adic exponent path `es`. -/
def invSyracusePath (es : List Nat) : Option Nat :=
  invSyracuseFrom es 1

/-- Canonical `2`-adic valuation word `[v₂(3 x₀ + 1), ..., v₂(3 x_{k-1} + 1)]` along `k` Syracuse steps. -/
def syracuseVal2Word : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => val2 (3 * n + 1) :: syracuseVal2Word k (syracuseStep n)

private theorem oddPart_two_mul_16e (m : Nat) (hm : 1 ≤ m) :
    oddPart (2 * m) = oddPart m := by
  have hm2 : 0 < 2 * m ∧ (2 * m) % 2 = 0 := by omega
  rw [oddPart]
  simp only [hm2, and_self, ↓reduceDIte]
  have hd : (2 * m) / 2 = m := by omega
  rw [hd]

private theorem oddPart_of_odd_16e (m : Nat) (hm : m % 2 = 1) :
    oddPart m = m := by
  rw [oddPart]
  split
  · omega
  · rfl

private theorem oddPart_two_pow_mul_16e (e m : Nat) (hm_odd : m % 2 = 1) :
    oddPart (2 ^ e * m) = m := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_16e m hm_odd
  | succ e ih =>
    have hm_pos : 1 ≤ m := by omega
    have hpow_pos : 1 ≤ 2 ^ e * m :=
      Nat.mul_pos (one_le_pow_pos 2 e (by omega)) hm_pos
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc 2 (2 ^ e) m,
        oddPart_two_mul_16e _ hpow_pos, ih]

private theorem iterCollatz_val2_oddPart (m : Nat) (hm : 1 ≤ m) :
    iterCollatz (val2 m) m = oddPart m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → iterCollatz (val2 z) z = oddPart z) m ?_ hm
  intro z ih hz
  rw [val2, oddPart]
  split
  · rename_i h
    have hstep : collatzStep z = z / 2 := by
      unfold collatzStep
      simp only [h.2, ↓reduceIte]
    have hdiv_pos : 1 ≤ z / 2 := by omega
    have ih' := ih (z / 2) (by omega) hdiv_pos
    change iterCollatz (val2 (z / 2) + 1) z = oddPart (z / 2)
    have hadd : val2 (z / 2) + 1 = 1 + val2 (z / 2) := by omega
    rw [hadd, iterCollatz_add]
    have h1 : iterCollatz 1 z = z / 2 := by simp only [iterCollatz, hstep]
    rw [h1]
    exact ih'
  · rename_i h
    have hne : val2 z = 0 := by
      rw [val2]
      split
      · contradiction
      · rfl
    have heq : (0 : Nat) = 0 := rfl
    simp [iterCollatz]

private theorem syracuse_embeds_collatz (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    iterCollatz (1 + val2 (3 * n + 1)) n = syracuseStep n := by
  have h1 : collatzStep n = 3 * n + 1 := by
    have hne : n % 2 ≠ 0 := by omega
    unfold collatzStep
    simp only [hne, ↓reduceIte]
  rw [iterCollatz_add]
  have hc1 : iterCollatz 1 n = 3 * n + 1 := by simp only [iterCollatz, h1]
  rw [hc1, iterCollatz_val2_oddPart (3 * n + 1) (by omega)]
  rfl

private theorem iterSyracuse_embeds_collatz (k n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ t, iterCollatz t n = iterSyracuse k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hsyr_pos : 1 ≤ syracuseStep n := by
      unfold syracuseStep
      exact oddPart_pos (3 * n + 1) (by omega)
    have hsyr_odd : (syracuseStep n) % 2 = 1 := syracuseStep_odd n
    obtain ⟨t', ht'⟩ := ih (syracuseStep n) hsyr_pos hsyr_odd
    refine ⟨(1 + val2 (3 * n + 1)) + t', ?_⟩
    rw [iterCollatz_add, syracuse_embeds_collatz n hn hodd]
    exact ht'

private theorem invSyracuseFrom_sound (es : List Nat) (r n : Nat) (hr : 1 ≤ r) (hrodd : r % 2 = 1)
    (h : invSyracuseFrom es r = some n) :
    1 ≤ n ∧ n % 2 = 1 ∧ iterSyracuse es.length n = r := by
  induction es generalizing n with
  | nil =>
    simp only [invSyracuseFrom, Option.some.injEq] at h
    subst h
    exact ⟨hr, hrodd, rfl⟩
  | cons e es ih =>
    simp only [invSyracuseFrom] at h
    cases hrec : invSyracuseFrom es r with
    | none =>
      rw [hrec] at h
      cases h
    | some prev =>
      rw [hrec] at h
      obtain ⟨hprev_pos, hprev_odd, hprev_it⟩ := ih prev hrec
      simp only [invSyracuseStepChecked] at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        have hn_eq : (2 ^ e * prev - 1) / 3 = n := h
        have he1 : 1 ≤ e := hcond.1
        have hdiv3 : (2 ^ e * prev - 1) % 3 = 0 := hcond.2.1
        have hn_odd : n % 2 = 1 := by rw [← hn_eq]; exact hcond.2.2.1
        have hn_pos : 1 ≤ n := by rw [← hn_eq]; exact hcond.2.2.2
        have h2e_pos : 1 ≤ 2 ^ e * prev :=
          Nat.mul_pos (one_le_pow_pos 2 e (by omega)) hprev_pos
        have h3n1 : 3 * n + 1 = 2 ^ e * prev := by omega
        have hsyr : syracuseStep n = prev := by
          unfold syracuseStep
          rw [h3n1]
          exact oddPart_two_pow_mul_16e e prev hprev_odd
        refine ⟨hn_pos, hn_odd, ?_⟩
        simp only [List.length_cons, iterSyracuse, hsyr]
        exact hprev_it
      · cases h

/-- Soundness of the Multi-Step Inverse Syracuse Tree:
    if `invSyracusePath es = some n`, then `n` is a positive odd integer whose orbit reaches `1`
    in `es.length` Syracuse steps (`iterSyracuse es.length n = 1` and `CollatzReachesOne n`). -/
theorem invSyracusePath_sound (es : List Nat) (n : Nat) (h : invSyracusePath es = some n) :
    1 ≤ n ∧ n % 2 = 1 ∧ iterSyracuse es.length n = 1 ∧ CollatzReachesOne n := by
  obtain ⟨hn_pos, hn_odd, hsyr⟩ := invSyracuseFrom_sound es 1 n (by omega) rfl h
  obtain ⟨t, ht⟩ := iterSyracuse_embeds_collatz es.length n hn_pos hn_odd
  exact ⟨hn_pos, hn_odd, hsyr, ⟨t, by rw [ht, hsyr]⟩⟩

private theorem iterCollatz_div2_chain (k v x : Nat) (hk : k ≤ v) :
    iterCollatz k (2 ^ v * x) = 2 ^ (v - k) * x := by
  induction k generalizing v with
  | zero => simp [iterCollatz]
  | succ k ih =>
    have hv : 1 ≤ v := by omega
    have h2v : 2 ^ v * x = 2 * (2 ^ (v - 1) * x) := by
      have hsp : v = (v - 1) + 1 := by omega
      calc
        2 ^ v * x = 2 ^ ((v - 1) + 1) * x := by rw [← hsp]
        _ = (2 ^ (v - 1) * 2) * x := by rw [Nat.pow_succ]
        _ = 2 * (2 ^ (v - 1) * x) := by
              rw [Nat.mul_comm (2 ^ (v - 1)) 2, Nat.mul_assoc]
    have hev : (2 ^ v * x) % 2 = 0 := by rw [h2v]; omega
    have hstep : collatzStep (2 ^ v * x) = 2 ^ (v - 1) * x := by
      unfold collatzStep
      simp only [hev, ↓reduceIte]
      rw [h2v]
      omega
    have hsub : v - 1 - k = v - (k + 1) := by omega
    simp only [iterCollatz, hstep]
    rw [ih (v - 1) (by omega), hsub]

private theorem reaches_one_implies_syracuse_reaches_one (t n : Nat)
    (hn : 1 ≤ n) (hodd : n % 2 = 1) (ht : iterCollatz t n = 1) :
    ∃ d, iterSyracuse d n = 1 := by
  refine Nat.strongRecOn (motive := fun T => ∀ m, 1 ≤ m → m % 2 = 1 → iterCollatz T m = 1 →
    ∃ d, iterSyracuse d m = 1) t ?_ n hn hodd ht
  intro T ih m hm hm_odd hTm
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, rfl⟩
  · have hm3 : 3 ≤ m := by omega
    let v := val2 (3 * m + 1)
    have hv_pos : 1 ≤ v := by
      dsimp [v]
      rw [val2]
      have hev : 0 < 3 * m + 1 ∧ (3 * m + 1) % 2 = 0 := by omega
      simp only [hev, and_self, ↓reduceDIte]
      omega
    have hT_ge : 1 + v ≤ T := by
      rcases Nat.lt_or_ge T (1 + v) with hT_lt | hT_ok
      · exfalso
        rcases Nat.eq_zero_or_pos T with rfl | hTpos
        · have h0 : iterCollatz 0 m = m := rfl
          omega
        · have h1m : collatzStep m = 3 * m + 1 := by
            have hne : m % 2 ≠ 0 := by omega
            unfold collatzStep
            simp only [hne, ↓reduceIte]
          have hT1 : T = 1 + (T - 1) := by omega
          rw [hT1, iterCollatz_add] at hTm
          have hc1 : iterCollatz 1 m = 3 * m + 1 := by simp only [iterCollatz, h1m]
          rw [hc1] at hTm
          have hfact := two_pow_val2_mul_oddPart (3 * m + 1) (by omega)
          have hd : v = val2 (3 * m + 1) := rfl
          rw [← hd] at hfact
          rw [← hfact] at hTm
          rw [iterCollatz_div2_chain (T - 1) v (oddPart (3 * m + 1)) (by omega)] at hTm
          have h2pow : 2 ≤ 2 ^ (v - (T - 1)) := by
            have hsp : v - (T - 1) = 1 + (v - (T - 1) - 1) := by omega
            rw [hsp, Nat.pow_add]
            have hp := one_le_pow_pos 2 (v - (T - 1) - 1) (by omega)
            omega
          have hoddp := oddPart_pos (3 * m + 1) (by omega)
          have hm2_ge : 2 ≤ 2 ^ (v - (T - 1)) * oddPart (3 * m + 1) :=
            Nat.mul_le_mul h2pow hoddp
          omega
      · exact hT_ok
    let T' := T - (1 + v)
    have hT'_lt : T' < T := by omega
    have hT_sp : T = (1 + v) + T' := by omega
    rw [hT_sp, iterCollatz_add, syracuse_embeds_collatz m hm hm_odd] at hTm
    have hs_pos : 1 ≤ syracuseStep m := by
      unfold syracuseStep
      exact oddPart_pos (3 * m + 1) (by omega)
    have hs_odd : (syracuseStep m) % 2 = 1 := syracuseStep_odd m
    obtain ⟨d, hd⟩ := ih T' hT'_lt (syracuseStep m) hs_pos hs_odd hTm
    exact ⟨d + 1, by simp only [iterSyracuse]; exact hd⟩

private theorem syracuse_reaches_one_in_invTree :
    ∀ (d n : Nat), 1 ≤ n → n % 2 = 1 → iterSyracuse d n = 1 →
      invSyracusePath (syracuseVal2Word d n) = some n := by
  intro d
  induction d with
  | zero =>
    intro n _ _ hn
    simp only [iterSyracuse] at hn
    subst hn
    rfl
  | succ d ih =>
    intro n hn hn_odd hsy
    have hs_pos : 1 ≤ syracuseStep n := by
      unfold syracuseStep
      exact oddPart_pos (3 * n + 1) (by omega)
    have hs_odd : (syracuseStep n) % 2 = 1 := syracuseStep_odd n
    simp only [iterSyracuse] at hsy
    have ih' := ih (syracuseStep n) hs_pos hs_odd hsy
    simp only [invSyracusePath, syracuseVal2Word, invSyracuseFrom] at ih' ⊢
    rw [ih']
    have he1 : 1 ≤ val2 (3 * n + 1) := by
      rw [val2]
      have hev : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := by omega
      simp only [hev, and_self, ↓reduceDIte]
      omega
    have hfact : 2 ^ val2 (3 * n + 1) * syracuseStep n = 3 * n + 1 :=
      two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
    have hdiv3 : (2 ^ val2 (3 * n + 1) * syracuseStep n - 1) % 3 = 0 := by omega
    have hquot : (2 ^ val2 (3 * n + 1) * syracuseStep n - 1) / 3 = n := by omega
    simp only [invSyracuseStepChecked, he1, hdiv3, hquot, hn_odd, hn, and_self, ↓reduceIte]

/-- Odd Inverse Syracuse Completeness Equivalence:
    an odd integer `n ≥ 1` reaches `1` under Collatz iteration iff `n` appears in the
    checked inverse Syracuse tree rooted at `1`. -/
theorem odd_reaches_one_iff_in_inverse_tree (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    CollatzReachesOne n ↔ ∃ es, invSyracusePath es = some n := by
  constructor
  · intro ⟨t, ht⟩
    obtain ⟨d, hd⟩ := reaches_one_implies_syracuse_reaches_one t n hn hodd ht
    exact ⟨syracuseVal2Word d n, syracuse_reaches_one_in_invTree d n hn hodd hd⟩
  · intro ⟨es, hes⟩
    exact (invSyracusePath_sound es n hes).2.2.2

/-- Inverse Syracuse Tree Equivalence for the Global Collatz Conjecture:
    `CollatzConjecture` holds on all of `ℕ≥1` iff `invSyracusePath` is surjective onto
    all positive odd integers (`{1, 3, 5, 7, ...}`). -/
theorem collatz_iff_inverse_syracuse_surjective :
    CollatzConjecture ↔ ∀ n, 1 ≤ n → n % 2 = 1 → ∃ es, invSyracusePath es = some n := by
  constructor
  · intro hcol n hn hodd
    exact (odd_reaches_one_iff_in_inverse_tree n hn hodd).mp (hcol n hn)
  · intro hsurj m hm
    have hfact := two_pow_val2_mul_oddPart m hm
    have ho_pos : 1 ≤ oddPart m := oddPart_pos m hm
    have ho_odd : (oddPart m) % 2 = 1 := oddPart_odd m hm
    obtain ⟨es, hes⟩ := hsurj (oddPart m) ho_pos ho_odd
    obtain ⟨t, ht⟩ := (odd_reaches_one_iff_in_inverse_tree (oddPart m) ho_pos ho_odd).mpr ⟨es, hes⟩
    refine ⟨val2 m + t, ?_⟩
    rw [iterCollatz_add, iterCollatz_val2_oddPart m hm]
    exact ht

private theorem bitLen_pos_step_16e (m : Nat) (hm : 1 ≤ m) :
    bitLen m = bitLen (m / 2) + 1 := by
  have hne : m ≠ 0 := by omega
  rw [bitLen]
  simp only [hne, ↓reduceDIte]

private theorem bitLen_mono_16e {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  refine Nat.strongRecOn (motive := fun x => ∀ y, x ≤ y → bitLen x ≤ bitLen y) a ?_ b h
  intro x ih y hxy
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [bitLen]; simp
  · have hy : 1 ≤ y := by omega
    rw [bitLen_pos_step_16e x hx, bitLen_pos_step_16e y hy]
    have hdiv := ih (x / 2) (by omega) (y / 2) (by omega)
    omega

/-- Exact Bit-Length Conservation Under `oddPart` Factorization (`m ≥ 1`):
    `bitLen (oddPart m) + val2 m = bitLen m`. -/
theorem bitLen_oddPart_add_val2 (m : Nat) (hm : 1 ≤ m) :
    bitLen (oddPart m) + val2 m = bitLen m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → bitLen (oddPart z) + val2 z = bitLen z) m ?_ hm
  intro z ih hz
  rcases Nat.mod_two_eq_zero_or_one z with hev | hodd
  · have hpos2 : 0 < z ∧ z % 2 = 0 := ⟨hz, hev⟩
    have ho : oddPart z = oddPart (z / 2) := by
      rw [oddPart]
      simp only [hpos2, and_self, ↓reduceDIte]
    have hv : val2 z = val2 (z / 2) + 1 := by
      rw [val2]
      simp only [hpos2, and_self, ↓reduceDIte]
    have ih' := ih (z / 2) (by omega) (by omega)
    rw [ho, hv, bitLen_pos_step_16e z hz]
    omega
  · have hnot : ¬ (0 < z ∧ z % 2 = 0) := by omega
    have ho : oddPart z = z := by
      rw [oddPart]
      simp only [hnot, ↓reduceDIte]
    have hv : val2 z = 0 := by
      rw [val2]
      simp only [hnot, ↓reduceDIte]
    rw [ho, hv, Nat.add_zero]

private theorem bitLen_of_lt_two_pow (m k : Nat) (h : m < 2 ^ k) : bitLen m ≤ k := by
  rcases Nat.lt_or_ge k (bitLen m) with hlt | hle
  · exfalso
    have hge1 : 1 ≤ bitLen m := by omega
    have hpow_lo := two_pow_bitLen_sub_one_le m (by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · have hz : bitLen 0 = 0 := by rw [bitLen]; simp
        omega
      · exact hp)
    have hpow_le : 2 ^ k ≤ 2 ^ (bitLen m - 1) := by
      have hexp : k ≤ bitLen m - 1 := by omega
      have hsp : bitLen m - 1 = k + (bitLen m - 1 - k) := by omega
      rw [hsp, Nat.pow_add]
      have hp := one_le_pow_pos 2 (bitLen m - 1 - k) (by omega)
      have hm1 := Nat.mul_le_mul_left (2 ^ k) hp
      omega
    omega
  · exact hle

private theorem bitLen_ge_of_two_pow_le (m k : Nat) (h : 2 ^ k ≤ m) : k + 1 ≤ bitLen m := by
  have hm_lt := lt_two_pow_bitLen m
  rcases Nat.lt_or_ge (bitLen m) (k + 1) with hlt | hge
  · exfalso
    have hle : bitLen m ≤ k := by omega
    have hsp : k = bitLen m + (k - bitLen m) := by omega
    have hpow_le : 2 ^ bitLen m ≤ 2 ^ k := by
      rw [hsp, Nat.pow_add]
      have hp := one_le_pow_pos 2 (k - bitLen m) (by omega)
      have hm1 := Nat.mul_le_mul_left (2 ^ bitLen m) hp
      omega
    omega
  · exact hge

/-- Exact Two-Sided Arakelov Carry-Height Sandwich for `syracuseStep`:
    for every odd positive integer `n`,
    `bitLen n + 1 ≤ bitLen (syracuseStep n) + addCarries (3 * n) 1 ≤ bitLen n + 2`. -/
theorem syracuse_bitLen_carry_sandwich (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    bitLen n + 1 ≤ bitLen (syracuseStep n) + addCarries (3 * n) 1 ∧
    bitLen (syracuseStep n) + addCarries (3 * n) 1 ≤ bitLen n + 2 := by
  have hsum : bitLen (syracuseStep n) + addCarries (3 * n) 1 = bitLen (3 * n + 1) := by
    rw [addCarries_plus_one_eq_val2]
    exact bitLen_oddPart_add_val2 (3 * n + 1) (by omega)
  rw [hsum]
  have hlo_n := two_pow_bitLen_sub_one_le n hn
  have hhi_n := lt_two_pow_bitLen n
  have hbl_pos : 1 ≤ bitLen n := by
    rw [bitLen_pos_step_16e n hn]
    omega
  have hpow_lo : 2 ^ bitLen n ≤ 3 * n + 1 := by
    have hsp : bitLen n = (bitLen n - 1) + 1 := by omega
    have h2 : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
      calc
        2 ^ bitLen n = 2 ^ ((bitLen n - 1) + 1) := by rw [← hsp]
        _ = 2 ^ (bitLen n - 1) * 2 := Nat.pow_succ 2 _
        _ = 2 * 2 ^ (bitLen n - 1) := Nat.mul_comm _ 2
    rw [h2]
    omega
  have hpow_hi : 3 * n + 1 < 2 ^ (bitLen n + 2) := by
    have h4 : 2 ^ (bitLen n + 2) = 4 * 2 ^ bitLen n := by
      have h22 : 2 ^ 2 = 4 := rfl
      rw [Nat.pow_add, h22, Nat.mul_comm _ 4]
    rw [h4]
    omega
  exact ⟨bitLen_ge_of_two_pow_le (3 * n + 1) (bitLen n) hpow_lo,
    bitLen_of_lt_two_pow (3 * n + 1) (bitLen n + 2) hpow_hi⟩

/-- Corollary: any `+1` carry avalanche of size `≥ 3` (`8 ∣ 3n + 1`) strictly reduces
    Arakelov binary height in one Syracuse step (`bitLen (syracuseStep n) < bitLen n`). -/
theorem carry_avalanche_ge_three_drops_bitLen (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1)
    (hc : 3 ≤ addCarries (3 * n) 1) :
    bitLen (syracuseStep n) < bitLen n := by
  have hle := (syracuse_bitLen_carry_sandwich n hn hodd).2
  omega

/-- Master Phase 16 Unconditional Cycle Obstruction Synthesis:
    every hypothetical nontrivial Collatz cycle `(n, p)` in `ℕ` must simultaneously satisfy:
    1. All visited states exceed **`2,097,152`** (`2^21`);
    2. Global period **`p ≥ 12,824`** (`o ≥ 4,961`, `e ≥ 7,863`);
    3. At least one odd state with binary Hamming weight **`popcount ≥ 9`** (`PopcountEight`);
    4. Any `≤ 91`-circuit decomposition has period **`≥ 40,328`** (`m ≤ 22 ⇒ p ≥ 205,078`). -/
theorem master_nontrivial_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 2097153 ≤ iterCollatz j n) ∧
    (4961 ≤ oddSteps p n ∧ 7863 ≤ evenSteps p n ∧ 12824 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 9 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 91 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 22 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) := by
  refine ⟨nontrivial_cycle_all_ge_2097153 n p hn hp hcyc hnontriv,
    nontrivial_cycle_min_period_12824 n p hn hp hcyc hnontriv, ?_, ?_, ?_⟩
  · by_cases hex : ∃ k, (iterCollatz k n) % 2 = 1 ∧ 9 ≤ popcount (iterCollatz k n)
    · exact hex
    · exfalso
      have hall : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 8 := by
        intro k hk
        rcases Nat.lt_or_ge (popcount (iterCollatz k n)) 9 with hlt | hge
        · omega
        · exact False.elim (hex ⟨k, hk, hge⟩)
      exact hnontriv (no_nontrivial_cycle_odd_popcount_le_eight n p hn hp hcyc hall)
  · intro cs hne hm91 hv hsc
    exact (simons_de_weger_91_circuits_bound cs n hne hm91 hn hv hsc hnontriv).2.2
  · intro cs hne hm22 hv hsc
    exact (simons_de_weger_low_circuits_high_period cs n hne hm22 hn hv hsc hnontriv).2.2

end CollatzLean
