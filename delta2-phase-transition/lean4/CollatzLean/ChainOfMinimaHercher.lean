import CollatzLean.HercherAllPairsCert71

namespace CollatzLean

/-!
# Phase 51B: Conditional Simons–de Weger & Hercher Chain-of-Minima `m`-Cycle Exclusion

Formalizes Simons–de Weger (`m ≤ 68`) and Hercher chain-of-minima / two-rise `AllPairs`
cycle exclusion (`m ≤ 91, 92` under `SieveFloor (2^68)`; `m ≤ 95, 101, 111` under
`SieveFloor (2^71)`), parameterized cleanly on `SieveFloor X` and `EffectiveLaurent23`
(discharged unconditionally via `CollatzAnalytic.effectiveLaurent23_unconditional`).

## References & Attribution
- Mathematical method: J. Simons & B. de Weger, *Acta Arithmetica* 117 (2005) (`simons-deweger2005`);
  C. Hercher, "There are no Collatz m-Cycles with m ≤ 91" (`hercher2022`);
  external sieve floor reference: D. Barina (`barina2021`).
- Lean 4 two-rise / `AllPairs` growth-table inspiration:
  J. Alick (`alick-lean`, `justinalick/collatz-m-cycles-101-lean`) and
  L. Marshall (`marshall-m-cycles`, `LeeMarshall1113/collatz-m-cycles`).
  Independent clean-room formalization in `CollatzLean` + `CollatzAnalytic` using
  `CollatzAnalytic.effectiveLaurent23_unconditional` (zero unproved transcendence axioms).
-/

/-! ### Part 1: Basic Mathlib-Free Arithmetic Helpers & `SieveFloor` -/

private theorem one_le_pow_51b (b e : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

private theorem pow_le_pow_left_51b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_51b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hm := Nat.mul_le_mul_left (b ^ e1) (one_le_pow_51b b (e2 - e1) hb)
  omega

private theorem pow_lt_pow_base_51b {a b e : Nat} (h : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.eq_or_lt_of_le he with h1 | hgt
    · have : e = 0 := by omega
      subst this
      simpa using h
    · have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have ha1 : a ≤ b := Nat.le_of_lt h
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rw [Nat.mul_zero]; exact Nat.mul_pos (one_le_pow_51b b e (by omega)) (by omega)
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih' hapos) (Nat.mul_le_mul_left (b ^ e) ha1)

private theorem pow_le_cancel_left_51b {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · exfalso
    have := pow_lt_pow_base_51b hlt he
    omega
  · exact hle

private theorem pow_mul_comm_51b (b x y : Nat) : (b ^ x) ^ y = b ^ (y * x) := by
  rw [← Nat.pow_mul, Nat.mul_comm x y]

private theorem gen_bernoulli_sub_51b (M a k : Nat) (hka : k * a ≤ M) :
    M ^ k * (M - k * a) ≤ M * (M - a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hka' : k * a ≤ M := by
      have : k * a ≤ (k + 1) * a := Nat.mul_le_mul_right a (Nat.le_succ k)
      omega
    have ih' := ih hka'
    have hk_eq : (k + 1) * a = k * a + a := by rw [Nat.succ_mul]
    rw [Nat.pow_succ M k, Nat.pow_succ (M - a) k]
    have hstep : M ^ k * (M - (k + 1) * a) * M ≤ M * (M - a) ^ k * (M - a) := by
      have h_lin : (M - k * a - a) * M ≤ (M - k * a) * (M - a) := by
        rcases Nat.lt_or_ge M (k * a + a) with hlt | hle
        · have : M - k * a - a = 0 := by omega
          rw [this, Nat.zero_mul]
          exact Nat.zero_le _
        · have hsub1 : (M - k * a - a) * M = (M - k * a) * M - a * M := Nat.sub_mul (M - k * a) a M
          have hsub2 : (M - k * a) * (M - a) = (M - k * a) * M - (M - k * a) * a :=
            Nat.mul_sub (M - k * a) M a
          have ha_le : (M - k * a) * a ≤ a * M := by
            rw [Nat.mul_comm a M]
            exact Nat.mul_le_mul_right a (Nat.sub_le M (k * a))
          rw [hsub1, hsub2]
          omega
      have hsub_eq : M - (k + 1) * a = M - k * a - a := by rw [hk_eq, Nat.sub_add_eq]
      rw [hsub_eq]
      calc
        M ^ k * (M - k * a - a) * M = M ^ k * ((M - k * a - a) * M) := Nat.mul_assoc _ _ _
        _ ≤ M ^ k * ((M - k * a) * (M - a)) := Nat.mul_le_mul_left (M ^ k) h_lin
        _ = (M ^ k * (M - k * a)) * (M - a) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (M * (M - a) ^ k) * (M - a) := Nat.mul_le_mul_right (M - a) ih'
    have hrhs_eq : M * ((M - a) ^ k * (M - a)) = M * (M - a) ^ k * (M - a) :=
      (Nat.mul_assoc M ((M - a) ^ k) (M - a)).symm
    have hlhs_eq : (M ^ k * M) * (M - (k + 1) * a) = M ^ k * (M - (k + 1) * a) * M := by
      rw [Nat.mul_assoc (M ^ k) M, Nat.mul_comm M (M - (k + 1) * a), ← Nat.mul_assoc]
    rw [hlhs_eq, hrhs_eq]
    exact hstep

private theorem totalCollatzPeriod_pos_51b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons p rest =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem rising_chain_embeds_51b (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; split <;> omega
    have htwo : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hsx]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, htwo, ih (shortcutStep x) hrest]
    rfl

private theorem falling_chain_embeds_51b (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have hone : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have hs1 : iterShortcut 1 y = shortcutStep y := by simp [iterShortcut]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, hone, ih (shortcutStep y) hrest, ← hs1, ← iterShortcut_add]

private theorem one_circuit_collatz_eq (a b x : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
  rw [iterCollatz_add, rising_chain_embeds_51b a x hodd, falling_chain_embeds_51b b (iterShortcut a x) heven,
      ← iterShortcut_add]

private theorem circuits_embed_it_51b (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  induction cs generalizing x with
  | nil => simp [totalCollatzPeriodCircuits, totalStepsCircuits, iterCollatz, iterShortcut]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    rcases hv with ⟨ha, hb, hodd, heven, hrest⟩
    have h1 := one_circuit_collatz_eq a b x ha hb hodd heven
    have ih_r := ih (iterShortcut (a + b) x) hrest
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, h1, ih_r, ← iterShortcut_add]

private theorem allStartsGe_of_all_collatz_51b (X : Nat) (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) (hall : ∀ j, X ≤ iterCollatz j x) :
    AllStartsGe X cs x := by
  induction cs generalizing x with
  | nil => simp [AllStartsGe]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    rcases hv with ⟨ha, hb, hodd, heven, hrest⟩
    have h_zero : X ≤ x := by simpa [iterCollatz] using hall 0
    have h1 := one_circuit_collatz_eq a b x ha hb hodd heven
    have hall' : ∀ j, X ≤ iterCollatz j (iterShortcut (a + b) x) := by
      intro j
      rw [← h1, ← iterCollatz_add]
      exact hall ((2 * a + b) + j)
    exact ⟨h_zero, ih (iterShortcut (a + b) x) hrest hall'⟩

/-- External computational verification floor: every `1 ≤ n ≤ X` reaches `1`. -/
def SieveFloor (X : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≤ X → CollatzReachesOne n

/-- Any nontrivial periodic Collatz cycle under `SieveFloor X` stays strictly above `X`. -/
theorem sieveFloor_nontrivial_cycle_ge (X : Nat) (hfloor : SieveFloor X)
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, X + 1 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) (X + 1) with hj_lt | hj_ge
  · exfalso
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    obtain ⟨k, hk⟩ := hfloor (iterCollatz j n) hj_pos (by omega)
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

/-- Under `SieveFloor X`, all circuit starts along any nontrivial closed circuit list satisfy `≥ X + 1`. -/
theorem sieveFloor_circuits_allStartsGe (X : Nat) (hfloor : SieveFloor X)
    (cs : List (Nat × Nat)) (x : Nat) (hne : cs ≠ []) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x)
    (hnontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    AllStartsGe (X + 1) cs x ∧ X + 1 ≤ x := by
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x = x := by
    rw [circuits_embed_it_51b cs x hv, hcyc]
  have hp := totalCollatzPeriod_pos_51b cs x hne hv
  have hall := sieveFloor_nontrivial_cycle_ge X hfloor x (totalCollatzPeriodCircuits cs) hx hp hcol hnontriv
  have hx_ge : X + 1 ≤ x := by simpa [iterCollatz] using hall 0
  exact ⟨allStartsGe_of_all_collatz_51b (X + 1) cs x hv hall, hx_ge⟩

/-! ### Part 2: Chained Two-Rise Run Bounds, Telescoping & Superadditive Closure -/

/-- Exact transition specification for chaining `(kp, sp) ↦ knext`: `3^sp * (2^kp + 2) < 2^(sp + 2) * 2^knext`. -/
def NextKSpec (kp sp knext : Nat) : Prop :=
  3 ^ sp * (2 ^ kp + 2) < 2 ^ (sp + 2) * 2 ^ knext

set_option exponentiation.threshold 512 in
private theorem three_306_lt_two_485_51b : 3 ^ 306 < 2 ^ 485 := by decide

set_option exponentiation.threshold 512 in
/-- Pure arithmetic transition lemma discharging `NextKSpec kp sp knext` via `three_306_lt_two_485_51b`
    without evaluating huge powers in the kernel. -/
theorem nextK_of_485 (kp sp knext : Nat) (hkp : 1 ≤ kp)
    (hk : 179 * sp + 306 * kp < 306 * knext + 306) :
    NextKSpec kp sp knext := by
  unfold NextKSpec
  have h2kp : 2 ^ kp + 2 ≤ 2 ^ (kp + 1) := by
    have h2 : 2 ^ 1 ≤ 2 ^ kp := pow_le_pow_exp_51b (by decide) hkp
    rw [Nat.pow_succ]
    omega
  have h3_306 : (3 ^ sp) ^ 306 ≤ 2 ^ (485 * sp) := by
    calc
      (3 ^ sp) ^ 306 = 3 ^ (sp * 306) := (Nat.pow_mul 3 sp 306).symm
      _ = 3 ^ (306 * sp) := by rw [Nat.mul_comm sp 306]
      _ = (3 ^ 306) ^ sp := Nat.pow_mul 3 306 sp
      _ ≤ (2 ^ 485) ^ sp := pow_le_pow_left_51b (Nat.le_of_lt three_306_lt_two_485_51b)
      _ = 2 ^ (485 * sp) := (Nat.pow_mul 2 485 sp).symm
  have hlhs_le : (3 ^ sp * (2 ^ kp + 2)) ^ 306 ≤ 2 ^ (485 * sp + 306 * (kp + 1)) := by
    rw [Nat.mul_pow]
    have h2pow : (2 ^ kp + 2) ^ 306 ≤ (2 ^ (kp + 1)) ^ 306 := pow_le_pow_left_51b h2kp
    rw [← Nat.pow_mul, Nat.mul_comm (kp + 1) 306] at h2pow
    calc
      (3 ^ sp) ^ 306 * (2 ^ kp + 2) ^ 306 ≤ 2 ^ (485 * sp) * 2 ^ (306 * (kp + 1)) :=
        Nat.mul_le_mul h3_306 h2pow
      _ = 2 ^ (485 * sp + 306 * (kp + 1)) := (Nat.pow_add 2 _ _).symm
  have hexp : 485 * sp + 306 * (kp + 1) < 306 * (sp + 2 + knext) := by omega
  have hrhs_lt : 2 ^ (485 * sp + 306 * (kp + 1)) < (2 ^ (sp + 2) * 2 ^ knext) ^ 306 := by
    rw [← Nat.pow_add 2 (sp + 2) knext, ← Nat.pow_mul, Nat.mul_comm (sp + 2 + knext) 306]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hexp
  have hpow_lt := Nat.lt_of_le_of_lt hlhs_le hrhs_lt
  rcases Nat.lt_or_ge (3 ^ sp * (2 ^ kp + 2)) (2 ^ (sp + 2) * 2 ^ knext) with hlt | hge
  · exact hlt
  · exfalso
    have hge_pow := pow_le_pow_left_51b (e := 306) hge
    omega

set_option exponentiation.threshold 512 in
/-- Local circuit step Lemma (`x + 1 ≤ 2 ^ E → iterShortcut (a + b) x + 1 ≤ 2 ^ ((485 * E + 126) / 306)`). -/
private theorem one_circuit_exp_step_51b {a b x E : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hx : x + 1 ≤ 2 ^ E) :
    iterShortcut (a + b) x + 1 ≤ 2 ^ ((485 * E + 126) / 306) := by
  let E' := (485 * E + 126) / 306
  have hstep : 485 * E ≤ 306 * E' + 179 := by
    have hdiv := Nat.div_add_mod (485 * E + 126) 306
    have hmod : (485 * E + 126) % 306 < 306 := Nat.mod_lt _ (by decide)
    omega
  have hsharp := (one_circuit_sharp_485_306 a b x ha hb hodd heven).2
  have hpow_E : (x + 1) ^ 485 ≤ 2 ^ (485 * E) := by
    have hp := pow_le_pow_left_51b (e := 485) hx
    rw [pow_mul_comm_51b] at hp
    exact hp
  have hpow_E' : 2 ^ (485 * E) ≤ 2 ^ 179 * (2 ^ E') ^ 306 := by
    calc
      2 ^ (485 * E) ≤ 2 ^ (179 + 306 * E') := pow_le_pow_exp_51b (by decide) (by omega)
      _ = 2 ^ 179 * (2 ^ E') ^ 306 := by rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm E' 306]
  have hcomb : 2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306 ≤ 2 ^ 179 * (2 ^ E') ^ 306 :=
    Nat.le_trans hsharp (Nat.le_trans hpow_E hpow_E')
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (one_le_pow_51b 2 179 (by decide))
  exact pow_le_cancel_left_51b (by decide : 1 ≤ 306) hcancel

/-- Exponent bound after `n` steps of `(485 * E + 126) / 306`. -/
def teleExp (E : Nat) : Nat → Nat
  | 0 => E
  | j + 1 => (485 * teleExp E j + 126) / 306

/-- Helper odd-step sum for `rem` tail circuits starting at `x + 1 ≤ 2 ^ ((485 * E + 126) / 306)`. -/
def teleTailSum (E : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    let E' := (485 * E + 126) / 306
    E' + teleTailSum E' rem

/-- Exact odd-step cap for `remC` consecutive circuits starting at `x + 1 < 2 ^ kCur` (`remC ≥ 1` gives `a₀ ≤ kCur - 1`). -/
def teleSumRem (kCur : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => (kCur - 1) + teleTailSum kCur rem

private theorem teleTailSum_sound (E : Nat) (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) (hx : x + 1 ≤ 2 ^ E) :
    totalOddCircuits cs ≤ teleTailSum E cs.length := by
  induction cs generalizing E x with
  | nil => simp [totalOddCircuits, teleTailSum]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    rcases hv with ⟨ha, hb, hodd, heven, hrest⟩
    let E' := (485 * E + 126) / 306
    have hx' : iterShortcut (a + b) x + 1 ≤ 2 ^ E' := one_circuit_exp_step_51b ha hb hodd heven hx
    have h2a_le : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
    have ha_le_E : a ≤ E := by
      have hpow := Nat.le_trans h2a_le hx
      rcases Nat.lt_or_ge E a with hlt | hle
      · exfalso
        have hlt2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt
        omega
      · exact hle
    have hE_le_E' : E ≤ E' := by
      dsimp [E']
      have : E * 306 ≤ 485 * E + 126 := by omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 306)).mpr this
    have ih_r := ih E' (iterShortcut (a + b) x) hrest hx'
    simp only [totalOddCircuits, List.length_cons, teleTailSum]
    change a + totalOddCircuits rest ≤ E' + teleTailSum E' rest.length
    omega

private def teleTailFrom (E : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => E + teleTailFrom ((485 * E + 126) / 306) rem

private theorem teleTailFrom_sound (E : Nat) (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) (hx : x + 1 ≤ 2 ^ E) :
    totalOddCircuits cs ≤ teleTailFrom E cs.length := by
  induction cs generalizing E x with
  | nil => simp [totalOddCircuits, teleTailFrom]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    rcases hv with ⟨ha, hb, hodd, heven, hrest⟩
    have h2a_le : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
    have ha_le_E : a ≤ E := by
      have hpow := Nat.le_trans h2a_le hx
      rcases Nat.lt_or_ge E a with hlt | hle
      · exfalso; have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt; omega
      · exact hle
    have hx' := one_circuit_exp_step_51b ha hb hodd heven hx
    have ih_r := ih ((485 * E + 126) / 306) (iterShortcut (a + b) x) hrest hx'
    simp only [totalOddCircuits, List.length_cons, teleTailFrom]
    exact Nat.add_le_add ha_le_E ih_r

private theorem teleTailSum_eq_teleTailFrom : ∀ n E : Nat,
    teleTailSum E n = teleTailFrom ((485 * E + 126) / 306) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro E
    simp only [teleTailSum, teleTailFrom]
    exact congrArg (((485 * E + 126) / 306) + ·) (ih ((485 * E + 126) / 306))

private theorem teleSumRem_sound (kCur : Nat) (_hk : 1 ≤ kCur) (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) (hx : x + 1 < 2 ^ kCur) :
    totalOddCircuits cs ≤ teleSumRem kCur cs.length := by
  cases cs with
  | nil => simp [totalOddCircuits, teleSumRem]
  | cons p rest =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    rcases hv with ⟨ha, hb, hodd, heven, hrest⟩
    have h2a_le : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
    have ha_lt_k : a < kCur := by
      rcases Nat.lt_or_ge a kCur with hlt | hge
      · exact hlt
      · exfalso
        have hpow := pow_le_pow_exp_51b (by decide : 1 ≤ 2) hge
        omega
    have hx' : iterShortcut (a + b) x + 1 ≤ 2 ^ ((485 * kCur + 126) / 306) :=
      one_circuit_exp_step_51b ha hb hodd heven (Nat.le_of_lt hx)
    have htail2 : totalOddCircuits rest ≤ teleTailSum kCur rest.length := by
      rw [teleTailSum_eq_teleTailFrom]
      exact teleTailFrom_sound ((485 * kCur + 126) / 306) rest (iterShortcut (a + b) x) hrest hx'
    have hsr : teleSumRem kCur (rest.length + 1) = (kCur - 1) + teleTailSum kCur rest.length := rfl
    simp only [totalOddCircuits, List.length_cons]
    rw [hsr]
    exact Nat.add_le_add (by omega) htail2

/-- Geometric factor bound `(485 ^ m / (179 * 306 ^ (m - 1)) + 1)`:
    `totalOddCircuits cs ≤ factor485 m * (E + 1)` whenever `x + 1 ≤ 2 ^ E` and `cs.length ≤ m`. -/
private def geomSum485 : Nat → Nat
  | 0 => 0
  | m + 1 => 306 * geomSum485 m + 485 ^ m

private theorem geomSum485_ident (m : Nat) : 179 * geomSum485 m + 306 ^ m = 485 ^ m := by
  induction m with
  | zero => simp [geomSum485]
  | succ m ih =>
    simp only [geomSum485]
    rw [Nat.pow_succ 306 m, Nat.pow_succ 485 m]
    omega

private theorem teleTailSum_add_eq (E m : Nat) :
    306 ^ m * (teleTailSum E m + m) ≤ (485 * geomSum485 m) * (E + 1) := by
  have hstep : ∀ e : Nat, 306 * ((485 * e + 126) / 306 + 1) ≤ 485 * (e + 1) := by
    intro e
    have hdiv := Nat.div_mul_le_self (485 * e + 126) 306
    omega
  suffices h : ∀ m E : Nat, 306 ^ m * (teleTailSum E m + m) ≤ (485 * geomSum485 m) * (E + 1) from h m E
  intro m
  induction m with
  | zero => intro E; simp [teleTailSum, geomSum485]
  | succ m ih =>
    intro E
    let E' := (485 * E + 126) / 306
    have ih' := ih E'
    have hE' : 306 * (E' + 1) ≤ 485 * (E + 1) := hstep E
    have hid := geomSum485_ident m
    have hgeom : 306 ^ m + 485 * geomSum485 m = geomSum485 (m + 1) := by
      simp only [geomSum485]
      rw [← hid]
      omega
    have hte : teleTailSum E (m + 1) = E' + teleTailSum E' m := rfl
    calc
      306 ^ (m + 1) * (teleTailSum E (m + 1) + (m + 1))
          = (306 ^ m * 306) * ((E' + 1) + (teleTailSum E' m + m)) := by
              rw [Nat.pow_succ, hte]
              have : E' + teleTailSum E' m + (m + 1) = (E' + 1) + (teleTailSum E' m + m) := by omega
              rw [this]
      _ = 306 ^ m * (306 * (E' + 1)) + (306 ^ m * (teleTailSum E' m + m)) * 306 := by
              have h1 : (306 ^ m * 306) * (E' + 1) = 306 ^ m * (306 * (E' + 1)) := Nat.mul_assoc _ _ _
              have h2 : (306 ^ m * 306) * (teleTailSum E' m + m) = (306 ^ m * (teleTailSum E' m + m)) * 306 :=
                Nat.mul_right_comm (306 ^ m) 306 (teleTailSum E' m + m)
              rw [Nat.mul_add, h1, h2]
      _ ≤ 306 ^ m * (485 * (E + 1)) + ((485 * geomSum485 m) * (E' + 1)) * 306 := by
              exact Nat.add_le_add (Nat.mul_le_mul_left (306 ^ m) hE') (Nat.mul_le_mul_right 306 ih')
      _ = 306 ^ m * (485 * (E + 1)) + (485 * geomSum485 m) * (306 * (E' + 1)) := by
              rw [Nat.mul_assoc (485 * geomSum485 m) (E' + 1) 306, Nat.mul_comm (E' + 1) 306]
      _ ≤ 306 ^ m * (485 * (E + 1)) + (485 * geomSum485 m) * (485 * (E + 1)) := by
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hE') _
      _ = (306 ^ m + 485 * geomSum485 m) * (485 * (E + 1)) := (Nat.add_mul _ _ _).symm
      _ = (485 * geomSum485 (m + 1)) * (E + 1) := by
              rw [hgeom, Nat.mul_left_comm (geomSum485 (m + 1)) 485 (E + 1), ← Nat.mul_assoc]

/-- Integer linear telescoping bound on `totalOddCircuits cs` for any `ValidCircuits cs x` with
    `x + 1 < 2 ^ E` (`1 ≤ E`) and `cs.length ≤ m`:
    `totalOddCircuits cs ≤ (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (E + 1)`. -/
theorem cycle_totalOdd_le_tele485 (cs : List (Nat × Nat)) (x E m : Nat)
    (hE : 1 ≤ E) (hm : 1 ≤ m) (hlen : cs.length ≤ m) (hv : ValidCircuits cs x) (hx : x + 1 < 2 ^ E) :
    totalOddCircuits cs ≤ (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (E + 1) := by
  have h1 := teleSumRem_sound E hE cs x hv hx
  have htail_step : ∀ k l, teleTailSum k l ≤ teleTailSum k (l + 1) := by
    intro k l
    induction l generalizing k with
    | zero => simp [teleTailSum]
    | succ l ihl =>
      simp only [teleTailSum]
      exact Nat.add_le_add_left (ihl _) _
  have hstep_mono : ∀ len e, teleSumRem e len ≤ teleSumRem e (len + 1) := by
    intro len e
    cases len with
    | zero => simp [teleSumRem]
    | succ len =>
      simp only [teleSumRem]
      exact Nat.add_le_add_left (htail_step e len) _
  have hmono : ∀ a b, a ≤ b → teleSumRem E a ≤ teleSumRem E b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step b _ ih => exact Nat.le_trans ih (hstep_mono b E)
  have h_le_m := Nat.le_trans h1 (hmono cs.length m hlen)
  have hm_eq : m = (m - 1) + 1 := by omega
  have h_bound_km1 : 306 ^ (m - 1) * teleSumRem E m ≤ geomSum485 m * (E + 1) := by
    have hrem_eq : teleSumRem E m = (E - 1) + teleTailSum E (m - 1) := by
      rw [hm_eq]; rfl
    have hts := teleTailSum_add_eq E (m - 1)
    have hid := geomSum485_ident (m - 1)
    have hgeom : 306 ^ (m - 1) + 485 * geomSum485 (m - 1) = geomSum485 m := by
      rw [hm_eq]
      simp only [geomSum485]
      calc
        306 ^ (m - 1) + 485 * geomSum485 (m - 1)
            = 306 ^ (m - 1) + (306 + 179) * geomSum485 (m - 1) := rfl
        _ = 306 ^ (m - 1) + (306 * geomSum485 (m - 1) + 179 * geomSum485 (m - 1)) := by
              rw [Nat.add_mul]
        _ = 306 * geomSum485 (m - 1) + (179 * geomSum485 (m - 1) + 306 ^ (m - 1)) := by
              rw [Nat.add_comm (306 ^ (m - 1)), Nat.add_assoc, Nat.add_comm (179 * geomSum485 (m - 1))]
        _ = 306 * geomSum485 (m - 1) + 485 ^ (m - 1) := by rw [hid]
    calc
      306 ^ (m - 1) * teleSumRem E m
          = 306 ^ (m - 1) * (E - 1) + 306 ^ (m - 1) * teleTailSum E (m - 1) := by rw [hrem_eq, Nat.mul_add]
      _ ≤ 306 ^ (m - 1) * (E + 1) + 306 ^ (m - 1) * (teleTailSum E (m - 1) + (m - 1)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 306 ^ (m - 1) * (E + 1) + (485 * geomSum485 (m - 1)) * (E + 1) := Nat.add_le_add_left hts _
      _ = (306 ^ (m - 1) + 485 * geomSum485 (m - 1)) * (E + 1) := (Nat.add_mul _ _ _).symm
      _ = geomSum485 m * (E + 1) := by rw [hgeom]
  have hgeom_lt : geomSum485 m < (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * 306 ^ (m - 1) := by
    have h179 : 179 * geomSum485 m ≤ 485 ^ m := by
      rw [← geomSum485_ident m]
      exact Nat.le_add_right _ _
    have hdiv_lt : 485 ^ m < (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (179 * 306 ^ (m - 1)) := by
      have hpos : 0 < 179 * 306 ^ (m - 1) := Nat.mul_pos (by decide) (one_le_pow_51b 306 _ (by decide))
      have hdm := Nat.div_add_mod (485 ^ m) (179 * 306 ^ (m - 1))
      have hrm := Nat.mod_lt (485 ^ m) hpos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (485 ^ m / (179 * 306 ^ (m - 1)))]
      omega
    have hmul_lt : 179 * geomSum485 m < 179 * ((485 ^ m / (179 * 306 ^ (m - 1)) + 1) * 306 ^ (m - 1)) := by
      calc
        179 * geomSum485 m ≤ 485 ^ m := h179
        _ < (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (179 * 306 ^ (m - 1)) := hdiv_lt
        _ = 179 * ((485 ^ m / (179 * 306 ^ (m - 1)) + 1) * 306 ^ (m - 1)) := by
              rw [Nat.mul_left_comm _ 179]
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hprod_lt : 306 ^ (m - 1) * teleSumRem E m ≤
      306 ^ (m - 1) * ((485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (E + 1)) := by
    calc
      306 ^ (m - 1) * teleSumRem E m ≤ geomSum485 m * (E + 1) := h_bound_km1
      _ ≤ ((485 ^ m / (179 * 306 ^ (m - 1)) + 1) * 306 ^ (m - 1)) * (E + 1) :=
            Nat.mul_le_mul_right (E + 1) (Nat.le_of_lt hgeom_lt)
      _ = 306 ^ (m - 1) * ((485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (E + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (306 ^ (m - 1))]
  have hrem_final := Nat.le_of_mul_le_mul_left hprod_lt (one_le_pow_51b 306 (m - 1) (by decide))
  exact Nat.le_trans h_le_m hrem_final

/-- Triple chain specification `(K_p, S_p, K_{p+1})`. -/
abbrev ChainSpec := List (Nat × Nat × Nat)

/-- Validity of `ChainSpec`: each entry has `AllPairs K_p S_p` and `NextKSpec K_p S_p K_{p+1}`. -/
def AllPairsChainValid (ch : ChainSpec) : Prop :=
  ∀ t, t ∈ ch → AllPairs t.1 t.2.1 ∧ NextKSpec t.1 t.2.1 t.2.2

/-- Chained two-rise run upper bound for `remC` consecutive circuits starting at `x + 1 < 2 ^ kCur`. -/
def runCapChain : ChainSpec → Nat → Nat → Nat
  | _, _, 0 => 0
  | _, kCur, 1 => kCur - 1
  | [], kCur, remC + 1 => teleSumRem kCur (remC + 1)
  | (kp, sp, knext) :: rest, kCur, remC + 2 =>
    if kp == kCur then sp + runCapChain rest knext remC
    else teleSumRem kCur (remC + 2)

private theorem runCapChain_sound :
    ∀ (ch : ChainSpec) (kCur : Nat) (cs : List (Nat × Nat)) (x : Nat),
      AllPairsChainValid ch → 1 ≤ kCur → ValidCircuits cs x → x + 1 < 2 ^ kCur →
      totalOddCircuits cs ≤ runCapChain ch kCur cs.length := by
  intro ch
  induction ch with
  | nil =>
    intro kCur cs x _ hk hv hx
    cases cs with
    | nil => simp [totalOddCircuits, runCapChain]
    | cons p rest =>
      cases rest with
      | nil =>
        simp only [totalOddCircuits, List.length_singleton, runCapChain]
        simp only [ValidCircuits] at hv
        have h2a : 2 ^ p.1 ≤ x + 1 := (one_circuit_sharp_485_306 p.1 p.2 x hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1).1
        rcases Nat.lt_or_ge p.1 kCur with hlt | hge
        · omega
        · exfalso; have := pow_le_pow_exp_51b (by decide : 1 ≤ 2) hge; omega
      | cons p2 rest2 =>
        exact teleSumRem_sound kCur hk (p :: p2 :: rest2) x hv hx
  | cons hd rest ih =>
    rcases hd with ⟨kp, sp, knext⟩
    intro kCur cs x hvalid hk hv hx
    cases cs with
    | nil => simp [totalOddCircuits, runCapChain]
    | cons p1 tail1 =>
      rcases p1 with ⟨a1, b1⟩
      simp only [ValidCircuits] at hv
      rcases hv with ⟨ha1, hb1, hodd1, heven1, hv1⟩
      cases tail1 with
      | nil =>
        have h2a1 : 2 ^ a1 ≤ x + 1 := (one_circuit_sharp_485_306 a1 b1 x ha1 hb1 hodd1 heven1).1
        have ha1_lt : a1 < kCur := by
          rcases Nat.lt_or_ge a1 kCur with hlt | hge
          · exact hlt
          · exfalso; have := pow_le_pow_exp_51b (by decide : 1 ≤ 2) hge; omega
        simp only [totalOddCircuits, List.length_singleton, runCapChain]
        omega
      | cons p2 tail2 =>
        rcases p2 with ⟨a2, b2⟩
        simp only [ValidCircuits] at hv1
        rcases hv1 with ⟨ha2, hb2, hodd2, heven2, hv2⟩
        simp only [List.length_cons, runCapChain]
        by_cases hkp : kp = kCur
        · have hbe : (kp == kCur) = true := beq_iff_eq.mpr hkp
          simp only [hbe, ↓reduceIte]
          subst hkp
          have hmem := hvalid (kp, sp, knext) (by simp)
          have ha12 : a1 + a2 ≤ sp := by
            have hx1 : 1 ≤ x := by
              have h2a := (one_circuit_sharp_485_306 a1 b1 x ha1 hb1 hodd1 heven1).1
              have : 2 ^ 1 ≤ 2 ^ a1 := pow_le_pow_exp_51b (by decide) ha1
              have h21 : 2 ≤ 2 ^ 1 := by decide
              omega
            exact hmem.1 a1 b1 a2 b2 x ha1 hb1 ha2 hb2 hx1 hx hodd1 heven1 hodd2 heven2
          have hx2 : iterShortcut (a1 + b1 + (a2 + b2)) x + 1 < 2 ^ knext :=
            two_circuit_allPairs_exp_step kp knext sp a1 b1 a2 b2 x ha1 hb1 ha2 hb2 hx
              ha12 hodd1 heven1 hodd2 heven2 hmem.2
          have hvalid_rest : AllPairsChainValid rest := fun t ht => hvalid t (by simp [ht])
          have hknext_pos : 1 ≤ knext := by
            rcases Nat.eq_zero_or_pos knext with rfl | hpos
            · exfalso
              have hx2_pos : 1 ≤ iterShortcut (a1 + b1 + (a2 + b2)) x + 1 := Nat.succ_pos _
              simp at hx2
            · exact hpos
          have ih_tail := ih knext tail2 (iterShortcut (a1 + b1 + (a2 + b2)) x) hvalid_rest hknext_pos
            (by rwa [iterShortcut_add]) hx2
          simp only [totalOddCircuits]
          omega
        · have hbe : (kp == kCur) = false := by
            cases h : (kp == kCur)
            · rfl
            · exfalso; exact hkp (beq_iff_eq.mp h)
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          have hv_full : ValidCircuits ((a1, b1) :: (a2, b2) :: tail2) x :=
            ⟨ha1, hb1, hodd1, heven1, ha2, hb2, hodd2, heven2, hv2⟩
          simpa using teleSumRem_sound kCur hk ((a1, b1) :: (a2, b2) :: tail2) x hv_full hx

/-- Check `r` superadditive closure rows and pairwise superadditivity for `cap : List Nat`. -/
def superaddCapStep (ch : ChainSpec) (k0 : Nat) (acc : List Nat) (r : Nat) : Nat :=
  let base := runCapChain ch k0 (r + 1)
  let rec loop (i curMax : Nat) : Nat :=
    match i with
    | 0 => curMax
    | i' + 1 =>
      let idx := i' + 1
      let cand := acc.getD idx 0 + acc.getD (r - idx) 0 - (k0 - 1)
      let curMax' := if curMax < cand then cand else curMax
      loop i' curMax'
  loop (r / 2) base

/-- Compute superadditive envelope table `[cap[0], ..., cap[mMax]]` for `ChainSpec ch` at `k0`. -/
def computeEnvCap (ch : ChainSpec) (k0 mMax : Nat) : List Nat :=
  let rec go (r rem : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let val := if r == 0 then k0 - 1 else superaddCapStep ch k0 acc r
      go (r + 1) rem' (acc ++ [val])
  go 0 (mMax + 1) []

/-- Boolean validator asserting `cap` bounds `runCapChain ch k0 (r + 1)` and is superadditive (`cap[i] + cap[j] ≤ (k0 - 1) + cap[i + j]`). -/
def checkEnvCap (ch : ChainSpec) (k0 : Nat) (cap : List Nat) : Bool :=
  let n := cap.length
  let rec chkBase (r : Nat) : Bool :=
    match r with
    | 0 => true
    | r' + 1 =>
      (runCapChain ch k0 (r' + 1) ≤ cap.getD r' 0) && chkBase r'
  let rec chkPair (i j : Nat) : Bool :=
    if i ≥ n then true
    else if i + j ≥ n then chkPair (i + 1) 0
    else (cap.getD i 0 + cap.getD j 0 ≤ (k0 - 1) + cap.getD (i + j) 0) && chkPair i (j + 1)
  (0 < n) && (cap.getD 0 0 == k0 - 1) && chkBase n && chkPair 0 0

private theorem checkEnvCap_chkBase_sound (ch : ChainSpec) (k0 : Nat) (cap : List Nat) :
    ∀ r, checkEnvCap.chkBase ch k0 cap r = true →
      ∀ idx, idx < r → runCapChain ch k0 (idx + 1) ≤ cap.getD idx 0 := by
  intro r
  induction r with
  | zero => intro _ _ hi; omega
  | succ r' ih =>
    intro h idx hi
    simp only [checkEnvCap.chkBase, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 idx hlt

private def checkSuperaddInner (k0 : Nat) (cap : List Nat) (n i j remJ : Nat) : Bool :=
  match remJ with
  | 0 => true
  | rJ + 1 =>
    (if i + j < n then cap.getD i 0 + cap.getD j 0 ≤ (k0 - 1) + cap.getD (i + j) 0 else true) &&
      checkSuperaddInner k0 cap n i (j + 1) rJ

private def checkSuperaddOuter (k0 : Nat) (cap : List Nat) (n i remI : Nat) : Bool :=
  match remI with
  | 0 => true
  | rI + 1 => checkSuperaddInner k0 cap n i 0 n && checkSuperaddOuter k0 cap n (i + 1) rI

/-- Cleaner structural pairwise checker for `EnvCap` superadditivity (easy induction!). -/
def checkSuperaddRows (k0 : Nat) (cap : List Nat) : Bool :=
  checkSuperaddOuter k0 cap cap.length 0 cap.length

private theorem inner_sound (k0 : Nat) (cap : List Nat) :
    ∀ remJ i j,
      checkSuperaddInner k0 cap cap.length i j remJ = true →
      ∀ j', j ≤ j' → j' < j + remJ → i + j' < cap.length →
        cap.getD i 0 + cap.getD j' 0 ≤ (k0 - 1) + cap.getD (i + j') 0 := by
  intro remJ
  induction remJ with
  | zero => intro _ _ _ _ _ _; omega
  | succ rJ ih =>
    intro i j h j' hj1 hj2 hij
    simp only [checkSuperaddInner, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
    · simp only [hij, ↓reduceIte, decide_eq_true_eq] at h
      exact h.1
    · exact ih i (j + 1) h.2 j' (by omega) (by omega) hij

private theorem outer_sound (k0 : Nat) (cap : List Nat) :
    ∀ remI i,
      checkSuperaddOuter k0 cap cap.length i remI = true →
      ∀ i' j', i ≤ i' → i' < i + remI → j' < cap.length → i' + j' < cap.length →
        cap.getD i' 0 + cap.getD j' 0 ≤ (k0 - 1) + cap.getD (i' + j') 0 := by
  intro remI
  induction remI with
  | zero => intro _ _ _ _ _ _; omega
  | succ rI ih =>
    intro i h i' j' hi1 hi2 hj hij
    simp only [checkSuperaddOuter, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi1 with rfl | hgt
    · exact inner_sound k0 cap cap.length i 0 h.1 j' (Nat.zero_le _) (by omega) hij
    · exact ih (i + 1) h.2 i' j' (by omega) (by omega) hj hij

/-- Fast structural `EnvCap` validator (O(m²) with clean structural induction soundness). -/
def checkEnvCapStruct (ch : ChainSpec) (k0 : Nat) (cap : List Nat) : Bool :=
  (0 < cap.length) && (cap.getD 0 0 == k0 - 1) &&
    checkEnvCap.chkBase ch k0 cap cap.length && checkSuperaddRows k0 cap

private theorem checkEnvCapStruct_sound (ch : ChainSpec) (k0 : Nat) (cap : List Nat)
    (hchk : checkEnvCapStruct ch k0 cap = true) :
    0 < cap.length ∧
    cap.getD 0 0 = k0 - 1 ∧
    (∀ r, r < cap.length → runCapChain ch k0 (r + 1) ≤ cap.getD r 0) ∧
    (∀ i j, i + j < cap.length → cap.getD i 0 + cap.getD j 0 ≤ (k0 - 1) + cap.getD (i + j) 0) := by
  simp only [checkEnvCapStruct, checkSuperaddRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  refine ⟨hchk.1.1.1, hchk.1.1.2, checkEnvCap_chkBase_sound ch k0 cap cap.length hchk.1.2, ?_⟩
  intro i j hij
  exact outer_sound k0 cap cap.length 0 hchk.2 i j (Nat.zero_le _) (by omega) (by omega) hij

/-- Partition `cs` (assumed to start at a low vertex `x + 1 < 2 ^ k0`) into `(len_high_tail, odd_sum)`
    across consecutive runs anchored at low vertices `v + 1 < 2 ^ k0`. -/
private theorem rotated_envCap_bound_aux (ch : ChainSpec) (k0 : Nat) (cap : List Nat)
    (hvalid : AllPairsChainValid ch) (hk0 : 1 ≤ k0)
    (_h0 : 0 < cap.length)
    (hbase : ∀ r, r < cap.length → runCapChain ch k0 (r + 1) ≤ cap.getD r 0)
    (hsuper : ∀ i j, i + j < cap.length → cap.getD i 0 + cap.getD j 0 ≤ (k0 - 1) + cap.getD (i + j) 0) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      cs ≠ [] → cs.length ≤ cap.length →
      ValidCircuits cs x → x + 1 < 2 ^ k0 →
      countHighK k0 cs x < cs.length ∧
      totalOddCircuits cs + (k0 - 1) ≤
        (cs.length - countHighK k0 cs x) * (k0 - 1) + cap.getD (countHighK k0 cs x) 0 := by
  suffices hrec : ∀ (len : Nat) (cs : List (Nat × Nat)) (x : Nat), cs.length ≤ len →
      cs ≠ [] → cs.length ≤ cap.length → ValidCircuits cs x → x + 1 < 2 ^ k0 →
      countHighK k0 cs x < cs.length ∧
      totalOddCircuits cs + (k0 - 1) ≤
        (cs.length - countHighK k0 cs x) * (k0 - 1) + cap.getD (countHighK k0 cs x) 0 by
    intro cs x hne hlen hv hx
    exact hrec cs.length cs x (Nat.le_refl _) hne hlen hv hx
  intro len
  induction len with
  | zero =>
    intro cs _ hlen hne
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro cs x hlen hne hle_cap hv hx_low
    cases cs with
    | nil => exact absurd rfl hne
    | cons p1 tail1 =>
      rcases p1 with ⟨a1, b1⟩
      simp only [ValidCircuits] at hv
      rcases hv with ⟨ha1, hb1, hodd1, heven1, hv_tail1⟩
      let x1 := iterShortcut (a1 + b1) x
      have split_tail : ∀ (tl : List (Nat × Nat)) (y : Nat),
          ValidCircuits tl y →
          ∃ (hiPref rest : List (Nat × Nat)) (yRest : Nat),
            tl = hiPref ++ rest ∧
            ValidCircuits hiPref y ∧
            yRest = iterShortcut (totalStepsCircuits hiPref) y ∧
            ValidCircuits rest yRest ∧
            countHighK k0 tl y = hiPref.length + countHighK k0 rest yRest ∧
            (rest = [] ∨ yRest + 1 < 2 ^ k0) := by
        intro tl
        induction tl with
        | nil =>
          intro y _
          exact ⟨[], [], y, rfl, trivial, rfl, trivial, by simp [countHighK], Or.inl rfl⟩
        | cons hd tl' ihtl =>
          intro y hy
          rcases hd with ⟨ah, bh⟩
          simp only [ValidCircuits] at hy
          rcases hy with ⟨hah, hbh, hoh, heh, htl'⟩
          by_cases hy_hi : 2 ^ k0 ≤ y + 1
          · obtain ⟨hp, rs, yr, heq, hvh, hyr, hvr, hch, hdisj⟩ := ihtl (iterShortcut (ah + bh) y) htl'
            refine ⟨(ah, bh) :: hp, rs, yr, by simp [heq], ⟨hah, hbh, hoh, heh, hvh⟩, ?_, hvr, ?_, hdisj⟩
            · rw [hyr, totalStepsCircuits, ← iterShortcut_add (ah + bh) (totalStepsCircuits hp) y]
            · simp only [countHighK, hy_hi, ↓reduceIte, List.length_cons, hch]
              omega
          · have hy_low : y + 1 < 2 ^ k0 := Nat.lt_of_not_ge hy_hi
            exact ⟨[], (ah, bh) :: tl', y, rfl, trivial, by simp [totalStepsCircuits, iterShortcut],
              ⟨hah, hbh, hoh, heh, htl'⟩, by simp [countHighK], Or.inr hy_low⟩
      obtain ⟨hiPref, rest, yRest, htl_eq, hv_hi, hyRest_eq, hv_rest, hch_tl, hrest_cond⟩ :=
        split_tail tail1 x1 hv_tail1
      have hch_full : countHighK k0 ((a1, b1) :: tail1) x = hiPref.length + countHighK k0 rest yRest := by
        have hnot_hi : ¬ (2 ^ k0 ≤ x + 1) := Nat.not_le_of_lt hx_low
        simp only [countHighK, hnot_hi, ↓reduceIte, Nat.zero_add]
        exact hch_tl
      have hlen_full : ((a1, b1) :: tail1).length = 1 + hiPref.length + rest.length := by
        rw [List.length_cons, htl_eq, List.length_append]
        omega
      have hrun_valid : ValidCircuits ((a1, b1) :: hiPref) x :=
        ⟨ha1, hb1, hodd1, heven1, hv_hi⟩
      have hrun_bound : totalOddCircuits ((a1, b1) :: hiPref) ≤
          cap.getD hiPref.length 0 := by
        have hr := runCapChain_sound ch k0 ((a1, b1) :: hiPref) x hvalid hk0 hrun_valid hx_low
        have hlen_run : ((a1, b1) :: hiPref).length = hiPref.length + 1 := by simp
        rw [hlen_run] at hr
        have hi_lt_cap : hiPref.length < cap.length := by omega
        exact Nat.le_trans hr (hbase hiPref.length hi_lt_cap)
      rcases hrest_cond with rfl | hyRest_low
      · have hch_eq : countHighK k0 ((a1, b1) :: tail1) x = hiPref.length := by
          rw [hch_full]; simp [countHighK]
        have hodd_eq : totalOddCircuits ((a1, b1) :: tail1) = totalOddCircuits ((a1, b1) :: hiPref) := by
          rw [htl_eq, List.append_nil]
        refine ⟨by omega, ?_⟩
        rw [hch_eq, hodd_eq, hlen_full, List.length_nil]
        have h1 : 1 + hiPref.length + 0 - hiPref.length = 1 := by omega
        rw [h1, Nat.one_mul]
        omega
      · by_cases hr_nil : rest = []
        · subst hr_nil
          have hch_eq : countHighK k0 ((a1, b1) :: tail1) x = hiPref.length := by
            rw [hch_full]; simp [countHighK]
          have hodd_eq : totalOddCircuits ((a1, b1) :: tail1) = totalOddCircuits ((a1, b1) :: hiPref) := by
            rw [htl_eq, List.append_nil]
          refine ⟨by omega, ?_⟩
          rw [hch_eq, hodd_eq, hlen_full, List.length_nil]
          have h1 : 1 + hiPref.length + 0 - hiPref.length = 1 := by omega
          rw [h1, Nat.one_mul]
          omega
        · have ih_r := ih rest yRest (by omega) hr_nil (by omega) hv_rest hyRest_low
          have hch_lt_r := ih_r.1
          have hodd_r := ih_r.2
          have hch_lt_full : countHighK k0 ((a1, b1) :: tail1) x < ((a1, b1) :: tail1).length := by omega
          refine ⟨hch_lt_full, ?_⟩
          have hodd_split : totalOddCircuits ((a1, b1) :: tail1) =
              totalOddCircuits ((a1, b1) :: hiPref) + totalOddCircuits rest := by
            have h_app : ∀ l1 l2 : List (Nat × Nat),
                totalOddCircuits (l1 ++ l2) = totalOddCircuits l1 + totalOddCircuits l2 := by
              intro l1 l2
              induction l1 with
              | nil => simp [totalOddCircuits]
              | cons p l1' ihl1 => rcases p with ⟨a, b⟩; simp only [List.cons_append, totalOddCircuits, ihl1]; omega
            simp only [totalOddCircuits, htl_eq, h_app]
            omega
          have hsum_idx : hiPref.length + countHighK k0 rest yRest < cap.length := by omega
          have hsup := hsuper hiPref.length (countHighK k0 rest yRest) hsum_idx
          rw [← hch_full] at hsup
          have hcnt_eq : ((a1, b1) :: tail1).length - countHighK k0 ((a1, b1) :: tail1) x =
              1 + (rest.length - countHighK k0 rest yRest) := by omega
          rw [hodd_split, hcnt_eq, Nat.add_mul, Nat.one_mul]
          omega

private theorem validCircuits_append_51b (cs1 cs2 : List (Nat × Nat)) (x : Nat) :
    ValidCircuits (cs1 ++ cs2) x ↔
      ValidCircuits cs1 x ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x) := by
  induction cs1 generalizing x with
  | nil => simp [ValidCircuits, totalStepsCircuits, iterShortcut]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, ValidCircuits, totalStepsCircuits]
    rw [ih (iterShortcut (a + b) x), ← iterShortcut_add]
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩,
           fun ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

private theorem totalStepsCircuits_append_51b (cs1 cs2 : List (Nat × Nat)) :
    totalStepsCircuits (cs1 ++ cs2) = totalStepsCircuits cs1 + totalStepsCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalStepsCircuits]
  | cons p rest ih => rcases p with ⟨a, b⟩; simp only [List.cons_append, totalStepsCircuits, ih]; omega

private theorem totalOddCircuits_append_51b (cs1 cs2 : List (Nat × Nat)) :
    totalOddCircuits (cs1 ++ cs2) = totalOddCircuits cs1 + totalOddCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalOddCircuits]
  | cons p rest ih => rcases p with ⟨a, b⟩; simp only [List.cons_append, totalOddCircuits, ih]; omega

private theorem countHighK_le_length_51b (K : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat), countHighK K cs x ≤ cs.length := by
  intro cs
  induction cs with
  | nil => intro _; simp [countHighK]
  | cons p rest ih =>
    intro x
    rcases p with ⟨a, b⟩
    simp only [countHighK, List.length_cons]
    split <;> have := ih (iterShortcut (a + b) x) <;> omega

/-- **Main Superadditive Envelope Closure Theorem:**
    for ANY closed cycle `(cs, x₀)` with `cs.length ≤ cap.length` and AT LEAST ONE low circuit
    `countHighK k0 cs x₀ < cs.length`, we have:
    `totalOddCircuits cs ≤ (cs.length - countHighK k0 cs x₀ - 1) * (k0 - 1) + cap.getD (countHighK k0 cs x₀) 0`. -/
theorem cycle_odd_sum_le_envCap (ch : ChainSpec) (k0 : Nat) (cap : List Nat)
    (hvalid : AllPairsChainValid ch) (hk0 : 1 ≤ k0)
    (hchk : checkEnvCapStruct ch k0 cap = true)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (_hne : cs ≠ []) (hlen : cs.length ≤ cap.length) (_hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hhas_low : countHighK k0 cs x₀ < cs.length) :
    totalOddCircuits cs ≤
      (cs.length - countHighK k0 cs x₀ - 1) * (k0 - 1) + cap.getD (countHighK k0 cs x₀) 0 := by
  obtain ⟨h0, _, hbase, hsuper⟩ := checkEnvCapStruct_sound ch k0 cap hchk
  have exists_low : ∀ (l : List (Nat × Nat)) (y : Nat),
      ValidCircuits l y → countHighK k0 l y < l.length →
      ∃ j, j < l.length ∧ iterShortcut (totalStepsCircuits (l.take j)) y + 1 < 2 ^ k0 := by
    intro l
    induction l with
    | nil => intro y _ hlt; simp at hlt
    | cons p rest ihl =>
      intro y hy hlt
      rcases p with ⟨a, b⟩
      simp only [ValidCircuits] at hy
      rcases hy with ⟨_, _, _, _, hrest⟩
      by_cases hy_hi : 2 ^ k0 ≤ y + 1
      · simp only [countHighK, hy_hi, ↓reduceIte, List.length_cons] at hlt
        obtain ⟨j, hj_lt, hj_low⟩ := ihl (iterShortcut (a + b) y) hrest (by omega)
        refine ⟨j + 1, by simp [hj_lt], ?_⟩
        simp only [List.take_succ_cons, totalStepsCircuits]
        rw [iterShortcut_add]
        exact hj_low
      · exact ⟨0, by simp, by simp [totalStepsCircuits, iterShortcut]; exact Nat.lt_of_not_ge hy_hi⟩
  obtain ⟨j, hj_lt, hj_low⟩ := exists_low cs x₀ hv hhas_low
  let cs1 := cs.take j
  let cs2 := cs.drop j
  let cs' := cs2 ++ cs1
  let y₀ := iterShortcut (totalStepsCircuits cs1) x₀
  have hsplit : cs1 ++ cs2 = cs := List.take_append_drop j cs
  have hv_sp := (validCircuits_append_51b cs1 cs2 x₀).mp (by rw [hsplit]; exact hv)
  have hne_cs2 : cs2 ≠ [] := by
    intro hnil
    have hlen_d : cs2.length = cs.length - j := List.length_drop
    rw [hnil] at hlen_d
    simp at hlen_d
    omega
  have hne' : cs' ≠ [] := by
    intro hnil
    simp [cs'] at hnil
    exact hne_cs2 hnil.1
  have hcyc_cs2 : iterShortcut (totalStepsCircuits cs2) y₀ = x₀ := by
    dsimp [y₀, cs1, cs2]
    rw [← iterShortcut_add, ← totalStepsCircuits_append_51b, hsplit, hcyc]
  have hv' : ValidCircuits cs' y₀ :=
    (validCircuits_append_51b cs2 cs1 y₀).mpr ⟨hv_sp.2, by rw [hcyc_cs2]; exact hv_sp.1⟩
  have hlen' : cs'.length = cs.length := by
    dsimp [cs']
    rw [List.length_append, List.length_drop, List.length_take_of_le (by omega)]
    omega
  have hodd' : totalOddCircuits cs' = totalOddCircuits cs := by
    dsimp [cs']
    rw [totalOddCircuits_append_51b, Nat.add_comm, ← totalOddCircuits_append_51b, hsplit]
  have hch_app : ∀ l1 l2 y,
      countHighK k0 (l1 ++ l2) y =
        countHighK k0 l1 y + countHighK k0 l2 (iterShortcut (totalStepsCircuits l1) y) := by
    intro l1 l2
    induction l1 with
    | nil => intro y; simp [countHighK, totalStepsCircuits, iterShortcut]
    | cons p l1' ihl1 =>
      intro y
      rcases p with ⟨a, b⟩
      simp only [List.cons_append, countHighK, totalStepsCircuits]
      rw [ihl1 (iterShortcut (a + b) y), ← iterShortcut_add (a + b) (totalStepsCircuits l1') y]
      by_cases hy : 2 ^ k0 ≤ y + 1 <;> simp only [hy, ↓reduceIte] <;> omega
  have hch' : countHighK k0 cs' y₀ = countHighK k0 cs x₀ := by
    have hc1 := hch_app cs2 cs1 y₀
    have hc2 := hch_app cs1 cs2 x₀
    rw [hcyc_cs2] at hc1
    dsimp [cs', y₀] at hc1 ⊢
    rw [← hsplit]
    omega
  have hrot := rotated_envCap_bound_aux ch k0 cap hvalid hk0 h0 hbase hsuper cs' y₀ hne'
    (by omega) hv' hj_low
  rw [hodd', hlen', hch'] at hrot
  have hpos_low : 1 ≤ cs.length - countHighK k0 cs x₀ := by omega
  have hsplit_mul : (cs.length - countHighK k0 cs x₀) * (k0 - 1) =
      (cs.length - countHighK k0 cs x₀ - 1) * (k0 - 1) + (k0 - 1) := by
    have h1 : cs.length - countHighK k0 cs x₀ = (cs.length - countHighK k0 cs x₀ - 1) + 1 := by omega
    calc
      (cs.length - countHighK k0 cs x₀) * (k0 - 1)
          = ((cs.length - countHighK k0 cs x₀ - 1) + 1) * (k0 - 1) := by rw [← h1]
      _ = (cs.length - countHighK k0 cs x₀ - 1) * (k0 - 1) + (k0 - 1) := by rw [Nat.add_mul, Nat.one_mul]
  rw [hsplit_mul] at hrot
  omega

/-! ### Part 3: Weighted 2-Tier Bernoulli Squeeze (`M = 2 ^ K`) -/

private theorem two_pow_add_steps_squeeze_51b (a b x : Nat)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * iterShortcut (a + b) x ≤ 3 ^ a * (x + 1) := by
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  calc
    2 ^ (a + b) * iterShortcut (a + b) x
        = 2 ^ a * (2 ^ b * iterShortcut b (iterShortcut a x)) := by
            rw [Nat.pow_add, Nat.mul_assoc, ← iterShortcut_add a b x]
    _ = 2 ^ a * iterShortcut a x := by rw [hfall]
    _ ≤ 2 ^ a * (iterShortcut a x + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = 3 ^ a * (x + 1) := hrise

/-- Exact integer weighted 2-tier product squeeze (zero division):
    `(M - q)^c_lo * (M - 1)^c_hi * 2^S * x_end ≤ M^(c_lo + c_hi) * 3^A * x₀`. -/
private theorem weighted_prod_chain_aux (K M q X₀ : Nat) (_hM : 1 ≤ M) (hq : 1 ≤ q) (_hqM : q ≤ M)
    (hMX : M ≤ q * X₀) (hM_eq : M = 2 ^ K) :
    ∀ (cs : List (Nat × Nat)) (x₀ : Nat),
      AllStartsGe X₀ cs x₀ → ValidCircuits cs x₀ →
      (M - q) ^ (cs.length - countHighK K cs x₀) * (M - 1) ^ countHighK K cs x₀ *
          2 ^ totalStepsCircuits cs * iterShortcut (totalStepsCircuits cs) x₀ ≤
        M ^ cs.length * 3 ^ totalOddCircuits cs * x₀ := by
  intro cs
  induction cs with
  | nil =>
    intro x₀ _ _
    simp [countHighK, totalStepsCircuits, totalOddCircuits, iterShortcut]
  | cons p rest ih =>
    intro x₀ hge hv
    rcases p with ⟨a, b⟩
    simp only [AllStartsGe] at hge
    simp only [ValidCircuits] at hv
    rcases hge with ⟨hx₀_X, hge_rest⟩
    rcases hv with ⟨ha, hb, hodd, heven, hv_rest⟩
    let x₁ := iterShortcut (a + b) x₀
    have ih_r := ih x₁ hge_rest hv_rest
    have hstep_sq := two_pow_add_steps_squeeze_51b a b x₀ ha hb hodd heven
    have hq_le_x : M ≤ q * x₀ := Nat.le_trans hMX (Nat.mul_le_mul_left q hx₀_X)
    have hlen_hi : countHighK K rest x₁ ≤ rest.length := countHighK_le_length_51b K rest x₁
    have h_step_total :
        ∀ (F : Nat) (_hF : F * (x₀ + 1) ≤ M * x₀),
          let cL := rest.length - countHighK K rest x₁
          let cH := countHighK K rest x₁
          (F * ((M - q) ^ cL * (M - 1) ^ cH)) *
              2 ^ totalStepsCircuits ((a, b) :: rest) * iterShortcut (totalStepsCircuits ((a, b) :: rest)) x₀ ≤
            M ^ ((a, b) :: rest).length * 3 ^ totalOddCircuits ((a, b) :: rest) * x₀ := by
      intro F hF cL cH
      have h1 : F * 2 ^ (a + b) * x₁ ≤ M * 3 ^ a * x₀ := by
        calc
          F * 2 ^ (a + b) * x₁ = F * (2 ^ (a + b) * x₁) := Nat.mul_assoc _ _ _
          _ ≤ F * (3 ^ a * (x₀ + 1)) := Nat.mul_le_mul_left F hstep_sq
          _ = 3 ^ a * (F * (x₀ + 1)) := by rw [Nat.mul_left_comm F (3 ^ a)]
          _ ≤ 3 ^ a * (M * x₀) := Nat.mul_le_mul_left _ hF
          _ = M * 3 ^ a * x₀ := by rw [Nat.mul_left_comm (3 ^ a) M x₀, ← Nat.mul_assoc]
      have hts_eq : totalStepsCircuits ((a, b) :: rest) = (a + b) + totalStepsCircuits rest := rfl
      have hto_eq : totalOddCircuits ((a, b) :: rest) = a + totalOddCircuits rest := rfl
      have hit_eq : iterShortcut (totalStepsCircuits ((a, b) :: rest)) x₀ = iterShortcut (totalStepsCircuits rest) x₁ := by
        rw [hts_eq, iterShortcut_add]
      rw [hit_eq, hts_eq, hto_eq, List.length_cons, Nat.pow_add 2, Nat.pow_add 3, Nat.pow_succ M,
          Nat.mul_comm (M ^ rest.length) M]
      let P := (M - q) ^ cL * (M - 1) ^ cH
      have hmul1 : P * 2 ^ totalStepsCircuits rest * iterShortcut (totalStepsCircuits rest) x₁ * (F * 2 ^ (a + b)) ≤
          (M ^ rest.length * 3 ^ totalOddCircuits rest * x₁) * (F * 2 ^ (a + b)) :=
        Nat.mul_le_mul_right _ ih_r
      have hlhs_r :
          (F * P) * (2 ^ (a + b) * 2 ^ totalStepsCircuits rest) * iterShortcut (totalStepsCircuits rest) x₁ =
            (P * 2 ^ totalStepsCircuits rest * iterShortcut (totalStepsCircuits rest) x₁) * (F * 2 ^ (a + b)) := by
        calc
          (F * P) * (2 ^ (a + b) * 2 ^ totalStepsCircuits rest) * iterShortcut (totalStepsCircuits rest) x₁
              = (F * 2 ^ (a + b)) * (P * 2 ^ totalStepsCircuits rest * iterShortcut (totalStepsCircuits rest) x₁) := by
                  simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm P (2 ^ (a + b))]
          _ = (P * 2 ^ totalStepsCircuits rest * iterShortcut (totalStepsCircuits rest) x₁) * (F * 2 ^ (a + b)) :=
                  Nat.mul_comm _ _
      have hrhs_m :
          (M ^ rest.length * 3 ^ totalOddCircuits rest * x₁) * (F * 2 ^ (a + b)) =
            (M ^ rest.length * 3 ^ totalOddCircuits rest) * (F * 2 ^ (a + b) * x₁) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm x₁ (F * 2 ^ (a + b)), Nat.mul_assoc F (2 ^ (a + b)) x₁]
      have hmul2 :
          (M ^ rest.length * 3 ^ totalOddCircuits rest) * (F * 2 ^ (a + b) * x₁) ≤
            (M ^ rest.length * 3 ^ totalOddCircuits rest) * (M * 3 ^ a * x₀) :=
        Nat.mul_le_mul_left _ h1
      have hrhs_r :
          (M ^ rest.length * 3 ^ totalOddCircuits rest) * (M * 3 ^ a * x₀) =
            M * M ^ rest.length * (3 ^ a * 3 ^ totalOddCircuits rest) * x₀ := by
        calc
          (M ^ rest.length * 3 ^ totalOddCircuits rest) * (M * 3 ^ a * x₀)
              = (M ^ rest.length * M) * (3 ^ totalOddCircuits rest * 3 ^ a) * x₀ := by
                  simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (3 ^ totalOddCircuits rest) M]
          _ = M * M ^ rest.length * (3 ^ a * 3 ^ totalOddCircuits rest) * x₀ := by
                  rw [Nat.mul_comm (M ^ rest.length) M, Nat.mul_comm (3 ^ totalOddCircuits rest) (3 ^ a)]
      rw [hlhs_r, ← hrhs_r]
      exact Nat.le_trans hmul1 (Nat.le_trans (Nat.le_of_eq hrhs_m) hmul2)
    by_cases hx_hi : 2 ^ K ≤ x₀ + 1
    · have hc_eq : countHighK K ((a, b) :: rest) x₀ = countHighK K rest x₁ + 1 := by
        simp only [countHighK, hx_hi, ↓reduceIte]; dsimp [x₁]; omega
      have hlo_eq : ((a, b) :: rest).length - countHighK K ((a, b) :: rest) x₀ =
          rest.length - countHighK K rest x₁ := by
        simp only [List.length_cons, hc_eq]; omega
      have h1_step : (M - 1) * (x₀ + 1) ≤ M * x₀ := by
        have hM_le_x1 : M ≤ x₀ + 1 := by rw [hM_eq]; exact hx_hi
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      have hfin := h_step_total (M - 1) h1_step
      rw [hlo_eq, hc_eq, Nat.pow_succ (M - 1), Nat.mul_comm ((M - 1) ^ countHighK K rest x₁) (M - 1)]
      have hl_eq :
          (M - q) ^ (rest.length - countHighK K rest x₁) * ((M - 1) * (M - 1) ^ countHighK K rest x₁) =
            (M - 1) * ((M - q) ^ (rest.length - countHighK K rest x₁) * (M - 1) ^ countHighK K rest x₁) :=
        Nat.mul_left_comm _ (M - 1) _
      rwa [hl_eq]
    · have hc_eq : countHighK K ((a, b) :: rest) x₀ = countHighK K rest x₁ := by
        simp [countHighK, hx_hi, x₁]
      have hlo_eq : ((a, b) :: rest).length - countHighK K ((a, b) :: rest) x₀ =
          (rest.length - countHighK K rest x₁) + 1 := by
        simp only [List.length_cons, hc_eq]; omega
      have hq_step : (M - q) * (x₀ + 1) ≤ M * x₀ := by
        rw [Nat.sub_mul, Nat.mul_add M x₀ 1, Nat.mul_one, Nat.mul_add q x₀ 1, Nat.mul_one]
        omega
      have hfin := h_step_total (M - q) hq_step
      rw [hlo_eq, hc_eq, Nat.pow_succ (M - q), Nat.mul_comm ((M - q) ^ (rest.length - countHighK K rest x₁)) (M - q)]
      calc
        ((M - q) * (M - q) ^ (rest.length - countHighK K rest x₁) * (M - 1) ^ countHighK K rest x₁) *
            2 ^ totalStepsCircuits ((a, b) :: rest) * iterShortcut (totalStepsCircuits ((a, b) :: rest)) x₀
            = (M - q) * ((M - q) ^ (rest.length - countHighK K rest x₁) * (M - 1) ^ countHighK K rest x₁) *
                2 ^ totalStepsCircuits ((a, b) :: rest) * iterShortcut (totalStepsCircuits ((a, b) :: rest)) x₀ := by
                rw [Nat.mul_assoc (M - q)]
        _ ≤ M ^ ((a, b) :: rest).length * 3 ^ totalOddCircuits ((a, b) :: rest) * x₀ := hfin

/-- **Weighted 2-Tier Bernoulli Linear Squeeze:**
    given `AllStartsGe X₀ cs x₀`, `ValidCircuits cs x₀`, `iterShortcut S x₀ = x₀`,
    `M = 2 ^ K`, `M ≤ q * X₀`, `cs.length - countHighK K cs x₀ ≤ c_bound`, `cs.length ≤ m_max`,
    we conclude: `2 ^ S * (M - (c_bound * (q - 1) + m_max)) ≤ 3 ^ A * M`. -/
theorem weighted_two_tier_squeeze (K q X₀ c_bound m_max : Nat)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (_hK : 1 ≤ K) (hq : 1 ≤ q) (hqM : q ≤ 2 ^ K) (hMX : 2 ^ K ≤ q * X₀)
    (_hne : cs ≠ []) (hx₀ : 1 ≤ x₀) (hm_le : cs.length ≤ m_max)
    (hc_lo : cs.length - countHighK K cs x₀ ≤ c_bound)
    (hge : AllStartsGe X₀ cs x₀) (hv : ValidCircuits cs x₀)
    (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀) :
    2 ^ totalStepsCircuits cs * (2 ^ K - (c_bound * (q - 1) + m_max)) ≤
      3 ^ totalOddCircuits cs * 2 ^ K := by
  let M := 2 ^ K
  let cL := cs.length - countHighK K cs x₀
  let cH := countHighK K cs x₀
  have hM : 1 ≤ M := one_le_pow_51b 2 K (by decide)
  have hlen_hi : cH ≤ cs.length := countHighK_le_length_51b K cs x₀
  have hlen_sum : cL + cH = cs.length := by dsimp [cL, cH]; omega
  rcases Nat.lt_or_ge M (c_bound * (q - 1) + m_max) with hlt_zero | hle_M
  · have : M - (c_bound * (q - 1) + m_max) = 0 := by omega
    rw [this, Nat.mul_zero]; exact Nat.zero_le _
  · have h_sub_le : cL * q + cH ≤ c_bound * (q - 1) + m_max := by
      have h1 : cL * q + cH = cL * (q - 1) + cs.length := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : cL ≤ cL * q := Nat.le_mul_of_pos_right cL hq
        omega
      have h2 : cL * (q - 1) + cs.length ≤ c_bound * (q - 1) + m_max :=
        Nat.add_le_add (Nat.mul_le_mul_right (q - 1) hc_lo) hm_le
      omega
    have hL_le_M : cL * q ≤ M := by
      have : cL * (q - 1) ≤ c_bound * (q - 1) := Nat.mul_le_mul_right _ hc_lo
      have : cL * q ≤ cL * (q - 1) + cL := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      omega
    have hH_le_M : cH ≤ M := Nat.le_trans hlen_hi (Nat.le_trans hm_le (by omega))
    have h_chain := weighted_prod_chain_aux K M q X₀ hM hq hqM hMX rfl cs x₀ hge hv
    rw [hcyc] at h_chain
    have h_x0_cancel : (M - q) ^ cL * (M - 1) ^ cH * 2 ^ totalStepsCircuits cs ≤
        M ^ cs.length * 3 ^ totalOddCircuits cs :=
      Nat.le_of_mul_le_mul_right h_chain hx₀
    have hbL := gen_bernoulli_sub_51b M q cL hL_le_M
    have hbH := gen_bernoulli_sub_51b M 1 cH (by simpa using hH_le_M)
    rw [Nat.mul_one] at hbH
    have h_pair_bern : M * (M - (cL * q + cH)) ≤ (M - cL * q) * (M - cH) := by
      rcases Nat.lt_or_ge M (cL * q + cH) with hlt | hge_sum
      · have : M - (cL * q + cH) = 0 := by omega
        rw [this, Nat.mul_zero]; exact Nat.zero_le _
      · have hsub1 : (M - cL * q) * (M - cH) + M * (cL * q + cH) = M * M + (cL * q) * cH := by
          have h1 : (M - cL * q) * (M - cH) + (M - cL * q) * cH = (M - cL * q) * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hH_le_M]
          have h2 : (M - cL * q) * M + (cL * q) * M = M * M := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_M]
          have h3 : M * (cL * q + cH) = M * (cL * q) + M * cH := Nat.mul_add M (cL * q) cH
          have h4 : M * cH = (M - cL * q) * cH + (cL * q) * cH := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_M]
          have h5 : M * (cL * q) = (cL * q) * M := Nat.mul_comm M (cL * q)
          omega
        have hsub2 : M * (M - (cL * q + cH)) + M * (cL * q + cH) = M * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hge_sum]
        omega
    have h_bern_prod : M ^ (cL + cH + 1) * (M - (cL * q + cH)) ≤
        M * M * ((M - q) ^ cL * (M - 1) ^ cH) := by
      calc
        M ^ (cL + cH + 1) * (M - (cL * q + cH))
            = (M ^ cL * M ^ cH) * (M * (M - (cL * q + cH))) := by
                rw [Nat.pow_add M (cL + cH) 1, Nat.pow_one, Nat.pow_add M cL cH, Nat.mul_assoc]
        _ ≤ (M ^ cL * M ^ cH) * ((M - cL * q) * (M - cH)) := Nat.mul_le_mul_left _ h_pair_bern
        _ = (M ^ cL * (M - cL * q)) * (M ^ cH * (M - cH)) := by
              rw [Nat.mul_assoc (M ^ cL) (M ^ cH), Nat.mul_left_comm (M ^ cH) (M - cL * q), ← Nat.mul_assoc]
        _ ≤ (M * (M - q) ^ cL) * (M * (M - 1) ^ cH) := Nat.mul_le_mul hbL hbH
        _ = M * M * ((M - q) ^ cL * (M - 1) ^ cH) := by
              rw [Nat.mul_assoc M ((M - q) ^ cL), Nat.mul_left_comm ((M - q) ^ cL) M, ← Nat.mul_assoc]
    have h_comb :
        M ^ (cL + cH + 1) * (2 ^ totalStepsCircuits cs * (M - (cL * q + cH))) ≤
          M ^ (cL + cH + 1) * (3 ^ totalOddCircuits cs * M) := by
      calc
        M ^ (cL + cH + 1) * (2 ^ totalStepsCircuits cs * (M - (cL * q + cH)))
            = 2 ^ totalStepsCircuits cs * (M ^ (cL + cH + 1) * (M - (cL * q + cH))) :=
                Nat.mul_left_comm _ _ _
        _ ≤ 2 ^ totalStepsCircuits cs * (M * M * ((M - q) ^ cL * (M - 1) ^ cH)) :=
                Nat.mul_le_mul_left _ h_bern_prod
        _ = M * M * ((M - q) ^ cL * (M - 1) ^ cH * 2 ^ totalStepsCircuits cs) := by
                rw [Nat.mul_comm (2 ^ totalStepsCircuits cs), Nat.mul_assoc (M * M)]
        _ ≤ M * M * (M ^ cs.length * 3 ^ totalOddCircuits cs) :=
                Nat.mul_le_mul_left _ h_x0_cancel
        _ = M ^ (cL + cH + 1) * (3 ^ totalOddCircuits cs * M) := by
                rw [hlen_sum, Nat.pow_add M cs.length 1, Nat.pow_one]
                have hrearr : M * M * (M ^ cs.length * 3 ^ totalOddCircuits cs) =
                    M ^ cs.length * M * (3 ^ totalOddCircuits cs * M) := by
                  calc
                    M * M * (M ^ cs.length * 3 ^ totalOddCircuits cs)
                        = (M * M * M ^ cs.length) * 3 ^ totalOddCircuits cs := (Nat.mul_assoc (M * M) _ _).symm
                    _ = (M * (M ^ cs.length * M)) * 3 ^ totalOddCircuits cs := by
                          rw [Nat.mul_assoc M M (M ^ cs.length), Nat.mul_comm M (M ^ cs.length)]
                    _ = (M ^ cs.length * M) * (M * 3 ^ totalOddCircuits cs) := by
                          rw [Nat.mul_comm M (M ^ cs.length * M), Nat.mul_assoc]
                    _ = M ^ cs.length * M * (3 ^ totalOddCircuits cs * M) := by
                          rw [Nat.mul_comm M (3 ^ totalOddCircuits cs)]
                exact hrearr
    have h_cancel := Nat.le_of_mul_le_mul_left h_comb (one_le_pow_51b M _ hM)
    have h_sub_mono : M - (c_bound * (q - 1) + m_max) ≤ M - (cL * q + cH) := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ h_sub_mono) h_cancel

/-- Simple single-tier squeeze lift (`M0 ≤ M_x`, `m ≤ m_max`) yielding `2^S * (M0 - m_max) ≤ 3^A * M0`. -/
theorem linear_squeeze_lift_51b (A S M_x M0 m m_max : Nat)
    (hm_le : m ≤ m_max) (hM0_le : M0 ≤ M_x) (hlin : 2 ^ S * (M_x - m) ≤ 3 ^ A * M_x) :
    2 ^ S * (M0 - m_max) ≤ 3 ^ A * M0 := by
  have h1 : 2 ^ S * (M0 - m) ≤ 3 ^ A * M0 := by
    rcases Nat.lt_or_ge M0 m with hlt | _
    · have : M0 - m = 0 := by omega
      rw [this, Nat.mul_zero]; exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos M_x with rfl | hM_pos
      · have : M0 = 0 := by omega
        subst this; simp
      · have h_mul : M_x * (2 ^ S * (M0 - m)) ≤ M_x * (3 ^ A * M0) := by
          have hcross : M_x * (M0 - m) ≤ M0 * (M_x - m) := by
            rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm M_x M0]
            exact Nat.sub_le_sub_left (Nat.mul_le_mul_right m hM0_le) (M0 * M_x)
          calc
            M_x * (2 ^ S * (M0 - m)) = 2 ^ S * (M_x * (M0 - m)) := Nat.mul_left_comm _ _ _
            _ ≤ 2 ^ S * (M0 * (M_x - m)) := Nat.mul_le_mul_left _ hcross
            _ = M0 * (2 ^ S * (M_x - m)) := Nat.mul_left_comm _ _ _
            _ ≤ M0 * (3 ^ A * M_x) := Nat.mul_le_mul_left _ hlin
            _ = M_x * (3 ^ A * M0) := by
                  rw [Nat.mul_left_comm M0 (3 ^ A) M_x, ← Nat.mul_assoc, Nat.mul_comm (3 ^ A * M0) M_x]
        exact Nat.le_of_mul_le_mul_left h_mul hM_pos
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm_le M0)) h1

/-! ### Part 4: Propagated `D320` CF `PowBounds` (`c[10]..c[56]`) & `cf_unimodular_advance` -/

private def D320 : Nat := 2 ^ 320

private def numTerm (isOdd : Bool) (p q : Nat) : Nat :=
  if isOdd then 2 ^ q else 3 ^ p

private def denTerm (isOdd : Bool) (p q : Nat) : Nat :=
  if isOdd then 3 ^ p else 2 ^ q

private def ParityPowBounds (isOdd : Bool) (p q D lo hi : Nat) : Prop :=
  lo * denTerm isOdd p q ≤ numTerm isOdd p q * D ∧
    numTerm isOdd p q * D ≤ hi * denTerm isOdd p q

private theorem numTerm_add (b : Bool) (p1 q1 p2 q2 : Nat) :
    numTerm b (p1 + p2) (q1 + q2) = numTerm b p1 q1 * numTerm b p2 q2 := by
  cases b <;> simp [numTerm, Nat.pow_add]

private theorem denTerm_add (b : Bool) (p1 q1 p2 q2 : Nat) :
    denTerm b (p1 + p2) (q1 + q2) = denTerm b p1 q1 * denTerm b p2 q2 := by
  cases b <;> simp [denTerm, Nat.pow_add]

private theorem numTerm_mul (b : Bool) (e p q : Nat) :
    numTerm b (e * p) (e * q) = (numTerm b p q) ^ e := by
  cases b <;> dsimp [numTerm] <;> rw [← Nat.pow_mul, Nat.mul_comm]

private theorem denTerm_mul (b : Bool) (e p q : Nat) :
    denTerm b (e * p) (e * q) = (denTerm b p q) ^ e := by
  cases b <;> dsimp [denTerm] <;> rw [← Nat.pow_mul, Nat.mul_comm]

private def scaleMulPair (D : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1) / D, (x.2 * y.2 + D - 1) / D)

private theorem scaleMulPair_sound (b : Bool) (D p1 q1 p2 q2 : Nat) (x y : Nat × Nat)
    (hD : 1 ≤ D)
    (hx : ParityPowBounds b p1 q1 D x.1 x.2)
    (hy : ParityPowBounds b p2 q2 D y.1 y.2) :
    ParityPowBounds b (p1 + p2) (q1 + q2) D (scaleMulPair D x y).1 (scaleMulPair D x y).2 := by
  let z := scaleMulPair D x y
  constructor
  · have hmul : (x.1 * y.1) * (denTerm b p1 q1 * denTerm b p2 q2) ≤
        (numTerm b p1 q1 * numTerm b p2 q2) * (D * D) := by
      have h12 := Nat.mul_le_mul hx.1 hy.1
      calc
        (x.1 * y.1) * (denTerm b p1 q1 * denTerm b p2 q2)
            = (x.1 * denTerm b p1 q1) * (y.1 * denTerm b p2 q2) := by
                rw [Nat.mul_assoc x.1 y.1, Nat.mul_left_comm y.1 (denTerm b p1 q1), ← Nat.mul_assoc]
        _ ≤ (numTerm b p1 q1 * D) * (numTerm b p2 q2 * D) := h12
        _ = (numTerm b p1 q1 * numTerm b p2 q2) * (D * D) := by
              rw [Nat.mul_assoc (numTerm b p1 q1) D, Nat.mul_left_comm D (numTerm b p2 q2), ← Nat.mul_assoc]
    have hdiv_le : z.1 * D ≤ x.1 * y.1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (x.1 * y.1) D
    have hfinD : D * (z.1 * denTerm b (p1 + p2) (q1 + q2)) ≤ D * (numTerm b (p1 + p2) (q1 + q2) * D) := by
      rw [numTerm_add, denTerm_add]
      calc
        D * (z.1 * (denTerm b p1 q1 * denTerm b p2 q2))
            = (z.1 * D) * (denTerm b p1 q1 * denTerm b p2 q2) := by
                rw [Nat.mul_comm D, Nat.mul_assoc z.1 _ D, Nat.mul_comm (denTerm b p1 q1 * denTerm b p2 q2) D, ← Nat.mul_assoc]
        _ ≤ (x.1 * y.1) * (denTerm b p1 q1 * denTerm b p2 q2) := Nat.mul_le_mul_right _ hdiv_le
        _ ≤ (numTerm b p1 q1 * numTerm b p2 q2) * (D * D) := hmul
        _ = D * (numTerm b p1 q1 * numTerm b p2 q2 * D) := by
              rw [← Nat.mul_assoc, Nat.mul_comm _ D]
    exact Nat.le_of_mul_le_mul_left hfinD hD
  · have hmul : (numTerm b p1 q1 * numTerm b p2 q2) * (D * D) ≤
        (x.2 * y.2) * (denTerm b p1 q1 * denTerm b p2 q2) := by
      have h12 := Nat.mul_le_mul hx.2 hy.2
      calc
        (numTerm b p1 q1 * numTerm b p2 q2) * (D * D)
            = (numTerm b p1 q1 * D) * (numTerm b p2 q2 * D) := by
                rw [Nat.mul_assoc (numTerm b p1 q1), Nat.mul_left_comm (numTerm b p2 q2) D, ← Nat.mul_assoc]
        _ ≤ (x.2 * denTerm b p1 q1) * (y.2 * denTerm b p2 q2) := h12
        _ = (x.2 * y.2) * (denTerm b p1 q1 * denTerm b p2 q2) := by
              rw [Nat.mul_assoc x.2, Nat.mul_left_comm (denTerm b p1 q1) y.2, ← Nat.mul_assoc]
    have hdiv_ge : x.2 * y.2 ≤ z.2 * D := by
      dsimp [z, scaleMulPair]
      have hdm := Nat.div_add_mod (x.2 * y.2 + D - 1) D
      have hrm := Nat.mod_lt (x.2 * y.2 + D - 1) hD
      rw [Nat.mul_comm D] at hdm
      omega
    have hfinD : D * (numTerm b (p1 + p2) (q1 + q2) * D) ≤ D * (z.2 * denTerm b (p1 + p2) (q1 + q2)) := by
      rw [numTerm_add, denTerm_add]
      calc
        D * (numTerm b p1 q1 * numTerm b p2 q2 * D)
            = (numTerm b p1 q1 * numTerm b p2 q2) * (D * D) := by rw [Nat.mul_comm D, Nat.mul_assoc]
        _ ≤ (x.2 * y.2) * (denTerm b p1 q1 * denTerm b p2 q2) := hmul
        _ ≤ (z.2 * D) * (denTerm b p1 q1 * denTerm b p2 q2) := Nat.mul_le_mul_right _ hdiv_ge
        _ = D * (z.2 * (denTerm b p1 q1 * denTerm b p2 q2)) := by
              rw [Nat.mul_assoc z.2 D, Nat.mul_left_comm D z.2]
    exact Nat.le_of_mul_le_mul_left hfinD hD

private def scalePowLin (D lo hi : Nat) : Nat → Nat × Nat
  | 0 => (D, D)
  | a + 1 => scaleMulPair D (scalePowLin D lo hi a) (lo, hi)

private theorem scalePowLin_sound (b : Bool) (D p q lo hi : Nat) (hD : 1 ≤ D)
    (h : ParityPowBounds b p q D lo hi) :
    ∀ a, ParityPowBounds b (a * p) (a * q) D (scalePowLin D lo hi a).1 (scalePowLin D lo hi a).2 := by
  intro a
  induction a with
  | zero =>
    simp only [Nat.zero_mul, scalePowLin, ParityPowBounds]
    cases b <;> simp [numTerm, denTerm, Nat.mul_comm]
  | succ a ih =>
    simp only [Nat.succ_mul, scalePowLin]
    exact scaleMulPair_sound b D (a * p) (a * q) p q (scalePowLin D lo hi a) (lo, hi) hD ih h

private def cfStepRat (D l2 h2 l1 h1 a : Nat) : Nat × Nat :=
  let pr := scalePowLin D l1 h1 a
  ((l2 * D) / pr.2, (h2 * D + pr.1 - 1) / pr.1)

private theorem cf_propagate_parity (b : Bool) (D p2 q2 l2 h2 p1 q1 l1 h1 a : Nat)
    (hD : 1 ≤ D) (hp_pos : 1 ≤ (scalePowLin D l1 h1 a).1) (hphi_pos : 1 ≤ (scalePowLin D l1 h1 a).2)
    (h_prev2 : ParityPowBounds b p2 q2 D l2 h2)
    (h_prev1 : ParityPowBounds (!b) p1 q1 D l1 h1) :
    ParityPowBounds b (a * p1 + p2) (a * q1 + q2) D
      (cfStepRat D l2 h2 l1 h1 a).1 (cfStepRat D l2 h2 l1 h1 a).2 := by
  let pr := scalePowLin D l1 h1 a
  have hpr := scalePowLin_sound (!b) D p1 q1 l1 h1 hD h_prev1 a
  have hnum_swap : numTerm (!b) (a * p1) (a * q1) = denTerm b (a * p1) (a * q1) := by
    cases b <;> rfl
  have hden_swap : denTerm (!b) (a * p1) (a * q1) = numTerm b (a * p1) (a * q1) := by
    cases b <;> rfl
  unfold ParityPowBounds at hpr
  rw [hnum_swap, hden_swap] at hpr
  constructor
  · have hdiv_le : ((l2 * D) / pr.2) * pr.2 ≤ l2 * D := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (l2 * D) pr.2
    have hmul : pr.2 * ((l2 * D / pr.2) * denTerm b (a * p1 + p2) (a * q1 + q2)) ≤
        pr.2 * (numTerm b (a * p1 + p2) (a * q1 + q2) * D) := by
      rw [denTerm_add, numTerm_add]
      calc
        pr.2 * ((l2 * D / pr.2) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2))
            = (pr.2 * (l2 * D / pr.2)) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2) :=
                (Nat.mul_assoc _ _ _).symm
        _ = ((l2 * D / pr.2) * pr.2) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2) := by
              rw [Nat.mul_comm pr.2]
        _ ≤ (l2 * D) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2) :=
              Nat.mul_le_mul_right _ hdiv_le
        _ = (l2 * denTerm b p2 q2) * (denTerm b (a * p1) (a * q1) * D) := by
              calc
                (l2 * D) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2)
                    = l2 * (D * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2)) := Nat.mul_assoc _ _ _
                _ = l2 * ((D * denTerm b (a * p1) (a * q1)) * denTerm b p2 q2) := by
                      rw [Nat.mul_assoc D]
                _ = l2 * (denTerm b p2 q2 * (denTerm b (a * p1) (a * q1) * D)) := by
                      rw [Nat.mul_comm (D * denTerm b (a * p1) (a * q1)), Nat.mul_comm D (denTerm b (a * p1) (a * q1))]
                _ = (l2 * denTerm b p2 q2) * (denTerm b (a * p1) (a * q1) * D) :=
                      (Nat.mul_assoc _ _ _).symm
        _ ≤ (numTerm b p2 q2 * D) * (pr.2 * numTerm b (a * p1) (a * q1)) :=
              Nat.mul_le_mul h_prev2.1 hpr.2
        _ = pr.2 * ((numTerm b (a * p1) (a * q1) * numTerm b p2 q2) * D) := by
              have hcomm1 : (numTerm b p2 q2 * D) * (pr.2 * numTerm b (a * p1) (a * q1)) =
                  pr.2 * (numTerm b (a * p1) (a * q1) * numTerm b p2 q2 * D) := by
                calc
                  (numTerm b p2 q2 * D) * (pr.2 * numTerm b (a * p1) (a * q1))
                      = pr.2 * ((numTerm b p2 q2 * D) * numTerm b (a * p1) (a * q1)) :=
                          Nat.mul_left_comm (numTerm b p2 q2 * D) pr.2 _
                  _ = pr.2 * (numTerm b (a * p1) (a * q1) * (numTerm b p2 q2 * D)) := by
                        rw [Nat.mul_comm (numTerm b p2 q2 * D) (numTerm b (a * p1) (a * q1))]
                  _ = pr.2 * (numTerm b (a * p1) (a * q1) * numTerm b p2 q2 * D) := by
                        rw [Nat.mul_assoc (numTerm b (a * p1) (a * q1))]
              exact hcomm1
    exact Nat.le_of_mul_le_mul_left hmul hphi_pos
  · have hdiv_ge : h2 * D ≤ ((h2 * D + pr.1 - 1) / pr.1) * pr.1 := by
      have hp_pos' : 0 < pr.1 := hp_pos
      have hdm := Nat.div_add_mod (h2 * D + pr.1 - 1) pr.1
      have hrm := Nat.mod_lt (h2 * D + pr.1 - 1) hp_pos'
      rw [Nat.mul_comm pr.1] at hdm
      omega
    have hmul : pr.1 * (numTerm b (a * p1 + p2) (a * q1 + q2) * D) ≤
        pr.1 * (((h2 * D + pr.1 - 1) / pr.1) * denTerm b (a * p1 + p2) (a * q1 + q2)) := by
      rw [denTerm_add, numTerm_add]
      calc
        pr.1 * (numTerm b (a * p1) (a * q1) * numTerm b p2 q2 * D)
            = (pr.1 * numTerm b (a * p1) (a * q1)) * (numTerm b p2 q2 * D) := by
                simp only [Nat.mul_assoc]
        _ ≤ (denTerm b (a * p1) (a * q1) * D) * (h2 * denTerm b p2 q2) :=
              Nat.mul_le_mul hpr.1 h_prev2.2
        _ = (h2 * D) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2) := by
              calc
                (denTerm b (a * p1) (a * q1) * D) * (h2 * denTerm b p2 q2)
                    = ((denTerm b (a * p1) (a * q1) * D) * h2) * denTerm b p2 q2 :=
                        (Nat.mul_assoc _ _ _).symm
                _ = ((h2 * D) * denTerm b (a * p1) (a * q1)) * denTerm b p2 q2 := by
                      rw [Nat.mul_comm (denTerm b (a * p1) (a * q1) * D) h2]
                      rw [Nat.mul_comm (denTerm b (a * p1) (a * q1)) D]
                      rw [← Nat.mul_assoc h2 D (denTerm b (a * p1) (a * q1))]
                _ = (h2 * D) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2) :=
                      Nat.mul_assoc (h2 * D) _ _
        _ ≤ (((h2 * D + pr.1 - 1) / pr.1) * pr.1) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2) :=
              Nat.mul_le_mul_right _ hdiv_ge
        _ = pr.1 * (((h2 * D + pr.1 - 1) / pr.1) * (denTerm b (a * p1) (a * q1) * denTerm b p2 q2)) := by
              rw [Nat.mul_comm ((h2 * D + pr.1 - 1) / pr.1) pr.1, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul hp_pos

/-- Exact CF convergent pair state `(p1, q1, l1, h1, p2, q2, l2, h2)` starting from `(c[10], c[11])`. -/
structure CFState where
  p1 : Nat
  q1 : Nat
  l1 : Nat
  h1 : Nat
  p2 : Nat
  q2 : Nat
  l2 : Nat
  h2 : Nat

private def lo10_320 : Nat := 2136002553781793526940807409924123176763253949830073600950335507208794997495803720052521441660747
private def hi10_320 : Nat := 2136002553781793526940807409924123176763253949830073600950335507208794997495803720052521441660748
private def lo11_320 : Nat := 2135994863731105960823529703757161621553540276527089054083241135358556235613361785960295302386070
private def hi11_320 : Nat := 2135994863731105960823529703757161621553540276527089054083241135358556235613361785960295302386071

private def cfState0 : CFState :=
  ⟨31867, 50508, lo10_320, hi10_320, 79335, 125743, lo11_320, hi11_320⟩

private def cfDigits12_56 : List Nat :=
  [1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9, 2, 5, 7, 1, 1, 4, 8, 1, 11, 1, 20, 2, 1, 10, 1, 4, 1, 1, 1, 1, 1, 37, 4, 55, 1, 1, 49, 1, 1, 1, 4, 1, 3, 2]

private def cfStateStep (n : Nat) (st : CFState) : CFState :=
  let a := cfDigits12_56.getD n 1
  let pr := cfStepRat D320 st.l1 st.h1 st.l2 st.h2 a
  ⟨st.p2, st.q2, st.l2, st.h2, a * st.p2 + st.p1, a * st.q2 + st.q1, pr.1, pr.2⟩

private def cfState : Nat → CFState
  | 0 => cfState0
  | n + 1 => cfStateStep n (cfState n)

private def checkCFStepsPos : Nat → CFState → Bool
  | 0, st => D320 < st.l1 && D320 < st.l2
  | n + 1, st =>
    let a := cfDigits12_56.getD n 1
    let sp := scalePowLin D320 st.l2 st.h2 a
    (1 ≤ sp.1 && 1 ≤ sp.2 && D320 < st.l1 && D320 < st.l2) && checkCFStepsPos n (cfStateStep n st)

private def checkCFPrefixPos (k : Nat) : Bool :=
  let rec go (idx : Nat) (st : CFState) : Bool :=
    match idx with
    | 0 => D320 < st.l1 && D320 < st.l2
    | idx' + 1 =>
      let n := k - (idx' + 1)
      let a := cfDigits12_56.getD n 1
      let sp := scalePowLin D320 st.l2 st.h2 a
      (1 ≤ sp.1 && 1 ≤ sp.2 && D320 < st.l1 && D320 < st.l2) && go idx' (cfStateStep n st)
  go k cfState0

set_option exponentiation.threshold 200000 in
private theorem c10_320_bounds : ParityPowBounds false 31867 50508 D320 lo10_320 hi10_320 := by
  unfold ParityPowBounds numTerm denTerm
  refine ⟨by decide, by decide⟩

set_option exponentiation.threshold 200000 in
private theorem c11_320_bounds : ParityPowBounds true 79335 125743 D320 lo11_320 hi11_320 := by
  unfold ParityPowBounds numTerm denTerm
  refine ⟨by decide, by decide⟩

private def checkCF45 : Bool :=
  let rec go (n rem : Nat) (st : CFState) : Bool :=
    match rem with
    | 0 => D320 < st.l1 && D320 < st.l2
    | rem' + 1 =>
      let a := cfDigits12_56.getD n 1
      let sp := scalePowLin D320 st.l2 st.h2 a
      (1 ≤ sp.1 && 1 ≤ sp.2 && D320 < st.l1 && D320 < st.l2) && go (n + 1) rem' (cfStateStep n st)
  go 0 45 cfState0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 2048 in
private theorem checkCF45_ok : checkCF45 = true := by decide

private theorem cf_det_step (p1 q1 p2 q2 a : Nat) (b : Bool)
    (hdet : if b then p2 * q1 = p1 * q2 + 1 else p1 * q2 = p2 * q1 + 1) :
    if (!b) then (a * p2 + p1) * q2 = p2 * (a * q2 + q1) + 1
    else p2 * (a * q2 + q1) = (a * p2 + p1) * q2 + 1 := by
  have hL : (a * p2 + p1) * q2 = a * (p2 * q2) + p1 * q2 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hR : p2 * (a * q2 + q1) = a * (p2 * q2) + p2 * q1 := by
    rw [Nat.mul_add, Nat.mul_left_comm p2 a q2]
  rw [hL, hR] at *
  cases b
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hdet ⊢
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
    omega

private def CFInv (k : Nat) (st : CFState) : Prop :=
  ParityPowBounds (k % 2 != 0) st.p1 st.q1 D320 st.l1 st.h1 ∧
  ParityPowBounds (k % 2 == 0) st.p2 st.q2 D320 st.l2 st.h2 ∧
  (if k % 2 == 0 then st.p1 * st.q2 = st.p2 * st.q1 + 1
   else st.p2 * st.q1 = st.p1 * st.q2 + 1) ∧
  D320 < st.l1 ∧ D320 < st.l2

private theorem checkCF45_head_D : ∀ rem n st,
    checkCF45.go n rem st = true → D320 < st.l1 ∧ D320 < st.l2 := by
  intro rem
  cases rem with
  | zero =>
    intro n st h
    simp only [checkCF45.go, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | succ r =>
    intro n st h
    simp only [checkCF45.go, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩

set_option exponentiation.threshold 512 in
private theorem cf_forward_inv :
    ∀ rem n st, st = cfState n →
      checkCF45.go n rem st = true → CFInv n st →
      ∀ j, j ≤ rem → CFInv (n + j) (cfState (n + j)) := by
  intro rem
  induction rem with
  | zero =>
    intro n st hst _ hinv j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [← hst] using hinv
  | succ r ih =>
    intro n st hst hchk hinv j hj
    cases j with
    | zero => simpa [← hst] using hinv
    | succ j' =>
      simp only [checkCF45.go, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hp1, hp2⟩, _hl1⟩, hl2⟩, hnext⟩ := hchk
      have hst_next : cfStateStep n st = cfState (n + 1) := by
        rw [cfState, ← hst]
      have hD_next := checkCF45_head_D r (n + 1) (cfStateStep n st) hnext
      have hinv_next : CFInv (n + 1) (cfStateStep n st) := by
        obtain ⟨hb1, hb2, hdet, _, _⟩ := hinv
        let a := cfDigits12_56.getD n 1
        have hpar_eq1 : ((n + 1) % 2 != 0) = (n % 2 == 0) := by
          rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
          · simp [hm0, Nat.add_mod]
          · simp [hm1, Nat.add_mod]
        have hpar_eq2 : ((n + 1) % 2 == 0) = (n % 2 != 0) := by
          rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
          · simp [hm0, Nat.add_mod]
          · simp [hm1, Nat.add_mod]
        have hnot_par : (!(n % 2 != 0)) = (n % 2 == 0) := by
          cases hpar : (n % 2 == 0) <;> simp_all
        have hb1' : ParityPowBounds ((n + 1) % 2 != 0) (cfStateStep n st).p1 (cfStateStep n st).q1 D320
            (cfStateStep n st).l1 (cfStateStep n st).h1 := by
          rw [hpar_eq1]; exact hb2
        have hb2' : ParityPowBounds ((n + 1) % 2 == 0) (cfStateStep n st).p2 (cfStateStep n st).q2 D320
            (cfStateStep n st).l2 (cfStateStep n st).h2 := by
          rw [hpar_eq2]
          have hprop := cf_propagate_parity (n % 2 != 0) D320 st.p1 st.q1 st.l1 st.h1 st.p2 st.q2 st.l2 st.h2 a
            (one_le_pow_51b 2 320 (by decide)) hp1 hp2 hb1 (by rw [hnot_par]; exact hb2)
          exact hprop
        have hdet' : if (n + 1) % 2 == 0 then
            (cfStateStep n st).p1 * (cfStateStep n st).q2 = (cfStateStep n st).p2 * (cfStateStep n st).q1 + 1
            else (cfStateStep n st).p2 * (cfStateStep n st).q1 = (cfStateStep n st).p1 * (cfStateStep n st).q2 + 1 := by
          dsimp [cfStateStep]
          rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
          · have hdet_t : st.p1 * st.q2 = st.p2 * st.q1 + 1 := by simpa [hm0] using hdet
            have hm1' : (n + 1) % 2 = 1 := by omega
            simp [hm1']
            exact cf_det_step st.p1 st.q1 st.p2 st.q2 a false hdet_t
          · have hdet_t : st.p2 * st.q1 = st.p1 * st.q2 + 1 := by simpa [hm1] using hdet
            have hm0' : (n + 1) % 2 = 0 := by omega
            simp [hm0']
            exact cf_det_step st.p1 st.q1 st.p2 st.q2 a true hdet_t
        exact ⟨hb1', hb2', hdet', hD_next.1, hD_next.2⟩
      have ih' := ih (n + 1) (cfStateStep n st) hst_next hnext hinv_next j' (by omega)
      rwa [show n + 1 + j' = n + (j' + 1) by omega] at ih'

private theorem cfState_inv (k : Nat) (hk : k ≤ 45) : CFInv k (cfState k) := by
  have hD0 := checkCF45_head_D 45 0 cfState0 checkCF45_ok
  have hinv0 : CFInv 0 cfState0 := ⟨c10_320_bounds, c11_320_bounds, by decide, hD0.1, hD0.2⟩
  simpa using cf_forward_inv 45 0 cfState0 rfl checkCF45_ok hinv0 k hk

private theorem cf_unimodular_advance_51b
    (pL qL pU qU a_next D L_lo U_lo U_hi M m A S : Nat)
    (hA : 1 ≤ A) (hpU : 1 ≤ pU) (hD : 1 ≤ D)
    (hL_gt : D < L_lo) (hU_gt : D < U_lo)
    (hdet : pL * qU = pU * qL + 1)
    (hratio : 3 ^ A < 2 ^ S)
    (hlin : 2 ^ S * (M - m) ≤ 3 ^ A * M)
    (hL_lo : 2 ^ qL * L_lo ≤ 3 ^ pL * D)
    (hU_lo : 3 ^ pU * U_lo ≤ 2 ^ qU * D)
    (hU_hi : 2 ^ qU * D ≤ 3 ^ pU * U_hi)
    (hOv : 2 * pU * m < M)
    (hRay : U_lo * m < (U_lo - D) * M)
    (hMult : U_hi ^ a_next * D < D ^ a_next * L_lo) :
    (a_next + 1) * pU + pL ≤ A := by
  have conv_strict : ∀ {B1 B2 p q R_lo : Nat}, 1 ≤ B2 → D < R_lo → B1 ^ p * R_lo ≤ B2 ^ q * D → B1 ^ p < B2 ^ q := by
    intro B1 B2 p q R_lo hB2 hR hconv
    rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
    · exact hlt
    · exfalso
      have hpos : 0 < B2 ^ q := one_le_pow_51b B2 q hB2
      have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
      have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
      omega
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S := by
    rcases Nat.lt_or_ge (pL * S) (qL * A + 1) with hbad | hgood
    · exfalso
      have h1 : 2 ^ (pL * S) ≤ 2 ^ (qL * A) := pow_le_pow_exp_51b (by decide) (by omega)
      have hL_pow : 2 ^ (qL * A) < 3 ^ (pL * A) := by
        rw [Nat.pow_mul, Nat.pow_mul]; exact pow_lt_pow_base_51b hL_strict hA
      have h3S : 3 ^ (pL * A) < 2 ^ (pL * S) := by
        have hpL_pos : 1 ≤ pL := by
          rcases Nat.eq_zero_or_pos pL with rfl | hp
          · have : 1 ≤ 2 ^ qL := one_le_pow_51b 2 qL (by decide); simp at hL_strict
          · exact hp
        rw [Nat.mul_comm pL A, Nat.mul_comm pL S, Nat.pow_mul, Nat.pow_mul]
        exact pow_lt_pow_base_51b hratio hpL_pos
      omega
    · exact hgood
  have hU_hi_gt : D ≤ U_hi := by
    have hlo_hi : U_lo ≤ U_hi := Nat.le_of_mul_le_mul_left (Nat.le_trans hU_lo hU_hi) (one_le_pow_51b 3 pU (by decide))
    omega
  have hm_lt_M : pU * m ≤ M := by
    have : pU * m ≤ 2 * pU * m := by rw [Nat.mul_assoc 2 pU m]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  have hm_lt_strict : m < M := by
    have h1m : m ≤ pU * m := Nat.le_mul_of_pos_left m hpU
    have h2m : pU * m ≤ 2 * pU * m := by rw [Nat.mul_assoc 2 pU m]; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  rcases Nat.lt_or_ge (qU * A) (pU * S) with hOv_case | hNonOv
  · exfalso
    have h2pow_gt : 2 * 3 ^ (pU * A) < 2 ^ (pU * S) := by
      have hU_A := pow_lt_pow_base_51b hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m (pow_le_pow_exp_51b (by decide) hOv_case)
    have hpowM := pow_le_pow_left_51b (e := pU) hlin
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm S pU, ← Nat.pow_mul, Nat.mul_comm A pU] at hpowM
    have hlt_powM : 2 * 3 ^ (pU * A) * (M - m) ^ pU < 2 ^ (pU * S) * (M - m) ^ pU :=
      Nat.mul_lt_mul_of_pos_right h2pow_gt (one_le_pow_51b _ pU (by omega))
    have hcomb := Nat.lt_of_lt_of_le hlt_powM hpowM
    have hbern := gen_bernoulli_sub_51b M m pU hm_lt_M
    have hL_b : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) ≤
        M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
      have hm := Nat.mul_le_mul_left (2 * 3 ^ (pU * A)) hbern
      have hL1 : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) =
          (2 * 3 ^ (pU * A)) * (M ^ pU * (M - pU * m)) := by
        rw [Nat.mul_assoc 2 (M - pU * m), Nat.mul_left_comm (M - pU * m) (3 ^ (pU * A)) (M ^ pU),
            ← Nat.mul_assoc 2 (3 ^ (pU * A)), Nat.mul_comm (M - pU * m) (M ^ pU)]
      have hR1 : (2 * 3 ^ (pU * A)) * (M * (M - m) ^ pU) = M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
        rw [Nat.mul_left_comm (2 * 3 ^ (pU * A)) M ((M - m) ^ pU)]
      rw [← hL1, hR1] at hm
      exact hm
    have hR_b : M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) < M * (3 ^ (pU * A) * M ^ pU) :=
      Nat.mul_lt_mul_of_pos_left hcomb (by omega)
    have htot := Nat.lt_of_le_of_lt hL_b hR_b
    have hpos_AM : 0 < 3 ^ (pU * A) * M ^ pU :=
      Nat.mul_pos (one_le_pow_51b 3 _ (by decide)) (one_le_pow_51b M pU (by omega))
    have hfin := Nat.lt_of_mul_lt_mul_right htot
    have hOv' : 2 * (pU * m) < M := by rwa [← Nat.mul_assoc]
    omega
  · rcases Nat.eq_or_lt_of_le hNonOv with hRay_eq | hInt
    · exfalso
      let u := pL * S - qL * A
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      have hS_eq_t : pU * (pL * S) = pL * (pU * S) := Nat.mul_left_comm _ _ _
      have hA_big : pL * (qU * A) = pU * (qL * A) + A := by
        rw [← Nat.mul_assoc, hdet, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hS_big : qU * (pL * S) = qL * (pU * S) + S := by
        rw [← Nat.mul_assoc, Nat.mul_comm qU pL, hdet, Nat.mul_comm pU qL, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hA_u : A = pU * u := by
        have h1 : pU * u = pU * (pL * S) - pU * (qL * A) := Nat.mul_sub _ _ _
        have h2 : pU * (qL * A) ≤ pU * (pL * S) := Nat.mul_le_mul_left pU (by omega)
        have h3 : pL * (pU * S) = pL * (qU * A) := congrArg (pL * ·) hRay_eq
        have h4 : pU * (pL * S) = pL * (pU * S) := hS_eq_t
        omega
      have hS_u : S = qU * u := by
        have h1 : qU * u = qU * (pL * S) - qU * (qL * A) := Nat.mul_sub _ _ _
        have h2 : qU * (qL * A) ≤ qU * (pL * S) := Nat.mul_le_mul_left qU (by omega)
        have h3 : qU * (qL * A) = qL * (qU * A) := Nat.mul_left_comm _ _ _
        have h4 : qL * (qU * A) = qL * (pU * S) := congrArg (qL * ·) hRay_eq.symm
        omega
      rw [hA_u, hS_u] at hlin
      have hU_u := pow_le_pow_left_51b (e := u) hU_lo
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
      have hm1 : U_lo ^ u * (2 ^ (qU * u) * (M - m)) ≤ U_lo ^ u * (3 ^ (pU * u) * M) :=
        Nat.mul_le_mul_left (U_lo ^ u) hlin
      have hm2 : (3 ^ (pU * u) * U_lo ^ u) * M ≤ (2 ^ (qU * u) * D ^ u) * M :=
        Nat.mul_le_mul_right M hU_u
      have hL1 : U_lo ^ u * (2 ^ (qU * u) * (M - m)) = 2 ^ (qU * u) * (U_lo ^ u * (M - m)) := Nat.mul_left_comm _ _ _
      have hM1 : U_lo ^ u * (3 ^ (pU * u) * M) = (3 ^ (pU * u) * U_lo ^ u) * M := by
        rw [Nat.mul_left_comm (U_lo ^ u), ← Nat.mul_assoc]
      have hR1 : (2 ^ (qU * u) * D ^ u) * M = 2 ^ (qU * u) * (D ^ u * M) := Nat.mul_assoc _ _ _
      rw [hL1, hM1] at hm1
      rw [hR1] at hm2
      have hcancel2 := Nat.le_of_mul_le_mul_left (Nat.le_trans hm1 hm2) (one_le_pow_51b 2 _ (by decide))
      have hu_split : u = (u - 1) + 1 := by omega
      have hpowD : D ^ (u - 1) ≤ U_lo ^ (u - 1) := pow_le_pow_left_51b (by omega)
      have hU_exp : U_lo ^ u = U_lo * U_lo ^ (u - 1) := by
        calc U_lo ^ u = U_lo ^ ((u - 1) + 1) := by rw [← hu_split]
        _ = U_lo ^ (u - 1) * U_lo := Nat.pow_succ U_lo (u - 1)
        _ = U_lo * U_lo ^ (u - 1) := Nat.mul_comm _ _
      have hD_exp : D ^ u = D * D ^ (u - 1) := by
        calc D ^ u = D ^ ((u - 1) + 1) := by rw [← hu_split]
        _ = D ^ (u - 1) * D := Nat.pow_succ D (u - 1)
        _ = D * D ^ (u - 1) := Nat.mul_comm _ _
      rw [hU_exp, hD_exp] at hcancel2
      have hl_sub : (U_lo * (M - m)) * D ^ (u - 1) ≤ (U_lo * U_lo ^ (u - 1)) * (M - m) := by
        calc
          (U_lo * (M - m)) * D ^ (u - 1) = (U_lo * D ^ (u - 1)) * (M - m) := Nat.mul_right_comm _ _ _
          _ ≤ (U_lo * U_lo ^ (u - 1)) * (M - m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowD)
      have hr_sub : (D * D ^ (u - 1)) * M = (D * M) * D ^ (u - 1) := Nat.mul_right_comm D _ M
      rw [hr_sub] at hcancel2
      have hfin_u := Nat.le_of_mul_le_mul_right (Nat.le_trans hl_sub hcancel2) (one_le_pow_51b D (u - 1) hD)
      have hsub1 : (U_lo - D) * M = U_lo * M - D * M := Nat.sub_mul U_lo D M
      have hsub2 : U_lo * (M - m) = U_lo * M - U_lo * m := Nat.mul_sub U_lo M m
      rw [hsub1] at hRay; rw [hsub2] at hfin_u
      omega
    · let u := pL * S - qL * A
      let v := qU * A - pU * S
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      have hv_pos : 1 ≤ v := by dsimp [v]; omega
      have hA_uv : A = pU * u + pL * v := by
        have h1 : pU * u = pU * (pL * S) - pU * (qL * A) := Nat.mul_sub _ _ _
        have h2 : pL * v = pL * (qU * A) - pL * (pU * S) := Nat.mul_sub _ _ _
        have h3 : pU * (qL * A) ≤ pU * (pL * S) := Nat.mul_le_mul_left pU (by omega)
        have h4 : pL * (pU * S) ≤ pL * (qU * A) := Nat.mul_le_mul_left pL (by omega)
        have h5 : pU * (pL * S) = pL * (pU * S) := Nat.mul_left_comm _ _ _
        have h6 : pL * (qU * A) = pU * (qL * A) + A := by
          rw [← Nat.mul_assoc, hdet, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      have hS_uv : S = qU * u + qL * v := by
        have h1 : qU * u = qU * (pL * S) - qU * (qL * A) := Nat.mul_sub _ _ _
        have h2 : qL * v = qL * (qU * A) - qL * (pU * S) := Nat.mul_sub _ _ _
        have h3 : qU * (qL * A) ≤ qU * (pL * S) := Nat.mul_le_mul_left qU (by omega)
        have h4 : qL * (pU * S) ≤ qL * (qU * A) := Nat.mul_le_mul_left qL (by omega)
        have h5 : qU * (qL * A) = qL * (qU * A) := Nat.mul_left_comm _ _ _
        have h6 : qU * (pL * S) = qL * (pU * S) + S := by
          rw [← Nat.mul_assoc, Nat.mul_comm qU pL, hdet, Nat.mul_comm pU qL, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      have huv : a_next * v + 1 ≤ u := by
        rcases Nat.lt_or_ge (a_next * v) u with hgt | hle
        · exact hgt
        · exfalso
          have hL_v := pow_le_pow_left_51b (e := v) hL_lo
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
          have hU_u := pow_le_pow_left_51b (e := u) hU_hi
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
          have hprod := Nat.mul_le_mul hU_u hL_v
          have hL_id : (2 ^ (qU * u) * D ^ u) * (2 ^ (qL * v) * L_lo ^ v) = 2 ^ S * (D ^ u * L_lo ^ v) := by
            rw [Nat.mul_assoc (2 ^ (qU * u)), Nat.mul_left_comm (D ^ u), ← Nat.mul_assoc, ← Nat.pow_add, ← hS_uv]
          have hR_id : (3 ^ (pU * u) * U_hi ^ u) * (3 ^ (pL * v) * D ^ v) = 3 ^ A * (U_hi ^ u * D ^ v) := by
            rw [Nat.mul_assoc (3 ^ (pU * u)), Nat.mul_left_comm (U_hi ^ u), ← Nat.mul_assoc, ← Nat.pow_add, ← hA_uv]
          rw [hL_id, hR_id] at hprod
          have hL_pos : 0 < D ^ u * L_lo ^ v := Nat.mul_pos (one_le_pow_51b D u hD) (one_le_pow_51b L_lo v (by omega))
          have hltA := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hratio hL_pos) hprod
          have hcancelA := Nat.lt_of_mul_lt_mul_left hltA
          have hMult_v := pow_lt_pow_base_51b hMult hv_pos
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
          have hsp : a_next * v = u + (a_next * v - u) := by omega
          have hpow_hi := pow_le_pow_left_51b (e := a_next * v - u) hU_hi_gt
          have hmul_c := Nat.mul_lt_mul_of_pos_right hcancelA (one_le_pow_51b D (a_next * v - u) hD)
          have hL_c : (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) = D ^ (a_next * v) * L_lo ^ v := by
            rw [Nat.mul_right_comm (D ^ u) (L_lo ^ v), ← Nat.pow_add, ← hsp]
          have hR_c : (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) ≤ U_hi ^ (a_next * v) * D ^ v := by
            rw [Nat.mul_right_comm (U_hi ^ u) (D ^ v)]
            calc
              (U_hi ^ u * D ^ (a_next * v - u)) * D ^ v ≤ (U_hi ^ u * U_hi ^ (a_next * v - u)) * D ^ v :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_hi)
              _ = U_hi ^ (a_next * v) * D ^ v := by rw [← Nat.pow_add, ← hsp]
          rw [hL_c] at hmul_c
          exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_of_lt_of_le hmul_c hR_c) hMult_v)
      have hu_ge : a_next + 1 ≤ u := Nat.le_trans (by
        have : a_next ≤ a_next * v := Nat.le_mul_of_pos_right a_next hv_pos
        omega) huv
      have h1 : (a_next + 1) * pU ≤ pU * u := by rw [Nat.mul_comm pU u]; exact Nat.mul_le_mul_right pU hu_ge
      have h2 : pL ≤ pL * v := Nat.le_mul_of_pos_right pL hv_pos
      omega

set_option exponentiation.threshold 512 in
private theorem cfAdvanceAt (n a_next M m A S : Nat)
    (hn_even : n % 2 = 0) (hn_le : n ≤ 45)
    (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S) (hlin : 2 ^ S * (M - m) ≤ 3 ^ A * M)
    (hpU : 1 ≤ (cfState n).p2)
    (hOv : 2 * (cfState n).p2 * m < M)
    (hRay : (cfState n).l2 * m < ((cfState n).l2 - D320) * M)
    (hMult : (cfState n).h2 ^ a_next * D320 < D320 ^ a_next * (cfState n).l1) :
    (a_next + 1) * (cfState n).p2 + (cfState n).p1 ≤ A := by
  have hinv := cfState_inv n hn_le
  have hbeq : (n % 2 == 0) = true := beq_iff_eq.mpr hn_even
  have hbne : (n % 2 != 0) = false := by
    simp [bne, hn_even]
  rcases hinv with ⟨hb1, hb2, hdet, hl1, hl2⟩
  rw [hbne] at hb1
  rw [hbeq] at hb2 hdet
  simp only [↓reduceIte] at hdet
  simp only [ParityPowBounds, numTerm, denTerm] at hb1 hb2
  exact cf_unimodular_advance_51b (cfState n).p1 (cfState n).q1 (cfState n).p2 (cfState n).q2
    a_next D320 (cfState n).l1 (cfState n).l2 (cfState n).h2 M m A S
    hA hpU (one_le_pow_51b 2 320 (by decide)) hl1 hl2 hdet hratio hlin
    (by rw [Nat.mul_comm]; exact hb1.1) (by rw [Nat.mul_comm]; exact hb2.1) (by rw [Nat.mul_comm _ ((cfState n).h2)]; exact hb2.2)
    hOv hRay hMult

/-! ### Part 5: `EffectiveLaurent23` Tele-Contradiction & All 6 Exported Theorems -/

private theorem bitLen_le_of_lt_pow2 (n k : Nat) : n < 2 ^ k → bitLen n ≤ k := by
  induction k generalizing n with
  | zero =>
    intro h
    have : n = 0 := by simp at h; omega
    subst this
    have : bitLen 0 = 0 := by rw [bitLen]; simp
    omega
  | succ k ih =>
    intro h
    rw [bitLen]
    split
    · omega
    · have hhalf : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      have ih' := ih (n / 2) hhalf
      omega

private theorem laurent_30_sq_exp_lt_self (E_cm b0 e0 m_bits : Nat)
    (he0 : 1 ≤ e0) (hb0_lt : b0 ≤ 2 ^ e0)
    (hrhs0 : 30 * (E_cm + e0 + 1) ^ 2 + m_bits + 2 < b0)
    (hrhs1 : 30 * (E_cm + e0 + 2) ^ 2 + m_bits + 2 < 2 ^ e0) :
    ∀ b, b0 ≤ b → 30 * (E_cm + bitLen (b + 1)) ^ 2 + m_bits + 2 < b := by
  have hstep_ratio : ∀ k, e0 ≤ k →
      30 * (E_cm + (k + 1) + 2) ^ 2 + m_bits + 2 < 2 ^ (k + 1) := by
    have aux : ∀ d, 30 * (E_cm + (e0 + d) + 2) ^ 2 + m_bits + 2 < 2 ^ (e0 + d) := by
      intro d
      induction d with
      | zero => simpa using hrhs1
      | succ d ih =>
        let k := e0 + d
        have hk : e0 ≤ k := by omega
        have hk_ge3 : 3 ≤ E_cm + k + 2 := by omega
        have hsq : (E_cm + (k + 1) + 2) ^ 2 ≤ 2 * (E_cm + k + 2) ^ 2 - 1 := by
          let T := E_cm + k + 2
          have hT : 3 ≤ T := hk_ge3
          have h1 : (T + 1) ^ 2 = T * T + 2 * T + 1 := by
            rw [Nat.pow_two, Nat.add_mul, Nat.mul_add T T 1, Nat.one_mul, Nat.mul_one]; omega
          have h2 : 2 * T + 2 ≤ T * T := by
            have h3T : 3 * T ≤ T * T := Nat.mul_le_mul_right T hT
            omega
          rw [show E_cm + (k + 1) + 2 = T + 1 by omega, Nat.pow_two T]
          omega
        have h2mul : 30 * (E_cm + (k + 1) + 2) ^ 2 + m_bits + 2 <
            2 * (30 * (E_cm + k + 2) ^ 2 + m_bits + 2) := by omega
        have hpow : 2 ^ (e0 + (d + 1)) = 2 * 2 ^ (e0 + d) := by
          rw [show e0 + (d + 1) = (e0 + d) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [show E_cm + (e0 + (d + 1)) + 2 = E_cm + (k + 1) + 2 by omega, hpow]
        exact Nat.lt_trans h2mul (Nat.mul_lt_mul_of_pos_left ih (by decide))
    intro k hk
    have h := aux (k + 1 - e0)
    rw [show e0 + (k + 1 - e0) = k + 1 by omega] at h
    exact h
  intro b hb
  rcases Nat.lt_or_ge b (2 ^ e0) with hlt_e0 | hge_e0
  · have hbl : bitLen (b + 1) ≤ e0 + 1 := by
      apply bitLen_le_of_lt_pow2
      have h21 : 2 ^ e0 < 2 ^ (e0 + 1) := by rw [Nat.pow_succ]; have := one_le_pow_51b 2 e0 (by decide); omega
      omega
    have hsq_mono : 30 * (E_cm + bitLen (b + 1)) ^ 2 ≤ 30 * (E_cm + e0 + 1) ^ 2 :=
      Nat.mul_le_mul_left 30 (pow_le_pow_left_51b (by omega))
    omega
  · let e := bitLen b - 1
    have he_pow : 2 ^ e ≤ b := two_pow_bitLen_sub_one_le b (by omega)
    have hb_lt : b < 2 ^ bitLen b := lt_two_pow_bitLen b
    have hbl_ge1 : 1 ≤ bitLen b := by
      rcases Nat.eq_zero_or_pos (bitLen b) with hz | hp
      · rw [hz] at hb_lt; simp at hb_lt; omega
      · exact hp
    have he_eq : bitLen b = e + 1 := by omega
    have hb1_lt : b + 1 < 2 ^ (e + 2) := by
      rw [he_eq] at hb_lt
      have h1 : b + 1 ≤ 2 ^ (e + 1) := hb_lt
      have h2 : 2 ^ (e + 1) < 2 ^ (e + 2) := by
        rw [Nat.pow_succ 2 (e + 1)]; have := one_le_pow_51b 2 (e + 1) (by decide); omega
      omega
    have hbl_b1 : bitLen (b + 1) ≤ e + 2 := bitLen_le_of_lt_pow2 (b + 1) (e + 2) hb1_lt
    rcases Nat.lt_or_ge e e0 with he_lt | he_ge
    · exfalso
      have he_le : e + 1 ≤ e0 := he_lt
      have : 2 ^ (e + 1) ≤ 2 ^ e0 := pow_le_pow_exp_51b (by decide) he_le
      rw [← he_eq] at this
      omega
    · have hk : 30 * (E_cm + (e + 2)) ^ 2 + m_bits + 2 < 2 ^ e := by
        rcases Nat.eq_or_lt_of_le he_ge with rfl | he_gt
        · rw [Nat.add_assoc]; exact hrhs1
        · have h := hstep_ratio (e - 1) (by omega)
          rw [show e - 1 + 1 = e by omega] at h
          exact h
      have hsq_mono : 30 * (E_cm + bitLen (b + 1)) ^ 2 ≤ 30 * (E_cm + (e + 2)) ^ 2 :=
        Nat.mul_le_mul_left 30 (pow_le_pow_left_51b (by omega))
      omega

/-- Unified `EffectiveLaurent23` + `(485/306)` telescoping contradiction for arbitrary `m ≤ 127`. -/
private theorem laurent_tele_contradiction (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x_min m E_cm b0 e0 : Nat)
    (_hne : cs ≠ []) (hm_pos : 1 ≤ m) (hlen : cs.length ≤ m) (hm_127 : m < 128)
    (hx_pos : 1 ≤ x_min) (hv : ValidCircuits cs x_min)
    (hratio : 3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs)
    (hsqueeze : (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (x_min + 1 - cs.length) ≤
        3 ^ totalOddCircuits cs * cs.length)
    (h11801 : 11801 ≤ totalOddCircuits cs)
    (hE_cm : 485 ^ m / (179 * 306 ^ (m - 1)) + 1 < 2 ^ E_cm)
    (he0 : 1 ≤ e0) (hb0_lt : b0 ≤ 2 ^ e0)
    (hm_small : m ≤ 2 ^ 10) (hb0_12 : 12 ≤ b0)
    (hrhs0 : 30 * (E_cm + e0 + 1) ^ 2 + 7 + 2 < b0)
    (hrhs1 : 30 * (E_cm + e0 + 2) ^ 2 + 7 + 2 < 2 ^ e0)
    (hA_clear : (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (b0 + 1) < totalOddCircuits cs) :
    False := by
  let b := bitLen (x_min + 1)
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hb_pos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with hz | hp
    · exfalso; have hlt := lt_two_pow_bitLen (x_min + 1); dsimp [b] at hz; rw [hz] at hlt; simp at hlt
    · exact hp
  have htele := cycle_totalOdd_le_tele485 cs x_min b m hb_pos hm_pos hlen hv (lt_two_pow_bitLen (x_min + 1))
  have hb_ge_b0 : b0 ≤ b := by
    rcases Nat.lt_or_ge b b0 with hlt | hge
    · exfalso
      have hm1 : (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (b + 1) ≤
          (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (b0 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · exact hge
  have hlaur := hlaurent A S h11801 hratio
  have h2b_sub : 2 ^ (b - 1) ≤ x_min + 1 := two_pow_bitLen_sub_one_le (x_min + 1) (by omega)
  have hm_half : m ≤ 2 ^ (b - 2) := Nat.le_trans hm_small (pow_le_pow_exp_51b (by decide) (by omega))
  have hx_sub_ge : 2 ^ (b - 2) ≤ x_min + 1 - cs.length := by
    have hb_eq : b - 1 = (b - 2) + 1 := by omega
    have h2b : 2 ^ (b - 1) = 2 ^ (b - 2) + 2 ^ (b - 2) := by
      rw [hb_eq, Nat.pow_succ]; omega
    omega
  have hdiff_mul_le : (2 ^ S - 3 ^ A) * 2 ^ (b - 2) ≤ 3 ^ A * m := by
    calc
      (2 ^ S - 3 ^ A) * 2 ^ (b - 2) ≤ (2 ^ S - 3 ^ A) * (x_min + 1 - cs.length) :=
          Nat.mul_le_mul_left _ hx_sub_ge
      _ ≤ 3 ^ A * cs.length := hsqueeze
      _ ≤ 3 ^ A * m := Nat.mul_le_mul_left _ hlen
  have hcomb : 3 ^ A * 2 ^ (b - 2) ≤ (3 ^ A * m) * 2 ^ (30 * (bitLen A) ^ 2) := by
    calc
      3 ^ A * 2 ^ (b - 2) ≤ ((2 ^ S - 3 ^ A) * 2 ^ (30 * (bitLen A) ^ 2)) * 2 ^ (b - 2) :=
          Nat.mul_le_mul_right _ hlaur
      _ = ((2 ^ S - 3 ^ A) * 2 ^ (b - 2)) * 2 ^ (30 * (bitLen A) ^ 2) := by
            rw [Nat.mul_right_comm]
      _ ≤ (3 ^ A * m) * 2 ^ (30 * (bitLen A) ^ 2) := Nat.mul_le_mul_right _ hdiff_mul_le
  have hpow_comb : 2 ^ (b - 2) < 2 ^ (7 + 30 * (bitLen A) ^ 2) := by
    have h3pos : 0 < 3 ^ A := one_le_pow_51b 3 A (by decide)
    have hcancel := Nat.le_of_mul_le_mul_left (by
      rw [Nat.mul_assoc] at hcomb; exact hcomb) h3pos
    have hm_lt_pow : m < 2 ^ 7 := by exact Nat.lt_of_lt_of_le hm_127 (by decide)
    have h2_lt : m * 2 ^ (30 * (bitLen A) ^ 2) < 2 ^ 7 * 2 ^ (30 * (bitLen A) ^ 2) :=
      Nat.mul_lt_mul_of_pos_right hm_lt_pow (one_le_pow_51b 2 _ (by decide))
    rw [← Nat.pow_add] at h2_lt
    exact Nat.lt_of_le_of_lt hcancel h2_lt
  have hexp_le : b - 2 < 7 + 30 * (bitLen A) ^ 2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_comb
  have hbit_A : bitLen A ≤ E_cm + bitLen (b + 1) := by
    apply bitLen_le_of_lt_pow2
    have hlt_b1 : (b + 1) < 2 ^ bitLen (b + 1) := lt_two_pow_bitLen (b + 1)
    have hmul_lt : (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (b + 1) < 2 ^ E_cm * 2 ^ bitLen (b + 1) :=
      Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hE_cm (by omega : 0 < b + 1))
        (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hlt_b1 (one_le_pow_51b 2 E_cm (by decide))))
    rw [← Nat.pow_add] at hmul_lt
    exact Nat.lt_of_le_of_lt htele hmul_lt
  have hbad := laurent_30_sq_exp_lt_self E_cm b0 e0 7 he0 hb0_lt hrhs0 hrhs1 b hb_ge_b0
  have hsq_A : 30 * (bitLen A) ^ 2 ≤ 30 * (E_cm + bitLen (b + 1)) ^ 2 :=
    Nat.mul_le_mul_left 30 (pow_le_pow_left_51b hbit_A)
  omega

/-- Helper extracting `x_min + 1 < 2 ^ K` contradiction from `cycle_totalOdd_le_tele485`. -/
private theorem x_min_pow2_floor_51b (cs : List (Nat × Nat)) (x_min m K : Nat)
    (hK : 1 ≤ K) (hm : 1 ≤ m) (hlen : cs.length ≤ m) (hv : ValidCircuits cs x_min)
    (hA_gt : (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (K + 1) < totalOddCircuits cs) :
    2 ^ K ≤ x_min + 1 := by
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ K) with hlt | hge
  · exfalso
    have htele := cycle_totalOdd_le_tele485 cs x_min K m hK hm hlen hv hlt
    omega
  · exact hge

/-! #### Chain Specifications & Kernel-Verified Validity Instances -/

private def pairs80Chain : ChainSpec :=
  [(80, 84, 128), (128, 135, 205), (205, 209, 326), (326, 332, 519)]

private def pairs85Chain : ChainSpec :=
  [(85, 91, 137), (137, 143, 219), (219, 223, 348), (348, 356, 555), (555, 567, 885)]

private def pairs101ChainA : ChainSpec :=
  [(85, 91, 137), (137, 143, 219), (219, 223, 348), (348, 356, 555), (555, 567, 885),
   (885, 897, 1409), (1409, 1421, 2240), (2240, 2252, 3557), (3557, 3569, 5644),
   (5644, 5656, 8952), (8952, 8964, 14195)]

private def pairs101ChainB : ChainSpec :=
  [(88, 95, 142), (142, 148, 227), (227, 236, 364), (364, 370, 581)]

/-- `AllPairs` list for conditional `2^71`, `m ≤ 101` (`[85]` 11-pair + `[88]` 4-pair chains). -/
def pairs101 : List (Nat × Nat) :=
  (pairs101ChainA ++ pairs101ChainB).map (fun t => (t.1, t.2.1))

private def pairs111ChainA : ChainSpec :=
  [(85, 91, 137), (137, 143, 219), (219, 223, 348), (348, 356, 555), (555, 567, 885),
   (885, 897, 1409), (1409, 1421, 2240), (2240, 2252, 3557), (3557, 3569, 5644),
   (5644, 5656, 8952), (8952, 8964, 14195), (14195, 14207, 22505), (22505, 22517, 35676),
   (35676, 35688, 56552), (56552, 56564, 89640), (89640, 89652, 142083), (142083, 142095, 225203),
   (225203, 225215, 356946), (356946, 356958, 565754), (565754, 565766, 896708), (896708, 896720, 1421259)]

private def pairs111ChainB : ChainSpec :=
  [(96, 100, 153), (153, 158, 244), (244, 251, 389), (389, 395, 619), (619, 631, 988),
   (988, 1000, 1572), (1572, 1584, 2498), (2498, 2510, 3966), (3966, 3978, 6293),
   (6293, 6305, 9981), (9981, 9993, 15826), (15826, 15838, 25090), (25090, 25102, 39773),
   (39773, 39785, 63045), (63045, 63057, 99931)]

/-- `AllPairs` list for conditional `2^71`, `m ≤ 111` (`[85]` 21-pair + `[96]` 15-pair chains). -/
def pairs111 : List (Nat × Nat) :=
  (pairs111ChainA ++ pairs111ChainB).map (fun t => (t.1, t.2.1))

private def checkNextKList : ChainSpec → Bool
  | [] => true
  | (kp, sp, knext) :: rest =>
    (1 ≤ kp && 1 ≤ knext &&
      (if sp ≤ 600 then decide (3 ^ sp * (2 ^ kp + 2) < 2 ^ (sp + 2) * 2 ^ knext)
       else decide (179 * sp + 306 * kp < 306 * knext + 306))) &&
    checkNextKList rest

private theorem checkNextKList_sound' :
    ∀ ch, checkNextKList ch = true → ∀ t, t ∈ ch → NextKSpec t.1 t.2.1 t.2.2 := by
  intro ch
  induction ch with
  | nil => intro _ t ht; simp at ht
  | cons hd rest ih =>
    rcases hd with ⟨kp, sp, knext⟩
    intro h t ht
    simp only [checkNextKList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | hmem
    · by_cases hsp : sp ≤ 600
      · simp only [hsp, ↓reduceIte, decide_eq_true_eq] at h
        exact h.1.2
      · simp only [hsp, ↓reduceIte, decide_eq_true_eq] at h
        exact nextK_of_485 kp sp knext h.1.1.1 h.1.2
    · exact ih h.2 t hmem

set_option exponentiation.threshold 2048 in
private theorem pairs80Chain_valid : AllPairsChainValid pairs80Chain := by
  have hnk : checkNextKList pairs80Chain = true := by decide
  intro t ht
  refine ⟨?_, checkNextKList_sound' pairs80Chain hnk t ht⟩
  simp only [pairs80Chain, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact allPairs80
  · exact allPairs128
  · exact allPairs205
  · exact allPairs326

set_option exponentiation.threshold 2048 in
private theorem pairs85Chain_valid : AllPairsChainValid pairs85Chain := by
  have hnk : checkNextKList pairs85Chain = true := by decide
  intro t ht
  refine ⟨?_, checkNextKList_sound' pairs85Chain hnk t ht⟩
  simp only [pairs85Chain, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact allPairs85
  · exact allPairs137
  · exact allPairs219
  · exact allPairs348
  · exact allPairs555

set_option exponentiation.threshold 2048 in
private theorem pairs101ChainA_valid (hpairs : AllPairsListValid pairs101) : AllPairsChainValid pairs101ChainA := by
  have hnk : checkNextKList pairs101ChainA = true := by decide
  intro t ht
  refine ⟨hpairs (t.1, t.2.1) ?_, checkNextKList_sound' pairs101ChainA hnk t ht⟩
  exact List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩

set_option exponentiation.threshold 2048 in
private theorem pairs101ChainB_valid (hpairs : AllPairsListValid pairs101) : AllPairsChainValid pairs101ChainB := by
  have hnk : checkNextKList pairs101ChainB = true := by decide
  intro t ht
  refine ⟨hpairs (t.1, t.2.1) ?_, checkNextKList_sound' pairs101ChainB hnk t ht⟩
  exact List.mem_map.mpr ⟨t, List.mem_append_right _ ht, rfl⟩

set_option exponentiation.threshold 2048 in
private theorem pairs111ChainA_valid (hpairs : AllPairsListValid pairs111) : AllPairsChainValid pairs111ChainA := by
  have hnk : checkNextKList pairs111ChainA = true := by decide
  intro t ht
  refine ⟨hpairs (t.1, t.2.1) ?_, checkNextKList_sound' pairs111ChainA hnk t ht⟩
  exact List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩

set_option exponentiation.threshold 2048 in
private theorem pairs111ChainB_valid (hpairs : AllPairsListValid pairs111) : AllPairsChainValid pairs111ChainB := by
  have hnk : checkNextKList pairs111ChainB = true := by decide
  intro t ht
  refine ⟨hpairs (t.1, t.2.1) ?_, checkNextKList_sound' pairs111ChainB hnk t ht⟩
  exact List.mem_map.mpr ⟨t, List.mem_append_right _ ht, rfl⟩

private def cap80_92 : List Nat := computeEnvCap pairs80Chain 80 91
private def cap85_95 : List Nat := computeEnvCap pairs85Chain 85 94
private def cap85_101 : List Nat := computeEnvCap pairs101ChainA 85 100
private def cap88_101 : List Nat := computeEnvCap pairs101ChainB 88 100
private def cap85_111 : List Nat := computeEnvCap pairs111ChainA 85 110
private def cap96_111 : List Nat := computeEnvCap pairs111ChainB 96 110

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem cap80_92_ok : checkEnvCapStruct pairs80Chain 80 cap80_92 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem cap85_95_ok : checkEnvCapStruct pairs85Chain 85 cap85_95 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem cap85_101_ok : checkEnvCapStruct pairs101ChainA 85 cap85_101 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem cap88_101_ok : checkEnvCapStruct pairs101ChainB 88 cap88_101 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem cap85_111_ok : checkEnvCapStruct pairs111ChainA 85 cap85_111 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem cap96_111_ok : checkEnvCapStruct pairs111ChainB 96 cap96_111 = true := by decide

private def checkCapClear (cap : List Nat) (m_max c_bound k0 A_floor : Nat) : Bool :=
  let rec go (rem : Nat) : Bool :=
    match rem with
    | 0 => true
    | h + 1 =>
      (if h < m_max - c_bound then decide ((m_max - h - 1) * (k0 - 1) + cap.getD h 0 < A_floor)
       else true) && go h
  go m_max

private theorem checkCapClear_sound (cap : List Nat) (m_max c_bound k0 A_floor : Nat) :
    ∀ rem, checkCapClear.go cap m_max c_bound k0 A_floor rem = true →
      ∀ h, h < rem → h < m_max - c_bound →
        (m_max - h - 1) * (k0 - 1) + cap.getD h 0 < A_floor := by
  intro rem
  induction rem with
  | zero => intro _ _ hlt; omega
  | succ r ih =>
    intro h_eq h hh_lt hh_cb
    simp only [checkCapClear.go, Bool.and_eq_true] at h_eq
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hh_lt) with rfl | hlt
    · simp only [hh_cb, ↓reduceIte, decide_eq_true_eq] at h_eq
      exact h_eq.1
    · exact ih h_eq.2 h hlt hh_cb

/-- Bound low-start circuit count `cs.length - countHighK k0 cs x₀ ≤ c_bound` from `checkCapClear`. -/
private theorem envCap_c_lo_bound (ch : ChainSpec) (k0 : Nat) (cap : List Nat)
    (hchk : checkEnvCapStruct ch k0 cap = true)
    (hvalid : AllPairsChainValid ch) (hk0 : 1 ≤ k0)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hlen_cap : cs.length ≤ cap.length) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (m_max c_bound A_floor : Nat) (hm_le : cs.length ≤ m_max) (hA : A_floor ≤ totalOddCircuits cs)
    (hclear : checkCapClear cap m_max c_bound k0 A_floor = true) :
    cs.length - countHighK k0 cs x₀ ≤ c_bound := by
  rcases Nat.lt_or_ge c_bound (cs.length - countHighK k0 cs x₀) with hbad | hok
  · exfalso
    have hlow : countHighK k0 cs x₀ < cs.length := by omega
    have hlt_cb : countHighK k0 cs x₀ < m_max - c_bound := by omega
    have hlt_m : countHighK k0 cs x₀ < m_max := by omega
    have h_env := cycle_odd_sum_le_envCap ch k0 cap hvalid hk0 hchk cs x₀ hne hlen_cap hx₀ hv hcyc hlow
    have h_clr := checkCapClear_sound cap m_max c_bound k0 A_floor m_max hclear (countHighK k0 cs x₀) hlt_m hlt_cb
    have hmono : (cs.length - countHighK k0 cs x₀ - 1) * (k0 - 1) ≤
        (m_max - countHighK k0 cs x₀ - 1) * (k0 - 1) :=
      Nat.mul_le_mul_right (k0 - 1) (by omega)
    omega
  · exact hok

private theorem totalOddCircuits_pos_51b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalOddCircuits cs := by
  cases cs with
  | nil => contradiction
  | cons p rest =>
    rcases p with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    simp only [totalOddCircuits]
    omega

private theorem cfAdvanceAt_tele (n a_next K K_chk m A S : Nat)
    (hn_even : n % 2 = 0) (hn_le : n ≤ 45)
    (hK_le : K_chk ≤ K)
    (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S) (hlin : 2 ^ S * (2 ^ K - m) ≤ 3 ^ A * 2 ^ K)
    (hpU : 1 ≤ (cfState n).p2)
    (hOv : 2 * (cfState n).p2 * m < 2 ^ K_chk)
    (hRay : (cfState n).l2 * m < ((cfState n).l2 - D320) * 2 ^ K_chk)
    (hMult : (cfState n).h2 ^ a_next * D320 < D320 ^ a_next * (cfState n).l1) :
    (a_next + 1) * (cfState n).p2 + (cfState n).p1 ≤ A := by
  have hpow : 2 ^ K_chk ≤ 2 ^ K := pow_le_pow_exp_51b (by decide) hK_le
  exact cfAdvanceAt n a_next (2 ^ K) m A S hn_even hn_le hA hratio hlin hpU
    (Nat.lt_of_lt_of_le hOv hpow)
    (Nat.lt_of_lt_of_le hRay (Nat.mul_le_mul_left _ hpow))
    hMult

private theorem envCap_cfAdvance
    (ch : ChainSpec) (k0 q X₀ m_max c_bound A_prev : Nat) (cap : List Nat)
    (n a_next : Nat)
    (hvalid : AllPairsChainValid ch) (hk0 : 1 ≤ k0) (hchk : checkEnvCapStruct ch k0 cap = true)
    (hlen_cap : m_max ≤ cap.length)
    (hq : 1 ≤ q) (hqM : q ≤ 2 ^ k0) (hMX : 2 ^ k0 ≤ q * X₀)
    (cs' : List (Nat × Nat)) (x_min : Nat)
    (hne' : cs' ≠ []) (hm_le : cs'.length ≤ m_max) (hx_pos : 1 ≤ x_min)
    (hv' : ValidCircuits cs' x_min) (hcyc' : iterShortcut (totalStepsCircuits cs') x_min = x_min)
    (hge' : AllStartsGe X₀ cs' x_min)
    (hA1 : 1 ≤ totalOddCircuits cs')
    (hratio : 3 ^ totalOddCircuits cs' < 2 ^ totalStepsCircuits cs') (hA_prev : A_prev ≤ totalOddCircuits cs')
    (hclear : checkCapClear cap m_max c_bound k0 A_prev = true)
    (hn_even : n % 2 = 0) (hn_le : n ≤ 45) (hpU : 1 ≤ (cfState n).p2)
    (hOv : 2 * (cfState n).p2 * (c_bound * (q - 1) + m_max) < 2 ^ k0)
    (hRay : (cfState n).l2 * (c_bound * (q - 1) + m_max) < ((cfState n).l2 - D320) * 2 ^ k0)
    (hMult : (cfState n).h2 ^ a_next * D320 < D320 ^ a_next * (cfState n).l1) :
    (a_next + 1) * (cfState n).p2 + (cfState n).p1 ≤ totalOddCircuits cs' := by
  have hc_lo := envCap_c_lo_bound ch k0 cap hchk hvalid hk0 cs' x_min hne'
    (Nat.le_trans hm_le hlen_cap) hx_pos hv' hcyc' m_max c_bound A_prev hm_le hA_prev hclear
  have hlin := weighted_two_tier_squeeze k0 q X₀ c_bound m_max cs' x_min hk0 hq hqM hMX
    hne' hx_pos hm_le hc_lo hge' hv' hcyc'
  exact cfAdvanceAt n a_next (2 ^ k0) (c_bound * (q - 1) + m_max)
    (totalOddCircuits cs') (totalStepsCircuits cs') hn_even hn_le hA1 hratio hlin hpU hOv hRay hMult

private theorem tele_cfAdvance (cs' : List (Nat × Nat)) (x_min m K K_chk n a_next A_prev : Nat)
    (hK : 1 ≤ K) (hK_le : K_chk ≤ K) (hm : 1 ≤ m) (hlen : cs'.length ≤ m)
    (hv' : ValidCircuits cs' x_min) (hA1 : 1 ≤ totalOddCircuits cs')
    (hratio : 3 ^ totalOddCircuits cs' < 2 ^ totalStepsCircuits cs')
    (hlin_x : 2 ^ totalStepsCircuits cs' * (x_min + 1 - cs'.length) ≤ 3 ^ totalOddCircuits cs' * (x_min + 1))
    (hA_prev : A_prev ≤ totalOddCircuits cs')
    (htele_chk : (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (K + 1) < A_prev)
    (hn_even : n % 2 = 0) (hn_le : n ≤ 45) (hpU : 1 ≤ (cfState n).p2)
    (hOv : 2 * (cfState n).p2 * m < 2 ^ K_chk)
    (hRay : (cfState n).l2 * m < ((cfState n).l2 - D320) * 2 ^ K_chk)
    (hMult : (cfState n).h2 ^ a_next * D320 < D320 ^ a_next * (cfState n).l1) :
    (a_next + 1) * (cfState n).p2 + (cfState n).p1 ≤ totalOddCircuits cs' := by
  have hx2K := x_min_pow2_floor_51b cs' x_min m K hK hm hlen hv' (Nat.lt_of_lt_of_le htele_chk hA_prev)
  have hlin := linear_squeeze_lift_51b (totalOddCircuits cs') (totalStepsCircuits cs')
    (x_min + 1) (2 ^ K) cs'.length m hlen hx2K hlin_x
  exact cfAdvanceAt_tele n a_next K K_chk m (totalOddCircuits cs') (totalStepsCircuits cs')
    hn_even hn_le hK_le hA1 hratio hlin hpU hOv hRay hMult

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
private theorem sieve_68_stage0 (hfloor : SieveFloor (2 ^ 68))
    (cs' : List (Nat × Nat)) (x_min : Nat)
    (hne' : cs' ≠ []) (hm_le : cs'.length ≤ 111) (hx_pos : 1 ≤ x_min)
    (hv' : ValidCircuits cs' x_min) (hcyc' : iterShortcut (totalStepsCircuits cs') x_min = x_min)
    (hnontriv' : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4))
    (hA1 : 1 ≤ totalOddCircuits cs')
    (hratio : 3 ^ totalOddCircuits cs' < 2 ^ totalStepsCircuits cs')
    (hlin_x : 2 ^ totalStepsCircuits cs' * (x_min + 1 - cs'.length) ≤ 3 ^ totalOddCircuits cs' * (x_min + 1)) :
    397560349370386783 ≤ totalOddCircuits cs' := by
  have hx_ge : 2 ^ 68 + 1 ≤ x_min := (sieveFloor_circuits_allStartsGe (2 ^ 68) hfloor cs' x_min hne' hx_pos hv' hcyc' hnontriv').2
  have hlin0 := linear_squeeze_lift_51b (totalOddCircuits cs') (totalStepsCircuits cs')
    (x_min + 1) (2 ^ 68 + 1) cs'.length 111 hm_le (by omega) hlin_x
  have hstep := cfAdvanceAt 22 2 (2 ^ 68 + 1) 111 (totalOddCircuits cs') (totalStepsCircuits cs')
    (by decide) (by decide) hA1 hratio hlin0 (by decide) (by decide) (by decide) (by decide)
  exact Nat.le_trans (by decide : 397560349370386783 ≤ (2 + 1) * (cfState 22).p2 + (cfState 22).p1) hstep

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
/-- **Conditional Simons–de Weger (`m ≤ 68` under `SieveFloor (2 ^ 68)` + `EffectiveLaurent23`).** -/
theorem sieve2_68_laurent_no_nontrivial_cycles_le_68
    (hfloor : SieveFloor (2 ^ 68)) (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 68) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  rcases Classical.em (x = 1 ∨ x = 2 ∨ x = 4) with htriv | hnontriv
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_pos, hnontriv', hv', hcyc', _, _, hall_ge'⟩ :=
      rotate_circuits_to_min_vertex cs x hne hx hv hcyc hnontriv
    have hcs_le : cs'.length ≤ 68 := by omega
    have hx_ge : 2 ^ 68 + 1 ≤ x_min :=
      (sieveFloor_circuits_allStartsGe (2 ^ 68) hfloor cs' x_min hne' hx_pos hv' hcyc' hnontriv').2
    have hm_le_xmin : cs'.length ≤ x_min := Nat.le_trans hcs_le (Nat.le_trans (by decide : 68 ≤ 2 ^ 68 + 1) hx_ge)
    obtain ⟨hratio, _, hlin_x, hsqueeze⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_pos hm_le_xmin hx_pos hall_ge' hv' hcyc' hnontriv'
    have hA1 := totalOddCircuits_pos_51b cs' x_min hne' hv'
    have hA_35 := sieve_68_stage0 hfloor cs' x_min hne' (by omega) hx_pos hv' hcyc' hnontriv' hA1 hratio hlin_x
    have hA_38 : 27444133206411171953 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 27444133206411171953 ≤ (4 + 1) * (cfState 26).p2 + (cfState 26).p1)
      (tele_cfAdvance cs' x_min 68 5822 120 26 4 397560349370386783 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact laurent_tele_contradiction hlaurent cs' x_min 68 46 128000 17 hne' (by decide) hcs_le (by decide)
      hx_pos hv' hratio hsqueeze (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
/-- **Conditional Hercher (`m ≤ 92` under `SieveFloor (2 ^ 68)` + `EffectiveLaurent23`).** -/
theorem sieve2_68_laurent_no_nontrivial_cycles_le_92
    (hfloor : SieveFloor (2 ^ 68)) (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 92) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  rcases Classical.em (x = 1 ∨ x = 2 ∨ x = 4) with htriv | hnontriv
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_pos, hnontriv', hv', hcyc', _, _, hall_ge'⟩ :=
      rotate_circuits_to_min_vertex cs x hne hx hv hcyc hnontriv
    have hcs_le : cs'.length ≤ 92 := by omega
    obtain ⟨hge68, hx_ge⟩ := sieveFloor_circuits_allStartsGe (2 ^ 68) hfloor cs' x_min hne' hx_pos hv' hcyc' hnontriv'
    have hm_le_xmin : cs'.length ≤ x_min := Nat.le_trans hcs_le (Nat.le_trans (by decide : 92 ≤ 2 ^ 68 + 1) hx_ge)
    obtain ⟨hratio, _, hlin_x, hsqueeze⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_pos hm_le_xmin hx_pos hall_ge' hv' hcyc' hnontriv'
    have hA1 := totalOddCircuits_pos_51b cs' x_min hne' hv'
    have hA_35 := sieve_68_stage0 hfloor cs' x_min hne' (by omega) hx_pos hv' hcyc' hnontriv' hA1 hratio hlin_x
    have hq : 1 ≤ 4096 := by decide
    have hqM : 4096 ≤ 2 ^ 80 := by decide
    have hMX : 2 ^ 80 ≤ 4096 * (2 ^ 68 + 1) := by decide
    have hcap_len : 92 ≤ cap80_92.length := by decide
    have hA_24 : 4640282259296926456 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 4640282259296926456 ≤ (10 + 1) * (cfState 24).p2 + (cfState 24).p1)
      (envCap_cfAdvance pairs80Chain 80 4096 (2 ^ 68 + 1) 92 11 397560349370386783 cap80_92 24 10
        pairs80Chain_valid (by decide) cap80_92_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge68 hA1 hratio hA_35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_26 : 27444133206411171953 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 27444133206411171953 ≤ (4 + 1) * (cfState 26).p2 + (cfState 26).p1)
      (envCap_cfAdvance pairs80Chain 80 4096 (2 ^ 68 + 1) 92 6 4640282259296926456 cap80_92 26 4
        pairs80Chain_valid (by decide) cap80_92_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge68 hA1 hratio hA_24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_28 : 77692117359936589403 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 77692117359936589403 ≤ (1 + 1) * (cfState 28).p2 + (cfState 28).p1)
      (envCap_cfAdvance pairs80Chain 80 4096 (2 ^ 68 + 1) 92 2 27444133206411171953 cap80_92 28 1
        pairs80Chain_valid (by decide) cap80_92_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge68 hA1 hratio hA_26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_30 : 205632218873398596256 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 205632218873398596256 ≤ (1 + 1) * (cfState 30).p2 + (cfState 30).p1)
      (envCap_cfAdvance pairs80Chain 80 4096 (2 ^ 68 + 1) 92 0 77692117359936589403 cap80_92 30 1
        pairs80Chain_valid (by decide) cap80_92_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge68 hA1 hratio hA_28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_32 : 7941964418702608664581 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 7941964418702608664581 ≤ (37 + 1) * (cfState 32).p2 + (cfState 32).p1)
      (envCap_cfAdvance pairs80Chain 80 4096 (2 ^ 68 + 1) 92 0 205632218873398596256 cap80_92 32 37
        pairs80Chain_valid (by decide) cap80_92_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge68 hA1 hratio hA_30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_34 : 1752190149218482586763461 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 1752190149218482586763461 ≤ (55 + 1) * (cfState 34).p2 + (cfState 34).p1)
      (tele_cfAdvance cs' x_min 92 1840 120 34 55 7941964418702608664581 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact laurent_tele_contradiction hlaurent cs' x_min 92 62 200000 18 hne' (by decide) hcs_le (by decide)
      hx_pos hv' hratio hsqueeze (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega)

/-- **Conditional Hercher (`m ≤ 91` under `SieveFloor (2 ^ 68)` + `EffectiveLaurent23`).** -/
theorem sieve2_68_laurent_no_nontrivial_cycles_le_91
    (hfloor : SieveFloor (2 ^ 68)) (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 91) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    x = 1 ∨ x = 2 ∨ x = 4 :=
  sieve2_68_laurent_no_nontrivial_cycles_le_92 hfloor hlaurent cs x hne
    (Nat.le_trans hlen (by decide : 91 ≤ 92)) hx hv hcyc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
/-- **Conditional Barina–Hercher (`m ≤ 95` under `SieveFloor (2 ^ 71)` + `EffectiveLaurent23`).** -/
theorem sieve2_71_laurent_no_nontrivial_cycles_le_95
    (hfloor : SieveFloor (2 ^ 71)) (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 95) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  rcases Classical.em (x = 1 ∨ x = 2 ∨ x = 4) with htriv | hnontriv
  · exact htriv
  · exfalso
    have hfloor68 : SieveFloor (2 ^ 68) := fun n hn1 hle => hfloor n hn1 (Nat.le_trans hle (by decide))
    obtain ⟨x_min, cs', hne', hlen', hx_pos, hnontriv', hv', hcyc', _, _, hall_ge'⟩ :=
      rotate_circuits_to_min_vertex cs x hne hx hv hcyc hnontriv
    have hcs_le : cs'.length ≤ 95 := by omega
    obtain ⟨hge71, hx_ge71⟩ := sieveFloor_circuits_allStartsGe (2 ^ 71) hfloor cs' x_min hne' hx_pos hv' hcyc' hnontriv'
    have hm_le_xmin : cs'.length ≤ x_min := Nat.le_trans hcs_le (Nat.le_trans (by decide : 95 ≤ 2 ^ 71 + 1) hx_ge71)
    obtain ⟨hratio, _, hlin_x, hsqueeze⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_pos hm_le_xmin hx_pos hall_ge' hv' hcyc' hnontriv'
    have hA1 := totalOddCircuits_pos_51b cs' x_min hne' hv'
    have hA_35 := sieve_68_stage0 hfloor68 cs' x_min hne' (by omega) hx_pos hv' hcyc' hnontriv' hA1 hratio hlin_x
    have hq : 1 ≤ 16384 := by decide
    have hqM : 16384 ≤ 2 ^ 85 := by decide
    have hMX : 2 ^ 85 ≤ 16384 * (2 ^ 71 + 1) := by decide
    have hcap_len : 95 ≤ cap85_95.length := by decide
    have hA_24 : 4640282259296926456 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 4640282259296926456 ≤ (10 + 1) * (cfState 24).p2 + (cfState 24).p1)
      (envCap_cfAdvance pairs85Chain 85 16384 (2 ^ 71 + 1) 95 13 397560349370386783 cap85_95 24 10
        pairs85Chain_valid (by decide) cap85_95_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_26 : 27444133206411171953 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 27444133206411171953 ≤ (4 + 1) * (cfState 26).p2 + (cfState 26).p1)
      (envCap_cfAdvance pairs85Chain 85 16384 (2 ^ 71 + 1) 95 8 4640282259296926456 cap85_95 26 4
        pairs85Chain_valid (by decide) cap85_95_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_28 : 77692117359936589403 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 77692117359936589403 ≤ (1 + 1) * (cfState 28).p2 + (cfState 28).p1)
      (envCap_cfAdvance pairs85Chain 85 16384 (2 ^ 71 + 1) 95 4 27444133206411171953 cap85_95 28 1
        pairs85Chain_valid (by decide) cap85_95_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_30 : 205632218873398596256 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 205632218873398596256 ≤ (1 + 1) * (cfState 30).p2 + (cfState 30).p1)
      (envCap_cfAdvance pairs85Chain 85 16384 (2 ^ 71 + 1) 95 2 77692117359936589403 cap85_95 30 1
        pairs85Chain_valid (by decide) cap85_95_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_32 : 7941964418702608664581 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 7941964418702608664581 ≤ (37 + 1) * (cfState 32).p2 + (cfState 32).p1)
      (envCap_cfAdvance pairs85Chain 85 16384 (2 ^ 71 + 1) 95 0 205632218873398596256 cap85_95 32 37
        pairs85Chain_valid (by decide) cap85_95_ok hcap_len hq hqM hMX cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_34 : 1752190149218482586763461 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 1752190149218482586763461 ≤ (55 + 1) * (cfState 34).p2 + (cfState 34).p1)
      (tele_cfAdvance cs' x_min 95 461 120 34 55 7941964418702608664581 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_36 : 5225419486637257521420827 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 5225419486637257521420827 ≤ (1 + 1) * (cfState 36).p2 + (cfState 36).p1)
      (tele_cfAdvance cs' x_min 95 102041 120 36 1 1752190149218482586763461 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact laurent_tele_contradiction hlaurent cs' x_min 95 64 210000 18 hne' (by decide) hcs_le (by decide)
      hx_pos hv' hratio hsqueeze (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
/-- **Conditional Two-Tier `AllPairs` Hercher (`m ≤ 101` under `SieveFloor (2 ^ 71)` + `EffectiveLaurent23`).** -/
theorem sieve2_71_allPairs101_laurent_no_nontrivial_cycles_le_101
    (hfloor : SieveFloor (2 ^ 71)) (hlaurent : EffectiveLaurent23)
    (hpairs : AllPairsListValid pairs101)
    (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 101) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  rcases Classical.em (x = 1 ∨ x = 2 ∨ x = 4) with htriv | hnontriv
  · exact htriv
  · exfalso
    have hfloor68 : SieveFloor (2 ^ 68) := fun n hn1 hle => hfloor n hn1 (Nat.le_trans hle (by decide))
    obtain ⟨x_min, cs', hne', hlen', hx_pos, hnontriv', hv', hcyc', _, _, hall_ge'⟩ :=
      rotate_circuits_to_min_vertex cs x hne hx hv hcyc hnontriv
    have hcs_le : cs'.length ≤ 101 := by omega
    obtain ⟨hge71, hx_ge71⟩ := sieveFloor_circuits_allStartsGe (2 ^ 71) hfloor cs' x_min hne' hx_pos hv' hcyc' hnontriv'
    have hm_le_xmin : cs'.length ≤ x_min := Nat.le_trans hcs_le (Nat.le_trans (by decide : 101 ≤ 2 ^ 71 + 1) hx_ge71)
    obtain ⟨hratio, _, hlin_x, hsqueeze⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_pos hm_le_xmin hx_pos hall_ge' hv' hcyc' hnontriv'
    have hA1 := totalOddCircuits_pos_51b cs' x_min hne' hv'
    have hA_35 := sieve_68_stage0 hfloor68 cs' x_min hne' (by omega) hx_pos hv' hcyc' hnontriv' hA1 hratio hlin_x
    have hvA := pairs101ChainA_valid hpairs
    have hvB := pairs101ChainB_valid hpairs
    have hqA : 1 ≤ 16384 := by decide
    have hqMA : 16384 ≤ 2 ^ 85 := by decide
    have hMXA : 2 ^ 85 ≤ 16384 * (2 ^ 71 + 1) := by decide
    have hcap_lenA : 101 ≤ cap85_101.length := by decide
    have hA_24 : 4640282259296926456 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 4640282259296926456 ≤ (10 + 1) * (cfState 24).p2 + (cfState 24).p1)
      (envCap_cfAdvance pairs101ChainA 85 16384 (2 ^ 71 + 1) 101 13 397560349370386783 cap85_101 24 10
        hvA (by decide) cap85_101_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_26 : 27444133206411171953 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 27444133206411171953 ≤ (4 + 1) * (cfState 26).p2 + (cfState 26).p1)
      (envCap_cfAdvance pairs101ChainA 85 16384 (2 ^ 71 + 1) 101 8 4640282259296926456 cap85_101 26 4
        hvA (by decide) cap85_101_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_28 : 77692117359936589403 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 77692117359936589403 ≤ (1 + 1) * (cfState 28).p2 + (cfState 28).p1)
      (envCap_cfAdvance pairs101ChainA 85 16384 (2 ^ 71 + 1) 101 4 27444133206411171953 cap85_101 28 1
        hvA (by decide) cap85_101_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_30 : 205632218873398596256 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 205632218873398596256 ≤ (1 + 1) * (cfState 30).p2 + (cfState 30).p1)
      (envCap_cfAdvance pairs101ChainA 85 16384 (2 ^ 71 + 1) 101 2 77692117359936589403 cap85_101 30 1
        hvA (by decide) cap85_101_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_32 : 7941964418702608664581 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 7941964418702608664581 ≤ (37 + 1) * (cfState 32).p2 + (cfState 32).p1)
      (envCap_cfAdvance pairs101ChainA 85 16384 (2 ^ 71 + 1) 101 0 205632218873398596256 cap85_101 32 37
        hvA (by decide) cap85_101_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_34 : 1752190149218482586763461 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 1752190149218482586763461 ≤ (55 + 1) * (cfState 34).p2 + (cfState 34).p1)
      (envCap_cfAdvance pairs101ChainB 88 131072 (2 ^ 71 + 1) 101 0 7941964418702608664581 cap88_101 34 55
        hvB (by decide) cap88_101_ok (by decide) (by decide) (by decide) (by decide) cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_36 : 5225419486637257521420827 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 5225419486637257521420827 ≤ (1 + 1) * (cfState 36).p2 + (cfState 36).p1)
      (tele_cfAdvance cs' x_min 101 6435 120 36 1 1752190149218482586763461 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_38 : 347354084702895683704606156 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 347354084702895683704606156 ≤ (1 + 1) * (cfState 38).p2 + (cfState 38).p1)
      (tele_cfAdvance cs' x_min 101 19194 120 38 1 5225419486637257521420827 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact laurent_tele_contradiction hlaurent cs' x_min 101 68 228000 18 hne' (by decide) hcs_le (by decide)
      hx_pos hv' hratio hsqueeze (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
/-- **Conditional Two-Tier `AllPairs` Hercher (`m ≤ 111` under `SieveFloor (2 ^ 71)` + `EffectiveLaurent23`).** -/
theorem sieve2_71_allPairs111_laurent_no_nontrivial_cycles_le_111
    (hfloor : SieveFloor (2 ^ 71)) (hlaurent : EffectiveLaurent23)
    (hpairs : AllPairsListValid pairs111)
    (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 111) (hx : 1 ≤ x)
    (hv : ValidCircuits cs x) (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  rcases Classical.em (x = 1 ∨ x = 2 ∨ x = 4) with htriv | hnontriv
  · exact htriv
  · exfalso
    have hfloor68 : SieveFloor (2 ^ 68) := fun n hn1 hle => hfloor n hn1 (Nat.le_trans hle (by decide))
    obtain ⟨x_min, cs', hne', hlen', hx_pos, hnontriv', hv', hcyc', _, _, hall_ge'⟩ :=
      rotate_circuits_to_min_vertex cs x hne hx hv hcyc hnontriv
    have hcs_le : cs'.length ≤ 111 := by omega
    obtain ⟨hge71, hx_ge71⟩ := sieveFloor_circuits_allStartsGe (2 ^ 71) hfloor cs' x_min hne' hx_pos hv' hcyc' hnontriv'
    have hm_le_xmin : cs'.length ≤ x_min := Nat.le_trans hcs_le (Nat.le_trans (by decide : 111 ≤ 2 ^ 71 + 1) hx_ge71)
    obtain ⟨hratio, _, hlin_x, hsqueeze⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_pos hm_le_xmin hx_pos hall_ge' hv' hcyc' hnontriv'
    have hA1 := totalOddCircuits_pos_51b cs' x_min hne' hv'
    have hA_35 := sieve_68_stage0 hfloor68 cs' x_min hne' (by omega) hx_pos hv' hcyc' hnontriv' hA1 hratio hlin_x
    have hvA := pairs111ChainA_valid hpairs
    have hvB := pairs111ChainB_valid hpairs
    have hqA : 1 ≤ 16384 := by decide
    have hqMA : 16384 ≤ 2 ^ 85 := by decide
    have hMXA : 2 ^ 85 ≤ 16384 * (2 ^ 71 + 1) := by decide
    have hcap_lenA : 111 ≤ cap85_111.length := by decide
    have hA_24 : 4640282259296926456 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 4640282259296926456 ≤ (10 + 1) * (cfState 24).p2 + (cfState 24).p1)
      (envCap_cfAdvance pairs111ChainA 85 16384 (2 ^ 71 + 1) 111 13 397560349370386783 cap85_111 24 10
        hvA (by decide) cap85_111_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_26 : 27444133206411171953 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 27444133206411171953 ≤ (4 + 1) * (cfState 26).p2 + (cfState 26).p1)
      (envCap_cfAdvance pairs111ChainA 85 16384 (2 ^ 71 + 1) 111 8 4640282259296926456 cap85_111 26 4
        hvA (by decide) cap85_111_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_28 : 77692117359936589403 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 77692117359936589403 ≤ (1 + 1) * (cfState 28).p2 + (cfState 28).p1)
      (envCap_cfAdvance pairs111ChainA 85 16384 (2 ^ 71 + 1) 111 4 27444133206411171953 cap85_111 28 1
        hvA (by decide) cap85_111_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_30 : 205632218873398596256 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 205632218873398596256 ≤ (1 + 1) * (cfState 30).p2 + (cfState 30).p1)
      (envCap_cfAdvance pairs111ChainA 85 16384 (2 ^ 71 + 1) 111 2 77692117359936589403 cap85_111 30 1
        hvA (by decide) cap85_111_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_32 : 7941964418702608664581 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 7941964418702608664581 ≤ (37 + 1) * (cfState 32).p2 + (cfState 32).p1)
      (envCap_cfAdvance pairs111ChainA 85 16384 (2 ^ 71 + 1) 111 0 205632218873398596256 cap85_111 32 37
        hvA (by decide) cap85_111_ok hcap_lenA hqA hqMA hMXA cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hqB : 1 ≤ 33554432 := by decide
    have hqMB : 33554432 ≤ 2 ^ 96 := by decide
    have hMXB : 2 ^ 96 ≤ 33554432 * (2 ^ 71 + 1) := by decide
    have hcap_lenB : 111 ≤ cap96_111.length := by decide
    have hA_34 : 1752190149218482586763461 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 1752190149218482586763461 ≤ (55 + 1) * (cfState 34).p2 + (cfState 34).p1)
      (envCap_cfAdvance pairs111ChainB 96 33554432 (2 ^ 71 + 1) 111 0 7941964418702608664581 cap96_111 34 55
        hvB (by decide) cap96_111_ok hcap_lenB hqB hqMB hMXB cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_36 : 5225419486637257521420827 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 5225419486637257521420827 ≤ (1 + 1) * (cfState 36).p2 + (cfState 36).p1)
      (envCap_cfAdvance pairs111ChainB 96 33554432 (2 ^ 71 + 1) 111 0 1752190149218482586763461 cap96_111 36 1
        hvB (by decide) cap96_111_ok hcap_lenB hqB hqMB hMXB cs' x_min hne' hcs_le hx_pos hv' hcyc'
        hge71 hA1 hratio hA_34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_38 : 347354084702895683704606156 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 347354084702895683704606156 ≤ (1 + 1) * (cfState 38).p2 + (cfState 38).p1)
      (tele_cfAdvance cs' x_min 111 190 120 38 1 5225419486637257521420827 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_40 : 870121826425948596728844073 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 870121826425948596728844073 ≤ (1 + 1) * (cfState 40).p2 + (cfState 40).p1)
      (tele_cfAdvance cs' x_min 111 12753 120 40 1 347354084702895683704606156 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_42 : 5399617844913267584627353565 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 5399617844913267584627353565 ≤ (1 + 1) * (cfState 42).p2 + (cfState 42).p1)
      (tele_cfAdvance cs' x_min 111 31947 120 42 1 870121826425948596728844073 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hA_44 : 25605199656417336413383685835 ≤ totalOddCircuits cs' := Nat.le_trans
      (by decide : 25605199656417336413383685835 ≤ (1 + 1) * (cfState 44).p2 + (cfState 44).p1)
      (tele_cfAdvance cs' x_min 111 198261 130 44 1 5399617844913267584627353565 (by decide) (by decide) (by decide) hcs_le
        hv' hA1 hratio hlin_x hA_42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact laurent_tele_contradiction hlaurent cs' x_min 111 75 275000 19 hne' (by decide) hcs_le (by decide)
      hx_pos hv' hratio hsqueeze (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega)

end CollatzLean



