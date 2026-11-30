import CollatzLean.ExcursionCascade26

namespace CollatzLean

/-!
# Phase 51A: `2`-Adic Hensel Two-Rise Bounds (`AllPairs`) & Chained Excursion Step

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

/-- Two-rise local bound `AllPairs K S_max`: for any two consecutive valid circuits `(a₁, b₁)` at
    `x ≥ 1` and `(a₂, b₂)` at `x' = iterShortcut (a₁ + b₁) x` with `x + 1 < 2 ^ K`, we have
    `a₁ + a₂ ≤ S_max`. Note no upper bound on `x'` is required. -/
def AllPairs (K S_max : Nat) : Prop :=
  ∀ a₁ b₁ a₂ b₂ x : Nat,
    1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ a₂ → 1 ≤ b₂ → 1 ≤ x →
    x + 1 < 2 ^ K →
    AllOddSteps a₁ x →
    AllEvenSteps b₁ (iterShortcut a₁ x) →
    AllOddSteps a₂ (iterShortcut (a₁ + b₁) x) →
    AllEvenSteps b₂ (iterShortcut a₂ (iterShortcut (a₁ + b₁) x)) →
    a₁ + a₂ ≤ S_max

/-- Parametric validity of a list of `(K, S_max)` pairs. -/
def AllPairsListValid (pairs : List (Nat × Nat)) : Prop :=
  ∀ p, p ∈ pairs → AllPairs p.1 p.2

private theorem pow_le_pow_left_51a {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_51a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem one_lt_two_pow_51a {m : Nat} (hm : 1 ≤ m) : 1 < 2 ^ m :=
  Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (pow_le_pow_exp_51a (by decide) hm)

/-- Pure-`Nat` two-circuit exponent transition under `AllPairs K₀ S_max`:
    if `x + 1 < 2 ^ K₀`, `a₁ + a₂ ≤ S_max`, and `3 ^ S_max * (2 ^ K₀ + 2) < 2 ^ (S_max + 2) * 2 ^ K₁`,
    then after two circuits `iterShortcut (a₁ + b₁ + (a₂ + b₂)) x + 1 < 2 ^ K₁`. -/
theorem two_circuit_allPairs_exp_step (K₀ K₁ S_max a₁ b₁ a₂ b₂ x : Nat)
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (_ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂)
    (hx : x + 1 < 2 ^ K₀) (hsum : a₁ + a₂ ≤ S_max)
    (hodd₁ : AllOddSteps a₁ x) (heven₁ : AllEvenSteps b₁ (iterShortcut a₁ x))
    (hodd₂ : AllOddSteps a₂ (iterShortcut (a₁ + b₁) x))
    (heven₂ : AllEvenSteps b₂ (iterShortcut a₂ (iterShortcut (a₁ + b₁) x)))
    (hK : 3 ^ S_max * (2 ^ K₀ + 2) < 2 ^ (S_max + 2) * 2 ^ K₁) :
    iterShortcut (a₁ + b₁ + (a₂ + b₂)) x + 1 < 2 ^ K₁ := by
  let x₁ := iterShortcut (a₁ + b₁) x
  let x₂ := iterShortcut (a₂ + b₂) x₁
  have hx₂_eq : iterShortcut (a₁ + b₁ + (a₂ + b₂)) x = x₂ := iterShortcut_add (a₁ + b₁) (a₂ + b₂) x
  rw [hx₂_eq]
  have hstep1 : 2 ^ (a₁ + 1) * (x₁ + 1) ≤ 3 ^ a₁ * (x + 1) + 2 ^ a₁ := by
    have hrise := steiner_rising_chain a₁ x hodd₁
    have hfall := steiner_falling_chain b₁ (iterShortcut a₁ x) heven₁
    rw [← iterShortcut_add] at hfall
    have h2b : 2 ≤ 2 ^ b₁ := by
      have h21 : 2 ^ 1 ≤ 2 ^ b₁ := pow_le_pow_exp_51a (by decide) hb₁
      simpa using h21
    have h2x : 2 * x₁ ≤ iterShortcut a₁ x :=
      Nat.le_trans (Nat.mul_le_mul_right x₁ h2b) (Nat.le_of_eq hfall)
    calc
      2 ^ (a₁ + 1) * (x₁ + 1)
          = 2 ^ a₁ * (2 * x₁ + 2) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ a₁ * (iterShortcut a₁ x + 2) := Nat.mul_le_mul_left (2 ^ a₁) (by omega)
      _ = 2 ^ a₁ * (iterShortcut a₁ x + 1) + 2 ^ a₁ := by
            rw [show iterShortcut a₁ x + 2 = (iterShortcut a₁ x + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
      _ = 3 ^ a₁ * (x + 1) + 2 ^ a₁ := by rw [hrise]
  have hstep2 : 2 ^ (a₂ + 1) * (x₂ + 1) ≤ 3 ^ a₂ * (x₁ + 1) + 2 ^ a₂ := by
    have hrise := steiner_rising_chain a₂ x₁ hodd₂
    have hfall := steiner_falling_chain b₂ (iterShortcut a₂ x₁) heven₂
    rw [← iterShortcut_add] at hfall
    have h2b : 2 ≤ 2 ^ b₂ := by
      have h21 : 2 ^ 1 ≤ 2 ^ b₂ := pow_le_pow_exp_51a (by decide) hb₂
      simpa using h21
    have h2x : 2 * x₂ ≤ iterShortcut a₂ x₁ :=
      Nat.le_trans (Nat.mul_le_mul_right x₂ h2b) (Nat.le_of_eq hfall)
    calc
      2 ^ (a₂ + 1) * (x₂ + 1)
          = 2 ^ a₂ * (2 * x₂ + 2) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ a₂ * (iterShortcut a₂ x₁ + 2) := Nat.mul_le_mul_left (2 ^ a₂) (by omega)
      _ = 2 ^ a₂ * (iterShortcut a₂ x₁ + 1) + 2 ^ a₂ := by
            rw [show iterShortcut a₂ x₁ + 2 = (iterShortcut a₂ x₁ + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
      _ = 3 ^ a₂ * (x₁ + 1) + 2 ^ a₂ := by rw [hrise]
  have h2a₁_le : 2 ^ a₁ ≤ x + 1 := (one_circuit_sharp_485_306 a₁ b₁ x ha₁ hb₁ hodd₁ heven₁).1
  have h2a₁_le_pow3 : 2 ^ a₁ ≤ 3 ^ a₁ := pow_le_pow_left_51a (by decide : 2 ≤ 3)
  have h1_rhs : 3 ^ a₁ * (x + 1) + 2 ^ a₁ ≤ 3 ^ a₁ * 2 ^ K₀ := by
    have hx_le : x + 1 ≤ 2 ^ K₀ - 1 := by omega
    have h2k_pos : 1 ≤ 2 ^ K₀ := one_le_pow_pos 2 K₀ (by decide)
    calc
      3 ^ a₁ * (x + 1) + 2 ^ a₁
          ≤ 3 ^ a₁ * (2 ^ K₀ - 1) + 3 ^ a₁ := Nat.add_le_add (Nat.mul_le_mul_left _ hx_le) h2a₁_le_pow3
      _ = 3 ^ a₁ * ((2 ^ K₀ - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 3 ^ a₁ * 2 ^ K₀ := by rw [Nat.sub_add_cancel h2k_pos]
  have hstep1' : 2 ^ (a₁ + 1) * (x₁ + 1) ≤ 3 ^ a₁ * 2 ^ K₀ := Nat.le_trans hstep1 h1_rhs
  have hcomb1 : 2 ^ (a₁ + 1) * (2 ^ (a₂ + 1) * (x₂ + 1)) ≤
      2 ^ (a₁ + 1) * (3 ^ a₂ * (x₁ + 1) + 2 ^ a₂) := Nat.mul_le_mul_left _ hstep2
  have hL : 2 ^ (a₁ + 1) * (2 ^ (a₂ + 1) * (x₂ + 1)) = 2 ^ (a₁ + a₂ + 2) * (x₂ + 1) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
    have hex : (a₁ + 1) + (a₂ + 1) = a₁ + a₂ + 2 := by omega
    rw [hex]
  have h2a₁2 : 2 ^ (a₁ + 1) * 2 ^ a₂ = 2 ^ (a₁ + a₂ + 1) := by
    rw [← Nat.pow_add, show (a₁ + 1) + a₂ = a₁ + a₂ + 1 by omega]
  have h_pow_bound : 2 ^ (a₁ + a₂ + 1) ≤ 2 * 3 ^ (a₁ + a₂) := by
    have h23 : 2 ^ (a₁ + a₂) ≤ 3 ^ (a₁ + a₂) := pow_le_pow_left_51a (by decide : 2 ≤ 3)
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ (a₁ + a₂)) 2]
    exact Nat.mul_le_mul_left 2 h23
  have hR_bound : 2 ^ (a₁ + 1) * (3 ^ a₂ * (x₁ + 1) + 2 ^ a₂) ≤
      3 ^ (a₁ + a₂) * (2 ^ K₀ + 2) := by
    calc
      2 ^ (a₁ + 1) * (3 ^ a₂ * (x₁ + 1) + 2 ^ a₂)
          = 3 ^ a₂ * (2 ^ (a₁ + 1) * (x₁ + 1)) + 2 ^ (a₁ + 1) * 2 ^ a₂ := by
              rw [Nat.mul_add, Nat.mul_left_comm (2 ^ (a₁ + 1)) (3 ^ a₂)]
      _ ≤ 3 ^ a₂ * (3 ^ a₁ * 2 ^ K₀) + 2 * 3 ^ (a₁ + a₂) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hstep1') (by rw [h2a₁2]; exact h_pow_bound)
      _ = 3 ^ (a₁ + a₂) * 2 ^ K₀ + 3 ^ (a₁ + a₂) * 2 := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm a₂ a₁, Nat.mul_comm 2 (3 ^ (a₁ + a₂))]
      _ = 3 ^ (a₁ + a₂) * (2 ^ K₀ + 2) := (Nat.mul_add _ _ _).symm
  have h_base : 2 ^ (a₁ + a₂ + 2) * (x₂ + 1) ≤ 3 ^ (a₁ + a₂) * (2 ^ K₀ + 2) := by
    rw [← hL]
    exact Nat.le_trans hcomb1 hR_bound
  let δ := S_max - (a₁ + a₂)
  have h_scale_2 : 2 ^ δ * (2 ^ (a₁ + a₂ + 2) * (x₂ + 1)) ≤ 2 ^ δ * (3 ^ (a₁ + a₂) * (2 ^ K₀ + 2)) :=
    Nat.mul_le_mul_left _ h_base
  have h2δ_3δ : 2 ^ δ ≤ 3 ^ δ := pow_le_pow_left_51a (by decide : 2 ≤ 3)
  have hL_s : 2 ^ δ * (2 ^ (a₁ + a₂ + 2) * (x₂ + 1)) = 2 ^ (S_max + 2) * (x₂ + 1) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show δ + (a₁ + a₂ + 2) = S_max + 2 by omega]
  have hR_s : 2 ^ δ * (3 ^ (a₁ + a₂) * (2 ^ K₀ + 2)) ≤ 3 ^ S_max * (2 ^ K₀ + 2) := by
    calc
      2 ^ δ * (3 ^ (a₁ + a₂) * (2 ^ K₀ + 2))
          ≤ 3 ^ δ * (3 ^ (a₁ + a₂) * (2 ^ K₀ + 2)) := Nat.mul_le_mul_right _ h2δ_3δ
      _ = 3 ^ S_max * (2 ^ K₀ + 2) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, show δ + (a₁ + a₂) = S_max by omega]
  have hstep_comb : 2 ^ (S_max + 2) * (x₂ + 1) ≤ 3 ^ S_max * (2 ^ K₀ + 2) := by
    rw [← hL_s]
    exact Nat.le_trans h_scale_2 hR_s
  have hfin := Nat.lt_of_le_of_lt hstep_comb hK
  exact Nat.lt_of_mul_lt_mul_left hfin

/-! ### Part B: Fast `2`-Adic Hensel Reduction & Structural Kernel Checker (`AllPairs K S_max`) -/

private theorem two_pow_dvd_of_le_51a {u v : Nat} (huv : u ≤ v) : 2 ^ u ∣ 2 ^ v := by
  rw [show v = u + (v - u) by omega, Nat.pow_add]
  exact Nat.dvd_mul_right _ _

private theorem mod_pow_two_dvd {K M x y : Nat} (hMK : M ≤ K) (h : x % 2 ^ K = y % 2 ^ K) :
    x % 2 ^ M = y % 2 ^ M := by
  have hsplit : K = M + (K - M) := by omega
  rw [hsplit, Nat.pow_add] at h
  have hdvd : 2 ^ M ∣ 2 ^ M * 2 ^ (K - M) := Nat.dvd_mul_right _ _
  calc
    x % 2 ^ M = (x % (2 ^ M * 2 ^ (K - M))) % 2 ^ M := (Nat.mod_mod_of_dvd x hdvd).symm
    _ = (y % (2 ^ M * 2 ^ (K - M))) % 2 ^ M := by rw [h]
    _ = y % 2 ^ M := Nat.mod_mod_of_dvd y hdvd

private theorem val2_dvd_self (n : Nat) (hn : 1 ≤ n) : 2 ^ val2 n ∣ n := by
  have h := two_pow_val2_mul_oddPart n hn
  exact ⟨oddPart n, h.symm⟩

private theorem oddPart_eq_div_val2 (n : Nat) (hn : 1 ≤ n) : oddPart n = n / 2 ^ val2 n := by
  have h := two_pow_val2_mul_oddPart n hn
  have hpos : 0 < 2 ^ val2 n := one_le_pow_pos 2 _ (by decide)
  calc
    oddPart n = (2 ^ val2 n * oddPart n) / 2 ^ val2 n :=
      (Nat.mul_div_right (oddPart n) hpos).symm
    _ = n / 2 ^ val2 n := by rw [h]

/-- Structural fuel odd-part reduction (computes `oddPart m` via structural recursion in kernel `rfl`). -/
private def oddPartFuel : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => if m % 2 == 0 then oddPartFuel fuel (m / 2) else m

private theorem oddPartFuel_eq_oddPart :
    ∀ fuel m, 1 ≤ m → 2 ^ fuel > m → oddPartFuel fuel m = oddPart m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm hgt
    have : 2 ^ 0 = 1 := rfl
    omega
  | succ fuel ih =>
    intro m hm hgt
    simp only [oddPartFuel]
    rw [oddPart]
    by_cases hev : m % 2 = 0
    · have hcond : (0 < m ∧ m % 2 = 0) := ⟨hm, hev⟩
      simp only [hev, beq_self_eq_true, ↓reduceIte, hcond]
      have hdiv_pos : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hgt
        omega
      exact ih (m / 2) hdiv_pos hlt
    · have hneq : (m % 2 == 0) = false := by
        cases h : (m % 2 == 0)
        · rfl
        · exfalso; have := beq_iff_eq.mp h; omega
      have hcond : ¬ (0 < m ∧ m % 2 = 0) := by omega
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      split
      · omega
      · rfl

private def checkB1Loop (K M S_max u a1 pow3_a1 pow2_M pow2_lim1 : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | 1, _b1, _pow2_b1 =>
    let d := u % pow2_M
    if d ≥ 1 ∧ d % 2 == 1 then
      let y := pow3_a1 * d - 1
      if y % pow2_M == 0 then
        let x' := oddPartFuel (2 * K) (y / pow2_M)
        (x' + 1) % pow2_lim1 != 0
      else true
    else true
  | k + 2, b1, pow2_b1 =>
    let d := ((pow2_M + 1 - pow2_b1) * u) % pow2_M
    let ok :=
      if d ≥ 1 ∧ d % 2 == 1 then
        let y := pow3_a1 * d - 1
        if y % pow2_b1 == 0 && (y / pow2_b1) % 2 == 1 then
          (y + pow2_b1) % (pow2_b1 * pow2_lim1) != 0
        else true
      else true
    if ok then checkB1Loop K M S_max u a1 pow3_a1 pow2_M pow2_lim1 (k + 1) (b1 + 1) (pow2_b1 * 2) else false

/-- Fast structural Hensel checker for `a1 ∈ [lo, hi)` (`1 ≤ lo`, `hi ≤ K`). -/
def checkAllPairsRange (K S_max inv3K lo hi : Nat) : Bool :=
  let rec go (a1 pow3_a1 rem : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      if K ≤ a1 then true
      else if S_max < a1 then false
      else
        let M := K - a1
        let pow2_M := 2 ^ M
        let pow2_lim1 := 2 ^ (S_max + 1 - a1)
        let u := (inv3K * 3 ^ M) % pow2_M
        if checkB1Loop K M S_max u a1 pow3_a1 pow2_M pow2_lim1 M 1 2 then
          go (a1 + 1) (pow3_a1 * 3) r
        else false
  go lo (3 ^ lo) (hi - lo)

private theorem val2_mul_two_pow_odd_51a (e u : Nat) (hu : u % 2 = 1) :
    val2 (2 ^ e * u) = e := by
  induction e with
  | zero => rw [Nat.pow_zero, Nat.one_mul, val2]; split <;> omega
  | succ e ihe =>
    have hev : (2 ^ (e + 1) * u) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_right_comm]; omega
    have hdiv : (2 ^ (e + 1) * u) / 2 = 2 ^ e * u := by
      rw [Nat.pow_succ, Nat.mul_right_comm]; exact Nat.mul_div_cancel _ (by decide)
    have hpos : 0 < 2 ^ (e + 1) * u := Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) (by omega)
    rw [val2]
    split
    · rw [hdiv, ihe]
    · next hnot => exfalso; exact hnot ⟨hpos, hev⟩

private theorem odd_mul_two_pow_lt_pow2 (a d K : Nat) (hd : 1 ≤ d) (h : 2 ^ a * d < 2 ^ K) :
    3 ^ a * d < 2 ^ (2 * K) := by
  have haK : a ≤ K := by
    rcases Nat.lt_or_ge K a with hlt | hle
    · exfalso
      have h1 : 2 ^ K < 2 ^ a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt
      have h2 : 2 ^ a ≤ 2 ^ a * d := Nat.le_mul_of_pos_right _ hd
      omega
    · exact hle
  have h23 : 3 ^ a ≤ 4 ^ a := pow_le_pow_left_51a (by decide : 3 ≤ 4)
  have h4eq : (4 : Nat) ^ a = 2 ^ (2 * a) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul, Nat.mul_comm 2 a]
  have hm : 3 ^ a * d ≤ 2 ^ (2 * a) * d := Nat.mul_le_mul_right d (by rw [← h4eq]; exact h23)
  have hd_lt : d < 2 ^ (K - a) := by
    have hKeq : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← Nat.pow_add, show a + (K - a) = K by omega]
    rw [hKeq] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hcomb : 2 ^ (2 * a) * d < 2 ^ (2 * a) * 2 ^ (K - a) :=
    Nat.mul_lt_mul_of_pos_left hd_lt (one_le_pow_pos 2 _ (by decide))
  rw [← Nat.pow_add] at hcomb
  have hexp : 2 * a + (K - a) ≤ 2 * K := by omega
  exact Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le hcomb (pow_le_pow_exp_51a (by decide) hexp))

private theorem checkB1Loop_sound (K M S_max u a1 pow3_a1 pow2_M pow2_lim1 : Nat)
    (_hKM : M ≤ K) (hp3 : pow3_a1 = 3 ^ a1) (hp2 : pow2_M = 2 ^ M)
    (hlim : pow2_lim1 = 2 ^ (S_max + 1 - a1)) (ha1S : a1 ≤ S_max) :
    ∀ k b1 pow2_b1, b1 + k = M + 1 → pow2_b1 = 2 ^ b1 → 1 ≤ k →
      checkB1Loop K M S_max u a1 pow3_a1 pow2_M pow2_lim1 k b1 pow2_b1 = true →
      ∀ b, b1 ≤ b →
        let d := if b < M then ((2 ^ M + 1 - 2 ^ b) * u) % 2 ^ M else u % 2 ^ M
        1 ≤ d → d % 2 = 1 → d < 2 ^ M →
        let y := 3 ^ a1 * d - 1
        2 ^ b ∣ y → (y / 2 ^ b) % 2 = 1 →
        y < 2 ^ (2 * K) →
        val2 (y / 2 ^ b + 1) ≤ S_max - a1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro b1 pow2_b1 hbk hpow2 _ hchk b hb d hd1 hdodd hdlt y hbdvd hx'odd hylt
    subst hp3; subst hp2; subst hlim
    cases k with
    | zero =>
      have hb1M : b1 = M := by omega
      have hMb : M ≤ b := by omega
      have hnlt : ¬ b < M := by omega
      have hd_eq : d = u % 2 ^ M := by dsimp [d]; simp only [hnlt, ↓reduceIte]
      have hMdvd : 2 ^ M ∣ y := Nat.dvd_trans (two_pow_dvd_of_le_51a hMb) hbdvd
      have hymod : (y % 2 ^ M == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hMdvd)
      simp only [checkB1Loop, ← hd_eq] at hchk
      have hcond1 : d ≥ 1 ∧ (d % 2 == 1) = true := ⟨hd1, beq_iff_eq.mpr hdodd⟩
      simp only [hcond1] at hchk
      change (if (y % 2 ^ M == 0) = true then (oddPartFuel (2 * K) (y / 2 ^ M) + 1) % 2 ^ (S_max + 1 - a1) != 0 else true) = true at hchk
      simp only [hymod, ↓reduceIte] at hchk
      have hnot_zero : (oddPartFuel (2 * K) (y / 2 ^ M) + 1) % 2 ^ (S_max + 1 - a1) ≠ 0 := by
        simpa [bne_iff_ne] using hchk
      have hy_pos : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with hy0 | hypos
        · simp [hy0] at hx'odd
        · exact hypos
      have hy_div_M_pos : 1 ≤ y / 2 ^ M := by
        rcases hMdvd with ⟨t, ht⟩
        have h2M_pos : 0 < 2 ^ M := one_le_pow_pos 2 M (by decide)
        rw [ht, Nat.mul_div_right t h2M_pos]
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simp at ht; omega
        · exact htpos
      have hy_div_M_lt : y / 2 ^ M < 2 ^ (2 * K) :=
        Nat.lt_of_le_of_lt (Nat.div_le_self y (2 ^ M)) hylt
      have h_op : oddPartFuel (2 * K) (y / 2 ^ M) = oddPart (y / 2 ^ M) :=
        oddPartFuel_eq_oddPart (2 * K) (y / 2 ^ M) hy_div_M_pos hy_div_M_lt
      have h_op_eq_x' : oddPart (y / 2 ^ M) = y / 2 ^ b := by
        have hy_fac1 : 2 ^ b * (y / 2 ^ b) = y := Nat.mul_div_cancel' hbdvd
        have hy_fac2 : 2 ^ M * (y / 2 ^ M) = y := Nat.mul_div_cancel' hMdvd
        have heq_mul : y / 2 ^ M = 2 ^ (b - M) * (y / 2 ^ b) := by
          have h2M_pos : 0 < 2 ^ M := one_le_pow_pos 2 M (by decide)
          have hm : 2 ^ M * (y / 2 ^ M) = 2 ^ M * (2 ^ (b - M) * (y / 2 ^ b)) := by
            rw [hy_fac2, ← Nat.mul_assoc, ← Nat.pow_add, show M + (b - M) = b by omega, hy_fac1]
          exact Nat.eq_of_mul_eq_mul_left h2M_pos hm
        rw [heq_mul]
        have hx'pos : 1 ≤ y / 2 ^ b := by
          rcases Nat.eq_zero_or_pos (y / 2 ^ b) with hz | hp
          · simp [hz] at hx'odd
          · exact hp
        have hv : val2 (2 ^ (b - M) * (y / 2 ^ b)) = b - M :=
          val2_mul_two_pow_odd_51a (b - M) (y / 2 ^ b) hx'odd
        rw [oddPart_eq_div_val2 _ (Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) hx'pos), hv]
        exact Nat.mul_div_right (y / 2 ^ b) (one_le_pow_pos 2 (b - M) (by decide))
      rw [h_op, h_op_eq_x'] at hnot_zero
      rcases Nat.lt_or_ge (S_max - a1) (val2 (y / 2 ^ b + 1)) with hlt_a2 | hle_a2
      · have hge : S_max + 1 - a1 ≤ val2 (y / 2 ^ b + 1) := by omega
        have hdvd_a2 : 2 ^ val2 (y / 2 ^ b + 1) ∣ y / 2 ^ b + 1 := val2_dvd_self _ (by omega)
        have hdvd_lim : 2 ^ (S_max + 1 - a1) ∣ y / 2 ^ b + 1 :=
          Nat.dvd_trans (two_pow_dvd_of_le_51a hge) hdvd_a2
        exact absurd (Nat.mod_eq_zero_of_dvd hdvd_lim) hnot_zero
      · exact hle_a2
    | succ k' =>
      simp only [checkB1Loop] at hchk
      let d_cur := ((2 ^ M + 1 - pow2_b1) * u) % 2 ^ M
      let ok_expr :=
        if d_cur ≥ 1 ∧ d_cur % 2 == 1 then
          let y_cur := 3 ^ a1 * d_cur - 1
          if y_cur % pow2_b1 == 0 && (y_cur / pow2_b1) % 2 == 1 then
            (y_cur + pow2_b1) % (pow2_b1 * 2 ^ (S_max + 1 - a1)) != 0
          else true
        else true
      have hpair : ok_expr = true ∧
          checkB1Loop K M S_max u a1 (3 ^ a1) (2 ^ M) (2 ^ (S_max + 1 - a1)) (k' + 1) (b1 + 1) (pow2_b1 * 2) = true := by
        change (if ok_expr then checkB1Loop K M S_max u a1 (3 ^ a1) (2 ^ M) (2 ^ (S_max + 1 - a1)) (k' + 1) (b1 + 1) (pow2_b1 * 2) else false) = true at hchk
        cases hok : ok_expr
        · simp [hok] at hchk
        · exact ⟨rfl, by simp [hok] at hchk; exact hchk⟩
      rcases Nat.eq_or_lt_of_le hb with rfl | hgt
      · have hbM : b1 < M := by omega
        have hd_eq : d = d_cur := by dsimp [d, d_cur]; simp only [hbM, ↓reduceIte, hpow2]
        have h1 := hpair.1
        dsimp [ok_expr] at h1
        rw [← hd_eq] at h1
        have hcond1 : d ≥ 1 ∧ (d % 2 == 1) = true := ⟨hd1, beq_iff_eq.mpr hdodd⟩
        simp only [hcond1] at h1
        have hcond2 : (y % pow2_b1 == 0 && (y / pow2_b1) % 2 == 1) = true := by
          rw [hpow2]
          have hmod0 : y % 2 ^ b1 = 0 := Nat.mod_eq_zero_of_dvd hbdvd
          simp [hmod0, hx'odd]
        change (if (y % pow2_b1 == 0 && (y / pow2_b1) % 2 == 1) = true then
            (y + pow2_b1) % (pow2_b1 * 2 ^ (S_max + 1 - a1)) != 0 else true) = true at h1
        simp only [hcond2, ↓reduceIte, bne_iff_ne] at h1
        rw [hpow2] at h1
        rcases Nat.lt_or_ge (S_max - a1) (val2 (y / 2 ^ b1 + 1)) with hlt_a2 | hle_a2
        · have hge : S_max + 1 - a1 ≤ val2 (y / 2 ^ b1 + 1) := by omega
          have hdvd_a2 : 2 ^ val2 (y / 2 ^ b1 + 1) ∣ y / 2 ^ b1 + 1 :=
            val2_dvd_self _ (Nat.succ_pos _)
          have hdvd_lim : 2 ^ (S_max + 1 - a1) ∣ y / 2 ^ b1 + 1 :=
            Nat.dvd_trans (two_pow_dvd_of_le_51a hge) hdvd_a2
          have hdvd_mul : 2 ^ b1 * 2 ^ (S_max + 1 - a1) ∣ y + 2 ^ b1 := by
            rcases hdvd_lim with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have hy_fac : 2 ^ b1 * (y / 2 ^ b1) = y := Nat.mul_div_cancel' hbdvd
            calc y + 2 ^ b1 = 2 ^ b1 * (y / 2 ^ b1 + 1) := by rw [Nat.mul_add, Nat.mul_one, hy_fac]
              _ = 2 ^ b1 * (2 ^ (S_max + 1 - a1) * t) := by rw [ht]
              _ = (2 ^ b1 * 2 ^ (S_max + 1 - a1)) * t := (Nat.mul_assoc _ _ _).symm
          exact absurd (Nat.mod_eq_zero_of_dvd hdvd_mul) h1
        · exact hle_a2
      · exact ih (b1 + 1) (pow2_b1 * 2) (by omega) (by rw [hpow2, Nat.pow_succ]) (by omega)
          hpair.2 b (by omega) hd1 hdodd hdlt hbdvd hx'odd hylt

private theorem checkAllPairsRange_sound (K S_max inv3K _lo hi : Nat) (hhiK : hi ≤ K) :
    ∀ rem a1 pow3_a1, a1 + rem = hi → pow3_a1 = 3 ^ a1 →
      checkAllPairsRange.go K S_max inv3K a1 pow3_a1 rem = true →
      ∀ a, a1 ≤ a → a < hi →
        a ≤ S_max ∧
        ∀ b, 1 ≤ b →
          let M := K - a
          let u := (inv3K * 3 ^ M) % 2 ^ M
          let d := if b < M then ((2 ^ M + 1 - 2 ^ b) * u) % 2 ^ M else u % 2 ^ M
          1 ≤ d → d % 2 = 1 → d < 2 ^ M →
          let y := 3 ^ a * d - 1
          2 ^ b ∣ y → (y / 2 ^ b) % 2 = 1 → y < 2 ^ (2 * K) →
          val2 (y / 2 ^ b + 1) ≤ S_max - a := by
  intro rem
  induction rem with
  | zero => intro a1 _ hsum _ _ a ha1 hahi; omega
  | succ r ih =>
    intro a1 pow3_a1 hsum hp3 hgo a ha1 hahi
    simp only [checkAllPairsRange.go] at hgo
    by_cases hKa1 : K ≤ a1
    · omega
    · simp only [hKa1, ↓reduceIte] at hgo
      by_cases hSa1 : S_max < a1
      · simp [hSa1] at hgo
      · simp only [hSa1, ↓reduceIte] at hgo
        split at hgo
        · next hb1 =>
          rcases Nat.eq_or_lt_of_le ha1 with rfl | hgt
          · refine ⟨by omega, ?_⟩
            intro b hb1_pos M u d hd1 hdodd hdlt y hbdvd hx'odd hylt
            have hMpos : 1 ≤ M := by dsimp [M]; omega
            exact checkB1Loop_sound K M S_max u a1 pow3_a1 (2 ^ M) (2 ^ (S_max + 1 - a1))
              (by dsimp [M]; omega) hp3 rfl rfl (by omega) M 1 2
              (by omega) (by decide) hMpos hb1 b hb1_pos hd1 hdodd hdlt hbdvd hx'odd hylt
          · exact ih (a1 + 1) (pow3_a1 * 3) (by omega) (by rw [hp3, Nat.pow_succ]) hgo a
              (by omega) hahi
        · simp at hgo

/-- **Main `2`-Adic Hensel Reduction Theorem:**
    proves `AllPairs K S_max` from:
    1) `1 ≤ K` and `K ≤ S_max + 2`,
    2) `(3 ^ K * inv3K) % 2 ^ K = 1`, and
    3) `checkAllPairsRange K S_max inv3K 1 K = true`. -/
theorem allPairs_of_hensel_check (K S_max inv3K : Nat)
    (hK1 : 1 ≤ K) (hKS : K ≤ S_max + 2)
    (hinv : (3 ^ K * inv3K) % 2 ^ K = 1)
    (hchk : checkAllPairsRange K S_max inv3K 1 K = true) :
    AllPairs K S_max := by
  intro a₁ b₁ a₂ b₂ x ha₁ hb₁ ha₂ hb₂ hx hxK hodd₁ heven₁ hodd₂ heven₂
  let x' := iterShortcut (a₁ + b₁) x
  have hval_x := (one_circuit_trough_exact_val2 a₁ b₁ x ha₁ hb₁ hodd₁ heven₁).1
  let d := oddPart (x + 1)
  have hd1 : 1 ≤ d := oddPart_pos (x + 1) (by omega)
  have hdodd : d % 2 = 1 := oddPart_odd (x + 1) (by omega)
  have hfac : 2 ^ a₁ * d = x + 1 := by
    have h := two_pow_val2_mul_oddPart (x + 1) (by omega)
    rwa [hval_x] at h
  have ha₁_lt_K : a₁ < K := by
    have h2a₁_le : 2 ^ a₁ ≤ x + 1 := by
      calc 2 ^ a₁ = 2 ^ a₁ * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ a₁ * d := Nat.mul_le_mul_left _ hd1
        _ = x + 1 := hfac
    have hlt := Nat.lt_of_le_of_lt h2a₁_le hxK
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  let M := K - a₁
  have hMK : M ≤ K := by omega
  have hMpos : 1 ≤ M := by omega
  have hd_lt : d < 2 ^ M := by
    have hm : 2 ^ a₁ * d < 2 ^ K := by rw [hfac]; exact hxK
    have hKeq : 2 ^ K = 2 ^ a₁ * 2 ^ M := by rw [← Nat.pow_add, show a₁ + M = K by omega]
    rw [hKeq] at hm
    exact Nat.lt_of_mul_lt_mul_left hm
  have hx'_pos : 1 ≤ x' := iterShortcut_pos (a₁ + b₁) x hx
  have hx'_odd : x' % 2 = 1 := by
    change (iterShortcut (a₁ + b₁) x) % 2 = 1
    rcases Nat.eq_zero_or_pos a₂ with ha2z | _
    · omega
    · obtain ⟨h_odd_head, _⟩ := (show a₂ = (a₂ - 1) + 1 by omega) ▸ hodd₂
      exact h_odd_head
  have hval_x' := (one_circuit_trough_exact_val2 a₂ b₂ x' ha₂ hb₂ hodd₂ heven₂).1
  have hred := one_circuit_reduced_oddPart_eq a₁ b₁ x ha₁ hb₁ hodd₁ heven₁
  change 2 ^ b₁ * x' + 1 = 3 ^ a₁ * d at hred
  have ha₂_dvd : 2 ^ a₂ ∣ x' + 1 := by
    have h := val2_dvd_self (x' + 1) (by omega)
    rwa [hval_x'] at h
  have hba₂_dvd : 2 ^ (b₁ + a₂) ∣ 3 ^ a₁ * d - 1 + 2 ^ b₁ := by
    rcases ha₂_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc
      3 ^ a₁ * d - 1 + 2 ^ b₁ = 2 ^ b₁ * x' + 2 ^ b₁ := by omega
      _ = 2 ^ b₁ * (x' + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ b₁ * (2 ^ a₂ * t) := by rw [ht]
      _ = 2 ^ (b₁ + a₂) * t := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  rcases Nat.lt_or_ge (b₁ + a₂) M with hlt_M | hge_M
  · omega
  · have hM_dvd_y : 2 ^ M ∣ 3 ^ a₁ * d - 1 + 2 ^ b₁ :=
      Nat.dvd_trans (two_pow_dvd_of_le_51a hge_M) hba₂_dvd
    let u := (inv3K * 3 ^ M) % 2 ^ M
    have hinv_M : (3 ^ K * inv3K) % 2 ^ M = 1 % 2 ^ M := by
      have h1 : 1 = 1 % 2 ^ K := (Nat.mod_eq_of_lt (one_lt_two_pow_51a hK1)).symm
      rw [h1] at hinv
      exact mod_pow_two_dvd hMK hinv
    have h3u_M : (3 ^ a₁ * u) % 2 ^ M = 1 := by
      calc
        (3 ^ a₁ * u) % 2 ^ M = (3 ^ a₁ * ((inv3K * 3 ^ M) % 2 ^ M)) % 2 ^ M := rfl
        _ = (3 ^ a₁ * (inv3K * 3 ^ M)) % 2 ^ M := Nat.mul_mod_mod (3 ^ a₁) (inv3K * 3 ^ M) (2 ^ M)
        _ = (3 ^ K * inv3K) % 2 ^ M := by
              have hex : 3 ^ a₁ * (inv3K * 3 ^ M) = 3 ^ K * inv3K := by
                calc
                  3 ^ a₁ * (inv3K * 3 ^ M) = (3 ^ a₁ * 3 ^ M) * inv3K := by
                    rw [Nat.mul_comm inv3K (3 ^ M), ← Nat.mul_assoc]
                  _ = 3 ^ K * inv3K := by rw [← Nat.pow_add, show a₁ + M = K by omega]
              rw [hex]
        _ = 1 % 2 ^ M := hinv_M
        _ = 1 := Nat.mod_eq_of_lt (one_lt_two_pow_51a hMpos)
    have h3d_pos : 1 ≤ 3 ^ a₁ * d := Nat.mul_pos (one_le_pow_pos 3 a₁ (by decide)) hd1
    have hy_mod : (3 ^ a₁ * d - 1 + 2 ^ b₁) % 2 ^ M = 0 := Nat.mod_eq_zero_of_dvd hM_dvd_y
    have hd_eq : d = if b₁ < M then ((2 ^ M + 1 - 2 ^ b₁) * u) % 2 ^ M else u % 2 ^ M := by
      have hd_mod : d = d % 2 ^ M := (Nat.mod_eq_of_lt hd_lt).symm
      rw [hd_mod]
      by_cases hb1M : b₁ < M
      · simp only [hb1M, ↓reduceIte]
        have h2b1_lt : 2 ^ b₁ < 2 ^ M := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hb1M
        have h3d_mod : (3 ^ a₁ * d) % 2 ^ M = (2 ^ M + 1 - 2 ^ b₁) % 2 ^ M := by
          have hsum_mod : (3 ^ a₁ * d + 2 ^ b₁ - 1) % 2 ^ M = 0 := by
            have heq : 3 ^ a₁ * d + 2 ^ b₁ - 1 = 3 ^ a₁ * d - 1 + 2 ^ b₁ :=
              Nat.sub_add_comm h3d_pos
            rw [heq]
            exact hy_mod
          have hstep_mod : (3 ^ a₁ * d + 2 ^ b₁) % 2 ^ M = 1 := by
            have hlt : 1 < 2 ^ M := one_lt_two_pow_51a hMpos
            have hle : 1 ≤ 3 ^ a₁ * d + 2 ^ b₁ := Nat.le_trans h3d_pos (Nat.le_add_right _ _)
            have hdiv := Nat.div_add_mod (3 ^ a₁ * d + 2 ^ b₁ - 1) (2 ^ M)
            rw [hsum_mod, Nat.add_zero] at hdiv
            have h1 : 3 ^ a₁ * d + 2 ^ b₁ = 2 ^ M * ((3 ^ a₁ * d + 2 ^ b₁ - 1) / 2 ^ M) + 1 := by omega
            rw [h1, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt hlt
          have hadd_zero : ((3 ^ a₁ * d + 2 ^ b₁) + (2 ^ M - 2 ^ b₁)) % 2 ^ M = (1 + (2 ^ M - 2 ^ b₁)) % 2 ^ M := by
            rw [Nat.add_mod, hstep_mod]
            symm
            rw [Nat.add_mod]
            simp [Nat.mod_eq_of_lt (one_lt_two_pow_51a hMpos)]
          have hL_eq : (3 ^ a₁ * d + 2 ^ b₁) + (2 ^ M - 2 ^ b₁) = 3 ^ a₁ * d + 2 ^ M := by omega
          have hR_eq : 1 + (2 ^ M - 2 ^ b₁) = 2 ^ M + 1 - 2 ^ b₁ := by omega
          rw [hL_eq, hR_eq, Nat.add_mod_right] at hadd_zero
          exact hadd_zero
        calc
          d % 2 ^ M = (1 * d) % 2 ^ M := by rw [Nat.one_mul]
          _ = (((3 ^ a₁ * u) % 2 ^ M) * d) % 2 ^ M := by rw [h3u_M]
          _ = ((3 ^ a₁ * u) * d) % 2 ^ M := Nat.mod_mul_mod (3 ^ a₁ * u) d (2 ^ M)
          _ = ((3 ^ a₁ * d) * u) % 2 ^ M := by rw [Nat.mul_right_comm (3 ^ a₁) u d]
          _ = (((3 ^ a₁ * d) % 2 ^ M) * u) % 2 ^ M := (Nat.mod_mul_mod (3 ^ a₁ * d) u (2 ^ M)).symm
          _ = (((2 ^ M + 1 - 2 ^ b₁) % 2 ^ M) * u) % 2 ^ M := by rw [h3d_mod]
          _ = ((2 ^ M + 1 - 2 ^ b₁) * u) % 2 ^ M := Nat.mod_mul_mod _ u (2 ^ M)
      · have hMb1 : M ≤ b₁ := Nat.le_of_not_lt hb1M
        simp only [hb1M, ↓reduceIte]
        have h2M_dvd_b1 : 2 ^ M ∣ 2 ^ b₁ := two_pow_dvd_of_le_51a hMb1
        have h2b1_mod : 2 ^ b₁ % 2 ^ M = 0 := Nat.mod_eq_zero_of_dvd h2M_dvd_b1
        have h3d_sub_mod : (3 ^ a₁ * d - 1) % 2 ^ M = 0 := by
          have hy_m : ((3 ^ a₁ * d - 1) + 2 ^ b₁) % 2 ^ M = 0 := hy_mod
          rw [Nat.add_mod, h2b1_mod, Nat.add_zero, Nat.mod_mod] at hy_m
          exact hy_m
        have h3d_mod : (3 ^ a₁ * d) % 2 ^ M = 1 := by
          have hdiv := Nat.div_add_mod (3 ^ a₁ * d - 1) (2 ^ M)
          rw [h3d_sub_mod, Nat.add_zero] at hdiv
          have h1 : 3 ^ a₁ * d = 2 ^ M * ((3 ^ a₁ * d - 1) / 2 ^ M) + 1 := by omega
          rw [h1, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (one_lt_two_pow_51a hMpos)
        calc
          d % 2 ^ M = (1 * d) % 2 ^ M := by rw [Nat.one_mul]
          _ = (((3 ^ a₁ * u) % 2 ^ M) * d) % 2 ^ M := by rw [h3u_M]
          _ = ((3 ^ a₁ * u) * d) % 2 ^ M := Nat.mod_mul_mod (3 ^ a₁ * u) d (2 ^ M)
          _ = ((3 ^ a₁ * d) * u) % 2 ^ M := by rw [Nat.mul_right_comm (3 ^ a₁) u d]
          _ = (((3 ^ a₁ * d) % 2 ^ M) * u) % 2 ^ M := (Nat.mod_mul_mod (3 ^ a₁ * d) u (2 ^ M)).symm
          _ = (1 * u) % 2 ^ M := by rw [h3d_mod]
          _ = u % 2 ^ M := by rw [Nat.one_mul]
    have hsound := checkAllPairsRange_sound K S_max inv3K 1 K (Nat.le_refl K) (K - 1) 1 (3 ^ 1)
      (by omega) rfl (by simpa [checkAllPairsRange] using hchk) a₁ ha₁ ha₁_lt_K
    have hy_dvd : 2 ^ b₁ ∣ 3 ^ a₁ * d - 1 := ⟨x', by omega⟩
    have hy_div_eq : (3 ^ a₁ * d - 1) / 2 ^ b₁ = x' := by
      have h1 : 3 ^ a₁ * d - 1 = 2 ^ b₁ * x' := by omega
      rw [h1]
      exact Nat.mul_div_right x' (one_le_pow_pos 2 b₁ (by decide))
    have hylt : 3 ^ a₁ * d - 1 < 2 ^ (2 * K) := by
      have hm2 : 2 ^ a₁ * d < 2 ^ K := by rw [hfac]; exact hxK
      have h3lt := odd_mul_two_pow_lt_pow2 a₁ d K hd1 hm2
      omega
    have h_a2_le := hsound.2 b₁ hb₁ (by rwa [← hd_eq]) (by rwa [← hd_eq]) (by rwa [← hd_eq])
    dsimp only at h_a2_le
    rw [← hd_eq] at h_a2_le
    have h_res := h_a2_le hy_dvd (by rw [hy_div_eq]; exact hx'_odd) hylt
    rw [hy_div_eq, hval_x'] at h_res
    omega

/-! ### Part C: Range Merging & Kernel-Verified `AllPairs` Instances (`70`, `[69]`, `[80]`) -/

private theorem checkAllPairsRange_go_add (K S_max inv3K : Nat) :
    ∀ r1 r2 a1 p3,
      checkAllPairsRange.go K S_max inv3K a1 p3 r1 = true →
      checkAllPairsRange.go K S_max inv3K (a1 + r1) (p3 * 3 ^ r1) r2 = true →
      checkAllPairsRange.go K S_max inv3K a1 p3 (r1 + r2) = true := by
  intro r1
  induction r1 with
  | zero =>
    intro r2 a1 p3 _ h2
    simpa [Nat.add_zero, Nat.pow_zero, Nat.mul_one] using h2
  | succ r1 ih =>
    intro r2 a1 p3 h1 h2
    rw [Nat.succ_add]
    simp only [checkAllPairsRange.go] at h1 ⊢
    by_cases hKa1 : K ≤ a1
    · simp [hKa1]
    · simp only [hKa1, ↓reduceIte] at h1 ⊢
      by_cases hSa1 : S_max < a1
      · simp [hSa1] at h1
      · simp only [hSa1, ↓reduceIte] at h1 ⊢
        split at h1
        · next hchk =>
          simp only [hchk, ↓reduceIte]
          have hgoal := ih r2 (a1 + 1) (p3 * 3) h1
          have heq1 : a1 + 1 + r1 = a1 + (r1 + 1) := by omega
          have heq2 : p3 * 3 * 3 ^ r1 = p3 * 3 ^ (r1 + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 3 (3 ^ r1)]
          rw [heq1, heq2] at hgoal
          exact hgoal h2
        · simp at h1

/-- Merge two adjacent checked intervals `[lo, mid)` and `[mid, hi)` into `[lo, hi)`. -/
theorem checkAllPairsRange_merge (K S_max inv3K lo mid hi : Nat)
    (hlo : lo ≤ mid) (hmid : mid ≤ hi)
    (h1 : checkAllPairsRange K S_max inv3K lo mid = true)
    (h2 : checkAllPairsRange K S_max inv3K mid hi = true) :
    checkAllPairsRange K S_max inv3K lo hi = true := by
  have h1' : checkAllPairsRange.go K S_max inv3K lo (3 ^ lo) (mid - lo) = true := h1
  have h2' : checkAllPairsRange.go K S_max inv3K mid (3 ^ mid) (hi - mid) = true := h2
  have h2'' : checkAllPairsRange.go K S_max inv3K (lo + (mid - lo)) (3 ^ lo * 3 ^ (mid - lo)) (hi - mid) = true := by
    rw [show lo + (mid - lo) = mid by omega, ← Nat.pow_add, show lo + (mid - lo) = mid by omega]
    exact h2'
  have hcomb := checkAllPairsRange_go_add K S_max inv3K (mid - lo) (hi - mid) lo (3 ^ lo) h1' h2''
  rw [show (mid - lo) + (hi - mid) = hi - lo by omega] at hcomb
  exact hcomb

/-- Check `checkAllPairsRange` split across intermediate breakpoints `mids` from `lo` to `hi`. -/
def checkAllPairsCuts (K S_max inv3K lo hi : Nat) : List Nat → Bool
  | [] => (lo ≤ hi) && checkAllPairsRange K S_max inv3K lo hi
  | mid :: rest =>
    (lo ≤ mid) && checkAllPairsRange K S_max inv3K lo mid &&
      checkAllPairsCuts K S_max inv3K mid hi rest

private theorem checkAllPairsCuts_sound (K S_max inv3K hi : Nat) :
    ∀ mids lo,
      checkAllPairsCuts K S_max inv3K lo hi mids = true →
      lo ≤ hi ∧ checkAllPairsRange K S_max inv3K lo hi = true := by
  intro mids
  induction mids with
  | nil =>
    intro lo h
    simp only [checkAllPairsCuts, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | cons mid rest ih =>
    intro lo h
    simp only [checkAllPairsCuts, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hmid_hi, hrest⟩ := ih mid h.2
    exact ⟨Nat.le_trans h.1.1 hmid_hi,
      checkAllPairsRange_merge K S_max inv3K lo mid hi h.1.1 hmid_hi h.1.2 hrest⟩

/-- Multi-chunk `2`-adic Hensel certificate constructor (`allPairs_of_hensel_cuts`). -/
theorem allPairs_of_hensel_cuts (K S_max inv3K : Nat) (mids : List Nat)
    (hK1 : 1 ≤ K) (hKS : K ≤ S_max + 2)
    (hinv : (3 ^ K * inv3K) % 2 ^ K = 1)
    (hchk : checkAllPairsCuts K S_max inv3K 1 K mids = true) :
    AllPairs K S_max :=
  allPairs_of_hensel_check K S_max inv3K hK1 hKS hinv
    (checkAllPairsCuts_sound K S_max inv3K K mids 1 hchk).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Exact `AllPairs 70 76` theorem (reproducing `alick-lean`'s `allPairs70 : AllPairs 70 76`
    via pure-kernel `decide`, zero `native_decide`). -/
theorem allPairs70 : AllPairs 70 76 :=
  allPairs_of_hensel_cuts 70 76 309569171810394757225 [35]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 69 73` (`2^68` threshold 1, tier 0). -/
theorem allPairs69 : AllPairs 69 73 :=
  allPairs_of_hensel_cuts 69 73 338411705072478619963 [35]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 110 115` (`2^68` threshold 1, tier 1). -/
theorem allPairs110 : AllPairs 110 115 :=
  allPairs_of_hensel_cuts 110 115 14580727841658876764326826919753 [40, 75]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
/-- Kernel-verified `AllPairs 176 183` (`2^68` threshold 1, tier 2). -/
theorem allPairs176 : AllPairs 176 183 :=
  allPairs_of_hensel_cuts 176 183
    11536263233046458909306846633228513666011591248437313 [45, 90, 135]
    (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
/-- Kernel-verified `AllPairs 282 288` (`2^68` threshold 1, tier 3). -/
theorem allPairs282 : AllPairs 282 288 :=
  allPairs_of_hensel_cuts 282 288
    6869933239269437291901954119221583246258497421315025419919587533654085625541951714393
    [45, 90, 135, 180, 225, 255]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 80 84` (`2^68` threshold 2, tier 0). -/
theorem allPairs80 : AllPairs 80 84 :=
  allPairs_of_hensel_cuts 80 84 538410104446195867597761 [40]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 128 135` (`2^68` threshold 2, tier 1). -/
theorem allPairs128 : AllPairs 128 135 :=
  allPairs_of_hensel_cuts 128 135 94669668607773251111763900427205969409 [45, 90]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1600000 in
/-- Kernel-verified `AllPairs 205 209` (`2^68` threshold 2, tier 2). -/
theorem allPairs205 : AllPairs 205 209 :=
  allPairs_of_hensel_cuts 205 209
    15621593495917385938518255811268278229029269170925919697039195 [45, 90, 135, 175]
    (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
/-- Kernel-verified `AllPairs 326 332` (`2^68` threshold 2, tier 3). -/
theorem allPairs326 : AllPairs 326 332 :=
  allPairs_of_hensel_cuts 326 332
    112098480113148147079863002100619378770787389368119619247483408044041849889622825739253679970501737
    [45, 90, 135, 180, 225, 270, 300]
    (by decide) (by decide) (by decide) (by decide)

end CollatzLean
