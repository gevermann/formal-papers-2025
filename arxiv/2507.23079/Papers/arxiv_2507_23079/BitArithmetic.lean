module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "A Classical-Quantum Adder
   with Constant Workspace and Linear Gates", arXiv:2507.23079,
   https://arxiv.org/abs/2507.23079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bitwise Arithmetic, Ripple Carries, and Carry-Complement Symmetry

This module formalizes the bitwise arithmetic notation and carry identities of Sections 2.1 and 2.2
of Craig Gidney, *"A Classical-Quantum Adder with Constant Workspace and Linear Gates"*
(`arXiv:2507.23079`, `main.tex`, lines 141–231).

## Main definitions

* `Papers.arxiv_2507_23079.maj`: majority of three bits,
  `maj a b c = ((a ^^ c) && (b ^^ c)) ^^ c`.
* `Papers.arxiv_2507_23079.carryInt`: integer carry word `x ⊕ d ⊕ (x + d + c₀)`.
* `Papers.arxiv_2507_23079.carryBit`: ripple-carry bit recurrence
  `c_{k+1} = maj(x_k, d_k, c_k)`.
* `Papers.arxiv_2507_23079.bitsToNat`, `Papers.arxiv_2507_23079.natToBits`: conversion between
  little-endian `n`-bit strings `Fin n → Bool` and natural numbers `< 2 ^ n`.
* `Papers.arxiv_2507_23079.addBits`, `Papers.arxiv_2507_23079.complBits`: `n`-bit modular
  addition `(x + d + c₀) mod 2^n` and bitwise complement on `Fin n → Bool`.

## Main results

* `Papers.arxiv_2507_23079.int_testBit_eq_ediv_mod`: `x_k = ⌊x / 2^k⌋ mod 2`.
* `Papers.arxiv_2507_23079.int_xor_modEq_sum`: 2-adic series identity for `x ⊕ y`.
* `Papers.arxiv_2507_23079.int_lnot_eq_neg_one_xor`,
  `Papers.arxiv_2507_23079.int_lnot_eq_neg_one_sub`: `~x = -1 ⊕ x = -1 - x`.
* `Papers.arxiv_2507_23079.maj_toNat_eq_div_two`: `maj(a, b, c) = ⌊(a + b + c) / 2⌋`.
* `Papers.arxiv_2507_23079.carryInt_testBit_eq_carryBit`,
  `Papers.arxiv_2507_23079.int_add_testBit_eq_xor`: equivalence of the algebraic carry word with
  the ripple-carry recurrence and sum-bit formula.
* `Papers.arxiv_2507_23079.carryInt_compl_add`: Equation `eq:carryneg`,
  `carry(~(x + d + c₀), d, c₀) = carry(x, d, c₀)` for all `x d c₀ : ℤ`.
* `Papers.arxiv_2507_23079.carryBit_compl_addBits`: finite `n`-bit modular form of
  Equation `eq:carryneg`, holding for every bit index `k ≤ n` including the carry-out `k = n`.
-/

public section

namespace Papers.arxiv_2507_23079

/-! ### Section 2.1: Bitwise notation and majority -/

/-- The majority of three bits, computed in the form `((a ^^ c) && (b ^^ c)) ^^ c`
(`main.tex`, lines 165–171). -/
def maj (a b c : Bool) : Bool :=
  ((a ^^ c) && (b ^^ c)) ^^ c

/-- Majority agrees with the integer floor formula `⌊(a + b + c) / 2⌋` (`main.tex`, line 168). -/
theorem maj_toNat_eq_div_two (a b c : Bool) :
    (maj a b c).toNat = (a.toNat + b.toNat + c.toNat) / 2 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Majority is symmetric in its first two arguments. -/
theorem maj_comm₁₂ (a b c : Bool) : maj a b c = maj b a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Majority is symmetric in its last two arguments. -/
theorem maj_comm₂₃ (a b c : Bool) : maj a b c = maj a c b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Majority written with `d` as the common pivot bit, as used by the streaming-adder and
carry-XOR Toffoli layers. -/
theorem maj_eq_pivot (x d c : Bool) :
    maj x d c = (((c ^^ d) && (x ^^ d)) ^^ d) := by
  cases x <;> cases d <;> cases c <;> rfl

/-- Bit extraction of an integer: `Int.testBit x k` holds iff `⌊x / 2^k⌋ mod 2 = 1`
(`main.tex`, line 146). -/
theorem int_testBit_eq_ediv_mod (x : ℤ) (k : ℕ) :
    Int.testBit x k = decide ((x / (2 : ℤ) ^ k) % 2 = 1) := by
  cases x with
  | ofNat n =>
    have hd : ((n : ℤ) / (2 : ℤ) ^ k) % 2 = (((n / 2 ^ k) % 2 : ℕ) : ℤ) := by
      norm_cast
    change n.testBit k = decide (((n : ℤ) / (2 : ℤ) ^ k) % 2 = 1)
    rw [hd, Nat.testBit_eq_decide_div_mod_eq]
    norm_cast
  | negSucc n =>
    change (!n.testBit k) = decide ((Int.negSucc n / (2 : ℤ) ^ k) % 2 = 1)
    have hdiv : Int.negSucc n / (2 : ℤ) ^ k = Int.negSucc (n / 2 ^ k) := by
      have h1 : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by norm_cast
      rw [h1]
      exact Int.negSucc_ediv n (by exact_mod_cast Nat.two_pow_pos k)
    rw [hdiv]
    have hmod : Int.negSucc (n / 2 ^ k) % (2 : ℤ) = if (n / 2 ^ k) % 2 = 0 then 1 else 0 := by
      have h2 : Int.negSucc (n / 2 ^ k) = -((n / 2 ^ k : ℤ) + 1) := rfl
      omega
    rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
    have hrem : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
    rcases hrem with h0 | h0 <;> simp [h0]

/-- Extensionality for integers via `Int.testBit`. -/
theorem int_eq_of_testBit_eq {x y : ℤ} (h : ∀ k : ℕ, Int.testBit x k = Int.testBit y k) :
    x = y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      congr 1
      exact Nat.eq_of_testBit_eq fun k => h k
    | negSucc n =>
      exfalso
      have hbig := h (max m n + 1)
      change m.testBit (max m n + 1) = (!n.testBit (max m n + 1)) at hbig
      have hm : m < 2 ^ (max m n + 1) := lt_of_le_of_lt (le_max_left m n)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self.le))
      have hn : n < 2 ^ (max m n + 1) := lt_of_le_of_lt (le_max_right m n)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self.le))
      rw [Nat.testBit_lt_two_pow hm, Nat.testBit_lt_two_pow hn] at hbig
      simp at hbig
  | negSucc m =>
    cases y with
    | ofNat n =>
      exfalso
      have hbig := h (max m n + 1)
      change (!m.testBit (max m n + 1)) = n.testBit (max m n + 1) at hbig
      have hm : m < 2 ^ (max m n + 1) := lt_of_le_of_lt (le_max_left m n)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self.le))
      have hn : n < 2 ^ (max m n + 1) := lt_of_le_of_lt (le_max_right m n)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self.le))
      rw [Nat.testBit_lt_two_pow hm, Nat.testBit_lt_two_pow hn] at hbig
      simp at hbig
    | negSucc n =>
      congr 1
      refine Nat.eq_of_testBit_eq fun k => ?_
      have hk := h k
      change (!m.testBit k) = (!n.testBit k) at hk
      exact Bool.not_inj hk

/-- Bitwise XOR indicator formula `x_k + y_k - 2 x_k y_k` (`main.tex`, line 152). -/
theorem xor_toNat_eq_add_sub_two_mul (a b : Bool) :
    ((a ^^ b).toNat : ℤ) = (a.toNat : ℤ) + (b.toNat : ℤ) - 2 * (a.toNat : ℤ) * (b.toNat : ℤ) := by
  cases a <;> cases b <;> decide

private theorem int_testBit_toNat_eq_emod (x : ℤ) (k : ℕ) :
    ((Int.testBit x k).toNat : ℤ) = (x / (2 : ℤ) ^ k) % 2 := by
  rw [int_testBit_eq_ediv_mod]
  have hlo := Int.emod_nonneg (x / (2 : ℤ) ^ k) (by norm_num : (2 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos (x / (2 : ℤ) ^ k) (by norm_num : (0 : ℤ) < 2)
  have hcases : (x / (2 : ℤ) ^ k) % 2 = 0 ∨ (x / (2 : ℤ) ^ k) % 2 = 1 := by omega
  rcases hcases with h0 | h0 <;> simp [h0]

private theorem sum_two_pow_int (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℤ) ^ k = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm]
    ring

/-- Integer `x` agrees modulo `2 ^ n` with the partial binary sum of its lowest `n` bits. -/
theorem int_modEq_sum_testBit (x : ℤ) (n : ℕ) :
    x ≡ ∑ k ∈ Finset.range n, ((Int.testBit x k).toNat : ℤ) * (2 : ℤ) ^ k [ZMOD (2 : ℤ) ^ n] := by
  induction n with
  | zero =>
    simp [Int.ModEq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [Int.ModEq] at ih ⊢
    have hbit : ((Int.testBit x n).toNat : ℤ) = (x / (2 : ℤ) ^ n) % 2 :=
      int_testBit_toNat_eq_emod x n
    have hsum_lo : 0 ≤ ∑ k ∈ Finset.range n, ((Int.testBit x k).toNat : ℤ) * (2 : ℤ) ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    have hsum_lt :
        ∑ k ∈ Finset.range n, ((Int.testBit x k).toNat : ℤ) * (2 : ℤ) ^ k < (2 : ℤ) ^ n := by
      calc ∑ k ∈ Finset.range n, ((Int.testBit x k).toNat : ℤ) * (2 : ℤ) ^ k
          ≤ ∑ k ∈ Finset.range n, (1 : ℤ) * (2 : ℤ) ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hb : ((Int.testBit x k).toNat : ℤ) ≤ 1 := by cases Int.testBit x k <;> decide
            have hp : (0 : ℤ) ≤ 2 ^ k := by positivity
            nlinarith
        _ = (2 : ℤ) ^ n - 1 := by
            simp only [one_mul, sum_two_pow_int]
        _ < (2 : ℤ) ^ n := by omega
    have hrem : ∑ k ∈ Finset.range n, ((Int.testBit x k).toNat : ℤ) * (2 : ℤ) ^ k =
        x % (2 : ℤ) ^ n := by
      rw [← Int.emod_eq_of_lt hsum_lo hsum_lt, ← ih]
    rw [hrem, hbit]
    have h2 : (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ n * 2 := by ring
    have hlo1 : 0 ≤ x % (2 : ℤ) ^ n := Int.emod_nonneg x (by positivity)
    have hhi1 : x % (2 : ℤ) ^ n < (2 : ℤ) ^ n := Int.emod_lt_of_pos x (by positivity)
    have hlo2 : 0 ≤ (x / (2 : ℤ) ^ n) % 2 := Int.emod_nonneg _ (by norm_num)
    have hhi2 : (x / (2 : ℤ) ^ n) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have hbound_lo : 0 ≤ x % (2 : ℤ) ^ n + (x / (2 : ℤ) ^ n) % 2 * (2 : ℤ) ^ n := by nlinarith
    have hbound_hi :
        x % (2 : ℤ) ^ n + (x / (2 : ℤ) ^ n) % 2 * (2 : ℤ) ^ n < (2 : ℤ) ^ n * 2 := by
      nlinarith
    have hmod_split :
        x % ((2 : ℤ) ^ n * 2) = x % (2 : ℤ) ^ n + (x / (2 : ℤ) ^ n) % 2 * (2 : ℤ) ^ n := by
      have h1 := Int.emod_add_mul_ediv x ((2 : ℤ) ^ n)
      have hq := Int.emod_add_mul_ediv (x / (2 : ℤ) ^ n) 2
      have hdecomp : x = x % (2 : ℤ) ^ n + (x / (2 : ℤ) ^ n) % 2 * (2 : ℤ) ^ n +
          ((2 : ℤ) ^ n * 2) * (x / (2 : ℤ) ^ n / 2) := by
        calc x = x % (2 : ℤ) ^ n + (2 : ℤ) ^ n * (x / (2 : ℤ) ^ n) := h1.symm
          _ = x % (2 : ℤ) ^ n +
                (2 : ℤ) ^ n * ((x / (2 : ℤ) ^ n) % 2 + 2 * (x / (2 : ℤ) ^ n / 2)) := by
              rw [hq]
          _ = _ := by ring
      conv_lhs => rw [hdecomp]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hbound_lo hbound_hi]
    rw [h2, hmod_split]
    exact (Int.emod_eq_of_lt hbound_lo hbound_hi).symm

/-- The 2-adic series identity for bitwise XOR modulo every `2 ^ n` (`main.tex`, line 152):
`x ⊕ y ≡ ∑_{k < n} (x_k + y_k - 2 x_k y_k) 2^k (mod 2^n)`. -/
theorem int_xor_modEq_sum (x y : ℤ) (n : ℕ) :
    Int.xor x y ≡ ∑ k ∈ Finset.range n,
      (((Int.testBit x k).toNat : ℤ) + ((Int.testBit y k).toNat : ℤ) -
        2 * ((Int.testBit x k).toNat : ℤ) * ((Int.testBit y k).toNat : ℤ)) * (2 : ℤ) ^ k
      [ZMOD (2 : ℤ) ^ n] := by
  have h := int_modEq_sum_testBit (Int.xor x y) n
  have heq :
      (∑ k ∈ Finset.range n, ((Int.testBit (Int.xor x y) k).toNat : ℤ) * (2 : ℤ) ^ k) =
        ∑ k ∈ Finset.range n,
          (((Int.testBit x k).toNat : ℤ) + ((Int.testBit y k).toNat : ℤ) -
            2 * ((Int.testBit x k).toNat : ℤ) * ((Int.testBit y k).toNat : ℤ)) * (2 : ℤ) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.testBit_lxor, xor_toNat_eq_add_sub_two_mul]
  rwa [heq] at h

/-- Bitwise complement satisfies `~x = -1 ⊕ x` (`main.tex`, line 160). -/
theorem int_lnot_eq_neg_one_xor (x : ℤ) : Int.lnot x = Int.xor (-1) x := by
  apply int_eq_of_testBit_eq
  intro k
  rw [Int.testBit_lnot, Int.testBit_lxor]
  have hneg1 : Int.testBit (-1 : ℤ) k = true := by
    change (!Nat.testBit 0 k) = true
    simp
  rw [hneg1, Bool.true_xor]

/-- Bitwise complement satisfies `~x = -1 - x` (`main.tex`, line 160). -/
theorem int_lnot_eq_neg_one_sub (x : ℤ) : Int.lnot x = -1 - x := by
  cases x with
  | ofNat m =>
    change Int.negSucc m = -1 - (m : ℤ)
    omega
  | negSucc m =>
    change (m : ℤ) = -1 - Int.negSucc m
    omega

/-! ### Section 2.1–2.2: Integer carries, ripple-carry recurrence, and Equation `eq:carryneg` -/

/-- The algebraic carry word of an addition `x + d + c₀`:
`carry(x, d, c₀) = x ⊕ d ⊕ (x + d + c₀)` (`main.tex`, line 177). -/
def carryInt (x d c₀ : ℤ) : ℤ :=
  Int.xor (Int.xor x d) (x + d + c₀)

/-- **Equation `eq:carryneg`** (`main.tex`, lines 219–230):
the carries generated when computing `x' = x + d + c₀` are reproduced identically by adding the
same offset `d` and carry-in `c₀` into the bitwise complement `~x'`. -/
theorem carryInt_compl_add (x d c₀ : ℤ) :
    carryInt (Int.lnot (x + d + c₀)) d c₀ = carryInt x d c₀ := by
  unfold carryInt
  have h1 : Int.lnot (x + d + c₀) + d + c₀ = Int.lnot x := by
    rw [int_lnot_eq_neg_one_sub, int_lnot_eq_neg_one_sub]
    ring
  rw [h1]
  apply int_eq_of_testBit_eq
  intro k
  simp only [Int.testBit_lxor, Int.testBit_lnot]
  cases Int.testBit x k <;> cases Int.testBit d k <;> cases Int.testBit (x + d + c₀) k <;> rfl

/-- The ripple-carry recurrence `c₀` given, `c_{k+1} = maj(x_k, d_k, c_k)`
(`main.tex`, lines 206–210). -/
def carryBit (x d : ℕ → Bool) (c₀ : Bool) : ℕ → Bool
  | 0 => c₀
  | k + 1 => maj (x k) (d k) (carryBit x d c₀ k)

@[simp]
theorem carryBit_zero (x d : ℕ → Bool) (c₀ : Bool) : carryBit x d c₀ 0 = c₀ := by
  rfl

@[simp]
theorem carryBit_succ (x d : ℕ → Bool) (c₀ : Bool) (k : ℕ) :
    carryBit x d c₀ (k + 1) = maj (x k) (d k) (carryBit x d c₀ k) := by
  rfl

/-- `carryBit` at index `k` depends only on the input bits at indices strictly below `k`. -/
theorem carryBit_congr {x₁ x₂ d₁ d₂ : ℕ → Bool} {c₀ : Bool} {k : ℕ}
    (hx : ∀ i < k, x₁ i = x₂ i) (hd : ∀ i < k, d₁ i = d₂ i) :
    carryBit x₁ d₁ c₀ k = carryBit x₂ d₂ c₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [carryBit_succ]
    rw [hx k (Nat.lt_succ_self k), hd k (Nat.lt_succ_self k),
      ih (fun i hi => hx i (Nat.lt_succ_of_lt hi)) (fun i hi => hd i (Nat.lt_succ_of_lt hi))]

private theorem int_add_carry_ediv_eq (x d : ℤ) (c₀ : Bool) (k : ℕ) :
    (x + d + (c₀.toNat : ℤ)) / (2 : ℤ) ^ k =
      x / (2 : ℤ) ^ k + d / (2 : ℤ) ^ k +
        ((carryBit (Int.testBit x) (Int.testBit d) c₀ k).toNat : ℤ) := by
  induction k with
  | zero =>
    simp [carryBit]
  | succ k ih =>
    have hdiv2 (z : ℤ) : z / (2 : ℤ) ^ (k + 1) = (z / (2 : ℤ) ^ k) / 2 := by
      have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := by ring
      rw [hpow, Int.ediv_ediv_of_nonneg (by positivity)]
    rw [hdiv2 (x + d + (c₀.toNat : ℤ)), hdiv2 x, hdiv2 d, ih, carryBit_succ]
    set c := carryBit (Int.testBit x) (Int.testBit d) c₀ k
    have hax := int_testBit_toNat_eq_emod x k
    have hbd := int_testBit_toNat_eq_emod d k
    have hmaj : ((maj (Int.testBit x k) (Int.testBit d k) c).toNat : ℤ) =
        (((Int.testBit x k).toNat : ℤ) + ((Int.testBit d k).toNat : ℤ) + (c.toNat : ℤ)) / 2 := by
      rw [maj_toNat_eq_div_two]
      norm_cast
    rw [hmaj, hax, hbd]
    have hc : (c.toNat : ℤ) = 0 ∨ (c.toNat : ℤ) = 1 := by cases c <;> simp
    rcases hc with hc0 | hc1 <;> omega

/-- Sum bit identity (`main.tex`, line 212):
the `k`-th bit of `x + d + c₀` is `x_k ⊕ d_k ⊕ c_k`. -/
theorem int_add_testBit_eq_xor (x d : ℤ) (c₀ : Bool) (k : ℕ) :
    Int.testBit (x + d + (c₀.toNat : ℤ)) k =
      (Int.testBit x k ^^ Int.testBit d k ^^ carryBit (Int.testBit x) (Int.testBit d) c₀ k) := by
  have hdiv := int_add_carry_ediv_eq x d c₀ k
  rw [int_testBit_eq_ediv_mod, hdiv]
  have hax := int_testBit_toNat_eq_emod x k
  have hbd := int_testBit_toNat_eq_emod d k
  have hmod :
      (x / (2 : ℤ) ^ k + d / (2 : ℤ) ^ k +
        ((carryBit (Int.testBit x) (Int.testBit d) c₀ k).toNat : ℤ)) % 2 =
        (((Int.testBit x k).toNat : ℤ) + ((Int.testBit d k).toNat : ℤ) +
          ((carryBit (Int.testBit x) (Int.testBit d) c₀ k).toNat : ℤ)) % 2 := by
    rw [hax, hbd]
    omega
  rw [hmod]
  cases Int.testBit x k <;> cases Int.testBit d k <;>
    cases carryBit (Int.testBit x) (Int.testBit d) c₀ k <;> decide

/-- Equivalence of the algebraic carry word `carryInt x d c₀` (`main.tex`, line 177) with the
ripple-carry recurrence `carryBit` (`main.tex`, line 209). -/
theorem carryInt_testBit_eq_carryBit (x d : ℤ) (c₀ : Bool) (k : ℕ) :
    Int.testBit (carryInt x d (c₀.toNat : ℤ)) k =
      carryBit (Int.testBit x) (Int.testBit d) c₀ k := by
  rw [carryInt, Int.testBit_lxor, Int.testBit_lxor, int_add_testBit_eq_xor]
  cases Int.testBit x k <;> cases Int.testBit d k <;>
    cases carryBit (Int.testBit x) (Int.testBit d) c₀ k <;> rfl

/-- Uncomputing an input bit from the sum bit, offset bit, and carry bit (`main.tex`, line 213):
`x_k = x'_k ⊕ d_k ⊕ c_k`. -/
theorem uncompute_input_bit (x d : ℤ) (c₀ : Bool) (k : ℕ) :
    Int.testBit x k =
      (Int.testBit (x + d + (c₀.toNat : ℤ)) k ^^ Int.testBit d k ^^
        carryBit (Int.testBit x) (Int.testBit d) c₀ k) := by
  rw [int_add_testBit_eq_xor]
  cases Int.testBit x k <;> cases Int.testBit d k <;>
    cases carryBit (Int.testBit x) (Int.testBit d) c₀ k <;> rfl

/-! ### Finite `n`-bit registers and modular carry-complement symmetry -/

/-- Zero-extension of an `n`-bit string `Fin n → Bool` to `ℕ → Bool`. -/
def padBits {n : ℕ} (x : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n then x ⟨k, h⟩ else false

@[simp]
theorem padBits_of_lt {n : ℕ} (x : Fin n → Bool) {k : ℕ} (h : k < n) :
    padBits x k = x ⟨k, h⟩ := by
  simp [padBits, h]

@[simp]
theorem padBits_of_ge {n : ℕ} (x : Fin n → Bool) {k : ℕ} (h : n ≤ k) :
    padBits x k = false := by
  simp [padBits, Nat.not_lt.mpr h]

/-- Little-endian natural number encoded by an `n`-bit string `x : Fin n → Bool`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (x i).toNat * 2 ^ i.val

/-- The all-zero `n`-bit string encodes `0`. -/
theorem bitsToNat_false (n : ℕ) : bitsToNat (fun _ : Fin n => false) = 0 := by
  simp [bitsToNat]

/-- Little-endian `n`-bit string of `v mod 2^n`. -/
def natToBits (n : ℕ) (v : ℕ) : Fin n → Bool :=
  fun i => v.testBit i.val

theorem natToBits_apply (n v : ℕ) (i : Fin n) : natToBits n v i = v.testBit i.val := by
  rfl

/-- `bitsToNat x < 2 ^ n` for every `n`-bit string `x`. -/
theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero =>
    simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.castSucc.val < 2 ^ n :=
      ih (fun i => x i.castSucc)
    have hlast : (x (Fin.last n)).toNat ≤ 1 := by cases x (Fin.last n) <;> decide
    have hmul : (x (Fin.last n)).toNat * 2 ^ n ≤ 2 ^ n := by
      simpa using Nat.mul_le_mul_right (2 ^ n) hlast
    simp only [Fin.val_last]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Bit extraction from `bitsToNat x` recovers `padBits x`. -/
theorem testBit_bitsToNat {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    (bitsToNat x).testBit k = padBits x k := by
  induction n generalizing k with
  | zero =>
    simp [bitsToNat, padBits]
  | succ n ih =>
    have hsplit : bitsToNat x =
        bitsToNat (fun i : Fin n => x i.castSucc) + (x (Fin.last n)).toNat * 2 ^ n := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      rfl
    have hlt := bitsToNat_lt (fun i : Fin n => x i.castSucc)
    rw [hsplit]
    by_cases hk : k < n
    · have h1 : (bitsToNat (fun i : Fin n => x i.castSucc) +
          (x (Fin.last n)).toNat * 2 ^ n).testBit k =
          (bitsToNat (fun i : Fin n => x i.castSucc)).testBit k := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
        have heven : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := heven
        have hdiv :
            (bitsToNat (fun i : Fin n => x i.castSucc) + (x (Fin.last n)).toNat * 2 ^ n) / 2 ^ k =
              bitsToNat (fun i : Fin n => x i.castSucc) / 2 ^ k +
                2 * ((x (Fin.last n)).toNat * m) := by
          have hmul : (x (Fin.last n)).toNat * 2 ^ n =
              2 ^ k * (2 * ((x (Fin.last n)).toNat * m)) := by
            rw [hpow, hm]
            ring
          rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
        rw [hdiv, Nat.add_mul_mod_self_left]
      rw [h1, ih, padBits_of_lt _ hk, padBits_of_lt _ (Nat.lt_succ_of_lt hk)]
      rfl
    · by_cases hkn : k = n
      · subst hkn
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hlt, Nat.zero_add, padBits_of_lt _ (Nat.lt_succ_self k)]
        have hlast : x ⟨k, Nat.lt_succ_self k⟩ = x (Fin.last k) := rfl
        rw [hlast]
        cases x (Fin.last k) <;> rfl
      · have hgt : n < k := by omega
        have hlt2 : bitsToNat (fun i : Fin n => x i.castSucc) +
            (x (Fin.last n)).toNat * 2 ^ n < 2 ^ k := by
          have hb : (x (Fin.last n)).toNat ≤ 1 := by cases x (Fin.last n) <;> decide
          have hmul : (x (Fin.last n)).toNat * 2 ^ n ≤ 2 ^ n := by
            simpa using Nat.mul_le_mul_right (2 ^ n) hb
          have hpow : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
          have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        rw [Nat.testBit_lt_two_pow hlt2, padBits_of_ge _ (by omega)]

/-- Round-trip `natToBits n (bitsToNat x) = x`. -/
theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits n (bitsToNat x) = x := by
  funext i
  rw [natToBits_apply, testBit_bitsToNat, padBits_of_lt _ i.isLt]

/-- Round-trip `bitsToNat (natToBits n v) = v % 2 ^ n`. -/
theorem bitsToNat_natToBits (n v : ℕ) :
    bitsToNat (natToBits n v) = v % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToNat, Nat.testBit_mod_two_pow]
  by_cases hk : k < n
  · simp [hk, natToBits_apply]
  · simp [hk, Nat.le_of_not_lt hk]

/-- Bitwise complement on an `n`-bit string. -/
def complBits {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

theorem complBits_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    complBits x i = !(x i) := by
  rfl

@[simp]
theorem complBits_complBits {n : ℕ} (x : Fin n → Bool) :
    complBits (complBits x) = x := by
  funext i
  simp [complBits]

/-- `n`-bit modular addition with carry-in: `(x + d + c₀) mod 2^n` on `Fin n → Bool`. -/
def addBits {n : ℕ} (x d : Fin n → Bool) (c₀ : Bool) : Fin n → Bool :=
  fun i => x i ^^ d i ^^ carryBit (padBits x) (padBits d) c₀ i.val

/-- Pointwise formula for `addBits`. -/
theorem addBits_apply {n : ℕ} (x d : Fin n → Bool) (c₀ : Bool) (i : Fin n) :
    addBits x d c₀ i = (x i ^^ d i ^^ carryBit (padBits x) (padBits d) c₀ i.val) := by
  rfl

/-- `addBits x d c₀` encodes `(bitsToNat x + bitsToNat d + c₀.toNat) % 2^n`. -/
theorem bitsToNat_addBits {n : ℕ} (x d : Fin n → Bool) (c₀ : Bool) :
    bitsToNat (addBits x d c₀) = (bitsToNat x + bitsToNat d + c₀.toNat) % 2 ^ n := by
  have heq : addBits x d c₀ = natToBits n (bitsToNat x + bitsToNat d + c₀.toNat) := by
    funext i
    rw [natToBits_apply, addBits]
    have hcast : Int.testBit ((bitsToNat x + bitsToNat d + c₀.toNat : ℕ) : ℤ) i.val =
        (bitsToNat x + bitsToNat d + c₀.toNat).testBit i.val := rfl
    rw [← hcast]
    have hz : ((bitsToNat x + bitsToNat d + c₀.toNat : ℕ) : ℤ) =
        (bitsToNat x : ℤ) + (bitsToNat d : ℤ) + (c₀.toNat : ℤ) := by push_cast; rfl
    rw [hz, int_add_testBit_eq_xor]
    have hfunx : Int.testBit (bitsToNat x : ℤ) = padBits x := funext fun k =>
      testBit_bitsToNat x k
    have hfund : Int.testBit (bitsToNat d : ℤ) = padBits d := funext fun k =>
      testBit_bitsToNat d k
    rw [hfunx, hfund, padBits_of_lt _ i.isLt, padBits_of_lt _ i.isLt]
  rw [heq, bitsToNat_natToBits]

/-- The top carry-out `carryBit (padBits x) (padBits d) c₀ n` equals the overflow bit
`(bitsToNat x + bitsToNat d + c₀.toNat) / 2^n`. -/
theorem carryBit_top_toNat_eq_div {n : ℕ} (x d : Fin n → Bool) (c₀ : Bool) :
    (carryBit (padBits x) (padBits d) c₀ n).toNat =
      (bitsToNat x + bitsToNat d + c₀.toNat) / 2 ^ n := by
  have hdiv := int_add_carry_ediv_eq (bitsToNat x : ℤ) (bitsToNat d : ℤ) c₀ n
  have hx0 : (bitsToNat x : ℤ) / (2 : ℤ) ^ n = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast bitsToNat_lt x)
  have hd0 : (bitsToNat d : ℤ) / (2 : ℤ) ^ n = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast bitsToNat_lt d)
  have hfunx : Int.testBit (bitsToNat x : ℤ) = padBits x := funext fun k =>
    testBit_bitsToNat x k
  have hfund : Int.testBit (bitsToNat d : ℤ) = padBits d := funext fun k =>
    testBit_bitsToNat d k
  rw [hx0, hd0, hfunx, hfund, zero_add, zero_add] at hdiv
  have hcast :
      (((bitsToNat x + bitsToNat d + c₀.toNat) / 2 ^ n : ℕ) : ℤ) =
        ((bitsToNat x : ℤ) + (bitsToNat d : ℤ) + (c₀.toNat : ℤ)) / (2 : ℤ) ^ n := by
    norm_cast
  omega

/-- **Finite `n`-bit modular carry-complement symmetry** (corollary of Equation `eq:carryneg`,
`main.tex`, lines 219–230): for `x' = addBits x d c₀`, adding `d` and `c₀` into the `n`-bit
complement `complBits x'` reproduces every carry bit `c_k` for all `k ≤ n` (including the
carry-out `k = n`). -/
theorem carryBit_compl_addBits {n : ℕ} (x d : Fin n → Bool) (c₀ : Bool) {k : ℕ} (hk : k ≤ n) :
    carryBit (padBits (complBits (addBits x d c₀))) (padBits d) c₀ k =
      carryBit (padBits x) (padBits d) c₀ k := by
  set X : ℤ := (bitsToNat x : ℤ)
  set D : ℤ := (bitsToNat d : ℤ)
  have hfunx : Int.testBit X = padBits x := funext fun j => testBit_bitsToNat x j
  have hfund : Int.testBit D = padBits d := funext fun j => testBit_bitsToNat d j
  have hneg := congrArg (fun z => Int.testBit z k) (carryInt_compl_add X D (c₀.toNat : ℤ))
  rw [carryInt_testBit_eq_carryBit, carryInt_testBit_eq_carryBit, hfunx, hfund] at hneg
  rw [← hneg]
  refine carryBit_congr (fun i hi => ?_) (fun _ _ => rfl)
  have hin : i < n := lt_of_lt_of_le hi hk
  rw [padBits_of_lt _ hin, complBits_apply, addBits, Int.testBit_lnot,
    int_add_testBit_eq_xor, hfunx, hfund, padBits_of_lt _ hin, padBits_of_lt _ hin]

/-- `addBits` is a bijection on `Fin n → Bool` (its inverse is subtracting `d + c₀` mod `2^n`). -/
theorem addBits_injective {n : ℕ} (d : Fin n → Bool) (c₀ : Bool) :
    Function.Injective (fun x : Fin n → Bool => addBits x d c₀) := by
  intro x₁ x₂ h
  have hnat := congrArg bitsToNat h
  rw [bitsToNat_addBits, bitsToNat_addBits] at hnat
  have h1 := bitsToNat_lt x₁
  have h2 := bitsToNat_lt x₂
  have hmod : bitsToNat x₁ % 2 ^ n = bitsToNat x₂ % 2 ^ n := by
    have hdiff : (bitsToNat x₁ + (bitsToNat d + c₀.toNat)) % 2 ^ n =
        (bitsToNat x₂ + (bitsToNat d + c₀.toNat)) % 2 ^ n := by
      simpa [Nat.add_assoc] using hnat
    have hz : ((bitsToNat x₁ : ℤ) + (bitsToNat d + c₀.toNat : ℕ)) ≡
        ((bitsToNat x₂ : ℤ) + (bitsToNat d + c₀.toNat : ℕ)) [ZMOD (2 ^ n : ℕ)] := by
      rw [Int.ModEq]
      exact_mod_cast hdiff
    have hz2 : (bitsToNat x₁ : ℤ) ≡ (bitsToNat x₂ : ℤ) [ZMOD (2 ^ n : ℕ)] :=
      Int.ModEq.add_right_cancel' _ hz
    rw [Int.ModEq] at hz2
    exact_mod_cast hz2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  rw [← natToBits_bitsToNat x₁, ← natToBits_bitsToNat x₂, hmod]

/-- Splitting an `n₁ + n₂`-bit addition into its bottom `n₁` bits and top `n₂` bits:
the carry into bit `n₁ + j` of the full addition equals the `j`-th carry of the top addition
whose carry-in is the carry-out `c_{n₁}` of the bottom addition. -/
theorem carryBit_add {n₁ n₂ : ℕ} (x d : Fin (n₁ + n₂) → Bool) (c₀ : Bool) (j : ℕ) :
    carryBit (padBits x) (padBits d) c₀ (n₁ + j) =
      carryBit
        (padBits (fun i : Fin n₂ => x ⟨n₁ + i.val, by omega⟩))
        (padBits (fun i : Fin n₂ => d ⟨n₁ + i.val, by omega⟩))
        (carryBit
          (padBits (fun i : Fin n₁ => x ⟨i.val, by omega⟩))
          (padBits (fun i : Fin n₁ => d ⟨i.val, by omega⟩))
          c₀ n₁) j := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, carryBit_zero]
    exact carryBit_congr
      (fun i hi => by rw [padBits_of_lt _ (by omega), padBits_of_lt _ hi])
      (fun i hi => by rw [padBits_of_lt _ (by omega), padBits_of_lt _ hi])
  | succ j ih =>
    rw [show n₁ + (j + 1) = (n₁ + j) + 1 by omega, carryBit_succ, carryBit_succ, ih]
    by_cases hj : j < n₂
    · rw [padBits_of_lt _ (by omega), padBits_of_lt _ (by omega),
        padBits_of_lt _ hj, padBits_of_lt _ hj]
    · rw [padBits_of_ge _ (by omega), padBits_of_ge _ (by omega),
        padBits_of_ge _ (by omega), padBits_of_ge _ (by omega)]

end Papers.arxiv_2507_23079
