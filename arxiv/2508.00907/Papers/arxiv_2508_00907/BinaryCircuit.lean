module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import PaperLib.Data.Nat.BinaryProduct
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Binary Arithmetic Circuits and Deterministic Finite-Alphabet Circuits

Formalization of Section 3.1 of *Prime Factorization Equation from a Tensor Network Perspective*
(`arXiv:2508.00907`), together with a general topologically ordered deterministic finite-alphabet
circuit model (`DetGate`, `DetCircuit`) instantiated on the shift-and-add binary multiplier
`mulCircuit`.

## Main declarations

- `Papers.arxiv_2508_00907.bitsToNat`, `Papers.arxiv_2508_00907.natToBits`: fixed-width
  little-endian binary vector conversions with `@[simp]` lemmas `bitsToNat_lt`,
  `testBit_bitsToNat`, `bitsToNat_natToBits`, and `natToBits_bitsToNat`.
- `Papers.arxiv_2508_00907.fullAdderSum`, `Papers.arxiv_2508_00907.fullAdderCarry`,
  `Papers.arxiv_2508_00907.two_mul_fullAdderCarry_add_sum`: full-adder Boolean logic and its
  positional arithmetic invariant.
- `Papers.arxiv_2508_00907.rippleAdderCarry`, `Papers.arxiv_2508_00907.rippleAdderBit`,
  `Papers.arxiv_2508_00907.rippleAdder_prefix_invariant`,
  `Papers.arxiv_2508_00907.rippleAdder_mod_two_pow`,
  `Papers.arxiv_2508_00907.rippleAdder_exact`,
  `Papers.arxiv_2508_00907.rippleAdder_example_7_6`: ripple-carry addition invariant, modular and
  exact addition theorems, and the $7 + 6$ example.
- `Papers.arxiv_2508_00907.modMulFold`, `Papers.arxiv_2508_00907.modMulFold_eq_mul_mod`,
  `Papers.arxiv_2508_00907.two_pow_mul_mod_two_pow`: iterative modular binary multiplication
  and shift-truncation identity.
- `Papers.arxiv_2508_00907.partialProductSum`,
  `Papers.arxiv_2508_00907.partialProductSum_eq_sum`,
  `Papers.arxiv_2508_00907.partialProductSum_eq_mul_mod`,
  `Papers.arxiv_2508_00907.partialProductSum_eq_mul`: partial-product accumulator recurrence for
  two-input binary multiplication.
- `Papers.arxiv_2508_00907.StageWire`, `Papers.arxiv_2508_00907.TotalWire`,
  `Papers.arxiv_2508_00907.DetGate`, `Papers.arxiv_2508_00907.DetCircuit`,
  `Papers.arxiv_2508_00907.DetCircuit.gateVal`, `Papers.arxiv_2508_00907.DetCircuit.eval`,
  `Papers.arxiv_2508_00907.DetCircuit.IsCompatible`,
  `Papers.arxiv_2508_00907.DetCircuit.existsUnique_compatible_iff`,
  `Papers.arxiv_2508_00907.DetCircuit.card_compatible_eq_ite`,
  `Papers.arxiv_2508_00907.DetCircuit.card_compatible_internal_eq_ite`: deterministic
  finite-alphabet straight-line circuits and unique-assignment characterization.
- `Papers.arxiv_2508_00907.boolToFin2`, `Papers.arxiv_2508_00907.fin2ToBool`,
  `Papers.arxiv_2508_00907.concatBits`, `Papers.arxiv_2508_00907.mulCircuit`,
  `Papers.arxiv_2508_00907.mulCircuit_outWire_injective`,
  `Papers.arxiv_2508_00907.mulCircuit_eval_eq_mul`,
  `Papers.arxiv_2508_00907.mulCircuit_example_3_5`: explicit shift-and-add gate-level binary
  multiplication circuit, correctness proof, and concrete evaluation witness.

## Source correspondence

- Section 3.1 ("Logical Circuit") — `bitsToNat`, `natToBits`.
- Section 3.1.1 ("Binary addition") — `fullAdderSum`, `fullAdderCarry`, `rippleAdderCarry`,
  `rippleAdderBit`, `rippleAdder_prefix_invariant`, `rippleAdder_mod_two_pow`, `rippleAdder_exact`,
  `rippleAdder_example_7_6`.
- Section 3.1.2 ("Modular binary multiplication", Eq. 3) — `modMulFold`, `modMulFold_eq_mul_mod`,
  `two_pow_mul_mod_two_pow`, `two_pow_mul_mod_two_pow_example`.
- Section 3.1.3 ("Binary multiplication of two numbers", Eq. 4) — `partialProductSum`,
  `partialProductSum_eq_sum`, `partialProductSum_eq_mul_mod`, `partialProductSum_eq_mul`,
  `mulCircuit`, `mulCircuit_eval_eq_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00907

/-! ### Bit-Vector Conversions -/

/-- Natural number represented in little-endian base $2$ by a $W$-bit Boolean vector. -/
def bitsToNat {W : ℕ} (v : Fin W → Bool) : ℕ :=
  ∑ i : Fin W, if v i then 2 ^ (i : ℕ) else 0

/-- Definitional unfolding lemma for `bitsToNat`. -/
lemma bitsToNat_def {W : ℕ} (v : Fin W → Bool) :
    bitsToNat v = ∑ i : Fin W, if v i then 2 ^ (i : ℕ) else 0 := rfl

/-- Little-endian $W$-bit Boolean vector of a natural number $N$ (modulo $2^W$). -/
def natToBits (W N : ℕ) : Fin W → Bool := fun i ↦ N.testBit (i : ℕ)

/-- Definitional unfolding lemma for `natToBits`. -/
lemma natToBits_def (W N : ℕ) : natToBits W N = fun i : Fin W ↦ N.testBit (i : ℕ) := rfl

@[simp, grind =] lemma natToBits_apply (W N : ℕ) (i : Fin W) :
    natToBits W N i = N.testBit (i : ℕ) := rfl

/-- The zero bit vector represents $0$. -/
@[simp, grind =] theorem bitsToNat_zero {W : ℕ} :
    bitsToNat (fun _ : Fin W ↦ false) = 0 := by simp [bitsToNat_def]

/-- Any $W$-bit natural number representation is strictly less than $2^W$. -/
@[simp] theorem bitsToNat_lt {W : ℕ} (v : Fin W → Bool) : bitsToNat v < 2 ^ W := by
  rw [bitsToNat_def, show ∑ i : Fin W, (if v i then 2 ^ (i : ℕ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin W ↦ v i = true), 2 ^ (i : ℕ) by
    rw [Finset.sum_filter]]
  exact Nat.sum_fin_two_pow_lt _

/-- Bit `k` of `bitsToNat v` equals `v ⟨k, hk⟩` for `k < W`, and `false` otherwise. -/
@[simp, grind =] theorem testBit_bitsToNat {W : ℕ} (v : Fin W → Bool) (k : ℕ) :
    (bitsToNat v).testBit k = if h : k < W then v ⟨k, h⟩ else false := by
  rw [bitsToNat_def, show ∑ i : Fin W, (if v i then 2 ^ (i : ℕ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin W ↦ v i = true), 2 ^ (i : ℕ) by
    rw [Finset.sum_filter]]
  have hmap : ∑ i ∈ Finset.univ.filter (fun i : Fin W ↦ v i = true), 2 ^ (i : ℕ) =
      ∑ m ∈ (Finset.univ.filter (fun i : Fin W ↦ v i = true)).map Fin.valEmbedding, 2 ^ m := by
    rw [Finset.sum_map]; rfl
  rw [hmap, Nat.testBit_sum_two_pow]
  by_cases hk : k < W
  · simp only [hk, ↓reduceDIte]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨a, ha, hval⟩ ↦ by subst hval; exact ha, fun hv ↦ ⟨⟨k, hk⟩, hv, rfl⟩⟩
  · simp only [hk, ↓reduceDIte, decide_eq_false_iff_not, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.valEmbedding_apply, not_exists, not_and]
    intro i _ hi; exact hk (hi ▸ i.isLt)

/-- Bit `(i : ℕ)` of `bitsToNat v` is `v i`. -/
theorem testBit_bitsToNat_fin {W : ℕ} (v : Fin W → Bool) (i : Fin W) :
    (bitsToNat v).testBit (i : ℕ) = v i := by simp

/-- Converting `natToBits W N` back to `ℕ` yields `N % 2 ^ W`. -/
@[simp, grind =] theorem bitsToNat_natToBits (W N : ℕ) :
    bitsToNat (natToBits W N) = N % 2 ^ W := by
  apply Nat.eq_of_testBit_eq
  intro k; rw [testBit_bitsToNat, Nat.testBit_mod_two_pow]
  by_cases hk : k < W <;> simp [hk]

/-- When `N < 2 ^ W`, `bitsToNat (natToBits W N) = N`. -/
theorem bitsToNat_natToBits_of_lt {W N : ℕ} (hN : N < 2 ^ W) :
    bitsToNat (natToBits W N) = N := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hN]

/-- Extracting `W` bits from `bitsToNat v` recovers `v`. -/
@[simp, grind =] theorem natToBits_bitsToNat {W : ℕ} (v : Fin W → Bool) :
    natToBits W (bitsToNat v) = v := by
  funext i; rw [natToBits_apply, testBit_bitsToNat_fin]

/-- `bitsToNat` is injective on `Fin W → Bool`. -/
theorem bitsToNat_injective {W : ℕ} : Function.Injective (@bitsToNat W) := by
  intro u v huv; rw [← natToBits_bitsToNat u, ← natToBits_bitsToNat v, huv]

/-- Rewriting `bitsToNat` of an unrestricted sequence as a `Finset.range` sum. -/
theorem bitsToNat_eq_sum_range (W : ℕ) (f : ℕ → Bool) :
    bitsToNat (fun i : Fin W ↦ f (i : ℕ)) = ∑ j ∈ Finset.range W, if f j then 2 ^ j else 0 := by
  rw [bitsToNat_def, Fin.sum_univ_eq_sum_range (fun j ↦ if f j then 2 ^ j else 0) W]

/-- Padding a bit vector with leading `false` bits preserves its numerical value. -/
theorem bitsToNat_pad {W n : ℕ} (hle : n ≤ W) (v : Fin n → Bool) :
    bitsToNat (fun i : Fin W ↦ if h : (i : ℕ) < n then v ⟨i, h⟩ else false) = bitsToNat v := by
  apply Nat.eq_of_testBit_eq
  intro k; rw [testBit_bitsToNat, testBit_bitsToNat]
  by_cases hk : k < n
  · simp [hk, lt_of_lt_of_le hk hle]
  · simp [hk]

/-- Bits of `N` at positions `i` with `N < 2 ^ i` are `false` (zero padding). -/
theorem natToBits_eq_false_of_lt {W N : ℕ} {i : Fin W} (hN : N < 2 ^ (i : ℕ)) :
    natToBits W N i = false := by
  rw [natToBits_apply]; exact Nat.testBit_lt_two_pow hN

/-! ### Full-Adder and Ripple-Carry Binary Addition -/

/-- Full-adder sum bit $c \oplus x \oplus y$. -/
def fullAdderSum (c x y : Bool) : Bool := xor c (xor x y)

/-- Definitional unfolding lemma for `fullAdderSum`. -/
lemma fullAdderSum_def (c x y : Bool) : fullAdderSum c x y = xor c (xor x y) := rfl

/-- Full-adder carry bit $(x \land y) \lor (c \land (x \lor y))$. -/
def fullAdderCarry (c x y : Bool) : Bool := (x && y) || (c && (x || y))

/-- Definitional unfolding lemma for `fullAdderCarry`. -/
lemma fullAdderCarry_def (c x y : Bool) :
    fullAdderCarry c x y = ((x && y) || (c && (x || y))) := rfl

/-- The full-adder carry bit equals $\lfloor (c + x + y) / 2 \rfloor$. -/
theorem fullAdderCarry_eq_div_two (c x y : Bool) :
    (if fullAdderCarry c x y then 1 else 0) =
      ((if c then 1 else 0) + (if x then 1 else 0) + (if y then 1 else 0)) / 2 := by
  cases c <;> cases x <;> cases y <;> rfl

/-- Arithmetic identity of the full adder: $2 \cdot \mathrm{carry} + \mathrm{sum} = c + x + y$. -/
theorem two_mul_fullAdderCarry_add_sum (c x y : Bool) :
    (if fullAdderCarry c x y then 2 else 0) + (if fullAdderSum c x y then 1 else 0) =
      (if c then 1 else 0) + (if x then 1 else 0) + (if y then 1 else 0) := by
  cases c <;> cases x <;> cases y <;> rfl

/-- Ripple-carry state entering bit position `k` when adding `p` and `q`. -/
def rippleAdderCarry (p q : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => fullAdderCarry (rippleAdderCarry p q k) (p.testBit k) (q.testBit k)

@[simp, grind =] theorem rippleAdderCarry_zero (p q : ℕ) : rippleAdderCarry p q 0 = false := rfl

@[simp, grind =] theorem rippleAdderCarry_succ (p q k : ℕ) :
    rippleAdderCarry p q (k + 1) =
      fullAdderCarry (rippleAdderCarry p q k) (p.testBit k) (q.testBit k) := rfl

/-- Output sum bit at position `k` of the ripple-carry adder for `p` and `q`. -/
def rippleAdderBit (p q k : ℕ) : Bool :=
  fullAdderSum (rippleAdderCarry p q k) (p.testBit k) (q.testBit k)

/-- Definitional unfolding lemma for `rippleAdderBit`. -/
lemma rippleAdderBit_def (p q k : ℕ) :
    rippleAdderBit p q k =
      fullAdderSum (rippleAdderCarry p q k) (p.testBit k) (q.testBit k) := rfl

private theorem mod_two_pow_succ (a k : ℕ) :
    a % 2 ^ (k + 1) = a % 2 ^ k + (if a.testBit k then 2 ^ k else 0) := by
  have hdiv : a / 2 ^ k % 2 = if a.testBit k then 1 else 0 := by
    have htb : a.testBit k = (a / 2 ^ k).testBit 0 := by rw [Nat.testBit_div_two_pow, Nat.zero_add]
    rw [htb, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hq : a / 2 ^ k = 2 * (a / 2 ^ k / 2) + a / 2 ^ k % 2 := (Nat.div_add_mod _ 2).symm
  have hdecom : a = 2 ^ (k + 1) * (a / 2 ^ k / 2) + (a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2)) := by
    calc a = 2 ^ k * (a / 2 ^ k) + a % 2 ^ k := (Nat.div_add_mod a (2 ^ k)).symm
      _ = 2 ^ k * (2 * (a / 2 ^ k / 2) + a / 2 ^ k % 2) + a % 2 ^ k := by conv_lhs => rw [hq]
      _ = 2 ^ (k + 1) * (a / 2 ^ k / 2) + (a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2)) := by
          rw [pow_succ]; ring
  have hlt : a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2) < 2 ^ (k + 1) := by
    have hr : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
    have hmod2 : a / 2 ^ k % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hm : 2 ^ k * (a / 2 ^ k % 2) ≤ 2 ^ k :=
      (Nat.mul_le_mul_left (2 ^ k) hmod2).trans_eq (Nat.mul_one _)
    rw [pow_succ]; omega
  conv_lhs => rw [hdecom]
  rw [Nat.add_comm (2 ^ (k + 1) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, hdiv]
  split_ifs <;> simp

/-- Prefix invariant of the ripple-carry adder at width $k$: the low $k$ sum bits plus the $k$-th
carry-out equal $p \bmod 2^k + q \bmod 2^k$. -/
theorem rippleAdder_prefix_invariant (p q k : ℕ) :
    (∑ j ∈ Finset.range k, if rippleAdderBit p q j then 2 ^ j else 0) +
        (if rippleAdderCarry p q k then 2 ^ k else 0) =
      p % 2 ^ k + q % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, rippleAdderCarry_succ, rippleAdderBit_def,
      mod_two_pow_succ p k, mod_two_pow_succ q k]
    have hbit := two_mul_fullAdderCarry_add_sum (rippleAdderCarry p q k) (p.testBit k) (q.testBit k)
    have hscale :
        (if fullAdderSum (rippleAdderCarry p q k) (p.testBit k) (q.testBit k) then 2 ^ k else 0) +
          (if fullAdderCarry (rippleAdderCarry p q k) (p.testBit k) (q.testBit k)
            then 2 ^ (k + 1) else 0) =
        ((if fullAdderCarry (rippleAdderCarry p q k) (p.testBit k) (q.testBit k) then 2 else 0) +
          (if fullAdderSum (rippleAdderCarry p q k) (p.testBit k) (q.testBit k) then 1 else 0)) *
          2 ^ k := by rw [pow_succ]; split_ifs <;> ring
    have hrhs :
        ((if rippleAdderCarry p q k then 1 else 0) + (if p.testBit k then 1 else 0) +
          (if q.testBit k then 1 else 0)) * 2 ^ k =
        (if rippleAdderCarry p q k then 2 ^ k else 0) +
          (if p.testBit k then 2 ^ k else 0) + (if q.testBit k then 2 ^ k else 0) := by
      split_ifs <;> ring
    calc _ = (∑ j ∈ Finset.range k, if rippleAdderBit p q j then 2 ^ j else 0) +
            (if rippleAdderCarry p q k then 2 ^ k else 0) +
            (if p.testBit k then 2 ^ k else 0) + (if q.testBit k then 2 ^ k else 0) := by
          rw [add_assoc (∑ j ∈ Finset.range k, _), hscale, hbit, hrhs]; ring
      _ = p % 2 ^ k + (if p.testBit k then 2 ^ k else 0) +
            (q % 2 ^ k + (if q.testBit k then 2 ^ k else 0)) := by rw [ih]; ring

/-- Neglecting the final carry yields modular binary addition $(p + q) \bmod 2^n$. -/
theorem rippleAdder_mod_two_pow (p q n : ℕ) :
    (∑ j ∈ Finset.range n, if rippleAdderBit p q j then 2 ^ j else 0) = (p + q) % 2 ^ n := by
  have hlt : ∑ j ∈ Finset.range n, (if rippleAdderBit p q j then 2 ^ j else 0) < 2 ^ n := by
    rw [← bitsToNat_eq_sum_range n _]; exact bitsToNat_lt _
  have hinv := congrArg (· % 2 ^ n) (rippleAdder_prefix_invariant p q n)
  have hcarry : (if rippleAdderCarry p q n then 2 ^ n else 0) % 2 ^ n = 0 := by
    split_ifs <;> simp
  rw [Nat.add_mod, hcarry, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt] at hinv
  rw [hinv, ← Nat.add_mod]

/-- Exact $n$-bit ripple-carry addition with final carry bit $c_n$ for $p, q < 2^n$. -/
theorem rippleAdder_exact {p q n : ℕ} (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    (∑ j ∈ Finset.range n, if rippleAdderBit p q j then 2 ^ j else 0) +
        (if rippleAdderCarry p q n then 2 ^ n else 0) = p + q := by
  rw [rippleAdder_prefix_invariant, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

/-- `bitsToNat` formulation of modular ripple-carry addition. -/
theorem bitsToNat_rippleAdder_mod (p q n : ℕ) :
    bitsToNat (fun j : Fin n ↦ rippleAdderBit p q j) = (p + q) % 2 ^ n := by
  rw [bitsToNat_eq_sum_range, rippleAdder_mod_two_pow]

/-- `bitsToNat` formulation of exact $(n + 1)$-bit ripple-carry addition for $p, q < 2^n$. -/
theorem bitsToNat_rippleAdder_exact {p q n : ℕ} (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    bitsToNat (fun j : Fin (n + 1) ↦
      if (j : ℕ) < n then rippleAdderBit p q j else rippleAdderCarry p q n) = p + q := by
  rw [bitsToNat_def, Fin.sum_univ_eq_sum_range
    (fun j ↦ if (if j < n then rippleAdderBit p q j else rippleAdderCarry p q n) then 2 ^ j else 0)
    (n + 1), Finset.sum_range_succ]
  have hlo : ∑ j ∈ Finset.range n, (if (if j < n then rippleAdderBit p q j else
        rippleAdderCarry p q n) then 2 ^ j else 0) =
      ∑ j ∈ Finset.range n, if rippleAdderBit p q j then 2 ^ j else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  rw [hlo]; simp only [lt_self_iff_false, ↓reduceIte]; exact rippleAdder_exact hp hq

/-- Verification of the $3$-bit addition example $p = 7$ ($111_2$) and $q = 6$ ($110_2$), yielding
$N_0 = 1, c_0 = 0, N_1 = 0, c_1 = 1, N_2 = 1, c_2 = 1 = N_3$, modular sum $5$, and exact sum $13$.
-/
theorem rippleAdder_example_7_6 :
    rippleAdderBit 7 6 0 = true ∧ rippleAdderCarry 7 6 1 = false ∧
      rippleAdderBit 7 6 1 = false ∧ rippleAdderCarry 7 6 2 = true ∧
      rippleAdderBit 7 6 2 = true ∧ rippleAdderCarry 7 6 3 = true ∧
      (∑ j ∈ Finset.range 3, if rippleAdderBit 7 6 j then 2 ^ j else 0) = (7 + 6) % 2 ^ 3 ∧
      (∑ j ∈ Finset.range 3, if rippleAdderBit 7 6 j then 2 ^ j else 0) +
        (if rippleAdderCarry 7 6 3 then 2 ^ 3 else 0) = 7 + 6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    rippleAdder_mod_two_pow 7 6 3, rippleAdder_exact (by omega) (by omega)⟩

/-! ### Modular Binary Multiplication -/

/-- Iterative modular multiplication fold accumulating $(2^k q \cdot p_k) \bmod 2^n$. -/
def modMulFold (n p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (modMulFold n p q k + (if p.testBit k then 2 ^ k * q else 0)) % 2 ^ n

@[simp, grind =] theorem modMulFold_zero (n p q : ℕ) : modMulFold n p q 0 = 0 := rfl

@[simp, grind =] theorem modMulFold_succ (n p q k : ℕ) :
    modMulFold n p q (k + 1) =
      (modMulFold n p q k + (if p.testBit k then 2 ^ k * q else 0)) % 2 ^ n := rfl

/-- Prefix invariant for `modMulFold`: after $k$ steps the accumulator equals
$(q \cdot (p \bmod 2^k)) \bmod 2^n$. -/
theorem modMulFold_eq_mul_mod_prefix (n p q k : ℕ) :
    modMulFold n p q k = (q * (p % 2 ^ k)) % 2 ^ n := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [modMulFold_succ, ih, Nat.mod_add_mod, mod_two_pow_succ p k, Nat.mul_add]
    congr 1; split_ifs <;> ring

/-- Completing all $n$ bits recovers $(q p) \bmod 2^n$. -/
theorem modMulFold_eq_mul_mod (n p q : ℕ) : modMulFold n p q n = (q * p) % 2 ^ n := by
  rw [modMulFold_eq_mul_mod_prefix, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Shift-truncation law for $k \le n$: $(2^k q) \bmod 2^n = (q \bmod 2^{n - k}) \cdot 2^k$. -/
theorem two_pow_mul_mod_two_pow {n k : ℕ} (hk : k ≤ n) (q : ℕ) :
    (2 ^ k * q) % 2 ^ n = (q % 2 ^ (n - k)) * 2 ^ k := by
  have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow, Nat.mul_mod_mul_left, Nat.mul_comm]

/-- Shift-truncation example $(2 \times 5) \bmod 2^3 = 2$. -/
theorem two_pow_mul_mod_two_pow_example : (2 * 5) % 2 ^ 3 = 2 :=
  (two_pow_mul_mod_two_pow (n := 3) (k := 1) (by omega) 5).trans (by decide)

/-! ### Partial-Sum Recurrence for Binary Multiplication -/

/-- Exact partial-product accumulator $b_k$ satisfying $b_0 = 0$ and
$b_{k+1} = b_k + 2^k q p_k$. -/
def partialProductSum (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => partialProductSum p q k + 2 ^ k * q * (if p.testBit k then 1 else 0)

@[simp, grind =] theorem partialProductSum_zero (p q : ℕ) : partialProductSum p q 0 = 0 := rfl

@[simp, grind =] theorem partialProductSum_succ (p q k : ℕ) :
    partialProductSum p q (k + 1) =
      partialProductSum p q k + 2 ^ k * q * (if p.testBit k then 1 else 0) := rfl

/-- Closed sum formula $b_k = \sum_{j=0}^{k-1} 2^j q p_j$. -/
theorem partialProductSum_eq_sum (p q k : ℕ) :
    partialProductSum p q k = ∑ j ∈ Finset.range k, 2 ^ j * q * (if p.testBit j then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialProductSum_succ, ih, Finset.sum_range_succ]

/-- Exact prefix product identity $b_k = q \cdot (p \bmod 2^k)$. -/
theorem partialProductSum_eq_mul_mod (p q k : ℕ) :
    partialProductSum p q k = q * (p % 2 ^ k) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [partialProductSum_succ, ih, mod_two_pow_succ p k, Nat.mul_add]; split_ifs <;> ring

/-- When $p < 2^k$, the partial-product accumulator equals the exact integer product $q p$. -/
theorem partialProductSum_eq_mul {p q k : ℕ} (hp : p < 2 ^ k) :
    partialProductSum p q k = q * p := by
  rw [partialProductSum_eq_mul_mod, Nat.mod_eq_of_lt hp]

/-! ### Deterministic Finite-Alphabet Circuits -/

/-- Wires visible at stage `k` of a straight-line circuit with `numIn` primary inputs and
`numGates` topologically ordered multi-output gates of arities `outArity`. -/
inductive StageWire (numIn numGates : ℕ) (outArity : Fin numGates → ℕ) (k : ℕ) : Type where
  | input (i : Fin numIn) : StageWire numIn numGates outArity k
  | gate (j : Fin numGates) (hj : (j : ℕ) < k) (s : Fin (outArity j)) :
      StageWire numIn numGates outArity k
  deriving DecidableEq

/-- Gate-output wire index `(j, s)` in a circuit with `numGates` gates. -/
abbrev GateWire (numGates : ℕ) (outArity : Fin numGates → ℕ) : Type :=
  (j : Fin numGates) × Fin (outArity j)

/-- Ambient wire type consisting of primary input wires and all gate output wires. -/
abbrev TotalWire (numIn numGates : ℕ) (outArity : Fin numGates → ℕ) : Type :=
  Fin numIn ⊕ GateWire numGates outArity

/-- Embedding of a stage-`k` wire into the ambient `TotalWire` type. -/
def StageWire.toTotalWire {numIn numGates : ℕ} {outArity : Fin numGates → ℕ} {k : ℕ} :
    StageWire numIn numGates outArity k → TotalWire numIn numGates outArity
  | .input i => .inl i
  | .gate j _ s => .inr ⟨j, s⟩

@[simp, grind =] lemma StageWire.toTotalWire_input {numIn numGates : ℕ}
    {outArity : Fin numGates → ℕ} {k : ℕ} (i : Fin numIn) :
    (StageWire.input i : StageWire numIn numGates outArity k).toTotalWire = .inl i := rfl

@[simp, grind =] lemma StageWire.toTotalWire_gate {numIn numGates : ℕ}
    {outArity : Fin numGates → ℕ} {k : ℕ} (j : Fin numGates) (hj : (j : ℕ) < k)
    (s : Fin (outArity j)) :
    (StageWire.gate j hj s : StageWire numIn numGates outArity k).toTotalWire = .inr ⟨j, s⟩ := rfl

/-- Finite-alphabet cardinality assigned to each wire in `TotalWire`. -/
def wireDim {numIn numGates : ℕ} {outArity : Fin numGates → ℕ}
    (inDim : Fin numIn → ℕ) (gateDim : (k : Fin numGates) → Fin (outArity k) → ℕ) :
    TotalWire numIn numGates outArity → ℕ
  | .inl i => inDim i
  | .inr ⟨j, s⟩ => gateDim j s

@[simp, grind =] lemma wireDim_inl {numIn numGates : ℕ} {outArity : Fin numGates → ℕ}
    (inDim : Fin numIn → ℕ) (gateDim : (k : Fin numGates) → Fin (outArity k) → ℕ)
    (i : Fin numIn) : wireDim inDim gateDim (.inl i) = inDim i := rfl

@[simp, grind =] lemma wireDim_inr {numIn numGates : ℕ} {outArity : Fin numGates → ℕ}
    (inDim : Fin numIn → ℕ) (gateDim : (k : Fin numGates) → Fin (outArity k) → ℕ)
    (j : Fin numGates) (s : Fin (outArity j)) :
    wireDim inDim gateDim (.inr ⟨j, s⟩) = gateDim j s := rfl

/-- Alphabet cardinality of a stage-`k` wire. -/
abbrev stageWireDim {numIn numGates : ℕ} (outArity : Fin numGates → ℕ)
    (inDim : Fin numIn → ℕ) (gateDim : (k : Fin numGates) → Fin (outArity k) → ℕ) (k : ℕ)
    (w : StageWire numIn numGates outArity k) : ℕ :=
  wireDim inDim gateDim w.toTotalWire

/-- A deterministic finite-alphabet gate reading `inArity` wires from `Wire` and computing
`outArity` outputs of dimensions `outDim`. -/
structure DetGate {Wire : Type} (dim : Wire → ℕ) (outArity : ℕ) (outDim : Fin outArity → ℕ) where
  /-- Number of input wires read by the gate. -/
  inArity : ℕ
  /-- Choice of input wires read by the gate. -/
  inWire : Fin inArity → Wire
  /-- Deterministic evaluation function mapping input wire values to output wire values. -/
  evalFn : ((r : Fin inArity) → Fin (dim (inWire r))) → ((s : Fin outArity) → Fin (outDim s))

namespace DetGate

/-- Compatibility of a local gate's output assignment `outAssign` with an ambient wire assignment
`inAssign` under `g.evalFn`. -/
def Compatible {Wire : Type} {dim : Wire → ℕ} {outArity : ℕ} {outDim : Fin outArity → ℕ}
    (g : DetGate dim outArity outDim) (inAssign : (w : Wire) → Fin (dim w))
    (outAssign : (s : Fin outArity) → Fin (outDim s)) : Prop :=
  ∀ s : Fin outArity, outAssign s = g.evalFn (fun r ↦ inAssign (g.inWire r)) s

/-- Decidable compatibility check for a finite-alphabet gate `g`. -/
instance instDecidableCompatible {Wire : Type} {dim : Wire → ℕ} {outArity : ℕ}
    {outDim : Fin outArity → ℕ} (g : DetGate dim outArity outDim)
    (inAssign : (w : Wire) → Fin (dim w)) (outAssign : (s : Fin outArity) → Fin (outDim s)) :
    Decidable (g.Compatible inAssign outAssign) :=
  Fintype.decidableForallFintype

/-- Definitional unfolding lemma for `DetGate.Compatible`. -/
lemma compatible_def {Wire : Type} {dim : Wire → ℕ} {outArity : ℕ} {outDim : Fin outArity → ℕ}
    (g : DetGate dim outArity outDim) (inAssign : (w : Wire) → Fin (dim w))
    (outAssign : (s : Fin outArity) → Fin (outDim s)) :
    g.Compatible inAssign outAssign =
      (∀ s : Fin outArity, outAssign s = g.evalFn (fun r ↦ inAssign (g.inWire r)) s) := rfl

/-- Characterization of `DetGate.Compatible` as equality of output wire functions. -/
theorem compatible_iff_eq {Wire : Type} {dim : Wire → ℕ} {outArity : ℕ}
    {outDim : Fin outArity → ℕ} (g : DetGate dim outArity outDim)
    (inAssign : (w : Wire) → Fin (dim w)) (outAssign : (s : Fin outArity) → Fin (outDim s)) :
    g.Compatible inAssign outAssign ↔ outAssign = g.evalFn (fun r ↦ inAssign (g.inWire r)) :=
  ⟨fun h ↦ funext h, fun h s ↦ congrFun h s⟩

end DetGate

/-- A topologically ordered straight-line deterministic finite-alphabet circuit. -/
structure DetCircuit where
  /-- Number of primary input wires. -/
  numIn : ℕ
  /-- Alphabet cardinality of each primary input wire. -/
  inDim : Fin numIn → ℕ
  /-- Number of topologically ordered gates. -/
  numGates : ℕ
  /-- Output arity of each gate. -/
  outArity : Fin numGates → ℕ
  /-- Alphabet cardinality of each gate output wire. -/
  gateDim : (k : Fin numGates) → Fin (outArity k) → ℕ
  /-- Topologically ordered gates indexed by `Fin numGates`. -/
  gates : (k : Fin numGates) →
    DetGate (stageWireDim outArity inDim gateDim k.1) (outArity k) (gateDim k)
  /-- Number of designated circuit output wires. -/
  numOut : ℕ
  /-- Mapping selecting the designated circuit output wires in `TotalWire`. -/
  outWire : Fin numOut → TotalWire numIn numGates outArity

namespace DetCircuit

/-- Gate-output wire type of circuit `C`. -/
abbrev CircuitGateWire (C : DetCircuit) : Type := GateWire C.numGates C.outArity
/-- Ambient wire type of circuit `C` (inputs and gate outputs). -/
abbrev CircuitTotalWire (C : DetCircuit) : Type := TotalWire C.numIn C.numGates C.outArity
/-- Alphabet cardinality of an ambient wire in `C`. -/
abbrev cWireDim (C : DetCircuit) (w : C.CircuitTotalWire) : ℕ := wireDim C.inDim C.gateDim w
/-- Alphabet cardinality of the `r`-th designated output wire of `C`. -/
abbrev outDim (C : DetCircuit) (r : Fin C.numOut) : ℕ := C.cWireDim (C.outWire r)
/-- Gate-output wires of `C` that are not designated as circuit outputs. -/
abbrev InternalWire (C : DetCircuit) : Type :=
  { w : C.CircuitGateWire // ∀ r : Fin C.numOut, C.outWire r ≠ .inr w }

/-- Deterministic evaluation of gate `k` in `C` on primary input tuple `x`. -/
def gateVal (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i)) (k : Fin C.numGates) :
    (s : Fin (C.outArity k)) → Fin (C.gateDim k s) :=
  (C.gates k).evalFn fun r ↦
    match (C.gates k).inWire r with
    | .input i => x i
    | .gate j _hj s => C.gateVal x j s
termination_by k.1

/-- Ambient wire value under primary input tuple `x`. -/
def wireVal (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i)) :
    (w : C.CircuitTotalWire) → Fin (C.cWireDim w)
  | .inl i => x i
  | .inr ⟨j, s⟩ => C.gateVal x j s

@[simp, grind =] lemma wireVal_inl (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (i : Fin C.numIn) : C.wireVal x (.inl i) = x i := rfl

@[simp, grind =] lemma wireVal_inr (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (j : Fin C.numGates) (s : Fin (C.outArity j)) :
    C.wireVal x (.inr ⟨j, s⟩) = C.gateVal x j s := rfl

/-- Recursive unfolding of `DetCircuit.gateVal` in terms of `DetCircuit.wireVal`. -/
theorem gateVal_eq (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (k : Fin C.numGates) :
    C.gateVal x k =
      (C.gates k).evalFn (fun r ↦ C.wireVal x ((C.gates k).inWire r).toTotalWire) := by
  rw [gateVal]; congr 1; funext r; cases (C.gates k).inWire r <;> rfl

/-- Circuit output tuple computed by `C` on primary input tuple `x`. -/
def eval (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i)) :
    (r : Fin C.numOut) → Fin (C.outDim r) :=
  fun r ↦ C.wireVal x (C.outWire r)

/-- Definitional unfolding lemma for `DetCircuit.eval`. -/
lemma eval_def (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i)) :
    C.eval x = fun r ↦ C.wireVal x (C.outWire r) := rfl

@[simp, grind =] lemma eval_apply (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (r : Fin C.numOut) : C.eval x r = C.wireVal x (C.outWire r) := rfl

/-- Extending a primary input tuple `x` and a gate-wire assignment `gAssign` to all wires. -/
def extendAssign (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) :
    (w : C.CircuitTotalWire) → Fin (C.cWireDim w)
  | .inl i => x i
  | .inr w => gAssign w

@[simp, grind =] lemma extendAssign_inl (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) (i : Fin C.numIn) :
    C.extendAssign x gAssign (.inl i) = x i := rfl

@[simp, grind =] lemma extendAssign_inr (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) (w : C.CircuitGateWire) :
    C.extendAssign x gAssign (.inr w) = gAssign w := rfl

/-- Extending `x` by the deterministic gate assignment `C.gateVal x` recovers `C.wireVal x`. -/
@[simp, grind =] theorem extendAssign_gateVal (C : DetCircuit)
    (x : (i : Fin C.numIn) → Fin (C.inDim i)) :
    C.extendAssign x (fun w : C.CircuitGateWire ↦ C.gateVal x w.1 w.2) = C.wireVal x := by
  funext w; rcases w with i | ⟨j, s⟩ <;> rfl

/-- Compatibility of a gate-wire assignment `gAssign` with every gate of `C` on input `x`. -/
def IsCompatible (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) : Prop :=
  ∀ k : Fin C.numGates,
    (C.gates k).Compatible (fun w ↦ C.extendAssign x gAssign w.toTotalWire)
      (fun s ↦ gAssign ⟨k, s⟩)

/-- Decidable compatibility check across all gates of a circuit `C`. -/
instance instDecidableIsCompatible (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) :
    Decidable (C.IsCompatible x gAssign) :=
  Fintype.decidableForallFintype

/-- Definitional unfolding lemma for `DetCircuit.IsCompatible`. -/
lemma isCompatible_def (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)) :
    C.IsCompatible x gAssign =
      (∀ k : Fin C.numGates,
        (C.gates k).Compatible (fun w ↦ C.extendAssign x gAssign w.toTotalWire)
          (fun s ↦ gAssign ⟨k, s⟩)) := rfl

/-- The canonical evaluation assignment `C.gateVal x` is compatible with every gate of `C`. -/
theorem gateVal_isCompatible (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i)) :
    C.IsCompatible x (fun w : C.CircuitGateWire ↦ C.gateVal x w.1 w.2) := by
  intro k s; dsimp only; rw [extendAssign_gateVal, gateVal_eq]

/-- Determinism of `DetCircuit`: any compatible gate-wire assignment coincides with `C.gateVal x`.
-/
theorem eq_gateVal_of_isCompatible (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    {gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2)}
    (hcomp : C.IsCompatible x gAssign) :
    gAssign = fun w : C.CircuitGateWire ↦ C.gateVal x w.1 w.2 := by
  have hstep : ∀ (k : ℕ) (hk : k < C.numGates) (s : Fin (C.outArity ⟨k, hk⟩)),
      gAssign ⟨⟨k, hk⟩, s⟩ = C.gateVal x ⟨k, hk⟩ s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk s
      have hgate := hcomp ⟨k, hk⟩ s
      dsimp only at hgate
      rw [hgate, gateVal_eq]
      congr 1; funext r
      cases hw : (C.gates ⟨k, hk⟩).inWire r with
      | input i => simp
      | gate j hj t =>
        simp only [StageWire.toTotalWire_gate, extendAssign_inr, wireVal_inr]
        exact ih j.1 hj j.isLt t
  funext ⟨⟨k, hk⟩, s⟩; exact hstep k hk s

/-- Compatibility plus output matching has a unique gate-wire solution iff `C.eval x = y`. -/
theorem existsUnique_compatible_iff (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    (∃! gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2),
      C.IsCompatible x gAssign ∧ ∀ r, C.extendAssign x gAssign (C.outWire r) = y r) ↔
      C.eval x = y := by
  constructor
  · rintro ⟨gAssign, ⟨hcomp, hout⟩, _⟩
    have heq := C.eq_gateVal_of_isCompatible x hcomp; subst heq
    funext r; simpa [eval_apply, extendAssign_gateVal] using hout r
  · intro heval
    refine ⟨fun w : C.CircuitGateWire ↦ C.gateVal x w.1 w.2, ⟨C.gateVal_isCompatible x, ?_⟩, ?_⟩
    · intro r; simpa [extendAssign_gateVal, eval_apply] using congrFun heval r
    · intro gAssign ⟨hcomp, _⟩; exact C.eq_gateVal_of_isCompatible x hcomp

/-- Counting compatible gate-wire assignments matching `y` yields `1` if `C.eval x = y` and `0`
otherwise. -/
theorem card_compatible_eq_ite (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    (∑ gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2),
      if C.IsCompatible x gAssign ∧ ∀ r, C.extendAssign x gAssign (C.outWire r) = y r
      then (1 : ℕ) else 0) = if C.eval x = y then 1 else 0 := by
  by_cases hxy : C.eval x = y
  · simp only [hxy, ↓reduceIte]
    obtain ⟨g₀, hg₀, huniq⟩ := (C.existsUnique_compatible_iff x y).mpr hxy
    rw [Finset.sum_eq_single g₀]
    · simp [hg₀]
    · intro g _ hne
      have hnot : ¬ (C.IsCompatible x g ∧ ∀ r, C.extendAssign x g (C.outWire r) = y r) :=
        fun hg ↦ hne (huniq g hg)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hnot : ¬ (C.IsCompatible x g ∧ ∀ r, C.extendAssign x g (C.outWire r) = y r) := by
      intro ⟨hcomp, hout⟩
      have heq := C.eq_gateVal_of_isCompatible x hcomp; subst heq
      apply hxy; funext r; simpa [eval_apply, extendAssign_gateVal] using hout r
    simp [hnot]

/-- Splice an internal-wire assignment and an output vector into a full gate-wire assignment when
every circuit output wire is a gate output. -/
noncomputable def spliceInternalOutput (C : DetCircuit)
    (_houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (y : (r : Fin C.numOut) → Fin (C.outDim r))
    (u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2))
    (w : C.CircuitGateWire) : Fin (C.gateDim w.1 w.2) := by
  classical
  exact if hw : ∃ r : Fin C.numOut, C.outWire r = .inr w then
    let r := Classical.choose hw
    have hr : C.outWire r = .inr w := Classical.choose_spec hw
    Fin.cast (by rw [outDim, hr, cWireDim, wireDim_inr]) (y r)
  else
    u ⟨w, fun r hr ↦ hw ⟨r, hr⟩⟩

private lemma extendAssign_inr_val (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (gAssign : (w : C.CircuitGateWire) → Fin (C.gateDim w.1 w.2))
    {w₀ : C.CircuitTotalWire} {w : C.CircuitGateWire} (hw : w₀ = .inr w) :
    (C.extendAssign x gAssign w₀).1 = (gAssign w).1 := by subst hw; rfl

private lemma wireVal_inr_val (C : DetCircuit) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    {w₀ : C.CircuitTotalWire} {w : C.CircuitGateWire} (hw : w₀ = .inr w) :
    (C.wireVal x w₀).1 = (C.gateVal x w.1 w.2).1 := by subst hw; rfl

private lemma spliceInternalOutput_out (C : DetCircuit)
    (houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (hinj : Function.Injective C.outWire) (y : (r : Fin C.numOut) → Fin (C.outDim r))
    (u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2))
    (x : (i : Fin C.numIn) → Fin (C.inDim i)) (r : Fin C.numOut) :
    C.extendAssign x (C.spliceInternalOutput houtGate y u) (C.outWire r) = y r := by
  classical
  rcases houtGate r with ⟨w, hw⟩
  have hex : ∃ r' : Fin C.numOut, C.outWire r' = .inr w := ⟨r, hw⟩
  have hcho : Classical.choose hex = r := hinj (by rw [Classical.choose_spec hex, hw])
  apply Fin.ext
  rw [C.extendAssign_inr_val x _ hw, spliceInternalOutput]
  simp only [hex, ↓reduceDIte, Fin.val_cast]
  rw [hcho]

/-- Contracting only the non-output internal wires of `C` (when `C.outWire` maps injectively into
gate outputs) equals `1` if `C.eval x = y` and `0` otherwise. -/
theorem card_compatible_internal_eq_ite (C : DetCircuit)
    (houtGate : ∀ r : Fin C.numOut, ∃ w : C.CircuitGateWire, C.outWire r = .inr w)
    (hinj : Function.Injective C.outWire) (x : (i : Fin C.numIn) → Fin (C.inDim i))
    (y : (r : Fin C.numOut) → Fin (C.outDim r)) :
    (∑ u : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2),
      if C.IsCompatible x (C.spliceInternalOutput houtGate y u) then (1 : ℕ) else 0) =
      if C.eval x = y then 1 else 0 := by
  classical
  by_cases hxy : C.eval x = y
  · simp only [hxy, ↓reduceIte]
    let u₀ : (w : C.InternalWire) → Fin (C.gateDim w.1.1 w.1.2) :=
      fun w ↦ C.gateVal x w.1.1 w.1.2
    have hsplice0 :
        C.spliceInternalOutput houtGate y u₀ = fun w : C.CircuitGateWire ↦ C.gateVal x w.1 w.2 := by
      funext w
      by_cases hw : ∃ r : Fin C.numOut, C.outWire r = .inr w
      · simp only [spliceInternalOutput, hw, ↓reduceDIte]
        have hval := congrArg Fin.val (congrFun hxy (Classical.choose hw))
        rw [eval_apply, C.wireVal_inr_val x (Classical.choose_spec hw)] at hval
        exact Fin.ext (by simpa using hval.symm)
      · simp only [spliceInternalOutput, hw, ↓reduceDIte, u₀]
    have hcomp0 : C.IsCompatible x (C.spliceInternalOutput houtGate y u₀) := by
      rw [hsplice0]; exact C.gateVal_isCompatible x
    rw [Finset.sum_eq_single u₀]
    · simp [hcomp0]
    · intro u _ hne
      have hnot : ¬ C.IsCompatible x (C.spliceInternalOutput houtGate y u) := by
        intro hcomp; apply hne
        have heq := C.eq_gateVal_of_isCompatible x hcomp
        funext ⟨w, hw⟩
        have hnot_ex : ¬ ∃ r : Fin C.numOut, C.outWire r = .inr w := fun ⟨r, hr⟩ ↦ hw r hr
        have h1 := congrFun heq w
        simp only [spliceInternalOutput, hnot_ex, ↓reduceDIte] at h1
        exact h1
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ u₀) hmem
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hnot : ¬ C.IsCompatible x (C.spliceInternalOutput houtGate y u) := by
      intro hcomp
      have heq := C.eq_gateVal_of_isCompatible x hcomp
      apply hxy; funext r
      have hout := C.spliceInternalOutput_out houtGate hinj y u x r
      rw [heq, extendAssign_gateVal] at hout; exact hout
    simp [hnot]

end DetCircuit

/-! ### Binary Gate-Level Multiplication Circuit (`mulCircuit`) -/

/-- Encode a Boolean value into `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- Decode a `Fin 2` wire value into `Bool`. -/
def fin2ToBool (x : Fin 2) : Bool := decide (x.1 = 1)

@[simp, grind =] lemma boolToFin2_false : boolToFin2 false = 0 := rfl
@[simp, grind =] lemma boolToFin2_true : boolToFin2 true = 1 := rfl
@[simp, grind =] lemma fin2ToBool_zero : fin2ToBool 0 = false := rfl
@[simp, grind =] lemma fin2ToBool_one : fin2ToBool 1 = true := rfl

@[simp, grind =] lemma fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

@[simp, grind =] lemma boolToFin2_fin2ToBool (x : Fin 2) : boolToFin2 (fin2ToBool x) = x := by
  rcases x with ⟨_ | _ | _, hx⟩ <;> [rfl; rfl; omega]

/-- Explicit equivalence `Bool ≃ Fin 2`. -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun := boolToFin2
  invFun := fin2ToBool
  left_inv := fin2ToBool_boolToFin2
  right_inv := boolToFin2_fin2ToBool

/-- Concatenate an `n`-bit vector and an `m`-bit vector into an `(n + m)`-bit vector. -/
def concatBits {n m : ℕ} (pBits : Fin n → Bool) (qBits : Fin m → Bool) : Fin (n + m) → Bool :=
  fun i ↦ if h : (i : ℕ) < n then pBits ⟨i, h⟩ else qBits ⟨i - n, by omega⟩

@[simp, grind =] lemma concatBits_left {n m : ℕ} (pBits : Fin n → Bool) (qBits : Fin m → Bool)
    (i : Fin n) : concatBits pBits qBits ⟨i, by omega⟩ = pBits i := by
  simp [concatBits, i.isLt]

@[simp, grind =] lemma concatBits_right {n m : ℕ} (pBits : Fin n → Bool) (qBits : Fin m → Bool)
    (j : Fin m) : concatBits pBits qBits ⟨n + j, by omega⟩ = qBits j := by
  simp [concatBits]

/-- Number of gates in `mulCircuit n m`. -/
def mulNumGates (n m : ℕ) : ℕ :=
  if 0 < n ∧ 0 < m then 1 + n * m else n + m

/-- Index bound for layer-`i`, bit-`t` adder gate `1 + i * m + t < 1 + n * m`. -/
lemma mulLayerGateBound {n m i t : ℕ} (hi : i < n) (ht : t < m) :
    1 + i * m + t < 1 + n * m := by
  have h1 : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
  have h2 : 1 + i * m + t < 1 + (i + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Gate `k` of `mulCircuit n m`: gate `0` supplies constant `0`, and gate `1 + i * m + t`
performs the controlled full-adder step for `p_i && q_t`. -/
def mulGate (n m : ℕ) (k : Fin (mulNumGates n m)) :
    DetGate (stageWireDim (numGates := mulNumGates n m) (fun _ ↦ 2)
      (fun _ : Fin (n + m) ↦ 2) (fun _ _ ↦ 2) k.1) 2 (fun _ ↦ 2) :=
  if hnm : 0 < n ∧ 0 < m then
    if hk0 : k.1 = 0 then
      ⟨0, Fin.elim0, fun _ _ ↦ 0⟩
    else
      let i := (k.1 - 1) / m
      let t := (k.1 - 1) % m
      have hkm : k.1 < 1 + n * m := by simpa [mulNumGates, hnm] using k.isLt
      have ht : t < m := Nat.mod_lt _ hnm.2
      have hdm : i * m + t = k.1 - 1 := by
        simpa [i, t, Nat.mul_comm] using Nat.div_add_mod (k.1 - 1) m
      have hkeq : k.1 = 1 + i * m + t := by omega
      have hi : i < n := Nat.lt_of_mul_lt_mul_right (by omega : i * m < n * m)
      { inArity := 4
        inWire := fun r ↦
          match r with
          | ⟨0, _⟩ =>
            StageWire.gate
              ⟨if t = 0 then 0 else 1 + i * m + (t - 1), by
                simp only [mulNumGates, hnm, and_self, ↓reduceIte]
                split_ifs
                · omega
                · exact mulLayerGateBound hi (by omega)⟩
              (by dsimp only; split_ifs <;> omega) (if t = 0 then 0 else 1)
          | ⟨1, _⟩ =>
            StageWire.gate
              ⟨if i = 0 then 0
                else if t + 1 < m then 1 + (i - 1) * m + (t + 1)
                else 1 + (i - 1) * m + (m - 1), by
                simp only [mulNumGates, hnm, and_self, ↓reduceIte]
                split_ifs with hi0 htm
                · omega
                · exact mulLayerGateBound (by omega) htm
                · exact mulLayerGateBound (by omega) (by omega)⟩
              (by
                dsimp only
                split_ifs with hi0 htm
                · omega
                · have him : (i - 1) * m + m = i * m := by
                    calc (i - 1) * m + m = (i - 1 + 1) * m := by ring
                      _ = i * m := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
                  omega
                · have him : (i - 1) * m + m = i * m := by
                    calc (i - 1) * m + m = (i - 1 + 1) * m := by ring
                      _ = i * m := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
                  omega)
              (if i = 0 then 0 else if t + 1 < m then 0 else 1)
          | ⟨2, _⟩ => StageWire.input ⟨i, by omega⟩
          | ⟨3, _⟩ => StageWire.input ⟨n + t, by omega⟩
        evalFn := fun inp s ↦
          let prodBit := fin2ToBool (inp 2) && fin2ToBool (inp 3)
          if s.1 = 0 then
            boolToFin2 (fullAdderSum (fin2ToBool (inp 0)) (fin2ToBool (inp 1)) prodBit)
          else
            boolToFin2 (fullAdderCarry (fin2ToBool (inp 0)) (fin2ToBool (inp 1)) prodBit) }
  else
    ⟨0, Fin.elim0, fun _ _ ↦ 0⟩

/-- Gate-level shift-and-add binary multiplication circuit `mulCircuit n m` taking an `n`-bit
integer `p` and an `m`-bit integer `q` and computing their `(n + m)`-bit exact product `p * q`. -/
abbrev mulCircuit (n m : ℕ) : DetCircuit where
  numIn := n + m
  inDim := fun _ ↦ 2
  numGates := mulNumGates n m
  outArity := fun _ ↦ 2
  gateDim := fun _ _ ↦ 2
  gates := mulGate n m
  numOut := n + m
  outWire := fun r ↦
    .inr
      ⟨⟨if hnm : 0 < n ∧ 0 < m then
          if (r : ℕ) < n then 1 + r.1 * m
          else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
          else 1 + (n - 1) * m + (m - 1)
        else r.1, by
          rw [mulNumGates]
          split_ifs with hnm hr1 hr2
          · exact mulLayerGateBound hr1 hnm.2
          · exact mulLayerGateBound (by omega) (by omega)
          · exact mulLayerGateBound (by omega) (by omega)
          · exact r.isLt⟩,
       if hnm : 0 < n ∧ 0 < m then
         if (r : ℕ) < n then 0 else if (r : ℕ) + 1 < n + m then 0 else 1
       else 0⟩

/-- Every output wire of `mulCircuit n m` is a gate output wire. -/
theorem mulCircuit_outWire_isGate (n m : ℕ) (r : Fin (mulCircuit n m).numOut) :
    ∃ w : (mulCircuit n m).CircuitGateWire, (mulCircuit n m).outWire r = .inr w :=
  ⟨_, rfl⟩

/-- The designated output wires of `mulCircuit n m` are pairwise distinct. -/
theorem mulCircuit_outWire_injective (n m : ℕ) :
    Function.Injective (mulCircuit n m).outWire := by
  intro r₁ r₂ heq
  have hr₁_lt : (r₁ : ℕ) < n + m := r₁.isLt
  have hr₂_lt : (r₂ : ℕ) < n + m := r₂.isLt
  simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at heq
  rcases heq with ⟨hgate, hs⟩
  have hgval := congrArg Fin.val hgate
  by_cases hnm : 0 < n ∧ 0 < m
  · simp only [hnm, and_self, ↓reduceDIte] at hgval
    have hs' : (if (r₁ : ℕ) < n then (0 : Fin 2)
        else if (r₁ : ℕ) + 1 < n + m then 0 else 1) =
        (if (r₂ : ℕ) < n then 0 else if (r₂ : ℕ) + 1 < n + m then 0 else 1) := by
      simpa [hnm] using eq_of_heq hs
    by_cases hr₁ : (r₁ : ℕ) < n <;> by_cases hr₂ : (r₂ : ℕ) < n
    · simp only [hr₁, ↓reduceIte, hr₂] at hgval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hnm.2 (by omega : r₁.1 * m = r₂.1 * m))
    · by_cases hr₂' : (r₂ : ℕ) + 1 < n + m
      · simp only [hr₁, ↓reduceIte, hr₂, hr₂'] at hgval
        have hmul : r₁.1 * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      · simp [hr₁, hr₂, hr₂'] at hs'
    · by_cases hr₁' : (r₁ : ℕ) + 1 < n + m
      · simp only [hr₁, ↓reduceIte, hr₁', hr₂] at hgval
        have hmul : r₂.1 * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      · simp [hr₁, hr₁', hr₂] at hs'
    · by_cases hr₁' : (r₁ : ℕ) + 1 < n + m <;> by_cases hr₂' : (r₂ : ℕ) + 1 < n + m
      · simp only [hr₁, ↓reduceIte, hr₁', hr₂, hr₂'] at hgval; exact Fin.ext (by omega)
      · simp [hr₁, hr₁', hr₂, hr₂'] at hs'
      · simp [hr₁, hr₁', hr₂, hr₂'] at hs'
      · exact Fin.ext (by omega)
  · simp only [hnm, ↓reduceDIte] at hgval; exact Fin.ext hgval

private lemma mulZeroGate_lt {n m : ℕ} (hnm : 0 < n ∧ 0 < m) : 0 < mulNumGates n m := by
  simp [mulNumGates, hnm]

private lemma mulLayerGate_lt {n m i t : ℕ} (hnm : 0 < n ∧ 0 < m) (hi : i < n) (ht : t < m) :
    1 + i * m + t < mulNumGates n m := by
  simp only [mulNumGates, hnm, and_self, ↓reduceIte]; exact mulLayerGateBound hi ht

private lemma mulCircuit_gateVal_congr {n m : ℕ} (x : Fin (n + m) → Fin 2)
    {a b : ℕ} (ha : a < mulNumGates n m) (hb : b < mulNumGates n m) (hab : a = b)
    {s₁ s₂ : Fin 2} (hs : s₁ = s₂) :
    (mulCircuit n m).gateVal x ⟨a, ha⟩ s₁ = (mulCircuit n m).gateVal x ⟨b, hb⟩ s₂ := by
  subst hab hs; rfl

private lemma detGate_ext {Wire : Type} {dim : Wire → ℕ} {outArity : ℕ}
    {outDim : Fin outArity → ℕ} (a : ℕ)
    (w₁ w₂ : Fin a → Wire) (hw : w₁ = w₂)
    (f₁ : ((r : Fin a) → Fin (dim (w₁ r))) → ((s : Fin outArity) → Fin (outDim s)))
    (f₂ : ((r : Fin a) → Fin (dim (w₂ r))) → ((s : Fin outArity) → Fin (outDim s)))
    (hf : ∀ (inp₁ : (r : Fin a) → Fin (dim (w₁ r)))
            (inp₂ : (r : Fin a) → Fin (dim (w₂ r))),
      (∀ r, (inp₁ r).1 = (inp₂ r).1) → f₁ inp₁ = f₂ inp₂) :
    (⟨a, w₁, f₁⟩ : DetGate dim outArity outDim) = ⟨a, w₂, f₂⟩ := by
  subst hw; congr 1; funext inp; exact hf inp inp (fun _ ↦ rfl)

private lemma detGate_eq_eval {Wire : Type} {dim : Wire → ℕ} {outArity : ℕ}
    {outDim : Fin outArity → ℕ} {g₁ g₂ : DetGate dim outArity outDim} (h : g₁ = g₂)
    (f : (w : Wire) → Fin (dim w)) :
    g₁.evalFn (fun r ↦ f (g₁.inWire r)) = g₂.evalFn (fun r ↦ f (g₂.inWire r)) := by
  subst h; rfl

private lemma mulGate_zero (n m : ℕ) (hnm : 0 < n ∧ 0 < m) :
    mulGate n m ⟨0, mulZeroGate_lt hnm⟩ = ⟨0, Fin.elim0, fun _ _ ↦ 0⟩ := by
  simp [mulGate, hnm]

private lemma mulGate_deg (n m : ℕ) (hnm : ¬ (0 < n ∧ 0 < m)) (k : Fin (mulNumGates n m)) :
    mulGate n m k = ⟨0, Fin.elim0, fun _ _ ↦ 0⟩ := by
  simp [mulGate, hnm]

private lemma mulCircuit_gateVal_zero (n m : ℕ) (hnm : 0 < n ∧ 0 < m)
    (x : Fin (n + m) → Fin 2) :
    (mulCircuit n m).gateVal x ⟨0, mulZeroGate_lt hnm⟩ = fun _ ↦ 0 := by
  rw [DetCircuit.gateVal_eq]
  exact detGate_eq_eval (mulGate_zero n m hnm)
    (fun w ↦ (mulCircuit n m).wireVal x w.toTotalWire)

private lemma mulCircuit_gateVal_step {n m : ℕ} (hnm : 0 < n ∧ 0 < m)
    (x : Fin (n + m) → Fin 2) {i t : ℕ} (hi : i < n) (ht : t < m) :
    let k : Fin (mulNumGates n m) := ⟨1 + i * m + t, mulLayerGate_lt hnm hi ht⟩
    let c := fin2ToBool ((mulCircuit n m).gateVal x
      ⟨if t = 0 then 0 else 1 + i * m + (t - 1), by
        split_ifs <;> [exact mulZeroGate_lt hnm; exact mulLayerGate_lt hnm hi (by omega)]⟩
      (if t = 0 then 0 else 1))
    let old := fin2ToBool ((mulCircuit n m).gateVal x
      ⟨if i = 0 then 0
        else if t + 1 < m then 1 + (i - 1) * m + (t + 1)
        else 1 + (i - 1) * m + (m - 1), by
        split_ifs with hi0 htm
        · exact mulZeroGate_lt hnm
        · exact mulLayerGate_lt hnm (by omega) htm
        · exact mulLayerGate_lt hnm (by omega) (by omega)⟩
      (if i = 0 then 0 else if t + 1 < m then 0 else 1))
    let prodBit := fin2ToBool (x ⟨i, by omega⟩) && fin2ToBool (x ⟨n + t, by omega⟩)
    (mulCircuit n m).gateVal x k 0 = boolToFin2 (fullAdderSum c old prodBit) ∧
    (mulCircuit n m).gateVal x k 1 = boolToFin2 (fullAdderCarry c old prodBit) := by
  intro k c old prodBit
  have hk_val : k.1 = 1 + i * m + t := rfl
  have hne : k.1 ≠ 0 := by omega
  have hdiv : (k.1 - 1) / m = i := by
    have h1 : k.1 - 1 = t + m * i := by rw [hk_val, Nat.mul_comm]; omega
    rw [h1, Nat.add_mul_div_left t i hnm.2, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : (k.1 - 1) % m = t := by
    have h1 : k.1 - 1 = t + m * i := by rw [hk_val, Nat.mul_comm]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  let w0 : StageWire (n + m) (mulNumGates n m) (fun _ ↦ 2) k.1 :=
    StageWire.gate
      ⟨if t = 0 then 0 else 1 + i * m + (t - 1), by
        simp only [mulNumGates, hnm, and_self, ↓reduceIte]
        split_ifs <;> [omega; exact mulLayerGateBound hi (by omega)]⟩
      (show (if t = 0 then 0 else 1 + i * m + (t - 1)) < k.1 by
        rw [hk_val]; split_ifs <;> omega)
      (if t = 0 then 0 else 1)
  let w1 : StageWire (n + m) (mulNumGates n m) (fun _ ↦ 2) k.1 :=
    StageWire.gate
      ⟨if i = 0 then 0
        else if t + 1 < m then 1 + (i - 1) * m + (t + 1)
        else 1 + (i - 1) * m + (m - 1), by
        simp only [mulNumGates, hnm, and_self, ↓reduceIte]
        split_ifs with hi0 htm
        · omega
        · exact mulLayerGateBound (by omega) htm
        · exact mulLayerGateBound (by omega) (by omega)⟩
      (show (if i = 0 then 0 else if t + 1 < m then 1 + (i - 1) * m + (t + 1)
          else 1 + (i - 1) * m + (m - 1)) < k.1 by
        rw [hk_val]
        split_ifs with hi0 htm
        · omega
        · have him : (i - 1) * m + m = i * m := by
            calc (i - 1) * m + m = (i - 1 + 1) * m := by ring
              _ = i * m := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
          omega
        · have him : (i - 1) * m + m = i * m := by
            calc (i - 1) * m + m = (i - 1 + 1) * m := by ring
              _ = i * m := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
          omega)
      (if i = 0 then 0 else if t + 1 < m then 0 else 1)
  let inW : Fin 4 → StageWire (n + m) (mulNumGates n m) (fun _ ↦ 2) k.1
    | ⟨0, _⟩ => w0
    | ⟨1, _⟩ => w1
    | ⟨2, _⟩ => StageWire.input ⟨i, by omega⟩
    | ⟨3, _⟩ => StageWire.input ⟨n + t, by omega⟩
  let evalF : ((r : Fin 4) → Fin (stageWireDim (numGates := mulNumGates n m) (fun _ ↦ 2)
      (fun _ : Fin (n + m) ↦ 2) (fun _ _ ↦ 2) k.1 (inW r))) → (Fin 2 → Fin 2) :=
    fun inp s ↦
      let pb := fin2ToBool (inp 2) && fin2ToBool (inp 3)
      if s.1 = 0 then
        boolToFin2 (fullAdderSum (fin2ToBool (inp 0)) (fin2ToBool (inp 1)) pb)
      else
        boolToFin2 (fullAdderCarry (fin2ToBool (inp 0)) (fin2ToBool (inp 1)) pb)
  let gStep : DetGate (stageWireDim (numGates := mulNumGates n m) (fun _ ↦ 2)
      (fun _ : Fin (n + m) ↦ 2) (fun _ _ ↦ 2) k.1) 2 (fun _ ↦ 2) :=
    ⟨4, inW, evalF⟩
  have hg : mulGate n m k = gStep := by
    dsimp only [mulGate]
    rw [dite_eq_left_of_eq_true (eq_true hnm), dite_eq_right_of_eq_false (eq_false hne)]
    refine detGate_ext 4 _ inW ?_ _ evalF ?_
    · funext r
      rcases r with ⟨_ | _ | _ | _ | _, hr⟩
      · simp [inW, w0, hdiv, hmod]
      · simp [inW, w1, hdiv, hmod]
      · simp [inW, hdiv]
      · simp [inW, hmod]
      · omega
    · intro inp₁ inp₂ hval
      funext s
      have h0 : fin2ToBool (inp₁ 0) = fin2ToBool (inp₂ 0) :=
        congrArg (fun z ↦ decide (z = 1)) (hval 0)
      have h1 : fin2ToBool (inp₁ 1) = fin2ToBool (inp₂ 1) :=
        congrArg (fun z ↦ decide (z = 1)) (hval 1)
      have h2 : fin2ToBool (inp₁ 2) = fin2ToBool (inp₂ 2) :=
        congrArg (fun z ↦ decide (z = 1)) (hval 2)
      have h3 : fin2ToBool (inp₁ 3) = fin2ToBool (inp₂ 3) :=
        congrArg (fun z ↦ decide (z = 1)) (hval 3)
      dsimp only [evalF]
      rw [h0, h1, h2, h3]
  have heq : (mulCircuit n m).gateVal x k =
      gStep.evalFn (fun r ↦ (mulCircuit n m).wireVal x (gStep.inWire r).toTotalWire) := by
    rw [DetCircuit.gateVal_eq]
    exact detGate_eq_eval hg (fun w ↦ (mulCircuit n m).wireVal x w.toTotalWire)
  have hwire0 : fin2ToBool ((mulCircuit n m).wireVal x w0.toTotalWire) = c := rfl
  have hwire1 : fin2ToBool ((mulCircuit n m).wireVal x w1.toTotalWire) = old := rfl
  have hwire2 : fin2ToBool ((mulCircuit n m).wireVal x
      (StageWire.input (⟨i, by omega⟩ : Fin (n + m)) :
        StageWire (n + m) (mulNumGates n m) (fun _ ↦ 2) k.1).toTotalWire) =
      fin2ToBool (x ⟨i, by omega⟩) := rfl
  have hwire3 : fin2ToBool ((mulCircuit n m).wireVal x
      (StageWire.input (⟨n + t, by omega⟩ : Fin (n + m)) :
        StageWire (n + m) (mulNumGates n m) (fun _ ↦ 2) k.1).toTotalWire) =
      fin2ToBool (x ⟨n + t, by omega⟩) := rfl
  constructor
  · have h0 := congrFun heq 0; dsimp only [gStep, evalF, inW] at h0
    rw [h0, hwire0, hwire1, hwire2, hwire3]; rfl
  · have h1 := congrFun heq 1; dsimp only [gStep, evalF, inW] at h1
    rw [h1, hwire0, hwire1, hwire2, hwire3]; rfl

private def mulLayerBit (n m : ℕ) (hnm : 0 < n ∧ 0 < m) (x : Fin (n + m) → Fin 2)
    (i : ℕ) (hi : i ≤ n) (r : Fin (i + m)) : Bool :=
  match i with
  | 0 => false
  | i' + 1 =>
    if hr1 : (r : ℕ) < i' then
      fin2ToBool ((mulCircuit n m).gateVal x
        ⟨1 + r.1 * m, mulLayerGate_lt hnm (by omega) hnm.2⟩ 0)
    else if hr2 : (r : ℕ) - i' < m then
      fin2ToBool ((mulCircuit n m).gateVal x
        ⟨1 + i' * m + (r.1 - i'), mulLayerGate_lt hnm (by omega) hr2⟩ 0)
    else
      fin2ToBool ((mulCircuit n m).gateVal x
        ⟨1 + i' * m + (m - 1), mulLayerGate_lt hnm (by omega) (by omega)⟩ 1)

private lemma mulLayerBit_succ_eq {n m : ℕ} (hnm : 0 < n ∧ 0 < m) (x : Fin (n + m) → Fin 2)
    {i' : ℕ} (hi : i' + 1 ≤ n) (r : Fin (i' + 1 + m)) :
    mulLayerBit n m hnm x (i' + 1) hi r =
      if hr1 : (r : ℕ) < i' then
        fin2ToBool ((mulCircuit n m).gateVal x
          ⟨1 + r.1 * m, mulLayerGate_lt hnm (by omega) hnm.2⟩ 0)
      else if hr2 : (r : ℕ) - i' < m then
        fin2ToBool ((mulCircuit n m).gateVal x
          ⟨1 + i' * m + (r.1 - i'), mulLayerGate_lt hnm (by omega) hr2⟩ 0)
      else
        fin2ToBool ((mulCircuit n m).gateVal x
          ⟨1 + i' * m + (m - 1), mulLayerGate_lt hnm (by omega) (by omega)⟩ 1) := rfl

private lemma mulLayerBit_prev_old {n m : ℕ} (hnm : 0 < n ∧ 0 < m) (x : Fin (n + m) → Fin 2)
    {i' t : ℕ} (hi' : i' < n) (ht : t < m) :
    fin2ToBool ((mulCircuit n m).gateVal x
      ⟨if i' = 0 then 0 else if t + 1 < m then 1 + (i' - 1) * m + (t + 1)
        else 1 + (i' - 1) * m + (m - 1), by
        split_ifs with hi0 htm
        · exact mulZeroGate_lt hnm
        · exact mulLayerGate_lt hnm (by omega) htm
        · exact mulLayerGate_lt hnm (by omega) (by omega)⟩
      (if i' = 0 then 0 else if t + 1 < m then 0 else 1)) =
    (bitsToNat (mulLayerBit n m hnm x i' (Nat.le_of_lt hi'))).testBit (i' + t) := by
  rw [testBit_bitsToNat_fin _ ⟨i' + t, by omega⟩]
  rcases Nat.eq_zero_or_pos i' with rfl | hi0
  · simp [mulCircuit_gateVal_zero n m hnm x, mulLayerBit]
  · obtain ⟨i'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
    have hsuc : i''.succ = i'' + 1 := rfl
    change _ = mulLayerBit n m hnm x (i'' + 1) (Nat.le_of_lt hi') ⟨i'' + 1 + t, by omega⟩
    rw [mulLayerBit_succ_eq]
    have hnot1 : ¬ (⟨i'' + 1 + t, by omega⟩ : Fin (i'' + 1 + m)).1 < i'' := by simp; omega
    simp only [hnot1, ↓reduceDIte]
    by_cases htm : t + 1 < m
    · have hsub : (⟨i'' + 1 + t, by omega⟩ : Fin (i'' + 1 + m)).1 - i'' < m := by simp; omega
      simp only [hsub, ↓reduceDIte]
      have hidx : (if i''.succ = 0 then 0 else if t + 1 < m then 1 + (i''.succ - 1) * m + (t + 1)
          else 1 + (i''.succ - 1) * m + (m - 1)) = 1 + i'' * m + (i'' + 1 + t - i'') := by
        rw [hsuc]; simp only [Nat.succ_ne_zero, ↓reduceIte, htm, Nat.add_sub_cancel]; omega
      have hs : (if i''.succ = 0 then (0 : Fin 2) else if t + 1 < m then 0 else 1) = 0 := by
        rw [hsuc]; simp [htm]
      exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ hidx hs)
    · have hnot2 : ¬ (⟨i'' + 1 + t, by omega⟩ : Fin (i'' + 1 + m)).1 - i'' < m := by simp; omega
      simp only [hnot2, ↓reduceDIte]
      have hidx : (if i''.succ = 0 then 0 else if t + 1 < m then 1 + (i''.succ - 1) * m + (t + 1)
          else 1 + (i''.succ - 1) * m + (m - 1)) = 1 + i'' * m + (m - 1) := by
        rw [hsuc]; simp [htm]
      have hs : (if i''.succ = 0 then (0 : Fin 2) else if t + 1 < m then 0 else 1) = 1 := by
        rw [hsuc]; simp [htm]
      exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ hidx hs)

private lemma mulLayerBit_inv (n m : ℕ) (hnm : 0 < n ∧ 0 < m)
    (pBits : Fin n → Bool) (qBits : Fin m → Bool) :
    let x : Fin (n + m) → Fin 2 := fun i ↦ boolToFin2 (concatBits pBits qBits i)
    ∀ (i : ℕ) (hi : i ≤ n),
      bitsToNat (mulLayerBit n m hnm x i hi) =
        partialProductSum (bitsToNat pBits) (bitsToNat qBits) i := by
  intro x i
  induction i with
  | zero => intro hi; simp [mulLayerBit, bitsToNat_def]
  | succ i' ih =>
    intro hi
    have hi' : i' < n := hi
    have ih' := ih (Nat.le_of_lt hi')
    let b := bitsToNat (mulLayerBit n m hnm x i' (Nat.le_of_lt hi'))
    let q := bitsToNat qBits
    let term := if pBits ⟨i', hi'⟩ then 2 ^ i' * q else 0
    have hb : b < 2 ^ (i' + m) := bitsToNat_lt _
    have hterm_lt : term < 2 ^ (i' + m) := by
      dsimp [term]; split_ifs
      · rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (bitsToNat_lt _) (Nat.two_pow_pos i')
      · exact Nat.two_pow_pos (i' + m)
    have hterm_low : ∀ j, j < i' → term.testBit j = false := by
      intro j hj; dsimp [term]; split_ifs
      · rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [Nat.not_le_of_gt hj]
      · simp
    have hterm_bit : ∀ t (ht : t < m),
        term.testBit (i' + t) = (pBits ⟨i', hi'⟩ && qBits ⟨t, ht⟩) := by
      intro t ht; dsimp [term]; cases hp : pBits ⟨i', hi'⟩
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [Nat.mul_comm, Nat.testBit_mul_two_pow]
        simp only [le_add_iff_nonneg_right, zero_le, decide_true, Nat.add_sub_cancel_left,
          Bool.true_and]
        exact testBit_bitsToNat_fin qBits ⟨t, ht⟩
    have hcarry_low : ∀ r, r ≤ i' → rippleAdderCarry b term r = false := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ihr =>
        rw [rippleAdderCarry_succ, ihr (Nat.le_of_lt hr), hterm_low r hr]
        cases b.testBit r <;> rfl
    have hbit_low : ∀ (r : ℕ) (hr : r < i'),
        mulLayerBit n m hnm x (i' + 1) hi ⟨r, by omega⟩ = rippleAdderBit b term r := by
      intro r hr
      have hr_lt : r < i' + m := by omega
      have hb_bit : b.testBit r = mulLayerBit n m hnm x i' (Nat.le_of_lt hi') ⟨r, hr_lt⟩ :=
        testBit_bitsToNat_fin _ ⟨r, hr_lt⟩
      rw [rippleAdderBit_def, hcarry_low r (Nat.le_of_lt hr), hterm_low r hr, hb_bit]
      have hxor : fullAdderSum false
          (mulLayerBit n m hnm x i' (Nat.le_of_lt hi') ⟨r, hr_lt⟩) false =
          mulLayerBit n m hnm x i' (Nat.le_of_lt hi') ⟨r, hr_lt⟩ := by
        cases mulLayerBit n m hnm x i' (Nat.le_of_lt hi') ⟨r, hr_lt⟩ <;> rfl
      rw [hxor]
      rcases Nat.eq_zero_or_pos i' with rfl | hi0
      · omega
      · obtain ⟨i'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
        rw [mulLayerBit_succ_eq, mulLayerBit_succ_eq]
        simp only [hr, ↓reduceDIte]
        by_cases hri : r < i''
        · simp [hri]
        · have hreq : r = i'' := by omega
          subst hreq; simp only [hri, ↓reduceDIte, Nat.sub_self, hnm.2]
          exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ (by simp) rfl)
    have hstep_t : ∀ t (ht : t < m),
        fin2ToBool ((mulCircuit n m).gateVal x ⟨1 + i' * m + t, mulLayerGate_lt hnm hi' ht⟩ 0) =
          rippleAdderBit b term (i' + t) ∧
        fin2ToBool ((mulCircuit n m).gateVal x ⟨1 + i' * m + t, mulLayerGate_lt hnm hi' ht⟩ 1) =
          rippleAdderCarry b term (i' + t + 1) := by
      intro t; induction t with
      | zero =>
        intro ht
        have hs := mulCircuit_gateVal_step hnm x hi' ht
        have hc0 : fin2ToBool ((mulCircuit n m).gateVal x ⟨0, mulZeroGate_lt hnm⟩ 0) =
            rippleAdderCarry b term (i' + 0) := by
          rw [mulCircuit_gateVal_zero n m hnm x, fin2ToBool_zero, Nat.add_zero,
            hcarry_low i' le_rfl]
        have hold := mulLayerBit_prev_old hnm x hi' ht
        have hprod : (fin2ToBool (x ⟨i', by omega⟩) && fin2ToBool (x ⟨n + 0, by omega⟩)) =
            term.testBit (i' + 0) := by
          rw [hterm_bit 0 ht]; dsimp [x]; simp [concatBits, hi']
        have hs1 := hs.1; have hs2 := hs.2
        dsimp only at hs1 hs2
        have hce : fin2ToBool ((mulCircuit n m).gateVal x
            ⟨if (0 : ℕ) = 0 then 0 else 1 + i' * m + (0 - 1), by
              split_ifs <;> [exact mulZeroGate_lt hnm; exact mulLayerGate_lt hnm hi' (by omega)]⟩
            (if (0 : ℕ) = 0 then 0 else 1)) = rippleAdderCarry b term (i' + 0) := hc0
        constructor
        · rw [hs1, fin2ToBool_boolToFin2, hce, hold, hprod]; rfl
        · rw [hs2, fin2ToBool_boolToFin2, hce, hold, hprod]; rfl
      | succ t' iht =>
        intro ht
        have ih_t := iht (Nat.lt_of_succ_lt ht)
        have hs := mulCircuit_gateVal_step hnm x hi' ht
        have hc1 : fin2ToBool ((mulCircuit n m).gateVal x
            ⟨1 + i' * m + t', mulLayerGate_lt hnm hi' (Nat.lt_of_succ_lt ht)⟩ 1) =
            rippleAdderCarry b term (i' + (t' + 1)) := by
          simpa [Nat.add_assoc] using ih_t.2
        have hold := mulLayerBit_prev_old hnm x hi' ht
        have hprod : (fin2ToBool (x ⟨i', by omega⟩) &&
            fin2ToBool (x ⟨n + (t' + 1), by omega⟩)) = term.testBit (i' + (t' + 1)) := by
          rw [hterm_bit (t' + 1) ht]; dsimp [x]; simp [concatBits, hi']
        have hs1 := hs.1; have hs2 := hs.2
        dsimp only at hs1 hs2
        have hce : fin2ToBool ((mulCircuit n m).gateVal x
            ⟨if t' + 1 = 0 then 0 else 1 + i' * m + (t' + 1 - 1), by
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              exact mulLayerGate_lt hnm hi' (by omega)⟩
            (if t' + 1 = 0 then 0 else 1)) = rippleAdderCarry b term (i' + (t' + 1)) := by
          rw [← hc1]
          exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ (by simp) (by simp))
        constructor
        · rw [hs1, fin2ToBool_boolToFin2, hce, hold, hprod]; rfl
        · rw [hs2, fin2ToBool_boolToFin2, hce, hold, hprod]; rfl
    have hfin_eq : bitsToNat (mulLayerBit n m hnm x (i' + 1) hi) =
        bitsToNat (fun j : Fin (i' + m + 1) ↦
          if (j : ℕ) < i' + m then rippleAdderBit b term j
          else rippleAdderCarry b term (i' + m)) := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_bitsToNat, testBit_bitsToNat]
      by_cases hk : k < i' + m + 1
      · have hk' : k < i' + 1 + m := by omega
        simp only [hk', ↓reduceDIte, hk]
        by_cases hk1 : k < i'
        · simp only [show k < i' + m by omega, ↓reduceIte]; exact hbit_low k hk1
        · by_cases hk2 : k < i' + m
          · simp only [hk2, ↓reduceIte]
            have hsub : k - i' < m := by omega
            rw [mulLayerBit_succ_eq]
            simp only [hk1, ↓reduceDIte, hsub]
            have hadd : i' + (k - i') = k := by omega
            simpa [hadd] using (hstep_t (k - i') hsub).1
          · simp only [hk2, ↓reduceIte]
            have hnot2 : ¬ k - i' < m := by omega
            rw [mulLayerBit_succ_eq]
            simp only [hk1, ↓reduceDIte, hnot2]
            have hadd : i' + (m - 1) + 1 = i' + m := by omega
            have hkeq : k = i' + m := by omega
            have hs_m := (hstep_t (m - 1) (Nat.sub_lt hnm.2 Nat.one_pos)).2
            rw [hadd] at hs_m
            simpa [hkeq] using hs_m
      · have hk' : ¬ k < i' + 1 + m := by omega
        simp [hk, hk']
    rw [hfin_eq, bitsToNat_rippleAdder_exact hb hterm_lt]
    change bitsToNat (mulLayerBit n m hnm x i' (Nat.le_of_lt hi')) + term = _
    rw [ih', partialProductSum_succ, testBit_bitsToNat_fin pBits ⟨i', hi'⟩]
    dsimp [term, q]
    cases pBits ⟨i', hi'⟩ <;> simp

/-- Correctness of `mulCircuit`: evaluating `mulCircuit n m` on concatenated `n`-bit and `m`-bit
Boolean inputs computes the exact `(n + m)`-bit product `bitsToNat pBits * bitsToNat qBits`. -/
theorem mulCircuit_eval_eq_mul (n m : ℕ) (pBits : Fin n → Bool) (qBits : Fin m → Bool) :
    bitsToNat (fun r : Fin (n + m) ↦
      fin2ToBool ((mulCircuit n m).eval (fun i ↦ boolToFin2 (concatBits pBits qBits i)) r)) =
    bitsToNat pBits * bitsToNat qBits := by
  let x : Fin (n + m) → Fin 2 := fun i ↦ boolToFin2 (concatBits pBits qBits i)
  by_cases hnm : 0 < n ∧ 0 < m
  · have hinv := mulLayerBit_inv n m hnm pBits qBits n le_rfl
    have hout : (fun r : Fin (n + m) ↦ fin2ToBool ((mulCircuit n m).eval x r)) =
        mulLayerBit n m hnm x n le_rfl := by
      funext r
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm.1)
      have hn1 : n = n' + 1 := hn'
      have hlayer : ∀ (hi : n' + 1 ≤ n) (r' : Fin (n' + 1 + m)),
          mulLayerBit n m hnm x n le_rfl (Fin.cast (by omega) r') =
            mulLayerBit n m hnm x (n' + 1) hi r' := by
        intro hi r'; subst hn'; rfl
      rw [DetCircuit.eval_apply, DetCircuit.wireVal_inr]
      let r' : Fin (n' + 1 + m) := Fin.cast (by omega) r
      have hcast : mulLayerBit n m hnm x n le_rfl r =
          mulLayerBit n m hnm x (n' + 1) (by omega) r' := by
        simpa [r'] using hlayer (by omega) r'
      rw [hcast, mulLayerBit_succ_eq]
      have hr'_val : r'.1 = r.1 := rfl
      by_cases hr1 : (r : ℕ) < n
      · have hs : (if h : 0 < n ∧ 0 < m then if (r : ℕ) < n then (0 : Fin 2)
            else if (r : ℕ) + 1 < n + m then 0 else 1 else 0) = 0 := by
          simp [hnm, hr1]
        rcases (by omega : (r : ℕ) < n' ∨ (r : ℕ) = n') with hr_lt | hr_eq
        · have hr1' : (r' : ℕ) < n' := by simpa [r'] using hr_lt
          simp only [hr1', ↓reduceDIte]
          have ha : (if h : 0 < n ∧ 0 < m then
              if (r : ℕ) < n then 1 + r.1 * m
              else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
              else 1 + (n - 1) * m + (m - 1) else r.1) = 1 + r'.1 * m := by
            simp [hnm, hr1, hr'_val]
          exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ ha hs)
        · have hnot : ¬ (r' : ℕ) < n' := by simp [r', hr_eq]
          have hsub : (r' : ℕ) - n' < m := by simp [r', hr_eq, hnm.2]
          simp only [hnot, ↓reduceDIte, hsub]
          have ha : (if h : 0 < n ∧ 0 < m then
              if (r : ℕ) < n then 1 + r.1 * m
              else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
              else 1 + (n - 1) * m + (m - 1) else r.1) = 1 + n' * m + (r'.1 - n') := by
            have h1 : (if h : 0 < n ∧ 0 < m then
                if (r : ℕ) < n then 1 + r.1 * m
                else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
                else 1 + (n - 1) * m + (m - 1) else r.1) = 1 + r.1 * m := by
              simp [hnm, hr1]
            rw [h1, hr'_val, hr_eq, Nat.sub_self, Nat.add_zero]
          exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ ha hs)
      · by_cases hr2 : (r : ℕ) + 1 < n + m
        · have hs : (if h : 0 < n ∧ 0 < m then if (r : ℕ) < n then (0 : Fin 2)
              else if (r : ℕ) + 1 < n + m then 0 else 1 else 0) = 0 := by
            simp [hnm, hr1, hr2]
          have hnot : ¬ (r' : ℕ) < n' := by simp [r']; omega
          have hsub : (r' : ℕ) - n' < m := by simp [r']; omega
          simp only [hnot, ↓reduceDIte, hsub]
          have ha : (if h : 0 < n ∧ 0 < m then
              if (r : ℕ) < n then 1 + r.1 * m
              else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
              else 1 + (n - 1) * m + (m - 1) else r.1) = 1 + n' * m + (r'.1 - n') := by
            have h1 : (if h : 0 < n ∧ 0 < m then
                if (r : ℕ) < n then 1 + r.1 * m
                else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
                else 1 + (n - 1) * m + (m - 1) else r.1) =
                1 + (n - 1) * m + (r.1 - n + 1) := by
              simp [hnm, hr1, hr2]
            have hsub1 : n - 1 = n' := by omega
            have hr_sub : r.1 - n + 1 = r'.1 - n' := by rw [hr'_val]; omega
            rw [h1, hsub1, hr_sub]
          exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ ha hs)
        · have hs : (if h : 0 < n ∧ 0 < m then if (r : ℕ) < n then (0 : Fin 2)
              else if (r : ℕ) + 1 < n + m then 0 else 1 else 0) = 1 := by
            simp [hnm, hr1, hr2]
          have hnot1 : ¬ (r' : ℕ) < n' := by simp [r']; omega
          have hnot2 : ¬ (r' : ℕ) - n' < m := by simp [r']; omega
          simp only [hnot1, ↓reduceDIte, hnot2]
          have ha : (if h : 0 < n ∧ 0 < m then
              if (r : ℕ) < n then 1 + r.1 * m
              else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
              else 1 + (n - 1) * m + (m - 1) else r.1) = 1 + n' * m + (m - 1) := by
            have h1 : (if h : 0 < n ∧ 0 < m then
                if (r : ℕ) < n then 1 + r.1 * m
                else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
                else 1 + (n - 1) * m + (m - 1) else r.1) =
                1 + (n - 1) * m + (m - 1) := by
              simp [hnm, hr1, hr2]
            rw [h1, hn1, Nat.add_sub_cancel]
          exact congrArg fin2ToBool (mulCircuit_gateVal_congr x _ _ ha hs)
    rw [hout, hinv, partialProductSum_eq_mul (bitsToNat_lt pBits), Nat.mul_comm]
  · have hmul0 : bitsToNat pBits * bitsToNat qBits = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [bitsToNat_def]
      · have hm0 : m = 0 := by omega
        subst hm0; simp [bitsToNat_def]
    rw [hmul0]
    have hzero : ∀ r : Fin (n + m), fin2ToBool ((mulCircuit n m).eval x r) = false := by
      intro r
      rw [DetCircuit.eval_apply, DetCircuit.wireVal_inr, DetCircuit.gateVal_eq]
      have hgate := detGate_eq_eval (mulGate_deg n m hnm
        ⟨if hnm' : 0 < n ∧ 0 < m then
            if (r : ℕ) < n then 1 + r.1 * m
            else if (r : ℕ) + 1 < n + m then 1 + (n - 1) * m + (r.1 - n + 1)
            else 1 + (n - 1) * m + (m - 1) else r.1,
          by simp [mulNumGates, hnm, r.isLt]⟩)
        (fun w ↦ (mulCircuit n m).wireVal x w.toTotalWire)
      have hval := congrFun hgate
        (if hnm' : 0 < n ∧ 0 < m then
          if (r : ℕ) < n then 0 else if (r : ℕ) + 1 < n + m then 0 else 1 else 0)
      exact congrArg fin2ToBool hval
    simp only [bitsToNat_def]
    exact Finset.sum_eq_zero fun r _ ↦ by
      have hz := hzero r
      change (if fin2ToBool ((mulCircuit n m).eval x r) = true then 2 ^ (r : ℕ) else 0) = 0
      rw [hz]; rfl

/-- Concrete evaluation witness for `mulCircuit`: `3 * 5 = 15` on `2`-bit and `3`-bit inputs. -/
theorem mulCircuit_example_3_5 :
    bitsToNat (fun r : Fin (2 + 3) ↦
      fin2ToBool ((mulCircuit 2 3).eval
        (fun i ↦ boolToFin2 (concatBits (natToBits 2 3) (natToBits 3 5) i)) r)) = 15 := by
  rw [mulCircuit_eval_eq_mul, bitsToNat_natToBits_of_lt (by omega),
    bitsToNat_natToBits_of_lt (by omega)]

end Papers.arxiv_2508_00907
