module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Kohl, "Integer Factoring with
   Unoperations", arXiv:2510.08027, https://arxiv.org/abs/2510.08027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unoperations, Unaddition, Unmultiplication, and Classical Binary Arithmetic

This module formalizes the foundational definitions and classical digital circuits from
Paul Kohl, *Integer Factoring with Unoperations* (`arXiv:2510.08027`):

- Section 2.1 (`subsec:Unoperations`): the unoperation `unop` of an operator `O` and its
  coincidence with the functional inverse on bijections and with the conjugate transpose
  (`Matrix.conjTranspose`) on unitary operators.
- Section 2.2: unaddition `unadd` on `ℕ` and the concrete evaluation
  `unadd 3 = {(0, 3), (1, 2), (2, 1), (3, 0)}`.
- Section 3.1: MSB-first binary representation on `Cslib.BitString n`, the 1-bit full-adder
  (including the counterexample to the literal unweighted Eq. `eq:Full-Adder` and the sharp
  weighted identity), and the `n`-bit classical Ripple-Carry-Adder (RCA).
- Section 3.5 (`subsec:Unmultiplication`): unmultiplication `unmul` on `ℕ` and the `n`-bit
  classical shift-and-add binary multiplier built from conditional `n`-bit RCAs.

## Main definitions

- `Papers.arxiv_2510_08027.unop`: the unoperation `O ⁻¹' {y}` of a map `O`.
- `Papers.arxiv_2510_08027.unadd`, `Papers.arxiv_2510_08027.unmul`: unaddition and
  unmultiplication on `ℕ`.
- `Papers.arxiv_2510_08027.msbVal`, `Papers.arxiv_2510_08027.natToMsbBits`: MSB-first
  binary decoding (via `Cslib.BitString.binaryValue`) and encoding on `Cslib.BitString n`.
- `Papers.arxiv_2510_08027.fullAdder`, `Papers.arxiv_2510_08027.rca`: classical 1-bit
  full-adder and `n`-bit Ripple-Carry-Adder.
- `Papers.arxiv_2510_08027.classicalMultiplier`: classical `n`-bit shift-and-add binary
  multiplier.

## Main results

- `Papers.arxiv_2510_08027.unop_bijective_eq_singleton`,
  `Papers.arxiv_2510_08027.unop_unitaryEquiv_eq_singleton`,
  `Papers.arxiv_2510_08027.unop_unitaryMatrix_mulVec_eq_singleton`: unoperations coincide
  with inverses on bijections and with conjugate transposes on unitaries.
- `Papers.arxiv_2510_08027.unadd_three`: `unadd 3 = {(0, 3), (1, 2), (2, 1), (3, 0)}`.
- `Papers.arxiv_2510_08027.fullAdder_literal_eq_counterexample`,
  `Papers.arxiv_2510_08027.fullAdder_spec`: counterexample to the unweighted literal
  Eq. `eq:Full-Adder` and the sharp weighted full-adder identity.
- `Papers.arxiv_2510_08027.rca_spec`: correctness of the `n`-bit Ripple-Carry-Adder.
- `Papers.arxiv_2510_08027.classicalMultiplier_spec`: correctness of the `n`-bit classical
  binary multiplier.
-/

public section

namespace Papers.arxiv_2510_08027

open Cslib Cslib.BitString Cslib.Quantum Matrix

/-! ### Section 2.1: Unoperations -/

/-- The unoperation `Un(O)(y) := {x | O x = y}` of an operation `O : α → β`
(`main.tex`, Section 2.1, Eq. 2). -/
def unop {α β : Type*} (O : α → β) (y : β) : Set α :=
  O ⁻¹' {y}

/-- Membership characterization for `unop`. -/
@[simp] theorem mem_unop {α β : Type*} (O : α → β) (y : β) (x : α) :
    x ∈ unop O y ↔ O x = y :=
  Iff.rfl

/-- For an equivalence `e : α ≃ β`, its unoperation produces the singleton `{e.symm y}`
(`main.tex`, Section 2.1). -/
@[simp] theorem unop_equiv_eq_singleton {α β : Type*} (e : α ≃ β) (y : β) :
    unop e y = {e.symm y} := by
  ext x
  simp only [mem_unop, Set.mem_singleton_iff]
  exact e.eq_symm_apply.symm

/-- For a bijective operation `O : α → β`, its unoperation coincides with the unique inverse
function `f : β → α` (`main.tex`, Section 2.1). -/
theorem unop_bijective_eq_singleton {α β : Type*} {O : α → β} (hO : Function.Bijective O) :
    ∃ f : β → α, Function.LeftInverse f O ∧ Function.RightInverse f O ∧
      ∀ y, unop O y = {f y} := by
  let e := Equiv.ofBijective O hO
  exact ⟨e.symm, e.left_inv, e.right_inv, fun y ↦ unop_equiv_eq_singleton e y⟩

/-- In the quantum-mechanical framework, the unoperation of a unitary operator `unitaryEquiv U`
coincides with applying its inverse (adjoint) `unitaryEquiv U⁻¹` (`main.tex`, Section 2.1). -/
theorem unop_unitaryEquiv_eq_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unop (unitaryEquiv U) ψ = {unitaryEquiv U⁻¹ ψ} := by
  ext φ
  simp only [mem_unop, Set.mem_singleton_iff]
  constructor
  · intro h
    calc φ = unitaryEquiv 1 φ := (unitaryEquiv_one φ).symm
      _ = unitaryEquiv (U⁻¹ * U) φ := by rw [inv_mul_cancel]
      _ = unitaryEquiv U⁻¹ (unitaryEquiv U φ) := unitaryEquiv_mul U⁻¹ U φ
      _ = unitaryEquiv U⁻¹ ψ := by rw [h]
  · rintro rfl
    rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]

/-- Matrix form of unitary unoperation: for `U ∈ unitaryGroup ι ℂ`, the preimage of `w` under
`v ↦ U *ᵥ v` is the singleton `{Uᴴ *ᵥ w}` given by the conjugate transpose
(`main.tex`, Section 2.1). -/
theorem unop_unitaryMatrix_mulVec_eq_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (w : ι → ℂ) :
    unop (fun v : ι → ℂ ↦ (U : Matrix ι ι ℂ) *ᵥ v) w = {(U : Matrix ι ι ℂ)ᴴ *ᵥ w} := by
  have hLU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hRU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp U.2)
  ext v
  simp only [mem_unop, Set.mem_singleton_iff]
  constructor
  · intro h
    calc v = (1 : Matrix ι ι ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *ᵥ v := by rw [hLU]
      _ = (U : Matrix ι ι ℂ)ᴴ *ᵥ ((U : Matrix ι ι ℂ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (U : Matrix ι ι ℂ)ᴴ *ᵥ w := by rw [h]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, hRU, Matrix.one_mulVec]

/-! ### Section 2.2 & Section 3.5: Unaddition and Unmultiplication -/

/-- Unaddition `Un(+)(s) = {(a, b) ∈ ℕ × ℕ | a + b = s}` (`main.tex`, Section 2.2). -/
def unadd (s : ℕ) : Set (ℕ × ℕ) :=
  unop (fun p : ℕ × ℕ ↦ p.1 + p.2) s

/-- Membership characterization for `unadd`. -/
@[simp] theorem mem_unadd (s : ℕ) (p : ℕ × ℕ) : p ∈ unadd s ↔ p.1 + p.2 = s :=
  Iff.rfl

/-- Concrete evaluation of unaddition at `3`:
`Un(+)(3) = {(0, 3), (1, 2), (2, 1), (3, 0)}` (`main.tex`, Section 2.2, Eq. 3). -/
theorem unadd_three : unadd 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_unadd, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- Finite set of all natural-number pairs summing to `s`. -/
def unaddFinset (s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (s + 1)).image fun a ↦ (a, s - a)

/-- `unaddFinset s` coincides with `unadd s` as a set. -/
@[simp] theorem coe_unaddFinset (s : ℕ) : (unaddFinset s : Set (ℕ × ℕ)) = unadd s := by
  ext ⟨a, b⟩
  simp only [unaddFinset, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
    Prod.mk.injEq, mem_unadd]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    omega
  · intro h
    exact ⟨a, by omega, rfl, by omega⟩

/-- There are exactly `s + 1` natural-number pairs summing to `s`. -/
@[simp] theorem card_unaddFinset (s : ℕ) : (unaddFinset s).card = s + 1 := by
  rw [unaddFinset, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  exact (Prod.mk.inj h).1

/-- Unmultiplication `Un(×)(p) = {(x, y) ∈ ℕ × ℕ | x * y = p}` (`main.tex`, Section 3.5). -/
def unmul (p : ℕ) : Set (ℕ × ℕ) :=
  unop (fun q : ℕ × ℕ ↦ q.1 * q.2) p

/-- Membership characterization for `unmul`. -/
@[simp] theorem mem_unmul (p : ℕ) (q : ℕ × ℕ) : q ∈ unmul p ↔ q.1 * q.2 = p :=
  Iff.rfl

/-- Concrete evaluation of unmultiplication at `6`:
`Un(×)(6) = {(1, 6), (2, 3), (3, 2), (6, 1)}`. -/
theorem unmul_six : unmul 6 = {(1, 6), (2, 3), (3, 2), (6, 1)} := by
  ext ⟨x, y⟩
  simp only [mem_unmul, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx0 : 0 < x := Nat.pos_of_ne_zero fun hx ↦ by simp [hx] at h
    have hy0 : 0 < y := Nat.pos_of_ne_zero fun hy ↦ by simp [hy] at h
    have hx : x ≤ 6 := by nlinarith
    have hy : y ≤ 6 := by nlinarith
    interval_cases x <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### MSB-First Binary Encoding on `Cslib.BitString n` -/

/-- The natural number encoded by an `n`-bit string `x : Cslib.BitString n` in MSB-first order
(`x 0` is the MSB, `x (n - 1)` is the LSB), defined via `Cslib.BitString.binaryValue`. -/
def msbVal {n : ℕ} (x : BitString n) : ℕ :=
  binaryValue (List.ofFn x)

/-- Encode a natural number `k` (modulo `2 ^ n`) as an `n`-bit string in MSB-first order. -/
def natToMsbBits (n k : ℕ) : BitString n :=
  fun i ↦ k.testBit (n - 1 - i.val)

/-- `msbVal` on the empty bit string is `0`. -/
@[simp] theorem msbVal_zero_len (x : BitString 0) : msbVal x = 0 := by
  simp [msbVal, binaryValue]

/-- `msbVal` of a `1`-bit string is its single bit. -/
@[simp] theorem msbVal_one_len (x : BitString 1) : msbVal x = (x 0).toNat := by
  simp [msbVal, binaryValue]

/-- Explicit expansion of `msbVal` on a 3-bit string `![b₀, b₁, b₂]`. -/
theorem msbVal_three (x : BitString 3) :
    msbVal x = 4 * (x 0).toNat + 2 * (x 1).toNat + (x 2).toNat := by
  change 2 * (2 * (2 * 0 + (x 0).toNat) + (x 1).toNat) + (x 2).toNat =
    4 * (x 0).toNat + 2 * (x 1).toNat + (x 2).toNat
  ring

/-- Appending a least significant bit doubles `msbVal` and adds the new bit. -/
theorem msbVal_snoc {n : ℕ} (x : BitString n) (b : Bool) :
    msbVal (Fin.snoc x b) = 2 * msbVal x + b.toNat := by
  rw [msbVal, List.ofFn_succ', Fin.snoc_last, List.concat_eq_append, binaryValue_snoc]
  have hinit : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ Bool) x b i.castSucc) = x :=
    funext fun i ↦ by simp
  rw [hinit, msbVal]

/-- Splitting off the least significant bit of an `(n + 1)`-bit string. -/
theorem msbVal_succ_last {n : ℕ} (x : BitString (n + 1)) :
    msbVal x = 2 * msbVal (Fin.init x) + (x (Fin.last n)).toNat := by
  have hx : Fin.snoc (Fin.init x) (x (Fin.last n)) = x := Fin.snoc_init_self x
  conv_lhs => rw [← hx]
  exact msbVal_snoc (Fin.init x) (x (Fin.last n))

/-- Prepending a most significant bit adds `b * 2 ^ n` to `msbVal`. -/
theorem msbVal_cons {n : ℕ} (b : Bool) (x : BitString n) :
    msbVal (Fin.cons b x) = b.toNat * 2 ^ n + msbVal x := by
  induction n with
  | zero =>
    simp [msbVal, binaryValue]
  | succ n ih =>
    rw [msbVal_succ_last (Fin.cons b x), msbVal_succ_last x]
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ Bool) b x) =
        Fin.cons (α := fun _ ↦ Bool) b (Fin.init x) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hlast : (Fin.cons b x : BitString (n + 2)) (Fin.last (n + 1)) = x (Fin.last n) := rfl
    rw [hinit, hlast, ih, pow_succ]
    ring

/-- Splitting off the most significant bit of an `(n + 1)`-bit string. -/
theorem msbVal_succ_zero {n : ℕ} (x : BitString (n + 1)) :
    msbVal x = (x 0).toNat * 2 ^ n + msbVal (Fin.tail x) := by
  have hx : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  conv_lhs => rw [← hx]
  exact msbVal_cons (x 0) (Fin.tail x)

/-- Every `n`-bit string encodes a number strictly below `2 ^ n`. -/
theorem msbVal_lt {n : ℕ} (x : BitString n) : msbVal x < 2 ^ n := by
  simpa [msbVal] using binaryValue_lt_two_pow (List.ofFn x)

/-- `msbVal` is injective on `n`-bit strings. -/
theorem msbVal_injective {n : ℕ} : Function.Injective (msbVal (n := n)) := by
  intro x y h
  have hlist : List.ofFn x = List.ofFn y :=
    binaryValue_injective_of_length_eq (by simp) h
  funext i
  have hi := congrArg (fun l : List Bool ↦ l[i.val]?) hlist
  simpa using hi

/-- The all-zero `n`-bit string encodes `0`. -/
@[simp] theorem msbVal_false (n : ℕ) : msbVal (fun _ : Fin n ↦ false) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [msbVal_succ_zero]
    have htail : Fin.tail (fun _ : Fin (n + 1) ↦ false) = fun _ : Fin n ↦ false := rfl
    rw [htail, ih]
    simp

/-- An `n`-bit string encodes `0` iff all its bits are `false`. -/
theorem msbVal_eq_zero_iff {n : ℕ} (x : BitString n) : msbVal x = 0 ↔ x = fun _ ↦ false := by
  constructor
  · intro h
    exact msbVal_injective (h.trans (msbVal_false n).symm)
  · rintro rfl
    exact msbVal_false n

/-- Explicit weighted-sum formula for `msbVal`. -/
theorem msbVal_eq_sum {n : ℕ} (x : BitString n) :
    msbVal x = ∑ i : Fin n, (x i).toNat * 2 ^ (n - 1 - i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [msbVal_succ_zero, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.tail, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : n - 1 - i.val = n - (i.val + 1) := by omega
    rw [hexp]

/-- `msbVal` is invariant under index-type casts `Fin.cast`. -/
theorem msbVal_comp_cast {m n : ℕ} (h : m = n) (x : BitString n) :
    msbVal (x ∘ Fin.cast h) = msbVal x := by
  subst h
  rfl

/-- Splitting an `(a + b)`-bit string into its `a` MSBs and `b` LSBs. -/
theorem msbVal_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    msbVal (Fin.append u v) = msbVal u * 2 ^ b + msbVal v := by
  induction b with
  | zero =>
    have huv : Fin.append u v = u := by
      funext i
      simpa using Fin.append_left u v i
    rw [huv]
    simp
  | succ b ih =>
    let w : BitString (a + b + 1) := Fin.append (m := a) (n := b + 1) u v
    change msbVal w = _
    rw [msbVal_succ_last w, msbVal_succ_last v]
    have hinit : Fin.init w = Fin.append (m := a) (n := b) u (Fin.init v) := by
      funext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [w, Fin.init, Fin.append_left]
        have hcast : (Fin.castAdd b j).castSucc = Fin.castAdd (b + 1) j := rfl
        rw [hcast, Fin.append_left]
      · simp only [w, Fin.init, Fin.append_right]
        have hnat : (Fin.natAdd a j).castSucc = Fin.natAdd a j.castSucc := rfl
        rw [hnat, Fin.append_right]
    have hlast : w (Fin.last (a + b)) = v (Fin.last b) := by
      have h : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := rfl
      change Fin.append (m := a) (n := b + 1) u v (Fin.last (a + b)) = v (Fin.last b)
      rw [h, Fin.append_right]
    rw [hinit, hlast, ih, pow_succ]
    ring

/-- Decoding `natToMsbBits n k` gives `k % 2 ^ n`. -/
theorem msbVal_natToMsbBits (n k : ℕ) : msbVal (natToMsbBits n k) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [msbVal_succ_last]
    have hinit : Fin.init (natToMsbBits (n + 1) k) = natToMsbBits n (k / 2) := by
      funext i
      simp only [Fin.init, natToMsbBits, Fin.val_castSucc]
      have hidx : n + 1 - 1 - i.val = (n - 1 - i.val) + 1 := by omega
      rw [hidx, Nat.testBit_succ]
    have hbit : (natToMsbBits (n + 1) k (Fin.last n)).toNat = k % 2 := by
      simp only [natToMsbBits, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    rw [hinit, ih, hbit, pow_succ']
    have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have hdiv2 : k / 2 = 2 ^ n * (k / 2 / 2 ^ n) + k / 2 % 2 ^ n :=
      (Nat.div_add_mod (k / 2) (2 ^ n)).symm
    have hlt : 2 * (k / 2 % 2 ^ n) + k % 2 < 2 * 2 ^ n := by
      have h1 : k / 2 % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
      have h2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hdecomp : k = (2 * 2 ^ n) * (k / 2 / 2 ^ n) + (2 * (k / 2 % 2 ^ n) + k % 2) := by
      linarith
    conv_rhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Decoding `natToMsbBits n k` recovers `k` when `k < 2 ^ n`. -/
theorem msbVal_natToMsbBits_of_lt {n k : ℕ} (hk : k < 2 ^ n) :
    msbVal (natToMsbBits n k) = k := by
  rw [msbVal_natToMsbBits, Nat.mod_eq_of_lt hk]

/-- Re-encoding `msbVal x` in `n` bits recovers `x`. -/
@[simp] theorem natToMsbBits_msbVal {n : ℕ} (x : BitString n) :
    natToMsbBits n (msbVal x) = x :=
  msbVal_injective (msbVal_natToMsbBits_of_lt (msbVal_lt x))

/-- `natToMsbBits n 0` is the all-false bit string. -/
@[simp] theorem natToMsbBits_zero (n : ℕ) : natToMsbBits n 0 = fun _ ↦ false := by
  funext i
  simp [natToMsbBits]

/-! ### Section 3.1: Classical Full-Adder and Ripple-Carry-Adder -/

/-- Sum output bit `a ⊕ b ⊕ c_in` of a 1-bit full-adder (`main.tex`, Section 3.1). -/
def fullAdderSum (a b cIn : Bool) : Bool :=
  (a ^^ b) ^^ cIn

/-- Carry-out bit `maj3 a b c_in` of a 1-bit full-adder (`main.tex`, Section 3.1), reusing
`Cslib.Circuits.Boolean.maj3`. -/
def fullAdderCarry (a b cIn : Bool) : Bool :=
  Cslib.Circuits.Boolean.maj3 a b cIn

/-- 1-bit full-adder mapping `(c_in, b, a)` to `(c_out, sum)` (`main.tex`, Section 3.1). -/
def fullAdder (x : Bool × Bool × Bool) : Bool × Bool :=
  (fullAdderCarry x.2.2 x.2.1 x.1, fullAdderSum x.2.2 x.2.1 x.1)

/-- Counterexample to the literal unweighted Eq. `eq:Full-Adder` (`main.tex:182`):
for single bits `(a, b, c_in) = (1, 1, 0)`, the full-adder outputs `sum = 0, c_out = 1`,
for which `a + b + c_in = 2 ≠ 1 = sum + c_out`. The carry bit carries binary weight `2`. -/
theorem fullAdder_literal_eq_counterexample :
    ∃ a b cIn : Bool,
      a.toNat + b.toNat + cIn.toNat ≠
        (fullAdderSum a b cIn).toNat + (fullAdderCarry a b cIn).toNat :=
  ⟨true, true, false, by decide⟩

/-- Sharp weighted single-bit full-adder identity (`main.tex`, Section 3.1, Table 1):
`a + b + c_in = sum + 2 * c_out`, proved directly from
`Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`. -/
theorem fullAdder_spec (a b cIn : Bool) :
    a.toNat + b.toNat + cIn.toNat =
      (fullAdderSum a b cIn).toNat + 2 * (fullAdderCarry a b cIn).toNat :=
  (Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3 a b cIn).symm

/-- Equivalence between `fullAdder (cIn, b, a) = (cOut, sum)` and the weighted full-adder
arithmetic identity `a + b + c_in = sum + 2 * c_out`. -/
theorem fullAdder_eq_iff (cIn b a cOut sum : Bool) :
    fullAdder (cIn, b, a) = (cOut, sum) ↔
      a.toNat + b.toNat + cIn.toNat = sum.toNat + 2 * cOut.toNat := by
  cases cIn <;> cases b <;> cases a <;> cases cOut <;> cases sum <;>
    simp [fullAdder, fullAdderSum, fullAdderCarry, Cslib.Circuits.Boolean.maj3]

/-- Uniqueness of `(c_out, sum)` in the 1-bit full-adder arithmetic identity:
any `(c_out, sum)` satisfying `a + b + c_in = sum + 2 * c_out` equals the full-adder output. -/
theorem fullAdder_unique {a b cIn cOut sum : Bool}
    (h : a.toNat + b.toNat + cIn.toNat = sum.toNat + 2 * cOut.toNat) :
    cOut = fullAdderCarry a b cIn ∧ sum = fullAdderSum a b cIn := by
  have heq := (fullAdder_eq_iff cIn b a cOut sum).mpr h
  exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩

/-- Classical `n`-bit Ripple-Carry-Adder (`main.tex`, Section 3.1): ripples the carry from the
LSB (`n - 1`) to the MSB (`0`), returning `(c_out_0, sum)`. -/
def rca : {n : ℕ} → BitString n → BitString n → Bool → Bool × BitString n
  | 0, _, _, cIn => (cIn, Fin.elim0)
  | _ + 1, a, b, cIn =>
    let tailRes := rca (Fin.tail a) (Fin.tail b) cIn
    let cOut := fullAdderCarry (a 0) (b 0) tailRes.1
    let s0 := fullAdderSum (a 0) (b 0) tailRes.1
    (cOut, Fin.cons s0 tailRes.2)

/-- Correctness of the classical `n`-bit Ripple-Carry-Adder (`main.tex`, Section 3.1):
`2 ^ n * c_out + sum = a + b + c_in`. -/
theorem rca_spec {n : ℕ} (a b : BitString n) (cIn : Bool) :
    2 ^ n * (rca a b cIn).1.toNat + msbVal (rca a b cIn).2 =
      msbVal a + msbVal b + cIn.toNat := by
  induction n with
  | zero =>
    simp [rca]
  | succ n ih =>
    simp only [rca, msbVal_cons]
    have htail := ih (Fin.tail a) (Fin.tail b)
    have hbit := congrArg (· * 2 ^ n)
      (fullAdder_spec (a 0) (b 0) (rca (Fin.tail a) (Fin.tail b) cIn).1)
    rw [msbVal_succ_zero a, msbVal_succ_zero b, pow_succ]
    linarith

/-- Classical `n`-bit Ripple-Carry-Adder with initial LSB carry `c_in = 0`
(`main.tex`, Section 3.1). -/
theorem rca_spec_zero_carry {n : ℕ} (a b : BitString n) :
    2 ^ n * (rca a b false).1.toNat + msbVal (rca a b false).2 = msbVal a + msbVal b := by
  simpa using rca_spec a b false

/-! ### Section 3.5: Classical Shift-and-Add Binary Multiplier -/

/-- One stage of the classical shift-and-add binary multiplier: given an `n`-bit multiplicand `x`,
a single multiplier bit `yBit`, and an `n`-bit accumulator `acc`, adds `yBit * x` to `acc` via an
`n`-bit RCA and splits the `(n + 1)`-bit result into the new `n`-bit MSB accumulator and 1 LSB
product bit (`main.tex`, Section 3.5). -/
def multiplierStage {n : ℕ} (x : BitString n) (yBit : Bool) (acc : BitString n) :
    BitString n × Bool :=
  let summand : BitString n := if yBit then x else fun _ ↦ false
  let res := rca summand acc false
  let full : BitString (n + 1) := Fin.cons res.1 res.2
  (Fin.init full, full (Fin.last n))

/-- Arithmetic specification of a single classical multiplier stage. -/
theorem multiplierStage_spec {n : ℕ} (x : BitString n) (yBit : Bool) (acc : BitString n) :
    2 * msbVal (multiplierStage x yBit acc).1 + (multiplierStage x yBit acc).2.toNat =
      yBit.toNat * msbVal x + msbVal acc := by
  dsimp only [multiplierStage]
  rw [← msbVal_succ_last, msbVal_cons]
  have hrca := rca_spec_zero_carry (if yBit then x else fun _ ↦ false) acc
  cases yBit <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false,
    one_mul, zero_mul, msbVal_false, zero_add] at hrca ⊢ <;> linarith

private def multFold {n : ℕ} (x : BitString n) :
    {k : ℕ} → BitString k → BitString n → BitString n × BitString k
  | 0, _, acc => (acc, Fin.elim0)
  | _ + 1, ys, acc =>
    let step := multiplierStage x (ys (Fin.last _)) acc
    let rest := multFold x (Fin.init ys) step.1
    (rest.1, Fin.snoc rest.2 step.2)

private theorem multFold_spec {n k : ℕ} (x : BitString n) (ys : BitString k) (acc : BitString n) :
    2 ^ k * msbVal (multFold x ys acc).1 + msbVal (multFold x ys acc).2 =
      msbVal x * msbVal ys + msbVal acc := by
  induction k generalizing acc with
  | zero =>
    simp [multFold]
  | succ k ih =>
    simp only [multFold, msbVal_snoc]
    have hih := ih (Fin.init ys) (multiplierStage x (ys (Fin.last k)) acc).1
    have hstep := multiplierStage_spec x (ys (Fin.last k)) acc
    rw [msbVal_succ_last ys, pow_succ]
    linarith

/-- Classical `n`-bit shift-and-add binary multiplier built from `n` conditional `n`-bit RCAs,
mapping `n`-bit inputs `(x, y)` to their `2 * n`-bit product (`main.tex`, Section 3.5). -/
def classicalMultiplier {n : ℕ} (x y : BitString n) : BitString (2 * n) :=
  let res := multFold x y (fun _ ↦ false)
  (Fin.append res.1 res.2) ∘ Fin.cast (by omega : 2 * n = n + n)

/-- Correctness of the classical `n`-bit shift-and-add binary multiplier (`main.tex`, Sec. 3.5):
the `2 * n`-bit output represents the exact product `msbVal x * msbVal y`. -/
theorem classicalMultiplier_spec {n : ℕ} (x y : BitString n) :
    msbVal (classicalMultiplier x y) = msbVal x * msbVal y := by
  rw [classicalMultiplier, msbVal_comp_cast, msbVal_append]
  have h := multFold_spec x y (fun _ ↦ false)
  rw [msbVal_false, add_zero] at h
  linarith

end Papers.arxiv_2510_08027
