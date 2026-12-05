module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Operators, Operator Basis, and the Clifford Group

Formalizes Section 2 ("Preliminaries", `main.tex:117-136`) and the Pauli-basis and conjugation
prerequisites of Appendices A and B of Sowmitra Das, *"Measurement-Assisted Clifford Synthesis"*
(`arXiv:2511.19732`).

## Main definitions

* `Papers.arxiv_2511_19732.singlePauli`: single-qubit Pauli matrices `(I, Z, X, Y)` indexed by
  `Bool × Bool`, built directly from `Cslib.Quantum.{pauliX, pauliY, pauliZ}`.
* `Papers.arxiv_2511_19732.hermPauliString`: Hermitian involutive multi-qubit Pauli string
  `P(x, z) = i^{|{q | x q ∧ z q}|} X^x Z^z = ⨂_q P_{x_q, z_q}` built on
  `Cslib.Quantum.pauliString`.
* `Papers.arxiv_2511_19732.siteZ`, `Papers.arxiv_2511_19732.siteX`: single-qubit generators
  `Z_i` and `X_i` on an `ι`-qubit register.
* `Papers.arxiv_2511_19732.pauliCoeff`: Hilbert-Schmidt Pauli expansion coefficient
  `2^{-|ι|} Tr(P(x, z) E)`.
* `Papers.arxiv_2511_19732.IsPauliOp`: membership in the multi-qubit Pauli group `𝒫_ι`.
* `Papers.arxiv_2511_19732.IsClifford`: membership in the multi-qubit Clifford group.

## Main results

* `Papers.arxiv_2511_19732.hermPauliString_apply_eq_prod`: exact tensor-product factorization.
* `Papers.arxiv_2511_19732.eq_sum_pauliCoeff`, `Papers.arxiv_2511_19732.pauliCoeff_unique`:
  the `4^{|ι|}` Hermitian Pauli strings form a basis of the operator space `M_{2^{|ι|}}(ℂ)`.
* `Papers.arxiv_2511_19732.sum_normSq_pauliCoeff`: Parseval identity relating `∑ |α_{x,z}|²`
  to `2^{-|ι|} Tr(Eᴴ E)`.
* `Papers.arxiv_2511_19732.IsClifford.conj_hermPauliString`: conjugating any Hermitian Pauli
  string by a Clifford unitary yields a unique signed Hermitian Pauli string `± Q`.
* `Papers.arxiv_2511_19732.eq_smul_of_conj_pauli_eq`,
  `Papers.arxiv_2511_19732.eq_smul_of_conj_generators_eq`: a Clifford unitary is uniquely
  determined up to a global unit-modulus phase by its `2n` generator conjugations
  `(C Z_i Cᴴ, C X_i Cᴴ)`.
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Single-qubit Pauli operators -/

/-- The single-qubit Pauli operators `(P_{00}, P_{01}, P_{10}, P_{11}) = (I, Z, X, Y)`
(`main.tex:119-124`, `main.tex:541`), indexed by `(xBit, zBit) : Bool × Bool`. -/
noncomputable def singlePauli : Bool × Bool → Matrix Bool Bool ℂ
  | (false, false) => 1
  | (false, true) => pauliZ
  | (true, false) => pauliX
  | (true, true) => pauliY

@[simp] theorem singlePauli_false_false : singlePauli (false, false) = 1 := by rfl
@[simp] theorem singlePauli_false_true : singlePauli (false, true) = pauliZ := by rfl
@[simp] theorem singlePauli_true_false : singlePauli (true, false) = pauliX := by rfl
@[simp] theorem singlePauli_true_true : singlePauli (true, true) = pauliY := by rfl

/-- Entrywise formula for `singlePauli (a, b)`:
`P_{a,b}(y, w) = [w = y + a] · i^{a ∧ b} · (-1)^{b ∧ w}`. -/
theorem singlePauli_apply (a b y w : Bool) :
    singlePauli (a, b) y w =
      if w = y + a then
        (if a && b then Complex.I else 1) * (signVal (b && w) : ℂ)
      else 0 := by
  cases a <;> cases b <;> cases y <;> cases w <;>
    simp [singlePauli, pauliX_apply, pauliZ_apply, pauliY_apply, signVal]
    <;> rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem isHermitian_singlePauli (u : Bool × Bool) : (singlePauli u).IsHermitian := by
  rcases u with ⟨_ | _, _ | _⟩
  · exact isHermitian_one
  · exact pauliZ_isHermitian
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
@[simp] theorem singlePauli_mul_self (u : Bool × Bool) :
    singlePauli u * singlePauli u = 1 := by
  rcases u with ⟨_ | _, _ | _⟩
  · simp
  · exact pauliZ_mul_self
  · exact pauliX_mul_self
  · exact pauliY_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem singlePauli_mem_unitaryGroup (u : Bool × Bool) :
    singlePauli u ∈ unitaryGroup Bool ℂ :=
  (isHermitian_singlePauli u).mem_unitaryGroup_of_mul_self (singlePauli_mul_self u)

/-- Exact relation `Y = i X Z` for the single-qubit Pauli matrices. -/
theorem pauliY_eq_I_smul_pauliX_mul_pauliZ :
    pauliY = Complex.I • (pauliX * pauliZ) := by
  ext y w
  cases y <;> cases w <;> simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply, pauliY_apply]

/-- Exact relation `Z X = i Y` for the single-qubit Pauli matrices. -/
theorem pauliZ_mul_pauliX_eq_I_smul_pauliY :
    pauliZ * pauliX = Complex.I • pauliY := by
  ext y w
  cases y <;> cases w <;> simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply, pauliY_apply]

/-! ### Multi-qubit Hermitian Pauli strings -/

section YCount

variable {ι : Type*} [Fintype ι]

/-- Number of qubit coordinates where both `x` and `z` are `true` (i.e. local `Y` factors). -/
def yCount (x z : ι → Bool) : ℕ :=
  (Finset.univ.filter fun q => x q && z q).card

@[simp] theorem yCount_zero_left (z : ι → Bool) : yCount 0 z = 0 := by
  simp [yCount]

@[simp] theorem yCount_zero_right (x : ι → Bool) : yCount x 0 = 0 := by
  simp [yCount]

theorem yCount_eq_zero_of_disjoint {x z : ι → Bool} (h : ∀ q, x q = false ∨ z q = false) :
    yCount x z = 0 := by
  simp only [yCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_true_left]
  intro q
  rcases h q with hq | hq <;> simp [hq]

private theorem signVal_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    (signVal (∑ a ∈ s, f a) : ℂ) = ∏ a ∈ s, (signVal (f a) : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [show (0 : Bool) = false from rfl]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat, ← ih]
    exact_mod_cast signVal_xor (f a) (∑ b ∈ t, f b)

/-- Parity identity `(-1)^{yCount x z} = (-1)^{x ⬝ᵥ z}` connecting the `Y`-factor count to the
binary inner product `x ⬝ᵥ z`. -/
theorem neg_one_pow_yCount (x z : ι → Bool) :
    (-1 : ℂ) ^ yCount x z = (signVal (x ⬝ᵥ z) : ℂ) := by
  have hprod : (∏ q : ι, (signVal (x q && z q) : ℂ)) = (-1 : ℂ) ^ yCount x z := by
    have hterm : ∀ q : ι, (signVal (x q && z q) : ℂ) = if x q && z q then -1 else 1 := fun q => by
      cases x q <;> cases z q <;> simp [signVal]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, yCount]
  rw [← hprod, dotProduct, signVal_sum]
  rfl

private theorem two_pow_card_ne_zero : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 :=
  pow_ne_zero _ (by norm_num)

end YCount

section MultiQubit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugate of `Complex.I ^ k` equals `(-1)^k * Complex.I ^ k`. -/
private theorem star_I_pow (k : ℕ) : star (Complex.I ^ k) = (-1 : ℂ) ^ k * Complex.I ^ k := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  congr 1
  ring

/-- `Complex.I ^ k * Complex.I ^ k = (-1)^k`. -/
private theorem I_pow_mul_self (k : ℕ) : Complex.I ^ k * Complex.I ^ k = (-1 : ℂ) ^ k := by
  rw [← mul_pow, Complex.I_mul_I]

/-- Period-4 reduction for powers of `Complex.I`. -/
private theorem I_pow_mod_four (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Additive law for `ZMod 4` powers of `Complex.I`. -/
theorem I_pow_zmod4_add (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, I_pow_mod_four (a + b).val, I_pow_mod_four (a.val + b.val)]
  congr 1
  revert a b
  decide

/-- Injectivity of `k ↦ Complex.I ^ k.val` on `ZMod 4`. -/
theorem I_pow_zmod4_injective : Function.Injective (fun k : ZMod 4 => (Complex.I : ℂ) ^ k.val) := by
  intro a b hab
  have hz4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have h3 : (3 : ZMod 4).val = 3 := by decide
  rcases hz4 a with rfl | rfl | rfl | rfl <;> rcases hz4 b with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, pow_three, Complex.I_sq, Complex.ext_iff] at hab ⊢ <;>
    norm_num at hab

/-- The Hermitian involutive multi-qubit Pauli string `P(x, z) = ⨂_{q ∈ ι} P_{x_q, z_q}`, defined
by attaching the local `Y`-count phase `i^{yCount x z}` to `Cslib.Quantum.pauliString x z`. -/
noncomputable def hermPauliString (x z : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (Complex.I ^ yCount x z) • pauliString x z

/-- Relation between `hermPauliString x z` and `Cslib.Quantum.pauliString x z`. -/
theorem hermPauliString_eq_smul_pauliString (x z : ι → Bool) :
    hermPauliString x z = (Complex.I ^ yCount x z) • pauliString x z := by
  rfl

theorem hermPauliString_apply (x z y w : ι → Bool) :
    hermPauliString x z y w =
      if w = y + x then Complex.I ^ yCount x z * (signVal (z ⬝ᵥ w) : ℂ) else 0 := by
  rw [hermPauliString, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  split_ifs <;> simp

/-- **Exact tensor-product factorization** of `hermPauliString x z`: its matrix entries equal the
product of the local single-qubit Pauli entries `P_{x_q, z_q}(y_q, w_q)` (`main.tex:126`). -/
theorem hermPauliString_apply_eq_prod (x z y w : ι → Bool) :
    hermPauliString x z y w = ∏ q : ι, singlePauli (x q, z q) (y q) (w q) := by
  rw [hermPauliString_apply]
  by_cases hw : w = y + x
  · subst hw
    simp only [↓reduceIte]
    have hterm : ∀ q : ι,
        singlePauli (x q, z q) (y q) ((y + x) q) =
          (if x q && z q then Complex.I else 1) * (signVal (z q && (y + x) q) : ℂ) := fun q => by
      rw [singlePauli_apply, ite_eq_left_iff]
      intro hne
      exact (hne rfl).elim
    rw [Finset.prod_congr rfl fun q _ => hterm q, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    rw [dotProduct, signVal_sum]
    rfl
  · simp only [hw, ↓reduceIte]
    have hex : ∃ q : ι, w q ≠ y q + x q := by
      by_contra h
      push Not at h
      exact hw (funext h)
    obtain ⟨q₀, hq₀⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
    simp [singlePauli_apply, hq₀]

@[simp] theorem hermPauliString_zero_right (x : ι → Bool) :
    hermPauliString x 0 = pauliXPow x := by
  simp [hermPauliString, pauliString, pauliZPow_zero]

@[simp] theorem hermPauliString_zero_left (z : ι → Bool) :
    hermPauliString 0 z = pauliZPow z := by
  simp [hermPauliString, pauliString, pauliXPow_zero]

theorem hermPauliString_zero_zero :
    hermPauliString (0 : ι → Bool) 0 = 1 := by
  simp [pauliXPow_zero]

/-- Every multi-qubit Hermitian Pauli string `P(x, z)` is Hermitian (`Pᴴ = P`). -/
theorem isHermitian_hermPauliString (x z : ι → Bool) :
    (hermPauliString x z).IsHermitian := by
  rw [IsHermitian, hermPauliString, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliZPow_isHermitian z).eq, (pauliXPow_isHermitian x).eq, pauliZPow_mul_pauliXPow,
    smul_smul, star_I_pow, neg_one_pow_yCount]
  have hsq : (signVal (x ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ z) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (x ⬝ᵥ z)
  have hcoeff :
      (signVal (x ⬝ᵥ z) : ℂ) * Complex.I ^ yCount x z * (signVal (x ⬝ᵥ z) : ℂ) =
        Complex.I ^ yCount x z := by
    linear_combination Complex.I ^ yCount x z * hsq
  rw [hcoeff]

/-- Every multi-qubit Hermitian Pauli string squares to the identity (`P * P = 1`). -/
@[simp] theorem hermPauliString_mul_self (x z : ι → Bool) :
    hermPauliString x z * hermPauliString x z = 1 := by
  rw [hermPauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_pow_mul_self,
    neg_one_pow_yCount, pauliString, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow z),
    pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliXPow x), pauliXPow_mul_self, Matrix.one_mul, pauliZPow_mul_self]
  have hsq : (signVal (x ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ z) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (x ⬝ᵥ z)
  rw [hsq, one_smul]

/-- Every multi-qubit Hermitian Pauli string is unitary. -/
theorem hermPauliString_mem_unitaryGroup (x z : ι → Bool) :
    hermPauliString x z ∈ unitaryGroup (ι → Bool) ℂ :=
  (isHermitian_hermPauliString x z).mem_unitaryGroup_of_mul_self (hermPauliString_mul_self x z)

/-- Explicit phase exponent in `ZMod 4` for multiplying two Hermitian Pauli strings. -/
def pauliMulPhase (x z x' z' : ι → Bool) : ZMod 4 :=
  (yCount x z : ZMod 4) + (yCount x' z' : ZMod 4) - (yCount (x + x') (z + z') : ZMod 4) +
    if x' ⬝ᵥ z then 2 else 0

/-- Product of two Hermitian Pauli strings equals `i^k P(x + x', z + z')`. -/
theorem hermPauliString_mul (x z x' z' : ι → Bool) :
    hermPauliString x z * hermPauliString x' z' =
      Complex.I ^ (pauliMulPhase x z x' z').val • hermPauliString (x + x') (z + z') := by
  have hraw :
      pauliString x z * pauliString x' z' =
        (signVal (x' ⬝ᵥ z) : ℂ) • pauliString (x + x') (z + z') := by
    rw [pauliString, pauliString, pauliString, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow z),
      pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliXPow x), pauliXPow_mul, Matrix.mul_assoc, pauliZPow_mul]
  rw [hermPauliString, hermPauliString, hermPauliString, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hraw, smul_smul, smul_smul]
  congr 1
  have hsign : (signVal (x' ⬝ᵥ z) : ℂ) =
    Complex.I ^ ((if x' ⬝ᵥ z then (2 : ZMod 4) else 0).val) := by
    cases x' ⬝ᵥ z
    · simp [signVal]
    · have h2 : (2 : ZMod 4).val = 2 := by decide
      simp [signVal, h2]
  have hpow_cast : ∀ n : ℕ, (Complex.I : ℂ) ^ n = Complex.I ^ ((n : ZMod 4).val) := fun n => by
    rw [ZMod.val_natCast, I_pow_mod_four]
  have hsum :
      (pauliMulPhase x z x' z') + (yCount (x + x') (z + z') : ZMod 4) =
        (yCount x z : ZMod 4) + (yCount x' z' : ZMod 4) + (if x' ⬝ᵥ z then 2 else 0) := by
    simp only [pauliMulPhase]
    ring
  calc
    Complex.I ^ yCount x z * Complex.I ^ yCount x' z' * (signVal (x' ⬝ᵥ z) : ℂ)
        = Complex.I ^ ((yCount x z : ZMod 4).val) * Complex.I ^ ((yCount x' z' : ZMod 4).val) *
            Complex.I ^ ((if x' ⬝ᵥ z then (2 : ZMod 4) else 0).val) := by
          rw [← hpow_cast, ← hpow_cast, hsign]
    _ = Complex.I ^ (((yCount x z : ZMod 4) + (yCount x' z' : ZMod 4) +
          (if x' ⬝ᵥ z then 2 else 0)).val) := by
          rw [I_pow_zmod4_add, I_pow_zmod4_add]
    _ = Complex.I ^ ((pauliMulPhase x z x' z' + (yCount (x + x') (z + z') : ZMod 4)).val) := by
          rw [hsum]
    _ = Complex.I ^ (pauliMulPhase x z x' z').val * Complex.I ^ yCount (x + x') (z + z') := by
          rw [I_pow_zmod4_add, ← hpow_cast]

/-- **Symplectic commutation relation** for multi-qubit Hermitian Pauli strings:
`P(x, z) P(x', z') = (-1)^{x · z' + z · x'} P(x', z') P(x, z)`. -/
theorem hermPauliString_mul_comm (x z x' z' : ι → Bool) :
    hermPauliString x z * hermPauliString x' z' =
      (signVal (x ⬝ᵥ z' + z ⬝ᵥ x') : ℂ) • (hermPauliString x' z' * hermPauliString x z) := by
  have h1 :
      pauliString x z * pauliString x' z' =
        (signVal (x' ⬝ᵥ z) : ℂ) • pauliString (x + x') (z + z') := by
    rw [pauliString, pauliString, pauliString, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow z),
      pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliXPow x), pauliXPow_mul, Matrix.mul_assoc, pauliZPow_mul]
  have h2 :
      pauliString x' z' * pauliString x z =
        (signVal (x ⬝ᵥ z') : ℂ) • pauliString (x + x') (z + z') := by
    rw [pauliString, pauliString, pauliString, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow z'),
      pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliXPow x'), pauliXPow_mul, Matrix.mul_assoc, pauliZPow_mul,
      add_comm x' x, add_comm z' z]
  rw [hermPauliString, hermPauliString, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, h1, h2, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hxor : (signVal (x ⬝ᵥ z' + z ⬝ᵥ x') : ℂ) =
      (signVal (x ⬝ᵥ z') : ℂ) * (signVal (x' ⬝ᵥ z) : ℂ) := by
    rw [dotProduct_comm z x']
    exact_mod_cast signVal_xor (x ⬝ᵥ z') (x' ⬝ᵥ z)
  have hsq : (signVal (x ⬝ᵥ z') : ℂ) * (signVal (x ⬝ᵥ z') : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (x ⬝ᵥ z')
  rw [hxor]
  linear_combination
    -(Complex.I ^ yCount x z * Complex.I ^ yCount x' z' * (signVal (x' ⬝ᵥ z) : ℂ)) * hsq

/-- Trace of a multi-qubit Hermitian Pauli string: `2^{|ι|}` for `I`, and `0` otherwise. -/
theorem trace_hermPauliString (x z : ι → Bool) :
    (hermPauliString x z).trace = if x = 0 ∧ z = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [hermPauliString_zero_left]
    simp only [true_and, trace, diag_apply, pauliZPow_apply, ↓reduceIte]
    have hsum : (∑ y : ι → Bool, (signVal (z ⬝ᵥ y) : ℂ)) =
        if z = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
      have h := sum_signVal_dotProduct_mul_signVal_dotProduct z (0 : ι → Bool)
      have h0 : ∀ y : ι → Bool, signVal ((0 : ι → Bool) ⬝ᵥ y) = 1 := fun y => by
        rw [zero_dotProduct]; exact signVal_false
      simp only [h0, mul_one] at h
      have hcast : ((∑ y : ι → Bool, signVal (z ⬝ᵥ y) : ℝ) : ℂ) =
          if z = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
        rw [h]
        split_ifs <;> simp
      simpa [Complex.ofReal_sum] using hcast
    exact hsum
  · simp only [hx, false_and, ↓reduceIte, trace, diag_apply, hermPauliString_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : y ≠ y + x := fun h => hx (by simpa using congrArg (y + ·) h.symm)
    simp only [hne, ↓reduceIte]

/-- **Hilbert-Schmidt orthogonality** of the Hermitian Pauli strings:
`Tr(P(x, z) P(x', z')) = 2^{|ι|} δ_{x, x'} δ_{z, z'}`. -/
theorem trace_hermPauliString_mul_hermPauliString (x z x' z' : ι → Bool) :
    (hermPauliString x z * hermPauliString x' z').trace =
      if x = x' ∧ z = z' then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases h : x = x' ∧ z = z'
  · rcases h with ⟨rfl, rfl⟩
    simp [hermPauliString_mul_self, trace_one]
  · simp only [h, ↓reduceIte, hermPauliString_mul, trace_smul, trace_hermPauliString]
    have hne : ¬ (x + x' = 0 ∧ z + z' = 0) := by
      rintro ⟨hx, hz⟩
      exact h ⟨by simpa [add_assoc] using congrArg (· + x') hx,
        by simpa [add_assoc] using congrArg (· + z') hz⟩
    simp only [hne, ↓reduceIte, smul_zero]

/-! ### Pauli operator basis and Parseval identity -/

/-- The Pauli-basis expansion coefficient `α_{x,z}(E) = 2^{-|ι|} Tr(P(x, z) E)`
(`main.tex:551-553`). -/
noncomputable def pauliCoeff (E : Matrix (ι → Bool) (ι → Bool) ℂ) (x z : ι → Bool) : ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (hermPauliString x z * E).trace

/-- **Pauli operator basis expansion**: every operator `E` on `|ι|` qubits expands as
`E = ∑_{x, z} pauliCoeff E x z • P(x, z)` (`main.tex:129`, `main.tex:485`, `main.tex:551-553`). -/
theorem eq_sum_pauliCoeff (E : Matrix (ι → Bool) (ι → Bool) ℂ) :
    E = ∑ x : ι → Bool, ∑ z : ι → Bool, pauliCoeff E x z • hermPauliString x z := by
  ext y w
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff]
  have hterm : ∀ x z : ι → Bool,
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (hermPauliString x z * E).trace *
          hermPauliString x z y w =
        if x = y + w then
          ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
            ∑ b : ι → Bool, (signVal (z ⬝ᵥ (b + x)) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ) * E b (b + x)
        else 0 := by
    intro x z
    have hxyw : (w = y + x) ↔ x = y + w := by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    rw [hermPauliString_apply, if_congr hxyw rfl rfl]
    by_cases hx : x = y + w
    · subst hx
      simp only [↓reduceIte]
      have htr : (hermPauliString (y + w) z * E).trace =
          Complex.I ^ yCount (y + w) z * (signVal ((y + w) ⬝ᵥ z) : ℂ) *
            ∑ b : ι → Bool, (signVal (z ⬝ᵥ (b + (y + w))) : ℂ) * E b (b + (y + w)) := by
        rw [trace]
        have hdiag : ∀ a : ι → Bool,
            (hermPauliString (y + w) z * E) a a =
              Complex.I ^ yCount (y + w) z * (signVal (z ⬝ᵥ (a + (y + w))) : ℂ) *
                E (a + (y + w)) a := fun a => by
          rw [Matrix.mul_apply,
            Finset.sum_eq_single (a + (y + w))
              (fun b _ hb => by simp [hermPauliString_apply, hb]) (by simp),
            hermPauliString_apply]
          simp
        simp_rw [diag_apply, hdiag]
        have heqv := Fintype.sum_equiv (Equiv.addRight (y + w))
          (fun a : ι → Bool =>
            Complex.I ^ yCount (y + w) z * (signVal (z ⬝ᵥ (a + (y + w))) : ℂ) *
              E (a + (y + w)) a)
          (fun b : ι → Bool =>
            Complex.I ^ yCount (y + w) z * (signVal (z ⬝ᵥ b) : ℂ) * E b (b + (y + w)))
          (fun a => by
            dsimp only [Equiv.coe_addRight]
            rw [Cslib.BitString.add_cancel_right])
        rw [heqv]
        have hshift : ∀ b : ι → Bool,
            (signVal (z ⬝ᵥ b) : ℂ) =
              (signVal ((y + w) ⬝ᵥ z) : ℂ) * (signVal (z ⬝ᵥ (b + (y + w))) : ℂ) := by
          intro b
          have hd : z ⬝ᵥ (b + (y + w)) = (z ⬝ᵥ b ^^ (y + w) ⬝ᵥ z) := by
            rw [dotProduct_add, dotProduct_comm z (y + w)]; rfl
          rw [hd]
          push_cast [signVal_xor]
          have hsq : (signVal ((y + w) ⬝ᵥ z) : ℂ) * (signVal ((y + w) ⬝ᵥ z) : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self ((y + w) ⬝ᵥ z)
          linear_combination -(signVal (z ⬝ᵥ b) : ℂ) * hsq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hshift b]
        ring
      rw [htr]
      have hI2 : Complex.I ^ yCount (y + w) z * Complex.I ^ yCount (y + w) z *
          (signVal ((y + w) ⬝ᵥ z) : ℂ) = 1 := by
        rw [I_pow_mul_self, neg_one_pow_yCount]
        exact_mod_cast signVal_mul_self ((y + w) ⬝ᵥ z)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      linear_combination
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (signVal (z ⬝ᵥ (b + (y + w))) : ℂ) *
          (signVal (z ⬝ᵥ w) : ℂ) * E b (b + (y + w)) * hI2
    · simp [hx]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (y + w) (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ b : ι → Bool,
      (∑ z : ι → Bool, (signVal (z ⬝ᵥ (b + (y + w))) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ) *
          E b (b + (y + w))) =
        if b = y then (2 ^ Fintype.card ι : ℂ) * E y w else 0 := by
    intro b
    rw [← Finset.sum_mul]
    have hsum_z :
        (∑ z : ι → Bool, (signVal (z ⬝ᵥ (b + (y + w))) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ)) =
          if b + (y + w) = w then (2 ^ Fintype.card ι : ℂ) else 0 := by
      have h := sum_signVal_dotProduct_mul_signVal_dotProduct (b + (y + w)) w
      simp_rw [dotProduct_comm _ (b + (y + w)), dotProduct_comm _ w]
      have hcast :
          ((∑ z : ι → Bool, signVal ((b + (y + w)) ⬝ᵥ z) * signVal (w ⬝ᵥ z) : ℝ) : ℂ) =
            if b + (y + w) = w then (2 ^ Fintype.card ι : ℂ) else 0 := by
        rw [h]; split_ifs <;> simp
      simpa [Complex.ofReal_sum] using hcast
    rw [hsum_z]
    have hby : (b + (y + w) = w) ↔ b = y := by
      constructor
      · intro h
        funext q
        have hq := congrFun h q
        change b q + (y q + w q) = w q at hq
        revert hq
        cases b q <;> cases y q <;> cases w q <;> decide
      · rintro rfl
        funext q
        change b q + (b q + w q) = w q
        cases b q <;> cases w q <;> rfl
    by_cases hbe : b = y
    · subst hbe
      have hby' : b + (b + w) = w := hby.mpr rfl
      simp only [hby', ↓reduceIte]
    · have hby' : b + (y + w) ≠ w := mt hby.mp hbe
      simp only [hby', hbe, ↓reduceIte, zero_mul]
  simp_rw [hinner]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  rw [← mul_assoc, inv_mul_cancel₀ two_pow_card_ne_zero, one_mul]

/-- Uniqueness of Pauli-basis expansion coefficients. -/
theorem pauliCoeff_unique {E : Matrix (ι → Bool) (ι → Bool) ℂ} {c : (ι → Bool) → (ι → Bool) → ℂ}
    (hE : E = ∑ x : ι → Bool, ∑ z : ι → Bool, c x z • hermPauliString x z)
    (x₀ z₀ : ι → Bool) :
    c x₀ z₀ = pauliCoeff E x₀ z₀ := by
  rw [pauliCoeff, hE]
  have hmul :
      hermPauliString x₀ z₀ *
          (∑ x : ι → Bool, ∑ z : ι → Bool, c x z • hermPauliString x z) =
        ∑ x : ι → Bool, ∑ z : ι → Bool,
          c x z • (hermPauliString x₀ z₀ * hermPauliString x z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => Matrix.mul_smul _ _ _
  rw [hmul, trace_sum]
  have hrow : ∀ x : ι → Bool,
      (∑ z : ι → Bool, c x z • (hermPauliString x₀ z₀ * hermPauliString x z)).trace =
        if x = x₀ then c x₀ z₀ * (2 ^ Fintype.card ι : ℂ) else 0 := by
    intro x
    rw [trace_sum]
    by_cases hx : x = x₀
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single z₀]
      · simp [trace_smul]
      · intro z _ hz
        simp [trace_smul, trace_hermPauliString_mul_hermPauliString, Ne.symm hz]
      · simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [trace_smul, trace_hermPauliString_mul_hermPauliString, Ne.symm hx]
  simp_rw [hrow]
  rw [Finset.sum_eq_single x₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte]
  rw [mul_comm (c x₀ z₀), ← mul_assoc, inv_mul_cancel₀ two_pow_card_ne_zero, one_mul]

/-- **Parseval identity** for the Pauli basis:
`∑_{x, z} |α_{x,z}(E)|² = 2^{-|ι|} Tr(Eᴴ E)`. -/
theorem sum_normSq_pauliCoeff (E : Matrix (ι → Bool) (ι → Bool) ℂ) :
    (∑ x : ι → Bool, ∑ z : ι → Bool, ((‖pauliCoeff E x z‖ ^ 2 : ℝ) : ℂ)) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (Eᴴ * E).trace := by
  set c := pauliCoeff E
  have hE : E = ∑ x : ι → Bool, ∑ z : ι → Bool, c x z • hermPauliString x z :=
    eq_sum_pauliCoeff E
  have hEadj : Eᴴ = ∑ x : ι → Bool, ∑ z : ι → Bool,
      star (c x z) • hermPauliString x z := by
    conv_lhs => rw [hE]
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [conjTranspose_smul, (isHermitian_hermPauliString x z).eq]
  have htr : (Eᴴ * E).trace =
      (2 ^ Fintype.card ι : ℂ) *
        ∑ x : ι → Bool, ∑ z : ι → Bool, ((‖c x z‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hEadj, hE]
    rw [Finset.sum_mul, trace_sum]
    have houter : ∀ x : ι → Bool,
        ((∑ z : ι → Bool, star (c x z) • hermPauliString x z) *
            ∑ x' : ι → Bool, ∑ z' : ι → Bool, c x' z' • hermPauliString x' z').trace =
          (2 ^ Fintype.card ι : ℂ) * ∑ z : ι → Bool, ((‖c x z‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Finset.sum_mul, trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, trace_sum]
      rw [Finset.sum_eq_single x]
      · rw [Finset.mul_sum, trace_sum]
        rw [Finset.sum_eq_single z]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
            trace_hermPauliString_mul_hermPauliString]
          simp only [and_self, ↓reduceIte, smul_eq_mul, mul_comm]
          congr 1
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        · intro z' _ hz'
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
            trace_hermPauliString_mul_hermPauliString]
          simp only [hz'.symm, and_false, ↓reduceIte, smul_zero]
        · simp
      · intro x' _ hx'
        rw [Finset.mul_sum, trace_sum]
        refine Finset.sum_eq_zero fun z' _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
          trace_hermPauliString_mul_hermPauliString]
        simp only [hx'.symm, false_and, ↓reduceIte, smul_zero]
      · simp
    rw [Finset.sum_congr rfl fun x _ => houter x, ← Finset.mul_sum]
  rw [htr, ← mul_assoc, inv_mul_cancel₀ two_pow_card_ne_zero, one_mul]

/-- For any finite Kraus family `{E_k}` with `∑_k E_kᴴ E_k = 1`, the squared moduli of all Pauli
expansion coefficients sum to `1`. -/
theorem sum_kraus_normSq_pauliCoeff {κ : Type*} [Fintype κ]
    (E : κ → Matrix (ι → Bool) (ι → Bool) ℂ) (hTP : ∑ k : κ, (E k)ᴴ * E k = 1) :
    (∑ k : κ, ∑ x : ι → Bool, ∑ z : ι → Bool, ((‖pauliCoeff (E k) x z‖ ^ 2 : ℝ) : ℂ)) = 1 := by
  simp_rw [sum_normSq_pauliCoeff]
  rw [← Finset.mul_sum, ← trace_sum, hTP, trace_one]
  have hcard : (Fintype.card (ι → Bool) : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
    simp
  rw [hcard]
  exact inv_mul_cancel₀ two_pow_card_ne_zero

/-! ### Single-site Pauli generators and the multi-qubit Pauli and Clifford groups -/

/-- Single-qubit Pauli `Z_i` acting on qubit `i : ι` (`main.tex:129`). -/
noncomputable def siteZ (i : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  hermPauliString 0 (Pi.single i true)

/-- Single-qubit Pauli `X_i` acting on qubit `i : ι` (`main.tex:129`). -/
noncomputable def siteX (i : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  hermPauliString (Pi.single i true) 0

theorem siteZ_eq_pauliZPow (i : ι) : siteZ i = pauliZPow (Pi.single i true) :=
  hermPauliString_zero_left _

theorem siteX_eq_pauliXPow (i : ι) : siteX i = pauliXPow (Pi.single i true) :=
  hermPauliString_zero_right _

theorem siteZ_eq_hermPauliString (i : ι) : siteZ i = hermPauliString 0 (Pi.single i true) := by
  rfl

theorem siteX_eq_hermPauliString (i : ι) : siteX i = hermPauliString (Pi.single i true) 0 := by
  rfl

theorem siteX_mul_siteZ_comm {i j : ι} (hij : i ≠ j) :
    siteX i * siteZ j = siteZ j * siteX i := by
  rw [siteX_eq_hermPauliString, siteZ_eq_hermPauliString, hermPauliString_mul_comm]
  have hdot : (Pi.single i true : ι → Bool) ⬝ᵥ (Pi.single j true : ι → Bool) +
      (0 : ι → Bool) ⬝ᵥ (0 : ι → Bool) = false := by
    rw [zero_dotProduct, add_zero, dotProduct,
      Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij]
    rfl
  rw [hdot, signVal_false, Complex.ofReal_one, one_smul]

theorem siteX_mul_siteX_comm (i j : ι) :
    siteX i * siteX j = siteX j * siteX i := by
  rw [siteX_eq_pauliXPow, siteX_eq_pauliXPow, pauliXPow_mul, pauliXPow_mul, add_comm]

theorem siteZ_mul_siteZ_comm (i j : ι) :
    siteZ i * siteZ j = siteZ j * siteZ i := by
  rw [siteZ_eq_pauliZPow, siteZ_eq_pauliZPow, pauliZPow_mul, pauliZPow_mul, add_comm]

theorem siteZ_mem_unitaryGroup (i : ι) : siteZ i ∈ unitaryGroup (ι → Bool) ℂ :=
  hermPauliString_mem_unitaryGroup _ _

theorem siteX_mem_unitaryGroup (i : ι) : siteX i ∈ unitaryGroup (ι → Bool) ℂ :=
  hermPauliString_mem_unitaryGroup _ _

@[simp] theorem siteZ_mul_self (i : ι) : siteZ i * siteZ i = 1 :=
  hermPauliString_mul_self _ _

@[simp] theorem siteX_mul_self (i : ι) : siteX i * siteX i = 1 :=
  hermPauliString_mul_self _ _

theorem isHermitian_siteZ (i : ι) : (siteZ i).IsHermitian :=
  isHermitian_hermPauliString _ _

theorem isHermitian_siteX (i : ι) : (siteX i).IsHermitian :=
  isHermitian_hermPauliString _ _

theorem siteX_ite_commute (x : ι → Bool) (s : Finset ι) :
    (s : Set ι).Pairwise (fun i j => Commute (if x i then siteX i else 1)
      (if x j then siteX j else 1)) := by
  intro i _ j _ _
  by_cases hxi : x i <;> by_cases hxj : x j <;>
    simp [hxi, hxj, Commute, SemiconjBy, siteX_mul_siteX_comm]

theorem siteZ_ite_commute (z : ι → Bool) (s : Finset ι) :
    (s : Set ι).Pairwise (fun i j => Commute (if z i then siteZ i else 1)
      (if z j then siteZ j else 1)) := by
  intro i _ j _ _
  by_cases hzi : z i <;> by_cases hzj : z j <;>
    simp [hzi, hzj, Commute, SemiconjBy, siteZ_mul_siteZ_comm]

/-- Factoring `pauliXPow x` as a commutative `Finset.noncommProd` of single-site `X_i` operators. -/
theorem pauliXPow_eq_prod_siteX (x : ι → Bool) :
    pauliXPow x =
      Finset.univ.noncommProd (fun i => if x i then siteX i else 1)
        (siteX_ite_commute x Finset.univ) := by
  have hgen : ∀ s : Finset ι,
      pauliXPow (fun j => if j ∈ s then x j else false) =
        s.noncommProd (fun i => if x i then siteX i else 1) (siteX_ite_commute x s) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.noncommProd_empty]
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact pauliXPow_zero
    | insert a t hat ih =>
      rw [Finset.noncommProd_insert_of_notMem t a _ _ hat, ← ih]
      have hvec : (fun j => if j ∈ insert a t then x j else false) =
          (if x a then Pi.single a true else 0) + (fun j => if j ∈ t then x j else false) := by
        funext j
        by_cases hj : j = a
        · subst hj
          cases hxa : x j <;> simp [hat, Pi.single_eq_same, hxa]; rfl
        · cases hxa : x a <;> simp [hj]
      rw [hvec, ← pauliXPow_mul]
      cases hxa : x a
      · simp [pauliXPow_zero]
      · simp [siteX_eq_pauliXPow]
  simpa using hgen Finset.univ

/-- Factoring `pauliZPow z` as a commutative `Finset.noncommProd` of single-site `Z_i` operators. -/
theorem pauliZPow_eq_prod_siteZ (z : ι → Bool) :
    pauliZPow z =
      Finset.univ.noncommProd (fun i => if z i then siteZ i else 1)
        (siteZ_ite_commute z Finset.univ) := by
  have hgen : ∀ s : Finset ι,
      pauliZPow (fun j => if j ∈ s then z j else false) =
        s.noncommProd (fun i => if z i then siteZ i else 1) (siteZ_ite_commute z s) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.noncommProd_empty]
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact pauliZPow_zero
    | insert a t hat ih =>
      rw [Finset.noncommProd_insert_of_notMem t a _ _ hat, ← ih]
      have hvec : (fun j => if j ∈ insert a t then z j else false) =
          (if z a then Pi.single a true else 0) + (fun j => if j ∈ t then z j else false) := by
        funext j
        by_cases hj : j = a
        · subst hj
          cases hza : z j <;> simp [hat, Pi.single_eq_same, hza]; rfl
        · cases hza : z a <;> simp [hj]
      rw [hvec, ← pauliZPow_mul]
      cases hza : z a
      · simp [pauliZPow_zero]
      · simp [siteZ_eq_pauliZPow]
  simpa using hgen Finset.univ

/-- Membership in the `|ι|`-qubit Pauli group `𝒫_ι = { i^k P(x, z) | k ∈ ZMod 4 }`
(`main.tex:125-127`). -/
def IsPauliOp (P : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∃ (k : ZMod 4) (x z : ι → Bool), P = Complex.I ^ k.val • hermPauliString x z

theorem isPauliOp_iff {P : Matrix (ι → Bool) (ι → Bool) ℂ} :
    IsPauliOp P ↔ ∃ (k : ZMod 4) (x z : ι → Bool), P = Complex.I ^ k.val • hermPauliString x z := by
  rfl

theorem isPauliOp_hermPauliString (x z : ι → Bool) : IsPauliOp (hermPauliString x z) :=
  ⟨0, x, z, by simp⟩

theorem isPauliOp_siteZ (i : ι) : IsPauliOp (siteZ i) :=
  isPauliOp_hermPauliString _ _

theorem isPauliOp_siteX (i : ι) : IsPauliOp (siteX i) :=
  isPauliOp_hermPauliString _ _

theorem isPauliOp_one : IsPauliOp (1 : Matrix (ι → Bool) (ι → Bool) ℂ) :=
  ⟨0, 0, 0, by rw [ZMod.val_zero, pow_zero, one_smul, hermPauliString_zero_zero]⟩

theorem isPauliOp_smul_I_pow {P : Matrix (ι → Bool) (ι → Bool) ℂ} (hP : IsPauliOp P) (m : ZMod 4) :
    IsPauliOp (Complex.I ^ m.val • P) := by
  rcases hP with ⟨k, x, z, rfl⟩
  refine ⟨m + k, x, z, ?_⟩
  rw [smul_smul, I_pow_zmod4_add]

theorem isPauliOp_mul {P Q : Matrix (ι → Bool) (ι → Bool) ℂ} (hP : IsPauliOp P) (hQ : IsPauliOp Q) :
    IsPauliOp (P * Q) := by
  rcases hP with ⟨k, x, z, rfl⟩
  rcases hQ with ⟨l, x', z', rfl⟩
  refine ⟨k + l + pauliMulPhase x z x' z', x + x', z + z', ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliString_mul, smul_smul,
    I_pow_zmod4_add, I_pow_zmod4_add]

/-- The `|ι|`-qubit Clifford group: unitaries `C` mapping `𝒫_ι` into `𝒫_ι` under conjugation
`P ↦ C P Cᴴ` (`main.tex:129`). -/
def IsClifford (C : unitaryGroup (ι → Bool) ℂ) : Prop :=
  ∀ P : Matrix (ι → Bool) (ι → Bool) ℂ,
    IsPauliOp P → IsPauliOp ((C : Matrix _ _ ℂ) * P * (C : Matrix _ _ ℂ)ᴴ)

theorem isClifford_iff {C : unitaryGroup (ι → Bool) ℂ} :
    IsClifford C ↔ ∀ P : Matrix (ι → Bool) (ι → Bool) ℂ,
      IsPauliOp P → IsPauliOp ((C : Matrix _ _ ℂ) * P * (C : Matrix _ _ ℂ)ᴴ) := by
  rfl

theorem isClifford_one : IsClifford (1 : unitaryGroup (ι → Bool) ℂ) := by
  intro P hP
  simpa using hP

theorem isClifford_mul {C₁ C₂ : unitaryGroup (ι → Bool) ℂ}
    (h₁ : IsClifford C₁) (h₂ : IsClifford C₂) : IsClifford (C₁ * C₂) := by
  intro P hP
  have hEq :
      ((C₁ * C₂ : unitaryGroup (ι → Bool) ℂ) : Matrix _ _ ℂ) * P *
          ((C₁ * C₂ : unitaryGroup (ι → Bool) ℂ) : Matrix _ _ ℂ)ᴴ =
        (C₁ : Matrix _ _ ℂ) * ((C₂ : Matrix _ _ ℂ) * P * (C₂ : Matrix _ _ ℂ)ᴴ) *
          (C₁ : Matrix _ _ ℂ)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hEq]
  exact h₁ _ (h₂ P hP)

/-- Helper: `C` is unitary implies `Cᴴ * C = 1` and `C * Cᴴ = 1`. -/
private theorem unitary_conjTranspose_mul (C : unitaryGroup (ι → Bool) ℂ) :
    (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ * (C : Matrix (ι → Bool) (ι → Bool) ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2

private theorem unitary_mul_conjTranspose (C : unitaryGroup (ι → Bool) ℂ) :
    (C : Matrix (ι → Bool) (ι → Bool) ℂ) * (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2

/-- The conjugation map `P ↦ C P Cᴴ` of a Clifford unitary is injective on the finite Pauli
group, hence surjective onto it, so `C⁻¹` is also Clifford. -/
theorem isClifford_inv {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C) :
    IsClifford C⁻¹ := by
  classical
  let PauliType := ZMod 4 × (ι → Bool) × (ι → Bool)
  let evalP : PauliType → Matrix (ι → Bool) (ι → Bool) ℂ :=
    fun t => Complex.I ^ t.1.val • hermPauliString t.2.1 t.2.2
  have heval_inj : Function.Injective evalP := by
    intro t₁ t₂ hEq
    have htr := congrArg (fun M => (hermPauliString t₁.2.1 t₁.2.2 * M).trace) hEq
    simp only [evalP, Matrix.mul_smul, trace_smul,
      trace_hermPauliString_mul_hermPauliString, smul_eq_mul] at htr
    have hne0 : Complex.I ^ t₁.1.val * (2 ^ Fintype.card ι : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) two_pow_card_ne_zero
    have hxz : t₁.2.1 = t₂.2.1 ∧ t₁.2.2 = t₂.2.2 := by
      by_contra hne
      simp only [hne, ↓reduceIte, mul_zero] at htr
      exact hne0 htr
    simp only [hxz, and_self, ↓reduceIte] at htr
    have hI : Complex.I ^ t₁.1.val = Complex.I ^ t₂.1.val :=
      mul_right_cancel₀ two_pow_card_ne_zero htr
    exact Prod.ext (I_pow_zmod4_injective hI) (Prod.ext hxz.1 hxz.2)
  have hconj_exists : ∀ t : PauliType,
      ∃ t' : PauliType, (C : Matrix _ _ ℂ) * evalP t * (C : Matrix _ _ ℂ)ᴴ = evalP t' := fun t => by
    obtain ⟨k, x, z, h⟩ := hC (evalP t) ⟨t.1, t.2.1, t.2.2, rfl⟩
    exact ⟨(k, x, z), h⟩
  choose f hf using hconj_exists
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    have h1 : (C : Matrix _ _ ℂ) * evalP t₁ * (C : Matrix _ _ ℂ)ᴴ =
        (C : Matrix _ _ ℂ) * evalP t₂ * (C : Matrix _ _ ℂ)ᴴ := by
      rw [hf t₁, hf t₂, hEq]
    have h2 : evalP t₁ = evalP t₂ := by
      calc evalP t₁
          = ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) * evalP t₁ *
              ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) := by
            rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
        _ = (C : Matrix _ _ ℂ)ᴴ * ((C : Matrix _ _ ℂ) * evalP t₁ * (C : Matrix _ _ ℂ)ᴴ) *
              (C : Matrix _ _ ℂ) := by simp [Matrix.mul_assoc]
        _ = (C : Matrix _ _ ℂ)ᴴ * ((C : Matrix _ _ ℂ) * evalP t₂ * (C : Matrix _ _ ℂ)ᴴ) *
              (C : Matrix _ _ ℂ) := by rw [h1]
        _ = ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) * evalP t₂ *
              ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) := by simp [Matrix.mul_assoc]
        _ = evalP t₂ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    exact heval_inj h2
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  intro P hP
  rcases hP with ⟨k, x, z, rfl⟩
  obtain ⟨t, ht⟩ := hf_surj (k, x, z)
  refine ⟨t.1, t.2.1, t.2.2, ?_⟩
  have hcoe : ((C⁻¹ : unitaryGroup (ι → Bool) ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ) =
      (C : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ := by
    rfl
  rw [hcoe, conjTranspose_conjTranspose]
  have hft : (C : Matrix _ _ ℂ) * evalP t * (C : Matrix _ _ ℂ)ᴴ = evalP (k, x, z) := by
    rw [hf t, ht]
  calc
    (C : Matrix _ _ ℂ)ᴴ * evalP (k, x, z) * (C : Matrix _ _ ℂ)
        = (C : Matrix _ _ ℂ)ᴴ * ((C : Matrix _ _ ℂ) * evalP t * (C : Matrix _ _ ℂ)ᴴ) *
            (C : Matrix _ _ ℂ) := by rw [hft]
    _ = ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) * evalP t *
          ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) := by simp [Matrix.mul_assoc]
    _ = evalP t := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Sign-only Clifford conjugation theorem** (`main.tex:451-452`): conjugating any Hermitian
Pauli string `P(x, z)` by a Clifford unitary `C` yields a unique signed Hermitian Pauli string
`s · Q` with `s = ±1`. -/
theorem IsClifford.conj_hermPauliString {C : unitaryGroup (ι → Bool) ℂ} (hC : IsClifford C)
    (x z : ι → Bool) :
    ∃! p : Bool × (ι → Bool) × (ι → Bool),
      (C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ =
        (signVal p.1 : ℂ) • hermPauliString p.2.1 p.2.2 := by
  obtain ⟨k, x', z', hEq⟩ := hC (hermPauliString x z) (isPauliOp_hermPauliString x z)
  have hsq :
      ((C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ) *
          ((C : Matrix _ _ ℂ) * hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ) = 1 := by
    calc
      _ = (C : Matrix _ _ ℂ) * hermPauliString x z *
            ((C : Matrix _ _ ℂ)ᴴ * (C : Matrix _ _ ℂ)) *
            hermPauliString x z * (C : Matrix _ _ ℂ)ᴴ := by simp [Matrix.mul_assoc]
      _ = (C : Matrix _ _ ℂ) * (hermPauliString x z * hermPauliString x z) *
            (C : Matrix _ _ ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hermPauliString_mul_self, Matrix.mul_one, unitary_mul_conjTranspose]
  have hI2 : (Complex.I ^ k.val) * (Complex.I ^ k.val) = 1 := by
    rw [hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliString_mul_self] at hsq
    have h0 := congrFun (congrFun hsq 0) 0
    simpa using h0
  have hk_cases : k = 0 ∨ k = 2 := by
    have hz4 : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
    have h1 : (1 : ZMod 4).val = 1 := by decide
    have h3 : (3 : ZMod 4).val = 3 := by decide
    rcases hz4 k with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · simp [h1] at hI2; norm_num at hI2
    · exact .inr rfl
    · simp [h3, pow_three] at hI2; norm_num at hI2
  let s : Bool := decide (k = 2)
  have hs : Complex.I ^ k.val = (signVal s : ℂ) := by
    rcases hk_cases with rfl | rfl
    · have h02 : (0 : ZMod 4) ≠ 2 := by decide
      simp [s, signVal, h02]
    · have h2 : (2 : ZMod 4).val = 2 := by decide
      simp [s, signVal, h2]
  refine ⟨(s, x', z'), by dsimp only; rwa [← hs], ?_⟩
  intro ⟨s₂, x₂, z₂⟩ h₂
  have heq_mat : (signVal s₂ : ℂ) • hermPauliString x₂ z₂ =
      (signVal s : ℂ) • hermPauliString x' z' := by
    rw [← h₂, hEq, hs]
  have htr := congrArg (fun M => (hermPauliString x' z' * M).trace) heq_mat
  simp only [Matrix.mul_smul, trace_smul, trace_hermPauliString_mul_hermPauliString,
    smul_eq_mul] at htr
  have hne0 : (signVal s : ℂ) * (2 ^ Fintype.card ι : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ two_pow_card_ne_zero
    cases s <;> norm_num [signVal]
  have hxz : x' = x₂ ∧ z' = z₂ := by
    by_contra hne
    simp only [hne, and_self, ↓reduceIte, mul_zero] at htr
    exact hne0 htr.symm
  simp only [hxz, and_self, ↓reduceIte] at htr
  have hs_eq : (signVal s₂ : ℂ) = (signVal s : ℂ) :=
    mul_right_cancel₀ two_pow_card_ne_zero htr
  have hs_bool : s₂ = s := by
    revert hs_eq
    generalize s = s₁
    cases s₂ <;> cases s₁ <;> simp [signVal] <;> norm_num
  exact Prod.ext hs_bool (Prod.ext hxz.1.symm hxz.2.symm)

/-! ### Uniqueness of Clifford unitaries from Pauli conjugations -/

/-- **Uniqueness from full Pauli conjugations** (`main.tex:129`): two unitaries with identical
conjugations on all Pauli operators differ by a global unit-modulus phase. -/
theorem eq_smul_of_conj_pauli_eq {C₁ C₂ : unitaryGroup (ι → Bool) ℂ}
    (h : ∀ P : Matrix (ι → Bool) (ι → Bool) ℂ, IsPauliOp P →
      (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ) * P * (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ =
        (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ) * P * (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ) = ω • (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  let W : Matrix (ι → Bool) (ι → Bool) ℂ := (C₂ : Matrix _ _ ℂ)ᴴ * (C₁ : Matrix _ _ ℂ)
  have hW_comm : ∀ x z : ι → Bool, hermPauliString x z * W * hermPauliString x z = W := by
    intro x z
    have hP := h (hermPauliString x z) (isPauliOp_hermPauliString x z)
    have hWP : W * hermPauliString x z = hermPauliString x z * W := by
      calc
        W * hermPauliString x z
            = (C₂ : Matrix _ _ ℂ)ᴴ * ((C₁ : Matrix _ _ ℂ) * hermPauliString x z *
                ((C₁ : Matrix _ _ ℂ)ᴴ * (C₁ : Matrix _ _ ℂ))) := by
              rw [unitary_conjTranspose_mul, Matrix.mul_one]; simp [W, Matrix.mul_assoc]
        _ = (C₂ : Matrix _ _ ℂ)ᴴ *
              ((C₁ : Matrix _ _ ℂ) * hermPauliString x z * (C₁ : Matrix _ _ ℂ)ᴴ) *
              (C₁ : Matrix _ _ ℂ) := by simp [Matrix.mul_assoc]
        _ = (C₂ : Matrix _ _ ℂ)ᴴ *
              ((C₂ : Matrix _ _ ℂ) * hermPauliString x z * (C₂ : Matrix _ _ ℂ)ᴴ) *
              (C₁ : Matrix _ _ ℂ) := by rw [hP]
        _ = ((C₂ : Matrix _ _ ℂ)ᴴ * (C₂ : Matrix _ _ ℂ)) * hermPauliString x z * W := by
              simp [W, Matrix.mul_assoc]
        _ = hermPauliString x z * W := by rw [unitary_conjTranspose_mul, Matrix.one_mul]
    rw [← hWP, Matrix.mul_assoc, hermPauliString_mul_self, Matrix.mul_one]
  have hcoeff_zero : ∀ x z : ι → Bool, ¬ (x = 0 ∧ z = 0) → pauliCoeff W x z = 0 := by
    intro x z hne
    have hanti : ∃ x' z' : ι → Bool, x' ⬝ᵥ z + z' ⬝ᵥ x = true := by
      by_cases hx : x = 0
      · have hz : z ≠ 0 := fun hz0 => hne ⟨hx, hz0⟩
        obtain ⟨q, hq⟩ : ∃ q, z q ≠ false := by
          by_contra hall; push Not at hall; exact hz (funext hall)
        have hzq : z q = true := by cases hz' : z q <;> simp_all
        refine ⟨Pi.single q true, 0, ?_⟩
        rw [zero_dotProduct, add_zero, dotProduct,
          Finset.sum_eq_single q (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp [Pi.single_eq_same, hzq]
        rfl
      · obtain ⟨q, hq⟩ : ∃ q, x q ≠ false := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        have hxq : x q = true := by cases hx' : x q <;> simp_all
        refine ⟨0, Pi.single q true, ?_⟩
        rw [zero_dotProduct, zero_add, dotProduct,
          Finset.sum_eq_single q (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp [Pi.single_eq_same, hxq]
        rfl
    obtain ⟨x', z', hxz'⟩ := hanti
    have hconj_eq :
        W = ∑ a : ι → Bool, ∑ b : ι → Bool,
          ((signVal (x' ⬝ᵥ b + z' ⬝ᵥ a) : ℂ) * pauliCoeff W a b) • hermPauliString a b := by
      conv_lhs => rw [← hW_comm x' z', eq_sum_pauliCoeff W]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hermPauliString_mul_comm x' z' a b, Matrix.smul_mul,
        Matrix.mul_assoc, hermPauliString_mul_self, Matrix.mul_one, smul_smul, mul_comm]
    have huniq := pauliCoeff_unique hconj_eq x z
    rw [hxz', signVal_true] at huniq
    push_cast at huniq
    linear_combination -(1 / 2 : ℂ) * huniq
  have hW_scalar : W = pauliCoeff W 0 0 • 1 := by
    conv_lhs => rw [eq_sum_pauliCoeff W]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [pauliXPow_zero]
      · intro z _ hz; rw [hcoeff_zero 0 z (by simp [hz]), zero_smul]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [hcoeff_zero x z (by simp [hx]), zero_smul]
    · simp
  refine ⟨pauliCoeff W 0 0, ?_, ?_⟩
  · have hW_unit : Wᴴ * W = 1 := by
      calc
        Wᴴ * W = (C₁ : Matrix _ _ ℂ)ᴴ * ((C₂ : Matrix _ _ ℂ) * (C₂ : Matrix _ _ ℂ)ᴴ) *
            (C₁ : Matrix _ _ ℂ) := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one, unitary_conjTranspose_mul]
    rw [hW_scalar, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul] at hW_unit
    have h0 := congrFun (congrFun hW_unit 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.star_def, Complex.conj_mul'] at h0
    have hnorm_sq : ‖pauliCoeff W 0 0‖ ^ 2 = 1 := by exact_mod_cast h0
    nlinarith [norm_nonneg (pauliCoeff W 0 0)]
  · calc
      (C₁ : Matrix _ _ ℂ) = ((C₂ : Matrix _ _ ℂ) * (C₂ : Matrix _ _ ℂ)ᴴ) * (C₁ : Matrix _ _ ℂ) := by
        rw [unitary_mul_conjTranspose, Matrix.one_mul]
      _ = (C₂ : Matrix _ _ ℂ) * W := by simp [W, Matrix.mul_assoc]
      _ = pauliCoeff W 0 0 • (C₂ : Matrix _ _ ℂ) := by
        conv_lhs => rw [hW_scalar]
        rw [Matrix.mul_smul, Matrix.mul_one]

/-- **Uniqueness from the `2|ι|` single-qubit generator conjugations** (`main.tex:129-130`):
any Clifford (or arbitrary) unitary is uniquely determined up to a global unit-modulus phase by
`(C Z_i Cᴴ, C X_i Cᴴ)_{i ∈ ι}`. -/
theorem eq_smul_of_conj_generators_eq {C₁ C₂ : unitaryGroup (ι → Bool) ℂ}
    (hZ : ∀ i : ι,
      (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ) * siteZ i * (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ =
      (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ) * siteZ i * (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ)
    (hX : ∀ i : ι,
      (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ) * siteX i * (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ =
      (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ) * siteX i * (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ) = ω • (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  have hmul : ∀ A B : Matrix (ι → Bool) (ι → Bool) ℂ,
      (C₁ : Matrix _ _ ℂ) * A * (C₁ : Matrix _ _ ℂ)ᴴ =
        (C₂ : Matrix _ _ ℂ) * A * (C₂ : Matrix _ _ ℂ)ᴴ →
      (C₁ : Matrix _ _ ℂ) * B * (C₁ : Matrix _ _ ℂ)ᴴ =
        (C₂ : Matrix _ _ ℂ) * B * (C₂ : Matrix _ _ ℂ)ᴴ →
      (C₁ : Matrix _ _ ℂ) * (A * B) * (C₁ : Matrix _ _ ℂ)ᴴ =
        (C₂ : Matrix _ _ ℂ) * (A * B) * (C₂ : Matrix _ _ ℂ)ᴴ := by
    intro A B hA hB
    calc
      (C₁ : Matrix _ _ ℂ) * (A * B) * (C₁ : Matrix _ _ ℂ)ᴴ
          = ((C₁ : Matrix _ _ ℂ) * A * (C₁ : Matrix _ _ ℂ)ᴴ) *
              ((C₁ : Matrix _ _ ℂ) * B * (C₁ : Matrix _ _ ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
              (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ),
              unitary_conjTranspose_mul, Matrix.one_mul]
      _ = ((C₂ : Matrix _ _ ℂ) * A * (C₂ : Matrix _ _ ℂ)ᴴ) *
            ((C₂ : Matrix _ _ ℂ) * B * (C₂ : Matrix _ _ ℂ)ᴴ) := by rw [hA, hB]
      _ = (C₂ : Matrix _ _ ℂ) * (A * B) * (C₂ : Matrix _ _ ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ
              (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ),
              unitary_conjTranspose_mul, Matrix.one_mul]
  have h1 : (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ) * (1 : Matrix (ι → Bool) (ι → Bool) ℂ) *
        (C₁ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ =
      (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ) * (1 : Matrix (ι → Bool) (ι → Bool) ℂ) *
        (C₂ : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ := by
    rw [Matrix.mul_one, Matrix.mul_one, unitary_mul_conjTranspose, unitary_mul_conjTranspose]
  have hprod : ∀ (s : Finset ι) (f : ι → Matrix (ι → Bool) (ι → Bool) ℂ)
      (comm : (s : Set ι).Pairwise fun i j => Commute (f i) (f j)),
      (∀ i ∈ s, (C₁ : Matrix _ _ ℂ) * f i * (C₁ : Matrix _ _ ℂ)ᴴ =
        (C₂ : Matrix _ _ ℂ) * f i * (C₂ : Matrix _ _ ℂ)ᴴ) →
      (C₁ : Matrix _ _ ℂ) * (s.noncommProd f comm) * (C₁ : Matrix _ _ ℂ)ᴴ =
        (C₂ : Matrix _ _ ℂ) * (s.noncommProd f comm) * (C₂ : Matrix _ _ ℂ)ᴴ := by
    intro s f comm hf
    exact Finset.noncommProd_induction s f comm
      (fun M => (C₁ : Matrix _ _ ℂ) * M * (C₁ : Matrix _ _ ℂ)ᴴ =
        (C₂ : Matrix _ _ ℂ) * M * (C₂ : Matrix _ _ ℂ)ᴴ)
      hmul h1 hf
  refine eq_smul_of_conj_pauli_eq fun P hP => ?_
  rcases hP with ⟨k, x, z, rfl⟩
  have hpx : (C₁ : Matrix _ _ ℂ) * pauliXPow x * (C₁ : Matrix _ _ ℂ)ᴴ =
      (C₂ : Matrix _ _ ℂ) * pauliXPow x * (C₂ : Matrix _ _ ℂ)ᴴ := by
    rw [pauliXPow_eq_prod_siteX]
    refine hprod Finset.univ _ _ fun i _ => ?_
    by_cases hxi : x i
    · simp [hxi, hX i]
    · simp [hxi, unitary_mul_conjTranspose]
  have hpz : (C₁ : Matrix _ _ ℂ) * pauliZPow z * (C₁ : Matrix _ _ ℂ)ᴴ =
      (C₂ : Matrix _ _ ℂ) * pauliZPow z * (C₂ : Matrix _ _ ℂ)ᴴ := by
    rw [pauliZPow_eq_prod_siteZ]
    refine hprod Finset.univ _ _ fun i _ => ?_
    by_cases hzi : z i
    · simp [hzi, hZ i]
    · simp [hzi, unitary_mul_conjTranspose]
  have hps : (C₁ : Matrix _ _ ℂ) * pauliString x z * (C₁ : Matrix _ _ ℂ)ᴴ =
      (C₂ : Matrix _ _ ℂ) * pauliString x z * (C₂ : Matrix _ _ ℂ)ᴴ :=
    hmul _ _ hpx hpz
  simp only [hermPauliString, Matrix.mul_smul, Matrix.smul_mul, hps]

/-- Formalization-note witness (`main.tex:129`): the multiplicative submonoid generated by the
single-qubit Paulis `{Z_i, X_i}` consists solely of real matrices and therefore does not contain
the phase element `i · I ∈ 𝒫_ι` (it generates the real Pauli subgroup, whereas the full Pauli
group `𝒫_ι` is generated by `{i · I, Z_i, X_i}`; conjugation uniqueness still holds verbatim by
`ℂ`-linearity, as proved in `eq_smul_of_conj_generators_eq`). -/
theorem smul_I_notMem_submonoid_siteGenerators :
    Complex.I • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) ∉
      Submonoid.closure (Set.range (siteZ (ι := ι)) ∪ Set.range (siteX (ι := ι))) := by
  let realMats : Submonoid (Matrix (ι → Bool) (ι → Bool) ℂ) :=
    { carrier := {M | ∀ y w, (M y w).im = 0}
      one_mem' := fun y w => by by_cases h : y = w <;> simp [Matrix.one_apply, h]
      mul_mem' := fun {A B} hA hB y w => by
        rw [Matrix.mul_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Complex.mul_im, hA y k, hB k w] }
  have hle : Submonoid.closure (Set.range (siteZ (ι := ι)) ∪ Set.range (siteX (ι := ι))) ≤
      realMats := by
    refine Submonoid.closure_le.mpr ?_
    rintro M (⟨i, rfl⟩ | ⟨i, rfl⟩) y w
    · rw [siteZ_eq_pauliZPow, pauliZPow_apply]
      split_ifs <;> simp
    · rw [siteX_eq_pauliXPow, pauliXPow_apply]
      split_ifs <;> simp
  intro hmem
  have him : ((Complex.I • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) 0 0).im = 0 := hle hmem 0 0
  simp at him

end MultiQubit

end Papers.arxiv_2511_19732
