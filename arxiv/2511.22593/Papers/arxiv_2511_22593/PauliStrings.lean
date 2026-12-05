module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaromir Viswanathan, Olivier Adjoua, César
   Feniou, Siwar Badreddine, Jean-Philip Piquemal, "An Optimized Construction of Lie Algebra
   Generator Pools for Variational Quantum Eigensolvers in Chemistry", arXiv:2511.22593,
   https://arxiv.org/abs/2511.22593, DOI: https://doi.org/10.1038/s42005-026-02879-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2511_22593.LiePrelims

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pauli Strings, `su(2^N)`, `so(2^N)`, and the Binary Symplectic Representation

This module formalizes the Pauli-string framework of Viswanathan–Adjoua–Feniou–Badreddine–
Piquemal (`arXiv:2511.22593`, `main.tex` §2.2 and §4):

- **Definitions 6 & 7** (`main.tex:260-287`): single-qubit Pauli matrices `pauliI`, `pauliX`,
  `pauliY`, `pauliZ` (reusing `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`), `N`-qubit
  Hermitian Pauli strings `pauliString N v` (built directly on `Cslib.Quantum.pauliString` and
  proved equal entrywise to the `N`-fold Kronecker product), the Pauli basis `pauliBasisSet N`
  (`P_N`), and the non-identity Pauli strings `pauliBasisStar N` (`P_N^*`).
- **Remark 8** (`main.tex:288-292`): the Lie algebra `specialUnitaryLieAlgebra N` (`su(2^N)`,
  skew-Hermitian traceless `2^N × 2^N` complex matrices) and the proof that `i P_N^*` forms an
  `ℝ`-basis of `su(2^N)`. Also defines `specialOrthogonalLieAlgebra N` (`so(2^N)`) and proves
  that `skewPauli N v ∈ so(2^N) ↔ Odd (yCount v)` (`main.tex:463`).
- **Proposition 9** (`main.tex:293-304`): commutator dichotomy for
  `P₁, P₂ ∈ i P_N^*` (`[P₁, P₂] = 0` or `[P₁, P₂] = 2 P₁ P₂ = ±2 P₃` with `P₃ ∈ i P_N^*`).
- **Methods Example 1** (`main.tex:672-675`), **Methods Definition 2**
  (`main.tex:676-682`), **Methods Remark 3** (`main.tex:685-687`), and **Methods Proposition 4**
  (`main.tex:688-694`): the binary representation `pauliBinaryMap : P_N → (Fin (2 * N) → ZMod 2)`,
  the `IXYZ` example, and the symplectic inner-product commutation criterion.
-/

public section

namespace Papers.arxiv_2511_22593

open Matrix Finset Complex
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Binary symplectic vectors `𝔽₂^{2N}` and `ZMod 2 ↔ Bool` bridge -/

section BinaryVectors

/-- A binary symplectic vector in `𝔽₂^{2N}` (`main.tex:676-687`), with its first `N` entries
encoding the `X`-part and its last `N` entries encoding the `Z`-part. -/
abbrev PauliVec (N : ℕ) := Fin (2 * N) → ZMod 2

/-- Convert an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

/-- Convert a `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

theorem pauliVec_add_self {N : ℕ} (v : PauliVec N) : v + v = 0 := by
  ext i
  exact zmod2_add_self (v i)

@[simp]
theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide

@[simp]
theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

@[simp]
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = zmod2ToBool x + zmod2ToBool y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

theorem zmod2ToBool_mul (x y : ZMod 2) :
    zmod2ToBool (x * y) = zmod2ToBool x * zmod2ToBool y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

theorem zmod2ToBool_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2ToBool (∑ i ∈ s, f i) = ∑ i ∈ s, zmod2ToBool (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zmod2ToBool_zero]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zmod2ToBool_add, ih]

/-- First `N` entries (`X`-part) of `v ∈ 𝔽₂^{2N}`. -/
@[expose] def pauliXPart {N : ℕ} (v : PauliVec N) : Fin N → ZMod 2 :=
  fun k ↦ v ⟨k.1, by omega⟩

/-- Last `N` entries (`Z`-part) of `v ∈ 𝔽₂^{2N}`. -/
@[expose] def pauliZPart {N : ℕ} (v : PauliVec N) : Fin N → ZMod 2 :=
  fun k ↦ v ⟨N + k.1, by omega⟩

/-- Construct `v ∈ 𝔽₂^{2N}` from its `X`-part and `Z`-part (`main.tex:686`). -/
@[expose] def pauliVecOfXZ {N : ℕ} (x z : Fin N → ZMod 2) : PauliVec N :=
  fun i ↦ if h : i.1 < N then x ⟨i.1, h⟩ else z ⟨i.1 - N, by omega⟩

theorem pauliXPart_entry {N : ℕ} (v : PauliVec N) (k : Fin N) :
    pauliXPart v k = v ⟨k.1, by omega⟩ := by rfl

theorem pauliZPart_entry {N : ℕ} (v : PauliVec N) (k : Fin N) :
    pauliZPart v k = v ⟨N + k.1, by omega⟩ := by rfl

theorem pauliVecOfXZ_entry_of_lt {N : ℕ} (x z : Fin N → ZMod 2) {i : Fin (2 * N)} (hi : i.1 < N) :
    pauliVecOfXZ x z i = x ⟨i.1, hi⟩ := by
  simp [pauliVecOfXZ, hi]

@[simp]
theorem pauliXPart_pauliVecOfXZ {N : ℕ} (x z : Fin N → ZMod 2) :
    pauliXPart (pauliVecOfXZ x z) = x := by
  ext k
  simp [pauliXPart, pauliVecOfXZ, k.2]

@[simp]
theorem pauliZPart_pauliVecOfXZ {N : ℕ} (x z : Fin N → ZMod 2) :
    pauliZPart (pauliVecOfXZ x z) = z := by
  ext k
  have hnot : ¬ (N + k.1 < N) := by omega
  simp [pauliZPart, pauliVecOfXZ, hnot]

@[simp]
theorem pauliVecOfXZ_pauliXPart_pauliZPart {N : ℕ} (v : PauliVec N) :
    pauliVecOfXZ (pauliXPart v) (pauliZPart v) = v := by
  ext i
  by_cases h : i.1 < N
  · simp [pauliVecOfXZ, pauliXPart, h]
  · simp only [pauliVecOfXZ, pauliZPart, h, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

@[simp]
theorem pauliXPart_zero (N : ℕ) : pauliXPart (0 : PauliVec N) = 0 := by rfl

@[simp]
theorem pauliZPart_zero (N : ℕ) : pauliZPart (0 : PauliVec N) = 0 := by rfl

@[simp]
theorem pauliXPart_add {N : ℕ} (v w : PauliVec N) :
    pauliXPart (v + w) = pauliXPart v + pauliXPart w := by rfl

@[simp]
theorem pauliZPart_add {N : ℕ} (v w : PauliVec N) :
    pauliZPart (v + w) = pauliZPart v + pauliZPart w := by rfl

/-- The `X`-part as a `Bool` bitstring for `Cslib.Quantum.pauliString`. -/
def pauliXBits {N : ℕ} (v : PauliVec N) : Fin N → Bool :=
  fun k ↦ zmod2ToBool (pauliXPart v k)

/-- The `Z`-part as a `Bool` bitstring for `Cslib.Quantum.pauliString`. -/
def pauliZBits {N : ℕ} (v : PauliVec N) : Fin N → Bool :=
  fun k ↦ zmod2ToBool (pauliZPart v k)

@[simp]
theorem pauliXBits_zero (N : ℕ) : pauliXBits (0 : PauliVec N) = 0 := by
  ext k
  change zmod2ToBool 0 = false
  exact zmod2ToBool_zero

@[simp]
theorem pauliZBits_zero (N : ℕ) : pauliZBits (0 : PauliVec N) = 0 := by
  ext k
  change zmod2ToBool 0 = false
  exact zmod2ToBool_zero

theorem pauliXBits_add {N : ℕ} (v w : PauliVec N) :
    pauliXBits (v + w) = pauliXBits v + pauliXBits w := by
  ext k; exact zmod2ToBool_add _ _

theorem pauliZBits_add {N : ℕ} (v w : PauliVec N) :
    pauliZBits (v + w) = pauliZBits v + pauliZBits w := by
  ext k; exact zmod2ToBool_add _ _

theorem pauliXBits_dot_pauliZBits {N : ℕ} (v w : PauliVec N) :
    pauliXBits v ⬝ᵥ pauliZBits w = zmod2ToBool (pauliXPart v ⬝ᵥ pauliZPart w) := by
  simp only [dotProduct, pauliXBits, pauliZBits, zmod2ToBool_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (zmod2ToBool_mul _ _).symm

theorem pauliZBits_dot_pauliXBits {N : ℕ} (v w : PauliVec N) :
    pauliZBits v ⬝ᵥ pauliXBits w = zmod2ToBool (pauliZPart v ⬝ᵥ pauliXPart w) := by
  simp only [dotProduct, pauliXBits, pauliZBits, zmod2ToBool_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (zmod2ToBool_mul _ _).symm

/-- The binary symplectic pairing `φ(P_X)^T φ(P'_Z) + φ(P_Z)^T φ(P'_X) (mod 2)`
(`main.tex:691`). -/
@[expose] def pauliSymp {N : ℕ} (v w : PauliVec N) : ZMod 2 :=
  pauliXPart v ⬝ᵥ pauliZPart w + pauliZPart v ⬝ᵥ pauliXPart w

theorem pauliSymp_eq_dot {N : ℕ} (v w : PauliVec N) :
    pauliSymp v w = pauliXPart v ⬝ᵥ pauliZPart w + pauliZPart v ⬝ᵥ pauliXPart w := by rfl

@[simp]
theorem pauliSymp_zero_left {N : ℕ} (w : PauliVec N) : pauliSymp 0 w = 0 := by
  simp [pauliSymp]

@[simp]
theorem pauliSymp_zero_right {N : ℕ} (v : PauliVec N) : pauliSymp v 0 = 0 := by
  simp [pauliSymp]

theorem pauliSymp_pauliVecOfXZ {N : ℕ} (x₁ z₁ x₂ z₂ : Fin N → ZMod 2) :
    pauliSymp (pauliVecOfXZ x₁ z₁) (pauliVecOfXZ x₂ z₂) = x₁ ⬝ᵥ z₂ + z₁ ⬝ᵥ x₂ := by
  simp [pauliSymp]

@[simp]
theorem pauliSymp_self {N : ℕ} (v : PauliVec N) : pauliSymp v v = 0 := by
  have h : pauliZPart v ⬝ᵥ pauliXPart v = pauliXPart v ⬝ᵥ pauliZPart v :=
    dotProduct_comm _ _
  rw [pauliSymp, h]
  exact zmod2_add_self _

theorem pauliSymp_comm {N : ℕ} (v w : PauliVec N) : pauliSymp v w = pauliSymp w v := by
  simp only [pauliSymp, dotProduct_comm (pauliXPart v), dotProduct_comm (pauliZPart v), add_comm]

theorem pauliSymp_add_left {N : ℕ} (u v w : PauliVec N) :
    pauliSymp (u + v) w = pauliSymp u w + pauliSymp v w := by
  simp only [pauliSymp, pauliXPart_add, pauliZPart_add, add_dotProduct]
  ring

theorem pauliSymp_add_right {N : ℕ} (u v w : PauliVec N) :
    pauliSymp u (v + w) = pauliSymp u v + pauliSymp u w := by
  simp only [pauliSymp, pauliXPart_add, pauliZPart_add, dotProduct_add]
  ring

theorem pauliSymp_smul_left {N : ℕ} (c : ZMod 2) (v w : PauliVec N) :
    pauliSymp (c • v) w = c * pauliSymp v w := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [pauliSymp]

theorem pauliSymp_smul_right {N : ℕ} (c : ZMod 2) (v w : PauliVec N) :
    pauliSymp v (c • w) = c * pauliSymp v w := by
  rw [pauliSymp_comm, pauliSymp_smul_left, pauliSymp_comm]

/-- Number of `Y` tensor factors in the Pauli string with binary vector `v` (indices where both
`X`-bit and `Z`-bit equal `1`). -/
@[expose] def yCount {N : ℕ} (v : PauliVec N) : ℕ :=
  #{k : Fin N | pauliXPart v k = 1 ∧ pauliZPart v k = 1}

@[simp]
theorem yCount_zero (N : ℕ) : yCount (0 : PauliVec N) = 0 := by
  simp [yCount]

theorem yCount_cast_zmod2 {N : ℕ} (v : PauliVec N) :
    (yCount v : ZMod 2) = pauliXPart v ⬝ᵥ pauliZPart v := by
  rw [yCount, dotProduct, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases zmod2_eq_zero_or_one (pauliXPart v k) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (pauliZPart v k) with hz | hz <;>
    simp [hx, hz]

private theorem neg_one_pow_yCount {N : ℕ} (v : PauliVec N) :
    (-1 : ℂ) ^ yCount v = (Cslib.BitString.signVal (pauliXBits v ⬝ᵥ pauliZBits v) : ℂ) := by
  rw [pauliXBits_dot_pauliZBits, ← yCount_cast_zmod2]
  rcases Nat.even_or_odd (yCount v) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : yCount v % 2 = 0 := by omega
    have h0 : (yCount v : ZMod 2) = 0 := by
      rw [← ZMod.natCast_mod, hmod]; rfl
    rw [h0, zmod2ToBool_zero, Cslib.BitString.signVal_false, Complex.ofReal_one, hm,
      ← two_mul, pow_mul]
    norm_num
  · have hmod : yCount v % 2 = 1 := by omega
    have h1 : (yCount v : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, hmod]; rfl
    rw [h1, zmod2ToBool_one, Cslib.BitString.signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, hm, pow_succ, pow_mul]
    norm_num

theorem signVal_zmod2ToBool_add (a b : ZMod 2) :
    (Cslib.BitString.signVal (zmod2ToBool (a + b)) : ℂ) =
      (Cslib.BitString.signVal (zmod2ToBool a) : ℂ) *
        (Cslib.BitString.signVal (zmod2ToBool b) : ℂ) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [Cslib.BitString.signVal]
  · simp [Cslib.BitString.signVal]
  · simp [Cslib.BitString.signVal]
  · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    simp [h11, Cslib.BitString.signVal]

end BinaryVectors

/-! ### Single-qubit and `N`-qubit Pauli strings -/

section PauliMatrices

/-- Single-qubit identity Pauli matrix `I` (`main.tex:264`). -/
abbrev pauliI : Matrix Bool Bool ℂ := 1

/-- Single-qubit Pauli `X` matrix (`main.tex:267`), directly reusing `Cslib.Quantum.pauliX`. -/
noncomputable abbrev pauliX : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- Single-qubit Pauli `Y = i X Z` matrix (`main.tex:272, 671`). -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ)

/-- Single-qubit Pauli `Z` matrix (`main.tex:276`), directly reusing `Cslib.Quantum.pauliZ`. -/
noncomputable abbrev pauliZ : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = false ∧ c = true then -Complex.I
      else if b = true ∧ c = false then Complex.I else 0 := by
  rw [pauliY, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Single-qubit Pauli matrix indexed by `(x, z) ∈ 𝔽₂ × 𝔽₂`:
`(0,0) ↦ I`, `(1,0) ↦ X`, `(0,1) ↦ Z`, `(1,1) ↦ Y`. -/
noncomputable def singlePauli (x z : ZMod 2) : Matrix Bool Bool ℂ :=
  if x = 0 then (if z = 0 then pauliI else pauliZ)
  else (if z = 0 then pauliX else pauliY)

@[simp]
theorem singlePauli_zero_zero : singlePauli 0 0 = pauliI := by simp [singlePauli]

@[simp]
theorem singlePauli_one_zero : singlePauli 1 0 = pauliX := by simp [singlePauli]

@[simp]
theorem singlePauli_zero_one : singlePauli 0 1 = pauliZ := by simp [singlePauli]

@[simp]
theorem singlePauli_one_one : singlePauli 1 1 = pauliY := by simp [singlePauli]

/-- **Definition 6** (`main.tex:260-283`): the `N`-qubit Hermitian Pauli string `P(v) ∈ P_N`
associated with binary vector `v ∈ 𝔽₂^{2N}`, defined via `Cslib.Quantum.pauliString` as
`i^{w_Y(v)} X^{v_X} Z^{v_Z}`. -/
noncomputable def pauliString (N : ℕ) (v : PauliVec N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (Complex.I ^ yCount v) • Cslib.Quantum.pauliString (pauliXBits v) (pauliZBits v)

private theorem bool_add_eq (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq (a b : Bool) : a * b = (a && b) := rfl

private theorem singlePauli_entry (x z : ZMod 2) (y w : Bool) :
    singlePauli x z y w =
      (if x = 1 ∧ z = 1 then Complex.I else 1) *
        (if w = y + zmod2ToBool x then
          (Cslib.BitString.signVal (zmod2ToBool z * w) : ℂ) else 0) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
    cases y <;> cases w <;>
    simp [singlePauli, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Cslib.BitString.signVal, bool_add_eq, bool_mul_eq]

/-- Entrywise Kronecker product factorization (`main.tex:282`):
`pauliString N v y z = ∏ k, singlePauli (v_X k) (v_Z k) (y k) (z k)`. -/
theorem pauliString_apply_eq_prod {N : ℕ} (v : PauliVec N) (y z : Fin N → Bool) :
    pauliString N v y z =
      ∏ k : Fin N, singlePauli (pauliXPart v k) (pauliZPart v k) (y k) (z k) := by
  simp_rw [singlePauli_entry]
  rw [Finset.prod_mul_distrib]
  have hphase : (∏ k : Fin N, if pauliXPart v k = 1 ∧ pauliZPart v k = 1 then Complex.I else 1) =
      Complex.I ^ yCount v := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  rw [hphase, pauliString, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pauliString_apply]
  congr 1
  by_cases hz : z = y + pauliXBits v
  · rw [ite_eq_left hz]
    have hpt : ∀ k : Fin N, z k = y k + zmod2ToBool (pauliXPart v k) := fun k ↦ congrFun hz k
    have hdot : ∀ (s : Finset (Fin N)),
        (Cslib.BitString.signVal (∑ k ∈ s, pauliZBits v k * z k) : ℂ) =
          ∏ k ∈ s, (Cslib.BitString.signVal (pauliZBits v k * z k) : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.prod_empty]
        change (Cslib.BitString.signVal false : ℂ) = 1
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hxor : pauliZBits v a * z a + ∑ k ∈ s, pauliZBits v k * z k =
            (pauliZBits v a * z a ^^ ∑ k ∈ s, pauliZBits v k * z k) := rfl
        rw [hxor, Cslib.BitString.signVal_xor, Complex.ofReal_mul, ih]
    rw [dotProduct, hdot Finset.univ]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left (hpt k)]
    rfl
  · rw [ite_eq_right hz]
    have hex : ∃ k : Fin N, z k ≠ y k + zmod2ToBool (pauliXPart v k) := by
      by_contra h
      push Not at h
      exact hz (funext h)
    rcases hex with ⟨k₀, hk₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)).symm

@[simp]
theorem pauliString_zero (N : ℕ) : pauliString N 0 = 1 := by
  simp [pauliString, Cslib.Quantum.pauliString, Cslib.Quantum.pauliXPow_zero,
    Cslib.Quantum.pauliZPow_zero]

/-- Every Pauli string `pauliString N v` is Hermitian (`main.tex:286`). -/
theorem pauliString_isHermitian {N : ℕ} (v : PauliVec N) :
    (pauliString N v).IsHermitian := by
  rw [Matrix.IsHermitian, pauliString, conjTranspose_smul, Cslib.Quantum.pauliString,
    conjTranspose_mul, (Cslib.Quantum.pauliZPow_isHermitian _).eq,
    (Cslib.Quantum.pauliXPow_isHermitian _).eq, Cslib.Quantum.pauliZPow_mul_pauliXPow,
    smul_smul, star_def, map_pow, conj_I, neg_eq_neg_one_mul, mul_pow,
    neg_one_pow_yCount]
  have hsq : (Cslib.BitString.signVal (pauliXBits v ⬝ᵥ pauliZBits v) : ℂ) *
      (Cslib.BitString.signVal (pauliXBits v ⬝ᵥ pauliZBits v) : ℂ) = 1 := by
    exact_mod_cast Cslib.BitString.signVal_mul_self _
  congr 1
  linear_combination (Complex.I ^ yCount v) * hsq

/-- Every Pauli string squares to the identity: `P(v)² = I`. -/
@[simp]
theorem pauliString_mul_self {N : ℕ} (v : PauliVec N) :
    pauliString N v * pauliString N v = 1 := by
  rw [pauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
    ← pow_mul, mul_comm (yCount v) 2, pow_mul, I_sq, neg_one_pow_yCount,
    Cslib.Quantum.pauliString, Matrix.mul_assoc, ← Matrix.mul_assoc (Cslib.Quantum.pauliZPow _),
    Cslib.Quantum.pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : Cslib.Quantum.pauliXPow (pauliXBits v) *
      (Cslib.Quantum.pauliXPow (pauliXBits v) * Cslib.Quantum.pauliZPow (pauliZBits v) *
        Cslib.Quantum.pauliZPow (pauliZBits v)) = 1 := by
    rw [Matrix.mul_assoc (Cslib.Quantum.pauliXPow (pauliXBits v)),
      Cslib.Quantum.pauliZPow_mul_self, Matrix.mul_one, Cslib.Quantum.pauliXPow_mul_self]
  rw [hprod]
  have hsq : (Cslib.BitString.signVal (pauliXBits v ⬝ᵥ pauliZBits v) : ℂ) *
      (Cslib.BitString.signVal (pauliXBits v ⬝ᵥ pauliZBits v) : ℂ) = 1 := by
    exact_mod_cast Cslib.BitString.signVal_mul_self _
  rw [hsq, one_smul]

/-- Every Pauli string is unitary. -/
theorem pauliString_mem_unitaryGroup {N : ℕ} (v : PauliVec N) :
    pauliString N v ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliString N v * (pauliString N v)ᴴ = 1
  rw [(pauliString_isHermitian v).eq, pauliString_mul_self]

/-- Product of two `Cslib.Quantum.pauliString` matrices. -/
private theorem cslib_pauliString_mul {N : ℕ} (v w : PauliVec N) :
    Cslib.Quantum.pauliString (pauliXBits v) (pauliZBits v) *
      Cslib.Quantum.pauliString (pauliXBits w) (pauliZBits w) =
      (Cslib.BitString.signVal (pauliXBits w ⬝ᵥ pauliZBits v) : ℂ) •
        Cslib.Quantum.pauliString (pauliXBits (v + w)) (pauliZBits (v + w)) := by
  rw [Cslib.Quantum.pauliString, Cslib.Quantum.pauliString, Cslib.Quantum.pauliString,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Cslib.Quantum.pauliZPow (pauliZBits v)),
    Cslib.Quantum.pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc Cslib.Quantum.pauliXPow (pauliXBits v) *
        (Cslib.Quantum.pauliXPow (pauliXBits w) * Cslib.Quantum.pauliZPow (pauliZBits v) *
          Cslib.Quantum.pauliZPow (pauliZBits w))
      = (Cslib.Quantum.pauliXPow (pauliXBits v) * Cslib.Quantum.pauliXPow (pauliXBits w)) *
        (Cslib.Quantum.pauliZPow (pauliZBits v) * Cslib.Quantum.pauliZPow (pauliZBits w)) := by
          simp only [Matrix.mul_assoc]
    _ = Cslib.Quantum.pauliXPow (pauliXBits (v + w)) *
        Cslib.Quantum.pauliZPow (pauliZBits (v + w)) := by
          rw [Cslib.Quantum.pauliXPow_mul, Cslib.Quantum.pauliZPow_mul,
            pauliXBits_add, pauliZBits_add]

private theorem I_pow_mem_four_phases (k : ℕ) :
    Complex.I ^ k = 1 ∨ Complex.I ^ k = -1 ∨ Complex.I ^ k = Complex.I ∨
      Complex.I ^ k = -Complex.I := by
  have hmod := Complex.I_pow_eq_pow_mod k
  rw [hmod]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 4) <;> simp [pow_succ]

private theorem four_phases_mul {a b : ℂ}
    (ha : a = 1 ∨ a = -1 ∨ a = Complex.I ∨ a = -Complex.I)
    (hb : b = 1 ∨ b = -1 ∨ b = Complex.I ∨ b = -Complex.I) :
    a * b = 1 ∨ a * b = -1 ∨ a * b = Complex.I ∨ a * b = -Complex.I := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    simp [Complex.I_mul_I]

/-- Product formula for Hermitian Pauli strings: `P(v) P(w) = c • P(v + w)` with
`c ∈ {1, -1, i, -i}`. -/
theorem pauliString_mul_exists_phase {N : ℕ} (v w : PauliVec N) :
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauliString N v * pauliString N w = c • pauliString N (v + w) := by
  let s : ℂ := (Cslib.BitString.signVal (pauliXBits w ⬝ᵥ pauliZBits v) : ℂ)
  let c : ℂ := Complex.I ^ yCount v * Complex.I ^ yCount w * s * (-Complex.I) ^ yCount (v + w)
  have hs : s = 1 ∨ s = -1 ∨ s = Complex.I ∨ s = -Complex.I := by
    dsimp [s]
    cases pauliXBits w ⬝ᵥ pauliZBits v <;> simp [Cslib.BitString.signVal]
  have hnegI : (-Complex.I) ^ yCount (v + w) = 1 ∨ (-Complex.I) ^ yCount (v + w) = -1 ∨
      (-Complex.I) ^ yCount (v + w) = Complex.I ∨ (-Complex.I) ^ yCount (v + w) = -Complex.I := by
    have hmul : (-Complex.I) ^ yCount (v + w) =
        (-1 : ℂ) ^ yCount (v + w) * Complex.I ^ yCount (v + w) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hmul]
    refine four_phases_mul ?_ (I_pow_mem_four_phases _)
    rcases Nat.even_or_odd (yCount (v + w)) with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [hm, ← two_mul, pow_mul]; norm_num
    · right; left; rw [hm, pow_succ, pow_mul]; norm_num
  refine ⟨c, four_phases_mul (four_phases_mul (four_phases_mul (I_pow_mem_four_phases _)
    (I_pow_mem_four_phases _)) hs) hnegI, ?_⟩
  rw [pauliString, pauliString, pauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cslib_pauliString_mul, smul_smul, smul_smul]
  congr 1
  have hcancel : (-Complex.I) ^ yCount (v + w) * Complex.I ^ yCount (v + w) = 1 := by
    rw [← mul_pow]
    simp [Complex.I_mul_I]
  dsimp [c, s]
  linear_combination (Complex.I ^ yCount v * Complex.I ^ yCount w * s) * hcancel.symm

/-- Symplectic commutation law for `N`-qubit Hermitian Pauli strings. -/
theorem pauliString_mul_comm {N : ℕ} (v w : PauliVec N) :
    pauliString N v * pauliString N w =
      (Cslib.BitString.signVal (zmod2ToBool (pauliSymp v w)) : ℂ) •
        (pauliString N w * pauliString N v) := by
  rw [pauliString, pauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, cslib_pauliString_mul,
    cslib_pauliString_mul, smul_smul, smul_smul, smul_smul, add_comm v w]
  congr 1
  have h1 : (Cslib.BitString.signVal (pauliXBits w ⬝ᵥ pauliZBits v) : ℂ) =
      (Cslib.BitString.signVal (zmod2ToBool (pauliZPart v ⬝ᵥ pauliXPart w)) : ℂ) := by
    rw [pauliXBits_dot_pauliZBits, dotProduct_comm]
  have h2 : (Cslib.BitString.signVal (pauliXBits v ⬝ᵥ pauliZBits w) : ℂ) =
      (Cslib.BitString.signVal (zmod2ToBool (pauliXPart v ⬝ᵥ pauliZPart w)) : ℂ) := by
    rw [pauliXBits_dot_pauliZBits]
  have hsq : (Cslib.BitString.signVal (zmod2ToBool (pauliXPart v ⬝ᵥ pauliZPart w)) : ℂ) *
      (Cslib.BitString.signVal (zmod2ToBool (pauliXPart v ⬝ᵥ pauliZPart w)) : ℂ) = 1 := by
    exact_mod_cast Cslib.BitString.signVal_mul_self _
  rw [pauliSymp, signVal_zmod2ToBool_add, h1, h2]
  linear_combination (Complex.I ^ yCount v * Complex.I ^ yCount w *
    (Cslib.BitString.signVal (zmod2ToBool (pauliZPart v ⬝ᵥ pauliXPart w)) : ℂ)) * hsq.symm

/-- Trace of a Pauli string: `2^N` for `v = 0` (`I^{⊗N}`) and `0` for `v ≠ 0`. -/
theorem trace_pauliString {N : ℕ} (v : PauliVec N) :
    (pauliString N v).trace = if v = 0 then (2 ^ N : ℂ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.trace, Matrix.diag]
  · rw [ite_eq_right hv, pauliString, Matrix.trace_smul, smul_eq_mul]
    suffices htr : (Cslib.Quantum.pauliString (pauliXBits v) (pauliZBits v)).trace = 0 by
      rw [htr, mul_zero]
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Cslib.Quantum.pauliString_apply]
    by_cases hx : pauliXBits v = 0
    · have hz : pauliZBits v ≠ 0 := by
        intro hz
        apply hv
        rw [← pauliVecOfXZ_pauliXPart_pauliZPart v]
        have hx' : pauliXPart v = 0 := by
          ext k
          have hk : zmod2ToBool (pauliXPart v k) = false := congrFun hx k
          simpa using congrArg boolToZMod2 hk
        have hz' : pauliZPart v = 0 := by
          ext k
          have hk : zmod2ToBool (pauliZPart v k) = false := congrFun hz k
          simpa using congrArg boolToZMod2 hk
        ext i
        simp [pauliVecOfXZ, hx', hz']
      simp only [hx, add_zero, ↓reduceIte]
      have horth := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct
        (pauliZBits v) (0 : Fin N → Bool)
      rw [ite_eq_right hz] at horth
      have hreal : (∑ y : Fin N → Bool, Cslib.BitString.signVal (pauliZBits v ⬝ᵥ y)) = 0 := by
        have h0 : Cslib.BitString.signVal (0 : Bool) = 1 := Cslib.BitString.signVal_false
        simpa [dotProduct_comm, h0] using horth
      exact_mod_cast hreal
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : y ≠ y + pauliXBits v := by
        intro heq
        apply hx
        have := congrArg (y + ·) heq
        simpa [add_assoc, Cslib.BitString.add_self] using this.symm
      rw [ite_eq_right hne]

/-- Trace orthogonality of Pauli strings: `tr(P(v) P(w)) = 2^N` if `v = w` and `0` otherwise. -/
theorem trace_pauliString_mul {N : ℕ} (v w : PauliVec N) :
    (pauliString N v * pauliString N w).trace = if v = w then (2 ^ N : ℂ) else 0 := by
  by_cases h : v = w
  · subst h
    rw [ite_eq_left rfl, pauliString_mul_self, ← pauliString_zero N, trace_pauliString]
    simp
  · rw [ite_eq_right h]
    obtain ⟨c, _, hmul⟩ := pauliString_mul_exists_phase v w
    rw [hmul, Matrix.trace_smul, smul_eq_mul, trace_pauliString]
    have hne : v + w ≠ 0 := by
      intro h0
      apply h
      have := congrArg (· + w) h0
      simpa [add_assoc, pauliVec_add_self] using this
    rw [ite_eq_right hne, mul_zero]

/-- Two Pauli strings commute if and only if their binary symplectic pairing vanishes
(`main.tex:691-693`). -/
theorem commute_pauliString_iff {N : ℕ} (v w : PauliVec N) :
    Commute (pauliString N v) (pauliString N w) ↔ pauliSymp v w = 0 := by
  constructor
  · intro hcomm
    by_contra hne
    have h1 : pauliSymp v w = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
    have hneg := pauliString_mul_comm v w
    rw [h1, zmod2ToBool_one, Cslib.BitString.signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul, hcomm.eq] at hneg
    have hzero : (2 : ℂ) • (pauliString N w * pauliString N v) = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      exact add_neg_cancel _
    have hmul0 : pauliString N w * pauliString N v = 0 :=
      (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    have hone : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 0 := by
      calc (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
          = pauliString N w * (pauliString N w * pauliString N v) * pauliString N v := by
            rw [← Matrix.mul_assoc, pauliString_mul_self, Matrix.one_mul, pauliString_mul_self]
        _ = 0 := by rw [hmul0, Matrix.mul_zero, Matrix.zero_mul]
    have h01 := congrFun₂ hone (fun _ ↦ false) (fun _ ↦ false)
    simp at h01
  · intro h0
    change pauliString N v * pauliString N w = pauliString N w * pauliString N v
    rw [pauliString_mul_comm, h0, zmod2ToBool_zero, Cslib.BitString.signVal_false,
      Complex.ofReal_one, one_smul]

/-- The `4^N` Pauli strings are `ℂ`-linearly independent. -/
theorem pauliString_linearIndependent_complex (N : ℕ) :
    LinearIndependent ℂ (pauliString N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have htr : ((∑ w : PauliVec N, c w • pauliString N w) * pauliString N v).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  rw [Finset.sum_mul, Matrix.trace_sum] at htr
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliString_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero N (by norm_num))

/-- The `4^N` Pauli strings are `ℝ`-linearly independent. -/
theorem pauliString_linearIndependent_real (N : ℕ) :
    LinearIndependent ℝ (pauliString N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have hc' : ∑ w : PauliVec N, (c w : ℂ) • pauliString N w = 0 := by
    simpa only [Complex.coe_smul] using hc
  have hzero := (Fintype.linearIndependent_iff.mp (pauliString_linearIndependent_complex N)
    (fun w ↦ (c w : ℂ)) hc') v
  exact Complex.ofReal_eq_zero.mp hzero

theorem pauliString_injective (N : ℕ) : Function.Injective (pauliString N) :=
  (pauliString_linearIndependent_complex N).injective

/-- The `4^N` Pauli strings form a `ℂ`-basis of all `2^N × 2^N` complex matrices. -/
theorem pauliString_span_eq_top_complex (N : ℕ) :
    Submodule.span ℂ (Set.range (pauliString N)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (pauliString_linearIndependent_complex N)]
  rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_bool]
  rw [← pow_add, two_mul]

/-- **Definition 7** (`main.tex:284-287`): the Pauli basis `P_N` of `2^N × 2^N` Hermitian
matrices. -/
noncomputable def pauliBasisSet (N : ℕ) : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  Set.range (pauliString N)

theorem pauliString_mem_pauliBasisSet (N : ℕ) (v : PauliVec N) :
    pauliString N v ∈ pauliBasisSet N :=
  ⟨v, rfl⟩

/-- **Definition 7** (`main.tex:284-287`): the non-identity Pauli strings
`P_N^* = P_N \ {I^{⊗N}}`. -/
noncomputable def pauliBasisStar (N : ℕ) : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  pauliBasisSet N \ {1}

/-- Every `2^N × 2^N` Hermitian matrix lies in the `ℝ`-span of `P_N` (`main.tex:286`). -/
theorem mem_span_real_pauliString_of_isHermitian {N : ℕ}
    {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (pauliBasisSet N) := by
  let b : Module.Basis (PauliVec N) ℂ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
    Module.Basis.mk (pauliString_linearIndependent_complex N)
      (by rw [pauliString_span_eq_top_complex])
  have hsum : ∑ v : PauliVec N, b.repr M v • pauliString N v = M := by
    simpa [b] using b.sum_repr M
  have hcoeff_real : ∀ v : PauliVec N, (b.repr M v).im = 0 := by
    intro v
    have hconj : ∑ w : PauliVec N, (conj (b.repr M w)) • pauliString N w = M := by
      calc ∑ w : PauliVec N, (conj (b.repr M w)) • pauliString N w
          = (∑ w : PauliVec N, b.repr M w • pauliString N w)ᴴ := by
            rw [conjTranspose_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [conjTranspose_smul, (pauliString_isHermitian w).eq, star_def]
        _ = Mᴴ := by rw [hsum]
        _ = M := hM.eq
    have hdiff : ∑ w : PauliVec N, (b.repr M w - conj (b.repr M w)) • pauliString N w = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, hconj, sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp (pauliString_linearIndependent_complex N)
      (fun w ↦ b.repr M w - conj (b.repr M w)) hdiff) v
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
    linarith
  rw [← hsum]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  have hreal : b.repr M v = ((b.repr M v).re : ℂ) :=
    Complex.ext rfl (by simp [hcoeff_real v])
  rw [hreal]
  have hsmul : ((b.repr M v).re : ℂ) • pauliString N v = (b.repr M v).re • pauliString N v := rfl
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (pauliString_mem_pauliBasisSet N v))

end PauliMatrices

/-! ### Skew-Hermitian Pauli strings `i P_N^*`, `su(2^N)`, `so(2^N)`, and Proposition 9 -/

section SkewPaulisAndLieAlgebras

/-- The skew-Hermitian Pauli generator `i P(v)`. -/
noncomputable def skewPauli (N : ℕ) (v : PauliVec N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Complex.I • pauliString N v

/-- The set `i P_N^*` of non-identity skew-Hermitian Pauli strings (`main.tex:289`). -/
noncomputable def skewPauliStar (N : ℕ) : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  { M | ∃ v : PauliVec N, v ≠ 0 ∧ skewPauli N v = M }

theorem mem_skewPauliStar_iff {N : ℕ} {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} :
    M ∈ skewPauliStar N ↔ ∃ v : PauliVec N, v ≠ 0 ∧ skewPauli N v = M := Iff.rfl

theorem skewPauli_mem_skewPauliStar {N : ℕ} {v : PauliVec N} (hv : v ≠ 0) :
    skewPauli N v ∈ skewPauliStar N :=
  ⟨v, hv, rfl⟩

theorem skewPauliStar_eq_image_pauliBasisStar (N : ℕ) :
    skewPauliStar N = (fun M ↦ Complex.I • M) '' pauliBasisStar N := by
  ext M
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨pauliString N v, ⟨pauliString_mem_pauliBasisSet N v, ?_⟩, rfl⟩
    intro h1
    apply hv
    exact pauliString_injective N (h1.trans (pauliString_zero N).symm)
  · rintro ⟨P, ⟨⟨v, rfl⟩, hne⟩, rfl⟩
    refine ⟨v, ?_, rfl⟩
    intro hv
    apply hne
    rw [hv, pauliString_zero]
    exact Set.mem_singleton 1

theorem skewPauli_isSkewHermitian {N : ℕ} (v : PauliVec N) :
    (skewPauli N v)ᴴ = -skewPauli N v := by
  rw [skewPauli, conjTranspose_smul, (pauliString_isHermitian v).eq, star_def, conj_I, neg_smul]

theorem trace_skewPauli_of_ne_zero {N : ℕ} {v : PauliVec N} (hv : v ≠ 0) :
    (skewPauli N v).trace = 0 := by
  rw [skewPauli, Matrix.trace_smul, trace_pauliString, ite_eq_right hv, smul_zero]

theorem skewPauli_mul_self {N : ℕ} (v : PauliVec N) :
    skewPauli N v * skewPauli N v = -1 := by
  rw [skewPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    pauliString_mul_self, neg_one_smul]

theorem skewPauli_linearIndependent_real (N : ℕ) :
    LinearIndependent ℝ (skewPauli N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have hc' : Complex.I • ∑ w : PauliVec N, c w • pauliString N w = 0 := by
    rw [Finset.smul_sum]
    simpa only [skewPauli, smul_comm (c _ : ℝ) Complex.I] using hc
  have hsum0 : ∑ w : PauliVec N, c w • pauliString N w = 0 :=
    (smul_eq_zero.mp hc').resolve_left Complex.I_ne_zero
  exact Fintype.linearIndependent_iff.mp (pauliString_linearIndependent_real N) c hsum0 v

theorem skewPauli_injective (N : ℕ) : Function.Injective (skewPauli N) :=
  (skewPauli_linearIndependent_real N).injective

/-- The real Lie algebra `su(2^N)` of skew-Hermitian traceless `2^N × 2^N` complex matrices
(`main.tex:289`). -/
def specialUnitaryLieAlgebra (N : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) where
  carrier := { M | Mᴴ = -M ∧ M.trace = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {A B} hA hB ↦
    ⟨by rw [conjTranspose_add, hA.1, hB.1, neg_add], by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' := fun c {A} hA ↦
    ⟨by
      have hsc : (c • A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = (c : ℂ) • A := rfl
      rw [hsc, conjTranspose_smul, hA.1, star_def, Complex.conj_ofReal, smul_neg],
     by rw [Matrix.trace_smul, hA.2, smul_zero]⟩
  lie_mem' := fun {A B} hA hB ↦ by
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᴴ = -(A * B - B * A)
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.1, hB.1]
      simp [neg_sub]
    · change (A * B - B * A).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]

theorem mem_specialUnitaryLieAlgebra_iff {N : ℕ}
    {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} :
    M ∈ specialUnitaryLieAlgebra N ↔ Mᴴ = -M ∧ M.trace = 0 := Iff.rfl

theorem skewPauli_mem_specialUnitary {N : ℕ} {v : PauliVec N} (hv : v ≠ 0) :
    skewPauli N v ∈ specialUnitaryLieAlgebra N :=
  ⟨skewPauli_isSkewHermitian v, trace_skewPauli_of_ne_zero hv⟩

theorem skewPauliStar_subset_specialUnitary (N : ℕ) :
    skewPauliStar N ⊆ (specialUnitaryLieAlgebra N : Set _) := by
  rintro M ⟨v, hv, rfl⟩
  exact skewPauli_mem_specialUnitary hv

/-- **Remark 8** (`main.tex:288-292`): `i P_N^*` spans `su(2^N)` over `ℝ` (and is `ℝ`-linearly
independent by `skewPauli_linearIndependent_real`), hence forms an `ℝ`-basis of `su(2^N)`. -/
theorem span_skewPauliStar_eq_specialUnitary (N : ℕ) :
    Submodule.span ℝ (skewPauliStar N) = (specialUnitaryLieAlgebra N : Submodule ℝ _) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (skewPauliStar_subset_specialUnitary N)
  · intro M hM
    let H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (-Complex.I) • M
    have hH : H.IsHermitian := by
      rw [Matrix.IsHermitian]
      dsimp [H]
      rw [conjTranspose_smul, hM.1, star_def, map_neg, conj_I, neg_neg, smul_neg, neg_smul]
    have hHtr : H.trace = 0 := by
      dsimp [H]
      rw [Matrix.trace_smul, hM.2, smul_zero]
    let b : Module.Basis (PauliVec N) ℂ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
      Module.Basis.mk (pauliString_linearIndependent_complex N)
        (by rw [pauliString_span_eq_top_complex])
    have hsum : ∑ v : PauliVec N, b.repr H v • pauliString N v = H := by
      simpa [b] using b.sum_repr H
    have hcoeff_real : ∀ v : PauliVec N, (b.repr H v).im = 0 := by
      intro v
      have hconj : ∑ w : PauliVec N, conj (b.repr H w) • pauliString N w = H := by
        calc ∑ w : PauliVec N, conj (b.repr H w) • pauliString N w
            = (∑ w : PauliVec N, b.repr H w • pauliString N w)ᴴ := by
              rw [conjTranspose_sum]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [conjTranspose_smul, (pauliString_isHermitian w).eq, star_def]
          _ = Hᴴ := by rw [hsum]
          _ = H := hH.eq
      have hdiff : ∑ w : PauliVec N, (b.repr H w - conj (b.repr H w)) • pauliString N w = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, hconj, sub_self]
      have h0 := (Fintype.linearIndependent_iff.mp (pauliString_linearIndependent_complex N)
        (fun w ↦ b.repr H w - conj (b.repr H w)) hdiff) v
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
      linarith
    have hc0 : b.repr H 0 = 0 := by
      have htr : H.trace = b.repr H 0 * (2 ^ N : ℂ) := by
        calc H.trace = (∑ v : PauliVec N, b.repr H v • pauliString N v).trace := by rw [hsum]
          _ = ∑ v : PauliVec N, b.repr H v * (if v = 0 then (2 ^ N : ℂ) else 0) := by
            rw [Matrix.trace_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Matrix.trace_smul, smul_eq_mul, trace_pauliString]
          _ = b.repr H 0 * (2 ^ N : ℂ) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hHtr] at htr
      exact (mul_eq_zero.mp htr.symm).resolve_right (pow_ne_zero N (by norm_num))
    have hM_eq : M = Complex.I • H := by
      dsimp [H]
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hM_eq, ← hsum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp [hc0]
    · have hreal : b.repr H v = ((b.repr H v).re : ℂ) :=
        Complex.ext rfl (by simp [hcoeff_real v])
      rw [hreal, smul_comm Complex.I]
      have hsmul : ((b.repr H v).re : ℂ) • skewPauli N v = (b.repr H v).re • skewPauli N v := rfl
      change ((b.repr H v).re : ℂ) • skewPauli N v ∈ Submodule.span ℝ (skewPauliStar N)
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)

/-- The real Lie algebra `so(2^N)` of real skew-symmetric `2^N × 2^N` matrices embedded in
`Matrix (Fin N → Bool) (Fin N → Bool) ℂ` (`main.tex:463`). -/
def specialOrthogonalLieAlgebra (N : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) where
  carrier := { M | Mᵀ = -M ∧ ∀ y z, (M y z).im = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {A B} hA hB ↦
    ⟨by rw [transpose_add, hA.1, hB.1, neg_add],
     fun y z ↦ by simp [hA.2 y z, hB.2 y z]⟩
  smul_mem' := fun c {A} hA ↦
    ⟨by rw [transpose_smul, hA.1, smul_neg],
     fun y z ↦ by
       simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
         Complex.ofReal_im, hA.2 y z, mul_zero, zero_mul, add_zero]⟩
  lie_mem' := fun {A B} hA hB ↦ by
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᵀ = -(A * B - B * A)
      rw [transpose_sub, transpose_mul, transpose_mul, hA.1, hB.1]
      simp [neg_sub]
    · intro y z
      change ((A * B - B * A) y z).im = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Complex.sub_im, Complex.im_sum,
        Complex.mul_im, hA.2, hB.2, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_self]

theorem specialOrthogonalLieAlgebra_le_specialUnitary (N : ℕ) :
    specialOrthogonalLieAlgebra N ≤ specialUnitaryLieAlgebra N := by
  intro M hM
  refine ⟨?_, ?_⟩
  · ext y z
    rw [conjTranspose_apply, Matrix.neg_apply, star_def]
    have htr : M z y = -M y z := by
      simpa [transpose_apply] using congrFun₂ hM.1 y z
    rw [htr, map_neg]
    congr 1
    exact Complex.conj_eq_iff_im.mpr (hM.2 y z)
  · rw [Matrix.trace]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hdiag : M y y = -M y y := by
      simpa [transpose_apply] using congrFun₂ hM.1 y y
    have h2 : (2 : ℂ) * M y y = 0 := by linear_combination hdiag
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- A skew-Hermitian Pauli string `i P(v)` lies in `so(2^N)` if and only if it has an odd number
of `Y` tensor factors (`main.tex:463`). -/
theorem skewPauli_mem_specialOrthogonal_iff {N : ℕ} (v : PauliVec N) :
    skewPauli N v ∈ specialOrthogonalLieAlgebra N ↔ Odd (yCount v) := by
  have him_entry : ∀ y z : Fin N → Bool,
      (skewPauli N v y z).im =
        if z = y + pauliXBits v then
          (Complex.I ^ (yCount v + 1)).im * Cslib.BitString.signVal (pauliZBits v ⬝ᵥ z)
        else 0 := by
    intro y z
    rw [skewPauli, pauliString, smul_smul, ← pow_succ', Matrix.smul_apply, smul_eq_mul,
      Cslib.Quantum.pauliString_apply]
    split_ifs <;> simp
  constructor
  · intro hmem
    have h0 := hmem.2 0 (pauliXBits v)
    rw [him_entry, ite_eq_left (by rw [zero_add])] at h0
    have hsign : Cslib.BitString.signVal (pauliZBits v ⬝ᵥ pauliXBits v) ≠ 0 := by
      cases pauliZBits v ⬝ᵥ pauliXBits v <;> norm_num [Cslib.BitString.signVal]
    have hIim : (Complex.I ^ (yCount v + 1)).im = 0 := (mul_eq_zero.mp h0).resolve_right hsign
    rcases Nat.even_or_odd (yCount v) with ⟨m, hm⟩ | hodd
    · exfalso
      rw [hm, ← two_mul, pow_succ, pow_mul, I_sq] at hIim
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul] at hIim; norm_num at hIim
      · rw [hk, pow_succ, pow_mul] at hIim; norm_num at hIim
    · exact hodd
  · rintro ⟨m, hm⟩
    have hreal_phase : (Complex.I ^ (yCount v + 1)).im = 0 := by
      have hexp : yCount v + 1 = 2 * (m + 1) := by omega
      rw [hexp, pow_mul, I_sq]
      rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]; norm_num
      · rw [hk, pow_succ, pow_mul]; norm_num
    have him : ∀ y z, (skewPauli N v y z).im = 0 := fun y z ↦ by
      rw [him_entry, hreal_phase]; simp
    refine ⟨?_, him⟩
    ext y z
    have hsk := congrFun₂ (skewPauli_isSkewHermitian v) y z
    rw [conjTranspose_apply, Matrix.neg_apply, star_def,
      Complex.conj_eq_iff_im.mpr (him z y)] at hsk
    simpa [transpose_apply] using hsk

/-- If two skew Pauli strings have zero symplectic pairing, their commutator vanishes. -/
theorem skewPauli_lie_eq_zero_of_symp_zero {N : ℕ} {v w : PauliVec N}
    (h0 : pauliSymp v w = 0) :
    ⁅skewPauli N v, skewPauli N w⁆ = 0 := by
  change skewPauli N v * skewPauli N w - skewPauli N w * skewPauli N v = 0
  have hcomm : pauliString N v * pauliString N w = pauliString N w * pauliString N v :=
    (commute_pauliString_iff v w).mpr h0
  rw [skewPauli, skewPauli, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    hcomm, sub_self]

/-- If two skew Pauli strings have symplectic pairing `1`, then `v + w ≠ 0`, their commutator is
`2 • (skewPauli N v * skewPauli N w)`, and `skewPauli N v * skewPauli N w = ± skewPauli N (v + w)`.
-/
theorem skewPauli_lie_of_symp_one {N : ℕ} {v w : PauliVec N} (h1 : pauliSymp v w = 1) :
    v + w ≠ 0 ∧
    ⁅skewPauli N v, skewPauli N w⁆ = (2 : ℝ) • (skewPauli N v * skewPauli N w) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      skewPauli N v * skewPauli N w = s • skewPauli N (v + w) := by
  have hne : v + w ≠ 0 := by
    intro h0
    have hvw : v = w := by
      have := congrArg (· + w) h0
      simpa [add_assoc, pauliVec_add_self] using this
    subst hvw
    rw [pauliSymp_self] at h1
    exact zero_ne_one h1
  have hanti : pauliString N v * pauliString N w = -(pauliString N w * pauliString N v) := by
    have := pauliString_mul_comm v w
    rw [h1, zmod2ToBool_one, Cslib.BitString.signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul] at this
    exact this
  have hanti_sk : skewPauli N v * skewPauli N w = -(skewPauli N w * skewPauli N v) := by
    rw [skewPauli, skewPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hanti, smul_neg]
  have hlie : ⁅skewPauli N v, skewPauli N w⁆ = (2 : ℝ) • (skewPauli N v * skewPauli N w) := by
    change skewPauli N v * skewPauli N w - skewPauli N w * skewPauli N v = _
    have hswap : skewPauli N w * skewPauli N v = -(skewPauli N v * skewPauli N w) := by
      rw [hanti_sk, neg_neg]
    rw [hswap, sub_neg_eq_add, two_smul]
  obtain ⟨c, hc, hmul⟩ := pauliString_mul_exists_phase v w
  have hsk_mul : skewPauli N v * skewPauli N w = (c * Complex.I) • skewPauli N (v + w) := by
    rw [skewPauli, skewPauli, skewPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, hmul, smul_smul, smul_smul]
    congr 1
    linear_combination c * Complex.I_mul_I.symm
  have hsk_adj : (skewPauli N v * skewPauli N w)ᴴ = -(skewPauli N v * skewPauli N w) := by
    rw [conjTranspose_mul, skewPauli_isSkewHermitian, skewPauli_isSkewHermitian,
      neg_mul_neg, ← neg_neg (skewPauli N w * skewPauli N v), ← hanti_sk]
  have hconj_eq : conj (c * Complex.I) = c * Complex.I := by
    have h1' : conj (c * Complex.I) • (-(skewPauli N (v + w))) =
        -((c * Complex.I) • skewPauli N (v + w)) := by
      calc conj (c * Complex.I) • (-(skewPauli N (v + w)))
          = ((c * Complex.I) • skewPauli N (v + w))ᴴ := by
            rw [conjTranspose_smul, skewPauli_isSkewHermitian, star_def]
        _ = (skewPauli N v * skewPauli N w)ᴴ := by rw [← hsk_mul]
        _ = -(skewPauli N v * skewPauli N w) := hsk_adj
        _ = -((c * Complex.I) • skewPauli N (v + w)) := by rw [hsk_mul]
    rw [smul_neg, neg_inj] at h1'
    have hdiff : (conj (c * Complex.I) - c * Complex.I) • skewPauli N (v + w) = 0 := by
      rw [sub_smul, h1', sub_self]
    have hne_sk : skewPauli N (v + w) ≠ 0 := by
      intro h0
      have h10 : (-1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 0 := by
        rw [← skewPauli_mul_self (v + w), h0, Matrix.mul_zero]
      have := congrFun₂ h10 (fun _ ↦ false) (fun _ ↦ false)
      simp at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne_sk)
  have hsign : c * Complex.I = 1 ∨ c * Complex.I = -1 := by
    rcases hc with rfl | rfl | rfl | rfl
    · exfalso; have := congrArg Complex.im hconj_eq; norm_num at this
    · exfalso; have := congrArg Complex.im hconj_eq; norm_num at this
    · right; simp [Complex.I_mul_I]
    · left; simp [Complex.I_mul_I]
  refine ⟨hne, hlie, ?_⟩
  rcases hsign with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hsk_mul, hpos, one_smul, one_smul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hsk_mul, hneg, neg_one_smul, neg_one_smul]

theorem skewPauli_lie_eq_zero_iff {N : ℕ} (v w : PauliVec N) :
    ⁅skewPauli N v, skewPauli N w⁆ = 0 ↔ pauliSymp v w = 0 := by
  constructor
  · intro h0
    by_contra hne
    have h1 : pauliSymp v w = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
    obtain ⟨_, hlie, s, hs, hmul⟩ := skewPauli_lie_of_symp_one h1
    rw [h0] at hlie
    have hprod0 : skewPauli N v * skewPauli N w = 0 :=
      (smul_eq_zero.mp hlie.symm).resolve_left (by norm_num)
    rw [hprod0] at hmul
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hsk0 : skewPauli N (v + w) = 0 := (smul_eq_zero.mp hmul.symm).resolve_left hsne
    have h10 : (-1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 0 := by
      rw [← skewPauli_mul_self (v + w), hsk0, Matrix.mul_zero]
    have := congrFun₂ h10 (fun _ ↦ false) (fun _ ↦ false)
    simp at this
  · exact skewPauli_lie_eq_zero_of_symp_zero

/-- **Proposition 9** (`main.tex:293-304`): for any two Pauli generators
`P₁, P₂ ∈ i P_N^*`, either `[P₁, P₂] = 0`, or `[P₁, P₂] = 2 • (P₁ * P₂)` and there exists
`P₃ ∈ i P_N^*` such that `[P₁, P₂] = 2 • P₃` or `[P₁, P₂] = -(2 • P₃)`. -/
theorem prop_commutator_dichotomy {N : ℕ} {P₁ P₂ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (h₁ : P₁ ∈ skewPauliStar N) (h₂ : P₂ ∈ skewPauliStar N) :
    ⁅P₁, P₂⁆ = 0 ∨
      (⁅P₁, P₂⁆ = (2 : ℝ) • (P₁ * P₂) ∧
        ∃ P₃ ∈ skewPauliStar N, ⁅P₁, P₂⁆ = (2 : ℝ) • P₃ ∨ ⁅P₁, P₂⁆ = -((2 : ℝ) • P₃)) := by
  rcases h₁ with ⟨v, _, rfl⟩
  rcases h₂ with ⟨w, _, rfl⟩
  rcases zmod2_eq_zero_or_one (pauliSymp v w) with h0 | h1
  · exact Or.inl (skewPauli_lie_eq_zero_of_symp_zero h0)
  · right
    obtain ⟨hne, hlie, s, hs, hmul⟩ := skewPauli_lie_of_symp_one h1
    refine ⟨hlie, skewPauli N (v + w), ⟨v + w, hne, rfl⟩, ?_⟩
    rcases hs with rfl | rfl
    · left; rw [hlie, hmul, one_smul]
    · right; rw [hlie, hmul, neg_one_smul, smul_neg]

end SkewPaulisAndLieAlgebras

/-! ### Binary representation `φ : P_N → 𝔽₂^{2N}`, Methods Example 1, and Methods Proposition 4 -/

section BinaryRepresentation

/-- Bijection between `𝔽₂^{2N}` and the `N`-qubit Pauli basis `P_N`. -/
noncomputable def pauliBinaryEquiv (N : ℕ) : PauliVec N ≃ pauliBasisSet N :=
  Equiv.ofBijective (fun v ↦ ⟨pauliString N v, pauliString_mem_pauliBasisSet N v⟩)
    ⟨fun _ _ h ↦ pauliString_injective N (congrArg Subtype.val h),
     fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩

/-- **Methods Definition 2** (`main.tex:676-682`, **Methods Remark 3** `main.tex:685-687`): the
binary representation map `φ : P_N → 𝔽₂^{2N}` sending `P(v) ↦ v = [v_X | v_Z]`. -/
noncomputable def pauliBinaryMap (N : ℕ) : pauliBasisSet N → PauliVec N :=
  (pauliBinaryEquiv N).symm

@[simp]
theorem pauliBinaryMap_pauliString {N : ℕ} (v : PauliVec N) :
    pauliBinaryMap N ⟨pauliString N v, pauliString_mem_pauliBasisSet N v⟩ = v :=
  (pauliBinaryEquiv N).symm_apply_apply v

@[simp]
theorem pauliString_pauliBinaryMap {N : ℕ} (P : pauliBasisSet N) :
    pauliString N (pauliBinaryMap N P) = P.1 :=
  congrArg Subtype.val ((pauliBinaryEquiv N).apply_symm_apply P)

/-- **Methods Example 1** (`main.tex:672-675`): on 4 qubits, the Pauli string
`P = IXYZ` factors as `i · (IXXI)(IIZZ)` and maps under `φ` to `[0, 1, 1, 0, 0, 0, 1, 1]`. -/
theorem example_ixyz :
    let v : PauliVec 4 := ![0, 1, 1, 0, 0, 0, 1, 1]
    let vX : PauliVec 4 := ![0, 1, 1, 0, 0, 0, 0, 0]
    let vZ : PauliVec 4 := ![0, 0, 0, 0, 0, 0, 1, 1]
    pauliString 4 v = Complex.I • (pauliString 4 vX * pauliString 4 vZ) ∧
      pauliBinaryMap 4 ⟨pauliString 4 v, pauliString_mem_pauliBasisSet 4 v⟩ = v := by
  intro v vX vZ
  refine ⟨?_, pauliBinaryMap_pauliString v⟩
  have hy : yCount v = 1 := by decide
  have hyX : yCount vX = 0 := by decide
  have hyZ : yCount vZ = 0 := by decide
  have hx : pauliXBits v = pauliXBits vX := by decide
  have hz : pauliZBits v = pauliZBits vZ := by decide
  have hxZ : pauliXBits vZ = 0 := by decide
  have hzX : pauliZBits vX = 0 := by decide
  simp only [pauliString, hy, hyX, hyZ, pow_one, pow_zero, one_smul, Cslib.Quantum.pauliString,
    hx, hz, hxZ, hzX, Cslib.Quantum.pauliXPow_zero, Cslib.Quantum.pauliZPow_zero,
    Matrix.mul_one, Matrix.one_mul]

/-- **Methods Proposition 4** (`main.tex:688-694`): for any two `N`-qubit Pauli strings
`P, P' ∈ P_N`, `φ(P_X)^T φ(P'_Z) + φ(P_Z)^T φ(P'_X) (mod 2)` equals `0` iff `P` and `P'` commute,
and `1` iff they do not commute. -/
theorem prop_binary_symplectic_commutation {N : ℕ} (P P' : pauliBasisSet N) :
    let symp := pauliXPart (pauliBinaryMap N P) ⬝ᵥ pauliZPart (pauliBinaryMap N P') +
      pauliZPart (pauliBinaryMap N P) ⬝ᵥ pauliXPart (pauliBinaryMap N P')
    (symp = 0 ↔ Commute P.1 P'.1) ∧ (symp = 1 ↔ ¬ Commute P.1 P'.1) := by
  intro symp
  have h0 : symp = 0 ↔ Commute P.1 P'.1 := by
    have hcomm := commute_pauliString_iff (pauliBinaryMap N P) (pauliBinaryMap N P')
    rw [pauliString_pauliBinaryMap, pauliString_pauliBinaryMap] at hcomm
    exact hcomm.symm
  refine ⟨h0, ?_⟩
  rw [← h0]
  rcases zmod2_eq_zero_or_one symp with h | h <;> simp [h]

end BinaryRepresentation

end Papers.arxiv_2511_22593
