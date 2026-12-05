module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Duan, Ehab Al-Shaer, "Outsourcing
   SAT-based Verification Computations in Network Security", arXiv:2505.16137,
   https://arxiv.org/abs/2505.16137. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.16137/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_16137.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Solution Set Randomization over `𝔽₂` (`arXiv:2505.16137`, Section 3.3)

This module formalizes Section 3.3 (`main.tex:570-644`) of Qi Duan and Ehab Al-Shaer,
*"Outsourcing SAT-based Verification Computations in Network Security"* (`arXiv:2505.16137`):

- Linear change of variables `Y = R *ᵥ X` over `𝔽₂ = ZMod 2` for `R ∈ GL_n(𝔽₂)` (`applyF2Matrix`),
  bijection on solution sets (`solutionSet_bijection`), and breaking complementary solution
  relationships (`complement_relationship_broken`, `main.tex:195-197, 346-348`).
- Exact truth-table verification of both worked 3CNF gadgets in Section 3.3:
  - Worked Example 1 (`main.tex:587-616`): `exampleXorDisjCNF` encoding
    `(y₁ ⊕ y₂) ∨ (y₃ ⊕ y₄) ∨ (y₅ ⊕ y₆)` via dummy variables `z₁, ..., z₆`.
  - Worked Example 2 (`main.tex:619-630`): `exampleXor3CNF` encoding `y₁ ⊕ y₂ ⊕ y₃` via dummy
    variable `z`.
- General parsimonious 3CNF XOR-chain compilation `solutionSetRandomizeCNF R φ` with:
  - every clause of length `≤ 3`,
  - exact unique-extension solution correspondence (`eval_solutionSetRandomizeCNF_iff`) and
    equisatisfiability (`satisfiable_solutionSetRandomizeCNF_iff`),
  - linear clause-count bound `(solutionSetRandomizeCNF R φ).length ≤ m + 4 * matrixNnz R⁻¹ + n`.
- Formalization note on sparsity (`main.tex:639-640`): the bidiagonal family `upperBidiagF2 n` has
  `≤ 2n` non-zero entries while its inverse `upperTriOnesF2 n` has `n(n + 1)/2` non-zero entries,
  clarifying that sparsity of `R⁻¹` (rather than merely `R`) governs the clause count.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_16137

open Cslib.Logic.PL Matrix

/-! ## Linear Change of Variables `Y = R X` over `𝔽₂` (`main.tex:577-586`) -/

/-- Convert a Boolean truth value to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToF2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert an element of `ZMod 2` to a Boolean (`0 ↦ false`, `1 ↦ true`). -/
def f2ToBool (x : ZMod 2) : Bool :=
  decide (x ≠ 0)

@[simp]
theorem boolToF2_false : boolToF2 false = 0 := by rfl

@[simp]
theorem boolToF2_true : boolToF2 true = 1 := by rfl

@[simp]
theorem f2ToBool_zero : f2ToBool 0 = false := by decide

@[simp]
theorem f2ToBool_one : f2ToBool 1 = true := by decide

@[simp]
theorem f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

@[simp]
theorem boolToF2_f2ToBool (x : ZMod 2) : boolToF2 (f2ToBool x) = x := by
  have hx : x = 0 ∨ x = 1 := by
    rcases x with ⟨v, hv⟩
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl | rfl <;> decide

theorem boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

theorem f2ToBool_add (x y : ZMod 2) : f2ToBool (x + y) = xor (f2ToBool x) (f2ToBool y) := by
  have hx : x = 0 ∨ x = 1 := by
    rcases x with ⟨v, hv⟩
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy : y = 0 ∨ y = 1 := by
    rcases y with ⟨v, hv⟩
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

/-- Apply an `n × n` matrix `R` over `𝔽₂` to a Boolean assignment `σ : Fin n → Bool`
(`Y = R X` in `main.tex:580`). -/
def applyF2Matrix {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) (σ : Fin n → Bool) :
    Fin n → Bool :=
  fun i ↦ f2ToBool ((R *ᵥ fun j ↦ boolToF2 (σ j)) i)

theorem applyF2Matrix_mul {n : ℕ} (R S : Matrix (Fin n) (Fin n) (ZMod 2))
    (σ : Fin n → Bool) :
    applyF2Matrix (R * S) σ = applyF2Matrix R (applyF2Matrix S σ) := by
  funext i
  simp only [applyF2Matrix, boolToF2_f2ToBool, ← Matrix.mulVec_mulVec]

theorem applyF2Matrix_one {n : ℕ} (σ : Fin n → Bool) :
    applyF2Matrix (1 : Matrix (Fin n) (Fin n) (ZMod 2)) σ = σ := by
  funext i
  simp [applyF2Matrix]

/-- For any invertible `R ∈ GL_n(𝔽₂)`, `X ↦ R X` and `Y ↦ R⁻¹ Y` define an explicit bijection
on `{0, 1}ⁿ` (`main.tex:580-584, 632-635`). -/
def f2LinearEquiv {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := applyF2Matrix R.1
  invFun := applyF2Matrix R⁻¹.1
  left_inv σ := by
    rw [← applyF2Matrix_mul]
    have hmul : R⁻¹.1 * R.1 = 1 := by simp
    rw [hmul, applyF2Matrix_one]
  right_inv τ := by
    rw [← applyF2Matrix_mul]
    have hmul : R.1 * R⁻¹.1 = 1 := by simp
    rw [hmul, applyF2Matrix_one]

@[simp]
theorem f2LinearEquiv_apply {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (σ : Fin n → Bool) :
    f2LinearEquiv R σ = applyF2Matrix R.1 σ := by rfl

@[simp]
theorem f2LinearEquiv_symm_apply {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (τ : Fin n → Bool) :
    (f2LinearEquiv R).symm τ = applyF2Matrix R⁻¹.1 τ := by rfl

/-- Exact bijection between the solution set of a CNF `φ` and the `R`-transformed solution set
`{τ | φ.eval (R⁻¹ τ) = true}` (`main.tex:632-635`). -/
def solutionSetEquiv {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (φ : CNF (Fin n)) :
    {σ : Fin n → Bool // φ.eval σ = true} ≃
      {τ : Fin n → Bool // φ.eval ((f2LinearEquiv R).symm τ) = true} where
  toFun σ := ⟨f2LinearEquiv R σ.1, by rw [(f2LinearEquiv R).symm_apply_apply]; exact σ.2⟩
  invFun τ := ⟨(f2LinearEquiv R).symm τ.1, τ.2⟩
  left_inv σ := Subtype.ext ((f2LinearEquiv R).symm_apply_apply σ.1)
  right_inv τ := Subtype.ext ((f2LinearEquiv R).apply_symm_apply τ.1)

/-- Motivating example (`main.tex:195-197, 346-348`): the complementary solutions `(0, 0)` and
`(1, 1)` are mapped by the invertible `𝔽₂`-matrix `[[1, 1], [0, 1]]` to `(0, 0)` and `(0, 1)`,
which are no longer bitwise complements of each other. -/
theorem complement_relationship_broken :
    ∃ R : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
      let s₀ : Fin 2 → Bool := fun _ ↦ false
      let s₁ : Fin 2 → Bool := fun _ ↦ true
      (∀ i, s₁ i = !s₀ i) ∧
        ¬ (∀ i, f2LinearEquiv R s₁ i = !(f2LinearEquiv R s₀ i)) := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
  have hMmul : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply]
        decide
  let R : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := ⟨M, M, hMmul, hMmul⟩
  refine ⟨R, fun _ ↦ rfl, ?_⟩
  intro hcomp
  have h0 := hcomp 0
  have hval0 : f2LinearEquiv R (fun _ ↦ false) 0 = false := by
    rw [f2LinearEquiv_apply]
    simp [R, M, applyF2Matrix, Matrix.mulVec, dotProduct]
  have hval1 : f2LinearEquiv R (fun _ ↦ true) 0 = false := by
    rw [f2LinearEquiv_apply]
    simp only [R, applyF2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.of_apply,
      boolToF2_true]
    decide
  rw [hval0, hval1] at h0
  exact Bool.false_ne_true h0

/-! ## Worked 3CNF Gadgets from Section 3.3 (`main.tex:587-630`) -/

/-- Tseitin clauses `Z_i = (¬z_i ∨ y_a) ∧ (¬z_i ∨ ¬y_b) ∧ (z_i ∨ ¬y_a ∨ y_b)` encoding
`z_i ↔ (y_a ∧ ¬y_b)` (`main.tex:603-614`). -/
def exampleZiClauses (zVar yPos yNeg : Fin 12) : CNF (Fin 12) :=
  [[(zVar, false), (yPos, true)],
   [(zVar, false), (yNeg, false)],
   [(zVar, true), (yPos, false), (yNeg, true)]]

/-- Worked Example 1 (`main.tex:587-616`): CNF over variables `y₁..y₆` (indices `0..5`) and dummy
variables `z₁..z₆` (indices `6..11`) encoding `(y₁ ⊕ y₂) ∨ (y₃ ⊕ y₄) ∨ (y₅ ⊕ y₆)` as
`(⋁_{i=1}^6 z_i) ∧ ⋀_{i=1}^6 Z_i`. -/
def exampleXorDisjCNF : CNF (Fin 12) :=
  [[(⟨6, by omega⟩, true), (⟨7, by omega⟩, true), (⟨8, by omega⟩, true),
    (⟨9, by omega⟩, true), (⟨10, by omega⟩, true), (⟨11, by omega⟩, true)]] ++
  exampleZiClauses ⟨6, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ++
  exampleZiClauses ⟨7, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ++
  exampleZiClauses ⟨8, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ++
  exampleZiClauses ⟨9, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ++
  exampleZiClauses ⟨10, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ ++
  exampleZiClauses ⟨11, by omega⟩ ⟨5, by omega⟩ ⟨4, by omega⟩

private theorem eval_exampleZiClauses (σ : Fin 12 → Bool) (zVar yPos yNeg : Fin 12) :
    (exampleZiClauses zVar yPos yNeg).eval σ = true ↔
      σ zVar = (σ yPos && !(σ yNeg)) := by
  simp only [exampleZiClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ zVar <;> cases σ yPos <;> cases σ yNeg <;> decide

/-- Verification of Worked Example 1 (`main.tex:587-616`): `exampleXorDisjCNF` is satisfiable
for a given `y : Fin 6 → Bool` by some dummy assignment `z : Fin 6 → Bool` if and only if
`(y₁ ⊕ y₂) ∨ (y₃ ⊕ y₄) ∨ (y₅ ⊕ y₆) = true`. -/
theorem exampleXorDisjCNF_equiv (y : Fin 6 → Bool) :
    (∃ z : Fin 6 → Bool,
      exampleXorDisjCNF.eval (fun v : Fin 12 ↦ if h : v.1 < 6 then y ⟨v.1, h⟩
        else z ⟨v.1 - 6, by omega⟩) = true) ↔
      (xor (y 0) (y 1) || xor (y 2) (y 3) || xor (y 4) (y 5)) = true := by
  let ext (z : Fin 6 → Bool) : Fin 12 → Bool :=
    fun v ↦ if h : v.1 < 6 then y ⟨v.1, h⟩ else z ⟨v.1 - 6, by omega⟩
  have heval : ∀ z : Fin 6 → Bool,
      exampleXorDisjCNF.eval (ext z) = true ↔
        (z 0 || z 1 || z 2 || z 3 || z 4 || z 5) = true ∧
        z 0 = (y 0 && !(y 1)) ∧ z 1 = (y 1 && !(y 0)) ∧
        z 2 = (y 2 && !(y 3)) ∧ z 3 = (y 3 && !(y 2)) ∧
        z 4 = (y 4 && !(y 5)) ∧ z 5 = (y 5 && !(y 4)) := by
    intro z
    simp only [exampleXorDisjCNF, CNF.eval_append, Bool.and_eq_true, eval_exampleZiClauses]
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
      Bool.or_false, Bool.and_true, ext]
    have h0 : (⟨0, by omega⟩ : Fin 6) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 6) = 1 := rfl
    have h2 : (⟨2, by omega⟩ : Fin 6) = 2 := rfl
    have h3 : (⟨3, by omega⟩ : Fin 6) = 3 := rfl
    have h4 : (⟨4, by omega⟩ : Fin 6) = 4 := rfl
    have h5 : (⟨5, by omega⟩ : Fin 6) = 5 := rfl
    simp only [show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega,
      show (2 : ℕ) < 6 by omega, show (3 : ℕ) < 6 by omega,
      show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
      show ¬ (6 : ℕ) < 6 by omega, show ¬ (7 : ℕ) < 6 by omega,
      show ¬ (8 : ℕ) < 6 by omega, show ¬ (9 : ℕ) < 6 by omega,
      show ¬ (10 : ℕ) < 6 by omega, show ¬ (11 : ℕ) < 6 by omega,
      ↓reduceDIte, h0, h1, h2, h3, h4, h5]
    simp only [beq_true, Bool.or_assoc, and_assoc]
  constructor
  · rintro ⟨z, hz⟩
    rcases (heval z).1 hz with ⟨hor, h0, h1, h2, h3, h4, h5⟩
    rw [h0, h1, h2, h3, h4, h5] at hor
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
      cases hy3 : y 3 <;> cases hy4 : y 4 <;> cases hy5 : y 5 <;>
      simp [hy0, hy1, hy2, hy3, hy4, hy5] at hor ⊢
  · intro hxor
    let z : Fin 6 → Bool
      | ⟨0, _⟩ => y 0 && !(y 1)
      | ⟨1, _⟩ => y 1 && !(y 0)
      | ⟨2, _⟩ => y 2 && !(y 3)
      | ⟨3, _⟩ => y 3 && !(y 2)
      | ⟨4, _⟩ => y 4 && !(y 5)
      | ⟨5, _⟩ => y 5 && !(y 4)
    refine ⟨z, (heval z).2 ?_⟩
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [z]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
      cases hy3 : y 3 <;> cases hy4 : y 4 <;> cases hy5 : y 5 <;>
      simp [hy0, hy1, hy2, hy3, hy4, hy5] at hxor ⊢

/-- Worked Example 2 (`main.tex:619-630`): the 6-clause 3CNF over variables `y₁, y₂, y₃`
(indices `0, 1, 2`) and dummy variable `z` (index `3`) encoding `y₁ ⊕ y₂ ⊕ y₃ = true`. -/
def exampleXor3CNF : CNF (Fin 4) :=
  [[(⟨3, by omega⟩, true), (⟨0, by omega⟩, true), (⟨1, by omega⟩, true)],
   [(⟨3, by omega⟩, true), (⟨0, by omega⟩, false), (⟨1, by omega⟩, false)],
   [(⟨3, by omega⟩, false), (⟨0, by omega⟩, false), (⟨1, by omega⟩, true)],
   [(⟨3, by omega⟩, false), (⟨0, by omega⟩, true), (⟨1, by omega⟩, false)],
   [(⟨3, by omega⟩, true), (⟨2, by omega⟩, false)],
   [(⟨2, by omega⟩, true), (⟨3, by omega⟩, false)]]

/-- Verification of Worked Example 2 (`main.tex:619-630`): `exampleXor3CNF` is satisfiable
for `(y₁, y₂, y₃)` by some dummy bit `z` if and only if `y₁ ⊕ y₂ ⊕ y₃ = true`. -/
theorem exampleXor3CNF_equiv (y₀ y₁ y₂ : Bool) :
    (∃ z : Bool,
      exampleXor3CNF.eval (fun v : Fin 4 ↦ match v with
        | ⟨0, _⟩ => y₀
        | ⟨1, _⟩ => y₁
        | ⟨2, _⟩ => y₂
        | ⟨3, _⟩ => z) = true) ↔
      xor (xor y₀ y₁) y₂ = true := by
  cases y₀ <;> cases y₁ <;> cases y₂ <;>
    simp [exampleXor3CNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk]

/-! ## General 3CNF XOR-Chain Compilation & Sparsity Bound (`main.tex:583-586, 632-640`) -/

/-- Four 3-clauses encoding the Tseitin XOR gate `w ↔ (a ⊕ b)`. -/
def xorGateClauses {V : Type*} (w a b : V) : CNF V :=
  [[(w, false), (a, true), (b, true)],
   [(w, false), (a, false), (b, false)],
   [(w, true), (a, false), (b, true)],
   [(w, true), (a, true), (b, false)]]

/-- Two 2-clauses encoding equality `w ↔ a`. -/
def eqGateClauses {V : Type*} (w a : V) : CNF V :=
  [[(w, false), (a, true)],
   [(w, true), (a, false)]]

theorem eval_xorGateClauses_iff {V : Type*} (σ : V → Bool) (w a b : V) :
    (xorGateClauses w a b).eval σ = true ↔ σ w = xor (σ a) (σ b) := by
  simp only [xorGateClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ w <;> cases σ a <;> cases σ b <;> decide

theorem eval_eqGateClauses_iff {V : Type*} (σ : V → Bool) (w a : V) :
    (eqGateClauses w a).eval σ = true ↔ σ w = σ a := by
  simp only [eqGateClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ w <;> cases σ a <;> decide

theorem length_le_three_xorGateClauses {V : Type*} (w a b : V)
    {c : Clause V} (hc : c ∈ xorGateClauses w a b) : c.length ≤ 3 := by
  simp only [xorGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp

theorem length_le_three_eqGateClauses {V : Type*} (w a : V)
    {c : Clause V} (hc : c ∈ eqGateClauses w a) : c.length ≤ 3 := by
  simp only [eqGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp

@[simp]
theorem length_xorGateClauses {V : Type*} (w a b : V) :
    (xorGateClauses w a b).length = 4 := by rfl

@[simp]
theorem length_eqGateClauses {V : Type*} (w a : V) :
    (eqGateClauses w a).length = 2 := by rfl

/-- Variable type for the XOR-substituted 3CNF formula:
- `orig i`: original variable `x_i` (`Fin n`),
- `rand j`: randomized variable `y_j` (`Fin n`),
- `aux i t`: intermediate XOR-chain wire `t` for row `i` (`Fin n × ℕ`). -/
inductive XorVar (n : ℕ) : Type
  | orig (i : Fin n)
  | rand (j : Fin n)
  | aux (i : Fin n) (t : ℕ)
  deriving DecidableEq

/-- List of nonzero column indices in row `i` of an `n × n` `𝔽₂`-matrix `M`. -/
def rowSupport {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j ↦ M i j ≠ 0

/-- Total number of nonzero entries in an `n × n` `𝔽₂`-matrix `M`. -/
def matrixNnz {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : ℕ :=
  ∑ i : Fin n, (rowSupport M i).length

/-- Recursive 3CNF XOR-chain enforcing `target ↔ (acc ⊕ ⨁_{j ∈ js} y_j)` using fresh auxiliary
wires `XorVar.aux i step`, `XorVar.aux i (step + 1)`, ... -/
def xorChainAux {n : ℕ} (i : Fin n) (target : XorVar n) (acc : XorVar n)
    (step : ℕ) : List (Fin n) → CNF (XorVar n)
  | [] => eqGateClauses target acc
  | [j] => xorGateClauses target acc (XorVar.rand j)
  | j :: rest =>
      let nextWire := XorVar.aux i step
      xorGateClauses nextWire acc (XorVar.rand j) ++
        xorChainAux i target nextWire (step + 1) rest

/-- 3CNF encoding `x_i ↔ ⨁_{j ∈ js} y_j` for a list `js` of `y`-indices. -/
def xorRowCNF {n : ℕ} (i : Fin n) : List (Fin n) → CNF (XorVar n)
  | [] => [[(XorVar.orig i, false)]]
  | [j] => eqGateClauses (XorVar.orig i) (XorVar.rand j)
  | j :: rest => xorChainAux i (XorVar.orig i) (XorVar.rand j) 0 rest

/-- Full 3CNF produced by Solution Set Randomization (`main.tex:583-586, 632-640`):
conjoins the original 3-clauses on `XorVar.orig` with the shared 3CNF XOR-chains enforcing
`x_i ↔ (R⁻¹ *ᵥ y)_i` for every `i : Fin n`. -/
def solutionSetRandomizeCNF {n m : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (φ : ThreeSAT n m) :
    CNF (XorVar n) :=
  φ.toCNF.relabel XorVar.orig ++
    (List.finRange n).flatMap fun i ↦ xorRowCNF i (rowSupport R⁻¹.1 i)

private theorem length_xorChainAux_le {n : ℕ} (i : Fin n) (target acc : XorVar n)
    (step : ℕ) (js : List (Fin n)) :
    (xorChainAux i target acc step js).length ≤ 4 * js.length + 2 := by
  induction js generalizing acc step with
  | nil => simp [xorChainAux, eqGateClauses]
  | cons j rest ih =>
    cases rest with
    | nil => simp [xorChainAux, xorGateClauses]
    | cons j₂ rest₂ =>
      simp only [xorChainAux, List.length_append, List.length_cons]
      have hlen : (xorGateClauses (XorVar.aux i step) acc (XorVar.rand j)).length = 4 := rfl
      have ih' := ih (XorVar.aux i step) (step + 1)
      simp only [List.length_cons] at ih'
      omega

private theorem length_xorRowCNF_le {n : ℕ} (i : Fin n) (js : List (Fin n)) :
    (xorRowCNF i js).length ≤ 4 * js.length + 1 := by
  cases js with
  | nil => simp [xorRowCNF]
  | cons j rest =>
    cases rest with
    | nil => simp [xorRowCNF, eqGateClauses]
    | cons j₂ rest₂ =>
      have h := length_xorChainAux_le i (XorVar.orig i) (XorVar.rand j) 0 (j₂ :: rest₂)
      simp only [xorRowCNF, List.length_cons] at h ⊢
      omega

private theorem length_le_three_xorChainAux {n : ℕ} (i : Fin n) (target acc : XorVar n)
    (step : ℕ) (js : List (Fin n)) {c : Clause (XorVar n)}
    (hc : c ∈ xorChainAux i target acc step js) : c.length ≤ 3 := by
  induction js generalizing acc step with
  | nil => exact length_le_three_eqGateClauses _ _ hc
  | cons j rest ih =>
    cases rest with
    | nil => exact length_le_three_xorGateClauses _ _ _ hc
    | cons j₂ rest₂ =>
      simp only [xorChainAux, List.mem_append] at hc
      rcases hc with h1 | h2
      · exact length_le_three_xorGateClauses _ _ _ h1
      · exact ih _ _ h2

private theorem length_le_three_xorRowCNF {n : ℕ} (i : Fin n) (js : List (Fin n))
    {c : Clause (XorVar n)} (hc : c ∈ xorRowCNF i js) : c.length ≤ 3 := by
  cases js with
  | nil =>
    simp only [xorRowCNF, List.mem_singleton] at hc
    subst hc
    simp
  | cons j rest =>
    cases rest with
    | nil => exact length_le_three_eqGateClauses _ _ hc
    | cons j₂ rest₂ => exact length_le_three_xorChainAux _ _ _ _ _ hc

/-- Every clause in `solutionSetRandomizeCNF R φ` has length at most `3` (standard 3CNF). -/
theorem solutionSetRandomizeCNF_is_3CNF {n m : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (φ : ThreeSAT n m)
    {c : Clause (XorVar n)} (hc : c ∈ solutionSetRandomizeCNF R φ) :
    c.length ≤ 3 := by
  simp only [solutionSetRandomizeCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with hrel | ⟨i, _, hrow⟩
  · simp only [CNF.relabel, List.mem_map] at hrel
    rcases hrel with ⟨c₀, hc₀, rfl⟩
    rw [Clause.length_relabel, φ.clause_length_eq_three hc₀]
  · exact length_le_three_xorRowCNF _ _ hrow

/-- Clause-count bound (`main.tex:636-640`): the total number of clauses in
`solutionSetRandomizeCNF R φ` is at most `m + 4 * matrixNnz R⁻¹ + n` (linear in `n` whenever
`R⁻¹` has `O(n)` non-zero entries and `m = O(n)`). -/
theorem length_solutionSetRandomizeCNF_le {n m : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (φ : ThreeSAT n m) :
    (solutionSetRandomizeCNF R φ).length ≤ m + 4 * matrixNnz R⁻¹.1 + n := by
  simp only [solutionSetRandomizeCNF, List.length_append, CNF.relabel, List.length_map,
    ThreeSAT.length_toCNF, List.length_flatMap]
  have hsum :
      ((List.finRange n).map fun i ↦ (xorRowCNF i (rowSupport R⁻¹.1 i)).length).sum ≤
        4 * matrixNnz R⁻¹.1 + n := by
    have h1 :
        ((List.finRange n).map fun i ↦ (xorRowCNF i (rowSupport R⁻¹.1 i)).length).sum =
          ∑ i : Fin n, (xorRowCNF i (rowSupport R⁻¹.1 i)).length :=
      (Fin.sum_univ_def _).symm
    rw [h1]
    calc ∑ i : Fin n, (xorRowCNF i (rowSupport R⁻¹.1 i)).length
        ≤ ∑ i : Fin n, (4 * (rowSupport R⁻¹.1 i).length + 1) :=
          Finset.sum_le_sum fun i _ ↦ length_xorRowCNF_le i (rowSupport R⁻¹.1 i)
      _ = 4 * (∑ i : Fin n, (rowSupport R⁻¹.1 i).length) + ∑ _i : Fin n, 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * matrixNnz R⁻¹.1 + n := by
          simp [matrixNnz]
  omega

/-- Parity fold of a list of Booleans starting from an accumulator. -/
def xorList (init : Bool) (bs : List Bool) : Bool :=
  bs.foldl xor init

private theorem xorList_cons (init b : Bool) (bs : List Bool) :
    xorList init (b :: bs) = xorList (xor init b) bs := rfl

private theorem eval_xorChainAux_sound {n : ℕ} (i : Fin n) (target acc : XorVar n)
    (step : ℕ) (js : List (Fin n)) (τ : XorVar n → Bool)
    (h : (xorChainAux i target acc step js).eval τ = true) :
    τ target = xorList (τ acc) (js.map fun j ↦ τ (XorVar.rand j)) := by
  induction js generalizing acc step with
  | nil =>
    exact (eval_eqGateClauses_iff τ target acc).1 h
  | cons j rest ih =>
    cases rest with
    | nil =>
      exact (eval_xorGateClauses_iff τ target acc (XorVar.rand j)).1 h
    | cons j₂ rest₂ =>
      simp only [xorChainAux, CNF.eval_append, Bool.and_eq_true] at h
      have hwire : τ (XorVar.aux i step) = xor (τ acc) (τ (XorVar.rand j)) :=
        (eval_xorGateClauses_iff τ _ _ _).1 h.1
      have ih' := ih (XorVar.aux i step) (step + 1) h.2
      rw [hwire] at ih'
      simpa [xorList] using ih'

private theorem eval_xorRowCNF_sound {n : ℕ} (i : Fin n) (js : List (Fin n))
    (τ : XorVar n → Bool) (h : (xorRowCNF i js).eval τ = true) :
    τ (XorVar.orig i) = xorList false (js.map fun j ↦ τ (XorVar.rand j)) := by
  cases js with
  | nil =>
    simp only [xorRowCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true] at h
    simpa [xorList] using h
  | cons j rest =>
    cases rest with
    | nil =>
      have heq := (eval_eqGateClauses_iff τ (XorVar.orig i) (XorVar.rand j)).1 h
      simpa [xorList] using heq
    | cons j₂ rest₂ =>
      have heq := eval_xorChainAux_sound i (XorVar.orig i) (XorVar.rand j) 0 (j₂ :: rest₂) τ h
      simpa [xorList] using heq

private theorem xorList_eq_f2_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (i : Fin n) (y : Fin n → Bool) :
    xorList false ((rowSupport M i).map fun j ↦ y j) = applyF2Matrix M y i := by
  have hfold : ∀ (init : Bool) (l : List (Fin n)),
      boolToF2 (xorList init (l.map y)) = boolToF2 init + (l.map fun j ↦ boolToF2 (y j)).sum := by
    intro init l
    induction l generalizing init with
    | nil => simp [xorList]
    | cons j rest ih =>
      simp only [List.map_cons, xorList_cons, List.sum_cons]
      rw [ih, boolToF2_xor, add_assoc]
  have hcast := hfold false (rowSupport M i)
  rw [boolToF2_false, zero_add] at hcast
  have hsum : ((rowSupport M i).map fun j ↦ boolToF2 (y j)).sum =
      (M *ᵥ fun j ↦ boolToF2 (y j)) i := by
    change _ = ∑ j : Fin n, M i j * boolToF2 (y j)
    rw [Fin.sum_univ_def]
    simp only [rowSupport]
    induction (List.finRange n) with
    | nil => simp
    | cons j rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h0 : M i j = 0
      · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          zero_mul, zero_add]
        exact ih
      · have h1 : M i j = 1 := by
          rcases hval : M i j with ⟨v, hv⟩
          interval_cases v
          · exact absurd hval h0
          · rfl
        have hdec : decide (M i j ≠ 0) = true := decide_eq_true h0
        rw [hdec]
        simp only [↓reduceIte, List.map_cons, List.sum_cons, h1, one_mul]
        rw [ih]
  rw [hsum] at hcast
  rw [applyF2Matrix, ← hcast, f2ToBool_boolToF2]

/-- Canonical extension of a randomized assignment `y : Fin n → Bool` to all `XorVar n` variables
(setting `orig i = (R⁻¹ *ᵥ y) i` and every intermediate `aux i t` to the prefix XOR). -/
def extendXorAssignment {n : ℕ} (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (y : Fin n → Bool) : XorVar n → Bool :=
  fun v ↦ match v with
    | XorVar.orig i => applyF2Matrix R⁻¹.1 y i
    | XorVar.rand j => y j
    | XorVar.aux i t => xorList false (((rowSupport R⁻¹.1 i).take (t + 2)).map y)

private theorem eval_xorChainAux_complete {n : ℕ} (i : Fin n)
    (target : XorVar n) (acc : XorVar n) (step : ℕ) (js : List (Fin n))
    (τ : XorVar n → Bool)
    (haux : ∀ k, k < js.length - 1 →
      τ (XorVar.aux i (step + k)) =
        xorList (τ acc) ((js.take (k + 1)).map fun j ↦ τ (XorVar.rand j)))
    (htarget : τ target = xorList (τ acc) (js.map fun j ↦ τ (XorVar.rand j))) :
    (xorChainAux i target acc step js).eval τ = true := by
  induction js generalizing acc step with
  | nil =>
    exact (eval_eqGateClauses_iff τ target acc).2 htarget
  | cons j rest ih =>
    cases rest with
    | nil =>
      exact (eval_xorGateClauses_iff τ target acc (XorVar.rand j)).2 htarget
    | cons j₂ rest₂ =>
      simp only [xorChainAux, CNF.eval_append, Bool.and_eq_true]
      have hfirst : τ (XorVar.aux i step) = xor (τ acc) (τ (XorVar.rand j)) := by
        simpa [xorList] using haux 0 (by simp)
      refine ⟨(eval_xorGateClauses_iff τ _ _ _).2 hfirst, ?_⟩
      apply ih (XorVar.aux i step) (step + 1)
      · intro k hk
        have hk' := haux (k + 1) (by simp at hk ⊢; omega)
        have hstep : step + (k + 1) = step + 1 + k := by omega
        rw [hstep] at hk'
        rw [hk', hfirst]
        simp [xorList]
      · rw [htarget, hfirst]
        simp [xorList]

private theorem eval_xorRowCNF_extend {n : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (y : Fin n → Bool) (i : Fin n) :
    (xorRowCNF i (rowSupport R⁻¹.1 i)).eval (extendXorAssignment R y) = true := by
  have hval : extendXorAssignment R y (XorVar.orig i) =
      xorList false ((rowSupport R⁻¹.1 i).map y) := by
    simp only [extendXorAssignment]
    exact (xorList_eq_f2_sum R⁻¹.1 i y).symm
  cases hsupp : rowSupport R⁻¹.1 i with
  | nil =>
    rw [hsupp] at hval
    simp only [xorRowCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true]
    simpa [xorList] using hval
  | cons j rest =>
    cases rest with
    | nil =>
      rw [hsupp] at hval
      apply (eval_eqGateClauses_iff _ _ _).2
      simpa [xorList, extendXorAssignment] using hval
    | cons j₂ rest₂ =>
      simp only [xorRowCNF]
      apply eval_xorChainAux_complete
      · intro k _
        simp only [Nat.zero_add, extendXorAssignment, hsupp]
        simp [xorList]
      · rw [hval, hsupp]
        simp [xorList, extendXorAssignment]

/-- **Soundness of Solution Set Randomization (`main.tex:632-635`)**: any satisfying assignment `τ`
of `solutionSetRandomizeCNF R φ` recovers a satisfying assignment `σ = R⁻¹ *ᵥ (τ ∘ XorVar.rand)`
of `φ`, matching `τ ∘ XorVar.orig`. -/
theorem solutionSetRandomizeCNF_sound {n m : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (φ : ThreeSAT n m)
    {τ : XorVar n → Bool} (hτ : (solutionSetRandomizeCNF R φ).eval τ = true) :
    let y : Fin n → Bool := fun j ↦ τ (XorVar.rand j)
    (∀ i : Fin n, τ (XorVar.orig i) = (f2LinearEquiv R).symm y i) ∧
      φ.toCNF.eval ((f2LinearEquiv R).symm y) = true := by
  intro y
  simp only [solutionSetRandomizeCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel,
    CNF.eval_flatMap_eq_true_iff] at hτ
  have horig : ∀ i : Fin n, τ (XorVar.orig i) = (f2LinearEquiv R).symm y i := by
    intro i
    have hrow := hτ.2 i (List.mem_finRange i)
    have hsound := eval_xorRowCNF_sound i _ τ hrow
    rw [hsound]
    exact xorList_eq_f2_sum _ i y
  refine ⟨horig, ?_⟩
  have hfun : (fun i ↦ τ (XorVar.orig i)) = (f2LinearEquiv R).symm y := funext horig
  simpa [Function.comp_def, hfun] using hτ.1

/-- **Completeness of Solution Set Randomization (`main.tex:632-635`)**: every satisfying assignment
`σ` of `φ` maps via `y = R *ᵥ σ` and `extendXorAssignment R y` to a satisfying assignment of
`solutionSetRandomizeCNF R φ`. -/
theorem solutionSetRandomizeCNF_complete {n m : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (φ : ThreeSAT n m)
    {σ : Fin n → Bool} (hσ : φ.toCNF.eval σ = true) :
    let y := f2LinearEquiv R σ
    (solutionSetRandomizeCNF R φ).eval (extendXorAssignment R y) = true ∧
      (∀ j : Fin n, extendXorAssignment R y (XorVar.rand j) = y j) ∧
      (∀ i : Fin n, extendXorAssignment R y (XorVar.orig i) = σ i) := by
  intro y
  have hinv : (f2LinearEquiv R).symm y = σ := (f2LinearEquiv R).symm_apply_apply σ
  refine ⟨?_, fun _ ↦ rfl, fun i ↦ congrFun hinv i⟩
  simp only [solutionSetRandomizeCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel,
    CNF.eval_flatMap_eq_true_iff]
  refine ⟨?_, fun i _ ↦ eval_xorRowCNF_extend R y i⟩
  have hfun : (extendXorAssignment R y ∘ XorVar.orig) = σ := by
    funext i
    exact congrFun hinv i
  rw [hfun]
  exact hσ

/-- **Equisatisfiability of Solution Set Randomization (`main.tex:583-586, 632-635`)**: `φ` is
satisfiable if and only if the 3CNF `solutionSetRandomizeCNF R φ` is satisfiable. -/
theorem satisfiable_solutionSetRandomizeCNF_iff {n m : ℕ}
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (φ : ThreeSAT n m) :
    (solutionSetRandomizeCNF R φ).Satisfiable ↔ φ.toCNF.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨_, (solutionSetRandomizeCNF_sound R φ hτ).2⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, (solutionSetRandomizeCNF_complete R φ hσ).1⟩

/-! ## Formalization Note: Sparsity of `R` vs. Sparsity of `R⁻¹` (`main.tex:639-640`) -/

/-- Upper bidiagonal `n × n` matrix over `𝔽₂` with `1`s on the main diagonal and superdiagonal. -/
def upperBidiagF2 (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0

/-- Upper triangular all-ones `n × n` matrix over `𝔽₂` (`1` iff `i ≤ j`). -/
def upperTriOnesF2 (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0

/-- `upperTriOnesF2 n` is the exact `𝔽₂`-inverse of `upperBidiagF2 n`. -/
theorem upperBidiagF2_mul_upperTriOnesF2 (n : ℕ) :
    upperBidiagF2 n * upperTriOnesF2 n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, upperBidiagF2, upperTriOnesF2, Matrix.of_apply, Matrix.one_apply]
  by_cases hi1 : i.1 + 1 < n
  · let iNext : Fin n := ⟨i.1 + 1, hi1⟩
    have hne : i ≠ iNext := fun h ↦ by
      have := congrArg Fin.val h
      simp [iNext] at this
    have hsum :
        (∑ k : Fin n, (if k.1 = i.1 ∨ k.1 = i.1 + 1 then (1 : ZMod 2) else 0) *
            (if k.1 ≤ j.1 then 1 else 0)) =
          (if i.1 ≤ j.1 then (1 : ZMod 2) else 0) +
            (if i.1 + 1 ≤ j.1 then (1 : ZMod 2) else 0) := by
      have hfin : (Finset.univ : Finset (Fin n)).sum
          (fun k ↦ (if k.1 = i.1 ∨ k.1 = i.1 + 1 then (1 : ZMod 2) else 0) *
            (if k.1 ≤ j.1 then 1 else 0)) =
          ({i, iNext} : Finset (Fin n)).sum
          (fun k ↦ (if k.1 = i.1 ∨ k.1 = i.1 + 1 then (1 : ZMod 2) else 0) *
            (if k.1 ≤ j.1 then 1 else 0)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hk1 : k.1 ≠ i.1 := fun h ↦ hk (by rw [Fin.ext h]; exact Finset.mem_insert_self _ _)
        have hk2 : k.1 ≠ i.1 + 1 := fun h ↦ hk (Finset.mem_insert_of_mem
          (Finset.mem_singleton.2 (Fin.ext h)))
        simp [hk1, hk2]
      rw [hfin, Finset.sum_pair hne]
      simp [iNext]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ (i.1 + 1 ≤ i.1) := by omega
      simp [hnot]
    · by_cases hle : i.1 ≤ j.1
      · have hle1 : i.1 + 1 ≤ j.1 := by
          have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        simp only [hle, hle1, ↓reduceIte, hij]
        decide
      · have hnot1 : ¬ (i.1 + 1 ≤ j.1) := by omega
        simp [hle, hnot1, hij]
  · have hsum :
        (∑ k : Fin n, (if k.1 = i.1 ∨ k.1 = i.1 + 1 then (1 : ZMod 2) else 0) *
            (if k.1 ≤ j.1 then 1 else 0)) =
          (if i.1 ≤ j.1 then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hk1 : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        have hk2 : k.1 ≠ i.1 + 1 := by omega
        simp [hk1, hk2]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp
    · have hnot : ¬ (i.1 ≤ j.1) := by
        have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        omega
      simp [hnot, hij]

/-- Counterexample clarifying `main.tex:639-640`: `upperBidiagF2 n` is invertible over `𝔽₂` with
at most `2n` non-zero entries (linear in `n`), yet its inverse `upperTriOnesF2 n` has
`n(n + 1) / 2` non-zero entries (quadratic in `n`). -/
theorem sparse_R_dense_Rinv (n : ℕ) :
    upperBidiagF2 n * upperTriOnesF2 n = 1 ∧
      matrixNnz (upperBidiagF2 n) ≤ 2 * n ∧
      2 * matrixNnz (upperTriOnesF2 n) = n * (n + 1) := by
  refine ⟨upperBidiagF2_mul_upperTriOnesF2 n, ?_, ?_⟩
  · unfold matrixNnz
    calc ∑ i : Fin n, (rowSupport (upperBidiagF2 n) i).length
        ≤ ∑ _i : Fin n, 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcard : (rowSupport (upperBidiagF2 n) i).length =
              (Finset.univ.filter fun j : Fin n ↦ j.1 = i.1 ∨ j.1 = i.1 + 1).card := by
            have hnodup : (rowSupport (upperBidiagF2 n) i).Nodup :=
              (List.nodup_finRange n).filter _
            rw [← List.toFinset_card_of_nodup hnodup]
            congr 1
            ext j
            simp [rowSupport, upperBidiagF2]
          rw [hcard]
          by_cases hi1 : i.1 + 1 < n
          · have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 = i.1 ∨ j.1 = i.1 + 1) ⊆
                ({i, ⟨i.1 + 1, hi1⟩} : Finset (Fin n)) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rcases hj with hj | hj
              · rw [Fin.ext hj]
                exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext hj))
            calc (Finset.univ.filter fun j : Fin n ↦ j.1 = i.1 ∨ j.1 = i.1 + 1).card
                ≤ ({i, ⟨i.1 + 1, hi1⟩} : Finset (Fin n)).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
          · have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 = i.1 ∨ j.1 = i.1 + 1) ⊆
                ({i} : Finset (Fin n)) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rcases hj with hj | hj
              · exact Finset.mem_singleton.2 (Fin.ext hj)
              · omega
            calc (Finset.univ.filter fun j : Fin n ↦ j.1 = i.1 ∨ j.1 = i.1 + 1).card
                ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
              _ ≤ 2 := by simp
      _ = 2 * n := by simp [mul_comm]
  · unfold matrixNnz
    have hrow : ∀ i : Fin n, (rowSupport (upperTriOnesF2 n) i).length = n - i.1 := by
      intro i
      have hnodup : (rowSupport (upperTriOnesF2 n) i).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      have hset : (rowSupport (upperTriOnesF2 n) i).toFinset =
          Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1 := by
        ext j
        simp [rowSupport, upperTriOnesF2]
      rw [hset]
      have hbij : (Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1).card =
          (Finset.Ico i.1 n).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.2 ⟨hj, j.isLt⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    simp_rw [hrow]
    have hrev : (∑ i : Fin n, (n - i.1)) = ∑ k ∈ Finset.range n, (k + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev]
    clear hrow hrev
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

end Papers.arxiv_2505_16137

end
