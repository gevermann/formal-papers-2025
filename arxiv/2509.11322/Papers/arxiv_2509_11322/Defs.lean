module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Planar Arithmetic Circuits (`arXiv:2509.11322`)

This module formalizes the computational models and algebraic objects from Section 2
(`prelims.tex:6-69`) of C. Ramya and Pratik Shastri, *Lower bounds for planar Arithmetic Circuits*
(`arXiv:2509.11322`):

## Main definitions

* `Papers.«arxiv-2509.11322».GateLabel`, `Papers.«arxiv-2509.11322».ArithCircuit`:
  directed acyclic arithmetic circuits over a field `F` with variable and field-constant inputs,
  addition and multiplication gates, and field-scaled wires.
* `Papers.«arxiv-2509.11322».ArithCircuit.IsFormula`,
  `Papers.«arxiv-2509.11322».ArithCircuit.IsPlanar`,
  `Papers.«arxiv-2509.11322».ArithCircuit.IsReadOnce`,
  `Papers.«arxiv-2509.11322».ArithCircuit.IsBilinearCircuit`,
  `Papers.«arxiv-2509.11322».ArithCircuit.IsBilinearFormula`:
  structural restrictions on arithmetic circuits (formulas, planar circuits, read-once planar
  circuits, bilinear circuits, and bilinear formulas).
* Complexity measures: `circuitSize` ($C(f)$), `formulaSize` ($L(f)$), `planarCircuitSize`
  ($C_p(f)$), `readOncePlanarCircuitSize` ($C_p^r(f)$), `bilinearCircuitSize` ($C^b(f)$),
  `planarBilinearCircuitSize` ($C_p^b(f)$), `bilinearFormulaSize` ($L^b(f)$), and multi-output
  variants `multiPlanarCircuitSize`, `multiFormulaSize`, `multiReadOncePlanarCircuitSize`.
* `Papers.«arxiv-2509.11322».ABP`, `Papers.«arxiv-2509.11322».ABP.IsLayered`,
  `Papers.«arxiv-2509.11322».ABP.IsPlanar`, `abpSize` ($A(f)$), `planarAbpSize` ($A_p(f)$):
  algebraic branching programs and planar ABPs.
* `Papers.«arxiv-2509.11322».linearForm`, `Papers.«arxiv-2509.11322».IsLinearForm`,
  `Papers.«arxiv-2509.11322».bilinearForm`, `Papers.«arxiv-2509.11322».bilinearMatrix`,
  `Papers.«arxiv-2509.11322».xLinearPart`, `Papers.«arxiv-2509.11322».yLinearPart`,
  `Papers.«arxiv-2509.11322».bilinearPart`: linear forms, bilinear forms, and linear/bilinear
  homogeneous-component projections.
* `Papers.«arxiv-2509.11322».Superconcentrator`: directed acyclic $n$-superconcentrators.
-/

public section

namespace Papers.arxiv_2509_11322

open Finset MvPolynomial
open scoped BigOperators Matrix

/-! ### 1. Linear and Bilinear Forms, Component Projections, and Total Regularity -/

section LinearBilinear

variable {F : Type*} [CommRing F]

/-- The linear form `∑ j, v j * X j` in `MvPolynomial (Fin n) F` (`prelims.tex:37-40`). -/
@[expose]
noncomputable def linearForm {n : ℕ} (v : Fin n → F) : MvPolynomial (Fin n) F :=
  ∑ j : Fin n, C (v j) * X j

lemma linearForm_eq_sum {n : ℕ} (v : Fin n → F) :
    linearForm v = ∑ j : Fin n, C (v j) * X j := rfl

/-- A polynomial `f : MvPolynomial ι F` is a *linear form* if it is a homogeneous polynomial of
degree `1`, i.e., a finite `F`-linear combination of variables (`prelims.tex:37-40`). -/
@[expose]
def IsLinearForm {ι : Type*} (f : MvPolynomial ι F) : Prop :=
  MvPolynomial.IsHomogeneous f 1

/-- A polynomial in `MvPolynomial (Fin n ⊕ Fin n) F` is an `$x$-linear form` if it is a linear
combination of the left (`Sum.inl`) variables `x₁, ..., xₙ`. -/
def IsXLinearForm {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) : Prop :=
  ∃ a : Fin n → F, f = ∑ j : Fin n, C (a j) * X (Sum.inl j)

lemma isXLinearForm_iff {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    IsXLinearForm f ↔ ∃ a : Fin n → F, f = ∑ j : Fin n, C (a j) * X (Sum.inl j) := Iff.rfl

/-- A polynomial in `MvPolynomial (Fin n ⊕ Fin n) F` is a `$y$-linear form` if it is a linear
combination of the right (`Sum.inr`) variables `y₁, ..., yₙ`. -/
def IsYLinearForm {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) : Prop :=
  ∃ b : Fin n → F, f = ∑ i : Fin n, C (b i) * X (Sum.inr i)

lemma isYLinearForm_iff {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    IsYLinearForm f ↔ ∃ b : Fin n → F, f = ∑ i : Fin n, C (b i) * X (Sum.inr i) := Iff.rfl

/-- The bilinear form `yᵀ M x = ∑ i, ∑ j, M i j * y_i * x_j` associated to an `n × n` matrix
`M` (`prelims.tex:42-46`). Left variables `Sum.inl j` represent `x_j` and right variables
`Sum.inr i` represent `y_i`. -/
@[expose]
noncomputable def bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X (Sum.inr i) * X (Sum.inl j)

lemma bilinearForm_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    bilinearForm M = ∑ i : Fin n, ∑ j : Fin n, C (M i j) * X (Sum.inr i) * X (Sum.inl j) := rfl

/-- Extract the coefficient matrix of the bilinear (`y_i * x_j`) component of a polynomial
`f : MvPolynomial (Fin n ⊕ Fin n) F`. -/
@[expose]
noncomputable def bilinearMatrix {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => f.coeff (Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl j) 1)

/-- The `x`-linear component `f_x` of a polynomial `f ∈ F[x, y]` (`planar-circuit.tex:21`). -/
@[expose]
noncomputable def xLinearPart {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ j : Fin n, C (f.coeff (Finsupp.single (Sum.inl j) 1)) * X (Sum.inl j)

lemma xLinearPart_eq_sum {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    xLinearPart f = ∑ j : Fin n, C (f.coeff (Finsupp.single (Sum.inl j) 1)) * X (Sum.inl j) := rfl

/-- The `y`-linear component `f_y` of a polynomial `f ∈ F[x, y]` (`planar-circuit.tex:21`). -/
@[expose]
noncomputable def yLinearPart {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ i : Fin n, C (f.coeff (Finsupp.single (Sum.inr i) 1)) * X (Sum.inr i)

lemma yLinearPart_eq_sum {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    yLinearPart f = ∑ i : Fin n, C (f.coeff (Finsupp.single (Sum.inr i) 1)) * X (Sum.inr i) := rfl

/-- The bilinear component `f_{xy}` of a polynomial `f ∈ F[x, y]` (`planar-circuit.tex:21`). -/
@[expose]
noncomputable def bilinearPart {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  bilinearForm (bilinearMatrix f)

/-- A polynomial in `F[x, y]` is a bilinear form if it equals `bilinearForm M` for some matrix
`M`. -/
def IsBilinearForm {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) F, f = bilinearForm M

lemma isBilinearForm_iff {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    IsBilinearForm f ↔ ∃ M : Matrix (Fin n) (Fin n) F, f = bilinearForm M := Iff.rfl

/-- The linear transformation `M x` as an `n`-tuple of linear forms in `F[x₁, ..., xₙ]`. -/
@[expose]
noncomputable def linearTransform {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    Fin n → MvPolynomial (Fin n) F :=
  fun i => linearForm (M i)

lemma linearTransform_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    linearTransform M i = linearForm (M i) := rfl

/-- Re-export of canonical `Matrix.IsTotallyRegular` (`prelims.tex:60-64`). -/
abbrev IsTotallyRegular {m n : Type*} (M : Matrix m n F) : Prop :=
  Matrix.IsTotallyRegular M

lemma coeff_linearForm {n : ℕ} (v : Fin n → F) (j : Fin n) :
    (linearForm v).coeff (Finsupp.single j 1) = v j := by
  classical
  simp only [linearForm, coeff_sum, coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := by
      intro h
      have := congrArg (fun d : Fin n →₀ ℕ => d k) h
      simp [hkj] at this
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma pderiv_linearForm {n : ℕ} (v : Fin n → F) (j : Fin n) :
    pderiv j (linearForm v) = C (v j) := by
  classical
  simp only [linearForm, map_sum, pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma coeff_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (bilinearForm M).coeff (Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl j) 1) =
      M i j := by
  classical
  simp only [bilinearForm, coeff_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [mul_assoc, coeff_C_mul, show X (Sum.inr i) * X (Sum.inl j) =
        monomial (Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl j) 1) (1 : F) by
        simp [X], coeff_monomial, ite_eq_left rfl, mul_one]
    · intro k _ hkj
      rw [mul_assoc, coeff_C_mul, show X (Sum.inr i) * X (Sum.inl k) =
        monomial (Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl k) 1) (1 : F) by
        simp [X], coeff_monomial, ite_eq_right, mul_zero]
      intro h
      have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl k)) h
      simp [hkj] at this
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro r _ hri
    apply Finset.sum_eq_zero
    intro k _
    rw [mul_assoc, coeff_C_mul, show X (Sum.inr r) * X (Sum.inl k) =
      monomial (Finsupp.single (Sum.inr r) 1 + Finsupp.single (Sum.inl k) 1) (1 : F) by
      simp [X], coeff_monomial, ite_eq_right, mul_zero]
    intro h
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr r)) h
    simp [hri] at this
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
lemma bilinearMatrix_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    bilinearMatrix (bilinearForm M) = M := by
  ext i j
  exact coeff_bilinearForm M i j

@[simp]
lemma bilinearPart_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    bilinearPart (bilinearForm M) = bilinearForm M := by
  simp [bilinearPart]

lemma bilinearForm_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) F) :
    bilinearForm (M + N) = bilinearForm M + bilinearForm N := by
  simp only [bilinearForm, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma bilinearForm_smul {n : ℕ} (c : F) (M : Matrix (Fin n) (Fin n) F) :
    bilinearForm (c • M) = C c * bilinearForm M := by
  simp only [bilinearForm, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma bilinearForm_zero {n : ℕ} : bilinearForm (0 : Matrix (Fin n) (Fin n) F) = 0 := by
  simp [bilinearForm]

lemma bilinearForm_injective {n : ℕ} :
    Function.Injective (bilinearForm (F := F) (n := n)) := by
  intro M N h
  have := congrArg bilinearMatrix h
  simpa using this

lemma bilinearMatrix_add {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    bilinearMatrix (f + g) = bilinearMatrix f + bilinearMatrix g := by
  ext i j
  simp [bilinearMatrix]

lemma bilinearMatrix_C_mul {n : ℕ} (c : F) (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    bilinearMatrix (C c * f) = c • bilinearMatrix f := by
  ext i j
  simp [bilinearMatrix]

lemma bilinearMatrix_zero {n : ℕ} :
    bilinearMatrix (0 : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext i j
  simp [bilinearMatrix]

lemma bilinearMatrix_C {n : ℕ} (c : F) :
    bilinearMatrix (C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext i j
  simp only [bilinearMatrix, Matrix.of_apply, Matrix.zero_apply, coeff_C]
  split_ifs with h
  · exfalso
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    simp at this
  · rfl

lemma bilinearMatrix_X {n : ℕ} (z : Fin n ⊕ Fin n) :
    bilinearMatrix (X z : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  ext i j
  simp only [bilinearMatrix, Matrix.of_apply, Matrix.zero_apply, coeff_X]
  split_ifs with h
  · exfalso
    have h1 := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    have h2 := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
    rcases z with k | k
    · simp at h1
    · simp at h2
  · rfl

lemma bilinearPart_add {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    bilinearPart (f + g) = bilinearPart f + bilinearPart g := by
  simp [bilinearPart, bilinearMatrix_add, bilinearForm_add]

lemma bilinearPart_C_mul {n : ℕ} (c : F) (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    bilinearPart (C c * f) = C c * bilinearPart f := by
  simp [bilinearPart, bilinearMatrix_C_mul, bilinearForm_smul]

lemma bilinearPart_zero {n : ℕ} :
    bilinearPart (0 : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  simp [bilinearPart, bilinearMatrix_zero, bilinearForm_zero]

lemma bilinearPart_C {n : ℕ} (c : F) :
    bilinearPart (C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  simp [bilinearPart, bilinearMatrix_C, bilinearForm_zero]

lemma bilinearPart_X {n : ℕ} (z : Fin n ⊕ Fin n) :
    bilinearPart (X z : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  simp [bilinearPart, bilinearMatrix_X, bilinearForm_zero]

lemma xLinearPart_isXLinearForm {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    IsXLinearForm (xLinearPart f) :=
  ⟨fun j => f.coeff (Finsupp.single (Sum.inl j) 1), rfl⟩

lemma yLinearPart_isYLinearForm {n : ℕ} (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    IsYLinearForm (yLinearPart f) :=
  ⟨fun i => f.coeff (Finsupp.single (Sum.inr i) 1), rfl⟩

lemma xLinearPart_zero {n : ℕ} :
    xLinearPart (0 : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  simp [xLinearPart]

lemma yLinearPart_zero {n : ℕ} :
    yLinearPart (0 : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  simp [yLinearPart]

lemma xLinearPart_add {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    xLinearPart (f + g) = xLinearPart f + xLinearPart g := by
  simp [xLinearPart, add_mul, Finset.sum_add_distrib]

lemma yLinearPart_add {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    yLinearPart (f + g) = yLinearPart f + yLinearPart g := by
  simp [yLinearPart, add_mul, Finset.sum_add_distrib]

lemma xLinearPart_C_mul {n : ℕ} (c : F) (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    xLinearPart (C c * f) = C c * xLinearPart f := by
  simp only [xLinearPart, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma yLinearPart_C_mul {n : ℕ} (c : F) (f : MvPolynomial (Fin n ⊕ Fin n) F) :
    yLinearPart (C c * f) = C c * yLinearPart f := by
  simp only [yLinearPart, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma xLinearPart_C {n : ℕ} (c : F) :
    xLinearPart (C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, map_zero, zero_mul]

lemma yLinearPart_C {n : ℕ} (c : F) :
    yLinearPart (C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, map_zero, zero_mul]

lemma xLinearPart_X_inl {n : ℕ} (j : Fin n) :
    xLinearPart (X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) F) = X (Sum.inl j) := by
  classical
  simp only [xLinearPart, coeff_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : Finsupp.single (Sum.inl j : Fin n ⊕ Fin n) 1 ≠ Finsupp.single (Sum.inl k) 1 := by
      intro h
      have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
      simp [Ne.symm hkj] at this
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma xLinearPart_X_inr {n : ℕ} (i : Fin n) :
    xLinearPart (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_X, ite_eq_right, map_zero, zero_mul]
  intro h
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
  simp at this

lemma yLinearPart_X_inr {n : ℕ} (i : Fin n) :
    yLinearPart (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) = X (Sum.inr i) := by
  classical
  simp only [yLinearPart, coeff_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) 1 ≠ Finsupp.single (Sum.inr k) 1 := by
      intro h
      have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
      simp [Ne.symm hki] at this
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma yLinearPart_X_inl {n : ℕ} (j : Fin n) :
    yLinearPart (X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_X, ite_eq_right, map_zero, zero_mul]
  intro h
  have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
  simp at this

lemma xLinearPart_eq_self {n : ℕ} {f : MvPolynomial (Fin n ⊕ Fin n) F} (hf : IsXLinearForm f) :
    xLinearPart f = f := by
  rcases hf with ⟨a, rfl⟩
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp [xLinearPart_zero]
  | cons j s hj ih =>
    simp only [Finset.sum_cons, xLinearPart_add, xLinearPart_C_mul, xLinearPart_X_inl, ih]

lemma yLinearPart_eq_self {n : ℕ} {f : MvPolynomial (Fin n ⊕ Fin n) F} (hf : IsYLinearForm f) :
    yLinearPart f = f := by
  rcases hf with ⟨b, rfl⟩
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp [yLinearPart_zero]
  | cons i s hi ih =>
    simp only [Finset.sum_cons, yLinearPart_add, yLinearPart_C_mul, yLinearPart_X_inr, ih]

lemma xLinearPart_sum {ι' : Type*} {n : ℕ} (s : Finset ι')
    (g : ι' → MvPolynomial (Fin n ⊕ Fin n) F) :
    xLinearPart (∑ k ∈ s, g k) = ∑ k ∈ s, xLinearPart (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xLinearPart_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, xLinearPart_add, ih]

lemma yLinearPart_sum {ι' : Type*} {n : ℕ} (s : Finset ι')
    (g : ι' → MvPolynomial (Fin n ⊕ Fin n) F) :
    yLinearPart (∑ k ∈ s, g k) = ∑ k ∈ s, yLinearPart (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [yLinearPart_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, yLinearPart_add, ih]

lemma bilinearPart_sum {ι' : Type*} {n : ℕ} (s : Finset ι')
    (g : ι' → MvPolynomial (Fin n ⊕ Fin n) F) :
    bilinearPart (∑ k ∈ s, g k) = ∑ k ∈ s, bilinearPart (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinearPart_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, bilinearPart_add, ih]

lemma xLinearPart_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    xLinearPart (bilinearForm M) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k _
  have hc : (bilinearForm M).coeff (Finsupp.single (Sum.inl k) 1) = 0 := by
    simp only [bilinearForm, coeff_sum]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [mul_assoc, coeff_C_mul, show X (Sum.inr i) * X (Sum.inl j) =
      monomial (Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl j) 1) (1 : F) by
      simp [X], coeff_monomial, ite_eq_right, mul_zero]
    intro h
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    simp at this
  rw [hc, map_zero, zero_mul]

lemma yLinearPart_bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    yLinearPart (bilinearForm M) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k _
  have hc : (bilinearForm M).coeff (Finsupp.single (Sum.inr k) 1) = 0 := by
    simp only [bilinearForm, coeff_sum]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [mul_assoc, coeff_C_mul, show X (Sum.inr i) * X (Sum.inl j) =
      monomial (Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl j) 1) (1 : F) by
      simp [X], coeff_monomial, ite_eq_right, mul_zero]
    intro h
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
    simp at this
  rw [hc, map_zero, zero_mul]

/-- The product of an `x`-linear form and a `y`-linear form is the bilinear form of the rank-`≤ 1`
outer-product matrix `fun i j => b i * a j`. -/
lemma mul_xLinear_yLinear_eq_bilinearForm {n : ℕ} (a b : Fin n → F) :
    (∑ j : Fin n, C (a j) * X (Sum.inl j)) * (∑ i : Fin n, C (b i) * X (Sum.inr i)) =
      bilinearForm (Matrix.of fun i j => b i * a j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [bilinearForm, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul]
  ring

/-- Product rule for the `x`-linear component (`planar-circuit.tex:35`). -/
lemma xLinearPart_mul {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    xLinearPart (f * g) =
      C (g.coeff 0) * xLinearPart f + C (f.coeff 0) * xLinearPart g := by
  classical
  simp only [xLinearPart, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul]
  have hanti : Finset.antidiagonal (Finsupp.single (Sum.inl j : Fin n ⊕ Fin n) 1) =
      {(0, Finsupp.single (Sum.inl j) 1), (Finsupp.single (Sum.inl j) 1, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      have hsum : u (Sum.inl j) + v (Sum.inl j) = 1 := by
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) huv
        simpa using this
      have hzero : ∀ z ≠ Sum.inl j, u z = 0 ∧ v z = 0 := by
        intro z hz
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d z) huv
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hz)] at this
        exact Nat.add_eq_zero_iff.mp this
      rcases (by omega : (u (Sum.inl j) = 0 ∧ v (Sum.inl j) = 1) ∨
          (u (Sum.inl j) = 1 ∧ v (Sum.inl j) = 0)) with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · left
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases hz : z = Sum.inl j
          · subst hz; simpa using hu0
          · simp [(hzero z hz).1]
        · by_cases hz : z = Sum.inl j
          · subst hz; simpa using hv1
          · simp [(hzero z hz).2, Ne.symm hz]
      · right
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases hz : z = Sum.inl j
          · subst hz; simpa using hu1
          · simp [(hzero z hz).1, Ne.symm hz]
        · by_cases hz : z = Sum.inl j
          · subst hz; simpa using hv0
          · simp [(hzero z hz).2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hanti, Finset.sum_pair]
  · simp only [map_add, map_mul]
    ring
  · intro h
    have := congrArg Prod.fst h
    exact Finsupp.single_ne_zero.mpr one_ne_zero this.symm

/-- Product rule for the `y`-linear component (`planar-circuit.tex:36`). -/
lemma yLinearPart_mul {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    yLinearPart (f * g) =
      C (g.coeff 0) * yLinearPart f + C (f.coeff 0) * yLinearPart g := by
  classical
  simp only [yLinearPart, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul]
  have hanti : Finset.antidiagonal (Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) 1) =
      {(0, Finsupp.single (Sum.inr i) 1), (Finsupp.single (Sum.inr i) 1, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      have hsum : u (Sum.inr i) + v (Sum.inr i) = 1 := by
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) huv
        simpa using this
      have hzero : ∀ z ≠ Sum.inr i, u z = 0 ∧ v z = 0 := by
        intro z hz
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d z) huv
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hz)] at this
        exact Nat.add_eq_zero_iff.mp this
      rcases (by omega : (u (Sum.inr i) = 0 ∧ v (Sum.inr i) = 1) ∨
          (u (Sum.inr i) = 1 ∧ v (Sum.inr i) = 0)) with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · left
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases hz : z = Sum.inr i
          · subst hz; simpa using hu0
          · simp [(hzero z hz).1]
        · by_cases hz : z = Sum.inr i
          · subst hz; simpa using hv1
          · simp [(hzero z hz).2, Ne.symm hz]
      · right
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases hz : z = Sum.inr i
          · subst hz; simpa using hu1
          · simp [(hzero z hz).1, Ne.symm hz]
        · by_cases hz : z = Sum.inr i
          · subst hz; simpa using hv0
          · simp [(hzero z hz).2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hanti, Finset.sum_pair]
  · simp only [map_add, map_mul]
    ring
  · intro h
    have := congrArg Prod.fst h
    exact Finsupp.single_ne_zero.mpr one_ne_zero this.symm

/-- Product rule for the bilinear component (`planar-circuit.tex:37`). -/
lemma bilinearPart_mul {n : ℕ} (f g : MvPolynomial (Fin n ⊕ Fin n) F) :
    bilinearPart (f * g) =
      C (g.coeff 0) * bilinearPart f + C (f.coeff 0) * bilinearPart g +
        xLinearPart f * yLinearPart g + xLinearPart g * yLinearPart f := by
  classical
  have hxy1 : xLinearPart f * yLinearPart g =
      bilinearForm (Matrix.of fun i j =>
        g.coeff (Finsupp.single (Sum.inr i) 1) * f.coeff (Finsupp.single (Sum.inl j) 1)) :=
    mul_xLinear_yLinear_eq_bilinearForm _ _
  have hxy2 : xLinearPart g * yLinearPart f =
      bilinearForm (Matrix.of fun i j =>
        f.coeff (Finsupp.single (Sum.inr i) 1) * g.coeff (Finsupp.single (Sum.inl j) 1)) :=
    mul_xLinear_yLinear_eq_bilinearForm _ _
  rw [hxy1, hxy2, bilinearPart, bilinearPart, bilinearPart,
    ← bilinearForm_smul, ← bilinearForm_smul, ← bilinearForm_add,
    ← bilinearForm_add, ← bilinearForm_add]
  congr 1
  ext i j
  simp only [bilinearMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_mul]
  let ei : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.single (Sum.inr i) 1
  let ej : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.single (Sum.inl j) 1
  have hanti : Finset.antidiagonal (ei + ej) =
      {(0, ei + ej), (ei, ej), (ej, ei), (ei + ej, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      have hi : u (Sum.inr i) + v (Sum.inr i) = 1 := by
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) huv
        simpa [ei, ej] using this
      have hj : u (Sum.inl j) + v (Sum.inl j) = 1 := by
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) huv
        simpa [ei, ej] using this
      have hzero : ∀ z, z ≠ Sum.inr i → z ≠ Sum.inl j → u z = 0 ∧ v z = 0 := by
        intro z hzi hzj
        have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d z) huv
        simp only [ei, ej, Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right (Ne.symm hzi), ite_eq_right (Ne.symm hzj), add_zero] at this
        exact Nat.add_eq_zero_iff.mp this
      rcases (by omega : (u (Sum.inr i) = 0 ∧ v (Sum.inr i) = 1) ∨
          (u (Sum.inr i) = 1 ∧ v (Sum.inr i) = 0)) with ⟨hui, hvi⟩ | ⟨hui, hvi⟩ <;>
      rcases (by omega : (u (Sum.inl j) = 0 ∧ v (Sum.inl j) = 1) ∨
          (u (Sum.inl j) = 1 ∧ v (Sum.inl j) = 0)) with ⟨huj, hvj⟩ | ⟨huj, hvj⟩
      · left
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa using hui
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa using huj
            · simp [(hzero z h1 h2).1]
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa [ei, ej] using hvi
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa [ei, ej] using hvj
            · simp [ei, ej, (hzero z h1 h2).2, Ne.symm h1, Ne.symm h2]
      · right; right; left
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa [ej] using hui
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa [ej] using huj
            · simp [ej, (hzero z h1 h2).1, Ne.symm h2]
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa [ei] using hvi
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa [ei] using hvj
            · simp [ei, (hzero z h1 h2).2, Ne.symm h1]
      · right; left
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa [ei] using hui
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa [ei] using huj
            · simp [ei, (hzero z h1 h2).1, Ne.symm h1]
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa [ej] using hvi
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa [ej] using hvj
            · simp [ej, (hzero z h1 h2).2, Ne.symm h2]
      · right; right; right
        refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa [ei, ej] using hui
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa [ei, ej] using huj
            · simp [ei, ej, (hzero z h1 h2).1, Ne.symm h1, Ne.symm h2]
        · by_cases h1 : z = Sum.inr i
          · subst h1; simpa using hvi
          · by_cases h2 : z = Sum.inl j
            · subst h2; simpa using hvj
            · simp [(hzero z h1 h2).2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · rfl
      · exact add_comm ej ei
      · simp
  have h0_ei : (0 : (Fin n ⊕ Fin n) →₀ ℕ) ≠ ei := fun h =>
    Finsupp.single_ne_zero.mpr one_ne_zero h.symm
  have h0_ej : (0 : (Fin n ⊕ Fin n) →₀ ℕ) ≠ ej := fun h =>
    Finsupp.single_ne_zero.mpr one_ne_zero h.symm
  have h0_eij : (0 : (Fin n ⊕ Fin n) →₀ ℕ) ≠ ei + ej := fun h => by
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    simp [ei, ej] at this
  have hei_ej : ei ≠ ej := fun h => by
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    simp [ei, ej] at this
  have hei_eij : ei ≠ ei + ej := fun h => by
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl j)) h
    simp [ei, ej] at this
  have hej_eij : ej ≠ ei + ej := fun h => by
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) h
    simp [ei, ej] at this
  change ∑ x ∈ Finset.antidiagonal (ei + ej), f.coeff x.1 * g.coeff x.2 = _
  rw [hanti]
  rw [Finset.sum_insert (by simp [h0_ei, h0_ej, h0_eij]),
    Finset.sum_insert (by simp [hei_ej, hei_eij]),
    Finset.sum_insert (by simp [hej_eij]),
    Finset.sum_singleton]
  dsimp only [ei, ej]
  ring

end LinearBilinear

/-! ### 1b. Canonical Planar Graph Carrier (via `Cslib.Complexity.Graph`) -/

/-- Canonical listed-graph representation of a finite `SimpleGraph (Fin n)` with vertex list
`List.range n` and one edge `(u, v)` for each undirected edge with `u < v`. -/
noncomputable def toListedGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Cslib.Complexity.Graph := by
  classical
  exact ⟨List.range n,
    (List.finRange n).flatMap fun u =>
      ((List.finRange n).filter fun v => u < v ∧ G.Adj u v).map fun v => (u.val, v.val)⟩

lemma mem_toListedGraph_vertices {n : ℕ} (G : SimpleGraph (Fin n)) (v : ℕ) :
    v ∈ (toListedGraph G).vertices ↔ v < n := by
  simp [toListedGraph]

lemma toListedGraph_vertices {n : ℕ} (G : SimpleGraph (Fin n)) :
    (toListedGraph G).vertices = List.range n := by
  classical
  rfl

lemma toListedGraph_edges_nodup {n : ℕ} (G : SimpleGraph (Fin n)) :
    (toListedGraph G).edges.Nodup := by
  classical
  unfold toListedGraph
  dsimp only
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · refine ((List.nodup_finRange n).filter _).map ?_
    intro a b hab
    exact Fin.ext (Prod.mk.inj hab).2
  · refine (List.nodup_finRange n).imp_of_mem ?_
    intro u v _ _ huv p hp1 hp2
    rw [List.mem_map] at hp1 hp2
    obtain ⟨a, _, rfl⟩ := hp1
    obtain ⟨b, _, hb⟩ := hp2
    exact huv (Fin.ext (Prod.mk.inj hb).1.symm)

lemma mem_toListedGraph_edges {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ × ℕ) :
    p ∈ (toListedGraph G).edges ↔
      ∃ (hu : p.1 < n) (hv : p.2 < n), p.1 < p.2 ∧ G.Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩ := by
  classical
  rcases p with ⟨a, b⟩
  simp only [toListedGraph, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, ⟨huv, hadj⟩, rfl, rfl⟩
    exact ⟨u.isLt, v.isLt, huv, hadj⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨hab, hadj⟩, rfl, rfl⟩

lemma toListedGraph_endpoints_declared {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ v ∈ (toListedGraph G).incidenceVertices, v ∈ (toListedGraph G).vertices := by
  intro v hv
  obtain ⟨e, he, hve⟩ := List.mem_flatMap.mp hv
  obtain ⟨hu, hv', _, _⟩ := (mem_toListedGraph_edges G e).mp he
  rw [mem_toListedGraph_vertices]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
  rcases hve with rfl | rfl <;> assumption

lemma toListedGraph_toSimpleGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : ℕ} :
    (toListedGraph G).toSimpleGraph.Adj u v ↔
      ∃ (hu : u < n) (hv : v < n), G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [mem_toListedGraph_edges]
  constructor
  · rintro ⟨_, ⟨hu, hv, _, hadj⟩ | ⟨hv, hu, _, hadj⟩⟩
    · exact ⟨hu, hv, hadj⟩
    · exact ⟨hu, hv, hadj.symm⟩
  · rintro ⟨hu, hv, hadj⟩
    have hne : u ≠ v := fun h =>
      G.ne_of_adj hadj (Fin.ext h)
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hu, hv, hlt, hadj⟩
    · exact Or.inr ⟨hv, hu, hgt, hadj.symm⟩

/-- A finite simple graph `G` on `Fin n` is *planar* if its canonical listed graph admits a
genuine non-intersecting polygonal planar embedding in `ℂ`
(`Cslib.Complexity.Graph.PolygonalDrawing`). -/
def IsPlanarGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ D : Cslib.Complexity.Graph.PolygonalDrawing (toListedGraph G), D.IsEmbedding

/-- Equivalence between geometric polygonal planar embedding and componentwise genus-zero rotation
systems (`exists_numericalGenusZero_iff_exists_polygonalDrawing`). -/
lemma isPlanarGraph_iff_exists_rotationSystem {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsPlanarGraph G ↔
      ∃ r : Cslib.Complexity.Graph.RotationSystem (toListedGraph G), r.NumericalGenusZero :=
  (Cslib.Complexity.Graph.RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing
    (toListedGraph_endpoints_declared G)).symm

/-! ### 2. Arithmetic Circuits, Formulas, and Planar Circuits -/

section ArithmeticCircuits

/-- Gate labels of an arithmetic circuit over `F` in variables `ι` (`prelims.tex:6-8`). -/
inductive GateLabel (F ι : Type*) : Type _
  | var (x : ι)
  | const (c : F)
  | add
  | mul
  deriving DecidableEq

/-- Computable test for whether a gate is a multiplication gate. -/
@[expose]
def GateLabel.isMul {F ι : Type*} : GateLabel F ι → Bool
  | .mul => true
  | _ => false

lemma GateLabel.isMul_eq_true_iff {F ι : Type*} (g : GateLabel F ι) :
    g.isMul = true ↔ g = .mul := by
  cases g <;> simp [GateLabel.isMul]

/-- An arithmetic circuit over `F` in variables `ι` (`prelims.tex:6-8`, `intro.tex:54`): a finite
directed acyclic graph on `Fin size` (topologically ordered so every wire `(u, v)` satisfies
`u < v`) with input gates labelled by `ι ∪ F`, internal gates labelled by `+` or `×`, and
field-valued wire weights scaling each incoming wire. -/
@[ext]
structure ArithCircuit (F ι : Type*) where
  /-- Number of gates (vertices) in the circuit. -/
  size : ℕ
  /-- Label of each gate. -/
  gate : Fin size → GateLabel F ι
  /-- Incoming neighbors of each gate. -/
  inEdges : Fin size → Finset (Fin size)
  /-- Wire weight scaling the edge from `u` to `v`. -/
  wireWeight : Fin size → Fin size → F
  /-- Acyclicity in topological order: every incoming edge comes from a strictly smaller index. -/
  acyclic : ∀ v u, u ∈ inEdges v → u < v
  /-- Input gates have in-degree zero. -/
  input_inEdges_empty : ∀ v, (∃ x, gate v = .var x) ∨ (∃ c, gate v = .const c) → inEdges v = ∅

variable {F ι : Type*}

namespace ArithCircuit

/-- Outgoing neighbors of gate `u` in `Φ`. -/
def outEdges (Φ : ArithCircuit F ι) (u : Fin Φ.size) : Finset (Fin Φ.size) :=
  Finset.univ.filter fun v => u ∈ Φ.inEdges v

/-- The underlying directed graph of `Φ`. -/
@[expose]
def toDigraph (Φ : ArithCircuit F ι) : Digraph (Fin Φ.size) where
  Adj u v := u ∈ Φ.inEdges v

/-- The underlying undirected simple graph of `Φ` (`prelims.tex:10-26`). -/
def underlyingGraph (Φ : ArithCircuit F ι) : SimpleGraph (Fin Φ.size) where
  Adj u v := u ∈ Φ.inEdges v ∨ v ∈ Φ.inEdges u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with h | h <;> exact lt_irrefl v (Φ.acyclic v v h)⟩

lemma mem_outEdges_iff (Φ : ArithCircuit F ι) {u v : Fin Φ.size} :
    v ∈ Φ.outEdges u ↔ u ∈ Φ.inEdges v := by
  simp [outEdges]

lemma underlyingGraph_adj_iff (Φ : ArithCircuit F ι) {u v : Fin Φ.size} :
    Φ.underlyingGraph.Adj u v ↔ u ∈ Φ.inEdges v ∨ v ∈ Φ.inEdges u := Iff.rfl

/-- Every directed wire corresponds bijectively to an undirected edge of `underlyingGraph`. -/
lemma card_edgeFinset_underlyingGraph (Φ : ArithCircuit F ι) [DecidableRel Φ.underlyingGraph.Adj] :
    Φ.underlyingGraph.edgeFinset.card = ∑ v : Fin Φ.size, (Φ.inEdges v).card := by
  let W : Finset (Σ _ : Fin Φ.size, Fin Φ.size) :=
    Finset.univ.sigma Φ.inEdges
  have hcardW : W.card = ∑ v : Fin Φ.size, (Φ.inEdges v).card := Finset.card_sigma _ _
  rw [← hcardW]
  symm
  refine Finset.card_bij (fun (p : Σ _ : Fin Φ.size, Fin Φ.size) _ => s(p.2, p.1))
    (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun e he => ?_)
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl (Finset.mem_sigma.mp hp).2
  · have h1 := Φ.acyclic p₁.1 p₁.2 (Finset.mem_sigma.mp hp₁).2
    have h2 := Φ.acyclic p₂.1 p₂.2 (Finset.mem_sigma.mp hp₂).2
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · cases p₁; cases p₂; dsimp at ha hb; subst ha; subst hb; rfl
    · exfalso; rw [ha, hb] at h1; exact lt_asymm h1 h2
  · induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with hab | hba
      · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
      · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hba⟩, Sym2.eq_swap⟩

/-- Polynomial computed at gate `v` of `Φ` (`prelims.tex:7`). -/
noncomputable def gatePoly [CommSemiring F] (Φ : ArithCircuit F ι) (v : Fin Φ.size) :
    MvPolynomial ι F :=
  match Φ.gate v with
  | .var x => X x
  | .const c => C c
  | .add =>
      ∑ u ∈ (Φ.inEdges v).attach,
        C (Φ.wireWeight u.1 v) * Φ.gatePoly u.1
  | .mul =>
      ∏ u ∈ (Φ.inEdges v).attach,
        (C (Φ.wireWeight u.1 v) * Φ.gatePoly u.1)
termination_by v.1
decreasing_by all_goals exact Fin.lt_def.mp (Φ.acyclic v u.1 u.2)

lemma gatePoly_var [CommSemiring F] (Φ : ArithCircuit F ι) {v : Fin Φ.size} {x : ι}
    (hv : Φ.gate v = .var x) : Φ.gatePoly v = X x := by
  rw [gatePoly, hv]

lemma gatePoly_const [CommSemiring F] (Φ : ArithCircuit F ι) {v : Fin Φ.size} {c : F}
    (hv : Φ.gate v = .const c) : Φ.gatePoly v = C c := by
  rw [gatePoly, hv]

lemma gatePoly_add [CommSemiring F] (Φ : ArithCircuit F ι) {v : Fin Φ.size}
    (hv : Φ.gate v = .add) :
    Φ.gatePoly v = ∑ u ∈ Φ.inEdges v, C (Φ.wireWeight u v) * Φ.gatePoly u := by
  rw [gatePoly, hv]
  simpa using (Finset.sum_attach (Φ.inEdges v) fun u => C (Φ.wireWeight u v) * Φ.gatePoly u)

lemma gatePoly_mul [CommSemiring F] (Φ : ArithCircuit F ι) {v : Fin Φ.size}
    (hv : Φ.gate v = .mul) :
    Φ.gatePoly v = ∏ u ∈ Φ.inEdges v, (C (Φ.wireWeight u v) * Φ.gatePoly u) := by
  rw [gatePoly, hv]
  simpa using (Finset.prod_attach (Φ.inEdges v) fun u => C (Φ.wireWeight u v) * Φ.gatePoly u)

/-- Every gate has fan-in at most `2`. -/
def IsFanInTwo (Φ : ArithCircuit F ι) : Prop :=
  ∀ v : Fin Φ.size, (Φ.inEdges v).card ≤ 2

lemma isFanInTwo_iff (Φ : ArithCircuit F ι) :
    Φ.IsFanInTwo ↔ ∀ v : Fin Φ.size, (Φ.inEdges v).card ≤ 2 :=
  Iff.rfl

/-- Every internal (`+` or `×`) gate has in-degree at most `2` and every gate has fan-out at most
`2` (`prelims.tex:76`). -/
def IsFanInOutTwo (Φ : ArithCircuit F ι) : Prop :=
  (∀ v : Fin Φ.size, (Φ.inEdges v).card ≤ 2) ∧ (∀ u : Fin Φ.size, (Φ.outEdges u).card ≤ 2)

lemma isFanInOutTwo_iff (Φ : ArithCircuit F ι) :
    Φ.IsFanInOutTwo ↔
      (∀ v : Fin Φ.size, (Φ.inEdges v).card ≤ 2) ∧ (∀ u : Fin Φ.size, (Φ.outEdges u).card ≤ 2) :=
  Iff.rfl

/-- An arithmetic circuit is a *formula* if its underlying undirected graph is acyclic (a forest)
(`prelims.tex:10-12`). -/
def IsFormula (Φ : ArithCircuit F ι) : Prop :=
  Φ.underlyingGraph.IsAcyclic

lemma isFormula_iff (Φ : ArithCircuit F ι) :
    Φ.IsFormula ↔ Φ.underlyingGraph.IsAcyclic :=
  Iff.rfl

/-- An arithmetic circuit is *planar* if its underlying undirected graph is planar
(`prelims.tex:15-20`). -/
def IsPlanar (Φ : ArithCircuit F ι) : Prop :=
  IsPlanarGraph Φ.underlyingGraph

lemma isPlanar_iff (Φ : ArithCircuit F ι) :
    Φ.IsPlanar ↔ IsPlanarGraph Φ.underlyingGraph :=
  Iff.rfl

/-- A circuit is *read-once* if each variable labels at most one input gate
(`prelims.tex:22-26`). -/
def IsReadOnce (Φ : ArithCircuit F ι) : Prop :=
  ∀ x : ι, ∀ u v : Fin Φ.size, Φ.gate u = .var x → Φ.gate v = .var x → u = v

lemma isReadOnce_iff (Φ : ArithCircuit F ι) :
    Φ.IsReadOnce ↔ ∀ x : ι, ∀ u v : Fin Φ.size, Φ.gate u = .var x → Φ.gate v = .var x → u = v :=
  Iff.rfl

/-- A *read-once planar circuit* is both planar and read-once (`prelims.tex:22-26`). -/
def IsReadOncePlanar (Φ : ArithCircuit F ι) : Prop :=
  Φ.IsPlanar ∧ Φ.IsReadOnce

lemma isReadOncePlanar_iff (Φ : ArithCircuit F ι) :
    Φ.IsReadOncePlanar ↔ Φ.IsPlanar ∧ Φ.IsReadOnce :=
  Iff.rfl

/-- A *bilinear circuit* on `x₁, ..., xₙ` (`Sum.inl`) and `y₁, ..., yₙ` (`Sum.inr`) is a circuit
in which every multiplication gate has exactly two inputs, one computing an `x`-linear form and
the other computing a `y`-linear form (`prelims.tex:49-52`). -/
def IsBilinearCircuit [CommRing F] {n : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n)) : Prop :=
  ∀ v : Fin Φ.size, Φ.gate v = .mul →
    ∃ u w : Fin Φ.size, u ≠ w ∧ Φ.inEdges v = {u, w} ∧
      IsXLinearForm (Φ.gatePoly u) ∧ IsYLinearForm (Φ.gatePoly w)

lemma isBilinearCircuit_iff [CommRing F] {n : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n)) :
    Φ.IsBilinearCircuit ↔
      ∀ v : Fin Φ.size, Φ.gate v = .mul →
        ∃ u w : Fin Φ.size, u ≠ w ∧ Φ.inEdges v = {u, w} ∧
          IsXLinearForm (Φ.gatePoly u) ∧ IsYLinearForm (Φ.gatePoly w) :=
  Iff.rfl

/-- A *bilinear formula* is both a formula and a bilinear circuit (`prelims.tex:54-58`). -/
def IsBilinearFormula [CommRing F] {n : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n)) : Prop :=
  Φ.IsFormula ∧ Φ.IsBilinearCircuit

lemma isBilinearFormula_iff [CommRing F] {n : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n)) :
    Φ.IsBilinearFormula ↔ Φ.IsFormula ∧ Φ.IsBilinearCircuit :=
  Iff.rfl

/-- `Φ` computes a single polynomial `f` if some gate of `Φ` computes `f`. -/
def Computes [CommSemiring F] (Φ : ArithCircuit F ι) (f : MvPolynomial ι F) : Prop :=
  ∃ o : Fin Φ.size, Φ.gatePoly o = f

lemma computes_iff [CommSemiring F] (Φ : ArithCircuit F ι) (f : MvPolynomial ι F) :
    Φ.Computes f ↔ ∃ o : Fin Φ.size, Φ.gatePoly o = f := Iff.rfl

/-- `Φ` simultaneously computes the tuple of polynomials `fs : Fin k → MvPolynomial ι F` if there
exist `k` gates of `Φ` computing `fs 0, ..., fs (k - 1)` (`prelims.tex:11`). -/
def ComputesTuple [CommSemiring F] {k : ℕ} (Φ : ArithCircuit F ι)
    (fs : Fin k → MvPolynomial ι F) : Prop :=
  ∃ out : Fin k → Fin Φ.size, ∀ i : Fin k, Φ.gatePoly (out i) = fs i

lemma computesTuple_iff [CommSemiring F] {k : ℕ} (Φ : ArithCircuit F ι)
    (fs : Fin k → MvPolynomial ι F) :
    Φ.ComputesTuple fs ↔ ∃ out : Fin k → Fin Φ.size, ∀ i : Fin k, Φ.gatePoly (out i) = fs i :=
  Iff.rfl

/-- Zero out variables outside a predicate `P : ι → Prop` by replacing `.var x` with `.const 0`
whenever `¬ P x`. This preserves graph structure, planarity, read-once-ness, and formula-ness. -/
@[expose]
def zeroOut [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P] :
    ArithCircuit F ι where
  size := Φ.size
  gate v := match Φ.gate v with
    | .var x => if P x then .var x else .const 0
    | .const c => .const c
    | .add => .add
    | .mul => .mul
  inEdges := Φ.inEdges
  wireWeight := Φ.wireWeight
  acyclic := Φ.acyclic
  input_inEdges_empty v hv := by
    apply Φ.input_inEdges_empty v
    rcases hgv : Φ.gate v with x | c | _ | _
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
    · simp [hgv] at hv
    · simp [hgv] at hv

lemma zeroOut_gate [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P]
    (v : Fin Φ.size) :
    (Φ.zeroOut P).gate v = match Φ.gate v with
      | .var x => if P x then .var x else .const 0
      | .const c => .const c
      | .add => .add
      | .mul => .mul := rfl

/-- Replace variables outside `P` by `0` in a polynomial via `MvPolynomial.aeval`. -/
noncomputable def restrictVars [CommSemiring F] (P : ι → Prop) [DecidablePred P] :
    MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  MvPolynomial.aeval fun x => if P x then X x else 0

lemma gatePoly_zeroOut [CommSemiring F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P]
    (v : Fin Φ.size) :
    (Φ.zeroOut P).gatePoly v = restrictVars P (Φ.gatePoly v) := by
  induction hv : v.1 using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    let v' : Fin (Φ.zeroOut P).size := v
    rcases hgv : Φ.gate v with x | c | _ | _
    · by_cases hPx : P x
      · rw [gatePoly_var Φ hgv,
          gatePoly_var (Φ.zeroOut P) (v := v') (x := x) (by simp [zeroOut, v', hgv, hPx]),
          restrictVars, aeval_X, ite_eq_left hPx]
      · rw [gatePoly_var Φ hgv,
          gatePoly_const (Φ.zeroOut P) (v := v') (c := 0) (by simp [zeroOut, v', hgv, hPx]),
          restrictVars, aeval_X, ite_eq_right hPx, map_zero]
    · rw [gatePoly_const Φ hgv,
        gatePoly_const (Φ.zeroOut P) (v := v') (c := c) (by simp [zeroOut, v', hgv]),
        restrictVars, aeval_C, algebraMap_eq]
    · rw [gatePoly_add Φ hgv,
        gatePoly_add (Φ.zeroOut P) (v := v') (by simp [zeroOut, v', hgv]),
        map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [map_mul, restrictVars, aeval_C, algebraMap_eq]
      have hlt : u.1 < m := hv ▸ Φ.acyclic v u hu
      exact congrArg (C (Φ.wireWeight u v) * ·) (ih u.1 hlt u rfl)
    · rw [gatePoly_mul Φ hgv,
        gatePoly_mul (Φ.zeroOut P) (v := v') (by simp [zeroOut, v', hgv]),
        map_prod]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [map_mul, restrictVars, aeval_C, algebraMap_eq]
      have hlt : u.1 < m := hv ▸ Φ.acyclic v u hu
      exact congrArg (C (Φ.wireWeight u v) * ·) (ih u.1 hlt u rfl)

lemma underlyingGraph_zeroOut [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P] :
    (Φ.zeroOut P).underlyingGraph = Φ.underlyingGraph := by
  ext u v
  change (u ∈ Φ.inEdges v ∨ v ∈ Φ.inEdges u) ↔ (u ∈ Φ.inEdges v ∨ v ∈ Φ.inEdges u)
  rfl

lemma isPlanar_zeroOut [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P]
    (h : Φ.IsPlanar) : (Φ.zeroOut P).IsPlanar := by
  change IsPlanarGraph (Φ.zeroOut P).underlyingGraph
  rw [underlyingGraph_zeroOut]
  exact h

lemma isFormula_zeroOut [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P]
    (h : Φ.IsFormula) : (Φ.zeroOut P).IsFormula := by
  change (Φ.zeroOut P).underlyingGraph.IsAcyclic
  rw [underlyingGraph_zeroOut]
  exact h

lemma isReadOnce_zeroOut [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P]
    (h : Φ.IsReadOnce) : (Φ.zeroOut P).IsReadOnce := by
  intro x u v hu hv
  dsimp only [zeroOut] at hu hv
  cases hgu : Φ.gate u with
  | const _ => rw [hgu] at hu; cases hu
  | add => rw [hgu] at hu; cases hu
  | mul => rw [hgu] at hu; cases hu
  | var x₁ =>
    rw [hgu] at hu
    dsimp only at hu
    cases hgv : Φ.gate v with
    | const _ => rw [hgv] at hv; cases hv
    | add => rw [hgv] at hv; cases hv
    | mul => rw [hgv] at hv; cases hv
    | var x₂ =>
      rw [hgv] at hv
      dsimp only at hv
      by_cases h1 : P x₁
      · rw [ite_eq_left h1] at hu
        cases hu
        by_cases h2 : P x₂
        · rw [ite_eq_left h2] at hv
          cases hv
          exact h x u v hgu hgv
        · rw [ite_eq_right h2] at hv; cases hv
      · rw [ite_eq_right h1] at hu; cases hu

lemma isXLinearForm_restrictVars [CommRing F] {n : ℕ} (P : (Fin n ⊕ Fin n) → Prop)
    [DecidablePred P] {f : MvPolynomial (Fin n ⊕ Fin n) F} (hf : IsXLinearForm f) :
    IsXLinearForm (restrictVars P f) := by
  rcases hf with ⟨a, rfl⟩
  refine ⟨fun j => if P (Sum.inl j) then a j else 0, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, restrictVars, aeval_C, algebraMap_eq, aeval_X]
  by_cases hP : P (Sum.inl j) <;> simp [hP]

lemma isYLinearForm_restrictVars [CommRing F] {n : ℕ} (P : (Fin n ⊕ Fin n) → Prop)
    [DecidablePred P] {f : MvPolynomial (Fin n ⊕ Fin n) F} (hf : IsYLinearForm f) :
    IsYLinearForm (restrictVars P f) := by
  rcases hf with ⟨b, rfl⟩
  refine ⟨fun i => if P (Sum.inr i) then b i else 0, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, restrictVars, aeval_C, algebraMap_eq, aeval_X]
  by_cases hP : P (Sum.inr i) <;> simp [hP]

lemma isFanInTwo_zeroOut [Zero F] (Φ : ArithCircuit F ι) (P : ι → Prop) [DecidablePred P]
    (h : Φ.IsFanInTwo) : (Φ.zeroOut P).IsFanInTwo :=
  h

lemma isBilinearCircuit_zeroOut [CommRing F] {n : ℕ} (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (P : (Fin n ⊕ Fin n) → Prop) [DecidablePred P] (h : Φ.IsBilinearCircuit) :
    (Φ.zeroOut P).IsBilinearCircuit := by
  intro v hv
  have hgv : Φ.gate v = .mul := by
    dsimp only [zeroOut] at hv
    rcases h' : Φ.gate v with x | _ | _ | _ <;> simp [h'] at hv
    · by_cases hP : P x <;> simp [hP] at hv
    · rfl
  obtain ⟨u, w, huw, hin, hx, hy⟩ := h v hgv
  refine ⟨u, w, huw, hin, ?_, ?_⟩
  · rw [gatePoly_zeroOut]; exact isXLinearForm_restrictVars P hx
  · rw [gatePoly_zeroOut]; exact isYLinearForm_restrictVars P hy

end ArithCircuit

/-! ### 3. Circuit Complexity Measures -/

section SemiringMeasures
variable [CommSemiring F]

/-- Minimum size `C(f)` of a fan-in-2 arithmetic circuit computing `f` (`prelims.tex:7`). -/
@[expose]
noncomputable def circuitSize (f : MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι, Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.Computes f}

/-- Minimum size `L(f)` of a fan-in-2 arithmetic formula computing `f` (`prelims.tex:11`). -/
@[expose]
noncomputable def formulaSize (f : MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι, Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes f}

/-- Minimum size `C_p(f)` of a fan-in-2 planar arithmetic circuit computing `f`
(`prelims.tex:17`). -/
@[expose]
noncomputable def planarCircuitSize (f : MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι, Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.Computes f}

/-- Minimum size `C_p^r(f)` of a fan-in-2 read-once planar arithmetic circuit computing `f`
(`prelims.tex:24`). -/
@[expose]
noncomputable def readOncePlanarCircuitSize (f : MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι,
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes f}

/-- Minimum size `C_p(f₁, ..., fₖ)` of a fan-in-2 multi-output planar circuit computing `fs`
(`multi-op.tex:9`). -/
@[expose]
noncomputable def multiPlanarCircuitSize {k : ℕ} (fs : Fin k → MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι,
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.ComputesTuple fs}

/-- Minimum size `L(f₁, ..., fₖ)` of a fan-in-2 multi-output formula computing `fs`
(`prelims.tex:11`, `multi-op.tex:111`). -/
@[expose]
noncomputable def multiFormulaSize {k : ℕ} (fs : Fin k → MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι,
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.ComputesTuple fs}

/-- Minimum size `C_p^r(f₁, ..., fₖ)` of a fan-in-2 multi-output read-once planar circuit computing
`fs` (`multi-op.tex:160`). -/
@[expose]
noncomputable def multiReadOncePlanarCircuitSize {k : ℕ} (fs : Fin k → MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F ι,
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.ComputesTuple fs}

end SemiringMeasures

/-- Minimum size `C^b(f)` of a fan-in-2 bilinear circuit computing `f` (`prelims.tex:50`). -/
@[expose]
noncomputable def bilinearCircuitSize {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsBilinearCircuit ∧ Φ.Computes f}

/-- Minimum size `C_p^b(f)` of a fan-in-2 planar bilinear circuit computing `f`
(`prelims.tex:50`). -/
@[expose]
noncomputable def planarBilinearCircuitSize {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.IsBilinearCircuit ∧ Φ.Computes f}

/-- Minimum size `L^b(f)` of a fan-in-2 bilinear formula computing `f` (`prelims.tex:56`). -/
@[expose]
noncomputable def bilinearFormulaSize {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) F) : ℕ :=
  sInf {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsBilinearFormula ∧ Φ.Computes f}

end ArithmeticCircuits

/-! ### 4. Algebraic Branching Programs (ABPs) -/

section ABPs

/-- An Algebraic Branching Program (ABP) over `F` in variables `ι` (`prelims.tex:28-35`): a finite
directed acyclic graph on `Fin size` with designated source `source` and sink `sink`, and edges
labelled by elements of `ι ∪ F`. -/
@[ext]
structure ABP (F ι : Type*) where
  /-- Number of vertices in the ABP. -/
  size : ℕ
  /-- Source vertex. -/
  source : Fin size
  /-- Sink vertex. -/
  sink : Fin size
  /-- Outgoing neighbors of each vertex. -/
  outEdges : Fin size → Finset (Fin size)
  /-- Edge label in `ι ⊕ F` for each directed edge `(u, v)`. -/
  edgeLabel : Fin size → Fin size → ι ⊕ F
  /-- Acyclicity in topological order. -/
  acyclic : ∀ u v, v ∈ outEdges u → u < v
  /-- The source has in-degree zero. -/
  source_indeg_zero : ∀ u, source ∉ outEdges u
  /-- The sink has out-degree zero. -/
  sink_outdeg_zero : outEdges sink = ∅

namespace ABP

variable {F ι : Type*}

/-- Incoming neighbors of `v` in an ABP `P`. -/
def inEdges (P : ABP F ι) (v : Fin P.size) : Finset (Fin P.size) :=
  Finset.univ.filter fun u => v ∈ P.outEdges u

lemma mem_inEdges_iff (P : ABP F ι) {u v : Fin P.size} :
    u ∈ P.inEdges v ↔ v ∈ P.outEdges u := by
  simp [inEdges]

/-- Underlying undirected simple graph of an ABP. -/
def underlyingGraph (P : ABP F ι) : SimpleGraph (Fin P.size) where
  Adj u v := v ∈ P.outEdges u ∨ u ∈ P.outEdges v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with h | h <;> exact lt_irrefl v (P.acyclic v v h)⟩

lemma underlyingGraph_adj_iff (P : ABP F ι) {u v : Fin P.size} :
    P.underlyingGraph.Adj u v ↔ v ∈ P.outEdges u ∨ u ∈ P.outEdges v :=
  Iff.rfl

/-- An ABP is *planar* if its underlying graph is planar (`prelims.tex:33-35`). -/
def IsPlanar (P : ABP F ι) : Prop :=
  IsPlanarGraph P.underlyingGraph

lemma isPlanar_iff (P : ABP F ι) : P.IsPlanar ↔ IsPlanarGraph P.underlyingGraph := Iff.rfl

/-- An ABP is *layered* if vertices can be assigned natural-number layers such that every edge
advances the layer by `1` (`prelims.tex:29`). -/
@[expose]
def IsLayered (P : ABP F ι) : Prop :=
  ∃ layer : Fin P.size → ℕ, ∀ u v, v ∈ P.outEdges u → layer v = layer u + 1

/-- Convert an edge label in `ι ⊕ F` to its polynomial in `MvPolynomial ι F`. -/
noncomputable def labelPoly [CommSemiring F] : ι ⊕ F → MvPolynomial ι F
  | .inl x => X x
  | .inr c => C c

/-- Sum of weights of all directed paths from `P.source` to `v`. -/
noncomputable def pathPoly [CommSemiring F] (P : ABP F ι) (v : Fin P.size) :
    MvPolynomial ι F :=
  (if v = P.source then 1 else 0) +
    ∑ u ∈ (P.inEdges v).attach,
      P.pathPoly u.1 * labelPoly (P.edgeLabel u.1 v)
termination_by v.1
decreasing_by exact Fin.lt_def.mp (P.acyclic u.1 v (Finset.mem_filter.mp u.2).2)

lemma pathPoly_eq [CommSemiring F] (P : ABP F ι) (v : Fin P.size) :
    P.pathPoly v =
      (if v = P.source then 1 else 0) +
        ∑ u ∈ P.inEdges v, P.pathPoly u * labelPoly (P.edgeLabel u v) := by
  rw [pathPoly]
  congr 1
  simpa using (Finset.sum_attach (P.inEdges v) fun u => P.pathPoly u * labelPoly (P.edgeLabel u v))

lemma pathPoly_source [CommSemiring F] (P : ABP F ι) :
    P.pathPoly P.source = 1 := by
  rw [pathPoly_eq, ite_eq_left rfl]
  have hempty : P.inEdges P.source = ∅ := by
    ext u; simp [inEdges, P.source_indeg_zero u]
  simp [hempty]

/-- The polynomial computed by the ABP `P`: the sum of weights of all `s`-to-`t` paths
(`prelims.tex:29`). -/
noncomputable def evalPoly [CommSemiring F] (P : ABP F ι) : MvPolynomial ι F :=
  P.pathPoly P.sink

lemma evalPoly_eq [CommSemiring F] (P : ABP F ι) : P.evalPoly = P.pathPoly P.sink := by rfl

lemma labelPoly_inl [CommSemiring F] (x : ι) : labelPoly (F := F) (.inl x) = X x := by rfl

lemma labelPoly_inr [CommSemiring F] (c : F) : labelPoly (ι := ι) (.inr c) = C c := by rfl

end ABP

/-- Minimum size `A(f)` of an ABP computing `f` (`prelims.tex:30`). -/
@[expose]
noncomputable def abpSize {F ι : Type*} [CommSemiring F] (f : MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ P : ABP F ι, P.size = s ∧ P.evalPoly = f}

/-- Minimum size `A_p(f)` of a planar ABP computing `f` (`prelims.tex:34`). -/
@[expose]
noncomputable def planarAbpSize {F ι : Type*} [CommSemiring F] (f : MvPolynomial ι F) : ℕ :=
  sInf {s : ℕ | ∃ P : ABP F ι, P.size = s ∧ P.IsPlanar ∧ P.evalPoly = f}

end ABPs

/-! ### 5. Superconcentrators -/

section Superconcentrators

/-- An `$n$-superconcentrator` (`prelims.tex:66-69`): a directed acyclic graph with `n` designated
inputs and `n` designated outputs such that for every `k ≤ n` and every `k`-element subsets of
inputs and outputs, there exist `k` pairwise vertex-disjoint directed paths from the chosen inputs
to the chosen outputs. -/
structure Superconcentrator (n : ℕ) where
  /-- Number of vertices in the DAG. -/
  numVerts : ℕ
  /-- Outgoing neighbors of each vertex. -/
  outEdges : Fin numVerts → Finset (Fin numVerts)
  /-- Acyclicity in topological order. -/
  acyclic : ∀ u v, v ∈ outEdges u → u < v
  /-- The `n` designated input vertices. -/
  inputs : Fin n ↪ Fin numVerts
  /-- The `n` designated output vertices. -/
  outputs : Fin n ↪ Fin numVerts
  /-- Inputs have in-degree zero. -/
  inputs_indeg_zero : ∀ i u, inputs i ∉ outEdges u
  /-- Outputs have out-degree zero. -/
  outputs_outdeg_zero : ∀ j, outEdges (outputs j) = ∅
  /-- Inputs and outputs are disjoint. -/
  disjoint_io : ∀ i j, inputs i ≠ outputs j
  /-- The superconcentrator vertex-disjoint paths property. -/
  concentrates : ∀ (k : ℕ) (A B : Finset (Fin n)), A.card = k → B.card = k →
    ∃ P : Fin k → List (Fin numVerts),
      (∀ t : Fin k, ∃ a ∈ A, ∃ b ∈ B,
        ({ Adj := fun u v => v ∈ outEdges u } : Digraph (Fin numVerts)).IsDipath
          (inputs a) (outputs b) (P t)) ∧
      Pairwise fun t₁ t₂ => (P t₁).Disjoint (P t₂)

namespace Superconcentrator

/-- Underlying digraph of a superconcentrator. -/
@[expose]
def toDigraph {n : ℕ} (G : Superconcentrator n) : Digraph (Fin G.numVerts) where
  Adj u v := v ∈ G.outEdges u

/-- Size (number of directed edges) of a superconcentrator (`prelims.tex:67`). -/
def edgeCount {n : ℕ} (G : Superconcentrator n) : ℕ :=
  ∑ u : Fin G.numVerts, (G.outEdges u).card

lemma edgeCount_eq {n : ℕ} (G : Superconcentrator n) :
    G.edgeCount = ∑ u : Fin G.numVerts, (G.outEdges u).card := by rfl

/-- Longest path length ending at vertex `v` in a DAG (depth of `v`). -/
def vertexDepth {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) : ℕ :=
  (Finset.univ.filter fun u => v ∈ G.outEdges u).attach.sup fun u =>
    G.vertexDepth u.1 + 1
termination_by v.1
decreasing_by exact Fin.lt_def.mp (G.acyclic u.1 v (Finset.mem_filter.mp u.2).2)

/-- Depth (length of the longest directed path) of a superconcentrator (`prelims.tex:67`). -/
def depth {n : ℕ} (G : Superconcentrator n) : ℕ :=
  Finset.univ.sup G.vertexDepth

/-- Incoming neighbors of a vertex in a superconcentrator. -/
def inEdges {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) : Finset (Fin G.numVerts) :=
  Finset.univ.filter fun u => v ∈ G.outEdges u

lemma mem_inEdges_iff {n : ℕ} (G : Superconcentrator n) {u v : Fin G.numVerts} :
    u ∈ G.inEdges v ↔ v ∈ G.outEdges u := by simp [inEdges]

/-- Linear form computed at vertex `v` when inputs carry `x₁, ..., xₙ`, internal/output vertices
sum their incoming weighted wires, and edges are weighted by `w : Fin numVerts → Fin numVerts → R`.
-/
noncomputable def evalLinear {R : Type*} [CommSemiring R] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts → Fin G.numVerts → R)
    (v : Fin G.numVerts) : Fin n → R :=
  if h : ∃ i : Fin n, G.inputs i = v then
    fun j => if j = h.choose then 1 else 0
  else
    fun j => ∑ u ∈ (G.inEdges v).attach, w u.1 v * G.evalLinear w u.1 j
termination_by v.1
decreasing_by exact Fin.lt_def.mp (G.acyclic u.1 v (Finset.mem_filter.mp u.2).2)

/-- The `n × n` transfer matrix of a weighted superconcentrator (`planar-circuit.tex:183`). -/
noncomputable def transferMatrix {R : Type*} [CommSemiring R] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts → Fin G.numVerts → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => G.evalLinear w (G.outputs i) j

lemma transferMatrix_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts → Fin G.numVerts → R) (i j : Fin n) :
    G.transferMatrix w i j = G.evalLinear w (G.outputs i) j := by rfl

lemma evalLinear_input {R : Type*} [CommSemiring R] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts → Fin G.numVerts → R) (i j : Fin n) :
    G.evalLinear w (G.inputs i) j = if j = i then 1 else 0 := by
  rw [evalLinear]
  have hex : ∃ k : Fin n, G.inputs k = G.inputs i := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  have hch : hex.choose = i := G.inputs.injective hex.choose_spec
  rw [hch]

lemma evalLinear_not_input {R : Type*} [CommSemiring R] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts → Fin G.numVerts → R)
    {v : Fin G.numVerts} (hv : ∀ i : Fin n, G.inputs i ≠ v) (j : Fin n) :
    G.evalLinear w v j = ∑ u ∈ G.inEdges v, w u v * G.evalLinear w u j := by
  rw [evalLinear]
  have hnex : ¬ ∃ i : Fin n, G.inputs i = v := fun ⟨i, hi⟩ => hv i hi
  rw [dite_eq_right hnex]
  simpa using (Finset.sum_attach (G.inEdges v) fun u => w u v * G.evalLinear w u j)

lemma evalLinear_output {R : Type*} [CommSemiring R] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts → Fin G.numVerts → R) (i j : Fin n) :
    G.evalLinear w (G.outputs i) j = ∑ u ∈ G.inEdges (G.outputs i),
      w u (G.outputs i) * G.evalLinear w u j :=
  G.evalLinear_not_input w (fun k => G.disjoint_io k i) j

lemma depth_le_iff {n : ℕ} (G : Superconcentrator n) (d : ℕ) :
    G.depth ≤ d ↔ ∀ v : Fin G.numVerts, G.vertexDepth v ≤ d := by simp [depth, Finset.sup_le_iff]

lemma vertexDepth_eq {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) :
    G.vertexDepth v =
      (Finset.univ.filter fun u => v ∈ G.outEdges u).attach.sup fun u =>
        G.vertexDepth u.1 + 1 := by rw [vertexDepth]

lemma vertexDepth_le_depth {n : ℕ} (G : Superconcentrator n) (v : Fin G.numVerts) :
    G.vertexDepth v ≤ G.depth :=
  Finset.le_sup (f := G.vertexDepth) (Finset.mem_univ v)

end Superconcentrator

end Superconcentrators

end Papers.arxiv_2509_11322
