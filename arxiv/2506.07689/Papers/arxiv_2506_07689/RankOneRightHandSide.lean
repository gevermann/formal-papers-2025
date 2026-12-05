module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, Alexandre Karassev,
   "Simple polynomial equations over $(2 \times 2)$-matrices", arXiv:2506.07689,
   https://arxiv.org/abs/2506.07689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2506_07689.CanonicalForms

import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Inhomogeneous Scalar-Polynomial Matrix Equations with Rank-One Right-Hand Side

This module formalizes the inhomogeneous scalar-coefficient polynomial equations $f(X) = A$ over
$2 \times 2$ real matrices where $A \neq 0$ and $\det A = 0$, together with canonical matrix
square-root classifications, concrete finite-cardinality solution examples, and topological
covering-dimension witnesses of `-1` and `0` for Vitalij A. Chatyrko and Alexandre Karassev,
*"Simple polynomial equations over `(2 × 2)`-matrices"* (`arXiv:2506.07689`, 2025-06-09),
Sections 1, 6, and 7.

## Main declarations

* `scalarPolyRhsSolSet`, `scalarPolyRhsSolSet_zero`, `scalarPolyRhsSolSetEquivOfIsConj`,
  `finite_scalarPolyRhsSolSet_iff_of_isConj`, `ncard_scalarPolyRhsSolSet_eq_of_isConj`,
  `scalarPolyRhsSolSet_eq_empty_iff_of_isConj`: the inhomogeneous scalar-polynomial solution set
  $\{X \in M_2(\mathbb{R}) \mid f(X) = A\}$ and its similarity-invariance equivalences.
* `quadScalarRhsSolSet`, `quadScalarRhsSolSet_eq_scalarPolyRhsSolSet`,
  `mem_quadScalarRhsSolSet_iff_shift`, `quadScalarRhsSolSetShiftEquiv`,
  `finite_quadScalarRhsSolSet_iff_shift`, `ncard_quadScalarRhsSolSet_eq_shift`,
  `quadScalarRhsSolSet_eq_empty_iff_shift`: inhomogeneous quadratic scalar equations
  $X^2 + a_1 X + a_0 I = A$ and the completing-the-square bijection reducing to $a_1 = 0$.
* `eq_diagTwo_of_sq_eq_diagTwo`, `finite_sq_eq_diagTwo_of_ne`, `sq_eq_diagTwo_eq_empty_of_lt_zero`,
  `ncard_sq_eq_diagTwo_of_lt_zero`, `sq_eq_diagTwo_zero_left_of_pos`,
  `ncard_sq_eq_diagTwo_zero_left_of_pos`, `sq_eq_diagTwo_zero_right_of_pos`,
  `ncard_sq_eq_diagTwo_zero_right_of_pos`, `sq_eq_diagTwo_of_pos`, `ncard_sq_eq_diagTwo_of_pos`:
  complete classification and cardinalities (`0`, `2`, `4`) of matrix square roots
  $X^2 = D(\lambda, \mu)$ for $\lambda \neq \mu$.
* `sq_eq_jordanTwo_eq_empty_of_nonpos`, `ncard_sq_eq_jordanTwo_of_nonpos`, `sq_eq_jordanTwo_of_pos`,
  `finite_sq_eq_jordanTwo`, `ncard_sq_eq_jordanTwo_of_pos`: complete classification and
  cardinalities (`0`, `2`) of matrix square roots $X^2 = J(\lambda)$.
* `sq_eq_matTwo_zero_one_zero_zero`, `finite_sq_eq_matTwo_one_one_zero_zero`,
  `ncard_sq_eq_matTwo_one_one_zero_zero`, `finite_sq_eq_matTwo_one_zero_zero_two`,
  `ncard_sq_eq_matTwo_one_zero_zero_two`: concrete matrix square-root examples with `0`, `2`, and
  `4` solutions.
* `notMem_range_scalar_of_ne_zero_of_det_eq_zero`, `isConj_sub_smul_one_of_ne_zero_of_det_eq_zero`,
  `finite_quadScalarRhsSolSet_zero`, `ncard_quadScalarRhsSolSet_zero_mem`,
  `quadScalarRhsSolSet_zero_eq_empty_of_pos`: canonical-form similarity of $A - a_0 I$ for rank-one
  $A$ (`A ≠ 0`, `det A = 0`), finiteness, `{0, 2, 4}` cardinality theorem, and emptiness for
  $a_0 > 0$.
* `quadScalarRhsSolSet_zero_one_nilpotent`, `sq_add_one_eq_matTwo_zero_one_zero_zero`,
  `finite_quadScalarRhsSolSet_zero_neg_one_nilpotent`,
  `ncard_quadScalarRhsSolSet_zero_neg_one_nilpotent`,
  `finite_sq_sub_one_eq_matTwo_zero_one_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_zero_one_zero_zero`,
  `finite_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one`,
  `ncard_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one`,
  `finite_sq_sub_one_eq_matTwo_one_one_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_one_one_zero_zero`: concrete inhomogeneous shifted square-root
  examples with `0`, `2`, and `4` solutions.
* `finite_quadScalarRhsSolSet`, `ncard_quadScalarRhsSolSet_mem`,
  `quadScalarRhsSolSet_eq_empty_of_disc_pos`, `not_exists_sq_add_smul_add_smul_one_eq_of_disc_pos`:
  general inhomogeneous quadratic finiteness, `{0, 2, 4}` cardinality bound, and emptiness when
  $-a_1^2 + 4 a_0 > 0$.
* `scalarPolyRhsSolSet_prod_quad_eq_empty`, `not_exists_list_prod_quad_eq_of_disc_pos`: emptiness of
  solutions to products of positive-discriminant quadratics
  $F_s(X) = \prod_{i=1}^k (X^2 + a_{i1} X + a_{i0} I) = A$ for rank-one $A$.
* `sq_eq_matTwo_one_zero_zero_zero`, `finite_sq_sub_one_eq_matTwo_one_zero_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_one_zero_zero_zero`,
  `finite_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero`,
  `finite_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero`,
  `ncard_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero`: the degree-4 example
  $(X^2 - I)^2 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ with `6` solutions.
* `coveringDim_sq_eq_matTwo_zero_one_zero_zero`,
  `coveringDim_sq_eq_matTwo_one_one_zero_zero`: covering dimension `⊥` (`-1`) and `0` witnesses for
  matrix polynomial solution sets.

## Source correspondence

* Section 1, concrete square-root examples (lines 113–116): `sq_eq_matTwo_zero_one_zero_zero`,
  `finite_sq_eq_matTwo_one_one_zero_zero`, `ncard_sq_eq_matTwo_one_one_zero_zero`,
  `finite_sq_eq_matTwo_one_zero_zero_two`, `ncard_sq_eq_matTwo_one_zero_zero_two`.
* Section 6, equation `(8)` and Proposition 6.1 (`\label{lem_4}`, lines 480–517):
  `scalarPolyRhsSolSet`, `quadScalarRhsSolSet`, `eq_diagTwo_of_sq_eq_diagTwo`,
  `finite_sq_eq_diagTwo_of_ne`, `sq_eq_diagTwo_eq_empty_of_lt_zero`,
  `sq_eq_diagTwo_zero_left_of_pos`, `sq_eq_diagTwo_zero_right_of_pos`, `sq_eq_diagTwo_of_pos`,
  `sq_eq_jordanTwo_eq_empty_of_nonpos`, `sq_eq_jordanTwo_of_pos`,
  `notMem_range_scalar_of_ne_zero_of_det_eq_zero`, `isConj_sub_smul_one_of_ne_zero_of_det_eq_zero`,
  `finite_quadScalarRhsSolSet_zero`, `ncard_quadScalarRhsSolSet_zero_mem`,
  `quadScalarRhsSolSet_zero_eq_empty_of_pos`.
* Example 6.2 (lines 519–525): `quadScalarRhsSolSet_zero_one_nilpotent`,
  `sq_add_one_eq_matTwo_zero_one_zero_zero`, `finite_quadScalarRhsSolSet_zero_neg_one_nilpotent`,
  `ncard_quadScalarRhsSolSet_zero_neg_one_nilpotent`,
  `finite_sq_sub_one_eq_matTwo_zero_one_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_zero_one_zero_zero`,
  `finite_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one`,
  `ncard_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one`,
  `finite_sq_sub_one_eq_matTwo_one_one_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_one_one_zero_zero`.
* Section 6, equation `(9)` and Corollary 6.3 (`\label{cor}`, lines 527–534):
  `mem_quadScalarRhsSolSet_iff_shift`, `quadScalarRhsSolSetShiftEquiv`,
  `finite_quadScalarRhsSolSet`, `ncard_quadScalarRhsSolSet_mem`,
  `quadScalarRhsSolSet_eq_empty_of_disc_pos`,
  `not_exists_sq_add_smul_add_smul_one_eq_of_disc_pos`.
* Proposition 6.4 (lines 537–548): `scalarPolyRhsSolSet_prod_quad_eq_empty`,
  `not_exists_list_prod_quad_eq_of_disc_pos`.
* Example 6.5, equation `(10)` (lines 550–559): `sq_eq_matTwo_one_zero_zero_zero`,
  `finite_sq_sub_one_eq_matTwo_one_zero_zero_zero`, `ncard_sq_sub_one_eq_matTwo_one_zero_zero_zero`,
  `finite_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero`,
  `ncard_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero`,
  `finite_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero`,
  `ncard_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero`.
* Section 7, concluding dimension remarks (lines 564–566):
  `coveringDim_sq_eq_matTwo_zero_one_zero_zero`, `coveringDim_sq_eq_matTwo_one_one_zero_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07689

/-! ### Inhomogeneous scalar-polynomial and quadratic solution sets -/

section InhomogeneousSolSets

/-- The solution set $\{X \in M_2(\mathbb{R}) \mid f(X) = A\}$ of an inhomogeneous scalar-polynomial
equation over `2 × 2` real matrices. -/
def scalarPolyRhsSolSet (f : Polynomial ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {X | Polynomial.aeval X f = A}

/-- Unfolding identity for `scalarPolyRhsSolSet`. -/
theorem scalarPolyRhsSolSet_def (f : Polynomial ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    scalarPolyRhsSolSet f A = {X | Polynomial.aeval X f = A} := rfl

@[simp, grind =]
theorem mem_scalarPolyRhsSolSet_iff {f : Polynomial ℝ} {A X : Matrix (Fin 2) (Fin 2) ℝ} :
    X ∈ scalarPolyRhsSolSet f A ↔ Polynomial.aeval X f = A := Iff.rfl

@[simp]
theorem scalarPolyRhsSolSet_zero (f : Polynomial ℝ) :
    scalarPolyRhsSolSet f 0 = scalarPolySolSet f := rfl

private theorem aeval_units_conj (c : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (f : Polynomial ℝ) :
    Polynomial.aeval ((c : Matrix (Fin 2) (Fin 2) ℝ) * X * (c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)) f =
      (c : Matrix (Fin 2) (Fin 2) ℝ) * Polynomial.aeval X f *
        (c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) := by
  let φ : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun M ↦ (c : Matrix (Fin 2) (Fin 2) ℝ) * M * (c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      map_one' := by simp
      map_mul' := fun M N ↦ by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Units.mul_inv] }
  exact Polynomial.aeval_algHom_apply φ X f

/-- Bijection between `scalarPolyRhsSolSet f A` and `scalarPolyRhsSolSet f B` induced by a chosen
similarity witness from `IsConj A B`. -/
noncomputable def scalarPolyRhsSolSetEquivOfIsConj (f : Polynomial ℝ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsConj A B) :
    ↥(scalarPolyRhsSolSet f A) ≃ ↥(scalarPolyRhsSolSet f B) := by
  classical
  let c : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := h.choose
  have hcAB : (c : Matrix (Fin 2) (Fin 2) ℝ) * A * (c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) = B := by
    rw [h.choose_spec.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hcBA : (c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) * B * (c : Matrix (Fin 2) (Fin 2) ℝ) = A := by
    rw [← hcAB]; simp [Matrix.mul_assoc]
  exact
    { toFun := fun X ↦
        ⟨(c : Matrix (Fin 2) (Fin 2) ℝ) * X.1 * (c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ), by
          rw [mem_scalarPolyRhsSolSet_iff, aeval_units_conj, X.2, hcAB]⟩
      invFun := fun Y ↦
        ⟨(c⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) * Y.1 * (c : Matrix (Fin 2) (Fin 2) ℝ), by
          rw [mem_scalarPolyRhsSolSet_iff]
          have hY := aeval_units_conj c⁻¹ Y.1 f
          rw [inv_inv] at hY
          rw [hY, Y.2, hcBA]⟩
      left_inv := fun X ↦ Subtype.ext (by simp [Matrix.mul_assoc])
      right_inv := fun Y ↦ Subtype.ext (by simp [Matrix.mul_assoc]) }

/-- Similar right-hand sides `A` and `B` have simultaneously finite or infinite solution sets for
`f(X) = A` and `f(X) = B`. -/
theorem finite_scalarPolyRhsSolSet_iff_of_isConj (f : Polynomial ℝ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsConj A B) :
    (scalarPolyRhsSolSet f A).Finite ↔ (scalarPolyRhsSolSet f B).Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact (scalarPolyRhsSolSetEquivOfIsConj f h).finite_iff

/-- Similar right-hand sides `A` and `B` yield solution sets of equal `Set.ncard`. -/
theorem ncard_scalarPolyRhsSolSet_eq_of_isConj (f : Polynomial ℝ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsConj A B) :
    (scalarPolyRhsSolSet f A).ncard = (scalarPolyRhsSolSet f B).ncard :=
  Set.ncard_congr' (scalarPolyRhsSolSetEquivOfIsConj f h)

/-- Similar right-hand sides `A` and `B` have simultaneously empty or nonempty solution sets. -/
theorem scalarPolyRhsSolSet_eq_empty_iff_of_isConj (f : Polynomial ℝ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsConj A B) :
    scalarPolyRhsSolSet f A = ∅ ↔ scalarPolyRhsSolSet f B = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  let e := scalarPolyRhsSolSetEquivOfIsConj f h
  exact ⟨fun hA Y hYB ↦ hA (e.symm ⟨Y, hYB⟩).1 (e.symm ⟨Y, hYB⟩).2,
    fun hB X hXA ↦ hB (e ⟨X, hXA⟩).1 (e ⟨X, hXA⟩).2⟩

/-- The solution set $\{X \in M_2(\mathbb{R}) \mid X^2 + a_1 X + a_0 I = A\}$ of an inhomogeneous
quadratic scalar-coefficient matrix equation. -/
def quadScalarRhsSolSet (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {X | X ^ 2 + a₁ • X + a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A}

/-- Unfolding identity for `quadScalarRhsSolSet`. -/
theorem quadScalarRhsSolSet_def (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    quadScalarRhsSolSet a₁ a₀ A =
      {X | X ^ 2 + a₁ • X + a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A} := rfl

@[simp, grind =]
theorem mem_quadScalarRhsSolSet_iff {a₁ a₀ : ℝ} {A X : Matrix (Fin 2) (Fin 2) ℝ} :
    X ∈ quadScalarRhsSolSet a₁ a₀ A ↔
      X ^ 2 + a₁ • X + a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A := Iff.rfl

/-- `quadScalarRhsSolSet a₁ a₀ A` agrees with `scalarPolyRhsSolSet` for the polynomial
$X^2 + a_1 X + a_0$. -/
theorem quadScalarRhsSolSet_eq_scalarPolyRhsSolSet (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    quadScalarRhsSolSet a₁ a₀ A =
      scalarPolyRhsSolSet
        (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) A := by
  ext X
  rw [mem_quadScalarRhsSolSet_iff, mem_scalarPolyRhsSolSet_iff]
  simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- Completing the square on $2 \times 2$ real matrices: $X^2 + a_1 X + a_0 I = A$ holds if and only
if $(X + \frac{a_1}{2} I)^2 + (-\frac{a_1^2}{4} + a_0) I = A$. -/
theorem mem_quadScalarRhsSolSet_iff_shift (a₁ a₀ : ℝ) (A X : Matrix (Fin 2) (Fin 2) ℝ) :
    X ∈ quadScalarRhsSolSet a₁ a₀ A ↔
      X + (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A := by
  rw [mem_quadScalarRhsSolSet_iff, mem_quadScalarRhsSolSet_iff, zero_smul, add_zero]
  have hid :
      (X + (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 +
          (-a₁ ^ 2 / 4 + a₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        X ^ 2 + a₁ • X + a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsmul :
        ((a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          ((a₁ / 2) * (a₁ / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    conv_lhs =>
      rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsmul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hid]

/-- Completing-the-square bijection between `quadScalarRhsSolSet a₁ a₀ A` and
`quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A`. -/
noncomputable def quadScalarRhsSolSetShiftEquiv (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ↥(quadScalarRhsSolSet a₁ a₀ A) ≃ ↥(quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A) where
  toFun X := ⟨X.1 + (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
    (mem_quadScalarRhsSolSet_iff_shift a₁ a₀ A X.1).mp X.2⟩
  invFun Y := ⟨Y.1 - (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [mem_quadScalarRhsSolSet_iff_shift, sub_add_cancel]; exact Y.2⟩
  left_inv X := Subtype.ext (add_sub_cancel_right _ _)
  right_inv Y := Subtype.ext (sub_add_cancel _ _)

@[simp]
theorem quadScalarRhsSolSetShiftEquiv_apply (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ↥(quadScalarRhsSolSet a₁ a₀ A)) :
    (quadScalarRhsSolSetShiftEquiv a₁ a₀ A X).1 =
      X.1 + (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

@[simp]
theorem quadScalarRhsSolSetShiftEquiv_symm_apply (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (Y : ↥(quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A)) :
    ((quadScalarRhsSolSetShiftEquiv a₁ a₀ A).symm Y).1 =
      Y.1 - (a₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Completing the square preserves finiteness of `quadScalarRhsSolSet`. -/
theorem finite_quadScalarRhsSolSet_iff_shift (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (quadScalarRhsSolSet a₁ a₀ A).Finite ↔
      (quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A).Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact (quadScalarRhsSolSetShiftEquiv a₁ a₀ A).finite_iff

/-- Completing the square preserves `Set.ncard` of `quadScalarRhsSolSet`. -/
theorem ncard_quadScalarRhsSolSet_eq_shift (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (quadScalarRhsSolSet a₁ a₀ A).ncard =
      (quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A).ncard :=
  Set.ncard_congr' (quadScalarRhsSolSetShiftEquiv a₁ a₀ A)

/-- Completing the square preserves emptiness of `quadScalarRhsSolSet`. -/
theorem quadScalarRhsSolSet_eq_empty_iff_shift (a₁ a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    quadScalarRhsSolSet a₁ a₀ A = ∅ ↔
      quadScalarRhsSolSet 0 (-a₁ ^ 2 / 4 + a₀) A = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h Y hY ↦
      h (Y - (a₁ / 2) • 1) (by rwa [mem_quadScalarRhsSolSet_iff_shift, sub_add_cancel]),
    fun h X hX ↦ h (X + (a₁ / 2) • 1) ((mem_quadScalarRhsSolSet_iff_shift a₁ a₀ A X).mp hX)⟩

/-- Rewriting `quadScalarRhsSolSet 0 a₀ A` as the square-root set `{X | X ^ 2 = A - a₀ • 1}`. -/
theorem quadScalarRhsSolSet_zero_eq_sq_eq (a₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    quadScalarRhsSolSet 0 a₀ A =
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)} := by
  ext X; simp [eq_sub_iff_add_eq]

/-- Rewriting `{X | X ^ 2 = C}` as `scalarPolyRhsSolSet (Polynomial.X ^ 2) C`. -/
theorem sq_eq_set_eq_scalarPolyRhsSolSet (C : Matrix (Fin 2) (Fin 2) ℝ) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = C} = scalarPolyRhsSolSet (Polynomial.X ^ 2) C := by
  ext X; simp

end InhomogeneousSolSets

/-! ### Canonical matrix square-root classifications and concrete examples -/

section CanonicalSquareRoots

private theorem sq_eq_iff_eq_sqrt_or_neg_sqrt {x r : ℝ} (hr : 0 < r) :
    x ^ 2 = r ↔ x = Real.sqrt r ∨ x = -Real.sqrt r := by
  conv_lhs => rw [← Real.sq_sqrt hr.le]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- Every real `2 × 2` matrix `X` satisfying `X ^ 2 = diagTwo r s` with `r ≠ s` is diagonal, with
diagonal entries whose squares equal `r` and `s`. -/
theorem eq_diagTwo_of_sq_eq_diagTwo {r s : ℝ} (hrs : r ≠ s) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X ^ 2 = diagTwo r s) :
    ∃ a d : ℝ, X = diagTwo a d ∧ a ^ 2 = r ∧ d ^ 2 = s := by
  rw [sq_fin_two, diagTwo_def, matTwo_eq_iff] at hX
  rcases hX with ⟨h00, h01, h10, h11⟩
  have htr : X 0 0 + X 1 1 ≠ 0 := fun hsum ↦ hrs <| by
    have hneg : X 0 0 = -X 1 1 := eq_neg_of_add_eq_zero_left hsum
    have hsq : X 0 0 ^ 2 = X 1 1 ^ 2 := by rw [hneg, neg_sq]
    linarith
  have hb : X 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right htr
  have hc : X 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
  refine ⟨X 0 0, X 1 1, ?_, by simpa [hb, hc] using h00, by simpa [hb, hc] using h11⟩
  rw [diagTwo_def]; conv_lhs => rw [eq_matTwo_self X]; rw [hb, hc]

/-- When `r < 0 ∨ s < 0` and `r ≠ s`, the equation `X ^ 2 = diagTwo r s` has no real `2 × 2`
solution. -/
theorem sq_eq_diagTwo_eq_empty_of_lt_zero {r s : ℝ} (hrs : r ≠ s) (hneg : r < 0 ∨ s < 0) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  obtain ⟨a, d, -, ha, hd⟩ := eq_diagTwo_of_sq_eq_diagTwo hrs hX
  rcases hneg with hr | hs <;> [linarith [sq_nonneg a]; linarith [sq_nonneg d]]

/-- When `r < 0 ∨ s < 0` and `r ≠ s`, the solution set of `X ^ 2 = diagTwo r s` has cardinality
`0`. -/
theorem ncard_sq_eq_diagTwo_of_lt_zero {r s : ℝ} (hrs : r ≠ s) (hneg : r < 0 ∨ s < 0) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s}.ncard = 0 := by
  rw [sq_eq_diagTwo_eq_empty_of_lt_zero hrs hneg, Set.ncard_empty]

/-- For `0 < s`, the real `2 × 2` solutions of `X ^ 2 = diagTwo 0 s` are precisely
`diagTwo 0 (√s)` and `diagTwo 0 (-√s)`. -/
theorem sq_eq_diagTwo_zero_left_of_pos {s : ℝ} (hs : 0 < s) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo 0 s} =
      {diagTwo 0 (Real.sqrt s), diagTwo 0 (-Real.sqrt s)} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨a, d, rfl, ha, hd⟩ := eq_diagTwo_of_sq_eq_diagTwo hs.ne hX
    obtain rfl : a = 0 := sq_eq_zero_iff.mp ha
    rcases (sq_eq_iff_eq_sqrt_or_neg_sqrt hs).mp hd with rfl | rfl <;>
      [exact .inl rfl; exact .inr rfl]
  · rintro (rfl | rfl) <;> rw [diagTwo_pow, diagTwo_eq_iff] <;>
      exact ⟨by ring, by simp [Real.sq_sqrt hs.le]⟩

/-- For `0 < s`, the solution set of `X ^ 2 = diagTwo 0 s` has cardinality `2`. -/
theorem ncard_sq_eq_diagTwo_zero_left_of_pos {s : ℝ} (hs : 0 < s) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo 0 s}.ncard = 2 := by
  rw [sq_eq_diagTwo_zero_left_of_pos hs, Set.ncard_pair]
  intro h; linarith [(diagTwo_eq_iff.mp h).2, Real.sqrt_pos.mpr hs]

/-- For `0 < r`, the real `2 × 2` solutions of `X ^ 2 = diagTwo r 0` are precisely
`diagTwo (√r) 0` and `diagTwo (-√r) 0`. -/
theorem sq_eq_diagTwo_zero_right_of_pos {r : ℝ} (hr : 0 < r) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r 0} =
      {diagTwo (Real.sqrt r) 0, diagTwo (-Real.sqrt r) 0} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨a, d, rfl, ha, hd⟩ := eq_diagTwo_of_sq_eq_diagTwo hr.ne' hX
    obtain rfl : d = 0 := sq_eq_zero_iff.mp hd
    rcases (sq_eq_iff_eq_sqrt_or_neg_sqrt hr).mp ha with rfl | rfl <;>
      [exact .inl rfl; exact .inr rfl]
  · rintro (rfl | rfl) <;> rw [diagTwo_pow, diagTwo_eq_iff] <;>
      exact ⟨by simp [Real.sq_sqrt hr.le], by ring⟩

/-- For `0 < r`, the solution set of `X ^ 2 = diagTwo r 0` has cardinality `2`. -/
theorem ncard_sq_eq_diagTwo_zero_right_of_pos {r : ℝ} (hr : 0 < r) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r 0}.ncard = 2 := by
  rw [sq_eq_diagTwo_zero_right_of_pos hr, Set.ncard_pair]
  intro h; linarith [(diagTwo_eq_iff.mp h).1, Real.sqrt_pos.mpr hr]

/-- For `0 < r`, `0 < s`, and `r ≠ s`, the real `2 × 2` solutions of `X ^ 2 = diagTwo r s` are the
four diagonal matrices `diagTwo (±√r) (±√s)`. -/
theorem sq_eq_diagTwo_of_pos {r s : ℝ} (hrs : r ≠ s) (hr : 0 < r) (hs : 0 < s) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s} =
      {diagTwo (Real.sqrt r) (Real.sqrt s),
        diagTwo (Real.sqrt r) (-Real.sqrt s),
        diagTwo (-Real.sqrt r) (Real.sqrt s),
        diagTwo (-Real.sqrt r) (-Real.sqrt s)} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨a, d, rfl, ha, hd⟩ := eq_diagTwo_of_sq_eq_diagTwo hrs hX
    rcases (sq_eq_iff_eq_sqrt_or_neg_sqrt hr).mp ha with rfl | rfl <;>
      rcases (sq_eq_iff_eq_sqrt_or_neg_sqrt hs).mp hd with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> rw [diagTwo_pow, diagTwo_eq_iff] <;>
      exact ⟨by simp [Real.sq_sqrt hr.le], by simp [Real.sq_sqrt hs.le]⟩

/-- For `0 < r`, `0 < s`, and `r ≠ s`, the solution set of `X ^ 2 = diagTwo r s` has cardinality
`4`. -/
theorem ncard_sq_eq_diagTwo_of_pos {r s : ℝ} (hrs : r ≠ s) (hr : 0 < r) (hs : 0 < s) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s}.ncard = 4 := by
  rw [sq_eq_diagTwo_of_pos hrs hr hs, Set.ncard_eq_four]
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    intro h <;> rw [diagTwo_eq_iff] at h <;> linarith [h.1, h.2]

/-- For any `r ≠ s`, the solution set of `X ^ 2 = diagTwo r s` is finite. -/
theorem finite_sq_eq_diagTwo_of_ne {r s : ℝ} (hrs : r ≠ s) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s}.Finite := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [sq_eq_diagTwo_eq_empty_of_lt_zero hrs (.inl hr_neg)]; exact Set.finite_empty
  · rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · rw [sq_eq_diagTwo_eq_empty_of_lt_zero hrs (.inr hs_neg)]; exact Set.finite_empty
    · exact (hrs rfl).elim
    · rw [sq_eq_diagTwo_zero_left_of_pos hs_pos]; exact (Set.finite_singleton _).insert _
  · rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · rw [sq_eq_diagTwo_eq_empty_of_lt_zero hrs (.inr hs_neg)]; exact Set.finite_empty
    · rw [sq_eq_diagTwo_zero_right_of_pos hr_pos]; exact (Set.finite_singleton _).insert _
    · rw [sq_eq_diagTwo_of_pos hrs hr_pos hs_pos]
      exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- For any `r ≠ s`, the solution set of `X ^ 2 = diagTwo r s` has cardinality `0`, `2`, or `4`. -/
theorem ncard_sq_eq_diagTwo_mem_of_ne {r s : ℝ} (hrs : r ≠ s) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s}.ncard = 0 ∨
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s}.ncard = 2 ∨
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo r s}.ncard = 4 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · exact .inl (ncard_sq_eq_diagTwo_of_lt_zero hrs (.inl hr_neg))
  · rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · exact .inl (ncard_sq_eq_diagTwo_of_lt_zero hrs (.inr hs_neg))
    · exact (hrs rfl).elim
    · exact .inr (.inl (ncard_sq_eq_diagTwo_zero_left_of_pos hs_pos))
  · rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · exact .inl (ncard_sq_eq_diagTwo_of_lt_zero hrs (.inr hs_neg))
    · exact .inr (.inl (ncard_sq_eq_diagTwo_zero_right_of_pos hr_pos))
    · exact .inr (.inr (ncard_sq_eq_diagTwo_of_pos hrs hr_pos hs_pos))

/-- When `r ≤ 0`, the Jordan block `jordanTwo r` has no real `2 × 2` square root. -/
theorem sq_eq_jordanTwo_eq_empty_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = jordanTwo r} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  rw [Set.mem_ofPred_eq, sq_fin_two, jordanTwo_def, matTwo_eq_iff] at hX
  rcases hX with ⟨h00, h01, h10, h11⟩
  have htr : X 0 0 + X 1 1 ≠ 0 := fun hsum ↦ by rw [hsum, mul_zero] at h01; norm_num at h01
  have hc : X 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
  rw [hc, mul_zero, add_zero] at h00
  rw [hc, mul_zero, zero_add] at h11
  rcases lt_or_eq_of_le hr with hr_lt | rfl
  · linarith [sq_nonneg (X 0 0)]
  · exact htr (by simp [sq_eq_zero_iff.mp h00, sq_eq_zero_iff.mp h11])

/-- When `r ≤ 0`, the solution set of `X ^ 2 = jordanTwo r` has cardinality `0`. -/
theorem ncard_sq_eq_jordanTwo_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = jordanTwo r}.ncard = 0 := by
  rw [sq_eq_jordanTwo_eq_empty_of_nonpos hr, Set.ncard_empty]

/-- When `0 < r`, the real `2 × 2` square roots of `jordanTwo r` are precisely
`matTwo (√r) (1 / (2 * √r)) 0 (√r)` and `matTwo (-√r) (-1 / (2 * √r)) 0 (-√r)`. -/
theorem sq_eq_jordanTwo_of_pos {r : ℝ} (hr : 0 < r) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = jordanTwo r} =
      {matTwo (Real.sqrt r) (1 / (2 * Real.sqrt r)) 0 (Real.sqrt r),
        matTwo (-Real.sqrt r) (-1 / (2 * Real.sqrt r)) 0 (-Real.sqrt r)} := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsr_ne : Real.sqrt r ≠ 0 := hsr.ne'
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · rw [sq_fin_two, jordanTwo_def, matTwo_eq_iff] at hX
    rcases hX with ⟨h00, h01, h10, h11⟩
    have htr : X 0 0 + X 1 1 ≠ 0 := fun hsum ↦ by rw [hsum, mul_zero] at h01; norm_num at h01
    have hc : X 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
    rw [hc, mul_zero, add_zero] at h00
    rw [hc, mul_zero, zero_add] at h11
    have had : X 0 0 = X 1 1 :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (h00.trans h11.symm)).resolve_right fun hneg ↦
        htr (by linarith)
    rcases (sq_eq_iff_eq_sqrt_or_neg_sqrt hr).mp h00 with ha_pos | ha_neg
    · left
      have hd_pos : X 1 1 = Real.sqrt r := had ▸ ha_pos
      have hb_pos : X 0 1 = 1 / (2 * Real.sqrt r) := by
        rw [ha_pos, hd_pos, ← two_mul] at h01; exact eq_div_of_mul_eq (by positivity) h01
      conv_lhs => rw [eq_matTwo_self X]; rw [ha_pos, hb_pos, hc, hd_pos]
    · right
      have hd_neg : X 1 1 = -Real.sqrt r := had ▸ ha_neg
      have hb_neg : X 0 1 = -1 / (2 * Real.sqrt r) :=
        eq_div_of_mul_eq (by positivity) (by rw [ha_neg, hd_neg] at h01; linarith)
      conv_lhs => rw [eq_matTwo_self X]; rw [ha_neg, hb_neg, hc, hd_neg]
  · rintro (rfl | rfl) <;>
      (rw [sq_matTwo, jordanTwo_def, matTwo_eq_iff]
       refine ⟨by simp [Real.sq_sqrt hr.le], ?_, by simp, by simp [Real.sq_sqrt hr.le]⟩
       field_simp [hsr_ne]; norm_num)

/-- For every `r : ℝ`, the solution set of `X ^ 2 = jordanTwo r` is finite. -/
theorem finite_sq_eq_jordanTwo (r : ℝ) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = jordanTwo r}.Finite := by
  rcases le_or_gt r 0 with hr | hr
  · rw [sq_eq_jordanTwo_eq_empty_of_nonpos hr]; exact Set.finite_empty
  · rw [sq_eq_jordanTwo_of_pos hr]; exact (Set.finite_singleton _).insert _

/-- When `0 < r`, the solution set of `X ^ 2 = jordanTwo r` has cardinality `2`. -/
theorem ncard_sq_eq_jordanTwo_of_pos {r : ℝ} (hr : 0 < r) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = jordanTwo r}.ncard = 2 := by
  rw [sq_eq_jordanTwo_of_pos hr, Set.ncard_pair]
  intro h; linarith [(matTwo_eq_iff.mp h).1, Real.sqrt_pos.mpr hr]

/-- The matrix equation $X^2 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has no real
solution. -/
theorem sq_eq_matTwo_zero_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 0 1 0 0} = ∅ := by
  rw [← jordanTwo_def 0]; exact sq_eq_jordanTwo_eq_empty_of_nonpos le_rfl

private theorem isConj_diagTwo_one_zero_matTwo_one_one :
    IsConj (diagTwo (1 : ℝ) 0) (matTwo 1 1 0 0) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := matTwo 1 (-1) 0 1
  refine ⟨⟨P, matTwo 1 1 0 1, by simp [P, one_eq_matTwo], by simp [P, one_eq_matTwo]⟩, ?_⟩
  simp [SemiconjBy, P, diagTwo_def]

/-- The solution set of $X^2 = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ is finite. -/
theorem finite_sq_eq_matTwo_one_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 1 1 0 0}.Finite := by
  rw [sq_eq_set_eq_scalarPolyRhsSolSet,
    ← finite_scalarPolyRhsSolSet_iff_of_isConj _ isConj_diagTwo_one_zero_matTwo_one_one,
    ← sq_eq_set_eq_scalarPolyRhsSolSet]
  exact finite_sq_eq_diagTwo_of_ne one_ne_zero

/-- The matrix equation $X^2 = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ has exactly `2` real
solutions. -/
theorem ncard_sq_eq_matTwo_one_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 1 1 0 0}.ncard = 2 := by
  rw [sq_eq_set_eq_scalarPolyRhsSolSet,
    ← ncard_scalarPolyRhsSolSet_eq_of_isConj _ isConj_diagTwo_one_zero_matTwo_one_one,
    ← sq_eq_set_eq_scalarPolyRhsSolSet]
  exact ncard_sq_eq_diagTwo_zero_right_of_pos one_pos

/-- The solution set of $X^2 = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ is finite. -/
theorem finite_sq_eq_matTwo_one_zero_zero_two :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 1 0 0 2}.Finite := by
  rw [← diagTwo_def 1 2]; exact finite_sq_eq_diagTwo_of_ne (by norm_num)

/-- The matrix equation $X^2 = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ has exactly `4` real
solutions. -/
theorem ncard_sq_eq_matTwo_one_zero_zero_two :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 1 0 0 2}.ncard = 4 := by
  rw [← diagTwo_def 1 2]; exact ncard_sq_eq_diagTwo_of_pos (by norm_num) one_pos two_pos

end CanonicalSquareRoots

/-! ### Rank-one right-hand sides: inhomogeneous quadratics and products -/

section RankOneRightHandSide

/-- A nonzero real `2 × 2` matrix of determinant zero is never a scalar matrix. -/
theorem notMem_range_scalar_of_ne_zero_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) :
    A ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rw [TauCeti.mem_range_scalar_fin_two_iff]
  rintro ⟨h01, h10, h00⟩
  have ha0 : A 0 0 = 0 := mul_self_eq_zero.mp <| by
    rw [Matrix.det_fin_two, h01, h10, ← h00, mul_zero, sub_zero] at hA_det; exact hA_det
  exact hA_ne (ext_fin_two ha0 h01 h10 (h00.symm.trans ha0))

private theorem sub_smul_one_notMem_range_scalar {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) (a₀ : ℝ) :
    A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rw [TauCeti.mem_range_scalar_fin_two_iff] at hA ⊢
  rintro ⟨h01, h10, h00⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, Matrix.one_apply_eq, smul_eq_mul, mul_zero, sub_zero,
    mul_one, sub_left_inj] at h01 h10 h00
  exact hA ⟨h01, h10, h00⟩

private theorem det_sub_smul_one_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_det : A.det = 0) (a₀ : ℝ) :
    (A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = a₀ ^ 2 - a₀ * A.trace := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  rw [Matrix.det_fin_two] at hA_det
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, smul_eq_mul, mul_one,
    mul_zero, sub_zero]
  calc
    (A 0 0 - a₀) * (A 1 1 - a₀) - A 0 1 * A 1 0 =
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (a₀ ^ 2 - a₀ * (A 0 0 + A 1 1)) := by ring
    _ = a₀ ^ 2 - a₀ * (A 0 0 + A 1 1) := by rw [hA_det, zero_add]

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any `a₀ : ℝ`, `A - a₀ • 1` is
similar over `ℝ` to `diagTwo (-a₀) (A.trace - a₀)` when `A.trace ≠ 0`, and to `jordanTwo (-a₀)`
when `A.trace = 0`. -/
theorem isConj_sub_smul_one_of_ne_zero_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) (a₀ : ℝ) :
    (A.trace ≠ 0 ∧ IsConj (diagTwo (-a₀) (A.trace - a₀))
        (A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∨
      (A.trace = 0 ∧ IsConj (jordanTwo (-a₀))
        (A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hC_ns : A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ Set.range (Matrix.scalar (Fin 2)) :=
    sub_smul_one_notMem_range_scalar (notMem_range_scalar_of_ne_zero_of_det_eq_zero hA_ne hA_det) a₀
  have hC_tr : (A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = A.trace - 2 * a₀ := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  have hC_det : (A - a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = a₀ ^ 2 - a₀ * A.trace :=
    det_sub_smul_one_of_det_eq_zero hA_det a₀
  by_cases htr : A.trace = 0
  · refine Or.inr ⟨htr, ?_⟩
    have hj_ns : jordanTwo (-a₀) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]; rintro ⟨h01, -, -⟩; norm_num at h01
    exact (isConj_iff_trace_and_det_of_notMem_range_scalar hj_ns hC_ns).mpr
      ⟨by rw [trace_jordanTwo, hC_tr, htr]; ring, by rw [det_jordanTwo, hC_det, htr]; ring⟩
  · refine Or.inl ⟨htr, ?_⟩
    have hd_ns : diagTwo (-a₀) (A.trace - a₀) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]
      rintro ⟨-, -, h00⟩; simp only [diagTwo_zero_zero, diagTwo_one_one] at h00
      exact htr (by linarith)
    exact (isConj_iff_trace_and_det_of_notMem_range_scalar hd_ns hC_ns).mpr
      ⟨by rw [trace_diagTwo, hC_tr]; ring, by rw [det_diagTwo, hC_det]; ring⟩

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any `a₀ : ℝ`, the solution set of
`X ^ 2 + a₀ • 1 = A` is finite. -/
theorem finite_quadScalarRhsSolSet_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) (a₀ : ℝ) :
    (quadScalarRhsSolSet 0 a₀ A).Finite := by
  rw [quadScalarRhsSolSet_zero_eq_sq_eq, sq_eq_set_eq_scalarPolyRhsSolSet]
  rcases isConj_sub_smul_one_of_ne_zero_of_det_eq_zero hA_ne hA_det a₀ with
    ⟨htr, hconj⟩ | ⟨_, hconj⟩
  · rw [← finite_scalarPolyRhsSolSet_iff_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
    exact finite_sq_eq_diagTwo_of_ne (fun h ↦ htr (by linarith))
  · rw [← finite_scalarPolyRhsSolSet_iff_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
    exact finite_sq_eq_jordanTwo (-a₀)

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any `a₀ : ℝ`, the equation
`X ^ 2 + a₀ • 1 = A` has exactly `0`, `2`, or `4` distinct real solutions. -/
theorem ncard_quadScalarRhsSolSet_zero_mem {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) (a₀ : ℝ) :
    (quadScalarRhsSolSet 0 a₀ A).ncard = 0 ∨
      (quadScalarRhsSolSet 0 a₀ A).ncard = 2 ∨
      (quadScalarRhsSolSet 0 a₀ A).ncard = 4 := by
  rw [quadScalarRhsSolSet_zero_eq_sq_eq, sq_eq_set_eq_scalarPolyRhsSolSet]
  rcases isConj_sub_smul_one_of_ne_zero_of_det_eq_zero hA_ne hA_det a₀ with
    ⟨htr, hconj⟩ | ⟨_, hconj⟩
  · rw [← ncard_scalarPolyRhsSolSet_eq_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
    exact ncard_sq_eq_diagTwo_mem_of_ne (fun h ↦ htr (by linarith))
  · rw [← ncard_scalarPolyRhsSolSet_eq_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
    rcases le_or_gt (-a₀) 0 with hle | hgt
    · exact .inl (ncard_sq_eq_jordanTwo_of_nonpos hle)
    · exact .inr (.inl (ncard_sq_eq_jordanTwo_of_pos hgt))

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any `a₀ > 0`, the equation
`X ^ 2 + a₀ • 1 = A` has no real solution. -/
theorem quadScalarRhsSolSet_zero_eq_empty_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    quadScalarRhsSolSet 0 a₀ A = ∅ := by
  rw [quadScalarRhsSolSet_zero_eq_sq_eq, sq_eq_set_eq_scalarPolyRhsSolSet]
  rcases isConj_sub_smul_one_of_ne_zero_of_det_eq_zero hA_ne hA_det a₀ with
    ⟨htr, hconj⟩ | ⟨_, hconj⟩
  · rw [← scalarPolyRhsSolSet_eq_empty_iff_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
    exact sq_eq_diagTwo_eq_empty_of_lt_zero (fun h ↦ htr (by linarith))
      (.inl (neg_lt_zero.mpr ha₀))
  · rw [← scalarPolyRhsSolSet_eq_empty_iff_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
    exact sq_eq_jordanTwo_eq_empty_of_nonpos (by linarith)

/-! ### Concrete examples of `X ^ 2 ± I = A` -/

/-- `quadScalarRhsSolSet 0 1 (matTwo 0 1 0 0)` is empty. -/
theorem quadScalarRhsSolSet_zero_one_nilpotent :
    quadScalarRhsSolSet 0 1 (matTwo 0 1 0 0) = ∅ :=
  quadScalarRhsSolSet_zero_eq_empty_of_pos (by simp) (by simp) one_pos

/-- The matrix equation $X^2 + I = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has no real
solution. -/
theorem sq_add_one_eq_matTwo_zero_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 + 1 = matTwo 0 1 0 0} = ∅ := by
  simpa [quadScalarRhsSolSet_def] using quadScalarRhsSolSet_zero_one_nilpotent

/-- `quadScalarRhsSolSet 0 (-1) (matTwo 0 1 0 0)` is finite. -/
theorem finite_quadScalarRhsSolSet_zero_neg_one_nilpotent :
    (quadScalarRhsSolSet 0 (-1) (matTwo 0 1 0 0)).Finite :=
  finite_quadScalarRhsSolSet_zero (by simp) (by simp) (-1)

/-- `quadScalarRhsSolSet 0 (-1) (matTwo 0 1 0 0)` has cardinality `2`. -/
theorem ncard_quadScalarRhsSolSet_zero_neg_one_nilpotent :
    (quadScalarRhsSolSet 0 (-1) (matTwo 0 1 0 0)).ncard = 2 := by
  have heq : matTwo (0 : ℝ) 1 0 0 - (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = jordanTwo 1 := by
    rw [one_eq_matTwo, smul_matTwo, sub_matTwo, jordanTwo_def]; norm_num
  rw [quadScalarRhsSolSet_zero_eq_sq_eq, heq]
  exact ncard_sq_eq_jordanTwo_of_pos one_pos

/-- The solution set of $X^2 - I = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ is finite. -/
theorem finite_sq_sub_one_eq_matTwo_zero_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 0 1 0 0}.Finite := by
  simpa [quadScalarRhsSolSet_def, sub_eq_add_neg] using
    finite_quadScalarRhsSolSet_zero_neg_one_nilpotent

/-- The matrix equation $X^2 - I = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has `2` real
solutions. -/
theorem ncard_sq_sub_one_eq_matTwo_zero_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 0 1 0 0}.ncard = 2 := by
  simpa [quadScalarRhsSolSet_def, sub_eq_add_neg] using
    ncard_quadScalarRhsSolSet_zero_neg_one_nilpotent

/-- `quadScalarRhsSolSet 0 (-1) (matTwo 1 1 0 0)` is finite. -/
theorem finite_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one :
    (quadScalarRhsSolSet 0 (-1) (matTwo 1 1 0 0)).Finite :=
  finite_quadScalarRhsSolSet_zero (by simp) (by simp) (-1)

/-- `quadScalarRhsSolSet 0 (-1) (matTwo 1 1 0 0)` has cardinality `4`. -/
theorem ncard_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one :
    (quadScalarRhsSolSet 0 (-1) (matTwo 1 1 0 0)).ncard = 4 := by
  have hconj :
      IsConj (diagTwo (1 : ℝ) 2)
        (matTwo 1 1 0 0 - (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rcases isConj_sub_smul_one_of_ne_zero_of_det_eq_zero
      (A := matTwo 1 1 0 0) (by simp) (by simp) (-1) with ⟨_, h⟩ | ⟨htr, _⟩
    · have h1 : (-(-1 : ℝ)) = 1 := by norm_num
      have h2 : (matTwo (1 : ℝ) 1 0 0).trace - (-1 : ℝ) = 2 := by rw [trace_matTwo]; norm_num
      rwa [h1, h2] at h
    · norm_num [trace_matTwo] at htr
  rw [quadScalarRhsSolSet_zero_eq_sq_eq, sq_eq_set_eq_scalarPolyRhsSolSet,
    ← ncard_scalarPolyRhsSolSet_eq_of_isConj _ hconj, ← sq_eq_set_eq_scalarPolyRhsSolSet]
  exact ncard_sq_eq_diagTwo_of_pos (by norm_num) one_pos two_pos

/-- The solution set of $X^2 - I = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ is finite. -/
theorem finite_sq_sub_one_eq_matTwo_one_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 1 1 0 0}.Finite := by
  simpa [quadScalarRhsSolSet_def, sub_eq_add_neg] using
    finite_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one

/-- The matrix equation $X^2 - I = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ has `4` real
solutions. -/
theorem ncard_sq_sub_one_eq_matTwo_one_one_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 1 1 0 0}.ncard = 4 := by
  simpa [quadScalarRhsSolSet_def, sub_eq_add_neg] using
    ncard_quadScalarRhsSolSet_zero_neg_one_matTwo_one_one

/-! ### General inhomogeneous quadratics and products of positive-discriminant quadratics -/

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any `a₁ a₀ : ℝ`, the solution set
of `X ^ 2 + a₁ • X + a₀ • 1 = A` is finite. -/
theorem finite_quadScalarRhsSolSet {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) (a₁ a₀ : ℝ) :
    (quadScalarRhsSolSet a₁ a₀ A).Finite := by
  rw [finite_quadScalarRhsSolSet_iff_shift]
  exact finite_quadScalarRhsSolSet_zero hA_ne hA_det (-a₁ ^ 2 / 4 + a₀)

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any `a₁ a₀ : ℝ`, the equation
`X ^ 2 + a₁ • X + a₀ • 1 = A` has `0`, `2`, or `4` distinct real solutions. -/
theorem ncard_quadScalarRhsSolSet_mem {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) (a₁ a₀ : ℝ) :
    (quadScalarRhsSolSet a₁ a₀ A).ncard = 0 ∨
      (quadScalarRhsSolSet a₁ a₀ A).ncard = 2 ∨
      (quadScalarRhsSolSet a₁ a₀ A).ncard = 4 := by
  rw [ncard_quadScalarRhsSolSet_eq_shift]
  exact ncard_quadScalarRhsSolSet_zero_mem hA_ne hA_det (-a₁ ^ 2 / 4 + a₀)

/-- If `A ≠ 0`, `A.det = 0`, and `0 < -a₁ ^ 2 + 4 * a₀`, then `X ^ 2 + a₁ • X + a₀ • 1 = A` has no
real `2 × 2` solution. -/
theorem quadScalarRhsSolSet_eq_empty_of_disc_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) {a₁ a₀ : ℝ} (hdisc : 0 < -a₁ ^ 2 + 4 * a₀) :
    quadScalarRhsSolSet a₁ a₀ A = ∅ := by
  rw [quadScalarRhsSolSet_eq_empty_iff_shift]
  exact quadScalarRhsSolSet_zero_eq_empty_of_pos hA_ne hA_det (by linarith)

/-- Existential negation form: if `A ≠ 0`, `A.det = 0`, and `0 < -a₁ ^ 2 + 4 * a₀`, no real `2 × 2`
matrix `X` satisfies `X ^ 2 + a₁ • X + a₀ • 1 = A`. -/
theorem not_exists_sq_add_smul_add_smul_one_eq_of_disc_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) {a₁ a₀ : ℝ} (hdisc : 0 < -a₁ ^ 2 + 4 * a₀) :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X ^ 2 + a₁ • X + a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A := by
  rintro ⟨X, hX⟩
  exact Set.eq_empty_iff_forall_notMem.mp
    (quadScalarRhsSolSet_eq_empty_of_disc_pos hA_ne hA_det hdisc) X hX

private theorem list_prod_quad_ne_of_disc_pos :
    ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, 0 < -p.1 ^ 2 + 4 * p.2) →
      ∀ {A : Matrix (Fin 2) (Fin 2) ℝ}, A ≠ 0 → A.det = 0 →
      ∀ (X : Matrix (Fin 2) (Fin 2) ℝ),
        (L.map (fun p ↦ X ^ 2 + p.1 • X + p.2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).prod ≠ A
  | [], _, _, _, hA_det, _ => fun h1 ↦ by simp [← h1] at hA_det
  | p :: L, hL, _, hA_ne, hA_det, X => fun hprod ↦ by
    simp only [List.map_cons, List.prod_cons] at hprod
    set M : Matrix (Fin 2) (Fin 2) ℝ := X ^ 2 + p.1 • X + p.2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    set N : Matrix (Fin 2) (Fin 2) ℝ :=
      (L.map (fun q ↦ X ^ 2 + q.1 • X + q.2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).prod
    have hM_ne : M ≠ 0 := fun hM0 ↦ hA_ne (by rw [hM0, zero_mul] at hprod; exact hprod.symm)
    by_cases hM_det : M.det = 0
    · exact not_exists_sq_add_smul_add_smul_one_eq_of_disc_pos hM_ne hM_det
        (hL p List.mem_cons_self) ⟨X, rfl⟩
    · have hN_ne : N ≠ 0 := fun hN0 ↦ hA_ne (by rw [hN0, mul_zero] at hprod; exact hprod.symm)
      have hN_det : N.det = 0 :=
        (mul_eq_zero.mp (by rw [← Matrix.det_mul, hprod, hA_det])).resolve_left hM_det
      exact list_prod_quad_ne_of_disc_pos L
        (fun q hq ↦ hL q (List.mem_cons_of_mem p hq)) hN_ne hN_det X rfl

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any family of quadratic factors
`X ^ 2 + a₁ i • X + a₀ i • 1` with `0 < -(a₁ i) ^ 2 + 4 * a₀ i`, no real `2 × 2` matrix `X` has
ordered matrix product equal to `A`. -/
theorem not_exists_list_prod_quad_eq_of_disc_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) {k : ℕ} {a₁ a₀ : Fin k → ℝ}
    (hdisc : ∀ i : Fin k, 0 < -(a₁ i) ^ 2 + 4 * a₀ i) :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      (List.ofFn (fun i : Fin k ↦
        X ^ 2 + a₁ i • X + a₀ i • (1 : Matrix (Fin 2) (Fin 2) ℝ))).prod = A := by
  rintro ⟨X, hX⟩
  let L : List (ℝ × ℝ) := List.ofFn (fun i : Fin k ↦ (a₁ i, a₀ i))
  have hL : ∀ p ∈ L, 0 < -p.1 ^ 2 + 4 * p.2 := fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hdisc i
  have hmap : L.map (fun p ↦ X ^ 2 + p.1 • X + p.2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      List.ofFn (fun i : Fin k ↦ X ^ 2 + a₁ i • X + a₀ i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simp [L, Function.comp_def]
  exact list_prod_quad_ne_of_disc_pos L hL hA_ne hA_det X (by rwa [hmap])

/-- For any nonzero real `2 × 2` matrix `A` with `A.det = 0` and any family of quadratic polynomials
`X ^ 2 + C (a₁ i) * X + C (a₀ i)` with `0 < -(a₁ i) ^ 2 + 4 * a₀ i`, the inhomogeneous solution set
`scalarPolyRhsSolSet (∏ i, ...) A` is empty. -/
theorem scalarPolyRhsSolSet_prod_quad_eq_empty {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_ne : A ≠ 0) (hA_det : A.det = 0) {k : ℕ} {a₁ a₀ : Fin k → ℝ}
    (hdisc : ∀ i : Fin k, 0 < -(a₁ i) ^ 2 + 4 * a₀ i) :
    scalarPolyRhsSolSet
      (∏ i : Fin k,
        (Polynomial.X ^ 2 + Polynomial.C (a₁ i) * Polynomial.X + Polynomial.C (a₀ i))) A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  rw [mem_scalarPolyRhsSolSet_iff] at hX
  have hprod :
      Polynomial.aeval X
          (∏ i : Fin k,
            (Polynomial.X ^ 2 + Polynomial.C (a₁ i) * Polynomial.X + Polynomial.C (a₀ i))) =
        (List.ofFn (fun i : Fin k ↦
          X ^ 2 + a₁ i • X + a₀ i • (1 : Matrix (Fin 2) (Fin 2) ℝ))).prod := by
    rw [Fin.prod_univ_def, map_list_prod, List.map_map, ← List.ofFn_eq_map]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
    simp only [Function.comp_apply, map_add, map_pow, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  exact not_exists_list_prod_quad_eq_of_disc_pos hA_ne hA_det hdisc ⟨X, hprod.symm.trans hX⟩

/-! ### Degree-four example with `6` solutions and dimension `-1`, `0` witnesses -/

/-- The real `2 × 2` solutions of $Y^2 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ are
precisely $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and
$\begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix}$. -/
theorem sq_eq_matTwo_one_zero_zero_zero :
    {Y : Matrix (Fin 2) (Fin 2) ℝ | Y ^ 2 = matTwo 1 0 0 0} =
      {matTwo 1 0 0 0, matTwo (-1) 0 0 0} := by
  rw [← diagTwo_def 1 0, sq_eq_diagTwo_zero_right_of_pos one_pos]; simp [diagTwo_def]

private theorem sq_sub_one_eq_matTwo_iff_diagTwo (a : ℝ) :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo a 0 0 0} =
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = diagTwo (a + 1) 1} := by
  ext X
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sub_eq_iff_eq_add, one_eq_matTwo, add_matTwo,
    diagTwo_def, add_zero, zero_add]

/-- The solution set of $X^2 - I = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ is finite. -/
theorem finite_sq_sub_one_eq_matTwo_one_zero_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 1 0 0 0}.Finite := by
  rw [sq_sub_one_eq_matTwo_iff_diagTwo 1]; exact finite_sq_eq_diagTwo_of_ne (by norm_num)

/-- The matrix equation $X^2 - I = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ has `4` real
solutions. -/
theorem ncard_sq_sub_one_eq_matTwo_one_zero_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 1 0 0 0}.ncard = 4 := by
  rw [sq_sub_one_eq_matTwo_iff_diagTwo 1]
  exact ncard_sq_eq_diagTwo_of_pos (by norm_num) (by norm_num) one_pos

/-- The solution set of $X^2 - I = \begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix}$ is finite. -/
theorem finite_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo (-1) 0 0 0}.Finite := by
  rw [sq_sub_one_eq_matTwo_iff_diagTwo (-1)]; exact finite_sq_eq_diagTwo_of_ne (by norm_num)

/-- The matrix equation $X^2 - I = \begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix}$ has `2` real
solutions. -/
theorem ncard_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo (-1) 0 0 0}.ncard = 2 := by
  have h0 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [sq_sub_one_eq_matTwo_iff_diagTwo (-1), h0]
  exact ncard_sq_eq_diagTwo_zero_left_of_pos one_pos

private theorem sq_sub_one_sq_eq_union :
    {X : Matrix (Fin 2) (Fin 2) ℝ | (X ^ 2 - 1) ^ 2 = matTwo 1 0 0 0} =
      {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 1 0 0 0} ∪
        {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo (-1) 0 0 0} := by
  ext X
  change (X ^ 2 - 1) ∈ {Y : Matrix (Fin 2) (Fin 2) ℝ | Y ^ 2 = matTwo 1 0 0 0} ↔ _
  rw [sq_eq_matTwo_one_zero_zero_zero]; simp [Set.mem_union]

/-- The solution set of $(X^2 - I)^2 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ is finite. -/
theorem finite_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | (X ^ 2 - 1) ^ 2 = matTwo 1 0 0 0}.Finite := by
  rw [sq_sub_one_sq_eq_union]
  exact finite_sq_sub_one_eq_matTwo_one_zero_zero_zero.union
    finite_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero

/-- The degree-four matrix equation $(X^2 - I)^2 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$
has `6` distinct real solutions. -/
theorem ncard_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero :
    {X : Matrix (Fin 2) (Fin 2) ℝ | (X ^ 2 - 1) ^ 2 = matTwo 1 0 0 0}.ncard = 6 := by
  rw [sq_sub_one_sq_eq_union]
  have hdisj :
      Disjoint
        {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo 1 0 0 0}
        {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 - 1 = matTwo (-1) 0 0 0} := by
    rw [Set.disjoint_left]
    intro X h1 h2
    have h11 : (1 : ℝ) = -1 := (matTwo_eq_iff.mp (h1.symm.trans h2)).1
    norm_num at h11
  rw [Set.ncard_union_eq hdisj finite_sq_sub_one_eq_matTwo_one_zero_zero_zero
    finite_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero,
    ncard_sq_sub_one_eq_matTwo_one_zero_zero_zero,
    ncard_sq_sub_one_eq_matTwo_neg_one_zero_zero_zero]

/-- The empty solution set of $X^2 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has covering
dimension `⊥` (`-1`). -/
theorem coveringDim_sq_eq_matTwo_zero_one_zero_zero :
    coveringDim ↥{X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 0 1 0 0} = ⊥ := by
  rw [coveringDim_eq_bot_iff, Set.isEmpty_coe_sort]
  exact sq_eq_matTwo_zero_one_zero_zero

/-- The two-element solution set of $X^2 = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ has
covering dimension `0`. -/
theorem coveringDim_sq_eq_matTwo_one_one_zero_zero :
    coveringDim ↥{X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 1 1 0 0} = 0 := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = matTwo 1 1 0 0}
  have hfin : Finite ↥S := finite_sq_eq_matTwo_one_one_zero_zero
  have hpos : 0 < S.ncard := by rw [ncard_sq_eq_matTwo_one_one_zero_zero]; exact two_pos
  have hne : S.Nonempty := (Set.ncard_pos finite_sq_eq_matTwo_one_one_zero_zero).mp hpos
  let _ : Nonempty ↥S := hne.to_subtype
  exact coveringDim_eq_zero_of_finite_of_t1Space ↥S

end RankOneRightHandSide

end Papers.arxiv_2506_07689
