module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efrain Cruz-Mullisaca, Victor H.
   Patty-Yujra, "Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$",
   arXiv:2506.02428, https://arxiv.org/abs/2506.02428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_02428/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2506_02428.BilinearFlow
public import Papers.arxiv_2506_02428.LieAlgebraRank

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Projective Controllability and Discriminant Classification on $\mathbb{P}^1$

This module formalizes under standard Lean axioms the controllability theory of the induced
angular bilinear control system $\mathbb{P}\Sigma$ on $\mathbb{P}^1 =
\mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ and the Lie-bracket discriminant classification from
Section 3 of Cruz-Mullisaca and Patty-Yujra (`arXiv:2506.02428v1`):

1. **Angular discriminant $\Delta(u)$ and eigenvalues of $A + u B$**: `angularDiscriminant`,
   Riccati square completion, trace coordinate `angularS`, matrix reconstruction from
   $(P, Q, R, S)$, $\mathrm{tr}(A + u B)^2 - 4 \det(A + u B) = \Delta(u)$, and equivalence with
   existence of a nonreal complex eigenvalue of $A + u B$.
2. **Quadratic expansion $\Delta(u) = \alpha u^2 + \beta u + \gamma$**: `quadAlpha`, `quadBeta`,
   `quadGamma`, $\beta^2 - 4 \alpha \gamma = -16 \det[A, B]$, vertex square completion, and
   extremality bounds.
3. **Projective controllability on $\mathbb{P}^1$**: unconditional and `SatisfiesLARC`
   characterizations via $\exists u, \Delta(u) < 0$ and complex eigenvalues, plus `example31A`,
   `example31B`.
4. **Classification by $\det[A, B]$**: three-case spectral/commutator classification of
   $\exists u, \Delta(u) < 0$ and the scalar-control rotation benchmark `example32A`, `example32B`.

## Main declarations

- `angularDiscriminant`, `angularS`, `add_smul_eq_half_angularPQRS`,
  `charDiscriminant_add_smul_eq_angularDiscriminant`,
  `exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue`
- `quadAlpha`, `quadBeta`, `quadGamma`, `angularDiscriminant_eq_quad`,
  `det_lie_eq_two_det_sub_trace_sq_add_trace_sq_mul`, `quadBeta_sq_sub_four_quadAlpha_quadGamma`,
  `angularDiscriminant_complete_sq`, `angularDiscriminant_vertex_eq`
- `isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero`,
  `isProjectiveControllable_iff_of_satisfiesLARC`,
  `isProjectiveControllable_iff_exists_hasComplexEigenvalue`,
  `isProjectiveControllable_iff_exists_hasComplexEigenvalue_of_satisfiesLARC`
- `exists_angularDiscriminant_lt_zero_iff_classification`,
  `isProjectiveControllable_iff_classification`, `example31A`, `example31B`, `example32A`,
  `example32B`

## Source correspondence

- Section 3 (`\eqref{def_delta}` and Riccati completion): `angularDiscriminant`,
  `riccati_complete_sq`, `angularR_sub_angularP_ne_zero_of_angularDiscriminant_lt_zero`.
- Section 3, Theorem 3.1:
  `isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero`,
  `isProjectiveControllable_iff_of_satisfiesLARC`.
- Section 3, Observations: `angularS`,
  `add_smul_eq_half_angularPQRS`, `trace_add_smul_eq_angularS`, `det_add_smul_eq_angularPQRS`,
  `charDiscriminant_add_smul_eq_angularDiscriminant`,
  `exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue`,
  `isProjectiveControllable_iff_exists_hasComplexEigenvalue`,
  `isProjectiveControllable_iff_exists_hasComplexEigenvalue_of_satisfiesLARC`.
- Section 3, Example 3.1 (`\label{ej1}`, `\eqref{ej3_1}`): `example31A`, `example31B`,
  `example31_disc_adjugate_mul`, `example31_satisfiesLARC`, `example31_angularDiscriminant`,
  `example31_angularDiscriminant_lt_zero_iff`, `example31_isProjectiveControllable`.
- Subsection 3.1 (`\eqref{abg}`, `\eqref{delta1}`, Lemma 3.1 `\label{lemadiscriminante}`,
  `\eqref{discriminante}`, `\eqref{expdelta1}`): `quadAlpha`, `quadBeta`, `quadGamma`,
  `angularDiscriminant_eq_quad`, `quadBeta_eq_zero_iff`, `quadBeta_eq_zero_iff_trace_adjugate_mul`,
  `det_lie_eq_two_det_sub_trace_sq_add_trace_sq_mul`, `trace_sq_mul_sq_eq`,
  `quadBeta_sq_sub_four_quadAlpha_quadGamma`, `angularDiscriminant_complete_sq`,
  `angularDiscriminant_vertex_eq`, `angularDiscriminant_le_vertex_of_quadAlpha_neg`,
  `vertex_le_angularDiscriminant_of_quadAlpha_pos`.
- Subsection 3.1, Proposition 3.1 and Example 3.2:
  `exists_angularDiscriminant_lt_zero_iff_classification`,
  `isProjectiveControllable_iff_classification`, `example32A`, `example32B`,
  `example32_disc_adjugate_mul`, `example32_satisfiesLARC`, `example32_angularDiscriminant`,
  `example32_angularDiscriminant_lt_zero`, `example32_isProjectiveControllable`,
  `example32_classification_case3a`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_02428

open scoped Matrix

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Angular discriminant $\Delta(u)$ and eigenvalues of $A + u B$ -/

/-- Angular discriminant $\Delta(u) = P(u)^2 + Q(u)^2 - R(u)^2$ of the polar Riccati equation for
$\dot{x} = (A + u B) x$. -/
def angularDiscriminant (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  angularP A B u ^ 2 + angularQ A B u ^ 2 - angularR A B u ^ 2

/-- Definitional expansion of `angularDiscriminant`. -/
theorem angularDiscriminant_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularDiscriminant A B u = angularP A B u ^ 2 + angularQ A B u ^ 2 - angularR A B u ^ 2 := rfl

/-- Square completion for the tangent Riccati polynomial $(R - P) v^2 + 2 Q v + (R + P)$ when
$R(u) - P(u) \neq 0$. -/
theorem riccati_complete_sq {A B : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ}
    (hRP : angularR A B u - angularP A B u ≠ 0) (v : ℝ) :
    (angularR A B u - angularP A B u) * v ^ 2 + 2 * angularQ A B u * v +
        (angularR A B u + angularP A B u) =
      (angularR A B u - angularP A B u) *
        ((v + angularQ A B u / (angularR A B u - angularP A B u)) ^ 2 -
          angularDiscriminant A B u / (angularR A B u - angularP A B u) ^ 2) := by
  rw [angularDiscriminant_def]; field_simp [hRP]; ring

/-- Negativity $\Delta(u) < 0$ forces the leading Riccati coefficient $R(u) - P(u)$ to be
nonzero. -/
theorem angularR_sub_angularP_ne_zero_of_angularDiscriminant_lt_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ} (h : angularDiscriminant A B u < 0) :
    angularR A B u - angularP A B u ≠ 0 := fun hzero ↦ by
  rw [angularDiscriminant_def, sub_eq_zero.mp hzero] at h; linarith [sq_nonneg (angularQ A B u)]

/-- Trace coordinate $S(u) = (a_4 + a_1) + u (b_4 + b_1)$ of $A + u B$. -/
def angularS (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  (A 1 1 + A 0 0) + u * (B 1 1 + B 0 0)

/-- Definitional expansion of `angularS`. -/
theorem angularS_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularS A B u = (A 1 1 + A 0 0) + u * (B 1 1 + B 0 0) := rfl

/-- Matrix reconstruction of $A + u B$ from $P(u), Q(u), R(u), S(u)$. -/
theorem add_smul_eq_half_angularPQRS (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    A + u • B = (1 / 2 : ℝ) • Matrix.of
      ![![angularS A B u - angularQ A B u, angularP A B u - angularR A B u],
        ![angularP A B u + angularR A B u, angularS A B u + angularQ A B u]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [angularP_def, angularQ_def, angularR_def, angularS_def] <;> ring

/-- The trace of $A + u B$ equals $S(u)$. -/
theorem trace_add_smul_eq_angularS (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    (A + u • B).trace = angularS A B u := by
  simp [angularS_def, Matrix.trace, Fin.sum_univ_two]; ring

/-- Expression of $\det(A + u B)$ in terms of $P(u), Q(u), R(u), S(u)$. -/
theorem det_add_smul_eq_angularPQRS (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    (A + u • B).det = (1 / 4 : ℝ) * (angularS A B u ^ 2 +
      (angularR A B u ^ 2 - angularP A B u ^ 2 - angularQ A B u ^ 2)) := by
  rw [add_smul_eq_half_angularPQRS, Matrix.det_smul, Fintype.card_fin]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Identity $\mathrm{tr}(A + u B)^2 - 4 \det(A + u B) = \Delta(u)$. -/
theorem trace_sq_sub_four_det_add_smul_eq_angularDiscriminant
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    (A + u • B).trace ^ 2 - 4 * (A + u • B).det = angularDiscriminant A B u := by
  rw [trace_add_smul_eq_angularS, det_add_smul_eq_angularPQRS, angularDiscriminant_def]; ring

/-- Equality between `charDiscriminant (A + u • B)` and `angularDiscriminant A B u`. -/
@[simp, grind =]
theorem charDiscriminant_add_smul_eq_angularDiscriminant
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    charDiscriminant (A + u • B) = angularDiscriminant A B u := by
  rw [charDiscriminant_def, trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]

/-- For $u \in \mathbb{R}$, $\Delta(u) < 0$ iff $A + u B$ has a nonreal complex eigenvalue. -/
theorem angularDiscriminant_lt_zero_iff_hasComplexEigenvalue
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularDiscriminant A B u < 0 ↔ HasComplexEigenvalue (A + u • B) := by
  rw [hasComplexEigenvalue_iff, trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]

/-- Equivalence between $\exists u, \Delta(u) < 0$ and $\exists u$, `HasComplexEigenvalue` of
$A + u B$. -/
theorem exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ u : ℝ, angularDiscriminant A B u < 0) ↔ ∃ u : ℝ, HasComplexEigenvalue (A + u • B) :=
  exists_congr (angularDiscriminant_lt_zero_iff_hasComplexEigenvalue A B)

/-! ### 2. Quadratic polynomial expansion of $\Delta(u)$ and commutator discriminant -/

/-- Leading coefficient $\alpha = \mathrm{tr}(B)^2 - 4 \det(B)$ of $\Delta(u)$. -/
def quadAlpha (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := B.trace ^ 2 - 4 * B.det

/-- Definitional expansion of `quadAlpha`. -/
theorem quadAlpha_def (B : Matrix (Fin 2) (Fin 2) ℝ) : quadAlpha B = B.trace ^ 2 - 4 * B.det := rfl

/-- Linear coefficient $\beta = 2 (2 \mathrm{tr}(A B) - \mathrm{tr}(A) \mathrm{tr}(B))$ of
$\Delta(u)$. -/
def quadBeta (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 2 * (2 * (A * B).trace - A.trace * B.trace)

/-- Definitional expansion of `quadBeta`. -/
theorem quadBeta_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    quadBeta A B = 2 * (2 * (A * B).trace - A.trace * B.trace) := rfl

/-- Constant coefficient $\gamma = \mathrm{tr}(A)^2 - 4 \det(A)$ of $\Delta(u)$. -/
def quadGamma (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A.trace ^ 2 - 4 * A.det

/-- Definitional expansion of `quadGamma`. -/
theorem quadGamma_def (A : Matrix (Fin 2) (Fin 2) ℝ) : quadGamma A = A.trace ^ 2 - 4 * A.det := rfl

/-- Quadratic expansion $\Delta(u) = \alpha u^2 + \beta u + \gamma$ of `angularDiscriminant`. -/
theorem angularDiscriminant_eq_quad (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularDiscriminant A B u = quadAlpha B * u ^ 2 + quadBeta A B * u + quadGamma A := by
  rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, det_add_smul_eq, quadAlpha_def, quadBeta_def, quadGamma_def]
  ring

/-- Vanishing criterion $\beta = 0 \iff 2 \mathrm{tr}(A B) = \mathrm{tr}(A) \mathrm{tr}(B)$. -/
theorem quadBeta_eq_zero_iff (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    quadBeta A B = 0 ↔ 2 * (A * B).trace = A.trace * B.trace := by
  rw [quadBeta_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Adjugate-trace vanishing criterion $\beta = 0 \iff \mathrm{tr}(\mathrm{adj}(A) B) =
\mathrm{tr}(A B)$. -/
theorem quadBeta_eq_zero_iff_trace_adjugate_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    quadBeta A B = 0 ↔ (A.adjugate * B).trace = (A * B).trace := by
  rw [quadBeta_eq_zero_iff, trace_adjugate_mul_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Planar commutator determinant expansion
$\det[A, B] = 2 \det(A B) - \mathrm{tr}(A B)^2 + \mathrm{tr}(A^2 B^2)$ on
$\mathfrak{gl}(2, \mathbb{R})$. -/
theorem det_lie_eq_two_det_sub_trace_sq_add_trace_sq_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ⁅A, B⁆.det = 2 * (A * B).det - (A * B).trace ^ 2 + (A ^ 2 * B ^ 2).trace := by
  have hbr : ⁅A, B⁆ = A * B + (-1 : ℝ) • (B * A) := by
    rw [LieRing.of_associative_ring_bracket, neg_one_smul, sub_eq_add_neg]
  have htr_comm : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
  have hdet_comm : (B * A).det = (A * B).det := by rw [Matrix.det_mul, Matrix.det_mul, mul_comm]
  have htr_sq : ((A * B) * (B * A)).trace = (A ^ 2 * B ^ 2).trace := by
    calc ((A * B) * (B * A)).trace
      _ = (A * (B * (B * A))).trace := by simp only [Matrix.mul_assoc]
      _ = ((B * (B * A)) * A).trace := Matrix.trace_mul_comm A _
      _ = (B ^ 2 * A ^ 2).trace := by simp only [sq, Matrix.mul_assoc]
      _ = (A ^ 2 * B ^ 2).trace := Matrix.trace_mul_comm (B ^ 2) (A ^ 2)
  rw [hbr, det_add_smul_eq, htr_comm, hdet_comm, htr_sq]; ring

/-- Planar Cayley–Hamilton trace expansion of $\mathrm{tr}(A^2 B^2)$. -/
theorem trace_sq_mul_sq_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A ^ 2 * B ^ 2).trace = A.trace * B.trace * (A * B).trace - A.trace ^ 2 * B.det -
      B.trace ^ 2 * A.det + 2 * (A * B).det := by
  rw [cayley_hamilton_fin_two A, cayley_hamilton_fin_two B]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.det_mul]
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 by simp [Matrix.trace]]; ring

/-- Discriminant identity $\beta^2 - 4 \alpha \gamma = -16 \det[A, B]$ for $\Delta(u) = \alpha u^2 +
\beta u + \gamma$. -/
theorem quadBeta_sq_sub_four_quadAlpha_quadGamma (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    quadBeta A B ^ 2 - 4 * quadAlpha B * quadGamma A = -16 * ⁅A, B⁆.det := by
  rw [det_lie_eq_two_det_sub_trace_sq_add_trace_sq_mul, trace_sq_mul_sq_eq,
    quadAlpha_def, quadBeta_def, quadGamma_def, Matrix.det_mul]; ring

/-- Vertex square completion of $\Delta(u) = \alpha u^2 + \beta u + \gamma$ when $\alpha \neq 0$. -/
theorem angularDiscriminant_complete_sq {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hα : quadAlpha B ≠ 0) (u : ℝ) :
    angularDiscriminant A B u = quadAlpha B * ((u + quadBeta A B / (2 * quadAlpha B)) ^ 2 -
      (quadBeta A B ^ 2 - 4 * quadAlpha B * quadGamma A) / (4 * quadAlpha B ^ 2)) := by
  rw [angularDiscriminant_eq_quad]; field_simp [hα]; ring

/-- Critical value $\Delta(-\beta / (2 \alpha)) = 4 \det[A, B] / \alpha$ when $\alpha \neq 0$. -/
theorem angularDiscriminant_vertex_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} (hα : quadAlpha B ≠ 0) :
    angularDiscriminant A B (-quadBeta A B / (2 * quadAlpha B)) =
      4 * ⁅A, B⁆.det / quadAlpha B := by
  rw [angularDiscriminant_complete_sq hα, quadBeta_sq_sub_four_quadAlpha_quadGamma]
  field_simp [hα]; ring

private lemma angularDiscriminant_sub_vertex {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hα : quadAlpha B ≠ 0) (u : ℝ) :
    angularDiscriminant A B u - 4 * ⁅A, B⁆.det / quadAlpha B =
      quadAlpha B * (u + quadBeta A B / (2 * quadAlpha B)) ^ 2 := by
  rw [angularDiscriminant_complete_sq hα, quadBeta_sq_sub_four_quadAlpha_quadGamma]
  field_simp [hα]; ring

/-- Global maximum property of the vertex value $4 \det[A, B] / \alpha$ when $\alpha < 0$. -/
theorem angularDiscriminant_le_vertex_of_quadAlpha_neg {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hα : quadAlpha B < 0) (u : ℝ) :
    angularDiscriminant A B u ≤ 4 * ⁅A, B⁆.det / quadAlpha B := by
  linarith [angularDiscriminant_sub_vertex (A := A) hα.ne u,
    mul_nonpos_of_nonpos_of_nonneg hα.le (sq_nonneg (u + quadBeta A B / (2 * quadAlpha B)))]

/-- Global minimum property of the vertex value $4 \det[A, B] / \alpha$ when $0 < \alpha$. -/
theorem vertex_le_angularDiscriminant_of_quadAlpha_pos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hα : 0 < quadAlpha B) (u : ℝ) :
    4 * ⁅A, B⁆.det / quadAlpha B ≤ angularDiscriminant A B u := by
  linarith [angularDiscriminant_sub_vertex (A := A) hα.ne' u,
    mul_nonneg hα.le (sq_nonneg (u + quadBeta A B / (2 * quadAlpha B)))]

/-! ### 3. Projective controllability characterization on $\mathbb{P}^1$ and Example 3.1 -/

private lemma mul_colPair (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    M * colPair u v = colPair (M *ᵥ u) (M *ᵥ v) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [colPair_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma colPair_mul (u v : Fin 2 → ℝ) (a b c d : ℝ) :
    colPair u v * Matrix.of ![![a, b], ![c, d]] = colPair (a • u + c • v) (b • u + d • v) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [colPair_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma conj_mem_forwardPropagatorSubmonoid (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    {A B M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ forwardPropagatorSubmonoid A B) :
    U⁻¹.val * M * U.val ∈
      forwardPropagatorSubmonoid (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val) := by
  refine Submonoid.closure_induction (fun X ⟨s, hs, c, hX⟩ ↦ ?_) ?_ (fun X Y _ _ hX hY ↦ ?_) hM
  · subst hX
    have hlin : U⁻¹.val * (s • (A + c • B)) * U.val =
        s • (U⁻¹.val * A * U.val + c • (U⁻¹.val * B * U.val)) := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [← Matrix.exp_units_conj' U (s • (A + c • B)), hlin]
    exact exp_smul_mem_forwardPropagatorSubmonoid hs c
  · rw [mul_one, Units.inv_mul]; exact (forwardPropagatorSubmonoid _ _).one_mem
  · have hmul : U⁻¹.val * (X * Y) * U.val = (U⁻¹.val * X * U.val) * (U⁻¹.val * Y * U.val) := by
      calc U⁻¹.val * (X * Y) * U.val
        _ = U⁻¹.val * X * (U.val * U⁻¹.val) * Y * U.val := by
          rw [Units.mul_inv, mul_one]; simp only [Matrix.mul_assoc]
        _ = (U⁻¹.val * X * U.val) * (U⁻¹.val * Y * U.val) := by simp only [Matrix.mul_assoc]
    rw [hmul]; exact (forwardPropagatorSubmonoid _ _).mul_mem hX hY

private lemma isProjectiveControllable_of_conj_units (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsProjectiveControllable A B) :
    IsProjectiveControllable (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val) := by
  rw [isProjectiveControllable_iff_forwardPropagatorSubmonoid] at h ⊢
  intro x₀ y hx₀ hy
  have hne : ∀ {z : Fin 2 → ℝ}, z ≠ 0 → U.val *ᵥ z ≠ 0 := fun hz h0 ↦ hz <| by
    simpa [Matrix.mulVec_mulVec, Units.inv_mul] using congrArg (U⁻¹.val *ᵥ ·) h0
  obtain ⟨M, hM, c, hc, hMy⟩ := h (U.val *ᵥ x₀) (U.val *ᵥ y) (hne hx₀) (hne hy)
  refine ⟨U⁻¹.val * M * U.val, conj_mem_forwardPropagatorSubmonoid U hM, c, hc, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMy, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Similarity invariance of `IsProjectiveControllable` under conjugation in
$\mathrm{GL}(2, \mathbb{R})$. -/
theorem isProjectiveControllable_conj_units (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProjectiveControllable (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val) ↔
      IsProjectiveControllable A B :=
  ⟨fun h ↦ by simpa [Matrix.mul_assoc] using isProjectiveControllable_of_conj_units U⁻¹ h,
    isProjectiveControllable_of_conj_units U⟩

private lemma unitNorm_sq_add_sq {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ((euclidNorm x)⁻¹ • x) 0 ^ 2 + ((euclidNorm x)⁻¹ • x) 1 ^ 2 = 1 := by
  have hr : euclidNorm x ≠ 0 := (euclidNorm_pos_iff.mpr hx).ne'
  rw [show ((euclidNorm x)⁻¹ • x) 0 ^ 2 + ((euclidNorm x)⁻¹ • x) 1 ^ 2 =
      (euclidNorm x)⁻¹ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by simp; ring,
    ← euclidNorm_sq x, ← mul_pow, inv_mul_cancel₀ hr, one_pow]

private lemma isProjectiveControllable_of_rotScaleMatrix {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ σ ω : ℝ} (hω : 0 < ω) (hrot : A + u₀ • B = rotScaleMatrix σ ω) :
    IsProjectiveControllable A B := by
  rw [isProjectiveControllable_iff_forwardPropagatorSubmonoid]
  intro x₀ y hx₀ hy
  let r₀ : ℝ := euclidNorm x₀; let r₁ : ℝ := euclidNorm y
  have hr₀_pos : 0 < r₀ := euclidNorm_pos_iff.mpr hx₀
  have hr₁_pos : 0 < r₁ := euclidNorm_pos_iff.mpr hy
  let s₀ : Fin 2 → ℝ := r₀⁻¹ • x₀; let s₁ : Fin 2 → ℝ := r₁⁻¹ • y
  have hs₀ : s₀ 0 ^ 2 + s₀ 1 ^ 2 = 1 := unitNorm_sq_add_sq hx₀
  have hs₁ : s₁ 0 ^ 2 + s₁ 1 ^ 2 = 1 := unitNorm_sq_add_sq hy
  let f : ℝ → ℝ := fun θ ↦
    (Real.cos θ * s₀ 0 - Real.sin θ * s₀ 1) * s₁ 1 -
      (Real.sin θ * s₀ 0 + Real.cos θ * s₀ 1) * s₁ 0
  have hf_cont : Continuous f :=
    ((Real.continuous_cos.mul continuous_const).sub
        (Real.continuous_sin.mul continuous_const)).mul continuous_const |>.sub
      (((Real.continuous_sin.mul continuous_const).add
        (Real.continuous_cos.mul continuous_const)).mul continuous_const)
  have hf_pi : f Real.pi = -f 0 := by simp [f]; ring
  obtain ⟨θ, hθ_mem, hfθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ = 0 :=
    (le_total (f 0) 0).elim
      (fun hf0 ↦ intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
        ⟨hf0, by linarith [hf_pi]⟩)
      (fun hf0 ↦ intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn
        ⟨by linarith [hf_pi], hf0⟩)
  let w : Fin 2 → ℝ :=
    ![Real.cos θ * s₀ 0 - Real.sin θ * s₀ 1, Real.sin θ * s₀ 0 + Real.cos θ * s₀ 1]
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hs₀ + Real.cos_sq_add_sin_sq θ
  let κ : ℝ := w 0 * s₁ 0 + w 1 * s₁ 1
  have hfθ' : w 0 * s₁ 1 - w 1 * s₁ 0 = 0 := hfθ
  have hκ_ne : κ ≠ 0 := fun h0 ↦ by
    have hid : κ ^ 2 + (w 0 * s₁ 1 - w 1 * s₁ 0) ^ 2 =
        (w 0 ^ 2 + w 1 ^ 2) * (s₁ 0 ^ 2 + s₁ 1 ^ 2) := by dsimp [κ]; ring
    nlinarith [hw_sq, hs₁, h0]
  have hw_eq : w = κ • s₁ := by
    ext i; fin_cases i
    · change w 0 = κ * s₁ 0; dsimp only [κ]; linear_combination -w 0 * hs₁ + s₁ 1 * hfθ'
    · change w 1 = κ * s₁ 1; dsimp only [κ]; linear_combination -w 1 * hs₁ - s₁ 0 * hfθ'
  let T : ℝ := θ / ω
  have hT_nonneg : 0 ≤ T := div_nonneg hθ_mem.1 hω.le
  refine ⟨NormedSpace.exp (T • (A + u₀ • B)),
    exp_smul_mem_forwardPropagatorSubmonoid hT_nonneg u₀,
    Real.exp (σ * T) * r₀ * κ * r₁⁻¹,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hr₀_pos.ne') hκ_ne)
      (inv_ne_zero hr₁_pos.ne'), ?_⟩
  have hx₀_eq : x₀ = r₀ • s₀ := by dsimp [s₀]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
  rw [hrot, exp_smul_rotScaleMatrix, mul_div_cancel₀ θ hω.ne', hx₀_eq, Matrix.mulVec_smul,
    Matrix.smul_mulVec]
  have hrot_s₀ : Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] *ᵥ s₀ = w := by
    ext i; fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hrot_s₀, hw_eq]; ext i; simp only [s₁, Pi.smul_apply, smul_eq_mul]; ring

private lemma exists_neg_quad_of_quadAlpha_neg {α β γ : ℝ} (hα : α < 0) :
    ∃ u : ℝ, α * u ^ 2 + β * u + γ < 0 := by
  let u₀ : ℝ := (|γ| + 1) / (-α) + 1
  have hneg_pos : 0 < -α := neg_pos.mpr hα
  have hu₀_ge : 1 ≤ u₀ := by
    dsimp [u₀]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ |γ| + 1) hneg_pos.le]
  have hmul : (-α) * u₀ = (|γ| + 1) + (-α) := by dsimp [u₀]; field_simp [hα.ne]; ring
  have hsum_neg : (α * u₀ ^ 2 + β * u₀ + γ) + (α * (-u₀) ^ 2 + β * (-u₀) + γ) < 0 := by
    have h1 : (-α) * u₀ ≤ (-α) * u₀ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hneg_pos.le
    nlinarith [le_abs_self γ]
  by_contra hall; push Not at hall; linarith [hall u₀, hall (-u₀)]

private lemma not_isProjectiveControllable_of_offDiag_nonneg {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA01 : 0 ≤ A 0 1) (hA10 : 0 ≤ A 1 0) (hB01 : B 0 1 = 0) (hB10 : B 1 0 = 0) :
    ¬ IsProjectiveControllable A B := fun hctrl ↦ by
  have hmon_nonneg : ∀ M ∈ forwardPropagatorSubmonoid A B, ∀ i j : Fin 2, 0 ≤ M i j := fun M hM ↦
    Submonoid.closure_induction
      (fun _ ⟨s, hs, c, hX⟩ i j ↦ hX ▸ exp_smul_nonneg_of_offDiag_nonneg
        (by simp [hB01, hA01]) (by simp [hB10, hA10]) hs i j)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun X Y _ _ hX hY i j ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        exact add_nonneg (mul_nonneg (hX i 0) (hY 0 j)) (mul_nonneg (hX i 1) (hY 1 j))) hM
  obtain ⟨M, hM, c, hc, hMy⟩ := (isProjectiveControllable_iff_forwardPropagatorSubmonoid A B).mp
    hctrl ![1, 1] ![1, -1] (fun h ↦ one_ne_zero (congrFun h 0)) (fun h ↦ one_ne_zero (congrFun h 0))
  have h0 : M 0 0 + M 0 1 = c := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMy 0
  have h1 : M 1 0 + M 1 1 = -c := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMy 1
  exact hc (by linarith [hmon_nonneg M hM 0 0, hmon_nonneg M hM 0 1,
    hmon_nonneg M hM 1 0, hmon_nonneg M hM 1 1])

private lemma not_isProjectiveControllable_of_quadAlpha_pos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hα : 0 < quadAlpha B) (hall : ∀ u : ℝ, 0 ≤ angularDiscriminant A B u) :
    ¬ IsProjectiveControllable A B := by
  obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ :=
    (hasTwoDistinctRealEigenvalues_def B).mp ((hasTwoDistinctRealEigenvalues_iff B).mpr hα)
  obtain ⟨v₁, hv₁_ne, hv₁_eq⟩ := exists_mulVec_eq_smul_of_hasEigenvalue hr₁
  obtain ⟨v₂, hv₂_ne, hv₂_eq⟩ := exists_mulVec_eq_smul_of_hasEigenvalue hr₂
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := colPair v₁ v₂
  have hPdet : Pmat.det ≠ 0 := fun hdet ↦ by
    rw [det_colPair] at hdet
    have hkill : ∀ {c₁ c₂ : ℝ}, c₁ • v₁ - c₂ • v₂ = 0 → c₁ = 0 := fun {c₁ c₂} hw ↦ by
      have hB : (c₁ * (r₁ - r₂)) • v₁ = 0 := by
        calc (c₁ * (r₁ - r₂)) • v₁
          _ = B *ᵥ (c₁ • v₁ - c₂ • v₂) - r₂ • (c₁ • v₁ - c₂ • v₂) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁_eq, hv₂_eq]
            ext i; simp; ring
          _ = 0 := by rw [hw, Matrix.mulVec_zero, smul_zero, sub_self]
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hB).resolve_right hv₁_ne)).resolve_right
        (sub_ne_zero.mpr hne)
    have hv₂0 : v₂ 0 = 0 := hkill (c₂ := v₁ 0) (by ext i; fin_cases i <;> simp <;> linarith)
    have hv₂1 : v₂ 1 = 0 := hkill (c₂ := v₁ 1) (by ext i; fin_cases i <;> simp <;> linarith)
    exact hv₂_ne (by ext i; fin_cases i <;> simp [hv₂0, hv₂1])
  let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det Pmat).mpr (Ne.isUnit hPdet)).unit
  have hBP : B * Pmat = Pmat * Matrix.of ![![r₁, 0], ![0, r₂]] := by
    rw [mul_colPair, colPair_mul, hv₁_eq, hv₂_eq]; simp
  let A' : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * A * P.val
  let B' : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * B * P.val
  have hB'_eq : B' = Matrix.of ![![r₁, 0], ![0, r₂]] := by
    dsimp [B']; rw [mul_assoc, show P.val = Pmat from rfl, hBP, ← show P.val = Pmat from rfl,
      ← mul_assoc, Units.inv_mul, one_mul]
  have hdisc_A' : ∀ u : ℝ,
      0 ≤ ((A' 0 0 - A' 1 1) + u * (r₁ - r₂)) ^ 2 + 4 * A' 0 1 * A' 1 0 := fun u ↦ by
    have hconj : P⁻¹.val * (A + u • B) * P.val = A' + u • B' := by
      dsimp [A', B']; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hu := hall u
    rw [← charDiscriminant_add_smul_eq_angularDiscriminant,
      ← charDiscriminant_conj_units P (A + u • B), hconj, hB'_eq, charDiscriminant_def] at hu
    have hexp : (A' + u • Matrix.of ![![r₁, 0], ![0, r₂]]).trace ^ 2 -
        4 * (A' + u • Matrix.of ![![r₁, 0], ![0, r₂]]).det =
        ((A' 0 0 - A' 1 1) + u * (r₁ - r₂)) ^ 2 + 4 * A' 0 1 * A' 1 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    linarith
  have hprod_nonneg : 0 ≤ A' 0 1 * A' 1 0 := by
    have hspec := hdisc_A' (-(A' 0 0 - A' 1 1) / (r₁ - r₂))
    rw [show (A' 0 0 - A' 1 1) + -(A' 0 0 - A' 1 1) / (r₁ - r₂) * (r₁ - r₂) = 0 by
      field_simp [sub_ne_zero.mpr hne]; ring] at hspec
    linarith
  have hcases : (0 ≤ A' 0 1 ∧ 0 ≤ A' 1 0) ∨ (A' 0 1 ≤ 0 ∧ A' 1 0 ≤ 0) := by
    rcases le_total 0 (A' 0 1) with ha₂ | ha₂ <;> rcases le_total 0 (A' 1 0) with ha₃ | ha₃
    · exact Or.inl ⟨ha₂, ha₃⟩
    · exact (eq_or_lt_of_le ha₂).elim (fun h0 ↦ Or.inr ⟨h0.symm.le, ha₃⟩)
        (fun _ ↦ Or.inl ⟨ha₂, by nlinarith⟩)
    · exact (eq_or_lt_of_le ha₃).elim (fun h0 ↦ Or.inr ⟨ha₂, h0.symm.le⟩)
        (fun _ ↦ Or.inl ⟨by nlinarith, ha₃⟩)
    · exact Or.inr ⟨ha₂, ha₃⟩
  rw [← isProjectiveControllable_conj_units P A B]
  rcases hcases with ⟨h01, h10⟩ | ⟨h01, h10⟩
  · exact not_isProjectiveControllable_of_offDiag_nonneg h01 h10
      (by change B' 0 1 = 0; rw [hB'_eq]; rfl) (by change B' 1 0 = 0; rw [hB'_eq]; rfl)
  · let Dmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    have hD_sq : Dmat * Dmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dmat, Matrix.mul_apply, Fin.sum_univ_two]
    let D : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨Dmat, Dmat, hD_sq, hD_sq⟩
    rw [← isProjectiveControllable_conj_units D A' B']
    refine not_isProjectiveControllable_of_offDiag_nonneg ?_ ?_
      (by change (Dmat * B' * Dmat) 0 1 = 0; simp [Dmat, hB'_eq, Matrix.mul_apply])
      (by change (Dmat * B' * Dmat) 1 0 = 0; simp [Dmat, hB'_eq, Matrix.mul_apply])
    · change 0 ≤ (Dmat * A' * Dmat) 0 1
      simp only [Dmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · change 0 ≤ (Dmat * A' * Dmat) 1 0
      simp only [Dmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

private lemma quadBeta_conj_units (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    quadBeta (U⁻¹.val * A * U.val) (U⁻¹.val * B * U.val) = quadBeta A B := by
  have htr : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, (U⁻¹.val * X * U.val).trace = X.trace := fun X ↦ by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  have hmul : (U⁻¹.val * A * U.val) * (U⁻¹.val * B * U.val) = U⁻¹.val * (A * B) * U.val := by
    calc (U⁻¹.val * A * U.val) * (U⁻¹.val * B * U.val)
      _ = U⁻¹.val * A * (U.val * U⁻¹.val) * B * U.val := by simp only [Matrix.mul_assoc]
      _ = U⁻¹.val * (A * B) * U.val := by
        rw [Units.mul_inv, mul_one]; simp only [Matrix.mul_assoc]
  rw [quadBeta_def, quadBeta_def, htr A, htr B, hmul, htr (A * B)]

private lemma exists_common_eigenvector_of_quadAlpha_eq_zero_of_quadBeta_eq_zero
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hα : quadAlpha B = 0) (hβ : quadBeta A B = 0)
    (hγ : 0 ≤ quadGamma A) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (∃ rA : ℝ, A *ᵥ v = rA • v) ∧ (∃ rB : ℝ, B *ᵥ v = rB • v) := by
  let b₀ : ℝ := B.trace / 2; let N : Matrix (Fin 2) (Fin 2) ℝ := B - b₀ • 1
  by_cases hN : N = 0
  · obtain ⟨v, hv_ne, hvA⟩ := exists_mulVec_eq_smul_of_hasEigenvalue
      (hasEigenvalue_of_discriminant_nonneg hγ).1
    exact ⟨v, hv_ne, ⟨_, hvA⟩,
      ⟨b₀, by rw [sub_eq_zero.mp hN, Matrix.smul_mulVec, Matrix.one_mulVec]⟩⟩
  · have hN_tr : N.trace = 0 := by simp [N, b₀, Matrix.trace, Fin.sum_univ_two]; ring
    have hN_det : N.det = 0 := by
      have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace]
      rw [show N = B + (-b₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [N, sub_eq_add_neg],
        det_add_smul_eq, htr1, mul_one, Matrix.det_one]
      dsimp [b₀]; rw [quadAlpha_def] at hα; linarith
    have hN_sq : N ^ 2 = 0 := by
      rw [cayley_hamilton_fin_two N, hN_tr, hN_det, zero_smul, zero_smul, sub_self]
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin 2, N i₀ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hN (Matrix.ext hall)
    let w : Fin 2 → ℝ := Pi.single j₀ 1; let v : Fin 2 → ℝ := N *ᵥ w
    have hv_ne : v ≠ 0 := fun hv0 ↦ hij₀ (by simpa [v, w] using congrFun hv0 i₀)
    have hNv : N *ᵥ v = 0 := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, ← sq, hN_sq, Matrix.zero_mulVec]
    have hB_eq : B = N + b₀ • 1 := by simp [N]
    have hBv : B *ᵥ v = b₀ • v := by
      rw [hB_eq, Matrix.add_mulVec, hNv, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
    let Pmat : Matrix (Fin 2) (Fin 2) ℝ := colPair v w
    have hPdet : Pmat.det ≠ 0 := fun hdet ↦ by
      rw [det_colPair] at hdet
      have hcol : ∀ {c : ℝ}, v = c • w → False := fun {c} hvw ↦ by
        have h0 : c • v = 0 := by
          rw [← Matrix.mulVec_smul N c w, ← hvw, hNv]
        exact hv_ne (by rw [hvw, (smul_eq_zero.mp h0).resolve_right hv_ne, zero_smul])
      fin_cases j₀
      · exact hcol (c := v 0) (by
          have hv1 : v 1 = 0 := by simpa [w] using hdet
          ext i; fin_cases i <;> simp [w, hv1])
      · exact hcol (c := v 1) (by
          have hv0 : v 0 = 0 := by simpa [w] using hdet
          ext i; fin_cases i <;> simp [w, hv0])
    let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      ((Matrix.isUnit_iff_isUnit_det Pmat).mpr (Ne.isUnit hPdet)).unit
    have hBP : B * Pmat = Pmat * Matrix.of ![![b₀, 1], ![0, b₀]] := by
      have hBw : B *ᵥ w = v + b₀ • w := by
        rw [hB_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [mul_colPair, colPair_mul, hBv, hBw]; simp
    let A' : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * A * P.val
    let B' : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹.val * B * P.val
    have hB'_eq : B' = Matrix.of ![![b₀, 1], ![0, b₀]] := by
      dsimp [B']; rw [mul_assoc, show P.val = Pmat from rfl, hBP, ← show P.val = Pmat from rfl,
        ← mul_assoc, Units.inv_mul, one_mul]
    have hA'10 : A' 1 0 = 0 := by
      have hβ' : quadBeta A' B' = 0 := (quadBeta_conj_units P A B).trans hβ
      rw [hB'_eq, quadBeta_def] at hβ'
      have hexp : 2 * (2 * (A' * Matrix.of ![![b₀, 1], ![0, b₀]]).trace -
          A'.trace * (Matrix.of ![![b₀, 1], ![0, b₀]]).trace) = 4 * A' 1 0 := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring
      linarith
    have hPe0 : P.val *ᵥ ![1, 0] = v := by
      ext i; fin_cases i <;> simp [show P.val = Pmat from rfl, Pmat, colPair_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    have hA'e0 : A' *ᵥ ![1, 0] = (A' 0 0) • ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA'10]
    have hPA' : A * P.val = P.val * A' := by
      dsimp [A']; rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    exact ⟨v, hv_ne, ⟨A' 0 0, by
      rw [← hPe0, Matrix.mulVec_mulVec, hPA', ← Matrix.mulVec_mulVec, hA'e0, Matrix.mulVec_smul]⟩,
      ⟨b₀, hBv⟩⟩

private lemma exists_common_eigenvector_of_forall_nonneg_of_ctrl
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hctrl : IsProjectiveControllable A B)
    (hnot : ∀ u : ℝ, 0 ≤ angularDiscriminant A B u) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (∃ rA : ℝ, A *ᵥ v = rA • v) ∧ (∃ rB : ℝ, B *ᵥ v = rB • v) := by
  have hquad : ∀ u : ℝ, 0 ≤ quadAlpha B * u ^ 2 + quadBeta A B * u + quadGamma A := fun u ↦ by
    rw [← angularDiscriminant_eq_quad]; exact hnot u
  rcases lt_trichotomy (quadAlpha B) 0 with hα_neg | hα_zero | hα_pos
  · obtain ⟨u, hu⟩ := exists_neg_quad_of_quadAlpha_neg (β := quadBeta A B) (γ := quadGamma A) hα_neg
    linarith [hquad u]
  · have hγ : 0 ≤ quadGamma A := by simpa [hα_zero] using hquad 0
    have hβ : quadBeta A B = 0 := by
      by_contra hβ_ne
      have hu := hquad (-(quadGamma A + 1) / quadBeta A B)
      rw [hα_zero, zero_mul, zero_add, show quadBeta A B * (-(quadGamma A + 1) / quadBeta A B) +
          quadGamma A = -1 by field_simp [hβ_ne]; ring] at hu
      linarith
    exact exists_common_eigenvector_of_quadAlpha_eq_zero_of_quadBeta_eq_zero hα_zero hβ hγ
  · exact False.elim (not_isProjectiveControllable_of_quadAlpha_pos hα_pos hnot hctrl)

private lemma exp_smul_mulVec_of_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {v : Fin 2 → ℝ}
    {r : ℝ} (hMv : M *ᵥ v = r • v) (s : ℝ) :
    NormedSpace.exp (s • M) *ᵥ v = Real.exp (s * r) • v := by
  let φ : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (t * r) • v
  have htraj : IsBilinearTrajectory M 0 (Function.const ℝ 0) v φ := by
    rw [isBilinearTrajectory_def]
    refine ⟨by simp [φ],
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul continuous_const,
      fun a b c _ t _ ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    have hd : HasDerivAt (fun τ ↦ Real.exp (τ * r) * v i) ((Real.exp (t * r) * r) * v i) t :=
      (((hasDerivAt_id' t).mul_const r).exp.congr_deriv (by ring)).mul_const (v i)
    refine hd.congr_deriv ?_
    have hMi : (M *ᵥ v) i = r * v i := by simpa using congrFun hMv i
    simp only [φ, smul_zero, add_zero, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMi]; ring
  have heq := congrFun
    (eq_bilinearTrajectory_of_isBilinearTrajectory (const_mem_admissibleControls 0) htraj) s
  rw [bilinearTrajectory_const, zero_smul, add_zero] at heq; exact heq.symm

private lemma not_isProjectiveControllable_of_common_eigenvector {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {v : Fin 2 → ℝ} (hv : v ≠ 0) {rA rB : ℝ} (hA : A *ᵥ v = rA • v) (hB : B *ᵥ v = rB • v) :
    ¬ IsProjectiveControllable A B := by
  intro hctrl
  let L : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {v}
  have hinv : ∀ M ∈ forwardPropagatorSubmonoid A B, ∀ z ∈ L, M *ᵥ z ∈ L := by
    intro M hM
    refine Submonoid.closure_induction (fun X hX z hz ↦ ?_) (fun z hz ↦ by simpa using hz)
      (fun X Y _ _ hX hY z hz ↦ by rw [← Matrix.mulVec_mulVec]; exact hX _ (hY z hz)) hM
    rcases hX with ⟨s, _, c, rfl⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hABv : (A + c • B) *ᵥ v = (rA + c * rB) • v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hA, hB, add_smul, smul_smul]
    rw [Matrix.mulVec_smul, exp_smul_mulVec_of_eigenvector hABv s, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    nlinarith [euclidNorm_pos_iff.mpr hv, euclidNorm_sq v]
  let y : Fin 2 → ℝ := ![-v 1, v 0]
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hv1 : v 1 = 0 := by simpa [y] using congrFun hy0 0
    have hv0 : v 0 = 0 := by simpa [y] using congrFun hy0 1
    linarith [hv_sq, show v 0 ^ 2 + v 1 ^ 2 = 0 by simp [hv0, hv1]]
  obtain ⟨M, hM, c, hc, hMy⟩ :=
    (isProjectiveControllable_iff_forwardPropagatorSubmonoid A B).mp hctrl v y hv hy_ne
  have hMv_mem : M *ᵥ v ∈ L := hinv M hM v (Submodule.subset_span (Set.mem_singleton v))
  rw [hMy] at hMv_mem
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hMv_mem
  have hk0 : k * v 0 = -(c * v 1) := by simpa [y] using congrFun hk 0
  have hk1 : k * v 1 = c * v 0 := by simpa [y] using congrFun hk 1
  have hc0 : c * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 1 * hk0 - v 0 * hk1
  exact hc ((mul_eq_zero.mp hc0).resolve_right hv_sq.ne')

private lemma not_satisfiesLARC_of_common_eigenvector {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {v : Fin 2 → ℝ} (hv : v ≠ 0) {rA rB : ℝ} (hA : A *ᵥ v = rA • v) (hB : B *ᵥ v = rB • v) :
    ¬ SatisfiesLARC A B := by
  intro hLARC
  let S : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {v}
  let Ksub : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Submodule.comap (mulVecEvalLinearMap v) S
  let K : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    { Ksub with
      lie_mem' := fun {X Y} hX hY ↦ by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hX
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hY
        simp only [mulVecEvalLinearMap_apply] at ha hb
        change ⁅X, Y⁆ *ᵥ v ∈ S
        have hcomm : ⁅X, Y⁆ *ᵥ v = 0 := by
          rw [LieRing.of_associative_ring_bracket, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, ← hb, ← ha, Matrix.mulVec_smul, Matrix.mulVec_smul, ← ha, ← hb,
            smul_smul, smul_smul, mul_comm b a, sub_self]
        rw [hcomm]; exact S.zero_mem }
  have hsys_le : (systemLieAlgebra A B).toSubmodule ≤ Ksub := by
    rw [systemLieAlgebra_eq_lieSpan_pair]
    exact (LieSubalgebra.lieSpan_le (K := K)).mpr fun M hM ↦ by
      rcases Set.mem_insert_iff.mp hM with rfl | hMB
      · exact Submodule.mem_span_singleton.mpr ⟨rA, hA.symm⟩
      · rw [Set.mem_singleton_iff.mp hMB]; exact Submodule.mem_span_singleton.mpr ⟨rB, hB.symm⟩
  have heval_le : lieEvalSubspace A B v ≤ S := by
    rw [lieEvalSubspace_def]
    exact (Submodule.map_mono hsys_le).trans (Submodule.map_comap_le _ _)
  have hfin_le : Module.finrank ℝ (lieEvalSubspace A B v) ≤ 1 :=
    (Submodule.finrank_mono heval_le).trans (by rw [finrank_span_singleton hv])
  have hfin2 : Module.finrank ℝ (lieEvalSubspace A B v) = 2 := (satisfiesLARC_def A B).mp hLARC v hv
  omega

/-- Unconditional characterization of projective controllability on $\mathbb{P}^1$:
`IsProjectiveControllable A B` holds iff there exists $u \in \mathbb{R}$ with $\Delta(u) < 0$. -/
theorem isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProjectiveControllable A B ↔ ∃ u : ℝ, angularDiscriminant A B u < 0 := by
  refine ⟨fun hctrl ↦ ?_, fun ⟨u₀, hu₀⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨v, hv, ⟨rA, hrA⟩, ⟨rB, hrB⟩⟩ :=
      exists_common_eigenvector_of_forall_nonneg_of_ctrl hctrl hnot
    exact not_isProjectiveControllable_of_common_eigenvector hv hrA hrB hctrl
  · have hdisc : (A + u₀ • B).trace ^ 2 - 4 * (A + u₀ • B).det < 0 := by
      rwa [trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]
    obtain ⟨P, hP⟩ := exists_units_conj_rotScaleMatrix hdisc
    have hω : 0 < Real.sqrt (-((A + u₀ • B).trace ^ 2 - 4 * (A + u₀ • B).det)) / 2 :=
      div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hdisc)) zero_lt_two
    have hconj : P⁻¹.val * A * P.val + u₀ • (P⁻¹.val * B * P.val) =
        P⁻¹.val * (A + u₀ • B) * P.val := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    exact (isProjectiveControllable_conj_units P A B).mp
      (isProjectiveControllable_of_rotScaleMatrix hω (hconj.trans hP))

/-- Characterization of projective controllability on $\mathbb{P}^1$ under `SatisfiesLARC A B`:
`IsProjectiveControllable A B` holds iff there exists $u \in \mathbb{R}$ with $\Delta(u) < 0$. -/
theorem isProjectiveControllable_iff_of_satisfiesLARC {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : SatisfiesLARC A B) :
    IsProjectiveControllable A B ↔ ∃ u : ℝ, angularDiscriminant A B u < 0 := by
  refine ⟨fun hctrl ↦ ?_,
    (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).mpr⟩
  by_contra hnot; push Not at hnot
  obtain ⟨v, hv, ⟨rA, hrA⟩, ⟨rB, hrB⟩⟩ :=
    exists_common_eigenvector_of_forall_nonneg_of_ctrl hctrl hnot
  exact not_satisfiesLARC_of_common_eigenvector hv hrA hrB hLARC

/-- Spectral characterization of projective controllability on $\mathbb{P}^1$:
`IsProjectiveControllable A B` iff some $A + u B$ has a nonreal complex eigenvalue. -/
theorem isProjectiveControllable_iff_exists_hasComplexEigenvalue
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProjectiveControllable A B ↔ ∃ u : ℝ, HasComplexEigenvalue (A + u • B) :=
  (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).trans
    (exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue A B)

/-- Spectral characterization of projective controllability under `SatisfiesLARC A B`:
`IsProjectiveControllable A B` iff some $A + u B$ has a nonreal complex eigenvalue. -/
theorem isProjectiveControllable_iff_exists_hasComplexEigenvalue_of_satisfiesLARC
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hLARC : SatisfiesLARC A B) :
    IsProjectiveControllable A B ↔ ∃ u : ℝ, HasComplexEigenvalue (A + u • B) :=
  (isProjectiveControllable_iff_of_satisfiesLARC hLARC).trans
    (exists_angularDiscriminant_lt_zero_iff_exists_hasComplexEigenvalue A B)

/-- Drift matrix $A = \begin{pmatrix} 2 & -1 \\ 0 & 1 \end{pmatrix}$ of the concrete projectively
controllable planar bilinear system. -/
def example31A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![0, 1]]

/-- Skew-symmetric control matrix $B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ paired with
`example31A`. -/
def example31B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

/-- Adjugate-product discriminant $\mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B) =
-7$ for `example31A` and `example31B`. -/
theorem example31_disc_adjugate_mul :
    (example31A.adjugate * example31B).trace ^ 2 - 4 * (example31A.adjugate * example31B).det =
      -7 := by
  norm_num [example31A, example31B, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- `(example31A, example31B)` satisfies `SatisfiesLARC`. -/
theorem example31_satisfiesLARC : SatisfiesLARC example31A example31B :=
  satisfiesLARC_of_adjugate_or_det_lie (Or.inl (by rw [example31_disc_adjugate_mul]; norm_num))

/-- Explicit quadratic formula $\Delta(u) = -4 u^2 + 4 u + 1$ for `(example31A, example31B)`. -/
theorem example31_angularDiscriminant (u : ℝ) :
    angularDiscriminant example31A example31B u = -4 * u ^ 2 + 4 * u + 1 := by
  rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]
  simp [example31A, example31B, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- Control-value locus $\Delta(u) < 0 \iff u < (1 - \sqrt{2}) / 2 \lor (1 + \sqrt{2}) / 2 < u$ for
`(example31A, example31B)`. -/
theorem example31_angularDiscriminant_lt_zero_iff (u : ℝ) :
    angularDiscriminant example31A example31B u < 0 ↔
      u < (1 - Real.sqrt 2) / 2 ∨ (1 + Real.sqrt 2) / 2 < u := by
  rw [example31_angularDiscriminant]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun hneg ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hmid; push Not at hmid
    nlinarith [mul_nonneg (show 0 ≤ 2 * u - 1 + Real.sqrt 2 by linarith [hmid.1])
      (show 0 ≤ Real.sqrt 2 - (2 * u - 1) by linarith [hmid.2])]
  · rcases hor with hlt | hgt
    · nlinarith [mul_pos (show 0 < -(2 * u - 1) - Real.sqrt 2 by linarith)
        (show 0 < -(2 * u - 1) + Real.sqrt 2 by linarith)]
    · nlinarith [mul_pos (show 0 < (2 * u - 1) - Real.sqrt 2 by linarith)
        (show 0 < (2 * u - 1) + Real.sqrt 2 by linarith)]

/-- The induced angular system of `(example31A, example31B)` is controllable on $\mathbb{P}^1$. -/
theorem example31_isProjectiveControllable : IsProjectiveControllable example31A example31B :=
  (isProjectiveControllable_iff_of_satisfiesLARC example31_satisfiesLARC).mpr
    ⟨2, by rw [example31_angularDiscriminant]; norm_num⟩

/-! ### 4. Classification of $\exists u, \Delta(u) < 0$ by $\det[A, B]$ and Example 3.2 -/

/-- Complete Lie-bracket and spectral classification of the existence of $u \in \mathbb{R}$ with
$\Delta(u) < 0$: either (1) $\det[A, B] < 0$, or (2) $\det[A, B] > 0$ and $B$ has a nonreal complex
eigenvalue, or (3) $\det[A, B] = 0$ and either (a) $B$ has a unique real eigenvalue,
$\mathrm{tr}(\mathrm{adj}(A) B) = \mathrm{tr}(A B)$, and $A$ has a nonreal complex eigenvalue, or
(b) $B$ or $A$ has a nonreal complex eigenvalue. -/
theorem exists_angularDiscriminant_lt_zero_iff_classification
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ u : ℝ, angularDiscriminant A B u < 0) ↔
      ⁅A, B⁆.det < 0 ∨
        (0 < ⁅A, B⁆.det ∧ HasComplexEigenvalue B) ∨
        (⁅A, B⁆.det = 0 ∧
          ((HasUniqueRealEigenvalue B ∧ (A.adjugate * B).trace = (A * B).trace ∧
              HasComplexEigenvalue A) ∨
            (HasComplexEigenvalue B ∨ HasComplexEigenvalue A))) := by
  have hdisc := quadBeta_sq_sub_four_quadAlpha_quadGamma A B
  have hex_of_B : HasComplexEigenvalue B → ∃ u : ℝ, angularDiscriminant A B u < 0 := fun hB ↦ by
    obtain ⟨u, hu⟩ := exists_neg_quad_of_quadAlpha_neg (β := quadBeta A B) (γ := quadGamma A)
      ((hasComplexEigenvalue_iff B).mp hB)
    exact ⟨u, by rwa [angularDiscriminant_eq_quad]⟩
  have hex_of_A : HasComplexEigenvalue A → ∃ u : ℝ, angularDiscriminant A B u < 0 := fun hA ↦ by
    have hγ : quadGamma A < 0 := (hasComplexEigenvalue_iff A).mp hA
    exact ⟨0, by rw [angularDiscriminant_eq_quad]; linarith⟩
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hclass ↦ ?_⟩
  · rcases lt_trichotomy ⁅A, B⁆.det 0 with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr (Or.inr ⟨heq, ?_⟩)
      rcases lt_trichotomy (quadAlpha B) 0 with hα_neg | hα_zero | hα_pos
      · exact Or.inr (Or.inl ((hasComplexEigenvalue_iff B).mpr hα_neg))
      · have hβ_zero : quadBeta A B = 0 := by
          rw [heq, hα_zero] at hdisc; exact sq_eq_zero_iff.mp (by linarith)
        have hγ_neg : quadGamma A < 0 := by
          rw [angularDiscriminant_eq_quad, hα_zero, hβ_zero] at hu; linarith
        exact Or.inl ⟨(hasUniqueRealEigenvalue_iff B).mpr hα_zero,
          (quadBeta_eq_zero_iff_trace_adjugate_mul A B).mp hβ_zero,
          (hasComplexEigenvalue_iff A).mpr hγ_neg⟩
      · have hge := vertex_le_angularDiscriminant_of_quadAlpha_pos (A := A) hα_pos u
        rw [heq] at hge; norm_num at hge; linarith
    · refine Or.inr (Or.inl ⟨hgt, (hasComplexEigenvalue_iff B).mpr ?_⟩)
      rcases lt_trichotomy (quadAlpha B) 0 with hα_neg | hα_zero | hα_pos
      · exact hα_neg
      · rw [hα_zero] at hdisc; nlinarith [sq_nonneg (quadBeta A B)]
      · have hge := vertex_le_angularDiscriminant_of_quadAlpha_pos (A := A) hα_pos u
        linarith [div_pos (show (0 : ℝ) < 4 * ⁅A, B⁆.det by linarith) hα_pos]
  · rcases hclass with hlt | ⟨_, hB_cplx⟩ | ⟨_, ⟨_, _, hA_cplx⟩ | (hB_cplx | hA_cplx)⟩
    · rcases lt_trichotomy (quadAlpha B) 0 with hα_neg | hα_zero | hα_pos
      · exact hex_of_B ((hasComplexEigenvalue_iff B).mpr hα_neg)
      · have hβ_ne : quadBeta A B ≠ 0 := fun hβ0 ↦ by rw [hα_zero, hβ0] at hdisc; linarith
        refine ⟨-(quadGamma A + 1) / quadBeta A B, ?_⟩
        rw [angularDiscriminant_eq_quad, hα_zero, zero_mul, zero_add,
          show quadBeta A B * (-(quadGamma A + 1) / quadBeta A B) + quadGamma A = -1 by
            field_simp [hβ_ne]; ring]
        norm_num
      · refine ⟨-quadBeta A B / (2 * quadAlpha B), ?_⟩
        rw [angularDiscriminant_vertex_eq hα_pos.ne']
        exact div_neg_of_neg_of_pos (by linarith) hα_pos
    · exact hex_of_B hB_cplx
    · exact hex_of_A hA_cplx
    · exact hex_of_B hB_cplx
    · exact hex_of_A hA_cplx

/-- Direct Lie-bracket and spectral classification of projective controllability on $\mathbb{P}^1$,
combining the angular-discriminant criterion with the commutator-determinant classification. -/
theorem isProjectiveControllable_iff_classification (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProjectiveControllable A B ↔
      ⁅A, B⁆.det < 0 ∨ (0 < ⁅A, B⁆.det ∧ HasComplexEigenvalue B) ∨
        (⁅A, B⁆.det = 0 ∧
          ((HasUniqueRealEigenvalue B ∧ (A.adjugate * B).trace = (A * B).trace ∧
              HasComplexEigenvalue A) ∨
            (HasComplexEigenvalue B ∨ HasComplexEigenvalue A))) :=
  (isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero A B).trans
    (exists_angularDiscriminant_lt_zero_iff_classification A B)

/-- Parametrized rotation-scaling drift matrix $A(a, b) = \begin{pmatrix} a & -b \\ b & a
\end{pmatrix}$ of the scalar-control planar bilinear system. -/
def example32A (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, -b], ![b, a]]

/-- Scalar control matrix $B(c) = \begin{pmatrix} c & 0 \\ 0 & c \end{pmatrix}$ paired with
`example32A a b`. -/
def example32B (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, 0], ![0, c]]

/-- Adjugate-product discriminant $\mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B) =
-4 (b c)^2$ for `example32A a b` and `example32B c`. -/
theorem example32_disc_adjugate_mul (a b c : ℝ) :
    ((example32A a b).adjugate * example32B c).trace ^ 2 -
        4 * ((example32A a b).adjugate * example32B c).det = -4 * (b * c) ^ 2 := by
  simp [example32A, example32B, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two]; ring

/-- For $b c \neq 0$, `(example32A a b, example32B c)` satisfies `SatisfiesLARC`. -/
theorem example32_satisfiesLARC {a b c : ℝ} (hbc : b * c ≠ 0) :
    SatisfiesLARC (example32A a b) (example32B c) :=
  satisfiesLARC_of_adjugate_or_det_lie <| Or.inl <| by
    rw [example32_disc_adjugate_mul]; linarith [sq_pos_of_ne_zero hbc]

/-- Constant angular discriminant $\Delta(u) = -4 b^2$ of `(example32A a b, example32B c)`. -/
theorem example32_angularDiscriminant (a b c u : ℝ) :
    angularDiscriminant (example32A a b) (example32B c) u = -4 * b ^ 2 := by
  rw [← trace_sq_sub_four_det_add_smul_eq_angularDiscriminant]
  simp [example32A, example32B, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- For $b c \neq 0$, `angularDiscriminant (example32A a b) (example32B c) u < 0` for all $u$. -/
theorem example32_angularDiscriminant_lt_zero {a b c : ℝ} (hbc : b * c ≠ 0) (u : ℝ) :
    angularDiscriminant (example32A a b) (example32B c) u < 0 := by
  rw [example32_angularDiscriminant]; linarith [sq_pos_of_ne_zero (left_ne_zero_of_mul hbc)]

/-- For $b c \neq 0$, `(example32A a b, example32B c)` is controllable on $\mathbb{P}^1$. -/
theorem example32_isProjectiveControllable {a b c : ℝ} (hbc : b * c ≠ 0) :
    IsProjectiveControllable (example32A a b) (example32B c) :=
  (isProjectiveControllable_iff_of_satisfiesLARC (example32_satisfiesLARC hbc)).mpr
    ⟨0, example32_angularDiscriminant_lt_zero hbc 0⟩

/-- For $b c \neq 0$, `(example32A a b, example32B c)` satisfies $\det[A, B] = 0$, unique real
eigenvalue of $B$, $\mathrm{tr}(\mathrm{adj}(A) B) = \mathrm{tr}(A B)$, and complex eigenvalue of
$A$. -/
theorem example32_classification_case3a {a b c : ℝ} (hbc : b * c ≠ 0) :
    ⁅example32A a b, example32B c⁆.det = 0 ∧ HasUniqueRealEigenvalue (example32B c) ∧
      ((example32A a b).adjugate * example32B c).trace =
        (example32A a b * example32B c).trace ∧ HasComplexEigenvalue (example32A a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlie : ⁅example32A a b, example32B c⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket]
      ext i j; fin_cases i <;> fin_cases j <;> simp [example32A, example32B] <;> ring
    rw [hlie, Matrix.det_zero]
  · rw [hasUniqueRealEigenvalue_iff]
    simp [example32B, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring
  · simp [example32A, example32B, Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two]
  · rw [hasComplexEigenvalue_iff]
    have hb : b ≠ 0 := left_ne_zero_of_mul hbc
    rw [show (example32A a b).trace ^ 2 - 4 * (example32A a b).det = -4 * b ^ 2 by
      simp [example32A, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring]
    linarith [sq_pos_of_ne_zero hb]

end Papers.arxiv_2506_02428
