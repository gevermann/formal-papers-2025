module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2509_12209.Defs

import Mathlib.Tactic.FinCases

/-!
# Classical Moving-Least-Squares GFDM Discretization (`arxiv-2509.12209`)

Formalizes the moving-least-squares basis, normal system, unique minimization, and polynomial
reproduction moment identities from Section 2.1 (`\label{sec2.1}`, lines 108–154) of Devank Mishra,
Sheerin Kayenat, and Amit K. Verma, *Generalized Non-Standard Finite Difference Method for
Fractional PDEs on Non-Uniform Grids* (`arXiv:2509.12209`,
`Devank_Intern_2025.tex`):

1. **Moving-least-squares basis, weighted residual, and normal matrix**:
   - `Papers.arxiv_2509_12209.cVec`: Taylor basis vector $c(h) = [h, h^2 / 2]^T$.
   - `Papers.arxiv_2509_12209.classicalResidual`: weighted moving-least-squares residual $F(d)$.
   - `Papers.arxiv_2509_12209.classicalMatrix`: normal matrix
     $A = \sum_{i=1}^s w_i^2 c_i c_i^T$, its symmetry, positive semidefiniteness, and exact
     characterization `(classicalMatrix S).PosDef ↔ S.IsNonDegenerate`.
2. **GFDM weights, normal equations, unique minimization, and moment identities**:
   - `Papers.arxiv_2509_12209.classicalRhs`, `Papers.arxiv_2509_12209.classicalLambda`,
     `Papers.arxiv_2509_12209.classicalLambda0`, `Papers.arxiv_2509_12209.discreteDerivVec`,
     `Papers.arxiv_2509_12209.discreteDeriv1`, and `Papers.arxiv_2509_12209.discreteDeriv2`.
   - Exact solution of the normal system, global quadratic decomposition
     `Papers.arxiv_2509_12209.classicalResidual_eq_add_quad`, uniqueness of the global minimizer
     `Papers.arxiv_2509_12209.classicalResidual_min_unique`, polynomial reproduction moments
     `Papers.arxiv_2509_12209.sum_classicalLambda_mul_cVec`, and exactness on quadratic
     polynomials.

## Main declarations

- `Papers.arxiv_2509_12209.cVec`, `Papers.arxiv_2509_12209.classicalResidual`,
  `Papers.arxiv_2509_12209.classicalMatrix`, `Papers.arxiv_2509_12209.classicalMatrix_isSymm`,
  `Papers.arxiv_2509_12209.classicalMatrix_posSemidef`,
  `Papers.arxiv_2509_12209.classicalMatrix_mulVec_dotProduct`,
  `Papers.arxiv_2509_12209.classicalMatrix_posDef`,
  `Papers.arxiv_2509_12209.classicalMatrix_posDef_iff`
- `Papers.arxiv_2509_12209.classicalRhs`, `Papers.arxiv_2509_12209.classicalLambda`,
  `Papers.arxiv_2509_12209.classicalLambda0`, `Papers.arxiv_2509_12209.discreteDerivVec`,
  `Papers.arxiv_2509_12209.discreteDeriv1`, `Papers.arxiv_2509_12209.discreteDeriv2`,
  `Papers.arxiv_2509_12209.classicalLambda0_eq_sum_classicalLambda`,
  `Papers.arxiv_2509_12209.discreteDerivVec_eq_inv_mulVec_classicalRhs`,
  `Papers.arxiv_2509_12209.classicalMatrix_mulVec_discreteDerivVec`,
  `Papers.arxiv_2509_12209.classicalResidual_eq_add_quad`,
  `Papers.arxiv_2509_12209.classicalResidual_min_unique`,
  `Papers.arxiv_2509_12209.sum_classicalLambda_mul_cVec`,
  `Papers.arxiv_2509_12209.discreteDeriv1_quadratic`,
  `Papers.arxiv_2509_12209.discreteDeriv2_quadratic`

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Section 2.1 (`\label{sec2.1}`, lines 108–142):
    `Papers.arxiv_2509_12209.cVec`, `Papers.arxiv_2509_12209.classicalResidual`,
    `Papers.arxiv_2509_12209.classicalMatrix`, `Papers.arxiv_2509_12209.classicalMatrix_posDef`,
    `Papers.arxiv_2509_12209.classicalMatrix_posDef_iff`.
  - Section 2.1 (`\label{eq:intSystem}`, lines 143–154):
    `Papers.arxiv_2509_12209.classicalRhs`, `Papers.arxiv_2509_12209.classicalLambda`,
    `Papers.arxiv_2509_12209.classicalLambda0`, `Papers.arxiv_2509_12209.discreteDerivVec`,
    `Papers.arxiv_2509_12209.classicalResidual_min_unique`,
    `Papers.arxiv_2509_12209.sum_classicalLambda_mul_cVec`.

## Formalization notes

None in the normal-equation, minimization, and polynomial-exactness results formalized in this
module; see `Papers/arxiv_2509_12209/ClassicalGFDMOrder.lean` and
`Papers/arxiv_2509_12209/README.md` (`## Formalization Notes`) for the second-derivative
truncation order analysis of Eq. `\eqref{eq:discretizationX}`.
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set Matrix
open scoped Topology

/-! ### 1. Moving-Least-Squares Basis, Weighted Residual, and Normal Matrix -/

section MatrixAndResidual

/-- Moving-least-squares Taylor basis vector $[h, h^2 / 2]^T \in \mathbb{R}^2$ associated with a
spatial offset $h = x_i - x_0$. -/
@[expose] noncomputable def cVec (h : ℝ) : Fin 2 → ℝ :=
  ![h, h ^ 2 / 2]

/-- Definitional unfolding of `cVec`. -/
lemma cVec_def (h : ℝ) : cVec h = ![h, h ^ 2 / 2] :=
  rfl

/-- Zeroth coordinate of `cVec h` is `h`. -/
@[simp]
theorem cVec_zero (h : ℝ) : cVec h 0 = h :=
  rfl

/-- First coordinate of `cVec h` is `h ^ 2 / 2`. -/
@[simp]
theorem cVec_one (h : ℝ) : cVec h 1 = h ^ 2 / 2 :=
  rfl

/-- At zero offset, `cVec 0 = 0`. -/
@[simp]
theorem cVec_eval_zero : cVec 0 = 0 := by
  ext k
  fin_cases k <;> simp

/-- `cVec h` vanishes if and only if `h = 0`. -/
@[simp]
theorem cVec_eq_zero_iff (h : ℝ) : cVec h = 0 ↔ h = 0 := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ by simp [hh]⟩
  simpa using congr_fun hh 0

/-- Expansion of the dot product `cVec h ⬝ᵥ d`. -/
theorem dotProduct_cVec (h : ℝ) (d : Fin 2 → ℝ) :
    cVec h ⬝ᵥ d = h * d 0 + (h ^ 2 / 2) * d 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Moving-least-squares weighted quadratic residual functional
$F(d) = \sum_{i=1}^s (U_0 - U_i + c_i^T d)^2 w_i^2$ on a star stencil `S`. -/
@[expose] noncomputable def classicalResidual {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ)
    (d : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin s, (U₀ - U i + cVec (S.offset i) ⬝ᵥ d) ^ 2 * (S.weight i) ^ 2

/-- Definitional unfolding of `classicalResidual`. -/
lemma classicalResidual_def {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ)
    (d : Fin 2 → ℝ) :
    classicalResidual S U₀ U d =
      ∑ i : Fin s, (U₀ - U i + cVec (S.offset i) ⬝ᵥ d) ^ 2 * (S.weight i) ^ 2 :=
  rfl

/-- The moving-least-squares residual `classicalResidual S U₀ U d` is always nonnegative. -/
theorem classicalResidual_nonneg {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ)
    (d : Fin 2 → ℝ) : 0 ≤ classicalResidual S U₀ U d :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Normal matrix $A = \sum_{i=1}^s w_i^2 c_i c_i^T \in \mathbb{R}^{2 \times 2}$ of the
moving-least-squares approximation on a star stencil `S`. -/
@[expose] noncomputable def classicalMatrix {s : ℕ} (S : StarStencil s) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin s, (S.weight i) ^ 2 • Matrix.vecMulVec (cVec (S.offset i)) (cVec (S.offset i))

/-- Definitional unfolding of `classicalMatrix`. -/
lemma classicalMatrix_def {s : ℕ} (S : StarStencil s) :
    classicalMatrix S =
      ∑ i : Fin s, (S.weight i) ^ 2 • Matrix.vecMulVec (cVec (S.offset i)) (cVec (S.offset i)) :=
  rfl

/-- The classical GFDM normal matrix `classicalMatrix S` is symmetric. -/
theorem classicalMatrix_isSymm {s : ℕ} (S : StarStencil s) : (classicalMatrix S).IsSymm := by
  ext j k
  simp [classicalMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

/-- The classical GFDM normal matrix `classicalMatrix S` is Hermitian (as a real symmetric
matrix). -/
theorem classicalMatrix_isHermitian {s : ℕ} (S : StarStencil s) :
    (classicalMatrix S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (classicalMatrix_isSymm S)

/-- Action of `classicalMatrix S` on a vector `v : Fin 2 → ℝ`. -/
theorem classicalMatrix_mulVec {s : ℕ} (S : StarStencil s) (v : Fin 2 → ℝ) :
    classicalMatrix S *ᵥ v =
      ∑ i : Fin s, ((S.weight i) ^ 2 * (cVec (S.offset i) ⬝ᵥ v)) • cVec (S.offset i) := by
  rw [classicalMatrix_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext k
  simp
  ring

/-- Bilinear form identity for `u ⬝ᵥ (classicalMatrix S *ᵥ v)`. -/
theorem dotProduct_classicalMatrix_mulVec {s : ℕ} (S : StarStencil s) (u v : Fin 2 → ℝ) :
    u ⬝ᵥ (classicalMatrix S *ᵥ v) =
      ∑ i : Fin s, (S.weight i) ^ 2 * (u ⬝ᵥ cVec (S.offset i)) * (cVec (S.offset i) ⬝ᵥ v) := by
  rw [classicalMatrix_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- Quadratic form identity for `classicalMatrix S`:
$v^T A v = \sum_{i=1}^s (w_i (c_i \cdot v))^2$. -/
theorem classicalMatrix_mulVec_dotProduct {s : ℕ} (S : StarStencil s) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (classicalMatrix S *ᵥ v) =
      ∑ i : Fin s, (S.weight i * (cVec (S.offset i) ⬝ᵥ v)) ^ 2 := by
  rw [dotProduct_classicalMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_comm v (cVec (S.offset i))]
  ring

/-- The classical GFDM normal matrix `classicalMatrix S` is always positive semidefinite. -/
theorem classicalMatrix_posSemidef {s : ℕ} (S : StarStencil s) :
    (classicalMatrix S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (classicalMatrix_isHermitian S) fun v ↦ ?_
  simp_rw [star_trivial]
  rw [classicalMatrix_mulVec_dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Whenever `S` is non-degenerate, `classicalMatrix S` is positive definite. -/
theorem classicalMatrix_posDef {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    (classicalMatrix S).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨classicalMatrix_isHermitian S, fun v hv ↦ ?_⟩
  simp_rw [star_trivial]
  refine lt_of_le_of_ne' ?_ ?_
  · rw [classicalMatrix_mulVec_dotProduct]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · intro hzero
    rw [classicalMatrix_mulVec_dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
      at hzero
    obtain ⟨i, j, _hij, hwi, hwj, hni, hnj, hnij⟩ := (StarStencil.isNonDegenerate_iff S).mp hS
    have hci : cVec (S.offset i) ⬝ᵥ v = 0 := by
      have hi := hzero i (Finset.mem_univ i)
      rw [sq_eq_zero_iff, mul_eq_zero] at hi
      exact hi.resolve_left hwi
    have hcj : cVec (S.offset j) ⬝ᵥ v = 0 := by
      have hj := hzero j (Finset.mem_univ j)
      rw [sq_eq_zero_iff, mul_eq_zero] at hj
      exact hj.resolve_left hwj
    rw [dotProduct_cVec] at hci hcj
    have hi0 : S.offset i ≠ 0 := (StarStencil.offset_eq_zero_iff S i).not.mpr hni
    have hj0 : S.offset j ≠ 0 := (StarStencil.offset_eq_zero_iff S j).not.mpr hnj
    have hsub : S.offset j - S.offset i ≠ 0 := by
      rw [StarStencil.offset_def, StarStencil.offset_def]
      intro heq
      exact hnij (by linarith)
    have hv1_mul : S.offset i * S.offset j * (S.offset j - S.offset i) * v 1 = 0 := by
      linear_combination 2 * S.offset i * hcj - 2 * S.offset j * hci
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_mul).resolve_left
      (mul_ne_zero (mul_ne_zero hi0 hj0) hsub)
    have hv0 : v 0 = 0 := by
      rw [hv1, mul_zero, add_zero] at hci
      exact (mul_eq_zero.mp hci).resolve_left hi0
    apply hv
    ext k
    fin_cases k
    · exact hv0
    · exact hv1

/-- Exact characterization of positive definiteness of `classicalMatrix S`:
`(classicalMatrix S).PosDef ↔ S.IsNonDegenerate`. -/
theorem classicalMatrix_posDef_iff {s : ℕ} (S : StarStencil s) :
    (classicalMatrix S).PosDef ↔ S.IsNonDegenerate := by
  refine ⟨fun hA ↦ ?_, classicalMatrix_posDef⟩
  by_contra hnot
  by_cases hex : ∃ i₀ : Fin s, S.weight i₀ ≠ 0 ∧ S.offset i₀ ≠ 0
  · obtain ⟨i₀, hwi₀, hhi₀⟩ := hex
    let h₀ := S.offset i₀
    let v : Fin 2 → ℝ := ![-(h₀ / 2), 1]
    have hv : v ≠ 0 := by
      intro h0
      have := congr_fun h0 1
      simp [v] at this
    have hquad : star v ⬝ᵥ (classicalMatrix S *ᵥ v) = 0 := by
      simp_rw [star_trivial]
      rw [classicalMatrix_mulVec_dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hwk : S.weight k = 0
      · simp [hwk]
      · by_cases hhk : S.offset k = 0
        · simp [hhk]
        · have hnbr_eq : S.nbr k = S.nbr i₀ := by
            by_contra hne
            have hki₀ : k ≠ i₀ := fun h ↦ hne (by rw [h])
            apply hnot
            rw [StarStencil.isNonDegenerate_iff]
            exact ⟨i₀, k, hki₀.symm, hwi₀, hwk,
              (StarStencil.offset_eq_zero_iff S i₀).not.mp hhi₀,
              (StarStencil.offset_eq_zero_iff S k).not.mp hhk, Ne.symm hne⟩
          have hoff_eq : S.offset k = h₀ := by
            simp only [h₀, StarStencil.offset_def, hnbr_eq]
          have hdot : cVec (S.offset k) ⬝ᵥ v = 0 := by
            rw [hoff_eq, dotProduct_cVec]
            simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          simp [hdot]
    exact (hA.dotProduct_mulVec_pos hv).ne' hquad
  · push Not at hex
    let v : Fin 2 → ℝ := ![1, 0]
    have hv : v ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp [v] at this
    have hquad : star v ⬝ᵥ (classicalMatrix S *ᵥ v) = 0 := by
      simp_rw [star_trivial]
      rw [classicalMatrix_mulVec_dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hwk : S.weight k = 0
      · simp [hwk]
      · simp [hex k hwk]
    exact (hA.dotProduct_mulVec_pos hv).ne' hquad

/-- A non-degenerate star stencil yields an invertible normal matrix `classicalMatrix S`. -/
theorem classicalMatrix_isUnit {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    IsUnit (classicalMatrix S) :=
  (classicalMatrix_posDef hS).isUnit

/-- A non-degenerate star stencil yields a strictly positive normal-matrix determinant. -/
theorem classicalMatrix_det_pos {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    0 < (classicalMatrix S).det :=
  (classicalMatrix_posDef hS).det_pos

/-- Right inverse identity `classicalMatrix S * (classicalMatrix S)⁻¹ = 1` for non-degenerate
star stencils. -/
theorem classicalMatrix_mul_inv {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    classicalMatrix S * (classicalMatrix S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (classicalMatrix_isUnit hS))

/-- Left inverse identity `(classicalMatrix S)⁻¹ * classicalMatrix S = 1` for non-degenerate
star stencils. -/
theorem classicalMatrix_inv_mul {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    (classicalMatrix S)⁻¹ * classicalMatrix S = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (classicalMatrix_isUnit hS))

end MatrixAndResidual

/-! ### 2. GFDM Weights, Normal Equations, Unique Minimization, and Moment Identities -/

section NormalEquationsAndMoments

/-- Right-hand side vector $-\sum_{i=1}^s (U_0 - U_i) w_i^2 c_i \in \mathbb{R}^2$ of the
classical GFDM normal system. -/
@[expose] noncomputable def classicalRhs {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    Fin 2 → ℝ :=
  -(∑ i : Fin s, ((U₀ - U i) * (S.weight i) ^ 2) • cVec (S.offset i))

/-- Definitional unfolding of `classicalRhs`. -/
lemma classicalRhs_def {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    classicalRhs S U₀ U =
      -(∑ i : Fin s, ((U₀ - U i) * (S.weight i) ^ 2) • cVec (S.offset i)) :=
  rfl

/-- Neighbor stencil weight vector $\Lambda_i = w_i^2 A^{-1} c_i \in \mathbb{R}^2$ for the $i$-th
supporting node. -/
@[expose] noncomputable def classicalLambda {s : ℕ} (S : StarStencil s) (i : Fin s) :
    Fin 2 → ℝ :=
  (S.weight i) ^ 2 • ((classicalMatrix S)⁻¹ *ᵥ cVec (S.offset i))

/-- Definitional unfolding of `classicalLambda`. -/
lemma classicalLambda_def {s : ℕ} (S : StarStencil s) (i : Fin s) :
    classicalLambda S i = (S.weight i) ^ 2 • ((classicalMatrix S)⁻¹ *ᵥ cVec (S.offset i)) :=
  rfl

/-- Central stencil weight vector $\Lambda_0 = \sum_{i=1}^s w_i^2 A^{-1} c_i = \sum_{i=1}^s
\Lambda_i \in \mathbb{R}^2$. -/
@[expose] noncomputable def classicalLambda0 {s : ℕ} (S : StarStencil s) : Fin 2 → ℝ :=
  ∑ i : Fin s, classicalLambda S i

/-- Definitional unfolding of `classicalLambda0`. -/
lemma classicalLambda0_def {s : ℕ} (S : StarStencil s) :
    classicalLambda0 S = ∑ i : Fin s, classicalLambda S i :=
  rfl

/-- Central weight identity $\Lambda_0 = \sum_{i=1}^s \Lambda_i$. -/
theorem classicalLambda0_eq_sum_classicalLambda {s : ℕ} (S : StarStencil s) :
    classicalLambda0 S = ∑ i : Fin s, classicalLambda S i :=
  rfl

/-- Discrete spatial derivative vector $d = -U_0 \Lambda_0 + \sum_{i=1}^s U_i \Lambda_i \in
\mathbb{R}^2$ produced by the classical GFDM weights. -/
@[expose] noncomputable def discreteDerivVec {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    Fin 2 → ℝ :=
  (-U₀) • classicalLambda0 S + ∑ i : Fin s, U i • classicalLambda S i

/-- Definitional unfolding of `discreteDerivVec`. -/
lemma discreteDerivVec_def {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDerivVec S U₀ U =
      (-U₀) • classicalLambda0 S + ∑ i : Fin s, U i • classicalLambda S i :=
  rfl

/-- Classical GFDM discrete approximation to the first spatial derivative $\partial_x u(x_0)$. -/
@[expose] noncomputable def discreteDeriv1 {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    ℝ :=
  discreteDerivVec S U₀ U 0

/-- Definitional unfolding of `discreteDeriv1`. -/
lemma discreteDeriv1_def {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDeriv1 S U₀ U = discreteDerivVec S U₀ U 0 :=
  rfl

/-- Classical GFDM discrete approximation to the second spatial derivative
$\partial_{xx} u(x_0)$. -/
@[expose] noncomputable def discreteDeriv2 {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    ℝ :=
  discreteDerivVec S U₀ U 1

/-- Definitional unfolding of `discreteDeriv2`. -/
lemma discreteDeriv2_def {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDeriv2 S U₀ U = discreteDerivVec S U₀ U 1 :=
  rfl

/-- Difference form of `discreteDerivVec`:
$-U_0 \Lambda_0 + \sum_{i=1}^s U_i \Lambda_i = \sum_{i=1}^s (U_i - U_0)\Lambda_i$. -/
theorem discreteDerivVec_eq_sum_sub {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDerivVec S U₀ U = ∑ i : Fin s, (U i - U₀) • classicalLambda S i := by
  rw [discreteDerivVec_def, classicalLambda0_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_smul, add_comm, neg_smul, sub_eq_add_neg]

/-- Difference form of `discreteDeriv1`:
`discreteDeriv1 S U₀ U = ∑ i, classicalLambda S i 0 * (U i - U₀)`. -/
theorem discreteDeriv1_eq_sum_sub {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDeriv1 S U₀ U = ∑ i : Fin s, classicalLambda S i 0 * (U i - U₀) := by
  rw [discreteDeriv1_def, discreteDerivVec_eq_sum_sub, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Difference form of `discreteDeriv2`:
`discreteDeriv2 S U₀ U = ∑ i, classicalLambda S i 1 * (U i - U₀)`. -/
theorem discreteDeriv2_eq_sum_sub {s : ℕ} (S : StarStencil s) (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDeriv2 S U₀ U = ∑ i : Fin s, classicalLambda S i 1 * (U i - U₀) := by
  rw [discreteDeriv2_def, discreteDerivVec_eq_sum_sub, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Matrix-inverse formula for the discrete derivative vector:
`discreteDerivVec S U₀ U = (classicalMatrix S)⁻¹ *ᵥ classicalRhs S U₀ U`. -/
theorem discreteDerivVec_eq_inv_mulVec_classicalRhs {s : ℕ} (S : StarStencil s)
    (U₀ : ℝ) (U : Fin s → ℝ) :
    discreteDerivVec S U₀ U = (classicalMatrix S)⁻¹ *ᵥ classicalRhs S U₀ U := by
  rw [discreteDerivVec_eq_sum_sub, classicalRhs_def, Matrix.mulVec_neg, Matrix.mulVec_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, classicalLambda_def, smul_smul, ← neg_smul]
  congr 1
  ring

/-- When `S` is non-degenerate, `discreteDerivVec S U₀ U` solves the normal linear system
`classicalMatrix S *ᵥ d = classicalRhs S U₀ U`. -/
theorem classicalMatrix_mulVec_discreteDerivVec {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) (U₀ : ℝ) (U : Fin s → ℝ) :
    classicalMatrix S *ᵥ discreteDerivVec S U₀ U = classicalRhs S U₀ U := by
  rw [discreteDerivVec_eq_inv_mulVec_classicalRhs, Matrix.mulVec_mulVec,
    classicalMatrix_mul_inv hS, Matrix.one_mulVec]

/-- Exact quadratic expansion of `classicalResidual` around the normal-equation solution
`discreteDerivVec S U₀ U`:
$F(d) = F(d^\star) + (d - d^\star)^T A (d - d^\star)$. -/
theorem classicalResidual_eq_add_quad {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (U₀ : ℝ) (U : Fin s → ℝ) (d : Fin 2 → ℝ) :
    classicalResidual S U₀ U d =
      classicalResidual S U₀ U (discreteDerivVec S U₀ U) +
        (d - discreteDerivVec S U₀ U) ⬝ᵥ
          (classicalMatrix S *ᵥ (d - discreteDerivVec S U₀ U)) := by
  let d₀ := discreteDerivVec S U₀ U
  let δ := d - d₀
  have hd : d = d₀ + δ := by
    simp [d₀, δ]
  have hcross_sum :
      ∑ i : Fin s, (U₀ - U i + cVec (S.offset i) ⬝ᵥ d₀) * (S.weight i) ^ 2 *
        (cVec (S.offset i) ⬝ᵥ δ) = 0 := by
    have hgrad :
        ∑ i : Fin s, ((U₀ - U i + cVec (S.offset i) ⬝ᵥ d₀) * (S.weight i) ^ 2) •
          cVec (S.offset i) = 0 := by
      have hsplit :
          (∑ i : Fin s, ((U₀ - U i + cVec (S.offset i) ⬝ᵥ d₀) * (S.weight i) ^ 2) •
            cVec (S.offset i)) =
            (∑ i : Fin s, ((U₀ - U i) * (S.weight i) ^ 2) • cVec (S.offset i)) +
              (∑ i : Fin s, ((S.weight i) ^ 2 * (cVec (S.offset i) ⬝ᵥ d₀)) •
                cVec (S.offset i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_smul]
        congr 1
        ring
      rw [hsplit, ← classicalMatrix_mulVec S d₀, classicalMatrix_mulVec_discreteDerivVec hS,
        classicalRhs_def, add_neg_cancel]
    have hdot := congr_arg (fun v : Fin 2 → ℝ ↦ v ⬝ᵥ δ) hgrad
    rw [zero_dotProduct, sum_dotProduct] at hdot
    simpa [smul_dotProduct, smul_eq_mul] using hdot
  rw [classicalResidual_def, classicalResidual_def, classicalMatrix_mulVec_dotProduct]
  have hexpand :
      (∑ i : Fin s, (U₀ - U i + cVec (S.offset i) ⬝ᵥ d) ^ 2 * (S.weight i) ^ 2) =
        (∑ i : Fin s, (U₀ - U i + cVec (S.offset i) ⬝ᵥ d₀) ^ 2 * (S.weight i) ^ 2) +
          2 * (∑ i : Fin s, (U₀ - U i + cVec (S.offset i) ⬝ᵥ d₀) * (S.weight i) ^ 2 *
            (cVec (S.offset i) ⬝ᵥ δ)) +
          ∑ i : Fin s, (S.weight i * (cVec (S.offset i) ⬝ᵥ δ)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot_add : cVec (S.offset i) ⬝ᵥ d =
        cVec (S.offset i) ⬝ᵥ d₀ + cVec (S.offset i) ⬝ᵥ δ := by
      rw [hd, dotProduct_add]
    rw [hdot_add]
    ring
  rw [hexpand, hcross_sum, mul_zero, add_zero]

/-- Global optimality of `discreteDerivVec S U₀ U` for the weighted least-squares residual. -/
theorem classicalResidual_min {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (U₀ : ℝ) (U : Fin s → ℝ) (d : Fin 2 → ℝ) :
    classicalResidual S U₀ U (discreteDerivVec S U₀ U) ≤ classicalResidual S U₀ U d := by
  rw [classicalResidual_eq_add_quad hS U₀ U d, classicalMatrix_mulVec_dotProduct]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict global optimality of `discreteDerivVec S U₀ U` against any distinct vector `d`. -/
theorem classicalResidual_min_strict {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (U₀ : ℝ) (U : Fin s → ℝ) {d : Fin 2 → ℝ} (hd : d ≠ discreteDerivVec S U₀ U) :
    classicalResidual S U₀ U (discreteDerivVec S U₀ U) < classicalResidual S U₀ U d := by
  rw [classicalResidual_eq_add_quad hS U₀ U d]
  have hpos : 0 < (d - discreteDerivVec S U₀ U) ⬝ᵥ
      (classicalMatrix S *ᵥ (d - discreteDerivVec S U₀ U)) := by
    have h := (classicalMatrix_posDef hS).dotProduct_mulVec_pos (sub_ne_zero.mpr hd)
    simpa [star_trivial] using h
  exact lt_add_of_pos_right _ hpos

/-- Uniqueness characterization of the global minimizer of `classicalResidual S U₀ U`. -/
theorem classicalResidual_min_unique {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (U₀ : ℝ) (U : Fin s → ℝ) (d : Fin 2 → ℝ) :
    (∀ d' : Fin 2 → ℝ, classicalResidual S U₀ U d ≤ classicalResidual S U₀ U d') ↔
      d = discreteDerivVec S U₀ U := by
  refine ⟨fun hmin ↦ ?_, fun hEq d' ↦ hEq ▸ classicalResidual_min hS U₀ U d'⟩
  by_contra hne
  exact (classicalResidual_min_strict hS U₀ U hne).not_ge (hmin (discreteDerivVec S U₀ U))

/-- Existence and uniqueness of the global minimizer of `classicalResidual S U₀ U`. -/
theorem existsUnique_classicalResidual_min {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (U₀ : ℝ) (U : Fin s → ℝ) :
    ∃! d : Fin 2 → ℝ, ∀ d' : Fin 2 → ℝ, classicalResidual S U₀ U d ≤ classicalResidual S U₀ U d' :=
  ⟨discreteDerivVec S U₀ U, classicalResidual_min hS U₀ U,
    fun d hd ↦ (classicalResidual_min_unique hS U₀ U d).mp hd⟩

/-- Polynomial reproduction moment identity for the GFDM weights:
$\sum_{i=1}^s \Lambda_{i, k} c_{i, l} = \delta_{kl}$ whenever `S` is non-degenerate. -/
theorem sum_classicalLambda_mul_cVec {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (k l : Fin 2) :
    ∑ i : Fin s, classicalLambda S i k * cVec (S.offset i) l = if k = l then 1 else 0 := by
  have hmat :
      ∑ i : Fin s, Matrix.vecMulVec (classicalLambda S i) (cVec (S.offset i)) = 1 := by
    calc
      ∑ i : Fin s, Matrix.vecMulVec (classicalLambda S i) (cVec (S.offset i))
          = ∑ i : Fin s, (S.weight i) ^ 2 •
              ((classicalMatrix S)⁻¹ *
                Matrix.vecMulVec (cVec (S.offset i)) (cVec (S.offset i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [classicalLambda_def, Matrix.smul_vecMulVec, Matrix.mul_vecMulVec]
      _ = (classicalMatrix S)⁻¹ *
            ∑ i : Fin s,
              (S.weight i) ^ 2 • Matrix.vecMulVec (cVec (S.offset i)) (cVec (S.offset i)) := by
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_smul]
      _ = (classicalMatrix S)⁻¹ * classicalMatrix S := by rw [← classicalMatrix_def]
      _ = 1 := classicalMatrix_inv_mul hS
  have hentry := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M k l) hmat
  simpa [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply] using hentry

/-- First-derivative linear moment identity $\sum_{i=1}^s \Lambda_{i,1} h_i = 1$. -/
theorem sum_classicalLambda_zero_mul_offset {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    ∑ i : Fin s, classicalLambda S i 0 * S.offset i = 1 := by
  simpa using sum_classicalLambda_mul_cVec hS 0 0

/-- First-derivative quadratic moment cancellation $\sum_{i=1}^s \Lambda_{i,1} h_i^2 = 0$. -/
theorem sum_classicalLambda_zero_mul_offset_sq {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) :
    ∑ i : Fin s, classicalLambda S i 0 * S.offset i ^ 2 = 0 := by
  have h := sum_classicalLambda_mul_cVec hS 0 1
  simp only [cVec_one, zero_ne_one, ↓reduceIte] at h
  calc
    ∑ i : Fin s, classicalLambda S i 0 * S.offset i ^ 2
        = 2 * ∑ i : Fin s, classicalLambda S i 0 * (S.offset i ^ 2 / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [h, mul_zero]

/-- Second-derivative linear moment cancellation $\sum_{i=1}^s \Lambda_{i,2} h_i = 0$. -/
theorem sum_classicalLambda_one_mul_offset {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate) :
    ∑ i : Fin s, classicalLambda S i 1 * S.offset i = 0 := by
  simpa using sum_classicalLambda_mul_cVec hS 1 0

/-- Second-derivative quadratic moment identity $\sum_{i=1}^s \Lambda_{i,2} (h_i^2 / 2) = 1$. -/
theorem sum_classicalLambda_one_mul_offset_sq_div_two {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) :
    ∑ i : Fin s, classicalLambda S i 1 * (S.offset i ^ 2 / 2) = 1 := by
  simpa using sum_classicalLambda_mul_cVec hS 1 1

/-- Second-derivative quadratic moment identity $\sum_{i=1}^s \Lambda_{i,2} h_i^2 = 2$. -/
theorem sum_classicalLambda_one_mul_offset_sq {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) :
    ∑ i : Fin s, classicalLambda S i 1 * S.offset i ^ 2 = 2 := by
  calc
    ∑ i : Fin s, classicalLambda S i 1 * S.offset i ^ 2
        = 2 * ∑ i : Fin s, classicalLambda S i 1 * (S.offset i ^ 2 / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 2 := by rw [sum_classicalLambda_one_mul_offset_sq_div_two hS, mul_one]

/-- Constant exactness: the classical GFDM derivative vector vanishes identically on constant
data `U₀ = a`, `U _ = a`. -/
@[simp]
theorem discreteDerivVec_const {s : ℕ} (S : StarStencil s) (a : ℝ) :
    discreteDerivVec S a (fun _ ↦ a) = 0 := by
  simp [discreteDerivVec_eq_sum_sub]

/-- Quadratic exactness (vector form): on $p(x) = a + b(x - x_0) + \frac{c}{2}(x - x_0)^2$, the
classical GFDM derivative vector recovers $[b, c]^T$ whenever `S` is non-degenerate. -/
theorem discreteDerivVec_quadratic {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (a b c : ℝ) :
    discreteDerivVec S a
        (fun i ↦ a + b * (S.nbr i - S.center) + (c / 2) * (S.nbr i - S.center) ^ 2) =
      ![b, c] := by
  symm
  rw [← classicalResidual_min_unique hS]
  intro d'
  have hres_zero :
      classicalResidual S a
          (fun i ↦ a + b * (S.nbr i - S.center) + (c / 2) * (S.nbr i - S.center) ^ 2) ![b, c] =
        0 := by
    rw [classicalResidual_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dotProduct_cVec, StarStencil.offset_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hres_zero]
  exact classicalResidual_nonneg _ _ _ _

/-- Quadratic exactness for the discrete first derivative on
$p(x) = a + b(x - x_0) + \frac{c}{2}(x - x_0)^2$. -/
theorem discreteDeriv1_quadratic {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (a b c : ℝ) :
    discreteDeriv1 S a
        (fun i ↦ a + b * (S.nbr i - S.center) + (c / 2) * (S.nbr i - S.center) ^ 2) =
      b := by
  rw [discreteDeriv1_def, discreteDerivVec_quadratic hS a b c]
  rfl

/-- Quadratic exactness for the discrete second derivative on
$p(x) = a + b(x - x_0) + \frac{c}{2}(x - x_0)^2$. -/
theorem discreteDeriv2_quadratic {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (a b c : ℝ) :
    discreteDeriv2 S a
        (fun i ↦ a + b * (S.nbr i - S.center) + (c / 2) * (S.nbr i - S.center) ^ 2) =
      c := by
  rw [discreteDeriv2_def, discreteDerivVec_quadratic hS a b c]
  rfl

end NormalEquationsAndMoments

end Papers.arxiv_2509_12209
