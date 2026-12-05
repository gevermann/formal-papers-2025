module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Süleyman Yıldız,
   Peter Benner, Thomas Richter, "A CFL-type Condition and Theoretical Insights for
   Discrete-Time Sparse Full-Order Model Inference", arXiv:2505.01244,
   https://arxiv.org/abs/2505.01244v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.BigOperators.ProdSubProd
public import Papers.arxiv_2505_01244.Formulation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# First-Order Taylor Truncation and the Sampling CFL Condition

This module formalizes Section 3.2 and Subsection 3.2.1 of Leonidas
Gkimisis, Süleyman Yıldız, Peter Benner, and Thomas Richter, *A CFL-type Condition and Theoretical
Insights for Discrete-Time Sparse Full-Order Model Inference* (`arXiv:2505.01244`):

1. **Unsymmetric 1D stencil geometry and Gram coefficients (Eqs. `\eqref{taylor_data}`,
   `\eqref{coefs}`)**: for a stencil `Q_i = \{i - m, \dots, i, \dots, i + l\}`, exact sum-of-powers
   identities for `c_1 = m + l + 1`, `c_2 = \frac{1}{6}[m(m+1)(2m+1) + l(l+1)(2l+1)]`, and
   `c_3 = \frac{1}{2}(l - m)(m + l + 1)`, the positivity identity
   `c_1 c_2 - c_3^2 = \frac{1}{12}(m + l)(m + l + 1)^2(m + l + 2) > 0` (`m + l \ge 1`), and the
   minimum-norm right inverse `\mathbf{A}^\top (\mathbf{A}\mathbf{A}^\top)^{-1}\mathbf{y}`
   (Eq. `\eqref{eqn:lst-norm}`).
2. **Time-series inner-product coefficients and closed-form Taylor-truncated weights (Eqs.
   `\eqref{taylor_future}`, `\eqref{eqn:truncated-full}`, `\eqref{approxD}`, `\eqref{extracoefs}`,
   `\eqref{approx2}`, `\eqref{anal_approx}`)**: Cauchy–Schwarz strict positivity `ab - d^2 > 0`
   for linearly independent `(\mathbf{u}_i, \mathbf{u}_{x,i})`, exact normal-equation solution
   `\mathbf{y}`, and exact algebraic equivalence
   `(\bm{\beta}_i)_j = \frac{K_{1_i} + j K_{2_i}}{(ab - d^2)(c_1 c_2 - c_3^2)}`.
3. **Sufficient Gershgorin stability condition and the Sampling CFL theorem (Eqs.
   `\eqref{stab_theory}`, `\eqref{linadv1d}`, `\eqref{CFL_linadv}`)**: exact equivalence between
   `\|\bm{\beta}_i\|_1 \le 1` and `\sum_{j=-m}^l |K_{1_i} + j K_{2_i}| \le
   (ab - d^2)(c_1 c_2 - c_3^2)`, specialization to 1D linear advection
   `\partial_t u = c \partial_x u` on symmetric stencils (`m = l \ge 1`), proof that Gershgorin /
   `\ell_\infty` stability holds if and only if `\frac{\Delta t}{\Delta x} \le \frac{m + 1}{3 c}`,
   eigenvalue unit-disk containment for the assembled linear advection sFOM matrix, and a concrete
   intended-domain witness.

## Main declarations

- `Papers.arxiv_2505_01244.stencilOffset`, `Papers.arxiv_2505_01244.stencilCoeffC1`,
  `Papers.arxiv_2505_01244.stencilCoeffC2`, `Papers.arxiv_2505_01244.stencilCoeffC3`,
  `Papers.arxiv_2505_01244.stencil_det_eq`, `Papers.arxiv_2505_01244.stencil_det_pos`.
- `Papers.arxiv_2505_01244.taylorBasisMatrix`,
  `Papers.arxiv_2505_01244.taylorBasisMatrix_mul_transpose`,
  `Papers.arxiv_2505_01244.taylorMinNormRightInv`,
  `Papers.arxiv_2505_01244.taylorBasisMatrix_mulVec_rightInv`.
- `Papers.arxiv_2505_01244.TimeSeriesInnerProds`,
  `Papers.arxiv_2505_01244.TimeSeriesInnerProds.gramDet_pos_of_linearIndependent`,
  `Papers.arxiv_2505_01244.taylorApproxK1`, `Papers.arxiv_2505_01244.taylorApproxK2`,
  `Papers.arxiv_2505_01244.taylorApproxWeight`,
  `Papers.arxiv_2505_01244.taylorMinNormRightInv_eq_taylorApproxWeight`,
  `Papers.arxiv_2505_01244.taylorApprox_stability_iff`.
- `Papers.arxiv_2505_01244.advectionExactSol`, `Papers.arxiv_2505_01244.advectionExactSol_pde`,
  `Papers.arxiv_2505_01244.advection_innerProds_relations`,
  `Papers.arxiv_2505_01244.advectionTaylorApproxWeight`,
  `Papers.arxiv_2505_01244.sampling_cfl_iff`,
  `Papers.arxiv_2505_01244.sampling_cfl_eigenvalue_norm_le_one`,
  `Papers.arxiv_2505_01244.advection_intended_domain_witness`.

## Source correspondence

- `sFOM_v2.tex` (`arXiv:2505.01244`):
  - Eqs. `\eqref{taylor_data}`, `\eqref{eqn:truncated-y}`, `\eqref{eqn:lst-norm}`:
    `stencilOffset`, `taylorBasisMatrix`, `taylorBasisMatrix_mul_transpose`,
    `taylorMinNormRightInv`, `taylorBasisMatrix_mulVec_rightInv`.
  - Eq. `\eqref{coefs}`: `stencilCoeffC1`, `stencilCoeffC2`, `stencilCoeffC3`,
    `sum_stencilOffset_eq_c3`, `sum_stencilOffset_sq_eq_c2`, `stencil_det_eq`, `stencil_det_pos`.
  - Eqs. `\eqref{taylor_future}`, `\eqref{eqn:truncated-full}`, `\eqref{approxD}`,
    `\eqref{extracoefs}`, `\eqref{approx2}`, `\eqref{anal_approx}`: `TimeSeriesInnerProds`,
    `TimeSeriesInnerProds.ofVectors`, `TimeSeriesInnerProds.gramDet_pos_of_linearIndependent`,
    `taylorApproxK1`, `taylorApproxK2`, `taylorApproxWeight`,
    `taylorMinNormRightInv_eq_taylorApproxWeight`.
  - Eq. `\eqref{stab_theory}`: `taylorApprox_stability_iff`.
  - Eqs. `\eqref{linadv1d}`, `\eqref{CFL_linadv}`: `advectionExactSol`, `advectionExactSol_pde`,
    `advection_innerProds_relations`, `advectionTaylorApproxWeight`,
    `taylorApproxWeight_advection`, `sampling_cfl_iff`, `sampling_cfl_eigenvalue_norm_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01244

open scoped Matrix InnerProductSpace

/-! ### Stencil geometry and sum-of-powers identities -/

section StencilGeometry

/-- Integer stencil offset `j = r - m \in \{-m, \dots, l\}` for index `r : Fin (m + l + 1)`. -/
@[expose] def stencilOffset (m l : ℕ) (r : Fin (m + l + 1)) : ℝ :=
  (r : ℝ) - (m : ℝ)

/-- Definitional expansion of `stencilOffset`. -/
theorem stencilOffset_def (m l : ℕ) (r : Fin (m + l + 1)) :
    stencilOffset m l r = (r : ℝ) - (m : ℝ) := rfl

/-- Stencil cardinality coefficient `c_1 = m + l + 1` (Eq. `\eqref{coefs}`). -/
@[expose] def stencilCoeffC1 (m l : ℕ) : ℝ :=
  (m : ℝ) + (l : ℝ) + 1

/-- Definitional expansion of `stencilCoeffC1`. -/
theorem stencilCoeffC1_def (m l : ℕ) :
    stencilCoeffC1 m l = (m : ℝ) + (l : ℝ) + 1 := rfl

/-- Stencil second-moment coefficient `c_2 = \frac{1}{6}[m(m+1)(2m+1) + l(l+1)(2l+1)]`
(Eq. `\eqref{coefs}`). -/
@[expose] noncomputable def stencilCoeffC2 (m l : ℕ) : ℝ :=
  ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) +
    (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1)) / 6

/-- Definitional expansion of `stencilCoeffC2`. -/
theorem stencilCoeffC2_def (m l : ℕ) :
    stencilCoeffC2 m l =
      ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) +
        (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1)) / 6 := rfl

/-- Stencil first-moment (asymmetry) coefficient `c_3 = \frac{1}{2}(l - m)(m + l + 1)`
(Eq. `\eqref{coefs}`). -/
@[expose] noncomputable def stencilCoeffC3 (m l : ℕ) : ℝ :=
  ((l : ℝ) - (m : ℝ)) * ((m : ℝ) + (l : ℝ) + 1) / 2

/-- Definitional expansion of `stencilCoeffC3`. -/
theorem stencilCoeffC3_def (m l : ℕ) :
    stencilCoeffC3 m l = ((l : ℝ) - (m : ℝ)) * ((m : ℝ) + (l : ℝ) + 1) / 2 := rfl

private lemma sum_fin_nat_cast (n : ℕ) :
    (∑ r : Fin n, (r : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma sum_fin_nat_cast_sq (n : ℕ) :
    (∑ r : Fin n, (r : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- The number of stencil points equals `c_1 = m + l + 1`. -/
theorem sum_stencil_one_eq_c1 (m l : ℕ) :
    (∑ _ : Fin (m + l + 1), (1 : ℝ)) = stencilCoeffC1 m l := by
  simp [stencilCoeffC1]

/-- The sum of stencil offsets `\sum_{j=-m}^l j` equals `c_3 = \frac{1}{2}(l - m)(m + l + 1)`. -/
theorem sum_stencilOffset_eq_c3 (m l : ℕ) :
    (∑ r : Fin (m + l + 1), stencilOffset m l r) = stencilCoeffC3 m l := by
  simp only [stencilOffset, Finset.sum_sub_distrib, sum_fin_nat_cast, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, stencilCoeffC3]
  ring

/-- The sum of squared stencil offsets `\sum_{j=-m}^l j^2` equals
`c_2 = \frac{1}{6}[m(m+1)(2m+1) + l(l+1)(2l+1)]`. -/
theorem sum_stencilOffset_sq_eq_c2 (m l : ℕ) :
    (∑ r : Fin (m + l + 1), stencilOffset m l r ^ 2) = stencilCoeffC2 m l := by
  have hexp : ∀ r : Fin (m + l + 1),
      stencilOffset m l r ^ 2 = (r : ℝ) ^ 2 - 2 * (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2 := by
    intro r
    dsimp [stencilOffset]
    ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fin_nat_cast_sq, sum_fin_nat_cast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, stencilCoeffC2]
  ring

/-- Exact algebraic factorization of the stencil Gram determinant:
`c_1 c_2 - c_3^2 = \frac{1}{12}(m + l)(m + l + 1)^2(m + l + 2)`. -/
theorem stencil_det_eq (m l : ℕ) :
    stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2 =
      ((m : ℝ) + (l : ℝ)) * ((m : ℝ) + (l : ℝ) + 1) ^ 2 * ((m : ℝ) + (l : ℝ) + 2) / 12 := by
  dsimp [stencilCoeffC1, stencilCoeffC2, stencilCoeffC3]
  ring

/-- Whenever `1 \le m + l` (stencil of at least two points), `c_1 c_2 - c_3^2 > 0`. -/
theorem stencil_det_pos {m l : ℕ} (hml : 1 ≤ m + l) :
    0 < stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2 := by
  rw [stencil_det_eq]
  have hml' : (1 : ℝ) ≤ (m : ℝ) + (l : ℝ) := by exact_mod_cast hml
  positivity

/-- For symmetric stencils (`l = m`), `c_1 = 2m + 1`, `c_2 = \frac{1}{3}m(m+1)(2m+1)`, and
`c_3 = 0`. -/
theorem stencilCoeff_symmetric (m : ℕ) :
    stencilCoeffC1 m m = 2 * (m : ℝ) + 1 ∧
      stencilCoeffC2 m m = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 3 ∧
      stencilCoeffC3 m m = 0 := by
  dsimp [stencilCoeffC1, stencilCoeffC2, stencilCoeffC3]
  refine ⟨by ring, by ring, by ring⟩

end StencilGeometry

/-! ### First-order Taylor basis matrix and minimum-norm right inverse -/

section TaylorBasis

/-- First-order Taylor basis matrix `\mathbf{A} \in \mathbb{R}^{2 \times (m + l + 1)}` with
first row `1` and second row `j \Delta x` (Eq. `\eqref{taylor_data}`). -/
@[expose] def taylorBasisMatrix (m l : ℕ) (dx : ℝ) : Matrix (Fin 2) (Fin (m + l + 1)) ℝ :=
  Matrix.of fun row r ↦ if row = 0 then 1 else stencilOffset m l r * dx

/-- Coordinate evaluation of `taylorBasisMatrix`. -/
@[simp, grind =]
theorem taylorBasisMatrix_apply (m l : ℕ) (dx : ℝ) (row : Fin 2) (r : Fin (m + l + 1)) :
    taylorBasisMatrix m l dx row r = if row = 0 then 1 else stencilOffset m l r * dx := rfl

/-- Explicit `2 × 2` Gram matrix `\mathbf{A} \mathbf{A}^\top` in terms of `c_1, c_2, c_3`. -/
theorem taylorBasisMatrix_mul_transpose (m l : ℕ) (dx : ℝ) :
    taylorBasisMatrix m l dx * (taylorBasisMatrix m l dx)ᵀ =
      !![stencilCoeffC1 m l, stencilCoeffC3 m l * dx;
         stencilCoeffC3 m l * dx, stencilCoeffC2 m l * dx ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, taylorBasisMatrix_apply, Matrix.transpose_apply,
      Fin.zero_eta, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, stencilCoeffC1_def]
    change ((m : ℝ) + (l : ℝ) + 1) * 1 = (m : ℝ) + (l : ℝ) + 1
    ring
  · simp only [Matrix.mul_apply, taylorBasisMatrix_apply, Matrix.transpose_apply,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_mul]
    change (∑ r : Fin (m + l + 1), stencilOffset m l r * dx) = stencilCoeffC3 m l * dx
    rw [← Finset.sum_mul, sum_stencilOffset_eq_c3]
  · simp only [Matrix.mul_apply, taylorBasisMatrix_apply, Matrix.transpose_apply,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, mul_one]
    change (∑ r : Fin (m + l + 1), stencilOffset m l r * dx) = stencilCoeffC3 m l * dx
    rw [← Finset.sum_mul, sum_stencilOffset_eq_c3]
  · simp only [Matrix.mul_apply, taylorBasisMatrix_apply, Matrix.transpose_apply,
      Fin.mk_one]
    change (∑ r : Fin (m + l + 1), stencilOffset m l r * dx * (stencilOffset m l r * dx)) =
      stencilCoeffC2 m l * dx ^ 2
    have hsq : ∀ r : Fin (m + l + 1),
        stencilOffset m l r * dx * (stencilOffset m l r * dx) =
          stencilOffset m l r ^ 2 * dx ^ 2 := fun r ↦ by ring
    simp_rw [hsq]
    rw [← Finset.sum_mul, sum_stencilOffset_sq_eq_c2]

/-- Explicit minimum-norm right inverse `\mathbf{A}^\top (\mathbf{A}\mathbf{A}^\top)^{-1}\mathbf{y}`
(Eq. `\eqref{eqn:lst-norm}`) mapping `\mathbf{y} = (y_0, y_1)^\top \in \mathbb{R}^2` to
`\bm{\beta}_i \in \mathbb{R}^{m + l + 1}`. -/
@[expose] noncomputable def taylorMinNormRightInv (m l : ℕ) (dx : ℝ) (y : Fin 2 → ℝ) :
    Fin (m + l + 1) → ℝ :=
  let det := stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2
  fun r ↦
    ((stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0 +
      (-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx)) / det

/-- Coordinate evaluation of `taylorMinNormRightInv`. -/
@[simp, grind =]
theorem taylorMinNormRightInv_apply (m l : ℕ) (dx : ℝ) (y : Fin 2 → ℝ)
    (r : Fin (m + l + 1)) :
    taylorMinNormRightInv m l dx y r =
      ((stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0 +
        (-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx)) /
        (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2) := rfl

/-- For `1 \le m + l` and `dx \ne 0`, `taylorMinNormRightInv m l dx y` exactly solves the
underdetermined constraint `\mathbf{A} \bm{\beta}_i = \mathbf{y}`
(Eq. `\eqref{eqn:truncated-y}`). -/
theorem taylorBasisMatrix_mulVec_rightInv {m l : ℕ} (hml : 1 ≤ m + l) {dx : ℝ} (hdx : dx ≠ 0)
    (y : Fin 2 → ℝ) :
    taylorBasisMatrix m l dx *ᵥ taylorMinNormRightInv m l dx y = y := by
  have hdet : stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2 ≠ 0 :=
    (stencil_det_pos hml).ne'
  ext row
  fin_cases row
  · simp only [Matrix.mulVec, dotProduct, taylorBasisMatrix_apply, Fin.zero_eta, ↓reduceIte,
      one_mul, taylorMinNormRightInv_apply]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hs0 :
        (∑ r : Fin (m + l + 1),
          (stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0) =
        (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2) * y 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_stencilOffset_eq_c3,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      have hcard : ((m : ℝ) + (l : ℝ) + 1) = stencilCoeffC1 m l := rfl
      rw [hcard]
      ring
    have hs1 :
        (∑ r : Fin (m + l + 1),
          (-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx)) = 0 := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, sum_stencilOffset_eq_c3,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, stencilCoeffC1_def]
      ring
    rw [hs0, hs1, add_zero, mul_div_cancel_left₀ _ hdet]
  · simp only [Matrix.mulVec, dotProduct, taylorBasisMatrix_apply, Fin.mk_one, one_ne_zero,
      ↓reduceIte, taylorMinNormRightInv_apply]
    have hdiv : ∀ r : Fin (m + l + 1),
        stencilOffset m l r * dx *
          (((stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0 +
            (-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx)) /
            (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2)) =
        (stencilOffset m l r * dx *
          ((stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0) +
         stencilOffset m l r * dx *
          ((-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx))) /
          (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2) := fun r ↦ by ring
    simp_rw [hdiv]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hs0 :
        (∑ r : Fin (m + l + 1),
          stencilOffset m l r * dx *
            ((stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0)) = 0 := by
      have hterm : ∀ r : Fin (m + l + 1),
          stencilOffset m l r * dx *
            ((stencilCoeffC2 m l - stencilOffset m l r * stencilCoeffC3 m l) * y 0) =
          (stencilOffset m l r * stencilCoeffC2 m l -
            stencilOffset m l r ^ 2 * stencilCoeffC3 m l) * (dx * y 0) := fun r ↦ by ring
      simp_rw [hterm]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_stencilOffset_eq_c3,
        sum_stencilOffset_sq_eq_c2]
      ring
    have hs1 :
        (∑ r : Fin (m + l + 1),
          stencilOffset m l r * dx *
            ((-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx))) =
        (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2) * y 1 := by
      have hterm : ∀ r : Fin (m + l + 1),
          stencilOffset m l r * dx *
            ((-stencilCoeffC3 m l + stencilOffset m l r * stencilCoeffC1 m l) * (y 1 / dx)) =
          (-stencilOffset m l r * stencilCoeffC3 m l +
            stencilOffset m l r ^ 2 * stencilCoeffC1 m l) * y 1 := fun r ↦ by
        field_simp [hdx]
      simp_rw [hterm]
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
        sum_stencilOffset_eq_c3, sum_stencilOffset_sq_eq_c2]
      ring
    rw [hs0, hs1, zero_add, mul_div_cancel_left₀ _ hdet]

end TaylorBasis

/-! ### Closed-form Taylor-truncated sFOM weights and stability condition -/

section TaylorClosedForm

/-- Time-series Gram and time-derivative inner products `a, b, d, g, e` at DOF `i`
(Eq. `\eqref{extracoefs}`). -/
@[ext]
structure TimeSeriesInnerProds where
  /-- `a = \mathbf{u}_i^\top \mathbf{u}_i`. -/
  a : ℝ
  /-- `b = (\mathbf{u}_{x,i})^\top \mathbf{u}_{x,i}`. -/
  b : ℝ
  /-- `d = \mathbf{u}_i^\top \mathbf{u}_{x,i}`. -/
  d : ℝ
  /-- `g = \mathbf{u}_i^\top \mathbf{u}_{t,i}`. -/
  g : ℝ
  /-- `e = (\mathbf{u}_{x,i})^\top \mathbf{u}_{t,i}`. -/
  e : ℝ

/-- Construct `TimeSeriesInnerProds` from state, spatial-derivative, and time-derivative snapshot
vectors `u, ux, ut : Fin N → ℝ` (Eq. `\eqref{extracoefs}`). -/
@[expose] def TimeSeriesInnerProds.ofVectors {N : ℕ} (u ux ut : Fin N → ℝ) :
    TimeSeriesInnerProds where
  a := dotProduct u u
  b := dotProduct ux ux
  d := dotProduct u ux
  g := dotProduct u ut
  e := dotProduct ux ut

@[simp, grind =]
theorem TimeSeriesInnerProds.ofVectors_a {N : ℕ} (u ux ut : Fin N → ℝ) :
    (TimeSeriesInnerProds.ofVectors u ux ut).a = dotProduct u u := rfl

@[simp, grind =]
theorem TimeSeriesInnerProds.ofVectors_b {N : ℕ} (u ux ut : Fin N → ℝ) :
    (TimeSeriesInnerProds.ofVectors u ux ut).b = dotProduct ux ux := rfl

@[simp, grind =]
theorem TimeSeriesInnerProds.ofVectors_d {N : ℕ} (u ux ut : Fin N → ℝ) :
    (TimeSeriesInnerProds.ofVectors u ux ut).d = dotProduct u ux := rfl

@[simp, grind =]
theorem TimeSeriesInnerProds.ofVectors_g {N : ℕ} (u ux ut : Fin N → ℝ) :
    (TimeSeriesInnerProds.ofVectors u ux ut).g = dotProduct u ut := rfl

@[simp, grind =]
theorem TimeSeriesInnerProds.ofVectors_e {N : ℕ} (u ux ut : Fin N → ℝ) :
    (TimeSeriesInnerProds.ofVectors u ux ut).e = dotProduct ux ut := rfl

/-- The `2 × 2` spatial Gram determinant `a b - d^2`. -/
@[expose] def TimeSeriesInnerProds.gramDet (P : TimeSeriesInnerProds) : ℝ :=
  P.a * P.b - P.d ^ 2

/-- Definitional expansion of `TimeSeriesInnerProds.gramDet`. -/
theorem TimeSeriesInnerProds.gramDet_def (P : TimeSeriesInnerProds) :
    P.gramDet = P.a * P.b - P.d ^ 2 := rfl

/-- By Cauchy–Schwarz, `0 \le a b - d^2` for any vectors `u, ux : Fin N → ℝ`. -/
theorem TimeSeriesInnerProds.gramDet_nonneg {N : ℕ} (u ux ut : Fin N → ℝ) :
    0 ≤ (TimeSeriesInnerProds.ofVectors u ux ut).gramDet := by
  dsimp [TimeSeriesInnerProds.gramDet, TimeSeriesInnerProds.ofVectors, dotProduct]
  simp_rw [← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) u ux
  linarith

/-- Whenever `u` and `ux` are linearly independent in `Fin N → ℝ`, `0 < a b - d^2`. -/
theorem TimeSeriesInnerProds.gramDet_pos_of_linearIndependent {N : ℕ} {u ux : Fin N → ℝ}
    (hli : LinearIndependent ℝ ![u, ux]) (ut : Fin N → ℝ) :
    0 < (TimeSeriesInnerProds.ofVectors u ux ut).gramDet := by
  have hnonneg : 0 ≤ (TimeSeriesInnerProds.ofVectors u ux ut).gramDet :=
    TimeSeriesInnerProds.gramDet_nonneg u ux ut
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  dsimp [TimeSeriesInnerProds.gramDet, TimeSeriesInnerProds.ofVectors, dotProduct] at heq
  simp_rw [← sq] at heq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) u ux
  have heq' : (∑ i : Fin N, u i * ux i) ^ 2 =
      (∑ i : Fin N, u i ^ 2) * (∑ i : Fin N, ux i ^ 2) := by linarith
  have hcross := (Finset.sum_mul_sq_eq_sq_mul_sq_iff (Finset.univ : Finset (Fin N)) u ux).mp heq'
  by_cases hu0 : u = 0
  · have h0 := hli.ne_zero (0 : Fin 2)
    simp [hu0] at h0
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    have hux_eq : ∀ i, ux i = (ux i₀ / u i₀) * u i := fun i ↦ by
      have h := hcross i (Finset.mem_univ i) i₀ (Finset.mem_univ i₀)
      rw [div_mul_eq_mul_div, eq_div_iff hi₀]
      linarith
    have hdep := LinearIndependent.pair_iff.mp hli (ux i₀ / u i₀) (-1) (by
      ext i
      simp [hux_eq i, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    exact one_ne_zero (neg_eq_zero.mp hdep.2)

/-- Overdetermined `2 × 2` least-squares solution `\mathbf{y} = (y_0, y_1)^\top` of
`\begin{bmatrix}\mathbf{u}_i & \mathbf{u}_{x,i}\end{bmatrix} \mathbf{y} \approx
\mathbf{u}_i + \Delta t\,\mathbf{u}_{t,i}` (Eq. `\eqref{eqn:truncated-full}`). -/
@[expose] noncomputable def truncatedFullLS (P : TimeSeriesInnerProds) (dt : ℝ) : Fin 2 → ℝ :=
  ![1 + dt * (P.b * P.g - P.d * P.e) / P.gramDet,
    dt * (P.a * P.e - P.g * P.d) / P.gramDet]

/-- Definitional expansion of `truncatedFullLS`. -/
theorem truncatedFullLS_def (P : TimeSeriesInnerProds) (dt : ℝ) :
    truncatedFullLS P dt =
      ![1 + dt * (P.b * P.g - P.d * P.e) / P.gramDet,
        dt * (P.a * P.e - P.g * P.d) / P.gramDet] := rfl

/-- Coefficient `K_{1_i}` in the closed-form Taylor-truncated stencil weights
(Eq. `\eqref{anal_approx}`). -/
@[expose] noncomputable def taylorApproxK1 (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ) : ℝ :=
  stencilCoeffC2 m l * P.gramDet + stencilCoeffC2 m l * dt * (P.b * P.g - P.d * P.e) -
    stencilCoeffC3 m l * dt / dx * (P.a * P.e - P.g * P.d)

/-- Definitional expansion of `taylorApproxK1`. -/
theorem taylorApproxK1_def (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ) :
    taylorApproxK1 m l P dt dx =
      stencilCoeffC2 m l * P.gramDet + stencilCoeffC2 m l * dt * (P.b * P.g - P.d * P.e) -
        stencilCoeffC3 m l * dt / dx * (P.a * P.e - P.g * P.d) := rfl

/-- Coefficient `K_{2_i}` in the closed-form Taylor-truncated stencil weights
(Eq. `\eqref{anal_approx}`). -/
@[expose] noncomputable def taylorApproxK2 (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ) : ℝ :=
  -stencilCoeffC3 m l * P.gramDet - dt * stencilCoeffC3 m l * (P.b * P.g - P.d * P.e) +
    stencilCoeffC1 m l * dt / dx * (P.a * P.e - P.g * P.d)

/-- Definitional expansion of `taylorApproxK2`. -/
theorem taylorApproxK2_def (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ) :
    taylorApproxK2 m l P dt dx =
      -stencilCoeffC3 m l * P.gramDet - dt * stencilCoeffC3 m l * (P.b * P.g - P.d * P.e) +
        stencilCoeffC1 m l * dt / dx * (P.a * P.e - P.g * P.d) := rfl

/-- Closed-form Taylor-truncated stencil weight `(\bm{\beta}_i)_j =
\frac{K_{1_i} + j K_{2_i}}{(ab - d^2)(c_1 c_2 - c_3^2)}` (Eqs. `\eqref{approxD}`,
`\eqref{approx2}`). -/
@[expose] noncomputable def taylorApproxWeight (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ)
    (r : Fin (m + l + 1)) : ℝ :=
  (taylorApproxK1 m l P dt dx + stencilOffset m l r * taylorApproxK2 m l P dt dx) /
    (P.gramDet * (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2))

/-- Definitional expansion of `taylorApproxWeight`. -/
theorem taylorApproxWeight_def (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ)
    (r : Fin (m + l + 1)) :
    taylorApproxWeight m l P dt dx r =
      (taylorApproxK1 m l P dt dx + stencilOffset m l r * taylorApproxK2 m l P dt dx) /
        (P.gramDet * (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2)) := rfl

/-- **Exact equivalence of two-stage minimum-norm formula and closed-form stencil weights
(Eqs. `\eqref{eqn:lst-norm}`, `\eqref{approxD}`, `\eqref{approx2}`, `\eqref{anal_approx}`)**:
for `P.gramDet \ne 0` and `dx \ne 0`, `taylorMinNormRightInv m l dx (truncatedFullLS P dt)`
equals `taylorApproxWeight m l P dt dx` entrywise. -/
theorem taylorMinNormRightInv_eq_taylorApproxWeight (m l : ℕ) (P : TimeSeriesInnerProds)
    {dt dx : ℝ} (hP : P.gramDet ≠ 0) (hdx : dx ≠ 0) (r : Fin (m + l + 1)) :
    taylorMinNormRightInv m l dx (truncatedFullLS P dt) r =
      taylorApproxWeight m l P dt dx r := by
  dsimp [taylorMinNormRightInv, truncatedFullLS, taylorApproxWeight, taylorApproxK1,
    taylorApproxK2]
  field_simp [hP, hdx]
  ring

/-- **Sufficient Gershgorin / `\ell_1` stability condition (Eq. `\eqref{stab_theory}`)**:
when `(ab - d^2)(c_1 c_2 - c_3^2) > 0`, the row-wise `\ell_1` stability bound
`\sum_{j=-m}^l |(\bm{\beta}_i)_j| \le 1` holds if and only if
`\sum_{j=-m}^l |K_{1_i} + j K_{2_i}| \le (ab - d^2)(c_1 c_2 - c_3^2)`. -/
theorem taylorApprox_stability_iff (m l : ℕ) (P : TimeSeriesInnerProds) (dt dx : ℝ)
    (hden : 0 < P.gramDet * (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2)) :
    (∑ r : Fin (m + l + 1), |taylorApproxWeight m l P dt dx r|) ≤ 1 ↔
      (∑ r : Fin (m + l + 1),
        |taylorApproxK1 m l P dt dx + stencilOffset m l r * taylorApproxK2 m l P dt dx|) ≤
        P.gramDet * (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2) := by
  have habs : ∀ r : Fin (m + l + 1),
      |taylorApproxWeight m l P dt dx r| =
        |taylorApproxK1 m l P dt dx + stencilOffset m l r * taylorApproxK2 m l P dt dx| /
          (P.gramDet * (stencilCoeffC1 m l * stencilCoeffC2 m l - stencilCoeffC3 m l ^ 2)) := by
    intro r
    dsimp [taylorApproxWeight]
    rw [abs_div, abs_of_pos hden]
  simp_rw [habs]
  rw [← Finset.sum_div, div_le_one hden]

end TaylorClosedForm

/-! ### Subsection 3.2.1: 1D linear advection and the Sampling CFL theorem -/

section LinearAdvectionCFL

/-- Traveling-wave solution `u(x, t) = \cos(x + c t)` of the 1D linear advection equation
`\partial_t u = c \partial_x u` (Eq. `\eqref{linadv1d}`). -/
@[expose] noncomputable def advectionExactSol (c x t : ℝ) : ℝ :=
  Real.cos (x + c * t)

/-- Definitional expansion of `advectionExactSol`. -/
theorem advectionExactSol_def (c x t : ℝ) :
    advectionExactSol c x t = Real.cos (x + c * t) := rfl

/-- `u(x, t) = \cos(x + c t)` satisfies the 1D linear advection PDE
`\partial_t u(x, t) = c \partial_x u(x, t)` (Eq. `\eqref{linadv1d}`). -/
theorem advectionExactSol_pde (c x t : ℝ) :
    deriv (fun s ↦ advectionExactSol c x s) t =
      c * deriv (fun y ↦ advectionExactSol c y t) x := by
  simp_rw [advectionExactSol_def]
  have ht : deriv (fun s ↦ Real.cos (x + c * s)) t = -Real.sin (x + c * t) * c := by
    have h1 : HasDerivAt (fun s ↦ x + c * s) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_add x
    have h2 : HasDerivAt (Real.cos ∘ fun s ↦ x + c * s) (-Real.sin (x + c * t) * c) t :=
      (Real.hasDerivAt_cos (x + c * t)).comp t h1
    exact h2.deriv
  have hx : deriv (fun y ↦ Real.cos (y + c * t)) x = -Real.sin (x + c * t) := by
    have h1 : HasDerivAt (fun y ↦ y + c * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (c * t)
    simpa only [mul_one] using h1.cos.deriv
  rw [ht, hx]
  ring

/-- For any solution satisfying `\mathbf{u}_{t,i} = c\,\mathbf{u}_{x,i}` along the snapshot
trajectory (in particular `advectionExactSol`), the time-series inner products satisfy
`g = c d` and `e = c b`. -/
theorem advection_innerProds_relations {N : ℕ} (c : ℝ) (u ux : Fin N → ℝ) :
    let P := TimeSeriesInnerProds.ofVectors u ux (fun k ↦ c * ux k)
    P.g = c * P.d ∧ P.e = c * P.b := by
  intro P
  refine ⟨?_, ?_⟩
  · simp only [P, TimeSeriesInnerProds.ofVectors_g, TimeSeriesInnerProds.ofVectors_d, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [P, TimeSeriesInnerProds.ofVectors_e, TimeSeriesInnerProds.ofVectors_b, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Simplified closed-form symmetric-stencil (`m = l`) Taylor-truncated weights for 1D linear
advection `\partial_t u = c \partial_x u`:
`(\bm{\beta}_i)_j = \frac{1}{2m + 1} + j \frac{3 c \Delta t}{m(m + 1)(2m + 1)\Delta x}`. -/
@[expose] noncomputable def advectionTaylorApproxWeight (m : ℕ) (c dt dx : ℝ)
    (r : Fin (m + m + 1)) : ℝ :=
  1 / (2 * (m : ℝ) + 1) +
    stencilOffset m m r * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx))

/-- Definitional expansion of `advectionTaylorApproxWeight`. -/
theorem advectionTaylorApproxWeight_def (m : ℕ) (c dt dx : ℝ) (r : Fin (m + m + 1)) :
    advectionTaylorApproxWeight m c dt dx r =
      1 / (2 * (m : ℝ) + 1) +
        stencilOffset m m r * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) :=
  rfl

/-- For 1D linear advection (`\mathbf{u}_{t,i} = c \mathbf{u}_{x,i}`, hence `g = c d`, `e = c b`)
on a symmetric stencil (`l = m \ge 1`) with `ab - d^2 \ne 0` and `\Delta x \ne 0`,
`taylorApproxWeight` simplifies identically to `advectionTaylorApproxWeight`. -/
theorem taylorApproxWeight_advection {m : ℕ} (hm : 1 ≤ m) {c dt dx : ℝ} (hdx : dx ≠ 0)
    (P : TimeSeriesInnerProds) (hg : P.g = c * P.d) (he : P.e = c * P.b)
    (hgram : P.gramDet ≠ 0) (r : Fin (m + m + 1)) :
    taylorApproxWeight m m P dt dx r = advectionTaylorApproxWeight m c dt dx r := by
  obtain ⟨hc1, hc2, hc3⟩ := stencilCoeff_symmetric m
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
  have hdet : stencilCoeffC1 m m * stencilCoeffC2 m m - stencilCoeffC3 m m ^ 2 ≠ 0 :=
    (stencil_det_pos (by omega : 1 ≤ m + m)).ne'
  dsimp [taylorApproxWeight, taylorApproxK1, taylorApproxK2, advectionTaylorApproxWeight]
  rw [hc1, hc2, hc3, hg, he]
  have hbg : P.b * (c * P.d) - P.d * (c * P.b) = 0 := by ring
  have hae : P.a * (c * P.b) - c * P.d * P.d = c * P.gramDet := by
    dsimp [TimeSeriesInnerProds.gramDet]
    ring
  rw [hbg, hae]
  field_simp [hgram, hdx, hm0, hm1, h2m1]
  ring

private lemma sum_abs_advection_weights_eq_of_le {m : ℕ} (hm : 1 ≤ m) {c dt dx : ℝ}
    (hc : 0 < c) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : dt / dx ≤ ((m : ℝ) + 1) / (3 * c)) :
    (∑ r : Fin (m + m + 1), |advectionTaylorApproxWeight m c dt dx r|) = 1 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m1_pos : 0 < 2 * (m : ℝ) + 1 := by linarith
  have hden_pos : 0 < (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx := by positivity
  have hnonneg : ∀ r : Fin (m + m + 1), 0 ≤ advectionTaylorApproxWeight m c dt dx r := by
    intro r
    dsimp [advectionTaylorApproxWeight]
    have hj_ge : -(m : ℝ) ≤ stencilOffset m m r := by
      dsimp [stencilOffset]
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      linarith
    have hslope_nn : 0 ≤ 3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx) := by
      positivity
    have hprod : (-(m : ℝ)) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) ≤
        stencilOffset m m r * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) :=
      mul_le_mul_of_nonneg_right hj_ge hslope_nn
    have hcfl' : (m : ℝ) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) ≤
        1 / (2 * (m : ℝ) + 1) := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
      have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := h2m1_pos.ne'
      have hcfl_mul : 3 * c * dt ≤ ((m : ℝ) + 1) * dx := by
        have := (div_le_div_iff₀ hdx (by positivity)).mp hcfl
        linarith
      rw [← mul_div_assoc, div_le_div_iff₀ hden_pos h2m1_pos]
      have hscale : (m : ℝ) * (3 * c * dt) * (2 * (m : ℝ) + 1) ≤
          (m : ℝ) * (((m : ℝ) + 1) * dx) * (2 * (m : ℝ) + 1) := by
        have hm2m1_pos : 0 < (m : ℝ) * (2 * (m : ℝ) + 1) := by positivity
        nlinarith
      linarith
    linarith
  simp_rw [fun r ↦ abs_of_nonneg (hnonneg r)]
  dsimp [advectionTaylorApproxWeight]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_stencilOffset_eq_c3,
    (stencilCoeff_symmetric m).2.2, zero_mul, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hcard : ((m : ℝ) + (m : ℝ) + 1) * (1 / (2 * (m : ℝ) + 1)) = 1 := by
    field_simp [h2m1_pos.ne']
    ring
  exact hcard

/-- **Sampling CFL Theorem for 1D linear advection (Eq. `\eqref{CFL_linadv}`)**:
for `c > 0`, `\Delta x > 0`, `\Delta t \ge 0`, and symmetric stencil half-width `m \ge 1`, the
sufficient Gershgorin / `\ell_1` stability condition `\sum_{j=-m}^m |(\bm{\beta}_i)_j| \le 1`
holds **if and only if**
`\frac{\Delta t}{\Delta x} \le \frac{m + 1}{3 c}`. -/
theorem sampling_cfl_iff {m : ℕ} (hm : 1 ≤ m) {c dt dx : ℝ}
    (hc : 0 < c) (hdt : 0 ≤ dt) (hdx : 0 < dx) :
    (∑ r : Fin (m + m + 1), |advectionTaylorApproxWeight m c dt dx r|) ≤ 1 ↔
      dt / dx ≤ ((m : ℝ) + 1) / (3 * c) := by
  refine ⟨fun hsum ↦ ?_, fun hcfl ↦ (sum_abs_advection_weights_eq_of_le hm hc hdt hdx hcfl).le⟩
  by_contra hgt
  push Not at hgt
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have h2m1_pos : 0 < 2 * (m : ℝ) + 1 := by linarith
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := h2m1_pos.ne'
  let r0 : Fin (m + m + 1) := ⟨0, by omega⟩
  let rLast : Fin (m + m + 1) := ⟨m + m, by omega⟩
  have hr_ne : r0 ≠ rLast := by
    intro h
    have : (0 : ℕ) = m + m := congrArg Fin.val h
    omega
  have hsum_all : (∑ r : Fin (m + m + 1), advectionTaylorApproxWeight m c dt dx r) = 1 := by
    dsimp [advectionTaylorApproxWeight]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_stencilOffset_eq_c3,
      (stencilCoeff_symmetric m).2.2, zero_mul, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [h2m1]
    ring
  have hsplit_val : (∑ r : Fin (m + m + 1), advectionTaylorApproxWeight m c dt dx r) =
      advectionTaylorApproxWeight m c dt dx r0 +
        advectionTaylorApproxWeight m c dt dx rLast +
        ∑ r ∈ (Finset.univ.erase rLast).erase r0, advectionTaylorApproxWeight m c dt dx r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)]
    have hr0_mem : r0 ∈ Finset.univ.erase rLast :=
      Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_univ r0⟩
    rw [← Finset.add_sum_erase _ _ hr0_mem]
    ring
  have hrest : (∑ r ∈ (Finset.univ.erase rLast).erase r0,
      advectionTaylorApproxWeight m c dt dx r) ≤
      ∑ r ∈ (Finset.univ.erase rLast).erase r0,
        |advectionTaylorApproxWeight m c dt dx r| :=
    Finset.sum_le_sum fun r _ ↦ le_abs_self _
  have hsplit : (∑ r : Fin (m + m + 1), |advectionTaylorApproxWeight m c dt dx r|) =
      |advectionTaylorApproxWeight m c dt dx r0| +
        |advectionTaylorApproxWeight m c dt dx rLast| +
        ∑ r ∈ (Finset.univ.erase rLast).erase r0, |advectionTaylorApproxWeight m c dt dx r| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)]
    have hr0_mem : r0 ∈ Finset.univ.erase rLast :=
      Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_univ r0⟩
    rw [← Finset.add_sum_erase _ _ hr0_mem]
    ring
  have hstep_gt : 1 / (2 * (m : ℝ) + 1) <
      (m : ℝ) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) := by
    have hgt_mul : ((m : ℝ) + 1) * dx < 3 * c * dt := by
      have := (div_lt_div_iff₀ (by positivity) hdx).mp hgt
      linarith
    rw [← mul_div_assoc, div_lt_div_iff₀ h2m1_pos (by positivity)]
    have hscale : (m : ℝ) * (((m : ℝ) + 1) * dx) * (2 * (m : ℝ) + 1) <
        (m : ℝ) * (3 * c * dt) * (2 * (m : ℝ) + 1) := by
      have hm2m1_pos : 0 < (m : ℝ) * (2 * (m : ℝ) + 1) := by positivity
      nlinarith
    linarith
  have hr0_val : advectionTaylorApproxWeight m c dt dx r0 =
      1 / (2 * (m : ℝ) + 1) -
        (m : ℝ) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) := by
    dsimp [advectionTaylorApproxWeight, r0, stencilOffset]
    simp only [CharP.cast_eq_zero, zero_sub]
    ring
  have hrLast_val : advectionTaylorApproxWeight m c dt dx rLast =
      1 / (2 * (m : ℝ) + 1) +
        (m : ℝ) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) := by
    dsimp [advectionTaylorApproxWeight, rLast, stencilOffset]
    simp only [Nat.cast_add]
    ring
  have habs0 : |advectionTaylorApproxWeight m c dt dx r0| =
      (m : ℝ) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) -
        1 / (2 * (m : ℝ) + 1) := by
    rw [hr0_val, abs_of_neg (by linarith)]
    ring
  have habsLast : |advectionTaylorApproxWeight m c dt dx rLast| =
      1 / (2 * (m : ℝ) + 1) +
        (m : ℝ) * (3 * c * dt / ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * dx)) := by
    rw [hrLast_val, abs_of_nonneg (by positivity)]
  linarith

/-- **Closed-unit-disk eigenvalue stability under the Sampling CFL condition (Eqs.
`\eqref{eigs_discrete}`, `\eqref{GerSt}`, `\eqref{CFL_linadv}`)**: if every row of a discrete-time
linear sFOM matrix `A : Matrix ι ι ℝ` is supported on a symmetric `(2m + 1)`-point stencil with
weights `advectionTaylorApproxWeight m c dt dx` and the sampling CFL bound
`\frac{\Delta t}{\Delta x} \le \frac{m + 1}{3 c}` holds, then every complex eigenvalue
`\mu : \mathbb{C}` of `A` satisfies `\|\mu\| \le 1`. -/
theorem sampling_cfl_eigenvalue_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) {c dt dx : ℝ} (hc : 0 < c) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : dt / dx ≤ ((m : ℝ) + 1) / (3 * c))
    (A : Matrix ι ι ℝ) (stencilMap : ι → Fin (m + m + 1) ↪ ι)
    (hA_supp : ∀ i j : ι, j ∉ Set.range (stencilMap i) → A i j = 0)
    (hA_val : ∀ (i : ι) (r : Fin (m + m + 1)),
      A i (stencilMap i r) = advectionTaylorApproxWeight m c dt dx r)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ 1 := by
  classical
  refine eigenvalue_norm_le_one_of_row_l1_le_one A (fun i ↦ ?_) hμ
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (stencilMap i)))]
  · rw [Finset.sum_image (fun r₁ _ r₂ _ hr ↦ (stencilMap i).injective hr)]
    simp_rw [hA_val i]
    exact (sampling_cfl_iff hm hc hdt hdx).mpr hcfl
  · intro j _ hj
    have hj' : j ∉ Set.range (stencilMap i) := by
      simpa [Finset.mem_image] using hj
    rw [hA_supp i j hj', abs_zero]

/-- **Intended-domain non-vacuity witness**: for 1D linear advection `u(x, t) = \cos(x + t)`
(`c = 1`) on a symmetric 3-point stencil (`m = l = 1`) with `\Delta x = 1/100` and
`\Delta t = 1/200` (`\Delta t / \Delta x = 1/2 \le 2/3 = (1 + 1)/(3 \cdot 1)`), two time
snapshots `t_0 = 0, t_1 = \pi / 2` yield `0 < a b - d^2`, `0 < c_1 c_2 - c_3^2`, and
`\sum_{j=-1}^1 |(\bm{\beta}_i)_j| = 1 \le 1`. -/
theorem advection_intended_domain_witness :
    let u : Fin 2 → ℝ := ![1, 0]
    let ux : Fin 2 → ℝ := ![0, -1]
    let ut : Fin 2 → ℝ := ![0, -1]
    let P := TimeSeriesInnerProds.ofVectors u ux ut
    0 < P.gramDet ∧
      0 < stencilCoeffC1 1 1 * stencilCoeffC2 1 1 - stencilCoeffC3 1 1 ^ 2 ∧
      (1 / 200 : ℝ) / (1 / 100 : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) / (3 * 1) ∧
      (∑ r : Fin (1 + 1 + 1), |taylorApproxWeight 1 1 P (1 / 200) (1 / 100) r|) ≤ 1 := by
  intro u ux ut P
  have hgram : P.gramDet = 1 := by
    dsimp [P, TimeSeriesInnerProds.gramDet, TimeSeriesInnerProds.ofVectors, dotProduct, u, ux]
    norm_num [Fin.sum_univ_two]
  have hsdet : 0 < stencilCoeffC1 1 1 * stencilCoeffC2 1 1 - stencilCoeffC3 1 1 ^ 2 :=
    stencil_det_pos (by omega)
  have hcfl : (1 / 200 : ℝ) / (1 / 100 : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) / (3 * 1) := by norm_num
  have hadv : ∀ r : Fin (1 + 1 + 1),
      taylorApproxWeight 1 1 P (1 / 200) (1 / 100) r =
        advectionTaylorApproxWeight 1 1 (1 / 200) (1 / 100) r := by
    refine taylorApproxWeight_advection (by omega) (by norm_num) P ?_ ?_ (by linarith)
    · dsimp [P, TimeSeriesInnerProds.ofVectors, dotProduct, u, ux, ut]
      norm_num [Fin.sum_univ_two]
    · dsimp [P, TimeSeriesInnerProds.ofVectors, dotProduct, ux, ut]
      norm_num [Fin.sum_univ_two]
  refine ⟨by linarith, hsdet, hcfl, ?_⟩
  simp_rw [hadv]
  exact (sampling_cfl_iff (by omega) (by norm_num) (by norm_num) (by norm_num)).mpr hcfl

end LinearAdvectionCFL

end Papers.arxiv_2505_01244
