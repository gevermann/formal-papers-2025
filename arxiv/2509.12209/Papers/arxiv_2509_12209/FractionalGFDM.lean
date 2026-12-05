module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.FractionalTaylor
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FinCases

/-!
# Caputo GFDM Normal Matrix, Cholesky Factorization, and Discrete Operator

Formalizes the Caputo GFDM normal matrix $\mathcal{A}$, positive definiteness and unique
positive-diagonal lower-triangular Cholesky factorization via `TauCeti.cholesky`, moving
least-squares weights, exactness and basepoint consistency, and interior non-convergence from
Sections 2.2 and 4 of Devank Mishra, Sheerin Kayenat, and Amit K. Verma, *Generalized
Non-Standard Finite Difference Method for Fractional PDEs on Non-Uniform Grids*
(`arXiv:2509.12209`, building on `Papers.arxiv_2509_12209.FractionalTaylor`):

1. **Caputo GFDM matrix $\mathcal{A}$ and canonical Cholesky factorization**:
   `Papers.arxiv_2509_12209.caputoBasisVec`, `Papers.arxiv_2509_12209.caputoMatrix`,
   `Papers.arxiv_2509_12209.paperCaputoBasisVec`, `Papers.arxiv_2509_12209.paperCaputoMatrix`,
   `Papers.arxiv_2509_12209.caputoMatrix_posDef` / `paperCaputoMatrix_posDef`,
   `Papers.arxiv_2509_12209.caputoPosDefMatrix`, `Papers.arxiv_2509_12209.caputoMatrixCholesky`,
   `Papers.arxiv_2509_12209.existsUnique_cholesky_caputoMatrix`, and
   `Papers.arxiv_2509_12209.caputoMatrix_inv_eq_cholesky`.
2. **Caputo GFDM weights, exactness, and interior non-convergence**:
   `Papers.arxiv_2509_12209.caputoLambda`, `Papers.arxiv_2509_12209.caputoLambda0`,
   `Papers.arxiv_2509_12209.discreteCaputoDerivVec`,
   `Papers.arxiv_2509_12209.discreteCaputoDeriv`,
   `Papers.arxiv_2509_12209.discreteCaputoDeriv2`,
   `Papers.arxiv_2509_12209.discreteCaputoDerivVec_isMin`,
   `Papers.arxiv_2509_12209.sum_caputoLambda_mul_basisVec`,
   `Papers.arxiv_2509_12209.discreteCaputoDeriv_fractional_quadratic`,
   `Papers.arxiv_2509_12209.discreteCaputoDeriv_basepoint_scale_error`, and
   `Papers.arxiv_2509_12209.erratum3_interior_caputo_inconsistency`.

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Sec. 2.2 (L182–209, Lemma 1, Remark 2.1): `caputoBasisVec`, `caputoMatrix`,
    `caputoMatrix_posDef`, `caputoMatrixCholesky`, `existsUnique_cholesky_caputoMatrix`.
  - Sec. 2.2 (L210–224) & Sec. 4 (L285): `caputoLambda`, `caputoLambda0`,
    `discreteCaputoDerivVec`, `discreteCaputoDeriv`, `discreteCaputoDeriv2`,
    `discreteCaputoDeriv_fractional_quadratic`, `erratum3_interior_caputo_inconsistency`.

## Formalization notes

1. Sec. 2.2 (L176–224) and Sec. 4 (L285) assert interior consistency of the Usero Caputo GFDM
   scheme, refuted at $x_0 = 1/2$, $\alpha = 1/2$, $f(x) = x^3$
   (`Papers.arxiv_2509_12209.erratum3_interior_caputo_inconsistency`).
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped Matrix Topology

/-! ### 1. Caputo GFDM Matrix, Positive Definiteness, and Unique Cholesky Factorization -/

section CaputoMatrixAndCholesky

/-- Two-dimensional Caputo GFDM local basis vector
$C(x) = [\Delta_1(x)/\Gamma(\alpha + 1), \Delta_2(x)/\Gamma(2\alpha + 1)]^T$ anchored at $a = 0$
using `repairedDelta`. -/
@[expose] noncomputable def caputoBasisVec (α x₀ x : ℝ) : Fin 2 → ℝ :=
  ![repairedDelta 1 α 0 x₀ x / Real.Gamma (α + 1),
    repairedDelta 2 α 0 x₀ x / Real.Gamma (2 * α + 1)]

lemma caputoBasisVec_def (α x₀ x : ℝ) :
    caputoBasisVec α x₀ x =
      ![repairedDelta 1 α 0 x₀ x / Real.Gamma (α + 1),
        repairedDelta 2 α 0 x₀ x / Real.Gamma (2 * α + 1)] := rfl

@[simp] theorem caputoBasisVec_zero (α x₀ x : ℝ) :
    caputoBasisVec α x₀ x 0 = repairedDelta 1 α 0 x₀ x / Real.Gamma (α + 1) := rfl
@[simp] theorem caputoBasisVec_one (α x₀ x : ℝ) :
    caputoBasisVec α x₀ x 1 = repairedDelta 2 α 0 x₀ x / Real.Gamma (2 * α + 1) := rfl

/-- Paper-literal two-dimensional Caputo GFDM local basis vector using `paperDelta`. -/
@[expose] noncomputable def paperCaputoBasisVec (α x₀ x : ℝ) : Fin 2 → ℝ :=
  ![paperDelta 1 α 0 x₀ x / Real.Gamma (α + 1),
    paperDelta 2 α 0 x₀ x / Real.Gamma (2 * α + 1)]

lemma paperCaputoBasisVec_def (α x₀ x : ℝ) :
    paperCaputoBasisVec α x₀ x =
      ![paperDelta 1 α 0 x₀ x / Real.Gamma (α + 1),
        paperDelta 2 α 0 x₀ x / Real.Gamma (2 * α + 1)] := rfl

@[simp] theorem paperCaputoBasisVec_zero (α x₀ x : ℝ) :
    paperCaputoBasisVec α x₀ x 0 = paperDelta 1 α 0 x₀ x / Real.Gamma (α + 1) := rfl
@[simp] theorem paperCaputoBasisVec_one (α x₀ x : ℝ) :
    paperCaputoBasisVec α x₀ x 1 = paperDelta 2 α 0 x₀ x / Real.Gamma (2 * α + 1) := rfl

private noncomputable def weightedGram {s : ℕ} (w : Fin s → ℝ)
    (v : Fin s → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin s, (w i) ^ 2 • Matrix.vecMulVec (v i) (v i)

private lemma weightedGram_isSymm {s : ℕ} (w : Fin s → ℝ) (v : Fin s → Fin 2 → ℝ) :
    (weightedGram w v).IsSymm := by
  ext i j
  simp only [weightedGram, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma weightedGram_dotProduct_mulVec {s : ℕ} (w : Fin s → ℝ) (v : Fin s → Fin 2 → ℝ)
    (z : Fin 2 → ℝ) :
    z ⬝ᵥ (weightedGram w v *ᵥ z) = ∑ i : Fin s, (w i) ^ 2 * (v i ⬝ᵥ z) ^ 2 := by
  simp only [weightedGram, dotProduct_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Fin.sum_univ_two]; ring

private lemma weightedGram_posSemidef {s : ℕ} (w : Fin s → ℝ) (v : Fin s → Fin 2 → ℝ) :
    (weightedGram w v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (weightedGram_isSymm w v)) fun z ↦ ?_
  simp only [star_trivial, weightedGram_dotProduct_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

private lemma weightedGram_posDef_of_two_rows {s : ℕ} (w : Fin s → ℝ) (v : Fin s → Fin 2 → ℝ)
    (hdet : ∃ i j : Fin s, w i ≠ 0 ∧ w j ≠ 0 ∧ v i 0 * v j 1 - v i 1 * v j 0 ≠ 0) :
    (weightedGram w v).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (weightedGram_isSymm w v), fun z hz ↦ ?_⟩
  simp only [star_trivial, weightedGram_dotProduct_mulVec]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ by positivity) fun hzero ↦ hz ?_
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hzero.symm
  obtain ⟨i, j, hwi, hwj, hij⟩ := hdet
  have hdot0 (k : Fin s) (hwk : w k ≠ 0) : v k 0 * z 0 + v k 1 * z 1 = 0 := by
    have hk := mul_eq_zero.mp (hterm k (Finset.mem_univ k))
    simpa [dotProduct, Fin.sum_univ_two, hwk] using hk
  have hvi := hdot0 i hwi; have hvj := hdot0 j hwj
  ext k; fin_cases k
  · exact (mul_eq_zero.mp (show (v i 0 * v j 1 - v i 1 * v j 0) * z 0 = 0 by
      linear_combination v j 1 * hvi - v i 1 * hvj)).resolve_left hij
  · exact (mul_eq_zero.mp (show (v i 0 * v j 1 - v i 1 * v j 0) * z 1 = 0 by
      linear_combination v i 0 * hvj - v j 0 * hvi)).resolve_left hij

/-- Weighted Caputo GFDM normal matrix $\mathcal{A} = \sum_{i=1}^s w_i^2 C_i C_i^T$ associated with
a star stencil `S` and fractional order `α`. -/
@[expose] noncomputable def caputoMatrix {s : ℕ} (S : StarStencil s) (α : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin s, (S.weight i) ^ 2 •
    Matrix.vecMulVec (caputoBasisVec α S.center (S.nbr i)) (caputoBasisVec α S.center (S.nbr i))

lemma caputoMatrix_def {s : ℕ} (S : StarStencil s) (α : ℝ) :
    caputoMatrix S α = ∑ i : Fin s, (S.weight i) ^ 2 •
      Matrix.vecMulVec (caputoBasisVec α S.center (S.nbr i))
        (caputoBasisVec α S.center (S.nbr i)) := rfl

/-- Paper-literal weighted Caputo GFDM normal matrix built from `paperCaputoBasisVec`. -/
@[expose] noncomputable def paperCaputoMatrix {s : ℕ} (S : StarStencil s) (α : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin s, (S.weight i) ^ 2 •
    Matrix.vecMulVec (paperCaputoBasisVec α S.center (S.nbr i))
      (paperCaputoBasisVec α S.center (S.nbr i))

lemma paperCaputoMatrix_def {s : ℕ} (S : StarStencil s) (α : ℝ) :
    paperCaputoMatrix S α = ∑ i : Fin s, (S.weight i) ^ 2 •
      Matrix.vecMulVec (paperCaputoBasisVec α S.center (S.nbr i))
        (paperCaputoBasisVec α S.center (S.nbr i)) := rfl

/-- `caputoMatrix S α` is symmetric. -/
theorem caputoMatrix_isSymm {s : ℕ} (S : StarStencil s) (α : ℝ) : (caputoMatrix S α).IsSymm :=
  weightedGram_isSymm S.weight (fun i ↦ caputoBasisVec α S.center (S.nbr i))

/-- `paperCaputoMatrix S α` is symmetric. -/
theorem paperCaputoMatrix_isSymm {s : ℕ} (S : StarStencil s) (α : ℝ) :
    (paperCaputoMatrix S α).IsSymm :=
  weightedGram_isSymm S.weight (fun i ↦ paperCaputoBasisVec α S.center (S.nbr i))

/-- `caputoMatrix S α` is always positive semidefinite. -/
theorem caputoMatrix_posSemidef {s : ℕ} (S : StarStencil s) (α : ℝ) :
    (caputoMatrix S α).PosSemidef :=
  weightedGram_posSemidef S.weight (fun i ↦ caputoBasisVec α S.center (S.nbr i))

/-- `paperCaputoMatrix S α` is always positive semidefinite. -/
theorem paperCaputoMatrix_posSemidef {s : ℕ} (S : StarStencil s) (α : ℝ) :
    (paperCaputoMatrix S α).PosSemidef :=
  weightedGram_posSemidef S.weight (fun i ↦ paperCaputoBasisVec α S.center (S.nbr i))

private lemma basisVec_det_formula {α x₀ x₁ x₂ c : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    let v : ℝ → Fin 2 → ℝ := fun x ↦
      ![(x ^ α - x₀ ^ α) / Real.Gamma (α + 1),
        (x ^ (2 * α) - x₀ ^ (2 * α) + c * x₀ ^ α * (x ^ α - x₀ ^ α)) /
          Real.Gamma (2 * α + 1)]
    v x₁ 0 * v x₂ 1 - v x₁ 1 * v x₂ 0 =
      (x₁ ^ α - x₀ ^ α) * (x₂ ^ α - x₀ ^ α) * (x₂ ^ α - x₁ ^ α) /
        (Real.Gamma (α + 1) * Real.Gamma (2 * α + 1)) := by
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ^ (2 * α) = (x ^ α) ^ 2 := fun hx ↦ by
    rw [mul_comm 2 α, Real.rpow_mul hx, Real.rpow_two]
  dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsq hx₀, hsq hx₁, hsq hx₂]; ring

private lemma caputoBasisVec_eq_canonical (α x₀ x : ℝ) :
    caputoBasisVec α x₀ x =
      ![(x ^ α - x₀ ^ α) / Real.Gamma (α + 1),
        (x ^ (2 * α) - x₀ ^ (2 * α) +
          (-(Real.Gamma (2 * α + 1) / (Real.Gamma (α + 1)) ^ 2)) * x₀ ^ α *
            (x ^ α - x₀ ^ α)) / Real.Gamma (2 * α + 1)] := by
  ext k; fin_cases k
  · simp [caputoBasisVec, repairedDelta_one]
  · simp [caputoBasisVec, repairedDelta_two, repairedDelta_one]; ring

private lemma paperCaputoBasisVec_eq_canonical (α x₀ x : ℝ) :
    paperCaputoBasisVec α x₀ x =
      ![(x ^ α - x₀ ^ α) / Real.Gamma (α + 1),
        (x ^ (2 * α) - x₀ ^ (2 * α) +
          (Real.Gamma (2 * α + 1) / (Real.Gamma (α + 1)) ^ 2) * x₀ ^ α *
            (x ^ α - x₀ ^ α)) / Real.Gamma (2 * α + 1)] := by
  ext k; fin_cases k
  · simp [paperCaputoBasisVec, paperDelta_one]
  · simp [paperCaputoBasisVec, paperDelta_two, paperDelta_one]

/-- Exact $2 \times 2$ determinant identity for two Caputo GFDM basis vectors at nonnegative
nodes $x_0, x_1, x_2 \ge 0$. -/
theorem caputoBasisVec_det_eq {α x₀ x₁ x₂ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    Matrix.det (Matrix.of ![caputoBasisVec α x₀ x₁, caputoBasisVec α x₀ x₂]) =
      (x₁ ^ α - x₀ ^ α) * (x₂ ^ α - x₀ ^ α) * (x₂ ^ α - x₁ ^ α) /
        (Real.Gamma (α + 1) * Real.Gamma (2 * α + 1)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    caputoBasisVec_eq_canonical]
  exact basisVec_det_formula (α := α)
    (c := -(Real.Gamma (2 * α + 1) / (Real.Gamma (α + 1)) ^ 2)) hx₀ hx₁ hx₂

private lemma weightedGram_canonical_posDef {s : ℕ} {S : StarStencil s} {α c : ℝ}
    {v : Fin s → Fin 2 → ℝ} (hα : 0 < α) (hc : 0 ≤ S.center) (hn : ∀ i, 0 ≤ S.nbr i)
    (hS : S.IsNonDegenerate)
    (hv : ∀ k, v k = ![(S.nbr k ^ α - S.center ^ α) / Real.Gamma (α + 1),
      (S.nbr k ^ (2 * α) - S.center ^ (2 * α) + c * S.center ^ α *
        (S.nbr k ^ α - S.center ^ α)) / Real.Gamma (2 * α + 1)]) :
    (weightedGram S.weight v).PosDef := by
  obtain ⟨i, j, _, hwi, hwj, hni, hnj, hnij⟩ := (StarStencil.isNonDegenerate_iff S).mp hS
  refine weightedGram_posDef_of_two_rows S.weight v ⟨i, j, hwi, hwj, ?_⟩
  have hinj : InjOn (fun x : ℝ ↦ x ^ α) (Ici 0) :=
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hα).injOn
  have hdet := basisVec_det_formula (α := α) (c := c) hc (hn i) (hn j)
  dsimp only at hdet; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  rw [hv i, hv j]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hdet]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr fun h ↦ hni (hinj (hn i) hc h))
      (sub_ne_zero.mpr fun h ↦ hnj (hinj (hn j) hc h)))
      (sub_ne_zero.mpr fun h ↦ hnij.symm (hinj (hn j) (hn i) h)))
    (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')

/-- Positive definiteness of `caputoMatrix S α` for every $\alpha > 0$ and non-degenerate
stencil `S` on nonnegative nodes (without requiring `(A1)` or `(A2)`). -/
theorem caputoMatrix_posDef {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα : 0 < α) (hc : 0 ≤ S.center) (hn : ∀ i, 0 ≤ S.nbr i) (hS : S.IsNonDegenerate) :
    (caputoMatrix S α).PosDef :=
  weightedGram_canonical_posDef hα hc hn hS fun k ↦ caputoBasisVec_eq_canonical α S.center (S.nbr k)

/-- Positive definiteness of `paperCaputoMatrix S α` for every $\alpha > 0$ and
non-degenerate stencil `S` on nonnegative nodes (without requiring `(A1)` or `(A2)`). -/
theorem paperCaputoMatrix_posDef {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα : 0 < α) (hc : 0 ≤ S.center) (hn : ∀ i, 0 ≤ S.nbr i) (hS : S.IsNonDegenerate) :
    (paperCaputoMatrix S α).PosDef :=
  weightedGram_canonical_posDef hα hc hn hS fun k ↦
    paperCaputoBasisVec_eq_canonical α S.center (S.nbr k)

/-- A single-neighbor star stencil (`s = 1`) can never satisfy `StarStencil.IsNonDegenerate`. -/
theorem not_isNonDegenerate_one (S : StarStencil 1) : ¬ S.IsNonDegenerate := by
  rw [StarStencil.isNonDegenerate_iff]
  rintro ⟨i, j, hij, _⟩; exact hij (Subsingleton.elim i j)

/-- A single-neighbor star stencil (`s = 1`) produces a singular Caputo matrix (`det = 0`) that is
never positive definite. -/
theorem not_posDef_caputoMatrix_one (S : StarStencil 1) (α : ℝ) : ¬ (caputoMatrix S α).PosDef := by
  intro hpd
  have hdet_pos : 0 < (caputoMatrix S α).det := hpd.det_pos
  have hdet_zero : (caputoMatrix S α).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [caputoMatrix_def, Fin.sum_univ_one, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    ring
  linarith

/-- Non-vacuity and sharpness witness for `caputoMatrix_posDef`: on
`StarStencil.sampleTwoSidedStencil` with $\alpha = 1/2$, `caputoMatrix` is positive definite,
even for functions such as $t \mapsto t^{1/2}$ that fail condition `(A1)`. -/
theorem sampleTwoSidedStencil_caputoMatrix_posDef :
    (caputoMatrix StarStencil.sampleTwoSidedStencil (1 / 2)).PosDef ∧
      ¬ IsCaputoTaylorClassA1 (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  obtain ⟨hnd, hui⟩ := StarStencil.sampleTwoSidedStencil_isNonDegenerate_and_inUnitInterval
  rw [StarStencil.inUnitInterval_iff] at hui
  exact ⟨caputoMatrix_posDef (by norm_num) hui.1.1 (fun i ↦ (hui.2 i).1) hnd,
    not_isCaputoTaylorClassA1_rpow_half⟩

/-- Package `(caputoMatrix S α).PosDef` as a canonical `TauCeti.PosDefMatrix 2`. -/
@[expose] noncomputable def caputoPosDefMatrix {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) : TauCeti.PosDefMatrix 2 :=
  ⟨⟨caputoMatrix S α, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩

lemma caputoPosDefMatrix_def {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) :
    caputoPosDefMatrix hA =
      ⟨⟨caputoMatrix S α, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩ := rfl

/-- Canonical positive-diagonal lower-triangular Cholesky factor $L$ of `caputoMatrix S α`
from `TauCeti.cholesky`. -/
@[expose] noncomputable def caputoMatrixCholesky {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) : TauCeti.PosDiagLowerTriangular 2 :=
  TauCeti.cholesky (caputoPosDefMatrix hA)

lemma caputoMatrixCholesky_def {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) :
    caputoMatrixCholesky hA = TauCeti.cholesky (caputoPosDefMatrix hA) := rfl

/-- Cholesky reconstruction identity
`(caputoMatrixCholesky hA).1 * ((caputoMatrixCholesky hA).1)ᵀ = caputoMatrix S α`. -/
@[simp, grind =]
theorem caputoMatrixCholesky_mul_transpose {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) :
    (caputoMatrixCholesky hA).1 * ((caputoMatrixCholesky hA).1)ᵀ = caputoMatrix S α :=
  TauCeti.cholesky_mul_transpose (caputoPosDefMatrix hA)

/-- Unique positive-diagonal lower-triangular Cholesky factorization for `caputoMatrix S α`. -/
theorem existsUnique_cholesky_caputoMatrix {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα : 0 < α) (hc : 0 ≤ S.center) (hn : ∀ i, 0 ≤ S.nbr i) (hS : S.IsNonDegenerate) :
    ∃! L : TauCeti.PosDiagLowerTriangular 2, L.1 * L.1ᵀ = caputoMatrix S α :=
  let hA := caputoMatrix_posDef hα hc hn hS
  ⟨caputoMatrixCholesky hA, caputoMatrixCholesky_mul_transpose hA, fun L hL ↦
    TauCeti.eq_cholesky_of_mul_transpose_self_eq (caputoPosDefMatrix hA) L hL⟩

/-- Inverse of `caputoMatrix S α` expressed via its canonical Cholesky factor:
$\mathcal{A}^{-1} = (L^T)^{-1} L^{-1}$. -/
theorem caputoMatrix_inv_eq_cholesky {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα : 0 < α) (hc : 0 ≤ S.center) (hn : ∀ i, 0 ≤ S.nbr i) (hS : S.IsNonDegenerate) :
    (caputoMatrix S α)⁻¹ =
      ((caputoMatrixCholesky (caputoMatrix_posDef hα hc hn hS)).1ᵀ)⁻¹ *
        ((caputoMatrixCholesky (caputoMatrix_posDef hα hc hn hS)).1)⁻¹ := by
  conv_lhs => rw [← caputoMatrixCholesky_mul_transpose (caputoMatrix_posDef hα hc hn hS)]
  exact Matrix.mul_inv_rev _ _

end CaputoMatrixAndCholesky

/-! ### 2. Caputo GFDM Weights, Discrete Derivative, Exactness, and Erratum 3 -/

section DiscreteCaputoDerivative

/-- Caputo GFDM neighbor weight vector $\Lambda_i = w_i^2 \mathcal{A}^{-1} C_i$. -/
@[expose] noncomputable def caputoLambda {s : ℕ} (S : StarStencil s) (α : ℝ) (i : Fin s) :
    Fin 2 → ℝ :=
  (S.weight i) ^ 2 • ((caputoMatrix S α)⁻¹ *ᵥ caputoBasisVec α S.center (S.nbr i))

lemma caputoLambda_def {s : ℕ} (S : StarStencil s) (α : ℝ) (i : Fin s) :
    caputoLambda S α i =
      (S.weight i) ^ 2 • ((caputoMatrix S α)⁻¹ *ᵥ caputoBasisVec α S.center (S.nbr i)) := rfl

/-- Caputo GFDM central weight vector $\Lambda_0 = \sum_{i=1}^s w_i^2 \mathcal{A}^{-1} C_i$. -/
@[expose] noncomputable def caputoLambda0 {s : ℕ} (S : StarStencil s) (α : ℝ) : Fin 2 → ℝ :=
  ∑ i : Fin s, caputoLambda S α i

lemma caputoLambda0_def {s : ℕ} (S : StarStencil s) (α : ℝ) :
    caputoLambda0 S α = ∑ i : Fin s, caputoLambda S α i := rfl

/-- Two-component discrete Caputo GFDM derivative vector
$\mathcal{D} = -U_0 \Lambda_0 + \sum_{i=1}^s U_i \Lambda_i$. -/
@[expose] noncomputable def discreteCaputoDerivVec {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) : Fin 2 → ℝ :=
  (-U₀) • caputoLambda0 S α + ∑ i : Fin s, U i • caputoLambda S α i

lemma discreteCaputoDerivVec_def {s : ℕ} (S : StarStencil s) (α U₀ : ℝ) (U : Fin s → ℝ) :
    discreteCaputoDerivVec S α U₀ U =
      (-U₀) • caputoLambda0 S α + ∑ i : Fin s, U i • caputoLambda S α i := rfl

/-- Difference form $\mathcal{D} = \sum_{i=1}^s (U_i - U_0) \Lambda_i$. -/
theorem discreteCaputoDerivVec_eq_sum_sub {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) :
    discreteCaputoDerivVec S α U₀ U = ∑ i : Fin s, (U i - U₀) • caputoLambda S α i := by
  rw [discreteCaputoDerivVec_def, caputoLambda0_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, add_comm (-U₀) (U i), sub_eq_add_neg]

/-- Discrete Caputo GFDM approximation to $D_0^\alpha u(x_0)$ (first component). -/
@[expose] noncomputable def discreteCaputoDeriv {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) : ℝ := discreteCaputoDerivVec S α U₀ U 0

lemma discreteCaputoDeriv_def {s : ℕ} (S : StarStencil s) (α U₀ : ℝ) (U : Fin s → ℝ) :
    discreteCaputoDeriv S α U₀ U = discreteCaputoDerivVec S α U₀ U 0 := rfl

/-- Discrete Caputo GFDM approximation to $D_0^{2\alpha} u(x_0)$ (second component). -/
@[expose] noncomputable def discreteCaputoDeriv2 {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) : ℝ := discreteCaputoDerivVec S α U₀ U 1

lemma discreteCaputoDeriv2_def {s : ℕ} (S : StarStencil s) (α U₀ : ℝ) (U : Fin s → ℝ) :
    discreteCaputoDeriv2 S α U₀ U = discreteCaputoDerivVec S α U₀ U 1 := rfl

/-- Weighted moving least-squares residual
$F(\mathcal{D}) = \sum_{i=1}^s (U_0 - U_i + C_i^T \mathcal{D})^2 w_i^2$. -/
@[expose] noncomputable def caputoResidual {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) (D : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin s, (U₀ - U i + caputoBasisVec α S.center (S.nbr i) ⬝ᵥ D) ^ 2 * (S.weight i) ^ 2

lemma caputoResidual_def {s : ℕ} (S : StarStencil s) (α U₀ : ℝ) (U : Fin s → ℝ) (D : Fin 2 → ℝ) :
    caputoResidual S α U₀ U D =
      ∑ i : Fin s, (U₀ - U i + caputoBasisVec α S.center (S.nbr i) ⬝ᵥ D) ^ 2 * (S.weight i) ^ 2 :=
  rfl

/-- Paper-literal Caputo GFDM neighbor weight vector. -/
@[expose] noncomputable def paperCaputoLambda {s : ℕ} (S : StarStencil s) (α : ℝ) (i : Fin s) :
    Fin 2 → ℝ :=
  (S.weight i) ^ 2 • ((paperCaputoMatrix S α)⁻¹ *ᵥ paperCaputoBasisVec α S.center (S.nbr i))

lemma paperCaputoLambda_def {s : ℕ} (S : StarStencil s) (α : ℝ) (i : Fin s) :
    paperCaputoLambda S α i = (S.weight i) ^ 2 •
      ((paperCaputoMatrix S α)⁻¹ *ᵥ paperCaputoBasisVec α S.center (S.nbr i)) := rfl

/-- Paper-literal Caputo GFDM central weight vector $\sum_{i=1}^s \Lambda_i^{\mathrm{pap}}$. -/
@[expose] noncomputable def paperCaputoLambda0 {s : ℕ} (S : StarStencil s) (α : ℝ) : Fin 2 → ℝ :=
  ∑ i : Fin s, paperCaputoLambda S α i

lemma paperCaputoLambda0_def {s : ℕ} (S : StarStencil s) (α : ℝ) :
    paperCaputoLambda0 S α = ∑ i : Fin s, paperCaputoLambda S α i := rfl

/-- Paper-literal two-component discrete Caputo GFDM derivative vector. -/
@[expose] noncomputable def paperDiscreteCaputoDerivVec {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) : Fin 2 → ℝ :=
  (-U₀) • paperCaputoLambda0 S α + ∑ i : Fin s, U i • paperCaputoLambda S α i

lemma paperDiscreteCaputoDerivVec_def {s : ℕ} (S : StarStencil s) (α U₀ : ℝ) (U : Fin s → ℝ) :
    paperDiscreteCaputoDerivVec S α U₀ U =
      (-U₀) • paperCaputoLambda0 S α + ∑ i : Fin s, U i • paperCaputoLambda S α i := rfl

/-- Paper-literal discrete Caputo GFDM approximation to $D_0^\alpha u(x_0)$. -/
@[expose] noncomputable def paperDiscreteCaputoDeriv {s : ℕ} (S : StarStencil s) (α U₀ : ℝ)
    (U : Fin s → ℝ) : ℝ := paperDiscreteCaputoDerivVec S α U₀ U 0

lemma paperDiscreteCaputoDeriv_def {s : ℕ} (S : StarStencil s) (α U₀ : ℝ) (U : Fin s → ℝ) :
    paperDiscreteCaputoDeriv S α U₀ U = paperDiscreteCaputoDerivVec S α U₀ U 0 := rfl

private lemma weightedGram_mulVec_derivVec {s : ℕ} (w : Fin s → ℝ) (v : Fin s → Fin 2 → ℝ)
    (hM : (weightedGram w v).PosDef) (U₀ : ℝ) (U : Fin s → ℝ) :
    let M := weightedGram w v
    let D := ∑ i : Fin s, (U i - U₀) • ((w i) ^ 2 • (M⁻¹ *ᵥ v i))
    M *ᵥ D = ∑ i : Fin s, ((w i) ^ 2 * (U i - U₀)) • v i := by
  dsimp only; set M := weightedGram w v
  have hMM : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec,
    smul_smul, mul_comm (U i - U₀) ((w i) ^ 2)]

/-- Normal equation $\mathcal{A} \mathcal{D} = \sum_{i=1}^s w_i^2 (U_i - U_0) C_i$ when
$\mathcal{A}$ is positive definite. -/
theorem caputoMatrix_mulVec_discreteCaputoDerivVec {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) (U₀ : ℝ) (U : Fin s → ℝ) :
    caputoMatrix S α *ᵥ discreteCaputoDerivVec S α U₀ U =
      ∑ i : Fin s, ((S.weight i) ^ 2 * (U i - U₀)) • caputoBasisVec α S.center (S.nbr i) := by
  rw [discreteCaputoDerivVec_eq_sum_sub]
  exact weightedGram_mulVec_derivVec S.weight (fun i ↦ caputoBasisVec α S.center (S.nbr i))
    hA U₀ U

/-- Quadratic completion identity for `caputoResidual` about `discreteCaputoDerivVec`. -/
theorem caputoResidual_eq_add_quad {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) (U₀ : ℝ) (U : Fin s → ℝ) (D : Fin 2 → ℝ) :
    let Dopt := discreteCaputoDerivVec S α U₀ U
    caputoResidual S α U₀ U D =
      caputoResidual S α U₀ U Dopt + (D - Dopt) ⬝ᵥ (caputoMatrix S α *ᵥ (D - Dopt)) := by
  dsimp only; set Dopt := discreteCaputoDerivVec S α U₀ U; set δ := D - Dopt
  let C := fun i ↦ caputoBasisVec α S.center (S.nbr i)
  have hexp : ∀ i : Fin s, (U₀ - U i + C i ⬝ᵥ (Dopt + δ)) ^ 2 * (S.weight i) ^ 2 =
      (U₀ - U i + C i ⬝ᵥ Dopt) ^ 2 * (S.weight i) ^ 2 +
        2 * ((U₀ - U i + C i ⬝ᵥ Dopt) * (S.weight i) ^ 2) * (C i ⬝ᵥ δ) +
        (S.weight i) ^ 2 * (C i ⬝ᵥ δ) ^ 2 := fun i ↦ by rw [dotProduct_add]; ring
  rw [caputoResidual_def, caputoResidual_def, show D = Dopt + δ by simp [δ]]
  simp_rw [C] at hexp; simp_rw [hexp, Finset.sum_add_distrib]
  have hcross_vec : ∑ i : Fin s, ((U₀ - U i + C i ⬝ᵥ Dopt) * (S.weight i) ^ 2) • C i = 0 := by
    have hAD :
        caputoMatrix S α *ᵥ Dopt = ∑ i : Fin s, ((S.weight i) ^ 2 * (C i ⬝ᵥ Dopt)) • C i := by
      simp only [caputoMatrix_def, Matrix.sum_mulVec, Matrix.smul_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvv : Matrix.vecMulVec (C i) (C i) *ᵥ Dopt = (C i ⬝ᵥ Dopt) • C i := by
        ext k; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul, Fin.sum_univ_two]; ring
      rw [hvv, smul_smul]
    rw [show ∑ i : Fin s, ((U₀ - U i + C i ⬝ᵥ Dopt) * (S.weight i) ^ 2) • C i =
        caputoMatrix S α *ᵥ Dopt - ∑ i : Fin s, ((S.weight i) ^ 2 * (U i - U₀)) • C i by
          rw [hAD, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul]; congr 1; ring,
      caputoMatrix_mulVec_discreteCaputoDerivVec hA U₀ U, sub_self]
  have hcross :
      ∑ i : Fin s, 2 * ((U₀ - U i + C i ⬝ᵥ Dopt) * (S.weight i) ^ 2) * (C i ⬝ᵥ δ) = 0 := by
    rw [show ∑ i : Fin s, 2 * ((U₀ - U i + C i ⬝ᵥ Dopt) * (S.weight i) ^ 2) * (C i ⬝ᵥ δ) =
        2 * ((∑ i : Fin s, ((U₀ - U i + C i ⬝ᵥ Dopt) * (S.weight i) ^ 2) • C i) ⬝ᵥ δ) by
          simp only [Finset.mul_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring, hcross_vec, zero_dotProduct, mul_zero]
  rw [hcross, add_zero]
  exact congrArg (_ + ·) (weightedGram_dotProduct_mulVec S.weight C δ).symm

/-- Unique global optimality of `discreteCaputoDerivVec` for `caputoResidual` when
`caputoMatrix S α` is positive definite. -/
theorem discreteCaputoDerivVec_isMin {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) (U₀ : ℝ) (U : Fin s → ℝ) :
    (∀ D : Fin 2 → ℝ,
        caputoResidual S α U₀ U (discreteCaputoDerivVec S α U₀ U) ≤ caputoResidual S α U₀ U D) ∧
      (∀ D : Fin 2 → ℝ,
        caputoResidual S α U₀ U D = caputoResidual S α U₀ U (discreteCaputoDerivVec S α U₀ U) →
          D = discreteCaputoDerivVec S α U₀ U) := by
  refine ⟨fun D ↦ ?_, fun D hEq ↦ ?_⟩
  · rw [caputoResidual_eq_add_quad hA U₀ U D]
    have hnn := hA.posSemidef.dotProduct_mulVec_nonneg (D - discreteCaputoDerivVec S α U₀ U)
    simp only [star_trivial] at hnn; linarith
  · rw [caputoResidual_eq_add_quad hA U₀ U D] at hEq
    by_contra hne
    have hpos := hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos; linarith

/-- Moment / Kronecker-delta biorthogonality identity
$\sum_{i=1}^s \Lambda_{i,k} C_{i,l} = \delta_{kl}$. -/
theorem sum_caputoLambda_mul_basisVec {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) (k l : Fin 2) :
    ∑ i : Fin s, caputoLambda S α i k * caputoBasisVec α S.center (S.nbr i) l =
      if k = l then 1 else 0 := by
  have hMM : (caputoMatrix S α)⁻¹ * caputoMatrix S α = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hkl : ((caputoMatrix S α)⁻¹ * caputoMatrix S α) k l = if k = l then 1 else 0 := by
    rw [hMM, Matrix.one_apply]
  rw [← hkl, Matrix.mul_apply]; nth_rw 2 [caputoMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [caputoLambda_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Polynomial / basis reproduction: if $U_i - U_0 = C_i \cdot d$ for every neighbor $i$, then
`discreteCaputoDerivVec` recovers $d$ identically. -/
theorem discreteCaputoDerivVec_eq_of_basisVec {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) (U₀ : ℝ) (U : Fin s → ℝ) (d : Fin 2 → ℝ)
    (hU : ∀ i : Fin s, U i - U₀ = caputoBasisVec α S.center (S.nbr i) ⬝ᵥ d) :
    discreteCaputoDerivVec S α U₀ U = d := by
  ext k
  rw [discreteCaputoDerivVec_eq_sum_sub, Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, hU, dotProduct, Fin.sum_univ_two, add_mul,
    Finset.sum_add_distrib]
  have hswap (m : Fin 2) : ∑ i : Fin s, caputoBasisVec α S.center (S.nbr i) m * d m *
      caputoLambda S α i k = d m * ∑ i : Fin s, caputoLambda S α i k *
        caputoBasisVec α S.center (S.nbr i) m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap 0, hswap 1, sum_caputoLambda_mul_basisVec hA k 0, sum_caputoLambda_mul_basisVec hA k 1]
  fin_cases k <;> simp

/-- `discreteCaputoDeriv` vanishes identically on constant grid data. -/
theorem discreteCaputoDeriv_const {s : ℕ} (S : StarStencil s) (α c : ℝ) :
    discreteCaputoDeriv S α c (fun _ ↦ c) = 0 := by
  rw [discreteCaputoDeriv_def, discreteCaputoDerivVec_eq_sum_sub]; simp

/-- Cholesky formula for `caputoLambda`:
$\Lambda_i = w_i^2 (L^T)^{-1} (L^{-1} C_i)$ where $L$ is the canonical Cholesky factor of
`caputoMatrix S α`. -/
theorem caputoLambda_eq_cholesky {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα : 0 < α) (hc : 0 ≤ S.center) (hn : ∀ i, 0 ≤ S.nbr i) (hS : S.IsNonDegenerate)
    (i : Fin s) :
    let L := (caputoMatrixCholesky (caputoMatrix_posDef hα hc hn hS)).1
    caputoLambda S α i =
      (S.weight i) ^ 2 • ((Lᵀ)⁻¹ *ᵥ (L⁻¹ *ᵥ caputoBasisVec α S.center (S.nbr i))) := by
  dsimp only
  rw [caputoLambda_def, caputoMatrix_inv_eq_cholesky hα hc hn hS, Matrix.mulVec_mulVec]

/-- Exactness of `discreteCaputoDeriv` and `discreteCaputoDeriv2` on fractional quadratics
$u(x) = c_0 + c_1 x^\alpha + c_2 x^{2\alpha}$ at interior points $x_0 > 0$ for $0 < \alpha < 1$. -/
theorem discreteCaputoDeriv_fractional_quadratic {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < S.center) (hn : ∀ i, 0 ≤ S.nbr i)
    (hS : S.IsNonDegenerate) (c₀ c₁ c₂ : ℝ) :
    let u : ℝ → ℝ := fun x ↦ c₀ + c₁ * x ^ α + c₂ * x ^ (2 * α)
    discreteCaputoDeriv S α (u S.center) (fun i ↦ u (S.nbr i)) =
        MeasureTheory.caputoDeriv α 0 u S.center ∧
      discreteCaputoDeriv2 S α (u S.center) (fun i ↦ u (S.nbr i)) =
        iterCaputoDeriv 2 α 0 u S.center := by
  dsimp only
  let d : Fin 2 → ℝ :=
    ![iterCaputoDeriv 1 α 0 (fun x ↦ c₀ + c₁ * x ^ α + c₂ * x ^ (2 * α)) S.center,
      iterCaputoDeriv 2 α 0 (fun x ↦ c₀ + c₁ * x ^ α + c₂ * x ^ (2 * α)) S.center]
  have hvec : discreteCaputoDerivVec S α (c₀ + c₁ * S.center ^ α + c₂ * S.center ^ (2 * α))
      (fun i ↦ c₀ + c₁ * S.nbr i ^ α + c₂ * S.nbr i ^ (2 * α)) = d := by
    refine discreteCaputoDerivVec_eq_of_basisVec (caputoMatrix_posDef hα0 hc.le hn hS) _ _ d
      fun i ↦ ?_
    have hex := repairedFrTS2_exact_rpow hα0 hα1 hc c₀ c₁ c₂ (S.nbr i)
    simp only [sub_zero, repairedFrTS2_def] at hex
    rw [show (c₀ + c₁ * S.nbr i ^ α + c₂ * S.nbr i ^ (2 * α)) -
          (c₀ + c₁ * S.center ^ α + c₂ * S.center ^ (2 * α)) =
        d 0 * (repairedDelta 1 α 0 S.center (S.nbr i) / Real.Gamma (α + 1)) +
          d 1 * (repairedDelta 2 α 0 S.center (S.nbr i) / Real.Gamma (2 * α + 1)) by
            simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hex],
      dotProduct, Fin.sum_univ_two]
    simp [caputoBasisVec, mul_comm]
  exact ⟨by rw [discreteCaputoDeriv_def, hvec]; simp [d, iterCaputoDeriv_succ,
    iterCaputoDeriv_zero],
    by rw [discreteCaputoDeriv2_def, hvec]; rfl⟩

/-- Basepoint $x_0 = 0$ exactness: when `S.center = 0`, `discreteCaputoDeriv` and
`discreteCaputoDeriv2` recover $c_1 \Gamma(\alpha + 1)$ and $c_2 \Gamma(2\alpha + 1)$ on
$u(x) = c_0 + c_1 x^\alpha + c_2 x^{2\alpha}$ for every $\alpha > 0$. -/
theorem discreteCaputoDeriv_basepoint_exact_rpow {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hα : 0 < α) (hc : S.center = 0) (hn : ∀ i, 0 ≤ S.nbr i) (hS : S.IsNonDegenerate)
    (c₀ c₁ c₂ : ℝ) :
    let u : ℝ → ℝ := fun x ↦ c₀ + c₁ * x ^ α + c₂ * x ^ (2 * α)
    discreteCaputoDeriv S α (u 0) (fun i ↦ u (S.nbr i)) = c₁ * Real.Gamma (α + 1) ∧
      discreteCaputoDeriv2 S α (u 0) (fun i ↦ u (S.nbr i)) = c₂ * Real.Gamma (2 * α + 1) := by
  dsimp only
  let d : Fin 2 → ℝ := ![c₁ * Real.Gamma (α + 1), c₂ * Real.Gamma (2 * α + 1)]
  have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2 * α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hvec : discreteCaputoDerivVec S α (c₀ + c₁ * (0 : ℝ) ^ α + c₂ * (0 : ℝ) ^ (2 * α))
      (fun i ↦ c₀ + c₁ * S.nbr i ^ α + c₂ * S.nbr i ^ (2 * α)) = d := by
    refine discreteCaputoDerivVec_eq_of_basisVec
      (caputoMatrix_posDef hα (by rw [hc]) hn hS) _ _ d fun i ↦ ?_
    rw [Real.zero_rpow hα.ne', Real.zero_rpow (by positivity : (2 * α : ℝ) ≠ 0), mul_zero,
      mul_zero, add_zero, add_zero, hc, dotProduct, Fin.sum_univ_two]
    simp only [d, caputoBasisVec_zero, caputoBasisVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, show repairedDelta 1 α 0 0 (S.nbr i) = S.nbr i ^ α by
        simpa using repairedDelta_at_anchor 1 hα 0 (S.nbr i),
      show repairedDelta 2 α 0 0 (S.nbr i) = S.nbr i ^ (2 * α) by
        simpa using repairedDelta_at_anchor 2 hα 0 (S.nbr i)]
    field_simp [hG1, hG2]; ring
  exact ⟨by rw [discreteCaputoDeriv_def, hvec]; rfl, by rw [discreteCaputoDeriv2_def, hvec]; rfl⟩

/-- General truncation-error bound for `discreteCaputoDeriv` against any expansion target
`d : Fin 2 → ℝ`. -/
theorem abs_discreteCaputoDeriv_sub_le {s : ℕ} {S : StarStencil s} {α : ℝ}
    (hA : (caputoMatrix S α).PosDef) (U₀ : ℝ) (U : Fin s → ℝ) (d : Fin 2 → ℝ) :
    |discreteCaputoDeriv S α U₀ U - d 0| ≤
      ∑ i : Fin s, |U i - (U₀ + caputoBasisVec α S.center (S.nbr i) ⬝ᵥ d)| *
        |caputoLambda S α i 0| := by
  let Ulin : Fin s → ℝ := fun i ↦ U₀ + caputoBasisVec α S.center (S.nbr i) ⬝ᵥ d
  have hlin : discreteCaputoDerivVec S α U₀ Ulin = d :=
    discreteCaputoDerivVec_eq_of_basisVec hA U₀ Ulin d fun i ↦ by simp [Ulin]
  have hdiff : discreteCaputoDeriv S α U₀ U - d 0 =
      ∑ i : Fin s, (U i - Ulin i) * caputoLambda S α i 0 := by
    have h0 : discreteCaputoDeriv S α U₀ U - discreteCaputoDeriv S α U₀ Ulin =
        ∑ i : Fin s, (U i - Ulin i) * caputoLambda S α i 0 := by
      simp_rw [discreteCaputoDeriv_def, discreteCaputoDerivVec_eq_sum_sub, Finset.sum_apply]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [discreteCaputoDeriv_def, discreteCaputoDeriv_def, hlin] at h0
    rw [discreteCaputoDeriv_def]; exact h0
  rw [hdiff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)

/-- Homogeneous spatial scaling of a star stencil by `h : ℝ`:
`(scaleStencil S h).nbr i = h * S.nbr i` with center `h * S.center` and preserved weights. -/
@[expose] def scaleStencil {s : ℕ} (S : StarStencil s) (h : ℝ) : StarStencil s where
  center := h * S.center; nbr := fun i ↦ h * S.nbr i; weight := S.weight

lemma scaleStencil_def {s : ℕ} (S : StarStencil s) (h : ℝ) :
    scaleStencil S h = { center := h * S.center, nbr := fun i ↦ h * S.nbr i, weight := S.weight } :=
  rfl

@[simp] theorem scaleStencil_center {s : ℕ} (S : StarStencil s) (h : ℝ) :
    (scaleStencil S h).center = h * S.center := rfl
@[simp] theorem scaleStencil_nbr {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    (scaleStencil S h).nbr i = h * S.nbr i := rfl
@[simp] theorem scaleStencil_weight {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    (scaleStencil S h).weight i = S.weight i := rfl

/-- Basepoint $x_0 = 0$ consistency error bound: for a scaled star stencil `scaleStencil S h`
with $h > 0$, `S.center = 0`, nonnegative neighbor nodes, and remainder
$|u(x_i) - (u(0) + c_1 x_i^\alpha + c_2 x_i^{2\alpha})| \le M x_i^{3\alpha}$, the discrete Caputo
derivative converges to $c_1 \Gamma(\alpha + 1)$ at rate $O(h^{2\alpha})$. -/
theorem discreteCaputoDeriv_basepoint_scale_error {s : ℕ} {S : StarStencil s} {α h : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hc : S.center = 0) (hn : ∀ i, 0 ≤ S.nbr i)
    (hS : S.IsNonDegenerate) {u : ℝ → ℝ} {c₁ c₂ M : ℝ}
    (hrem : ∀ i : Fin s, |u (h * S.nbr i) -
        (u 0 + c₁ * (h * S.nbr i) ^ α + c₂ * (h * S.nbr i) ^ (2 * α))| ≤
      M * (h * S.nbr i) ^ (3 * α)) :
    |discreteCaputoDeriv (scaleStencil S h) α (u 0) (fun i ↦ u (h * S.nbr i)) -
        c₁ * Real.Gamma (α + 1)| ≤
      (M * ∑ i : Fin s, (S.nbr i) ^ (3 * α) * |caputoLambda S α i 0|) * h ^ (2 * α) := by
  have hS_scale : (scaleStencil S h).IsNonDegenerate := by
    obtain ⟨i, j, hij, hwi, hwj, hni, hnj, hnij⟩ := (StarStencil.isNonDegenerate_iff S).mp hS
    rw [StarStencil.isNonDegenerate_iff]
    exact ⟨i, j, hij, hwi, hwj, by simp [hh.ne', hni], by simp [hh.ne', hnj],
      by simp [hh.ne', hnij]⟩
  have hA : (caputoMatrix S α).PosDef := caputoMatrix_posDef hα (by rw [hc]) hn hS
  have hAh : (caputoMatrix (scaleStencil S h) α).PosDef :=
    caputoMatrix_posDef hα (by simp [hc]) (fun i ↦ mul_nonneg hh.le (hn i)) hS_scale
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h ^ α, h ^ (2 * α)]
  let Dinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h ^ (-α), h ^ (-(2 * α))]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; fin_cases k <;> simp [← Real.rpow_add hh]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; fin_cases k <;> simp [← Real.rpow_add hh]
  have hC_scale : ∀ i : Fin s,
      caputoBasisVec α (scaleStencil S h).center ((scaleStencil S h).nbr i) =
        D *ᵥ caputoBasisVec α S.center (S.nbr i) := fun i ↦ by
    ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [scaleStencil_center, scaleStencil_nbr, hc, mul_zero, Matrix.mulVec_diagonal, D,
        caputoBasisVec_zero, caputoBasisVec_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        repairedDelta_at_anchor 1 hα, repairedDelta_at_anchor 2 hα, sub_zero,
        Nat.cast_one, Nat.cast_ofNat, one_mul, Real.mul_rpow hh.le (hn i), mul_div_assoc]
  have hAinv_scale :
      (caputoMatrix (scaleStencil S h) α)⁻¹ = Dinv * (caputoMatrix S α)⁻¹ * Dinv := by
    have hA_scale : caputoMatrix (scaleStencil S h) α = D * caputoMatrix S α * D := by
      simp only [caputoMatrix_def, scaleStencil_weight, hC_scale, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [D, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
    rw [hA_scale]; refine Matrix.inv_eq_right_inv ?_
    calc (D * caputoMatrix S α * D) * (Dinv * (caputoMatrix S α)⁻¹ * Dinv)
        = D * (caputoMatrix S α * (D * Dinv) * (caputoMatrix S α)⁻¹) * Dinv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDDinv, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
            Matrix.mul_one, hDDinv]
  have hLambda_scale : ∀ i : Fin s,
      caputoLambda (scaleStencil S h) α i 0 = h ^ (-α) * caputoLambda S α i 0 := fun i ↦ by
    rw [caputoLambda_def, caputoLambda_def, scaleStencil_weight, hAinv_scale, hC_scale i,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hDinvD, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Dinv, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero]; ring
  let d : Fin 2 → ℝ := ![c₁ * Real.Gamma (α + 1), c₂ * Real.Gamma (2 * α + 1)]
  have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2 * α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hdot : ∀ i : Fin s, caputoBasisVec α (scaleStencil S h).center ((scaleStencil S h).nbr i) ⬝ᵥ
      d = c₁ * (h * S.nbr i) ^ α + c₂ * (h * S.nbr i) ^ (2 * α) := fun i ↦ by
    simp only [scaleStencil_center, scaleStencil_nbr, hc, mul_zero, dotProduct, Fin.sum_univ_two,
      caputoBasisVec_zero, caputoBasisVec_one, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      repairedDelta_at_anchor 1 hα, repairedDelta_at_anchor 2 hα, sub_zero]
    norm_num; field_simp [hG1, hG2]
  have hbound := abs_discreteCaputoDeriv_sub_le hAh (u 0) (fun i ↦ u (h * S.nbr i)) d
  simp only [d, Matrix.cons_val_zero] at hbound
  refine hbound.trans ?_
  calc ∑ i : Fin s, |u (h * S.nbr i) - (u 0 + caputoBasisVec α (scaleStencil S h).center
          ((scaleStencil S h).nbr i) ⬝ᵥ d)| * |caputoLambda (scaleStencil S h) α i 0|
      ≤ ∑ i : Fin s, (M * (h * S.nbr i) ^ (3 * α)) * |h ^ (-α) * caputoLambda S α i 0| :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hdot i, ← add_assoc, hLambda_scale i]
          exact mul_le_mul_of_nonneg_right (hrem i) (abs_nonneg _)
    _ = (M * ∑ i : Fin s, (S.nbr i) ^ (3 * α) * |caputoLambda S α i 0|) * h ^ (2 * α) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.mul_rpow hh.le (hn i), abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh (-α))]
        have h3 : h ^ (3 * α) * h ^ (-α) = h ^ (2 * α) := by
          rw [← Real.rpow_add hh, show 3 * α + -α = 2 * α by ring]
        rw [show M * (h ^ (3 * α) * S.nbr i ^ (3 * α)) * (h ^ (-α) * |caputoLambda S α i 0|) =
          M * (S.nbr i ^ (3 * α) * |caputoLambda S α i 0|) * (h ^ (3 * α) * h ^ (-α)) by ring, h3]

/-- Symmetric $2$-node interior star stencil $\{1/2 - h, 1/2 + h\}$ centered at $x_0 = 1/2$ with
unit weights. -/
@[expose] noncomputable def erratum3Stencil (h : ℝ) : StarStencil 2 where
  center := 1 / 2
  nbr := ![1 / 2 - h, 1 / 2 + h]
  weight := ![1, 1]

/-- For every $h \in (0, 1/2)$, `erratum3Stencil h` is non-degenerate and lies in $[0, 1]$,
with `maxRadius = h`. -/
theorem erratum3Stencil_props {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (1 / 2)) :
    (erratum3Stencil h).IsNonDegenerate ∧
      (erratum3Stencil h).InUnitInterval ∧
      (erratum3Stencil h).maxRadius = h := by
  rw [StarStencil.isNonDegenerate_iff, StarStencil.inUnitInterval_iff]
  refine ⟨⟨0, 1, by decide, by norm_num [erratum3Stencil], by norm_num [erratum3Stencil],
    by simp [erratum3Stencil]; linarith [hh.1], by simp [erratum3Stencil]; linarith [hh.1],
    by simp [erratum3Stencil]; linarith [hh.1]⟩,
    ⟨⟨by norm_num [erratum3Stencil], by norm_num [erratum3Stencil]⟩,
      Fin.forall_fin_two.mpr ⟨⟨by simp [erratum3Stencil]; linarith [hh.2],
        by simp [erratum3Stencil]; linarith [hh.1]⟩, ⟨by simp [erratum3Stencil]; linarith [hh.1],
        by simp [erratum3Stencil]; linarith [hh.2]⟩⟩⟩, ?_⟩
  rw [StarStencil.maxRadius_def]; simp only [Nat.ofNat_pos, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [StarStencil.offset_def, erratum3Stencil, abs_of_pos hh.1]
  · simpa [StarStencil.offset_def, erratum3Stencil, abs_of_pos hh.1] using
      Finset.le_sup' (fun i : Fin 2 ↦ |(erratum3Stencil h).offset i|) (Finset.mem_univ 1)

private lemma two_node_weightedGram_deriv0 {w : Fin 2 → ℝ} {C : Fin 2 → Fin 2 → ℝ}
    (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 ≠ 0)
    (U₀ : ℝ) (U : Fin 2 → ℝ) :
    let M := weightedGram w C
    (∑ i : Fin 2, (U i - U₀) • ((w i) ^ 2 • (M⁻¹ *ᵥ C i))) 0 =
      ((U 0 - U₀) * C 1 1 - C 0 1 * (U 1 - U₀)) / (C 0 0 * C 1 1 - C 0 1 * C 1 0) := by
  dsimp only; set M := weightedGram w C
  have hM : M.PosDef := weightedGram_posDef_of_two_rows w C ⟨0, 1, hw0, hw1, hdet⟩
  let D : Fin 2 → ℝ :=
    ![((U 0 - U₀) * C 1 1 - C 0 1 * (U 1 - U₀)) / (C 0 0 * C 1 1 - C 0 1 * C 1 0),
      (C 0 0 * (U 1 - U₀) - (U 0 - U₀) * C 1 0) / (C 0 0 * C 1 1 - C 0 1 * C 1 0)]
  have hCD : ∀ i : Fin 2, C i ⬝ᵥ D = U i - U₀ := fun i ↦ by
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, dotProduct, Fin.sum_univ_two, D,
        Matrix.cons_val_zero, Matrix.cons_val_one];
       rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring)
  have hMD : M *ᵥ D = ∑ i : Fin 2, ((w i) ^ 2 * (U i - U₀)) • C i := by
    simp only [M, weightedGram, Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvv : Matrix.vecMulVec (C i) (C i) *ᵥ D = (C i ⬝ᵥ D) • C i := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_two]; ring
    rw [hvv, smul_smul, hCD i]
  rw [hM.mulVec_injective ((weightedGram_mulVec_derivVec w C hM U₀ U).trans hMD.symm)]; rfl

private noncomputable def erratum3Poly (κ y₀ d₁ d₂ : ℝ) : ℝ :=
  Real.Gamma (3 / 2 : ℝ) *
    ((6 * y₀ ^ 5 -
        d₁ * d₂ * (20 * y₀ ^ 3 + 15 * y₀ ^ 2 * (d₁ + d₂) +
          6 * y₀ * (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) +
          (d₁ ^ 3 + d₁ ^ 2 * d₂ + d₁ * d₂ ^ 2 + d₂ ^ 3))) -
      κ * y₀ * (15 * y₀ ^ 4 + 20 * y₀ ^ 3 * (d₁ + d₂) +
        15 * y₀ ^ 2 * (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) +
        6 * y₀ * (d₁ ^ 3 + d₁ ^ 2 * d₂ + d₁ * d₂ ^ 2 + d₂ ^ 3) +
        (d₁ ^ 4 + d₁ ^ 3 * d₂ + d₁ ^ 2 * d₂ ^ 2 + d₁ * d₂ ^ 3 + d₂ ^ 4)))

private lemma erratum3_basis_eval_at {v : ℝ → Fin 2 → ℝ} {c κ x : ℝ} (hx : 0 ≤ x) (hc : c = κ - 2)
    (hv : v x = ![(x ^ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) / Real.Gamma (3 / 2 : ℝ),
      x ^ (2 * (1 / 2 : ℝ)) - (1 / 2 : ℝ) ^ (2 * (1 / 2 : ℝ)) +
        c * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))]) :
    v x = ![((Real.sqrt x - Real.sqrt (1 / 2)) / Real.Gamma (3 / 2 : ℝ)),
      (Real.sqrt x - Real.sqrt (1 / 2)) *
        ((Real.sqrt x - Real.sqrt (1 / 2)) + κ * Real.sqrt (1 / 2))] := by
  subst hc
  rw [hv, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  simp_rw [← Real.sqrt_eq_rpow]
  refine funext (Fin.forall_fin_two.mpr ⟨rfl, ?_⟩)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [show x - 1 / 2 = Real.sqrt x ^ 2 - Real.sqrt (1 / 2) ^ 2 by
    rw [Real.sq_sqrt hx, Real.sq_sqrt (by norm_num)]]; ring

private lemma erratum3_stencil_eval_basis {v : ℝ → Fin 2 → ℝ} (c κ : ℝ) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) (1 / 2)) (hc : c = κ - 2)
    (hv : ∀ x, v x = ![(x ^ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) / Real.Gamma (3 / 2 : ℝ),
      x ^ (2 * (1 / 2 : ℝ)) - (1 / 2 : ℝ) ^ (2 * (1 / 2 : ℝ)) +
        c * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))]) :
    (∑ i : Fin 2, (((erratum3Stencil h).nbr i) ^ 3 - (1 / 2 : ℝ) ^ 3) •
        (((erratum3Stencil h).weight i) ^ 2 •
          ((weightedGram (erratum3Stencil h).weight
            (fun i ↦ v ((erratum3Stencil h).nbr i)))⁻¹ *ᵥ v ((erratum3Stencil h).nbr i)))) 0 =
      erratum3Poly κ (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2 - h) - Real.sqrt (1 / 2))
        (Real.sqrt (1 / 2 + h) - Real.sqrt (1 / 2)) := by
  let C : Fin 2 → Fin 2 → ℝ := fun i ↦ v ((erratum3Stencil h).nbr i)
  have hC0 : C 0 = ![((Real.sqrt (1 / 2 - h) - Real.sqrt (1 / 2)) / Real.Gamma (3 / 2 : ℝ)),
      (Real.sqrt (1 / 2 - h) - Real.sqrt (1 / 2)) *
        ((Real.sqrt (1 / 2 - h) - Real.sqrt (1 / 2)) + κ * Real.sqrt (1 / 2))] := by
    simpa only [C, erratum3Stencil, Matrix.cons_val_zero] using
      erratum3_basis_eval_at (by linarith [hh.2]) hc (hv (1 / 2 - h))
  have hC1 : C 1 = ![((Real.sqrt (1 / 2 + h) - Real.sqrt (1 / 2)) / Real.Gamma (3 / 2 : ℝ)),
      (Real.sqrt (1 / 2 + h) - Real.sqrt (1 / 2)) *
        ((Real.sqrt (1 / 2 + h) - Real.sqrt (1 / 2)) + κ * Real.sqrt (1 / 2))] := by
    simpa only [C, erratum3Stencil, Matrix.cons_val_one, Matrix.cons_val_zero] using
      erratum3_basis_eval_at (by linarith [hh.1]) hc (hv (1 / 2 + h))
  set y₀ := Real.sqrt (1 / 2); set y₁ := Real.sqrt (1 / 2 - h); set y₂ := Real.sqrt (1 / 2 + h)
  set d₁ := y₁ - y₀; set d₂ := y₂ - y₀; set G := Real.Gamma (3 / 2 : ℝ)
  have hx1_pos : 0 < 1 / 2 - h := by linarith [hh.2]
  have hy1_lt : y₁ < y₀ := Real.sqrt_lt_sqrt hx1_pos.le (by linarith [hh.1])
  have hy2_gt : y₀ < y₂ := Real.sqrt_lt_sqrt (by norm_num) (by linarith [hh.1])
  have hd1_ne : d₁ ≠ 0 := sub_ne_zero.mpr hy1_lt.ne
  have hd2_ne : d₂ ≠ 0 := sub_ne_zero.mpr hy2_gt.ne'
  have hd12_ne : d₂ - d₁ ≠ 0 := by have := hy1_lt.trans hy2_gt; dsimp only [d₁, d₂]; linarith
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  have hdet_eq : (d₁ / G) * (d₂ * (d₂ + κ * y₀)) - (d₁ * (d₁ + κ * y₀)) * (d₂ / G) =
      d₁ * d₂ * (d₂ - d₁) / G := by field_simp [hG_pos.ne']; ring
  have hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 ≠ 0 := by
    rw [hC0, hC1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hdet_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hd1_ne hd2_ne) hd12_ne) hG_pos.ne'
  have hy₀_sq : y₀ ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hy₁_sq : y₁ ^ 2 = 1 / 2 - h := Real.sq_sqrt hx1_pos.le
  have hy₂_sq : y₂ ^ 2 = 1 / 2 + h := Real.sq_sqrt (by linarith [hh.1])
  have hU0 : ((1 / 2 - h) ^ 3 - (1 / 2 : ℝ) ^ 3) = d₁ * (6 * y₀ ^ 5 + 15 * y₀ ^ 4 * d₁ +
      20 * y₀ ^ 3 * d₁ ^ 2 + 15 * y₀ ^ 2 * d₁ ^ 3 + 6 * y₀ * d₁ ^ 4 + d₁ ^ 5) := by
    rw [← hy₁_sq, ← hy₀_sq, show y₁ = y₀ + d₁ by dsimp only [d₁]; ring]; ring
  have hU1 : ((1 / 2 + h) ^ 3 - (1 / 2 : ℝ) ^ 3) = d₂ * (6 * y₀ ^ 5 + 15 * y₀ ^ 4 * d₂ +
      20 * y₀ ^ 3 * d₂ ^ 2 + 15 * y₀ ^ 2 * d₂ ^ 3 + 6 * y₀ * d₂ ^ 4 + d₂ ^ 5) := by
    rw [← hy₂_sq, ← hy₀_sq, show y₂ = y₀ + d₂ by dsimp only [d₂]; ring]; ring
  have h2 := two_node_weightedGram_deriv0 (w := (erratum3Stencil h).weight) (C := C)
    (by norm_num [erratum3Stencil]) (by norm_num [erratum3Stencil]) hdet
    ((1 / 2 : ℝ) ^ 3) (fun i ↦ ((erratum3Stencil h).nbr i) ^ 3)
  dsimp only at h2; rw [h2, hC0, hC1]
  simp only [erratum3Stencil, Matrix.cons_val_zero, Matrix.cons_val_one, hU0, hU1]
  rw [hdet_eq]; field_simp [hG_pos.ne', hd1_ne, hd2_ne, hd12_ne]; simp only [erratum3Poly]; ring

private lemma abs_sub_eventually_pos_of_tendsto_lt {F : ℝ → ℝ} {L D : ℝ}
    (hF : Tendsto F (𝓝[>] 0) (𝓝 L)) (hLD : L < D) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] 0, c ≤ |F h - D| := by
  refine ⟨(D - L) / 2, by linarith, ?_⟩
  filter_upwards [hF.eventually (Iio_mem_nhds (by linarith : L < (D + L) / 2))] with h hh
  exact (show (D - L) / 2 ≤ D - F h by linarith).trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Interior Caputo GFDM inconsistency counterexample: for $f(x) = x^3$ and $\alpha = 1/2$ at
$x_0 = 1/2$, $f$ satisfies `(A1)` and `(A2)`, `erratum3Stencil h` is non-degenerate in
$[0, 1]$ with radius $h$, $D_0^{1/2}(x^3)(1/2) > 0$, and both `discreteCaputoDeriv` and
`paperDiscreteCaputoDeriv` converge to negative limits as $h \to 0^+$. -/
theorem erratum3_interior_caputo_inconsistency :
    let f : ℝ → ℝ := fun x ↦ x ^ 3; let y₀ : ℝ := Real.sqrt (1 / 2)
    let G : ℝ := Real.Gamma (3 / 2 : ℝ)
    let Lrep : ℝ := G * (6 * y₀ ^ 5 - (2 - 1 / G ^ 2) * y₀ * (15 * y₀ ^ 4))
    let Lpap : ℝ := G * (6 * y₀ ^ 5 - (2 + 1 / G ^ 2) * y₀ * (15 * y₀ ^ 4))
    let Dtrue : ℝ := MeasureTheory.caputoDeriv (1 / 2) 0 f (1 / 2)
    IsCaputoTaylorClassA1 (1 / 2) 0 f ∧ IsCaputoTaylorClassA2 (1 / 2) 0 f ∧
      (∀ h ∈ Ioo (0 : ℝ) (1 / 2), (erratum3Stencil h).IsNonDegenerate ∧
        (erratum3Stencil h).InUnitInterval ∧ (erratum3Stencil h).maxRadius = h) ∧
      0 < Dtrue ∧ Lrep < 0 ∧ Lpap < 0 ∧
      Tendsto (fun h ↦ discreteCaputoDeriv (erratum3Stencil h) (1 / 2) (f (1 / 2))
          (fun i ↦ f ((erratum3Stencil h).nbr i))) (𝓝[>] 0) (𝓝 Lrep) ∧
      Tendsto (fun h ↦ paperDiscreteCaputoDeriv (erratum3Stencil h) (1 / 2) (f (1 / 2))
          (fun i ↦ f ((erratum3Stencil h).nbr i))) (𝓝[>] 0) (𝓝 Lpap) ∧
      (∃ c > 0, ∀ᶠ h in 𝓝[>] 0, c ≤ |discreteCaputoDeriv (erratum3Stencil h) (1 / 2) (f (1 / 2))
          (fun i ↦ f ((erratum3Stencil h).nbr i)) - Dtrue|) ∧
      (∃ c > 0, ∀ᶠ h in 𝓝[>] 0, c ≤ |paperDiscreteCaputoDeriv (erratum3Stencil h) (1 / 2)
          (f (1 / 2)) (fun i ↦ f ((erratum3Stencil h).nbr i)) - Dtrue|) := by
  dsimp only
  let f : ℝ → ℝ := fun x ↦ x ^ 3; let y₀ : ℝ := Real.sqrt (1 / 2); let G : ℝ := Real.Gamma (3 / 2)
  let Lrep : ℝ := G * (6 * y₀ ^ 5 - (2 - 1 / G ^ 2) * y₀ * (15 * y₀ ^ 4))
  let Lpap : ℝ := G * (6 * y₀ ^ 5 - (2 + 1 / G ^ 2) * y₀ * (15 * y₀ ^ 4))
  let Dtrue : ℝ := MeasureTheory.caputoDeriv (1 / 2) 0 f (1 / 2)
  have hDtrue_pos : 0 < Dtrue := by
    have hcongr : MeasureTheory.caputoDeriv (1 / 2) 0 f (1 / 2) =
        MeasureTheory.caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (3 : ℝ)) (1 / 2) := by
      rw [← MeasureTheory.caputoDerivOrder_one, ← MeasureTheory.caputoDerivOrder_one]
      exact MeasureTheory.caputoDerivOrder_congr fun t _ ↦ by simp [f]
    rw [show Dtrue = MeasureTheory.caputoDeriv (1 / 2) 0 f (1 / 2) from rfl, hcongr,
      MeasureTheory.caputoDeriv_sub_rpow (by norm_num) (by norm_num) (by norm_num)]; norm_num
    exact mul_pos (div_pos (by norm_num)
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (by norm_num) _)
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  have hG_sq : G ^ 2 = Real.pi / 4 := by
    have hG_eq : G = Real.sqrt Real.pi / 2 := by
      rw [show G = Real.Gamma (1 / 2 + 1 : ℝ) by norm_num [G], Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [hG_eq, div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hy0_pos : 0 < y₀ := Real.sqrt_pos.mpr (by norm_num)
  have hLrep_neg : Lrep < 0 := by
    have hdiv : 60 / Real.pi < 20 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hcoef : 6 - (2 - 1 / G ^ 2) * 15 < 0 := by
      rw [show 1 / G ^ 2 = 4 / Real.pi by rw [hG_sq]; field_simp]
      linarith [show (4 / Real.pi) * 15 = 60 / Real.pi by ring]
    rw [show Lrep = G * y₀ ^ 5 * (6 - (2 - 1 / G ^ 2) * 15) by dsimp only [Lrep]; ring]
    exact mul_neg_of_pos_of_neg (mul_pos hG_pos (pow_pos hy0_pos 5)) hcoef
  have hLpap_neg : Lpap < 0 := by
    have hnn : 0 ≤ 1 / G ^ 2 := by positivity
    rw [show Lpap = G * y₀ ^ 5 * (6 - (2 + 1 / G ^ 2) * 15) by dsimp only [Lpap]; ring]
    exact mul_neg_of_pos_of_neg (mul_pos hG_pos (pow_pos hy0_pos 5)) (by linarith)
  have hpoly_tend (κ : ℝ) : Tendsto (fun h : ℝ ↦ erratum3Poly κ y₀
        (Real.sqrt (1 / 2 - h) - y₀) (Real.sqrt (1 / 2 + h) - y₀))
        (𝓝[>] 0) (𝓝 (G * (6 * y₀ ^ 5 - κ * y₀ * (15 * y₀ ^ 4)))) := by
    have hd1 : Tendsto (fun h : ℝ ↦ Real.sqrt (1 / 2 - h) - y₀) (𝓝[>] 0) (𝓝 0) := by
      simpa [y₀] using (by fun_prop : ContinuousAt (fun h : ℝ ↦ Real.sqrt (1 / 2 - h) - y₀) 0)
        |>.tendsto.mono_left nhdsWithin_le_nhds
    have hd2 : Tendsto (fun h : ℝ ↦ Real.sqrt (1 / 2 + h) - y₀) (𝓝[>] 0) (𝓝 0) := by
      simpa [y₀] using (by fun_prop : ContinuousAt (fun h : ℝ ↦ Real.sqrt (1 / 2 + h) - y₀) 0)
        |>.tendsto.mono_left nhdsWithin_le_nhds
    have hcont : Continuous (fun p : ℝ × ℝ ↦ erratum3Poly κ y₀ p.1 p.2) := by
      dsimp only [erratum3Poly]; fun_prop
    simpa [Function.comp_def, erratum3Poly, G] using
      (hcont.tendsto (0, 0)).comp (hd1.prodMk_nhds hd2)
  have hG1 : Real.Gamma (1 / 2 + 1 : ℝ) = G := by norm_num [G]
  have hG2 : Real.Gamma (2 * (1 / 2 : ℝ) + 1) = 1 := by norm_num
  have hrep_tend : Tendsto (fun h ↦ discreteCaputoDeriv (erratum3Stencil h) (1 / 2) (f (1 / 2))
      (fun i ↦ f ((erratum3Stencil h).nbr i))) (𝓝[>] 0) (𝓝 Lrep) := by
    refine (hpoly_tend (2 - 1 / G ^ 2)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
    have hc : (erratum3Stencil h).center = 1 / 2 := rfl
    simpa only [discreteCaputoDeriv_def, discreteCaputoDerivVec_eq_sum_sub, caputoLambda_def,
      caputoMatrix_def, weightedGram, hc, f, y₀] using
      (erratum3_stencil_eval_basis (v := caputoBasisVec (1 / 2) (1 / 2)) (-(1 / G ^ 2))
        (2 - 1 / G ^ 2) hh (by ring) fun x ↦ by
          rw [caputoBasisVec_eq_canonical, hG1, hG2, div_one]).symm
  have hpap_tend : Tendsto (fun h ↦ paperDiscreteCaputoDeriv (erratum3Stencil h) (1 / 2) (f (1 / 2))
      (fun i ↦ f ((erratum3Stencil h).nbr i))) (𝓝[>] 0) (𝓝 Lpap) := by
    refine (hpoly_tend (2 + 1 / G ^ 2)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
    have hc : (erratum3Stencil h).center = 1 / 2 := rfl
    have hsub : paperDiscreteCaputoDeriv (erratum3Stencil h) (1 / 2) (f (1 / 2))
          (fun i ↦ f ((erratum3Stencil h).nbr i)) =
        (∑ i : Fin 2, (((erratum3Stencil h).nbr i) ^ 3 - (1 / 2 : ℝ) ^ 3) •
          paperCaputoLambda (erratum3Stencil h) (1 / 2) i) 0 := by
      rw [paperDiscreteCaputoDeriv_def, paperDiscreteCaputoDerivVec_def, paperCaputoLambda0_def,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine congrArg (fun v : Fin 2 → ℝ ↦ v 0) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← add_smul, add_comm (-(f (1 / 2))) (f ((erratum3Stencil h).nbr i)), sub_eq_add_neg]
    rw [hsub]
    simpa only [paperCaputoLambda_def, paperCaputoMatrix_def, weightedGram, hc, y₀] using
      (erratum3_stencil_eval_basis (v := paperCaputoBasisVec (1 / 2) (1 / 2)) (1 / G ^ 2)
        (2 + 1 / G ^ 2) hh (by ring) fun x ↦ by
          rw [paperCaputoBasisVec_eq_canonical, hG1, hG2, div_one]).symm
  exact ⟨isCaputoTaylorClassA1_pow_three.1, isCaputoTaylorClassA2_pow_three.1,
    fun _ hh ↦ erratum3Stencil_props hh, hDtrue_pos, hLrep_neg, hLpap_neg, hrep_tend, hpap_tend,
    abs_sub_eventually_pos_of_tendsto_lt hrep_tend (hLrep_neg.trans hDtrue_pos),
    abs_sub_eventually_pos_of_tendsto_lt hpap_tend (hLpap_neg.trans hDtrue_pos)⟩

end DiscreteCaputoDerivative

end Papers.arxiv_2509_12209
