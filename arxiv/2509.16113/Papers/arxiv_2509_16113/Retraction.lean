module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Tiep, Duong Thi Viet An, Nguyen
   Thi Ngoc Oanh, Nguyen Thanh Son, "A generalized canonical metric for optimization on the
   indefinite Stiefel manifold", arXiv:2509.16113, https://arxiv.org/abs/2509.16113, DOI:
   https://doi.org/10.1007/s10957-026-02947-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.IndefiniteStiefel
public import PaperLib.Geometry.Riemannian.WeightedStiefelExp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Papers.arxiv_2509_16113.QuasiGeodesic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Quasi-Geodesic Retraction on the Indefinite Stiefel Manifold

Formalization of Section 5 (`\label{sec:rectraction}`, lines 960–1045) of Dinh Van Tiep,
Duong Thi Viet An, Nguyen Thi Ngoc Oanh, and Nguyen Thanh Son, *A generalized canonical metric
for optimization on the indefinite Stiefel manifold* (`arXiv:2509.16113`).

We formalize the retraction axioms `(R.1)`–`(R.2)` (`\eqref{eq:conditionC1}`,
`\eqref{eq:conditionC2}`) on `IndefiniteStiefel.IndefiniteStiefelManifold A J`, construct the
globally defined quasi-geodesic retraction `\mathcal{R}^{\mathrm{qgeo}}`
(`\eqref{eq:retractiongrho}`) by evaluating `quasiGeodesicCurve` at `t = 1`, establish the exact
scaling identity `\mathcal{R}_X^{\mathrm{qgeo}}(t Z) = Y_\rho(t, Z)`, verify smoothness and
`(R.1)`–`(R.2)` (both in the embedded matrix space and intrinsically via `HasMFDerivAt`), prove
reduction to `WeightedStiefel.weightedStiefelExp` when `J = I_k` and to the Stiefel exponential
retraction when `A = I_n, J = I_k`, and supply a non-degenerate witness on
`\mathrm{iSt}_{\mathrm{diag}(1, -1, 1), \mathrm{diag}(1, -1)}(2, 3)`.

## Main declarations

* Matrix-level quasi-geodesic retraction (`\eqref{eq:retractiongrho}`):
  `quasiGeodesicRetractionMatrix`, `quasiGeodesicRetractionMatrix_def`,
  `quasiGeodesicRetractionMatrix_apply`, `quasiGeodesicRetractionMatrix_eq_exp`,
  `isIndefiniteStiefel_quasiGeodesicRetractionMatrix`, `exp_fromBlocks_zero_zero_one_zero`,
  `quasiGeodesicRetractionMatrix_smul_eq_quasiGeodesicCurve`,
  `quasiGeodesicRetractionMatrix_smul_eq_exp`, `quasiGeodesicRetractionMatrix_zero`,
  `hasDerivAt_quasiGeodesicRetractionMatrix`.
* Specializations (`J = I_k` and `A = I_n, J = I_k`):
  `quasiGeodesicRetractionMatrix_one_eq_weightedStiefelExp`,
  `isWeightedStiefel_quasiGeodesicRetractionMatrix_one`,
  `isOrthonormalCols_quasiGeodesicRetractionMatrix_one_one`,
  `quasiGeodesicRetractionMatrix_one_one_mem_stiefelMatrixSet`.
* Manifold retraction axioms (`\eqref{eq:conditionC1}`, `\eqref{eq:conditionC2}`):
  `IsManifoldRetraction`, `isManifoldRetraction_def`, `isManifoldRetraction_iff`,
  `IsManifoldRetraction.contMDiff`, `IsManifoldRetraction.zero`, `IsManifoldRetraction.hasDerivAt`,
  `IsManifoldRetraction.hasMFDerivAt`, `isManifoldRetraction_iff_hasMFDerivAt`.
* Manifold quasi-geodesic retraction and global retraction theorem:
  `mvfderiv_coe_mem_tangentSpaceSubmodule`, `quasiGeodesicRetraction`,
  `quasiGeodesicRetraction_def`, `coe_quasiGeodesicRetraction`,
  `coe_quasiGeodesicRetraction_eq_exp`,
  `coe_quasiGeodesicRetraction_smul_eq_quasiGeodesicCurve`, `quasiGeodesicRetraction_zero`,
  `hasDerivAt_coe_quasiGeodesicRetraction`, `contMDiff_quasiGeodesicRetraction`,
  `hasMFDerivAt_quasiGeodesicRetraction`, `isManifoldRetraction_quasiGeodesicRetraction`,
  `coe_quasiGeodesicRetraction_one_eq_weightedStiefelExp`.
* Non-degenerate witness: `witness_retraction_fin3_fin2`.

## Source correspondence

* `JOTA_2026_iSt_Canon_Metric.tex`, Section 5
  (`\label{sec:rectraction}`, lines 960–1045).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Manifold
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2509_16113

/-! ### 1. Matrix-Level Quasi-Geodesic Retraction, Scaling Symmetry, and `(R.1)`–`(R.2)` -/

section MatrixRetraction

/-- Matrix-level quasi-geodesic retraction $\mathcal{R}_X^{\mathrm{qgeo}}(Z) = Y_\rho(1, Z)$
on $\mathrm{iSt}_{A, J}(k, n)$. -/
def quasiGeodesicRetractionMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  quasiGeodesicCurve A J X Z 1

/-- Definitional expansion of `quasiGeodesicRetractionMatrix`. -/
theorem quasiGeodesicRetractionMatrix_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicRetractionMatrix A J X Z = quasiGeodesicCurve A J X Z 1 := rfl

/-- Simplification lemma for `quasiGeodesicRetractionMatrix`. -/
@[grind =] theorem quasiGeodesicRetractionMatrix_apply {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicRetractionMatrix A J X Z = quasiGeodesicCurve A J X Z 1 := rfl

/-- Explicit block-exponential formula for $\mathcal{R}_X^{\mathrm{qgeo}}(Z)$:
$[X \;\; Z] \exp\begin{bmatrix} J X^\top A Z & -J Z^\top A Z \\ I_k & J X^\top A Z
\end{bmatrix} \begin{bmatrix} I_k \\ 0 \end{bmatrix} \exp(-J X^\top A Z)$. -/
theorem quasiGeodesicRetractionMatrix_eq_exp {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicRetractionMatrix A J X Z =
      Matrix.fromCols X Z *
        NormedSpace.exp (Matrix.fromBlocks (J * (Xᵀ * A * Z)) (-(J * (Zᵀ * A * Z))) 1
          (J * (Xᵀ * A * Z))) *
        Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ) *
        NormedSpace.exp (-(J * (Xᵀ * A * Z))) := by
  simp only [quasiGeodesicRetractionMatrix_def, quasiGeodesicCurve_def, quasiGeodesicPsi_def,
    one_smul]

/-- **Global $\mathrm{iSt}_{A, J}(k, n)$ feasibility of `quasiGeodesicRetractionMatrix`**:
for symmetric $A$, symmetric involutory $J$, $X \in \mathrm{iSt}_{A, J}(k, n)$, and
$Z \in T_X \mathrm{iSt}_{A, J}(k, n)$, $\mathcal{R}_X^{\mathrm{qgeo}}(Z) \in
\mathrm{iSt}_{A, J}(k, n)$. -/
theorem isIndefiniteStiefel_quasiGeodesicRetractionMatrix {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule A X) :
    IndefiniteStiefel.IsIndefiniteStiefel A J (quasiGeodesicRetractionMatrix A J X Z) :=
  isIndefiniteStiefel_quasiGeodesicCurve hA hJ hJ2 hX hZ 1

/-- Nilpotent block exponential identity:
$\exp\begin{bmatrix} 0 & 0 \\ I_k & 0 \end{bmatrix} = \begin{bmatrix} I_k & 0 \\ I_k & I_k
\end{bmatrix}$. -/
theorem exp_fromBlocks_zero_zero_one_zero (k : ℕ) :
    NormedSpace.exp
        (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ)
          (0 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) 0) =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 1 1 := by
  let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.fromBlocks 0 0 1 0
  have hN2 : N * N = 0 := by
    simp only [N, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, add_zero]
    exact Matrix.fromBlocks_zero
  have hNpow : ∀ m : ℕ, 2 ≤ m → N ^ m = 0 := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, pow_two, hN2, Matrix.mul_zero]
  have htsum : NormedSpace.exp N = ∑ m ∈ Finset.range 2, (Nat.factorial m : ℚ)⁻¹ • N ^ m := by
    rw [NormedSpace.exp_eq_tsum ℚ]
    refine tsum_eq_sum fun m hm ↦ ?_
    have hm2 : 2 ≤ m := by
      simp only [Finset.mem_range, not_lt] at hm
      exact hm
    rw [hNpow m hm2, smul_zero]
  rw [htsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one, N]
  change (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) +
      Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 0 1 0 = _
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

section FrobExpBridge

open scoped Matrix.Norms.Frobenius
attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace

private noncomputable def frobExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp M

private lemma frobExp_semiconj_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D B C : Matrix ι ι ℝ} (h : SemiconjBy D B C) :
    D * frobExp B = frobExp C * D :=
  h.exp_right

private lemma frobExp_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    HasSum (fun r : ℕ ↦ (Nat.factorial r : ℚ)⁻¹ • M ^ r) (frobExp M) := by
  rw [frobExp, NormedSpace.exp_eq_tsum_rat]
  exact (NormedSpace.expSeries_summable' (𝕂 := ℚ) M).hasSum

private lemma frobExp_continuous_apply {ι : Type*} [Fintype ι] (i j : ι) :
    Continuous (fun X : Matrix ι ι ℝ ↦ X i j) := by
  refine LipschitzWith.continuous (K := 1) fun X Y ↦ ?_
  have hle : ‖X i j - Y i j‖ ≤ ‖X - Y‖ := by
    simpa only [Matrix.sub_apply] using Matrix.norm_apply_le_frobenius_norm (X - Y) i j
  simpa only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm] using
    ENNReal.ofReal_le_ofReal hle

end FrobExpBridge

private lemma frobExp_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : frobExp M = NormedSpace.exp M := by
  have hsum_ij (i j : ι) :
      HasSum (fun r : ℕ ↦ ((Nat.factorial r : ℚ)⁻¹ • M ^ r) i j) ((frobExp M) i j) := by
    let ev : Matrix ι ι ℝ →+ ℝ :=
      { toFun := fun X ↦ X i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact (frobExp_hasSum M).map ev (frobExp_continuous_apply i j)
  have hsum_pi : HasSum (fun r : ℕ ↦ (Nat.factorial r : ℚ)⁻¹ • M ^ r) (frobExp M) :=
    Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ hsum_ij i j
  rw [NormedSpace.exp_eq_tsum_rat]
  exact hsum_pi.tsum_eq.symm

private lemma matrix_semiconj_exp_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D B C : Matrix ι ι ℝ} (h : SemiconjBy D B C) :
    D * NormedSpace.exp B = NormedSpace.exp C * D := by
  rw [← frobExp_eq_exp B, ← frobExp_eq_exp C]
  exact frobExp_semiconj_right h

/-- Scaling symmetry relating the retraction along a ray to the quasi-geodesic curve:
$\mathcal{R}_X^{\mathrm{qgeo}}(t Z) = Y_\rho(t, Z)$ for all $t \in \mathbb{R}$. -/
theorem quasiGeodesicRetractionMatrix_smul_eq_quasiGeodesicCurve {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    quasiGeodesicRetractionMatrix A J X (t • Z) = quasiGeodesicCurve A J X Z t := by
  let D : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 (t • 1)
  let B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := quasiGeodesicPsi A J X (t • Z)
  let Ψ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := quasiGeodesicPsi A J X Z
  have hsemiconj : SemiconjBy D B (t • Ψ) := by
    change D * B = (t • Ψ) * D
    have hsmul_psi : t • Ψ =
        Matrix.fromBlocks (t • (J * (Xᵀ * A * Z))) (t • (-(J * (Zᵀ * A * Z))))
          (t • (1 : Matrix (Fin k) (Fin k) ℝ)) (t • (J * (Xᵀ * A * Z))) := by
      ext (i | i) (j | j) <;> simp [Ψ, quasiGeodesicPsi_def]
    have hB : B = Matrix.fromBlocks (t • (J * (Xᵀ * A * Z)))
        ((t * t) • (-(J * (Zᵀ * A * Z)))) 1 (t • (J * (Xᵀ * A * Z))) := by
      simp only [B, quasiGeodesicPsi_def, Matrix.mul_smul, Matrix.transpose_smul,
        Matrix.smul_mul, smul_neg, smul_smul]
    rw [hB, hsmul_psi]
    dsimp only [D]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul]
  have hexp : D * NormedSpace.exp B = NormedSpace.exp (t • Ψ) * D :=
    matrix_semiconj_exp_right hsemiconj
  have hcols : Matrix.fromCols X (t • Z) = Matrix.fromCols X Z * D := by
    dsimp only [D]
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_zero, zero_add, Matrix.mul_smul, Matrix.mul_one]
  let R10 : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ)
  have hrows : D * R10 = R10 := by
    dsimp only [D, R10]
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hS : -(J * (Xᵀ * A * (t • Z))) = -(t • (J * (Xᵀ * A * Z))) := by
    simp only [Matrix.mul_smul]
  rw [quasiGeodesicRetractionMatrix_def, quasiGeodesicCurve_def, quasiGeodesicCurve_def,
    one_smul, one_smul]
  change Matrix.fromCols X (t • Z) * NormedSpace.exp B * R10 *
      NormedSpace.exp (-(J * (Xᵀ * A * (t • Z)))) =
    Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R10 *
      NormedSpace.exp (-(t • (J * (Xᵀ * A * Z))))
  rw [hcols, hS]
  calc Matrix.fromCols X Z * D * NormedSpace.exp B * R10 *
        NormedSpace.exp (-(t • (J * (Xᵀ * A * Z))))
      = Matrix.fromCols X Z * (D * NormedSpace.exp B) * R10 *
          NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.fromCols X Z * (NormedSpace.exp (t • Ψ) * D) * R10 *
          NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := by
        rw [hexp]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * (D * R10) *
          NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.fromCols X Z * NormedSpace.exp (t • Ψ) * R10 *
          NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := by
        rw [hrows]

/-- Explicit block-exponential expansion of $\mathcal{R}_X^{\mathrm{qgeo}}(t Z)$ for all
$t \in \mathbb{R}$. -/
theorem quasiGeodesicRetractionMatrix_smul_eq_exp {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) (t : ℝ) :
    quasiGeodesicRetractionMatrix A J X (t • Z) =
      Matrix.fromCols X (t • Z) *
        NormedSpace.exp (Matrix.fromBlocks (t • (J * (Xᵀ * A * Z)))
          (-((t * t) • (J * (Zᵀ * A * Z)))) 1 (t • (J * (Xᵀ * A * Z)))) *
        Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ) *
        NormedSpace.exp (-(t • (J * (Xᵀ * A * Z)))) := by
  rw [quasiGeodesicRetractionMatrix_eq_exp]
  simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- Matrix-level zero-vector property `(R.1)`: $\mathcal{R}_X^{\mathrm{qgeo}}(0) = X$. -/
@[simp] theorem quasiGeodesicRetractionMatrix_zero {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicRetractionMatrix A J X 0 = X := by
  rw [quasiGeodesicRetractionMatrix_eq_exp]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero,
    NormedSpace.exp_zero, Matrix.mul_one, exp_fromBlocks_zero_zero_one_zero,
    Matrix.fromCols_mul_fromBlocks, add_zero, Matrix.fromCols_mul_fromRows]

open scoped Matrix.Norms.Frobenius in
/-- Matrix-level local-rigidity property `(R.2)`:
$\left.\frac{d}{dt}\right|_{t=0} \mathcal{R}_X^{\mathrm{qgeo}}(t Z) = Z$. -/
theorem hasDerivAt_quasiGeodesicRetractionMatrix {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X Z : Matrix (Fin n) (Fin k) ℝ) :
    HasDerivAt (fun t : ℝ ↦ quasiGeodesicRetractionMatrix A J X (t • Z)) Z 0 := by
  have heq : (fun t : ℝ ↦ quasiGeodesicRetractionMatrix A J X (t • Z)) =
      quasiGeodesicCurve A J X Z :=
    funext (quasiGeodesicRetractionMatrix_smul_eq_quasiGeodesicCurve A J X Z)
  rw [heq]
  exact hasDerivAt_quasiGeodesicCurve_zero A J X Z

end MatrixRetraction

/-! ### 2. Matrix-Level Specializations (`J = I_k` and `A = I_n, J = I_k`) -/

section MatrixSpecializations

/-- **Generalized Stiefel specialization ($J = I_k$)**: `quasiGeodesicRetractionMatrix A 1 X Z`
coincides with `WeightedStiefel.weightedStiefelExp A X Z`. -/
theorem quasiGeodesicRetractionMatrix_one_eq_weightedStiefelExp {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (X Z : Matrix (Fin n) (Fin k) ℝ) :
    quasiGeodesicRetractionMatrix A (1 : Matrix (Fin k) (Fin k) ℝ) X Z =
      WeightedStiefel.weightedStiefelExp A X Z := by
  rw [quasiGeodesicRetractionMatrix_def, WeightedStiefel.weightedStiefelExp_def,
    quasiGeodesicCurve_one_eq_stiefelExpCurve]

/-- Feasibility on the generalized Stiefel manifold $\mathrm{St}_A(k, n)$: when $A$ is symmetric
positive-definite, $X \in \mathrm{St}_A(k, n)$, and $Z \in T_X \mathrm{St}_A(k, n)$,
`quasiGeodesicRetractionMatrix A 1 X Z` equals `WeightedStiefel.weightedStiefelExp A X Z` and
belongs to $\mathrm{St}_A(k, n)$. -/
theorem isWeightedStiefel_quasiGeodesicRetractionMatrix_one {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : X ∈ WeightedStiefel.WeightedStiefelSet (Fin k) A)
    (hZ : Z ∈ WeightedStiefel.weightedStiefelTangentSubmodule A X) :
    WeightedStiefel.IsWeightedStiefel A (quasiGeodesicRetractionMatrix A 1 X Z) ∧
      quasiGeodesicRetractionMatrix A 1 X Z = WeightedStiefel.weightedStiefelExp A X Z := by
  have h := isWeightedStiefel_quasiGeodesicCurve_one hA hX hZ 1
  exact ⟨h.1, quasiGeodesicRetractionMatrix_one_eq_weightedStiefelExp A X Z⟩

/-- **Orthogonal Stiefel specialization ($A = I_n, J = I_k$)**: `quasiGeodesicRetractionMatrix
1 1 X Z` recovers the Edelman–Arias–Smith Stiefel exponential retraction and stays in
$\mathrm{St}(k, n)$. -/
theorem isOrthonormalCols_quasiGeodesicRetractionMatrix_one_one {n k : ℕ}
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.IsOrthonormalCols)
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) X) :
    (quasiGeodesicRetractionMatrix (1 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin k) (Fin k) ℝ) X Z).IsOrthonormalCols ∧
      quasiGeodesicRetractionMatrix 1 1 X Z = WeightedStiefel.weightedStiefelExp 1 X Z := by
  have h := isOrthonormalCols_quasiGeodesicCurve_one_one hX hZ 1
  exact ⟨h.1, quasiGeodesicRetractionMatrix_one_eq_weightedStiefelExp 1 X Z⟩

/-- Membership of `quasiGeodesicRetractionMatrix 1 1 X Z` in `Matrix.stiefelMatrixSet (Fin n)
(Fin k)`. -/
theorem quasiGeodesicRetractionMatrix_one_one_mem_stiefelMatrixSet {n k : ℕ}
    {X Z : Matrix (Fin n) (Fin k) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hZ : Z ∈ IndefiniteStiefel.tangentSpaceSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) X) :
    quasiGeodesicRetractionMatrix (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X Z ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  rw [← IndefiniteStiefel.indefiniteStiefelSet_one_one_eq_stiefelMatrixSet,
    IndefiniteStiefel.mem_indefiniteStiefelSet_iff] at hX ⊢
  exact isIndefiniteStiefel_quasiGeodesicRetractionMatrix Matrix.isSymm_one Matrix.isSymm_one
    (Matrix.one_mul 1) hX hZ

end MatrixSpecializations

/-! ### 3. Formal Retraction Axioms on $\mathrm{iSt}_{A, J}(k, n)$ -/

section ManifoldRetractions

open scoped Matrix.Norms.Frobenius
attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace

private lemma contMDiff_ray_tangentBundle {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent ∞
      (fun t : ℝ ↦ (⟨X, t • v⟩ : TangentBundle
        𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J))) := by
  intro t₀
  let E := Fin (n * k - k * (k + 1) / 2) → ℝ
  let I := 𝓘(ℝ, E)
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, ?_⟩
  let e := trivializationAt E (TangentSpace I) X
  let c : E := (e ⟨X, v⟩).2
  have heq : (fun t : ℝ ↦ (e ⟨X, t • v⟩).2) = fun t : ℝ ↦ t • c := by
    funext t
    have hsmul : (e ⟨X, t • v⟩).2 =
        (e.linearEquivAt ℝ X (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) X))
          (t • v) :=
      Trivialization.linearEquivAt_apply e X
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) X) (t • v) |>.symm
    have hsmul1 : c =
        (e.linearEquivAt ℝ X (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) X)) v :=
      Trivialization.linearEquivAt_apply e X
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) X) v |>.symm
    rw [hsmul, map_smul, ← hsmul1]
  rw [heq]
  exact (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt

private lemma hasMFDerivAt_ray_of_hasDerivAt_coe {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR_smooth : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
      𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ R)
    (hR_zero : ∀ X, R ⟨X, 0⟩ = X)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X)
    (hderiv : HasDerivAt (fun t : ℝ ↦ (R ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val :
          IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v) 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun t : ℝ ↦ R ⟨X, t • v⟩) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v) := by
  let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  let F := Matrix (Fin n) (Fin k) ℝ
  let γ : ℝ → IndefiniteStiefel.IndefiniteStiefelManifold A J := fun t ↦ R ⟨X, t • v⟩
  have hγ0 : γ 0 = X := by simp [γ, hR_zero X]
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    hR_smooth.comp (contMDiff_ray_tangentBundle X v)
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (hγ_smooth 0).mdifferentiableAt (by simp)
  have hι_emb := IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
    (n := n) (k := k) (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)
  have hι_md : MDifferentiableAt I 𝓘(ℝ, F) Subtype.val (γ 0) :=
    (hι_emb.contMDiff (γ 0)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (Subtype.val ∘ γ) 0 =
      (mfderiv I 𝓘(ℝ, F) Subtype.val (γ 0)).comp (mfderiv 𝓘(ℝ, ℝ) I γ 0) :=
    mfderiv_comp (0 : ℝ) hι_md hγ_md
  have hmf_amb : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (Subtype.val ∘ γ) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (mvfderiv I (Subtype.val : _ → F) X v)) :=
    hderiv.hasFDerivAt.hasMFDerivAt
  have hmf_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (Subtype.val ∘ γ) 0 =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (mvfderiv I (Subtype.val : _ → F) X v) :=
    hmf_amb.mfderiv
  have hderiv_eq : mfderiv 𝓘(ℝ, ℝ) I γ 0 =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v :
        TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (γ 0)) := by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    have h1 := DFunLike.congr_fun hcomp s
    rw [hmf_eq, ContinuousLinearMap.comp_apply] at h1
    let r : ℝ := (ContinuousLinearMap.id ℝ ℝ) s
    change r • mvfderiv I (Subtype.val : _ → F) X v =
      (mfderiv I 𝓘(ℝ, F) Subtype.val (γ 0)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 s) at h1
    have h2 : r • mvfderiv I (Subtype.val : _ → F) X v =
        (mfderiv I 𝓘(ℝ, F) Subtype.val (γ 0)) (((ContinuousLinearMap.id ℝ ℝ).smulRight v) s) := by
      have hX_eq : γ 0 = X := hγ0
      rw [hX_eq]
      change r • mvfderiv I (Subtype.val : _ → F) X v =
        (mfderiv I 𝓘(ℝ, F) Subtype.val X) (((ContinuousLinearMap.id ℝ ℝ).smulRight v) r)
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, ← map_smul,
        mvfderiv_apply_eq_mfderiv_apply]
    have hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) Subtype.val (γ 0)) :=
      hι_emb.isImmersion.mfderiv_injective (by simp) (γ 0)
    exact hinj (h1.symm.trans h2)
  exact hγ_md.hasMFDerivAt.congr_mfderiv hderiv_eq

/-- A smooth retraction on the indefinite Stiefel manifold $\mathrm{iSt}_{A, J}(k, n)$:
a $C^\infty$ map $R : T\mathrm{iSt}_{A, J}(k, n) \to \mathrm{iSt}_{A, J}(k, n)$ satisfying
$R_X(0) = X$ and $\left.\frac{d}{dt}\right|_{t=0} R_X(t v) = v$ for all $X \in \mathrm{iSt}_{A, J}$
and $v \in T_X \mathrm{iSt}_{A, J}$. -/
def IsManifoldRetraction {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J) : Prop :=
  ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
      𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ R ∧
    (∀ X : IndefiniteStiefel.IndefiniteStiefelManifold A J, R ⟨X, 0⟩ = X) ∧
    (∀ (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
        (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X),
      HasDerivAt (fun t : ℝ ↦ (R ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
        (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (Subtype.val :
            IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v)
        0)

/-- Definitional expansion of `IsManifoldRetraction`. -/
theorem isManifoldRetraction_def {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    IsManifoldRetraction R ↔
      ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
          𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ R ∧
        (∀ X : IndefiniteStiefel.IndefiniteStiefelManifold A J, R ⟨X, 0⟩ = X) ∧
        (∀ (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
            (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X),
          HasDerivAt (fun t : ℝ ↦ (R ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
            (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
              (Subtype.val :
                IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v)
            0) :=
  Iff.rfl

/-- Equivalent characterization of `IsManifoldRetraction`. -/
theorem isManifoldRetraction_iff {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    IsManifoldRetraction R ↔
      ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
          𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ R ∧
        (∀ X : IndefiniteStiefel.IndefiniteStiefelManifold A J, R ⟨X, 0⟩ = X) ∧
        (∀ (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
            (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X),
          HasDerivAt (fun t : ℝ ↦ (R ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
            (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
              (Subtype.val :
                IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v)
            0) :=
  Iff.rfl

/-- Smoothness extracted from `IsManifoldRetraction`. -/
theorem IsManifoldRetraction.contMDiff {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R) :
    ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
      𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ R :=
  hR.1

/-- Zero-vector axiom `(R.1)` extracted from `IsManifoldRetraction`: $R_X(0) = X$. -/
theorem IsManifoldRetraction.zero {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) : R ⟨X, 0⟩ = X :=
  hR.2.1 X

/-- Local-rigidity axiom `(R.2)` in ambient matrix coordinates extracted from
`IsManifoldRetraction`. -/
theorem IsManifoldRetraction.hasDerivAt {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    HasDerivAt (fun t : ℝ ↦ (R ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val :
          IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v) 0 :=
  hR.2.2 X v

/-- Intrinsic manifold derivative of `t ↦ R ⟨X, t • v⟩` at `t = 0`, deduced from
`IsManifoldRetraction`. -/
theorem IsManifoldRetraction.hasMFDerivAt {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun t : ℝ ↦ R ⟨X, t • v⟩) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
  hasMFDerivAt_ray_of_hasDerivAt_coe hR.contMDiff hR.zero X v (hR.hasDerivAt X v)

/-- Intrinsic manifold-derivative characterization of `IsManifoldRetraction`: a $C^\infty$ map
`R` satisfying `R ⟨X, 0⟩ = X` is a manifold retraction if and only if
$\left.\frac{d}{dt}\right|_{t=0} R_X(t v) = v$ holds intrinsically as `HasMFDerivAt` for all
`X` and `v`. -/
theorem isManifoldRetraction_iff_hasMFDerivAt {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    IsManifoldRetraction R ↔
      ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
          𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ R ∧
        (∀ X : IndefiniteStiefel.IndefiniteStiefelManifold A J, R ⟨X, 0⟩ = X) ∧
        (∀ (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
            (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X),
          HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
            (fun t : ℝ ↦ R ⟨X, t • v⟩) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) := by
  refine ⟨fun hR ↦ ⟨hR.contMDiff, hR.zero, hR.hasMFDerivAt⟩, fun ⟨hsm, h0, hmf⟩ ↦ ?_⟩
  refine ⟨hsm, h0, fun X v ↦ ?_⟩
  let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  have hι_emb := IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
    (n := n) (k := k) (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)
  have hι_mf := ((hι_emb.contMDiff (R ⟨X, (0 : ℝ) • v⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hf := hasMFDerivAt_iff_hasFDerivAt.mp (hι_mf.comp (0 : ℝ) (hmf X v))
  let _ : ContinuousSMul ℝ (Matrix (Fin n) (Fin k) ℝ) := inferInstance
  have hclm : (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
        (Subtype.val : _ → Matrix (Fin n) (Fin k) ℝ) (R ⟨X, (0 : ℝ) • v⟩)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (mvfderiv I (Subtype.val : _ → Matrix (Fin n) (Fin k) ℝ) X v) := by
    refine ContinuousLinearMap.ext fun r ↦ ?_
    change (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
        (Subtype.val : _ → Matrix (Fin n) (Fin k) ℝ) (R ⟨X, (0 : ℝ) • v⟩))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v) r) =
      r • mvfderiv I (Subtype.val : _ → Matrix (Fin n) (Fin k) ℝ) X v
    rw [zero_smul, h0 X, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ← mvfderiv_apply_eq_mfderiv_apply, map_smul]
  change HasFDerivAt (fun t : ℝ ↦ (R ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
    (ContinuousLinearMap.toSpanSingleton ℝ
      (mvfderiv I (Subtype.val : _ → Matrix (Fin n) (Fin k) ℝ) X v)) 0
  exact hclm ▸ hf

/-! ### 4. Manifold Quasi-Geodesic Retraction and Global Retraction Theorem -/

/-- The embedded tangent vector $\mathrm{D}\iota_X(v)$ lies in
`IndefiniteStiefel.tangentSpaceSubmodule A X.1`. -/
theorem mvfderiv_coe_mem_tangentSpaceSubmodule {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val :
          IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v ∈
      IndefiniteStiefel.tangentSpaceSubmodule A X.1 := by
  have hmem : mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (Subtype.val :
        IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v ∈
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val :
          IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X).range :=
    LinearMap.mem_range_self _ v
  rw [IndefiniteStiefel.range_mvfderiv_coe_indefiniteStiefelManifold Fact.out Fact.out Fact.out X,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff,
    IndefiniteStiefel.fderiv_gramMap_apply, ZeroMemClass.coe_zero] at hmem
  rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff]
  exact hmem

/-- The globally defined quasi-geodesic retraction $\mathcal{R}^{\mathrm{qgeo}} :
T \mathrm{iSt}_{A, J}(k, n) \to \mathrm{iSt}_{A, J}(k, n)$ on the indefinite Stiefel
manifold. -/
def quasiGeodesicRetraction {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (p : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (IndefiniteStiefel.IndefiniteStiefelManifold A J)) :
    IndefiniteStiefel.IndefiniteStiefelManifold A J :=
  ⟨quasiGeodesicRetractionMatrix A J p.proj.1
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val :
          IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
        p.proj p.2),
    isIndefiniteStiefel_quasiGeodesicRetractionMatrix Fact.out Fact.out Fact.out p.proj.2
      (mvfderiv_coe_mem_tangentSpaceSubmodule p.proj p.2)⟩

/-- Definitional expansion of `quasiGeodesicRetraction`. -/
theorem quasiGeodesicRetraction_def {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (p : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (IndefiniteStiefel.IndefiniteStiefelManifold A J)) :
    (quasiGeodesicRetraction A J p : Matrix (Fin n) (Fin k) ℝ) =
      quasiGeodesicRetractionMatrix A J p.proj.1
        (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (Subtype.val :
            IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
          p.proj p.2) :=
  rfl

/-- Matrix-coordinate evaluation of `quasiGeodesicRetraction`. -/
@[simp, grind =] theorem coe_quasiGeodesicRetraction {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (p : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (IndefiniteStiefel.IndefiniteStiefelManifold A J)) :
    (quasiGeodesicRetraction A J p : Matrix (Fin n) (Fin k) ℝ) =
      quasiGeodesicRetractionMatrix A J p.proj.1
        (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (Subtype.val :
            IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
          p.proj p.2) :=
  rfl

/-- Explicit block-exponential formula for `(quasiGeodesicRetraction A J ⟨X, v⟩ : Matrix ...)`. -/
theorem coe_quasiGeodesicRetraction_eq_exp {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    let Z := mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (Subtype.val : IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
      X v
    (quasiGeodesicRetraction A J ⟨X, v⟩ : Matrix (Fin n) (Fin k) ℝ) =
      Matrix.fromCols X.1 Z *
        NormedSpace.exp (Matrix.fromBlocks (J * (X.1ᵀ * A * Z)) (-(J * (Zᵀ * A * Z))) 1
          (J * (X.1ᵀ * A * Z))) *
        Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ) *
        NormedSpace.exp (-(J * (X.1ᵀ * A * Z))) := by
  intro Z
  rw [coe_quasiGeodesicRetraction]
  dsimp only
  rw [quasiGeodesicRetractionMatrix_eq_exp, ← frobExp_eq_exp _, ← frobExp_eq_exp _]
  rfl

/-- Manifold-level scaling identity: `(quasiGeodesicRetraction A J ⟨X, t • v⟩ : Matrix ...)`
equals `quasiGeodesicCurve A J X.1 (mvfderiv I Subtype.val X v) t` for all $t \in \mathbb{R}$. -/
theorem coe_quasiGeodesicRetraction_smul_eq_quasiGeodesicCurve {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) (t : ℝ) :
    (quasiGeodesicRetraction A J ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ) =
      quasiGeodesicCurve A J X.1
        (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (Subtype.val :
            IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
          X v)
        t := by
  rw [coe_quasiGeodesicRetraction]
  dsimp only
  rw [map_smul, quasiGeodesicRetractionMatrix_smul_eq_quasiGeodesicCurve]

/-- Manifold-level zero-vector property `(R.1)`:
`quasiGeodesicRetraction A J ⟨X, 0⟩ = X`. -/
@[simp] theorem quasiGeodesicRetraction_zero {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) :
    quasiGeodesicRetraction A J ⟨X, 0⟩ = X := by
  ext1
  rw [coe_quasiGeodesicRetraction]
  dsimp only
  rw [ContinuousLinearMap.map_zero, quasiGeodesicRetractionMatrix_zero]

/-- Manifold-level local-rigidity property `(R.2)` in ambient matrix coordinates:
$\left.\frac{d}{dt}\right|_{t=0} \mathcal{R}_X^{\mathrm{qgeo}}(t v) =
\mathrm{D}\iota_X(v)$. -/
theorem hasDerivAt_coe_quasiGeodesicRetraction {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    HasDerivAt
      (fun t : ℝ ↦ (quasiGeodesicRetraction A J ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ))
      (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (Subtype.val :
          IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ) X v) 0 := by
  have heq : (fun t : ℝ ↦ (quasiGeodesicRetraction A J ⟨X, t • v⟩ : Matrix (Fin n) (Fin k) ℝ)) =
      quasiGeodesicCurve A J X.1
        (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (Subtype.val :
            IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin n) (Fin k) ℝ)
          X v) :=
    funext (coe_quasiGeodesicRetraction_smul_eq_quasiGeodesicCurve A J X v)
  rw [heq]
  exact hasDerivAt_quasiGeodesicCurve_zero A J X.1 _

/-- Smoothness (`C^∞`) of the quasi-geodesic retraction `quasiGeodesicRetraction A J` from
`TangentBundle` to `IndefiniteStiefel.IndefiniteStiefelManifold A J`. -/
theorem contMDiff_quasiGeodesicRetraction {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] :
    ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ).tangent
      𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞ (quasiGeodesicRetraction A J) := by
  let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
  let M := IndefiniteStiefel.IndefiniteStiefelManifold A J
  have hι_emb := IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
    (n := n) (k := k) (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)
  have hp_proj : ContMDiff I.tangent 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) ∞
      (fun p : TangentBundle I M ↦ (p.proj : Matrix (Fin n) (Fin k) ℝ)) :=
    hι_emb.contMDiff.comp (Bundle.contMDiff_proj _)
  have hp_tan : ContMDiff I.tangent 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) ∞
      (fun p : TangentBundle I M ↦
        mvfderiv I (Subtype.val : M → Matrix (Fin n) (Fin k) ℝ) p.proj p.2) := by
    have htmap : ContMDiff I.tangent 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ).tangent ∞
        (tangentMap I 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ)
          (Subtype.val : M → Matrix (Fin n) (Fin k) ℝ)) :=
      hι_emb.contMDiff.contMDiff_tangentMap le_rfl
    intro p₀
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp (htmap p₀)).2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [trivializationAt_model_space_apply]
    exact (mvfderiv_apply_eq_mfderiv_apply
      (Subtype.val : M → Matrix (Fin n) (Fin k) ℝ) p.proj p.2).symm
  have hcomp_cmd : ContMDiff I.tangent 𝓘(ℝ, Matrix (Fin n) (Fin k) ℝ) ∞
      ((Subtype.val : M → Matrix (Fin n) (Fin k) ℝ) ∘ quasiGeodesicRetraction A J) := by
    have heq : (Subtype.val : M → Matrix (Fin n) (Fin k) ℝ) ∘ quasiGeodesicRetraction A J =
        (fun q : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × ℝ ↦
          quasiGeodesicCurve A J q.1 q.2.1 q.2.2) ∘
        fun p : TangentBundle I M ↦ (p.proj.1,
          (mvfderiv I (Subtype.val : M → Matrix (Fin n) (Fin k) ℝ) p.proj p.2, 1)) := by
      funext p
      rfl
    rw [heq]
    exact (contDiff_quasiGeodesicCurve A J).comp_contMDiff
      (hp_proj.prodMk_space (hp_tan.prodMk_space contMDiff_const))
  rw [ContMDiff.iff_comp_isImmersion hι_emb.isImmersion]
  exact ⟨hι_emb.isEmbedding.continuous_iff.mpr hcomp_cmd.continuous, hcomp_cmd⟩

/-- Intrinsic manifold derivative of `t ↦ quasiGeodesicRetraction A J ⟨X, t • v⟩` at
`t = 0`. -/
theorem hasMFDerivAt_quasiGeodesicRetraction {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun t : ℝ ↦ quasiGeodesicRetraction A J ⟨X, t • v⟩) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
  hasMFDerivAt_ray_of_hasDerivAt_coe (contMDiff_quasiGeodesicRetraction A J)
    (quasiGeodesicRetraction_zero A J) X v (hasDerivAt_coe_quasiGeodesicRetraction A J X v)

/-- The quasi-geodesic retraction `quasiGeodesicRetraction A J` is a globally defined smooth
retraction on `IndefiniteStiefel.IndefiniteStiefelManifold A J`. -/
theorem isManifoldRetraction_quasiGeodesicRetraction {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] :
    IsManifoldRetraction (quasiGeodesicRetraction A J) :=
  ⟨contMDiff_quasiGeodesicRetraction A J,
    quasiGeodesicRetraction_zero A J,
    hasDerivAt_coe_quasiGeodesicRetraction A J⟩

/-- Manifold-level generalized Stiefel specialization ($J = I_k$):
`(quasiGeodesicRetraction A 1 ⟨X, v⟩ : Matrix ...)` equals
`WeightedStiefel.weightedStiefelExp A X.1 (mvfderiv I Subtype.val X v)`. -/
theorem coe_quasiGeodesicRetraction_one_eq_weightedStiefelExp {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) [Fact A.IsSymm]
    [Fact ((1 : Matrix (Fin k) (Fin k) ℝ).IsSymm)]
    [Fact ((1 : Matrix (Fin k) (Fin k) ℝ) * 1 = 1)]
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A (1 : Matrix (Fin k) (Fin k) ℝ))
    (v : TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :
    (quasiGeodesicRetraction A (1 : Matrix (Fin k) (Fin k) ℝ) ⟨X, v⟩ :
        Matrix (Fin n) (Fin k) ℝ) =
      WeightedStiefel.weightedStiefelExp A X.1
        (mvfderiv 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
          (Subtype.val :
            IndefiniteStiefel.IndefiniteStiefelManifold A (1 : Matrix (Fin k) (Fin k) ℝ) →
              Matrix (Fin n) (Fin k) ℝ) X v) :=
  quasiGeodesicRetractionMatrix_one_eq_weightedStiefelExp A X.1 _

end ManifoldRetractions

/-! ### 5. Concrete Non-Degenerate Witness on $\mathrm{iSt}_{A, J}(2, 3)$ -/

section Witness

open scoped Matrix.Norms.Frobenius
attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace

/-- Concrete non-degenerate witness on $\mathrm{iSt}_{A, J}(2, 3)$ with
$A = \mathrm{diag}(1, -1, 1)$ and $J = \mathrm{diag}(1, -1)$, verifying
`IsManifoldRetraction (quasiGeodesicRetraction A J)`, `(R.1)`, `(R.2)` via `HasMFDerivAt`,
and nontriviality `quasiGeodesicRetraction A J ⟨X, v⟩ ≠ X` with $S_0 \neq 0$ and $V_0 \neq 0$. -/
theorem witness_retraction_fin3_fin2 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let _ : Fact A.IsSymm := ⟨Matrix.isSymm_diagonal _⟩
    let _ : Fact J.IsSymm := ⟨Matrix.isSymm_diagonal _⟩
    let _ : Fact (J * J = 1) := ⟨by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]⟩
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    have hX₀ : IndefiniteStiefel.IsIndefiniteStiefel A J X₀ := by
      rw [IndefiniteStiefel.isIndefiniteStiefel_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, J, X₀, Matrix.mul_apply, Fin.sum_univ_three]
    let X : IndefiniteStiefel.IndefiniteStiefelManifold A J := ⟨X₀, hX₀⟩
    IsManifoldRetraction (quasiGeodesicRetraction A J) ∧
      ∃ v : TangentSpace 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ) X,
        v ≠ 0 ∧
        quasiGeodesicS₀ A X₀
          (mvfderiv 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ) Subtype.val X v) ≠ 0 ∧
        quasiGeodesicV₀ A
          (mvfderiv 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ) Subtype.val X v) ≠ 0 ∧
        quasiGeodesicRetraction A J ⟨X, 0⟩ = X ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ)
          (fun t : ℝ ↦ quasiGeodesicRetraction A J ⟨X, t • v⟩) 0
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v) ∧
        quasiGeodesicRetraction A J ⟨X, v⟩ ≠ X := by
  intro A J _ _ _ X₀ hX₀ X
  let Z₀ : Matrix (Fin 3) (Fin 2) ℝ := !![0, 1; 1, 0; 0, 0]
  have hZ₀ : Z₀ ∈ IndefiniteStiefel.tangentSpaceSubmodule A X₀ := by
    rw [IndefiniteStiefel.mem_tangentSpaceSubmodule_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X₀, Z₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hZ₀_range : Z₀ ∈ (mvfderiv 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ)
      (Subtype.val : IndefiniteStiefel.IndefiniteStiefelManifold A J → Matrix (Fin 3) (Fin 2) ℝ)
      X).range := by
    rw [IndefiniteStiefel.range_mvfderiv_coe_indefiniteStiefelManifold Fact.out Fact.out Fact.out X,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff,
      IndefiniteStiefel.fderiv_gramMap_apply, ZeroMemClass.coe_zero,
      ← IndefiniteStiefel.mem_tangentSpaceSubmodule_iff]
    exact hZ₀
  obtain ⟨v, hv⟩ := hZ₀_range
  change mvfderiv 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ) Subtype.val X v = Z₀ at hv
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, ContinuousLinearMap.map_zero] at hv
    have h01 := congr_fun (congr_fun hv 0) 1
    simp [Z₀] at h01
  have hS₀ : quasiGeodesicS₀ A X₀ Z₀ ≠ 0 := by
    intro hS
    have h01 := congr_fun (congr_fun hS 0) 1
    rw [quasiGeodesicS₀_def] at h01
    simp [A, X₀, Z₀, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hV₀ : quasiGeodesicV₀ A Z₀ ≠ 0 := by
    intro hV
    have h00 := congr_fun (congr_fun hV 0) 0
    rw [quasiGeodesicV₀_def] at h00
    simp [A, Z₀, Matrix.mul_apply, Fin.sum_univ_three] at h00
  let Y : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun s ↦ Real.cosh s • X₀ + Real.sinh s • Z₀
  let Y' : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun s ↦ Real.sinh s • X₀ + Real.cosh s • Z₀
  have hY_deriv : ∀ s, HasDerivAt Y (Y' s) s := fun s ↦
    ((Real.hasDerivAt_cosh s).smul_const X₀).fun_add ((Real.hasDerivAt_sinh s).smul_const Z₀)
  have hY'_deriv : ∀ s, HasDerivAt Y' (Y s) s := fun s ↦
    ((Real.hasDerivAt_sinh s).smul_const X₀).fun_add ((Real.hasDerivAt_cosh s).smul_const Z₀)
  have hY_feas : ∀ s, IndefiniteStiefel.IsIndefiniteStiefel A J (Y s) := by
    intro s
    rw [IndefiniteStiefel.isIndefiniteStiefel_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, J, Y, X₀, Z₀, Matrix.mul_apply, Fin.sum_univ_three]
    · have := Real.cosh_sq_sub_sinh_sq s; linarith
    · ring
    · ring
    · have := Real.cosh_sq_sub_sinh_sq s; linarith
  have hY_ode : ∀ s, Y s + Y s * J * ((Y' s)ᵀ * A * Y' s) = 0 := by
    intro s
    have hV : (Y' s)ᵀ * A * Y' s = -J := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, J, Y', X₀, Z₀, Matrix.mul_apply, Fin.sum_univ_three]
      · have := Real.cosh_sq_sub_sinh_sq s; linarith
      · ring
      · ring
      · have := Real.cosh_sq_sub_sinh_sq s; linarith
    rw [hV, Matrix.mul_neg, Matrix.mul_assoc, (Fact.out : J * J = 1), Matrix.mul_one,
      add_neg_cancel]
  have hY0 : Y 0 = X₀ := by simp [Y]
  have hY'0 : Y' 0 = Z₀ := by simp [Y']
  have huniq : Y 1 = quasiGeodesicCurve A J X₀ Z₀ 1 :=
    eq_quasiGeodesicCurve_of_ode Fact.out Fact.out Fact.out hY_deriv
      hY'_deriv hY_ode hY_feas hY0 hY'0 1
  have hne : quasiGeodesicRetraction A J ⟨X, v⟩ ≠ X := by
    intro hR
    have hmat := congrArg Subtype.val hR
    rw [coe_quasiGeodesicRetraction] at hmat
    dsimp only at hmat
    rw [hv, quasiGeodesicRetractionMatrix_def, ← huniq] at hmat
    have h10 := congr_fun (congr_fun hmat 1) 0
    simp [Y, X, X₀, Z₀] at h10
  refine ⟨isManifoldRetraction_quasiGeodesicRetraction A J, v, hv_ne, ?_, ?_,
    quasiGeodesicRetraction_zero A J X, hasMFDerivAt_quasiGeodesicRetraction A J X v, hne⟩
  · rwa [hv]
  · rwa [hv]

end Witness

end Papers.arxiv_2509_16113

end
