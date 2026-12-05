module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Elia De Falco, Enrico Schiassi,
   Francesco Calabrò, "Least Squares with Equality constraints Extreme Learning Machines for
   the resolution of PDEs", arXiv:2503.19185, https://arxiv.org/abs/2503.19185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2503_19185.BoundaryMethods
public import Papers.arxiv_2503_19185.Collocation
public import Papers.arxiv_2503_19185.Defs
public import Papers.arxiv_2503_19185.LseElm
public import Papers.arxiv_2503_19185.Pielm

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Method Comparisons, Error Metrics, Scaling Laws, and Joint Non-Vacuity Witnesses

This module formalizes the comparative analysis of LSE-ELM, PIELM, and XTFC in Section 3
(`confronti.tex`), the nonlinear Gauss–Newton subproblem step (`LSE.tex`, `parabolic.tex`), and
joint intended-domain non-vacuity witnesses on concrete 2D PDE configurations:

1. **SVD basis-independence and nonlinear Gauss–Newton step (`LSE.tex`, `parabolic.tex`)**:
   proves that `MatrixSvd.solveConstrained` is independent of the choice of SVD decomposition
   (`MatrixSvd.solveConstrained_eq_of_svd`), defines the reduced Gauss–Newton update
   `MatrixSvd.gaussNewtonReducedStep` and ambient update `MatrixSvd.gaussNewtonStep`, and proves
   least-squares optimality (`MatrixSvd.gaussNewtonReducedStep_isLeastSquaresSol`) and exact
   constraint invariance (`MatrixSvd.gaussNewtonStep_preserves_constraint`).
2. **Two-term PDE Root Mean Squared Error (`confronti.tex`, Eq. (29))**: defines `pdeRmse`
   combining interior and boundary test-grid RMSEs, links it via
   `pdeRmse_sq_eq_add_rootMeanSquareError_sq` to `NumericalAnalysis.rootMeanSquareError`, proves
   nonnegativity, symmetry, definiteness, and the triangle inequality (`pdeRmse_triangle`), and
   proves that for XTFC (and exact-boundary LSE-ELM approximations) `pdeRmse` collapses to the pure
   interior RMSE (`pdeRmse_eq_interior_of_boundary_exact`).
3. **Training-set scaling regimes, network parameterizations, and system dimensions**: defines
   `PointScalingRegime` (`fixed`, `linear`, `sqrt`) and `ParamRegime`
   (`underParametrized`, `square`, `overParametrized`), proves scale invariance of the square-root
   density law `N_B / (4l) = √(N_I / l²)` (`sqrt_density_law_iff`), and proves strict row/column
   reduction (`lseInteriorSystem_rows_lt`, `lseInteriorSystem_cols_lt`) and underdeterminedness
   of the reduced LSE-ELM system when `L = 2N`
   (`lseInteriorSystem_underdetermined_of_overParametrized`).
4. **Joint intended-domain non-vacuity witnesses (`exists_lseElm_2d_poisson_witness`,
   `exists_xtfc_2d_poisson_witness`)**: constructs non-degenerate `d = 2` `Real.tanh`-activated ELM
   and Coons'-patch XTFC Poisson problems verifying joint satisfiability of all main optimality,
   KKT, spectral conditioning, and `λ → ∞` PIELM limit hypotheses.

## Main declarations

- `Papers.arxiv_2503_19185.MatrixSvd.solveConstrained_eq_of_svd`,
  `Papers.arxiv_2503_19185.MatrixSvd.gaussNewtonReducedStep`,
  `Papers.arxiv_2503_19185.MatrixSvd.gaussNewtonStep`,
  `Papers.arxiv_2503_19185.MatrixSvd.gaussNewtonReducedStep_isLeastSquaresSol`,
  `Papers.arxiv_2503_19185.MatrixSvd.gaussNewtonStep_preserves_constraint`.
- `Papers.arxiv_2503_19185.pdeRmse`,
  `Papers.arxiv_2503_19185.pdeRmse_sq_eq_add_rootMeanSquareError_sq`,
  `Papers.arxiv_2503_19185.pdeRmse_triangle`,
  `Papers.arxiv_2503_19185.pdeRmse_eq_zero_iff`,
  `Papers.arxiv_2503_19185.pdeRmse_eq_interior_of_boundary_exact`.
- `Papers.arxiv_2503_19185.PointScalingRegime`,
  `Papers.arxiv_2503_19185.SatisfiesPointScaling`,
  `Papers.arxiv_2503_19185.sqrt_density_law_iff`,
  `Papers.arxiv_2503_19185.ParamRegime`,
  `Papers.arxiv_2503_19185.SatisfiesParamRegime`,
  `Papers.arxiv_2503_19185.lseInteriorSystem_rows_lt`,
  `Papers.arxiv_2503_19185.lseInteriorSystem_cols_lt`,
  `Papers.arxiv_2503_19185.lseInteriorSystem_underdetermined_of_overParametrized`.
- `Papers.arxiv_2503_19185.exists_lseElm_2d_poisson_witness`,
  `Papers.arxiv_2503_19185.exists_xtfc_2d_poisson_witness`.

## Source correspondence

- `LSE.tex` (`\label{Sect:Constrained}`, Eqs. (19)–(28)): `MatrixSvd.solveConstrained_eq_of_svd`,
  `MatrixSvd.gaussNewtonReducedStep`, `MatrixSvd.gaussNewtonStep`,
  `MatrixSvd.gaussNewtonReducedStep_isLeastSquaresSol`,
  `MatrixSvd.gaussNewtonStep_preserves_constraint`.
- `confronti.tex` (`\label{sect:COMPARISON}`, Eq. (29), scaling & dimension comparison):
  `pdeRmse`, `pdeRmse_sq_eq_add_rootMeanSquareError_sq`, `pdeRmse_triangle`,
  `PointScalingRegime`, `sqrt_density_law_iff`, `ParamRegime`, `lseInteriorSystem_rows_lt`,
  `lseInteriorSystem_cols_lt`, `lseInteriorSystem_underdetermined_of_overParametrized`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace Laplacian
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2503_19185

private lemma mul_toEuclideanLin_eq {a b c : ℕ}
    (M₁ : Matrix (Fin a) (Fin b) ℝ) (M₂ : Matrix (Fin b) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-! ### 1. SVD Uniqueness and Nonlinear Gauss–Newton Step -/

section SvdAndGaussNewton

variable {m n p : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}

/-- `MatrixSvd.solveConstrained A f g` depends only on the matrices `C`, `A` and vectors `f`, `g`,
not on the choice of singular value decomposition `svd : MatrixSvd C`. -/
theorem MatrixSvd.solveConstrained_eq_of_svd (svd₁ svd₂ : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin m)) :
    svd₁.solveConstrained A f g = svd₂.solveConstrained A f g := by
  rw [svd₁.solveConstrained_eq_pinv, svd₂.solveConstrained_eq_pinv]

/-- Reduced-space Gauss–Newton increment `δz = -(J V_⊥)⁺ r` for a nonlinear residual `r ∈ ℝ^p`
and ambient Jacobian matrix `J ∈ ℝ^{p × n}`. -/
noncomputable def MatrixSvd.gaussNewtonReducedStep (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin (n - svd.rank)) :=
  -((J_mat * svd.vNull).pinv.toEuclideanLin r)

/-- Definitional unfolding of `MatrixSvd.gaussNewtonReducedStep`. -/
theorem MatrixSvd.gaussNewtonReducedStep_def (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    svd.gaussNewtonReducedStep J_mat r = -((J_mat * svd.vNull).pinv.toEuclideanLin r) :=
  rfl

/-- Ambient Gauss–Newton parameter update `δβ = V_⊥ δz = -V_⊥ (J V_⊥)⁺ r` (`LSE.tex` Eq. (28)).
-/
noncomputable def MatrixSvd.gaussNewtonStep (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  svd.vNull.toEuclideanLin (svd.gaussNewtonReducedStep J_mat r)

/-- Definitional unfolding of `MatrixSvd.gaussNewtonStep`. -/
theorem MatrixSvd.gaussNewtonStep_def (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    svd.gaussNewtonStep J_mat r =
      svd.vNull.toEuclideanLin (svd.gaussNewtonReducedStep J_mat r) :=
  rfl

/-- The reduced Gauss–Newton increment `svd.gaussNewtonReducedStep J_mat r` solves the linearized
reduced least-squares subproblem `min_{δz} ‖(J V_⊥) δz - (-r)‖₂`. -/
theorem MatrixSvd.gaussNewtonReducedStep_isLeastSquaresSol (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    (J_mat * svd.vNull).IsLeastSquaresSol (-r) (svd.gaussNewtonReducedStep J_mat r) := by
  rw [MatrixSvd.gaussNewtonReducedStep_def, ← map_neg]
  exact Matrix.isLeastSquaresSol_pinv (J_mat * svd.vNull) (-r)

/-- Pointwise norm optimality of `svd.gaussNewtonReducedStep J_mat r` for `‖r + J V_⊥ δz‖₂`. -/
theorem MatrixSvd.gaussNewtonReducedStep_isMinOn (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    IsMinOn
      (fun dz : EuclideanSpace ℝ (Fin (n - svd.rank)) ↦
        ‖r + J_mat.toEuclideanLin (svd.vNull.toEuclideanLin dz)‖)
      Set.univ (svd.gaussNewtonReducedStep J_mat r) := by
  rw [isMinOn_univ_iff]
  intro dz
  have hsub : ∀ w : EuclideanSpace ℝ (Fin (n - svd.rank)),
      r + J_mat.toEuclideanLin (svd.vNull.toEuclideanLin w) =
        (J_mat * svd.vNull).toEuclideanLin w - (-r) := fun w ↦ by
    rw [← mul_toEuclideanLin_eq, sub_neg_eq_add, add_comm]
  rw [hsub, hsub]
  exact svd.gaussNewtonReducedStep_isLeastSquaresSol J_mat r dz

/-- Because `V_⊥` has orthonormal columns, the ambient Gauss–Newton update `δβ = V_⊥ δz` has the
same Euclidean norm as the reduced increment `δz`: `‖δβ‖₂ = ‖δz‖₂`. -/
theorem MatrixSvd.gaussNewtonStep_norm_eq (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    ‖svd.gaussNewtonStep J_mat r‖ = ‖svd.gaussNewtonReducedStep J_mat r‖ := by
  rw [MatrixSvd.gaussNewtonStep_def]
  exact svd.norm_vNull _

/-- Adding the Gauss–Newton step `svd.gaussNewtonStep J_mat r` to any parameter vector `β` leaves
`C β` invariant (`C (β + δβ) = C β`). -/
theorem MatrixSvd.gaussNewtonStep_preserves_constraint (svd : MatrixSvd C)
    (J_mat : Matrix (Fin p) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (beta : EuclideanSpace ℝ (Fin n)) :
    C.toEuclideanLin (beta + svd.gaussNewtonStep J_mat r) = C.toEuclideanLin beta := by
  rw [MatrixSvd.gaussNewtonStep_def]
  exact svd.feasible_update_invariant beta _

end SvdAndGaussNewton

/-! ### 2. Two-Term PDE Root Mean Squared Error (`confronti.tex` Eq. (29)) -/

section PdeRmse

variable {d N_I N_B : ℕ}

/-- Two-term test-set Root Mean Squared Error (`confronti.tex` Eq. (29)):
`RMSE(u, u*) = √((1 / N_I) ∑_i (u(x_i) - u*(x_i))² + (1 / N_B) ∑_k (u(x_k) - u*(x_k))²)`. -/
noncomputable def pdeRmse
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u uStar : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt
    ((∑ i : Fin N_I, (u (ptsI i) - uStar (ptsI i)) ^ 2) / (N_I : ℝ) +
     (∑ k : Fin N_B, (u (ptsB k) - uStar (ptsB k)) ^ 2) / (N_B : ℝ))

/-- Definitional unfolding of `pdeRmse`. -/
theorem pdeRmse_def
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u uStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u uStar =
      Real.sqrt
        ((∑ i : Fin N_I, (u (ptsI i) - uStar (ptsI i)) ^ 2) / (N_I : ℝ) +
         (∑ k : Fin N_B, (u (ptsB k) - uStar (ptsB k)) ^ 2) / (N_B : ℝ)) :=
  rfl

/-- Bridge expressing `pdeRmse` directly in terms of `NumericalAnalysis.rootMeanSquareError` on the
interior and boundary test grids. -/
theorem pdeRmse_eq_sqrt_add_rootMeanSquareError_sq
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u uStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u uStar =
      Real.sqrt
        (NumericalAnalysis.rootMeanSquareError (u ∘ ptsI) (uStar ∘ ptsI) ^ 2 +
         NumericalAnalysis.rootMeanSquareError (u ∘ ptsB) (uStar ∘ ptsB) ^ 2) := by
  rw [pdeRmse_def, NumericalAnalysis.rootMeanSquareError_sq,
    NumericalAnalysis.rootMeanSquareError_sq]
  simp only [Fintype.card_fin, Function.comp_apply]

/-- Squared-error decomposition `pdeRmse² = RMSE_I² + RMSE_B²`. -/
theorem pdeRmse_sq_eq_add_rootMeanSquareError_sq
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u uStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u uStar ^ 2 =
      NumericalAnalysis.rootMeanSquareError (u ∘ ptsI) (uStar ∘ ptsI) ^ 2 +
      NumericalAnalysis.rootMeanSquareError (u ∘ ptsB) (uStar ∘ ptsB) ^ 2 := by
  rw [pdeRmse_eq_sqrt_add_rootMeanSquareError_sq]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `pdeRmse`. -/
theorem pdeRmse_nonneg
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u uStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ pdeRmse ptsI ptsB u uStar :=
  Real.sqrt_nonneg _

/-- Reflexivity: `pdeRmse ptsI ptsB u u = 0`. -/
@[simp, grind =]
theorem pdeRmse_self
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u u = 0 := by
  simp [pdeRmse_def]

/-- Symmetry: `pdeRmse ptsI ptsB u v = pdeRmse ptsI ptsB v u`. -/
theorem pdeRmse_comm
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u v = pdeRmse ptsI ptsB v u := by
  rw [pdeRmse_eq_sqrt_add_rootMeanSquareError_sq, pdeRmse_eq_sqrt_add_rootMeanSquareError_sq,
    NumericalAnalysis.rootMeanSquareError_comm (u ∘ ptsI) (v ∘ ptsI),
    NumericalAnalysis.rootMeanSquareError_comm (u ∘ ptsB) (v ∘ ptsB)]

/-- Triangle inequality for the two-term `pdeRmse` metric. -/
theorem pdeRmse_triangle
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u v w : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u w ≤ pdeRmse ptsI ptsB u v + pdeRmse ptsI ptsB v w := by
  let a₁ := NumericalAnalysis.rootMeanSquareError (u ∘ ptsI) (w ∘ ptsI)
  let b₁ := NumericalAnalysis.rootMeanSquareError (u ∘ ptsB) (w ∘ ptsB)
  let a₂ := NumericalAnalysis.rootMeanSquareError (u ∘ ptsI) (v ∘ ptsI)
  let b₂ := NumericalAnalysis.rootMeanSquareError (u ∘ ptsB) (v ∘ ptsB)
  let a₃ := NumericalAnalysis.rootMeanSquareError (v ∘ ptsI) (w ∘ ptsI)
  let b₃ := NumericalAnalysis.rootMeanSquareError (v ∘ ptsB) (w ∘ ptsB)
  have ha₁ : 0 ≤ a₁ := NumericalAnalysis.rootMeanSquareError_nonneg _ _
  have hb₁ : 0 ≤ b₁ := NumericalAnalysis.rootMeanSquareError_nonneg _ _
  have ha : a₁ ≤ a₂ + a₃ := NumericalAnalysis.rootMeanSquareError_triangle _ _ _
  have hb : b₁ ≤ b₂ + b₃ := NumericalAnalysis.rootMeanSquareError_triangle _ _ _
  have hcs : a₂ * a₃ + b₂ * b₃ ≤ Real.sqrt (a₂ ^ 2 + b₂ ^ 2) * Real.sqrt (a₃ ^ 2 + b₃ ^ 2) := by
    rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (a₂ * b₃ - a₃ * b₂)]
  have hsq : a₁ ^ 2 + b₁ ^ 2 ≤
      (Real.sqrt (a₂ ^ 2 + b₂ ^ 2) + Real.sqrt (a₃ ^ 2 + b₃ ^ 2)) ^ 2 := by
    have ha_sq : a₁ ^ 2 ≤ (a₂ + a₃) ^ 2 := pow_le_pow_left₀ ha₁ ha 2
    have hb_sq : b₁ ^ 2 ≤ (b₂ + b₃) ^ 2 := pow_le_pow_left₀ hb₁ hb 2
    have hr₂ : Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ^ 2 = a₂ ^ 2 + b₂ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hr₃ : Real.sqrt (a₃ ^ 2 + b₃ ^ 2) ^ 2 = a₃ ^ 2 + b₃ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith
  rw [pdeRmse_eq_sqrt_add_rootMeanSquareError_sq, pdeRmse_eq_sqrt_add_rootMeanSquareError_sq,
    pdeRmse_eq_sqrt_add_rootMeanSquareError_sq]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

/-- Definiteness of `pdeRmse`: when `0 < N_I` and `0 < N_B`, `pdeRmse ptsI ptsB u v = 0` holds if
and only if `u` and `v` agree at all interior and boundary test points. -/
theorem pdeRmse_eq_zero_iff (hI : 0 < N_I) (hB : 0 < N_B)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdeRmse ptsI ptsB u v = 0 ↔
      (∀ i : Fin N_I, u (ptsI i) = v (ptsI i)) ∧
        (∀ k : Fin N_B, u (ptsB k) = v (ptsB k)) := by
  have hneI : Nonempty (Fin N_I) := Fin.pos_iff_nonempty.mp hI
  have hneB : Nonempty (Fin N_B) := Fin.pos_iff_nonempty.mp hB
  rw [pdeRmse_eq_sqrt_add_rootMeanSquareError_sq,
    Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff,
    NumericalAnalysis.rootMeanSquareError_eq_zero_iff,
    NumericalAnalysis.rootMeanSquareError_eq_zero_iff,
    funext_iff, funext_iff]
  rfl

/-- When boundary values are reproduced exactly on `ptsB` (as in XTFC by construction or in
consistent LSE-ELM), the boundary RMSE term vanishes and `pdeRmse` equals the interior RMSE. -/
theorem pdeRmse_eq_interior_of_boundary_exact
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    {u uStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ k : Fin N_B, u (ptsB k) = uStar (ptsB k)) :
    pdeRmse ptsI ptsB u uStar =
      NumericalAnalysis.rootMeanSquareError (u ∘ ptsI) (uStar ∘ ptsI) := by
  have hzero : NumericalAnalysis.rootMeanSquareError (u ∘ ptsB) (uStar ∘ ptsB) = 0 :=
    (NumericalAnalysis.rootMeanSquareError_eq_zero_iff (u ∘ ptsB) (uStar ∘ ptsB)).mpr
      (funext hB)
  rw [pdeRmse_eq_sqrt_add_rootMeanSquareError_sq, hzero]
  simp [Real.sqrt_sq (NumericalAnalysis.rootMeanSquareError_nonneg _ _)]

end PdeRmse

/-! ### 3. Scaling Laws, Parameter Regimes, and Linear-System Dimensions -/

section ScalingAndDimensions

/-- Training-set interior/boundary point-scaling laws studied in Section 3 (`confronti.tex`):
- `fixed c`: `N_B = c` while `N_I` increases;
- `linear`: `N_B = N_I` (`N_B = N_I = N / 2`);
- `sqrt`: perimeter-to-area square-root law `N_B / (4l) = √(N_I / l²)`, i.e. `N_B² = 16 N_I`. -/
inductive PointScalingRegime where
  | fixed (c : ℕ) : PointScalingRegime
  | linear : PointScalingRegime
  | sqrt : PointScalingRegime
  deriving DecidableEq, Repr

/-- Predicate characterizing whether `(N_I, N_B)` satisfies a `PointScalingRegime`. -/
def SatisfiesPointScaling (regime : PointScalingRegime) (N_I N_B : ℕ) : Prop :=
  match regime with
  | .fixed c => N_B = c
  | .linear => N_B = N_I
  | .sqrt => N_B ^ 2 = 16 * N_I

/-- Simplification lemmas for `SatisfiesPointScaling`. -/
@[simp, grind =]
theorem satisfiesPointScaling_fixed (c N_I N_B : ℕ) :
    SatisfiesPointScaling (.fixed c) N_I N_B ↔ N_B = c := Iff.rfl

@[simp, grind =]
theorem satisfiesPointScaling_linear (N_I N_B : ℕ) :
    SatisfiesPointScaling .linear N_I N_B ↔ N_B = N_I := Iff.rfl

@[simp, grind =]
theorem satisfiesPointScaling_sqrt (N_I N_B : ℕ) :
    SatisfiesPointScaling .sqrt N_I N_B ↔ N_B ^ 2 = 16 * N_I := Iff.rfl

/-- Scale invariance of the perimeter-to-area square-root density law (`confronti.tex` line 41):
for any square `[0, l]²` with side length `l > 0`, `N_B / (4l) = √(N_I / l²)` holds if and only if
`N_B² = 16 N_I`. -/
theorem sqrt_density_law_iff {l : ℝ} (hl : 0 < l) (N_I N_B : ℕ) :
    (N_B : ℝ) / (4 * l) = Real.sqrt ((N_I : ℝ) / l ^ 2) ↔ N_B ^ 2 = 16 * N_I := by
  have hsqrt : Real.sqrt ((N_I : ℝ) / l ^ 2) = Real.sqrt (N_I : ℝ) / l := by
    rw [Real.sqrt_div (Nat.cast_nonneg N_I), Real.sqrt_sq hl.le]
  rw [hsqrt]
  constructor
  · intro h
    have hmul : (N_B : ℝ) = 4 * Real.sqrt (N_I : ℝ) := by
      field_simp [hl.ne'] at h ⊢
      linarith
    have hreal : ((N_B ^ 2 : ℕ) : ℝ) = ((16 * N_I : ℕ) : ℝ) := by
      push_cast
      calc (N_B : ℝ) ^ 2
          = (4 * Real.sqrt (N_I : ℝ)) ^ 2 := by rw [hmul]
        _ = 16 * (Real.sqrt (N_I : ℝ) ^ 2) := by ring
        _ = 16 * (N_I : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg N_I)]
    exact Nat.cast_injective hreal
  · intro h
    have hreal : (N_B : ℝ) ^ 2 = (4 * Real.sqrt (N_I : ℝ)) ^ 2 := by
      have hcast : ((N_B ^ 2 : ℕ) : ℝ) = ((16 * N_I : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast at hcast
      rw [hcast]
      calc 16 * (N_I : ℝ)
          = 16 * Real.sqrt (N_I : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg N_I)]
        _ = (4 * Real.sqrt (N_I : ℝ)) ^ 2 := by ring
    have hnb : (N_B : ℝ) = 4 * Real.sqrt (N_I : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N_B, Real.sqrt_nonneg (N_I : ℝ)]
    rw [hnb]
    field_simp [hl.ne']

/-- Network parameterization regimes comparing hidden neurons `L` to total training points
`N = N_I + N_B` (`confronti.tex` lines 50–54):
- `underParametrized`: `L = N / 2` (`2 * L = N`);
- `square`: `L = N`;
- `overParametrized`: `L = 2 * N`. -/
inductive ParamRegime where
  | underParametrized : ParamRegime
  | square : ParamRegime
  | overParametrized : ParamRegime
  deriving DecidableEq, Repr

/-- Predicate characterizing whether `(N_I, N_B, L)` satisfies a `ParamRegime` with total
collocation count `N = N_I + N_B`. -/
def SatisfiesParamRegime (regime : ParamRegime) (N_I N_B L : ℕ) : Prop :=
  let N := N_I + N_B
  match regime with
  | .underParametrized => 2 * L = N
  | .square => L = N
  | .overParametrized => L = 2 * N

/-- Simplification lemmas for `SatisfiesParamRegime`. -/
@[simp, grind =]
theorem satisfiesParamRegime_underParametrized (N_I N_B L : ℕ) :
    SatisfiesParamRegime .underParametrized N_I N_B L ↔ 2 * L = N_I + N_B := Iff.rfl

@[simp, grind =]
theorem satisfiesParamRegime_square (N_I N_B L : ℕ) :
    SatisfiesParamRegime .square N_I N_B L ↔ L = N_I + N_B := Iff.rfl

@[simp, grind =]
theorem satisfiesParamRegime_overParametrized (N_I N_B L : ℕ) :
    SatisfiesParamRegime .overParametrized N_I N_B L ↔ L = 2 * (N_I + N_B) := Iff.rfl

/-- Row-count reduction (`confronti.tex` line 58): whenever `0 < N_B`, the reduced LSE-ELM
interior system `svd.reducedMatrix A` (`N_I` rows) has strictly fewer rows than the stacked
PIELM system `Matrix.fromRows C A` (`N_B + N_I` rows). -/
theorem lseInteriorSystem_rows_lt {N_I N_B : ℕ} (hB : 0 < N_B) :
    N_I < N_B + N_I :=
  Nat.lt_add_of_pos_left hB

/-- Column-count reduction (`confronti.tex` line 58): whenever `C ≠ 0`, `0 < svd.rank`, so the
reduced LSE-ELM interior system `svd.reducedMatrix A` (`L - svd.rank` columns) has strictly fewer
columns than both PIELM and XTFC (`L` columns). -/
theorem lseInteriorSystem_cols_lt {N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (hC : C ≠ 0) :
    L - svd.rank < L := by
  have hr_pos : 0 < svd.rank := by
    by_contra hr0
    have hr_zero : svd.rank = 0 := Nat.eq_zero_of_not_pos hr0
    apply hC
    ext i j
    have hfac := congrFun (congrFun svd.factorization i) j
    rw [hfac]
    simp [Matrix.mul_apply, hr_zero]
  exact Nat.sub_lt (lt_of_lt_of_le hr_pos svd.rank_le_right) hr_pos

/-- In the over-parametrized regime `L = 2 (N_I + N_B)` with `0 < N_I + N_B`, the reduced LSE-ELM
interior matrix `svd.reducedMatrix A ∈ ℝ^{N_I × (L - svd.rank)}` is always strictly underdetermined
(`N_I < L - svd.rank`). -/
theorem lseInteriorSystem_underdetermined_of_overParametrized {N_I N_B L : ℕ}
    {C : Matrix (Fin N_B) (Fin L) ℝ} (svd : MatrixSvd C)
    (hover : SatisfiesParamRegime .overParametrized N_I N_B L) (hN : 0 < N_I + N_B) :
    N_I < L - svd.rank := by
  rw [satisfiesParamRegime_overParametrized] at hover
  have hr_le : svd.rank ≤ N_B := svd.rank_le_left
  omega

end ScalingAndDimensions

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def witnessElm2D : ElmAnsatz 2 3 where
  inputWeight :=
    ![0, EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1]
  bias := ![1, 0, 0]
  activation := Real.tanh

private lemma sinh_half_pos : 0 < Real.sinh (1 / 2 : ℝ) :=
  Real.sinh_pos_iff.mpr (by norm_num)

private lemma tanh_one_pos : 0 < Real.tanh (1 : ℝ) :=
  Real.tanh_eq_sinh_div_cosh 1 ▸
    div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)

private lemma tanh_one_ne_zero : Real.tanh (1 : ℝ) ≠ 0 :=
  tanh_one_pos.ne'

private lemma hasDerivAt_tanh_real (t : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq t
  rwa [hnum] at hd

private lemma laplacian_tanh_coord1_at_half :
    Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.tanh (x 1))
      (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) =
      -2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3 := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.tanh (x 1)
  have hf_cd : ContDiff ℝ ⊤ f := NeuralNetwork.contDiff_tanh.comp p1.contDiff
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) :=
    (hf_cd.contDiffAt.fderiv_right (m := 1) le_top).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) h2]
  have hfd_eq : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        if i = 1 then 1 / Real.cosh (y 1) ^ 2 else 0 := by
    intro i y
    rw [EuclideanSpace.basisFun_apply]
    have hcomp := (hasDerivAt_tanh_real (y 1)).hasFDerivAt.comp y p1.hasFDerivAt
    change HasFDerivAt f _ y at hcomp
    rw [hcomp.fderiv]
    fin_cases i
    · simp [p1]
    · simp [p1]
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by
    have hzero : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = 0 := by
      ext y; rw [hfd_eq 0 y]; rfl
    rw [hzero]
    simp
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
        fun y ↦ 1 / Real.cosh (y 1) ^ 2 := by
      ext y; rw [hfd_eq 1 y]; rfl
    rw [hfun]
    have hcosh2 : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ 2)
        (2 * Real.cosh (1 / 2) * Real.sinh (1 / 2)) (1 / 2) := by
      simpa [mul_assoc] using (Real.hasDerivAt_cosh (1 / 2)).fun_pow 2
    have hc1 : HasDerivAt (fun t : ℝ ↦ 1 / Real.cosh t ^ 2)
        (-2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3) (1 / 2) := by
      have hne : Real.cosh (1 / 2 : ℝ) ≠ 0 := (Real.cosh_pos _).ne'
      have hdiv := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).div hcosh2 (pow_ne_zero 2 hne)
      have hid : (0 * Real.cosh (1 / 2) ^ 2 - 1 * (2 * Real.cosh (1 / 2) * Real.sinh (1 / 2))) /
          (Real.cosh (1 / 2) ^ 2) ^ 2 =
          -2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3 := by
        field_simp [hne]
        ring
      exact hid ▸ hdiv
    have hcomp := hc1.hasFDerivAt.comp (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) p1.hasFDerivAt
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 / Real.cosh (y 1) ^ 2)
      _ (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) at hcomp
    rw [hcomp.fderiv]
    simp [p1, EuclideanSpace.basisFun_apply]
  rw [Fin.sum_univ_two, h0, h1, zero_add]

/-- **Joint intended-domain non-vacuity witness for LSE-ELM and PIELM on a 2D Poisson problem**:
constructs an explicit `d = 2`, `L = 3` `Real.tanh`-activated ELM ansatz on `(0, 1)²`, interior and
boundary collocation matrices `A` (`N_I = 1`) and `C` (`N_B = 2`), and SVD decomposition `svd`
satisfying ALL optimality, KKT saddle-point, spectral conditioning, dimension-reduction, and
`λ → ∞` PIELM convergence hypotheses simultaneously. -/
theorem exists_lseElm_2d_poisson_witness :
    ∃ (elm : ElmAnsatz 2 3)
      (ptsI : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (ptsB : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (svd : MatrixSvd (collocBoundaryMatrix (fun u x ↦ u x) elm ptsB))
      (f : EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 2)),
      let lapOp : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun u x ↦ Δ u x
      let A := collocInteriorMatrix lapOp elm ptsI
      let C := collocBoundaryMatrix (fun u x ↦ u x) elm ptsB
      let betaStar := svd.solveConstrained A f g
      elm.activation = Real.tanh ∧
        C ≠ 0 ∧
        svd.reducedMatrix A ≠ 0 ∧
        Function.Surjective C.toEuclideanLin ∧
        LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ ∧
        C.toEuclideanLin betaStar = g ∧
        (∀ beta' : EuclideanSpace ℝ (Fin 3),
          C.toEuclideanLin beta' = g →
          ‖A.toEuclideanLin betaStar - f‖ ≤ ‖A.toEuclideanLin beta' - f‖) ∧
        ‖svd.reducedMatrix A‖ / (svd.reducedMatrix A).minPosSingularValue ≤
          ‖Matrix.fromRows C A‖ / (Matrix.fromRows C A).minPosSingularValue ∧
        Tendsto (fun lam : ℝ ↦ pielmSol lam A C f g) atTop (𝓝 betaStar) := by
  let elm := witnessElm2D
  let ptsI : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]]
  let ptsB : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]]
  let lapOp : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u x ↦ Δ u x
  let A := collocInteriorMatrix lapOp elm ptsI
  let C := collocBoundaryMatrix (fun u x ↦ u x) elm ptsB
  obtain ⟨svd⟩ := exists_matrixSvd C
  let betaTrue : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 1 / 2]
  let f : EuclideanSpace ℝ (Fin 1) := A.toEuclideanLin betaTrue
  let g : EuclideanSpace ℝ (Fin 2) := C.toEuclideanLin betaTrue
  have hC_entries :
      C 0 0 = Real.tanh 1 ∧ C 0 1 = 0 ∧ C 0 2 = 0 ∧
      C 1 0 = Real.tanh 1 ∧ C 1 1 = Real.tanh 1 ∧ C 1 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [C, elm, witnessElm2D, ptsB, collocBoundaryMatrix_apply, ElmAnsatz.basisFn_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hC_ne : C ≠ 0 := by
    intro h0
    have h00 : C 0 0 = 0 := congrFun (congrFun h0 0) 0
    rw [hC_entries.1] at h00
    exact tanh_one_ne_zero h00
  have hC_surj : Function.Surjective C.toEuclideanLin := by
    intro y
    refine ⟨WithLp.toLp 2 ![y 0 / Real.tanh 1, (y 1 - y 0) / Real.tanh 1, 0], ?_⟩
    ext k
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    induction k using Fin.cases with
    | zero =>
      rw [hC_entries.1, hC_entries.2.1, hC_entries.2.2.1]
      simp [mul_div_cancel₀ _ tanh_one_ne_zero]
    | succ k =>
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      change C 1 0 * (y 0 / Real.tanh 1) + C 1 1 * ((y 1 - y 0) / Real.tanh 1) + C 1 2 * 0 = y 1
      rw [hC_entries.2.2.2.1, hC_entries.2.2.2.2.1, hC_entries.2.2.2.2.2]
      field_simp [tanh_one_ne_zero]
      ring
  have hA00 : A 0 0 = 0 := by
    have hconst : elm.basisFn 0 = fun _ ↦ Real.tanh 1 := by
      ext x
      simp [elm, witnessElm2D, ElmAnsatz.basisFn_apply]
    simp only [A, collocInteriorMatrix_apply, lapOp, hconst]
    have hharm : HarmonicOnNhd
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.tanh 1) Set.univ :=
      harmonicOnNhd_const (Real.tanh 1)
    exact (hharm (ptsI 0) (Set.mem_univ _)).2.eq_of_nhds
  have hA02 : A 0 2 = -2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3 := by
    have hfn : elm.basisFn 2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.tanh (x 1) := by
      ext x
      simp [elm, witnessElm2D, ElmAnsatz.basisFn_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
    simp only [A, collocInteriorMatrix_apply, lapOp, hfn]
    exact laplacian_tanh_coord1_at_half
  have hA02_ne : A 0 2 ≠ 0 := by
    rw [hA02]
    exact div_ne_zero (mul_ne_zero (by norm_num) sinh_half_pos.ne')
      (pow_ne_zero 3 (Real.cosh_pos _).ne')
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]
    intro beta hbeta
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hbeta
    have hc0 : (C.toEuclideanLin beta) 0 = 0 := congrArg (fun v ↦ v 0) hbeta.2
    have hc1 : (C.toEuclideanLin beta) 1 = 0 := congrArg (fun v ↦ v 1) hbeta.2
    have ha0 : (A.toEuclideanLin beta) 0 = 0 := congrArg (fun v ↦ v 0) hbeta.1
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hC_entries.1, hC_entries.2.1, hC_entries.2.2.1,
      hC_entries.2.2.2.1, hC_entries.2.2.2.2.1, hC_entries.2.2.2.2.2, hA00] at hc0 hc1 ha0
    have hb0 : beta 0 = 0 :=
      (mul_eq_zero.mp (by simpa using hc0)).resolve_left tanh_one_ne_zero
    have hb1 : beta 1 = 0 :=
      (mul_eq_zero.mp (by simpa [hb0] using hc1)).resolve_left tanh_one_ne_zero
    have hb2 : beta 2 = 0 :=
      (mul_eq_zero.mp (by simpa [hb0, hb1] using ha0)).resolve_left hA02_ne
    ext j
    fin_cases j <;> simp [hb0, hb1, hb2]
  have hredA_ne : svd.reducedMatrix A ≠ 0 := by
    intro h0
    have hmul0 : A * C.nullSpaceProj = 0 := by
      have hAC : A * C.nullSpaceProj = svd.reducedMatrix A * svd.vNullᵀ := by
        rw [svd.nullSpaceProj_eq, ← Matrix.mul_assoc, MatrixSvd.reducedMatrix_def]
      rw [hAC, h0, Matrix.zero_mul]
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    have hCe2 : C.toEuclideanLin e2 = 0 := by
      ext k
      fin_cases k <;>
        simp [e2, Matrix.toLpLin_apply, hC_entries.2.2.1, hC_entries.2.2.2.2.2]
    have hPe2 : C.nullSpaceProj.toEuclideanLin e2 = e2 := by
      rw [Matrix.nullSpaceProj_def]
      ext k
      simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
      have hCe2' : C *ᵥ e2.ofLp = 0 := congrArg WithLp.ofLp hCe2
      simp [hCe2']
    have hACe2 : ((A * C.nullSpaceProj).toEuclideanLin e2) 0 = A 0 2 := by
      rw [mul_toEuclideanLin_eq, hPe2]
      simp [e2, Matrix.toLpLin_apply]
    have hzero0 : ((A * C.nullSpaceProj).toEuclideanLin e2) 0 = 0 := by
      rw [hmul0]
      simp
    exact hA02_ne (hACe2.symm.trans hzero0)
  let betaStar := svd.solveConstrained A f g
  have hmin := svd.solveConstrained_isMin A f (hC_surj g)
  have hcond := svd.cond_reducedMatrix_le A hredA_ne
  have htend := tendsto_pielmSol_atTop_solveConstrained svd A hker hC_surj f g
  exact ⟨elm, ptsI, ptsB, svd, f, g, rfl, hC_ne, hredA_ne, hC_surj, hker, hmin.1, hmin.2,
    hcond, htend⟩

/-- **Joint intended-domain non-vacuity witness for XTFC on `[0, 1]²`**:
constructs a non-degenerate `d = 2`, `L = 3` Coons'-patch XTFC ansatz for the 2D Poisson problem
with non-affine smooth Dirichlet data `g(x, y) = x² + y²`, verifying exact boundary reproduction
on `rectBoundary 0 1 0 1`, interior Laplacian residual minimization, and reduction of the two-term
`pdeRmse` to pure interior RMSE. -/
theorem exists_xtfc_2d_poisson_witness :
    ∃ (inputWeight : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (bias : Fin 3 → ℝ)
      (g f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ptsI : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ptsB : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let xtfc := xtfcRectangleDirichlet 0 1 0 1 inputWeight bias g
      let lapOp : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun u x ↦ Δ u x
      let betaStar := (xtfc.collocMatrix lapOp ptsI).pinv.toEuclideanLin
        (xtfc.collocRhs lapOp f ptsI)
      ContDiff ℝ 2 g ∧
        IsMinOn (fun beta : EuclideanSpace ℝ (Fin 3) ↦
            ∑ i : Fin 2, (Δ (xtfc.eval beta) (ptsI i) - f (ptsI i)) ^ 2)
          Set.univ betaStar ∧
        (∀ p ∈ rectBoundary 0 1 0 1, xtfc.eval betaStar p = g p) ∧
        pdeRmse ptsI ptsB (xtfc.eval betaStar) g =
          NumericalAnalysis.rootMeanSquareError
            ((xtfc.eval betaStar) ∘ ptsI) (g ∘ ptsI) := by
  let inputWeight : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1]
  let bias : Fin 3 → ℝ := ![0, 0, -1 / 2]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 ^ 2 + p 1 ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 4
  let ptsI : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 3], WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 2]]
  let ptsB : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(0 : ℝ), 1 / 2], WithLp.toLp 2 ![(1 : ℝ), 1 / 2]]
  have hg : ContDiff ℝ 2 g := (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  have hpois := xtfcRectangleDirichlet_poisson_isMinOn (zero_lt_one' ℝ) (zero_lt_one' ℝ)
    inputWeight bias hg f ptsI
  have hptsB_mem : ∀ k : Fin 2, ptsB k ∈ rectBoundary 0 1 0 1 := fun k ↦ by
    fin_cases k
    · rw [mem_rectBoundary_iff]
      refine Or.inl ⟨Or.inl rfl, ?_, ?_⟩ <;> (dsimp [ptsB]; norm_num)
    · rw [mem_rectBoundary_iff]
      refine Or.inl ⟨Or.inr rfl, ?_, ?_⟩ <;> (dsimp [ptsB]; norm_num)
  have hrmse := pdeRmse_eq_interior_of_boundary_exact ptsI ptsB
    (fun k ↦ hpois.2 (ptsB k) (hptsB_mem k))
  exact ⟨inputWeight, bias, g, f, ptsI, ptsB, hg, hpois.1, hpois.2, hrmse⟩

end NonVacuityWitnesses

end Papers.arxiv_2503_19185
