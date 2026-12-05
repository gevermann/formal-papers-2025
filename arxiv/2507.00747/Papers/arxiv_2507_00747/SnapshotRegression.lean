module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RectangularConditioning
public import Papers.arxiv_2507_00747.ManifoldLibrary

/-!
# Snapshot Design Matrices, Exact Representation, and SINDy Sparse Regression

Formalization of the snapshot design/target matrices, exact representation of restricted slow
dynamics in the manifold-informed library, and global minimizer existence for the
$\ell_0$-regularized SINDy regressions (Sections 2.1, 3.3, and 3.4) of Delgado-Cano, Kracht,
Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`, 2025-07-01).

## Main declarations

- `monomialLibraryMatrix`, `monomialLibraryMatrix_def`, `monomialLibraryMatrix_apply`,
  `monomialLibraryMatrix_submatrix_cols`, `denseLibraryMatrix`, `denseLibraryMatrixNoBias`,
  `manifoldAgnosticMatrix`, `manifoldAgnosticMatrixNoBias`, `manifoldAwareMatrix`,
  `manifoldAwareMatrixNoBias`, `manifoldInformedMatrix`, `manifoldInformedMatrixNoBias`,
  `manifoldInformedMatrix_eq_submatrix_manifoldAwareMatrix`,
  `manifoldInformedMatrixNoBias_eq_submatrix_manifoldAwareMatrixNoBias`, `snapshotMatrix`.
- `manifoldInformedCoeffs`, `manifoldInformedCoeffsNoBias`,
  `manifoldInformed_exact_representation`, `manifoldInformed_exact_representation_on_manifold`,
  `manifoldInformedNoBias_exact_representation`.
- `exists_fullState_sindyMinimizer`, `exists_manifoldEquation_sindyMinimizer`,
  `exists_manifoldAware_sindyMinimizer`, `exists_manifoldInformed_sindyMinimizer`.

## Source correspondence

Compiled source: `manuscript_arxiv.tex` (`arXiv:2507.00747v1`,
2025-07-01), Sections 2.1 (`\label{data_z}`, `\label{sindy_opt}`), 3.3 (`\label{data_y}`,
`\label{eq:cost_manifold}`, `\label{data_x}`), and 3.4 (`\label{alg}`, `\label{ansatz_x}`).
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open Matrix

/-! ### 1. Snapshot Design and Target Matrices (Sections 2.1, 3.3, 3.4) -/

section SnapshotMatrices

/-- Candidate monomial library matrix $\Theta \in \mathbb{R}^{m \times |S|}$ evaluated at snapshot
points `pts : Fin m → σ → ℝ` over an arbitrary exponent finset `S : Finset (σ →₀ ℕ)`. -/
noncomputable def monomialLibraryMatrix {σ : Type*} {m : ℕ}
    (S : Finset (σ →₀ ℕ)) (pts : Fin m → σ → ℝ) : Matrix (Fin m) S ℝ :=
  Matrix.of fun j α ↦ MvPolynomial.eval (pts j) (MvPolynomial.monomial α.1 1)

/-- Definitional formula for `monomialLibraryMatrix`. -/
theorem monomialLibraryMatrix_def {σ : Type*} {m : ℕ}
    (S : Finset (σ →₀ ℕ)) (pts : Fin m → σ → ℝ) :
    monomialLibraryMatrix S pts =
      Matrix.of fun j α ↦ MvPolynomial.eval (pts j) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Entry evaluation formula for `monomialLibraryMatrix`. -/
@[simp, grind =]
theorem monomialLibraryMatrix_apply {σ : Type*} {m : ℕ}
    (S : Finset (σ →₀ ℕ)) (pts : Fin m → σ → ℝ) (j : Fin m) (α : S) :
    monomialLibraryMatrix S pts j α = MvPolynomial.eval (pts j) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Restricting a monomial library matrix to a subset of exponents `S₁ ⊆ S₂` is a column submatrix
along `Subtype.impEmbedding`. -/
theorem monomialLibraryMatrix_submatrix_cols {σ : Type*} {m : ℕ} {S₁ S₂ : Finset (σ →₀ ℕ)}
    (hS : S₁ ⊆ S₂) (pts : Fin m → σ → ℝ) :
    monomialLibraryMatrix S₁ pts =
      (monomialLibraryMatrix S₂ pts).submatrix id
        (Subtype.impEmbedding (· ∈ S₁) (· ∈ S₂) (fun _ hα ↦ hS hα)) := by
  ext j α
  rfl

section DenseAndSlowFastMatrices

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Dense polynomial snapshot library matrix of total degree at most `d` at snapshots `pts`.
Specializes to $\Theta_z$ (`\label{data_z}`) for latent states `z_pts` and $\Theta_y$
(`\label{data_y}`) for slow states `x_pts` of degree `d_y`. -/
noncomputable def denseLibraryMatrix {m : ℕ} (d : ℕ) (pts : Fin m → σ → ℝ) :
    Matrix (Fin m) (denseMonomialExponents σ d) ℝ :=
  monomialLibraryMatrix (denseMonomialExponents σ d) pts

/-- Definitional formula for `denseLibraryMatrix`. -/
theorem denseLibraryMatrix_def {m : ℕ} (d : ℕ) (pts : Fin m → σ → ℝ) :
    denseLibraryMatrix d pts = monomialLibraryMatrix (denseMonomialExponents σ d) pts :=
  rfl

/-- Entry evaluation formula for `denseLibraryMatrix`. -/
@[simp, grind =]
theorem denseLibraryMatrix_apply {m : ℕ} (d : ℕ) (pts : Fin m → σ → ℝ) (j : Fin m)
    (α : denseMonomialExponents σ d) :
    denseLibraryMatrix d pts j α = MvPolynomial.eval (pts j) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Bias-free dense polynomial snapshot library matrix of degree `1 ≤ α.degree ≤ d`. -/
noncomputable def denseLibraryMatrixNoBias {m : ℕ} (d : ℕ) (pts : Fin m → σ → ℝ) :
    Matrix (Fin m) (denseMonomialExponentsNoBias σ d) ℝ :=
  monomialLibraryMatrix (denseMonomialExponentsNoBias σ d) pts

/-- Definitional formula for `denseLibraryMatrixNoBias`. -/
theorem denseLibraryMatrixNoBias_def {m : ℕ} (d : ℕ) (pts : Fin m → σ → ℝ) :
    denseLibraryMatrixNoBias d pts =
      monomialLibraryMatrix (denseMonomialExponentsNoBias σ d) pts :=
  rfl

/-- Entry evaluation formula for `denseLibraryMatrixNoBias`. -/
@[simp, grind =]
theorem denseLibraryMatrixNoBias_apply {m : ℕ} (d : ℕ) (pts : Fin m → σ → ℝ) (j : Fin m)
    (α : denseMonomialExponentsNoBias σ d) :
    denseLibraryMatrixNoBias d pts j α = MvPolynomial.eval (pts j) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Manifold-agnostic full-state snapshot library matrix $\Theta_z \in \mathbb{R}^{m \times \ell_z}$
evaluated at split latent snapshots `(x_pts j, y_pts j)`. -/
noncomputable def manifoldAgnosticMatrix {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (y_pts : Fin m → τ → ℝ) :
    Matrix (Fin m) (denseMonomialExponents (σ ⊕ τ) d_z) ℝ :=
  denseLibraryMatrix d_z (fun j ↦ Sum.elim (x_pts j) (y_pts j))

/-- Definitional formula for `manifoldAgnosticMatrix`. -/
theorem manifoldAgnosticMatrix_def {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (y_pts : Fin m → τ → ℝ) :
    manifoldAgnosticMatrix d_z x_pts y_pts =
      denseLibraryMatrix d_z (fun j ↦ Sum.elim (x_pts j) (y_pts j)) :=
  rfl

/-- Entry evaluation formula for `manifoldAgnosticMatrix`. -/
@[simp, grind =]
theorem manifoldAgnosticMatrix_apply {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (y_pts : Fin m → τ → ℝ) (j : Fin m)
    (α : denseMonomialExponents (σ ⊕ τ) d_z) :
    manifoldAgnosticMatrix d_z x_pts y_pts j α =
      MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j)) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Bias-free manifold-agnostic full-state snapshot library matrix evaluated at
`(x_pts j, y_pts j)`. -/
noncomputable def manifoldAgnosticMatrixNoBias {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (y_pts : Fin m → τ → ℝ) :
    Matrix (Fin m) (denseMonomialExponentsNoBias (σ ⊕ τ) d_z) ℝ :=
  denseLibraryMatrixNoBias d_z (fun j ↦ Sum.elim (x_pts j) (y_pts j))

/-- Definitional formula for `manifoldAgnosticMatrixNoBias`. -/
theorem manifoldAgnosticMatrixNoBias_def {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (y_pts : Fin m → τ → ℝ) :
    manifoldAgnosticMatrixNoBias d_z x_pts y_pts =
      denseLibraryMatrixNoBias d_z (fun j ↦ Sum.elim (x_pts j) (y_pts j)) :=
  rfl

/-- Entry evaluation formula for `manifoldAgnosticMatrixNoBias`. -/
@[simp, grind =]
theorem manifoldAgnosticMatrixNoBias_apply {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (y_pts : Fin m → τ → ℝ) (j : Fin m)
    (α : denseMonomialExponentsNoBias (σ ⊕ τ) d_z) :
    manifoldAgnosticMatrixNoBias d_z x_pts y_pts j α =
      MvPolynomial.eval (Sum.elim (x_pts j) (y_pts j)) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Manifold-aware slow-variable snapshot library matrix $\Theta_x \in \mathbb{R}^{m \times \ell_x}$
(`\label{data_x}` in Section 3.3) containing all monomials in `x` up to total degree `d_x`. -/
noncomputable def manifoldAwareMatrix {m : ℕ} (d_x : ℕ) (x_pts : Fin m → σ → ℝ) :
    Matrix (Fin m) (denseMonomialExponents σ d_x) ℝ :=
  denseLibraryMatrix d_x x_pts

/-- Definitional formula for `manifoldAwareMatrix`. -/
theorem manifoldAwareMatrix_def {m : ℕ} (d_x : ℕ) (x_pts : Fin m → σ → ℝ) :
    manifoldAwareMatrix d_x x_pts = denseLibraryMatrix d_x x_pts :=
  rfl

/-- Entry evaluation formula for `manifoldAwareMatrix`. -/
@[simp, grind =]
theorem manifoldAwareMatrix_apply {m : ℕ} (d_x : ℕ) (x_pts : Fin m → σ → ℝ) (j : Fin m)
    (α : denseMonomialExponents σ d_x) :
    manifoldAwareMatrix d_x x_pts j α = MvPolynomial.eval (x_pts j) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Bias-free manifold-aware slow-variable snapshot library matrix of degree `1 ≤ α.degree ≤ d_x`.
-/
noncomputable def manifoldAwareMatrixNoBias {m : ℕ} (d_x : ℕ) (x_pts : Fin m → σ → ℝ) :
    Matrix (Fin m) (denseMonomialExponentsNoBias σ d_x) ℝ :=
  denseLibraryMatrixNoBias d_x x_pts

/-- Definitional formula for `manifoldAwareMatrixNoBias`. -/
theorem manifoldAwareMatrixNoBias_def {m : ℕ} (d_x : ℕ) (x_pts : Fin m → σ → ℝ) :
    manifoldAwareMatrixNoBias d_x x_pts = denseLibraryMatrixNoBias d_x x_pts :=
  rfl

/-- Entry evaluation formula for `manifoldAwareMatrixNoBias`. -/
@[simp, grind =]
theorem manifoldAwareMatrixNoBias_apply {m : ℕ} (d_x : ℕ) (x_pts : Fin m → σ → ℝ) (j : Fin m)
    (α : denseMonomialExponentsNoBias σ d_x) :
    manifoldAwareMatrixNoBias d_x x_pts j α =
      MvPolynomial.eval (x_pts j) (MvPolynomial.monomial α.1 1) :=
  rfl

/-- Manifold-informed snapshot library matrix
$\bar{\Theta}_x \in \mathbb{R}^{m \times \bar{\ell}_x}$ (Algorithm 1 line 14 and
`\label{data_x}` in Section 3.4). -/
noncomputable def manifoldInformedMatrix {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (h : τ → MvPolynomial σ ℝ) (d_z : ℕ) (x_pts : Fin m → σ → ℝ) :
    Matrix (Fin m) (manifoldInformedLibrary h d_z) ℝ :=
  monomialLibraryMatrix (manifoldInformedLibrary h d_z) x_pts

/-- Definitional formula for `manifoldInformedMatrix`. -/
theorem manifoldInformedMatrix_def {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (h : τ → MvPolynomial σ ℝ) (d_z : ℕ) (x_pts : Fin m → σ → ℝ) :
    manifoldInformedMatrix h d_z x_pts =
      monomialLibraryMatrix (manifoldInformedLibrary h d_z) x_pts :=
  rfl

/-- Entry evaluation formula for `manifoldInformedMatrix`. -/
@[simp, grind =]
theorem manifoldInformedMatrix_apply {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (h : τ → MvPolynomial σ ℝ) (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (j : Fin m)
    (β : manifoldInformedLibrary h d_z) :
    manifoldInformedMatrix h d_z x_pts j β =
      MvPolynomial.eval (x_pts j) (MvPolynomial.monomial β.1 1) :=
  rfl

/-- `manifoldInformedMatrix h d_z x_pts` is a column submatrix of
`manifoldAwareMatrix (d_z * d_y) x_pts` whenever `1 ≤ d_y` and `∀ r, (h r).totalDegree ≤ d_y`. -/
theorem manifoldInformedMatrix_eq_submatrix_manifoldAwareMatrix {τ : Type*} [Fintype τ]
    [DecidableEq τ] {m d_z d_y : ℕ} {h : τ → MvPolynomial σ ℝ} (hd_y : 1 ≤ d_y)
    (hh : ∀ r, (h r).totalDegree ≤ d_y) (x_pts : Fin m → σ → ℝ) :
    manifoldInformedMatrix h d_z x_pts =
      (manifoldAwareMatrix (d_z * d_y) x_pts).submatrix id
        (Subtype.impEmbedding (· ∈ manifoldInformedLibrary h d_z)
          (· ∈ denseMonomialExponents σ (d_z * d_y))
          (fun _ hβ ↦ manifoldInformedLibrary_subset_dense hd_y hh hβ)) := by
  rw [manifoldInformedMatrix_def, manifoldAwareMatrix_def, denseLibraryMatrix_def]
  exact monomialLibraryMatrix_submatrix_cols
    (manifoldInformedLibrary_subset_dense hd_y hh) x_pts

/-- Bias-free manifold-informed snapshot library matrix evaluated on `x_pts`. -/
noncomputable def manifoldInformedMatrixNoBias {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (h : τ → MvPolynomial σ ℝ) (d_z : ℕ) (x_pts : Fin m → σ → ℝ) :
    Matrix (Fin m) (manifoldInformedLibraryNoBias h d_z) ℝ :=
  monomialLibraryMatrix (manifoldInformedLibraryNoBias h d_z) x_pts

/-- Definitional formula for `manifoldInformedMatrixNoBias`. -/
theorem manifoldInformedMatrixNoBias_def {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (h : τ → MvPolynomial σ ℝ) (d_z : ℕ) (x_pts : Fin m → σ → ℝ) :
    manifoldInformedMatrixNoBias h d_z x_pts =
      monomialLibraryMatrix (manifoldInformedLibraryNoBias h d_z) x_pts :=
  rfl

/-- Entry evaluation formula for `manifoldInformedMatrixNoBias`. -/
@[simp, grind =]
theorem manifoldInformedMatrixNoBias_apply {τ : Type*} [Fintype τ] [DecidableEq τ] {m : ℕ}
    (h : τ → MvPolynomial σ ℝ) (d_z : ℕ) (x_pts : Fin m → σ → ℝ) (j : Fin m)
    (β : manifoldInformedLibraryNoBias h d_z) :
    manifoldInformedMatrixNoBias h d_z x_pts j β =
      MvPolynomial.eval (x_pts j) (MvPolynomial.monomial β.1 1) :=
  rfl

/-- `manifoldInformedMatrixNoBias h d_z x_pts` is a column submatrix of
`manifoldAwareMatrixNoBias (d_z * d_y) x_pts` when `1 ≤ d_y`, `∀ r, (h r).totalDegree ≤ d_y`, and
`∀ r, (h r).coeff 0 = 0`. -/
theorem manifoldInformedMatrixNoBias_eq_submatrix_manifoldAwareMatrixNoBias {τ : Type*}
    [Fintype τ] [DecidableEq τ] {m d_z d_y : ℕ} {h : τ → MvPolynomial σ ℝ} (hd_y : 1 ≤ d_y)
    (hh : ∀ r, (h r).totalDegree ≤ d_y) (hh0 : ∀ r, (h r).coeff 0 = 0)
    (x_pts : Fin m → σ → ℝ) :
    manifoldInformedMatrixNoBias h d_z x_pts =
      (manifoldAwareMatrixNoBias (d_z * d_y) x_pts).submatrix id
        (Subtype.impEmbedding (· ∈ manifoldInformedLibraryNoBias h d_z)
          (· ∈ denseMonomialExponentsNoBias σ (d_z * d_y))
          (fun _ hβ ↦ manifoldInformedLibraryNoBias_subset_dense hd_y hh hh0 hβ)) := by
  rw [manifoldInformedMatrixNoBias_def, manifoldAwareMatrixNoBias_def, denseLibraryMatrixNoBias_def]
  exact monomialLibraryMatrix_submatrix_cols
    (manifoldInformedLibraryNoBias_subset_dense hd_y hh hh0) x_pts

end DenseAndSlowFastMatrices

/-- Snapshot data matrix `[pts_1 ... pts_m]ᵀ ∈ ℝ^{m × k}`, representing $\dot{Z}$
(`\label{data_z}`), $Y$ (`\label{data_y}`), and $\dot{X}$ (`\label{data_x}`). -/
def snapshotMatrix {m k : ℕ} (pts : Fin m → Fin k → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of pts

/-- Definitional formula for `snapshotMatrix`. -/
theorem snapshotMatrix_def {m k : ℕ} (pts : Fin m → Fin k → ℝ) :
    snapshotMatrix pts = Matrix.of pts :=
  rfl

/-- Entry formula for `snapshotMatrix`. -/
@[simp, grind =]
theorem snapshotMatrix_apply {m k : ℕ} (pts : Fin m → Fin k → ℝ) (j : Fin m) (i : Fin k) :
    snapshotMatrix pts j i = pts j i :=
  rfl

end SnapshotMatrices

/-! ### 2. Exact Representation of Slow Dynamics in the Manifold-Informed Library -/

section ExactRepresentation

open MvPolynomial

variable {σ τ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Coefficient matrix $\bar{\Xi}_x$ obtained by reading off the monomial coefficients of
`substSlowFast h (f i)` on `manifoldInformedLibrary h d_z`. -/
noncomputable def manifoldInformedCoeffs (h : τ → MvPolynomial σ ℝ) (d_z : ℕ)
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) : Matrix (manifoldInformedLibrary h d_z) ι ℝ :=
  Matrix.of fun β i ↦ (substSlowFast h (f i)).coeff β.1

/-- Definitional formula for `manifoldInformedCoeffs`. -/
theorem manifoldInformedCoeffs_def (h : τ → MvPolynomial σ ℝ) (d_z : ℕ)
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) :
    manifoldInformedCoeffs h d_z f = Matrix.of fun β i ↦ (substSlowFast h (f i)).coeff β.1 :=
  rfl

/-- Entry formula for `manifoldInformedCoeffs`. -/
@[simp, grind =]
theorem manifoldInformedCoeffs_apply (h : τ → MvPolynomial σ ℝ) (d_z : ℕ)
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) (β : manifoldInformedLibrary h d_z) (i : ι) :
    manifoldInformedCoeffs h d_z f β i = (substSlowFast h (f i)).coeff β.1 :=
  rfl

/-- **Exact representation in the manifold-informed library (Section 3.4)**: every vector field
`f : ι → MvPolynomial (σ ⊕ τ) ℝ` with components of degree at most `d_z` maps under slow-manifold
substitution `y = h(x)` into `restrictSupport ℝ (manifoldInformedLibrary h d_z)`, and on any slow
snapshots `x_pts : Fin m → σ → ℝ`, its evaluation matrix equals
`manifoldInformedMatrix h d_z x_pts * manifoldInformedCoeffs h d_z f`. -/
theorem manifoldInformed_exact_representation (h : τ → MvPolynomial σ ℝ) {d_z : ℕ}
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) (hf : ∀ i, (f i).totalDegree ≤ d_z) :
    (∀ i, substSlowFast h (f i) ∈
      restrictSupport ℝ (manifoldInformedLibrary h d_z : Set (σ →₀ ℕ))) ∧
    (∀ {m : ℕ} (x_pts : Fin m → σ → ℝ),
      Matrix.of (fun j i ↦ eval (x_pts j) (substSlowFast h (f i))) =
        manifoldInformedMatrix h d_z x_pts * manifoldInformedCoeffs h d_z f) := by
  have hmem : ∀ i, f i ∈ restrictTotalDegree (σ ⊕ τ) ℝ d_z :=
    fun i ↦ (mem_restrictTotalDegree (σ ⊕ τ) d_z (f i)).2 (hf i)
  refine ⟨fun i ↦ substSlowFast_mem_restrictSupport h (hmem i), fun x_pts ↦ ?_⟩
  ext j i
  simp only [Matrix.of_apply, Matrix.mul_apply, manifoldInformedMatrix_apply,
    manifoldInformedCoeffs_apply]
  rw [eval_substSlowFast_eq_sum h (hmem i) (x_pts j)]
  exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _

/-- Corollary of `manifoldInformed_exact_representation` directly evaluating `f` on slow-manifold
snapshots `(x_pts j, h(x_pts j))`. -/
theorem manifoldInformed_exact_representation_on_manifold (h : τ → MvPolynomial σ ℝ) {d_z : ℕ}
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) (hf : ∀ i, (f i).totalDegree ≤ d_z)
    {m : ℕ} (x_pts : Fin m → σ → ℝ) :
    Matrix.of (fun j i ↦ eval (Sum.elim (x_pts j) (fun r ↦ eval (x_pts j) (h r))) (f i)) =
      manifoldInformedMatrix h d_z x_pts * manifoldInformedCoeffs h d_z f := by
  simp_rw [← eval_substSlowFast]
  exact (manifoldInformed_exact_representation h f hf).2 x_pts

/-- Bias-free coefficient matrix obtained by reading off the monomial coefficients of
`substSlowFast h (f i)` on `manifoldInformedLibraryNoBias h d_z`. -/
noncomputable def manifoldInformedCoeffsNoBias (h : τ → MvPolynomial σ ℝ) (d_z : ℕ)
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) : Matrix (manifoldInformedLibraryNoBias h d_z) ι ℝ :=
  Matrix.of fun β i ↦ (substSlowFast h (f i)).coeff β.1

/-- Definitional formula for `manifoldInformedCoeffsNoBias`. -/
theorem manifoldInformedCoeffsNoBias_def (h : τ → MvPolynomial σ ℝ) (d_z : ℕ)
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) :
    manifoldInformedCoeffsNoBias h d_z f = Matrix.of fun β i ↦ (substSlowFast h (f i)).coeff β.1 :=
  rfl

/-- Entry formula for `manifoldInformedCoeffsNoBias`. -/
@[simp, grind =]
theorem manifoldInformedCoeffsNoBias_apply (h : τ → MvPolynomial σ ℝ) (d_z : ℕ)
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) (β : manifoldInformedLibraryNoBias h d_z) (i : ι) :
    manifoldInformedCoeffsNoBias h d_z f β i = (substSlowFast h (f i)).coeff β.1 :=
  rfl

/-- **Bias-free exact representation**: if every component `f i` has degree at most `d_z` and zero
constant term `(f i).coeff 0 = 0`, then `substSlowFast h (f i)` lies in
`restrictSupport ℝ (manifoldInformedLibraryNoBias h d_z)` and the snapshot evaluation matrix equals
`manifoldInformedMatrixNoBias h d_z x_pts * manifoldInformedCoeffsNoBias h d_z f`. -/
theorem manifoldInformedNoBias_exact_representation (h : τ → MvPolynomial σ ℝ) {d_z : ℕ}
    (f : ι → MvPolynomial (σ ⊕ τ) ℝ) (hf : ∀ i, (f i).totalDegree ≤ d_z)
    (hf0 : ∀ i, (f i).coeff 0 = 0) :
    (∀ i, substSlowFast h (f i) ∈
      restrictSupport ℝ (manifoldInformedLibraryNoBias h d_z : Set (σ →₀ ℕ))) ∧
    (∀ {m : ℕ} (x_pts : Fin m → σ → ℝ),
      Matrix.of (fun j i ↦ eval (x_pts j) (substSlowFast h (f i))) =
        manifoldInformedMatrixNoBias h d_z x_pts *
          manifoldInformedCoeffsNoBias h d_z f) := by
  have hmem : ∀ i, f i ∈ restrictTotalDegree (σ ⊕ τ) ℝ d_z :=
    fun i ↦ (mem_restrictTotalDegree (σ ⊕ τ) d_z (f i)).2 (hf i)
  refine ⟨fun i ↦ substSlowFast_mem_restrictSupport_noBias h (hmem i) (hf0 i), fun x_pts ↦ ?_⟩
  ext j i
  simp only [Matrix.of_apply, Matrix.mul_apply, manifoldInformedMatrixNoBias_apply,
    manifoldInformedCoeffsNoBias_apply]
  rw [eval_substSlowFast_eq_sum_noBias h (hmem i) (hf0 i) (x_pts j)]
  exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _

end ExactRepresentation

/-! ### 3. SINDy Sparse Regression Global Minimizer Existence -/

section SINDyOptimization

/-- Global minimizer existence for the full-state SINDy regression (`\label{sindy_opt}`). -/
theorem exists_fullState_sindyMinimizer {n_z m d_z : ℕ} (z_pts zdot_pts : Fin m → Fin n_z → ℝ)
    {lam_z : ℝ} (hlam : 0 ≤ lam_z) :
    ∃ Ξ_z : Matrix (denseMonomialExponents (Fin n_z) d_z) (Fin n_z) ℝ,
      ∀ Ξ' : Matrix (denseMonomialExponents (Fin n_z) d_z) (Fin n_z) ℝ,
        l0FrobeniusObjective (denseLibraryMatrix d_z z_pts) (snapshotMatrix zdot_pts) lam_z Ξ_z ≤
          l0FrobeniusObjective (denseLibraryMatrix d_z z_pts) (snapshotMatrix zdot_pts) lam_z Ξ' :=
  exists_isMin_l0FrobeniusObjective (denseLibraryMatrix d_z z_pts) (snapshotMatrix zdot_pts) hlam

/-- Global minimizer existence for the slow-manifold equation SINDy regression
(`\label{eq:cost_manifold}`). -/
theorem exists_manifoldEquation_sindyMinimizer {n_x n_y m d_y : ℕ}
    (x_pts : Fin m → Fin n_x → ℝ) (y_pts : Fin m → Fin n_y → ℝ) {lam_y : ℝ} (hlam : 0 ≤ lam_y) :
    ∃ Ξ_y : Matrix (denseMonomialExponents (Fin n_x) d_y) (Fin n_y) ℝ,
      ∀ Ξ' : Matrix (denseMonomialExponents (Fin n_x) d_y) (Fin n_y) ℝ,
        l0FrobeniusObjective (denseLibraryMatrix d_y x_pts) (snapshotMatrix y_pts) lam_y Ξ_y ≤
          l0FrobeniusObjective (denseLibraryMatrix d_y x_pts) (snapshotMatrix y_pts) lam_y Ξ' :=
  exists_isMin_l0FrobeniusObjective (denseLibraryMatrix d_y x_pts) (snapshotMatrix y_pts) hlam

/-- Global minimizer existence for the manifold-aware slow-dynamics SINDy regression
(Section 3.3). -/
theorem exists_manifoldAware_sindyMinimizer {n_x m d_x : ℕ}
    (x_pts xdot_pts : Fin m → Fin n_x → ℝ) {lam_x : ℝ} (hlam : 0 ≤ lam_x) :
    ∃ Ξ_x : Matrix (denseMonomialExponents (Fin n_x) d_x) (Fin n_x) ℝ,
      ∀ Ξ' : Matrix (denseMonomialExponents (Fin n_x) d_x) (Fin n_x) ℝ,
        l0FrobeniusObjective (manifoldAwareMatrix d_x x_pts) (snapshotMatrix xdot_pts) lam_x Ξ_x ≤
          l0FrobeniusObjective (manifoldAwareMatrix d_x x_pts) (snapshotMatrix xdot_pts) lam_x
            Ξ' :=
  exists_isMin_l0FrobeniusObjective (manifoldAwareMatrix d_x x_pts) (snapshotMatrix xdot_pts) hlam

/-- Global minimizer existence for the manifold-informed slow-dynamics SINDy regression
(`\label{ansatz_x}` in Section 3.4). -/
theorem exists_manifoldInformed_sindyMinimizer {n_x n_y m d_z : ℕ}
    (h : Fin n_y → MvPolynomial (Fin n_x) ℝ) (x_pts xdot_pts : Fin m → Fin n_x → ℝ)
    {lam_x : ℝ} (hlam : 0 ≤ lam_x) :
    ∃ Ξ_x : Matrix (manifoldInformedLibrary h d_z) (Fin n_x) ℝ,
      ∀ Ξ' : Matrix (manifoldInformedLibrary h d_z) (Fin n_x) ℝ,
        l0FrobeniusObjective (manifoldInformedMatrix h d_z x_pts) (snapshotMatrix xdot_pts) lam_x
            Ξ_x ≤
          l0FrobeniusObjective (manifoldInformedMatrix h d_z x_pts) (snapshotMatrix xdot_pts) lam_x
            Ξ' :=
  exists_isMin_l0FrobeniusObjective (manifoldInformedMatrix h d_z x_pts) (snapshotMatrix xdot_pts)
    hlam

end SINDyOptimization

end Papers.arxiv_2507_00747
