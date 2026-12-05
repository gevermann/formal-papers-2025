module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.RationalImageDim
public import Papers.arxiv_2504_03466.CovarianceSupport
public import Papers.arxiv_2504_03466.ModelDimension

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algebraic Dimension, Jacobian Matroids, and Generic Identifiability (`arXiv:2504.03466`)

This module formalizes the algebraic-statistical identifiability framework and main generic
identifiability theorems of Bixuan Liu, *"Identifiability of VAR(1) model in a stationary
setting"* (`arXiv:2504.03466`, Sections 2.2–2.3, Section 5.1, Section 5.2 corollaries, and
Appendix A):

1. **Symmetric covariance coordinates and rational parametrization bridge**:
   `sym2CovOf`, `matrixOfSym2Cov`, `sigmaSym2NumPoly`, exact image equality
   `image_sym2CovOf_var1Model_eq_ratEval_image`, and Jacobian transpose compatibility
   `transpose_jacobianMatrix_eq_ratJacobiMatrixAt`.
2. **Algebraic model dimension and Jacobian matroid** (Section 2.1, Section 2.3 & Appendix A):
   `covZariskiClosure`, `covAlgDim`, `jacobianMatroid`, `modelDim`, irreducibility and Sullivant's
   rational-map dimension equality `covAlgDim_var1Model_eq_modelDim`, generic point specialization
   (`exists_interactionSpace_colMatroid_eq_and_rank_eq`,
   `measure_paramSpaceOpen_colMatroid_ne_or_rank_ne_eq_zero`), general dimension bounds
   `card_le_modelDim_and_le_min`, and exact dimension formula without multi-edges
   (`modelDim_eq_min_of_noMultiEdges`, `covAlgDim_var1Model_eq_min_of_noMultiEdges`).
3. **Global and generic identifiability criteria** (Sections 2.2–2.3):
   `GloballyIdentifiable`, `GenIdentifiableMin`, `GenIdentifiableMax`, unequal-dimension
   identifiability (`covAlgDim_inter_lt_max_of_ne`, `genIdentifiableMax_of_covAlgDim_inj`),
   Hollering–Sullivant Jacobian-matroid criteria
   (`covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff`,
   `genIdentifiable_of_eq_dim_of_jacobianMatroid_sdiff`), and the Section 2.3 `4 × 4` linear
   matroid example (`exampleLinearMatroidMatrix`).
4. **Maximal-class identifiability theorems** (Sections 5.1–5.2):
   null-column and two-column independence characterizations in `jacobianMatroid G`
   (`jacobianMatroid_indep_singleton_iff_sameMaximalClass`,
   `exists_pair_jacobianMatroid_indep_not_indep`), same-dimension maximal-class identifiability
   (`genIdentifiable_of_eq_dim_of_maximalClasses_ne`), dimension-free incomparable maximal-class
   identifiability (`genIdentifiable_of_incomparable_sameMaximalClass`), and edge-count
   identifiability without multi-edges (`genIdentifiableMax_of_noMultiEdges_edgeCount_inj`).

## Main declarations

- `Papers.arxiv_2504_03466.sym2CovOf`, `Papers.arxiv_2504_03466.matrixOfSym2Cov`,
  `Papers.arxiv_2504_03466.sigmaSym2NumPoly`,
  `Papers.arxiv_2504_03466.image_sym2CovOf_var1Model_eq_ratEval_image`,
  `Papers.arxiv_2504_03466.transpose_jacobianMatrix_eq_ratJacobiMatrixAt`
- `Papers.arxiv_2504_03466.covZariskiClosure`, `Papers.arxiv_2504_03466.covAlgDim`,
  `Papers.arxiv_2504_03466.jacobianMatroid`, `Papers.arxiv_2504_03466.modelDim`,
  `Papers.arxiv_2504_03466.isIrreducible_covZariskiClosure_var1Model`,
  `Papers.arxiv_2504_03466.covAlgDim_var1Model_eq_modelDim`,
  `Papers.arxiv_2504_03466.exists_interactionSpace_colMatroid_eq_and_rank_eq`,
  `Papers.arxiv_2504_03466.measure_paramSpaceOpen_colMatroid_ne_or_rank_ne_eq_zero`,
  `Papers.arxiv_2504_03466.card_le_modelDim_and_le_min`,
  `Papers.arxiv_2504_03466.modelDim_eq_min_of_noMultiEdges`,
  `Papers.arxiv_2504_03466.covAlgDim_var1Model_eq_min_of_noMultiEdges`
- `Papers.arxiv_2504_03466.GloballyIdentifiable`,
  `Papers.arxiv_2504_03466.GenIdentifiableMin`,
  `Papers.arxiv_2504_03466.GenIdentifiableMax`,
  `Papers.arxiv_2504_03466.covAlgDim_inter_lt_max_of_ne`,
  `Papers.arxiv_2504_03466.genIdentifiableMax_of_covAlgDim_inj`,
  `Papers.arxiv_2504_03466.covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff`,
  `Papers.arxiv_2504_03466.genIdentifiable_of_eq_dim_of_jacobianMatroid_sdiff`
- `Papers.arxiv_2504_03466.jacobianMatroid_indep_singleton_iff_sameMaximalClass`,
  `Papers.arxiv_2504_03466.exists_pair_jacobianMatroid_indep_not_indep`,
  `Papers.arxiv_2504_03466.genIdentifiable_of_eq_dim_of_maximalClasses_ne`,
  `Papers.arxiv_2504_03466.genIdentifiable_of_incomparable_sameMaximalClass`,
  `Papers.arxiv_2504_03466.covAlgDim_inter_var1Model_lt_max_of_noMultiEdges_min_ne`,
  `Papers.arxiv_2504_03466.genIdentifiableMax_of_noMultiEdges_edgeCount_inj`

## Source correspondence

- `main.tex` (`arXiv:2504.03466`):
  - `\label{def:glb_iden}`: `GloballyIdentifiable`.
  - `\label{def:gene_iden_min}`: `GenIdentifiableMin`.
  - `\label{def:gene_iden_max}`: `GenIdentifiableMax`, `GenIdentifiableMin.genIdentifiableMax`,
    `genIdentifiableMin_iff_genIdentifiableMax_of_eq_dim`.
  - `\label{prop:gene_iden_diff}`: `covAlgDim_inter_lt_max_of_ne`,
    `genIdentifiableMax_of_covAlgDim_inj`.
  - Section 2.3 Definitions, and Section 2.3 Example:
    `jacobianMatroid`, `exampleLinearMatroidMatrix`, `indep_exampleLinearMatroidMatrix`.
  - `\label{prop:gene_iden_J_dim}`:
    `topologicalKrullDim_inter_covZariskiClosure_lt_of_jacobianMatroid_sdiff`,
    `covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff`.
  - `\label{prop:gene_iden_J_same_dim}`:
    `genIdentifiable_of_eq_dim_of_jacobianMatroid_sdiff`.
  - `\label{thm:iden_maxc_dim}`: `exists_pair_jacobianMatroid_indep_not_indep`,
    `genIdentifiable_of_eq_dim_of_maximalClasses_ne`.
  - `\label{thm:iden_maxc}`: `genIdentifiable_of_incomparable_sameMaximalClass`.
  - `\label{thm:rank_no_multi_edges}` & Section 5.2 edge-count corollary:
    `modelDim_eq_min_of_noMultiEdges`, `covAlgDim_var1Model_eq_min_of_noMultiEdges`,
    `covAlgDim_inter_var1Model_lt_max_of_noMultiEdges_min_ne`,
    `genIdentifiableMax_of_noMultiEdges_edgeCount_inj`.
  - Appendix A: `covZariskiClosure`, `covAlgDim`, `modelDim`,
    `isIrreducible_covZariskiClosure_var1Model`, `covAlgDim_var1Model_eq_modelDim`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory MvPolynomial Set
open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2504_03466

/-! ### 1. Symmetric Covariance Coordinates and Rational Parametrization Bridge -/

section Sym2CovCoords

variable {V : Type*}

/-- Extract symmetric unordered-pair coordinates `Sym2 V → ℝ` from a matrix `S : Matrix V V ℝ` via
symmetrized entries `(S i j + S j i) / 2` (which equals `S i j` whenever `S.IsSymm`). -/
noncomputable def sym2CovOf (S : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ (S i j + S j i) / 2, fun i j ↦ by ring⟩

/-- Definitional unfolding of `sym2CovOf`. -/
theorem sym2CovOf_def (S : Matrix V V ℝ) :
    sym2CovOf S = Sym2.lift ⟨fun i j ↦ (S i j + S j i) / 2, fun i j ↦ by ring⟩ := rfl

@[simp, grind =]
theorem sym2CovOf_mk (S : Matrix V V ℝ) (i j : V) :
    sym2CovOf S s(i, j) = (S i j + S j i) / 2 :=
  Sym2.lift_mk ⟨fun a b ↦ (S a b + S b a) / 2, fun a b ↦ by ring⟩ i j

/-- On symmetric matrices, `sym2CovOf S s(i, j) = S i j`. -/
theorem sym2CovOf_mk_of_isSymm {S : Matrix V V ℝ} (hS : S.IsSymm) (i j : V) :
    sym2CovOf S s(i, j) = S i j := by
  rw [sym2CovOf_mk, hS.apply j i]; ring

/-- Rebuild a symmetric `V × V` matrix from its `Sym2 V → ℝ` coordinates. -/
def matrixOfSym2Cov (y : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ y s(i, j)

/-- Definitional unfolding of `matrixOfSym2Cov`. -/
theorem matrixOfSym2Cov_def (y : Sym2 V → ℝ) :
    matrixOfSym2Cov y = Matrix.of fun i j ↦ y s(i, j) := rfl

@[simp, grind =]
theorem matrixOfSym2Cov_apply (y : Sym2 V → ℝ) (i j : V) :
    matrixOfSym2Cov y i j = y s(i, j) := rfl

/-- Every matrix rebuilt by `matrixOfSym2Cov` is symmetric. -/
theorem matrixOfSym2Cov_isSymm (y : Sym2 V → ℝ) : (matrixOfSym2Cov y).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [Sym2.eq_swap]

@[simp]
theorem sym2CovOf_matrixOfSym2Cov (y : Sym2 V → ℝ) :
    sym2CovOf (matrixOfSym2Cov y) = y :=
  funext (Sym2.ind fun i j ↦ by simp [Sym2.eq_swap])

/-- On symmetric matrices, `matrixOfSym2Cov` is a left inverse to `sym2CovOf`. -/
theorem matrixOfSym2Cov_sym2CovOf {S : Matrix V V ℝ} (hS : S.IsSymm) :
    matrixOfSym2Cov (sym2CovOf S) = S :=
  Matrix.ext fun i j ↦ sym2CovOf_mk_of_isSymm hS i j

/-- `sym2CovOf` is injective on the set of symmetric `V × V` real matrices. -/
theorem sym2CovOf_injOn_isSymm : Set.InjOn (sym2CovOf (V := V)) {S : Matrix V V ℝ | S.IsSymm} := by
  intro S₁ h₁ S₂ h₂ heq
  rw [← matrixOfSym2Cov_sym2CovOf h₁, ← matrixOfSym2Cov_sym2CovOf h₂, heq]

end Sym2CovCoords

section RationalBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

@[grind =]
theorem sym2CovOf_sigmaOf (Λ : Matrix V V ℝ) (ω : ℝ) (i j : V) :
    sym2CovOf (sigmaOf Λ ω) s(i, j) = sigmaOf Λ ω i j :=
  sym2CovOf_mk_of_isSymm (sigmaOf_isSymm_always Λ ω) i j

/-- Every covariance matrix belonging to `var1Model G` is symmetric. -/
theorem isSymm_of_mem_var1Model {G : Digraph V} {S : Matrix V V ℝ} (hS : S ∈ var1Model G) :
    S.IsSymm := by
  rcases hS with ⟨Λ, _, ω, _, rfl⟩
  exact sigmaOf_isSymm_always Λ ω

/-- Because all matrices in `var1Model` are symmetric, `sym2CovOf` preserves model intersections. -/
theorem image_sym2CovOf_inter_var1Model (G₁ G₂ : Digraph V) :
    sym2CovOf '' (var1Model G₁ ∩ var1Model G₂) =
      sym2CovOf '' var1Model G₁ ∩ sym2CovOf '' var1Model G₂ := by
  refine Subset.antisymm (Set.image_inter_subset _ _ _) ?_
  rintro y ⟨⟨S₁, h₁, rfl⟩, ⟨S₂, h₂, heq⟩⟩
  have hS : S₂ = S₁ :=
    sym2CovOf_injOn_isSymm (isSymm_of_mem_var1Model h₂) (isSymm_of_mem_var1Model h₁) heq
  exact ⟨S₁, ⟨h₁, hS ▸ h₂⟩, rfl⟩

/-- Numerator polynomials of the stationary covariance parametrization indexed by unordered pairs
`c : Sym2 V`. -/
noncomputable def sigmaSym2NumPoly (G : Digraph V) :
    Sym2 V → MvPolynomial (ParamIdx G) ℝ :=
  Sym2.lift ⟨sigmaNumPoly G, sigmaNumPoly_symm G⟩

/-- Definitional unfolding of `sigmaSym2NumPoly`. -/
theorem sigmaSym2NumPoly_def (G : Digraph V) :
    sigmaSym2NumPoly G = Sym2.lift ⟨sigmaNumPoly G, sigmaNumPoly_symm G⟩ := rfl

@[simp, grind =]
theorem sigmaSym2NumPoly_mk (G : Digraph V) (i j : V) :
    sigmaSym2NumPoly G s(i, j) = sigmaNumPoly G i j :=
  Sym2.lift_mk ⟨sigmaNumPoly G, sigmaNumPoly_symm G⟩ i j

/-- On `paramSpaceOpen G`, the denominator polynomial `sigmaDenomPoly G` never vanishes. -/
theorem paramSpaceOpen_subset_sigmaDenomPoly_ne_zero (G : Digraph V) :
    paramSpaceOpen G ⊆ {θ : ParamIdx G → ℝ | MvPolynomial.aeval θ (sigmaDenomPoly G) ≠ 0} := by
  intro θ hθ
  change MvPolynomial.aeval θ (sigmaDenomPoly G) ≠ 0
  rw [MvPolynomial.aeval_eq_eval, eval_sigmaDenomPoly_general]
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hθ.1
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

omit [DecidableEq V] in
/-- The vanishing ideal of the nonempty Euclidean-open parameter space `paramSpaceOpen G` is `⊥`. -/
theorem vanishingIdeal_paramSpaceOpen (G : Digraph V) :
    MvPolynomial.vanishingIdeal ℝ (paramSpaceOpen G) = ⊥ :=
  MvPolynomial.vanishingIdeal_eq_bot_of_nonempty_interior
    (by rw [(isOpen_paramSpaceOpen G).interior_eq]; exact ⟨_, zero_one_mem_paramSpaceOpen G⟩)

/-- Exact identification of the symmetric-coordinate stationary `VAR(1)` model `var1Model G` with
the rational-map image `ratEval (sigmaSym2NumPoly G) (sigmaDenomPoly G) '' paramSpaceOpen G`. -/
theorem image_sym2CovOf_var1Model_eq_ratEval_image (G : Digraph V) :
    sym2CovOf '' var1Model G =
      AlgebraicGeometry.ratEval (sigmaSym2NumPoly G) (sigmaDenomPoly G) '' paramSpaceOpen G := by
  ext y; constructor
  · rintro ⟨S, ⟨Λ, ⟨hρ, hsupp⟩, ω, hω, rfl⟩, rfl⟩
    let θ := paramVecOf G Λ ω
    have hcomp : θ ∘ Sum.inl = edgeVecOfMatrix G Λ := by ext e; rfl
    have hθ : θ ∈ paramSpaceOpen G := by
      rw [mem_paramSpaceOpen_iff, hcomp, matrixOfEdgeVec_edgeVecOfMatrix G hsupp]
      exact ⟨hρ, hω⟩
    refine ⟨θ, hθ, funext (Sym2.ind fun i j ↦ ?_)⟩
    have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hρ
    rw [AlgebraicGeometry.ratEval_apply, sigmaSym2NumPoly_mk, MvPolynomial.aeval_eq_eval,
      ← sigmaOf_eq_eval_div hsupp hu ω i j, sym2CovOf_sigmaOf]
  · rintro ⟨θ, hθ, rfl⟩
    let Λ := matrixOfEdgeVec G (θ ∘ Sum.inl)
    let ω := θ (Sum.inr ())
    have hθ_eq : paramVecOf G Λ ω = θ := by
      ext r; rcases r with e | ⟨⟩
      · simp [Λ, ω, e.2]
      · simp [Λ, ω]
    have hΛ : Λ ∈ interactionSpace G := ⟨hθ.1, supportedOn_matrixOfEdgeVec G _⟩
    have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hθ.1
    refine ⟨sigmaOf Λ ω, ⟨Λ, hΛ, ω, hθ.2, rfl⟩, funext (Sym2.ind fun i j ↦ ?_)⟩
    rw [sym2CovOf_sigmaOf, sigmaOf_eq_eval_div hΛ.2 hu ω i j, hθ_eq,
      AlgebraicGeometry.ratEval_apply, sigmaSym2NumPoly_mk, MvPolynomial.aeval_eq_eval]

/-- Compatibility between the model Jacobian `jacobianMatrix G Λ ω` (rows indexed by parameters,
columns by `Sym2 V`) and the rational-map Jacobian `AlgebraicGeometry.ratJacobiMatrixAt`. -/
theorem transpose_jacobianMatrix_eq_ratJacobiMatrixAt {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) :
    (jacobianMatrix G Λ ω)ᵀ =
      AlgebraicGeometry.ratJacobiMatrixAt (sigmaSym2NumPoly G) (sigmaDenomPoly G)
        (paramVecOf G Λ ω) := by
  ext c r
  induction c using Sym2.ind with
  | _ i j =>
    rw [Matrix.transpose_apply, jacobianMatrix_mk, AlgebraicGeometry.ratJacobiMatrixAt_apply,
      sigmaSym2NumPoly_mk, extJacobian_eq_ratDeriv hΛ hu ω r i j]

end RationalBridge

/-! ### 2. Algebraic Dimension, Jacobian Matroid, and Sullivant Theorem 16.1.7 -/

section ModelDimAndMatroid

/-- Zariski closure in `Sym2 V → ℝ` of a set `X` of `V × V` covariance matrices. -/
noncomputable def covZariskiClosure {V : Type*} (X : Set (Matrix V V ℝ)) : Set (Sym2 V → ℝ) :=
  MvPolynomial.zariskiClosure ℝ (sym2CovOf '' X)

/-- Definitional unfolding of `covZariskiClosure`. -/
theorem covZariskiClosure_def {V : Type*} (X : Set (Matrix V V ℝ)) :
    covZariskiClosure X = MvPolynomial.zariskiClosure ℝ (sym2CovOf '' X) := rfl

/-- Algebraic dimension (Zariski topological Krull dimension of the Zariski closure in symmetric
covariance coordinates `Sym2 V → ℝ`, Appendix A `\label{app:alge_dim}`) of a set of matrices `X`. -/
noncomputable def covAlgDim {V : Type*} (X : Set (Matrix V V ℝ)) : WithBot ℕ∞ :=
  @topologicalKrullDim {y // y ∈ covZariskiClosure X}
    (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V)))

/-- Definitional unfolding of `covAlgDim`. -/
theorem covAlgDim_def {V : Type*} (X : Set (Matrix V V ℝ)) :
    covAlgDim X = @topologicalKrullDim {y // y ∈ covZariskiClosure X}
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V))) := rfl

/-- Monotonicity of `covAlgDim` with respect to set inclusion. -/
theorem covAlgDim_mono {V : Type*} {X Y : Set (Matrix V V ℝ)} (h : X ⊆ Y) :
    covAlgDim X ≤ covAlgDim Y := by
  let _ : TopologicalSpace (Sym2 V → ℝ) := AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V)
  exact AlgebraicGeometry.topologicalKrullDim_subspace_mono
    ((MvPolynomial.zariskiClosure ℝ).monotone (Set.image_mono h))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Zariski closure of an intersection of stationary `VAR(1)` models is contained in the
intersection of their Zariski closures. -/
theorem covZariskiClosure_inter_var1Model_subset (G₁ G₂ : Digraph V) :
    covZariskiClosure (var1Model G₁ ∩ var1Model G₂) ⊆
      covZariskiClosure (var1Model G₁) ∩ covZariskiClosure (var1Model G₂) := by
  rw [covZariskiClosure_def, image_sym2CovOf_inter_var1Model]
  exact fun y hy ↦
    ⟨(MvPolynomial.zariskiClosure ℝ).monotone Set.inter_subset_left hy,
      (MvPolynomial.zariskiClosure ℝ).monotone Set.inter_subset_right hy⟩

/-- Symbolic Jacobian matroid `J(M_G)` on `Sym2 V` associated with the rational parametrization of
`var1Model G` (Section 2.3). -/
noncomputable def jacobianMatroid (G : Digraph V) : Matroid (Sym2 V) :=
  AlgebraicGeometry.ratJacobianMatroid (sigmaSym2NumPoly G) (sigmaDenomPoly G)

/-- Definitional unfolding of `jacobianMatroid`. -/
theorem jacobianMatroid_def (G : Digraph V) :
    jacobianMatroid G =
      AlgebraicGeometry.ratJacobianMatroid (sigmaSym2NumPoly G) (sigmaDenomPoly G) := rfl

@[simp, grind =]
theorem jacobianMatroid_ground (G : Digraph V) : (jacobianMatroid G).E = Set.univ := rfl

/-- Generic Jacobian rank `dim(M_G)` over `FractionRing (MvPolynomial (ParamIdx G) ℝ)`. -/
noncomputable def modelDim (G : Digraph V) : ℕ := by
  classical
  exact (AlgebraicGeometry.ratSymJacobiMatrix (sigmaSym2NumPoly G) (sigmaDenomPoly G)).rank

/-- Definitional unfolding of `modelDim`. -/
theorem modelDim_def (G : Digraph V) :
    modelDim G = by
      classical
      exact (AlgebraicGeometry.ratSymJacobiMatrix (sigmaSym2NumPoly G) (sigmaDenomPoly G)).rank :=
  rfl

/-- Equality between `modelDim G` and `(ratSymJacobiMatrix ...).rank` for any `Fintype` instance on
`ParamIdx G`. -/
theorem modelDim_eq_rank (G : Digraph V) [Fintype (ParamIdx G)] :
    modelDim G =
      (AlgebraicGeometry.ratSymJacobiMatrix (sigmaSym2NumPoly G) (sigmaDenomPoly G)).rank := by
  rw [modelDim_def]
  exact Subsingleton.elim ‹Fintype (ParamIdx G)› _ ▸ rfl

/-- The Zariski closure of `var1Model G` in `Sym2 V → ℝ` is Zariski-irreducible. -/
theorem isIrreducible_covZariskiClosure_var1Model (G : Digraph V) :
    @IsIrreducible (Sym2 V → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V))
      (covZariskiClosure (var1Model G)) := by
  rw [covZariskiClosure_def, image_sym2CovOf_var1Model_eq_ratEval_image]
  exact AlgebraicGeometry.isIrreducible_zariskiClosure_ratEval_image
    (sigmaSym2NumPoly G) (sigmaDenomPoly G)
    (vanishingIdeal_paramSpaceOpen G) (paramSpaceOpen_subset_sigmaDenomPoly_ne_zero G)

/-- **Sullivant Theorem 16.1.7 for Stationary `VAR(1)` Models** (Appendix A `\label{app:alge_dim}`):
the algebraic dimension `covAlgDim (var1Model G)` of `var1Model G` equals
`(modelDim G : WithBot ℕ∞)`. -/
theorem covAlgDim_var1Model_eq_modelDim (G : Digraph V) :
    covAlgDim (var1Model G) = (modelDim G : WithBot ℕ∞) := by
  classical
  rw [covAlgDim_def, covZariskiClosure_def, image_sym2CovOf_var1Model_eq_ratEval_image,
    modelDim_eq_rank]
  exact AlgebraicGeometry.topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_real
    (sigmaSym2NumPoly G) (sigmaDenomPoly G) (isOpen_paramSpaceOpen G)
    ⟨_, zero_one_mem_paramSpaceOpen G⟩ (paramSpaceOpen_subset_sigmaDenomPoly_ne_zero G)

/-- At every regular parameter `(Λ, ω)` supported on `G` with `1 - Λᵀ ⊗ₖ Λᵀ` invertible, the
evaluated Jacobian rank is bounded above by `modelDim G`. -/
theorem rank_jacobianMatrix_le_modelDim {G : Digraph V} {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ)
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) :
    (jacobianMatrix G Λ ω).rank ≤ modelDim G := by
  classical
  have hQ : MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) ≠ 0 := by
    rw [eval_sigmaDenomPoly hΛ ω]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [← Matrix.rank_transpose, transpose_jacobianMatrix_eq_ratJacobiMatrixAt hΛ hu ω,
    modelDim_eq_rank]
  exact AlgebraicGeometry.rank_ratJacobiMatrixAt_le (sigmaSym2NumPoly G) (sigmaDenomPoly G) hQ

/-- At every regular parameter `(Λ, ω)` supported on `G` with `1 - Λᵀ ⊗ₖ Λᵀ` invertible, any column
subset independent in `(jacobianMatrix G Λ ω).colMatroid` is independent in `jacobianMatroid G`. -/
theorem jacobianMatroid_indep_of_colMatroid_indep {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ)
    {S : Set (Sym2 V)} (hS : (jacobianMatrix G Λ ω).colMatroid.Indep S) :
    (jacobianMatroid G).Indep S := by
  classical
  have hQ : MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) ≠ 0 := by
    rw [eval_sigmaDenomPoly hΛ ω]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have htr : jacobianMatrix G Λ ω =
      (AlgebraicGeometry.ratJacobiMatrixAt (sigmaSym2NumPoly G) (sigmaDenomPoly G)
        (paramVecOf G Λ ω))ᵀ := by
    rw [← transpose_jacobianMatrix_eq_ratJacobiMatrixAt hΛ hu ω, Matrix.transpose_transpose]
  rw [htr] at hS
  exact AlgebraicGeometry.ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep
    (sigmaSym2NumPoly G) (sigmaDenomPoly G) hQ hS

/-- Existence of a generic parameter `(Λ, ω) ∈ interactionSpace G × ℝ⁺` at which the evaluated
column matroid `(jacobianMatrix G Λ ω).colMatroid` coincides with `jacobianMatroid G` and the
evaluated Jacobian rank equals `modelDim G`. -/
theorem exists_interactionSpace_colMatroid_eq_and_rank_eq (G : Digraph V) :
    ∃ Λ ∈ interactionSpace G, ∃ ω > 0,
      (jacobianMatrix G Λ ω).colMatroid = jacobianMatroid G ∧
        (jacobianMatrix G Λ ω).rank = modelDim G := by
  classical
  obtain ⟨g, hg0, hg⟩ := AlgebraicGeometry.exists_poly_ratJacobiMatrixAt_colMatroid_eq
    (sigmaSym2NumPoly G) (sigmaDenomPoly_ne_zero G)
  have hvan := vanishingIdeal_paramSpaceOpen G
  have hex : ∃ θ ∈ paramSpaceOpen G, MvPolynomial.eval θ g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg0 (Ideal.mem_bot.mp (hvan ▸ fun θ hθ ↦ by
      simpa [MvPolynomial.aeval_eq_eval] using hall θ hθ))
  obtain ⟨θ, hθ, hθg⟩ := hex
  let Λ := matrixOfEdgeVec G (θ ∘ Sum.inl)
  let ω := θ (Sum.inr ())
  have hθ_eq : paramVecOf G Λ ω = θ := by
    ext r; rcases r with e | ⟨⟩
    · simp [Λ, ω, e.2]
    · simp [Λ, ω]
  have hΛ : Λ ∈ interactionSpace G := ⟨hθ.1, supportedOn_matrixOfEdgeVec G _⟩
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hθ.1
  have hQ : MvPolynomial.eval θ (sigmaDenomPoly G) ≠ 0 := by
    simpa [MvPolynomial.aeval_eq_eval] using paramSpaceOpen_subset_sigmaDenomPoly_ne_zero G hθ
  obtain ⟨hmat, hrk⟩ := hg θ hQ hθg
  have htr : jacobianMatrix G Λ ω =
      (AlgebraicGeometry.ratJacobiMatrixAt (sigmaSym2NumPoly G) (sigmaDenomPoly G) θ)ᵀ := by
    rw [← hθ_eq, ← transpose_jacobianMatrix_eq_ratJacobiMatrixAt hΛ.2 hu ω,
      Matrix.transpose_transpose]
  refine ⟨Λ, hΛ, ω, hθ.2, ?_, ?_⟩
  · rw [htr, jacobianMatroid_def, hmat]
  · rw [htr, Matrix.rank_transpose, modelDim_eq_rank, hrk]

private lemma analyticOnNhd_eval_poly {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun θ : σ → ℝ ↦ MvPolynomial.eval θ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro x _
    have heq : (fun θ : σ → ℝ ↦ MvPolynomial.eval θ (MvPolynomial.C a)) = fun _ ↦ a :=
      funext fun _ ↦ by simp
    rw [heq]; exact analyticAt_const
  | add p q hp hq =>
    intro x hx; convert (hp x hx).add (hq x hx) using 1; ext θ; simp
  | mul_X p r hp =>
    intro x hx
    have hr : AnalyticAt ℝ (fun θ : σ → ℝ ↦ MvPolynomial.eval θ (MvPolynomial.X r)) x := by
      convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) r).analyticAt x using 1
      ext θ; simp
    convert (hp x hx).mul hr using 1; ext θ; simp

/-- Outside a Lebesgue-null set in `paramSpaceOpen G`, the evaluated column matroid equals
`jacobianMatroid G` and the evaluated Jacobian rank equals `modelDim G`. -/
theorem measure_paramSpaceOpen_colMatroid_ne_or_rank_ne_eq_zero (G : Digraph V)
    [Fintype (ParamIdx G)] :
    (volume : Measure (ParamIdx G → ℝ))
      {θ ∈ paramSpaceOpen G |
        ¬ ((jacobianMatrix G (matrixOfEdgeVec G (θ ∘ Sum.inl)) (θ (Sum.inr ()))).colMatroid =
            jacobianMatroid G ∧
          (jacobianMatrix G (matrixOfEdgeVec G (θ ∘ Sum.inl)) (θ (Sum.inr ()))).rank =
            modelDim G)} = 0 := by
  obtain ⟨g, hg0, hg⟩ := AlgebraicGeometry.exists_poly_ratJacobiMatrixAt_colMatroid_eq
    (sigmaSym2NumPoly G) (sigmaDenomPoly_ne_zero G)
  have hvan := vanishingIdeal_paramSpaceOpen G
  have hex : ∃ θ₀ : ParamIdx G → ℝ, MvPolynomial.eval θ₀ g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg0 (Ideal.mem_bot.mp (hvan ▸ fun θ _ ↦ by
      simpa [MvPolynomial.aeval_eq_eval] using hall θ))
  obtain ⟨θ₀, hθ₀⟩ := hex
  have hsub : {θ ∈ paramSpaceOpen G |
        ¬ ((jacobianMatrix G (matrixOfEdgeVec G (θ ∘ Sum.inl)) (θ (Sum.inr ()))).colMatroid =
            jacobianMatroid G ∧
          (jacobianMatrix G (matrixOfEdgeVec G (θ ∘ Sum.inl)) (θ (Sum.inr ()))).rank =
            modelDim G)} ⊆
      {θ ∈ (Set.univ : Set (ParamIdx G → ℝ)) | MvPolynomial.eval θ g = 0} := by
    rintro θ ⟨hθ, hnot⟩
    refine ⟨trivial, ?_⟩
    by_contra hgnz
    let Λ := matrixOfEdgeVec G (θ ∘ Sum.inl)
    let ω := θ (Sum.inr ())
    have hθ_eq : paramVecOf G Λ ω = θ := by
      ext r; rcases r with e | ⟨⟩
      · simp [Λ, ω, e.2]
      · simp [Λ, ω]
    have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hθ.1
    have hQ : MvPolynomial.eval θ (sigmaDenomPoly G) ≠ 0 := by
      simpa [MvPolynomial.aeval_eq_eval] using paramSpaceOpen_subset_sigmaDenomPoly_ne_zero G hθ
    obtain ⟨hmat, hrk⟩ := hg θ hQ hgnz
    have htr : jacobianMatrix G Λ ω =
        (AlgebraicGeometry.ratJacobiMatrixAt (sigmaSym2NumPoly G) (sigmaDenomPoly G) θ)ᵀ := by
      rw [← hθ_eq,
        ← transpose_jacobianMatrix_eq_ratJacobiMatrixAt (supportedOn_matrixOfEdgeVec G _) hu ω,
        Matrix.transpose_transpose]
    exact hnot ⟨by rw [htr, jacobianMatroid_def, hmat],
      by rw [htr, Matrix.rank_transpose, modelDim_eq_rank, hrk]⟩
  exact measure_mono_null hsub
    ((analyticOnNhd_eval_poly g).measure_setOf_eq_zero isPreconnected_univ ⟨θ₀, trivial, hθ₀⟩)

/-- Upper bound `modelDim G ≤ min (nrCount G) (ncPrime G)` for every digraph `G`. -/
theorem modelDim_le_min (G : Digraph V) : modelDim G ≤ min (nrCount G) (ncPrime G) := by
  obtain ⟨Λ, hΛ, ω, _, _, hrk⟩ := exists_interactionSpace_colMatroid_eq_and_rank_eq G
  rw [← hrk]
  exact rank_jacobianMatrix_le_min hΛ ω

/-- **Proposition `prop:rank_n_n_r_n_c` (model-dimension form)**: under `HasSelfLoops G`,
`Fintype.card V ≤ modelDim G ∧ modelDim G ≤ min (nrCount G) (ncPrime G)`. -/
theorem card_le_modelDim_and_le_min {G : Digraph V} (hloop : HasSelfLoops G) :
    Fintype.card V ≤ modelDim G ∧ modelDim G ≤ min (nrCount G) (ncPrime G) := by
  refine ⟨?_, modelDim_le_min G⟩
  obtain ⟨x, hx, hgen⟩ := exists_mem_genericInteractionSet hloop
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hx
  exact (card_le_rank_jacobianMatrix hloop hgen one_ne_zero).trans
    (rank_jacobianMatrix_le_modelDim (supportedOn_matrixOfEdgeVec G x) hu 1)

/-- **Theorem `thm:rank_no_multi_edges` (model-dimension form)**: under `HasSelfLoops G` and
`NoMultiEdges G`, `modelDim G = min (nrCount G) (ncPrime G)`. -/
theorem modelDim_eq_min_of_noMultiEdges {G : Digraph V} (hloop : HasSelfLoops G)
    (hno : NoMultiEdges G) : modelDim G = min (nrCount G) (ncPrime G) := by
  refine le_antisymm (modelDim_le_min G) ?_
  obtain ⟨x, hx, hrk⟩ := exists_mem_edgeSpaceOpen_rank_jacobianMatrix_eq_min hloop hno
    (ω := 1) one_ne_zero
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one
    (mem_edgeSpaceOpen_iff.mp hx)
  rw [← hrk]
  exact rank_jacobianMatrix_le_modelDim (supportedOn_matrixOfEdgeVec G x) hu 1

/-- **Theorem `thm:rank_no_multi_edges` (Zariski algebraic-dimension form)**: under
`HasSelfLoops G` and `NoMultiEdges G`, `covAlgDim (var1Model G) = min (nrCount G) (ncPrime G)`. -/
theorem covAlgDim_var1Model_eq_min_of_noMultiEdges {G : Digraph V} (hloop : HasSelfLoops G)
    (hno : NoMultiEdges G) :
    covAlgDim (var1Model G) = ((min (nrCount G) (ncPrime G) : ℕ) : WithBot ℕ∞) := by
  rw [covAlgDim_var1Model_eq_modelDim, modelDim_eq_min_of_noMultiEdges hloop hno]

end ModelDimAndMatroid

/-! ### 3. Section 2.3 Linear Matroid Example (`4 × 4` Matrix) -/

section LinearMatroidExample

/-- Concrete `4 × 4` matrix from the Section 2.3 linear-matroid example (`main.tex`, lines
418–432). -/
def exampleLinearMatroidMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2, 0, 2, 4], ![0, 1, 1, 0], ![0, 0, 1, 0], ![4, 0, 4, 8]]

/-- Verification of the Section 2.3 linear-matroid example: `{0, 1, 2}` and `{1, 2, 3}` are maximal
independent column sets while `{0, 3}` is linearly dependent. -/
theorem indep_exampleLinearMatroidMatrix :
    exampleLinearMatroidMatrix.colMatroid.Indep ({0, 1, 2} : Set (Fin 4)) ∧
      exampleLinearMatroidMatrix.colMatroid.Indep ({1, 2, 3} : Set (Fin 4)) ∧
      ¬ exampleLinearMatroidMatrix.colMatroid.Indep ({0, 3} : Set (Fin 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.colMatroid_indep_iff, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2
    have huniv : (Finset.univ : Finset ({0, 1, 2} : Set (Fin 4))) =
        {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h0 h1 h2
    simp only [exampleLinearMatroidMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    rintro ⟨i, hi⟩
    fin_cases i
    · change g ⟨0, _⟩ = 0; linarith
    · change g ⟨1, _⟩ = 0; linarith
    · change g ⟨2, _⟩ = 0; linarith
    · simp at hi
  · rw [Matrix.colMatroid_indep_iff, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2
    have huniv : (Finset.univ : Finset ({1, 2, 3} : Set (Fin 4))) =
        {⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h0 h1 h2
    simp only [exampleLinearMatroidMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    rintro ⟨i, hi⟩
    fin_cases i
    · simp at hi
    · change g ⟨1, _⟩ = 0; linarith
    · change g ⟨2, _⟩ = 0; linarith
    · change g ⟨3, _⟩ = 0; linarith
  · rw [Matrix.colMatroid_indep_iff, Fintype.linearIndependent_iff]
    push Not
    refine ⟨fun x ↦ if x.1 = 0 then 2 else -1, ?_, ⟨0, by simp⟩, by simp⟩
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have huniv : (Finset.univ : Finset ({0, 3} : Set (Fin 4))) =
        {⟨0, by simp⟩, ⟨3, by simp⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢
    rw [huniv, Finset.sum_pair (by decide)]
    fin_cases r <;>
      simp [exampleLinearMatroidMatrix] <;> norm_num

/-- **Example 2 Full Independent-Set Characterization (`main.tex`, lines 417–432)**: a column subset
`S ⊆ Fin 4` of `exampleLinearMatroidMatrix` is linearly independent if and only if `S ⊆ {0, 1, 2}`
or `S ⊆ {1, 2, 3}`. -/
theorem indep_exampleLinearMatroidMatrix_iff (S : Set (Fin 4)) :
    exampleLinearMatroidMatrix.colMatroid.Indep S ↔
      S ⊆ {0, 1, 2} ∨ S ⊆ {1, 2, 3} := by
  obtain ⟨h012, h123, hn03⟩ := indep_exampleLinearMatroidMatrix
  refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨a, haS, ha⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b, hbS, hb⟩ := Set.not_subset.mp hnot.2
    have ha3 : a = 3 := by fin_cases a <;> simp at ha ⊢
    have hb0 : b = 0 := by fin_cases b <;> simp at hb ⊢
    refine hn03 (hS.subset fun x hx ↦ ?_)
    rcases hx with rfl | rfl
    · exact hb0 ▸ hbS
    · exact ha3 ▸ haS
  · rcases h with hsub | hsub
    · exact h012.subset hsub
    · exact h123.subset hsub

/-- Explicit 12-element independent-set family `ℐ` of `exampleLinearMatroidMatrix` matching
`main.tex`, line 429 (`1..4` indexed as `0..3`). -/
theorem indepFinsets_exampleLinearMatroidMatrix :
    {S : Finset (Fin 4) | exampleLinearMatroidMatrix.colMatroid.Indep (S : Set (Fin 4))} =
      ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2},
        {1, 2, 3}} : Set (Finset (Fin 4))) := by
  ext S
  have h1 : (S : Set (Fin 4)) ⊆ {0, 1, 2} ↔ S ⊆ {0, 1, 2} := by
    rw [← Finset.coe_subset]; simp
  have h2 : (S : Set (Fin 4)) ⊆ {1, 2, 3} ↔ S ⊆ {1, 2, 3} := by
    rw [← Finset.coe_subset]; simp
  rw [Set.mem_ofPred_eq, indep_exampleLinearMatroidMatrix_iff, h1, h2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  clear h1 h2
  revert S
  decide

/-- **Appendix A Example 14 (`main.tex`, lines 1722–1726)**: the affine Zariski closure of the
positive half-line `{x : Unit → ℝ | 0 < x ()}` equals the full line `Unit → ℝ`. -/
theorem zariskiClosure_posRayRealOne :
    MvPolynomial.zariskiClosure ℝ {x : Unit → ℝ | 0 < x ()} = Set.univ := by
  have heq : {x : Unit → ℝ | 0 < x ()} = {x : Unit → ℝ | ∀ i : Unit, 0 < x i} := by
    ext x; exact ⟨fun hx i ↦ by cases i; exact hx, fun h ↦ h ()⟩
  rw [heq, ← AlgebraicGeometry.dense_affineZariski_iff_zariskiClosure_eq_univ]
  exact MvPolynomial.dense_affineZariski_posOrthant

/-- **Appendix A Example 14 (`main.tex`, line 1726)**: the affine Zariski topological Krull
dimension of the Zariski closure of `ℝ⁺ = {x : Unit → ℝ | 0 < x ()}` equals `1`. -/
theorem topologicalKrullDim_zariskiClosure_posRayRealOne :
    @topologicalKrullDim ↥(MvPolynomial.zariskiClosure ℝ {x : Unit → ℝ | 0 < x ()})
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℝ Unit)) = 1 := by
  let P : Unit → MvPolynomial Unit ℝ := fun _ ↦ MvPolynomial.X ()
  let Q : MvPolynomial Unit ℝ := 1
  let U : Set (Unit → ℝ) := {x | 0 < x ()}
  have hU_open : IsOpen U := isOpen_Ioi.preimage (continuous_apply ())
  have hU_ne : U.Nonempty := ⟨fun _ ↦ 1, by simp [U]⟩
  have hUQ : U ⊆ {x | MvPolynomial.aeval x Q ≠ 0} := fun _ _ ↦ by simp [Q]
  have himg : AlgebraicGeometry.ratEval P Q '' U = U := by
    have hid : AlgebraicGeometry.ratEval P Q = id := by
      ext x u; cases u; simp [AlgebraicGeometry.ratEval_apply, P, Q]
    rw [hid, Set.image_id]
  have hjac : AlgebraicGeometry.ratSymJacobiMatrix P Q = 1 := by
    ext i j
    cases i; cases j
    simp [P, Q]
  have hrk : (AlgebraicGeometry.ratSymJacobiMatrix P Q).rank = 1 := by
    rw [hjac, Matrix.rank_one, Fintype.card_unit]
  change @topologicalKrullDim ↥(MvPolynomial.zariskiClosure ℝ U)
      (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℝ Unit)) = 1
  rw [← himg]
  have hdim :=
    AlgebraicGeometry.topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_real
      P Q hU_open hU_ne hUQ
  rw [hrk, Nat.cast_one] at hdim
  exact hdim

/-- **Appendix A Example 14 (`main.tex`, lines 1722–1724)**: the affine Zariski topological Krull
dimension of `ℝ¹` (`Unit → ℝ`) equals `1`. -/
theorem topologicalKrullDim_affineRealOne :
    @topologicalKrullDim (Unit → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ Unit) = 1 := by
  let _ : TopologicalSpace (Unit → ℝ) := AlgebraicGeometry.affineZariskiTopology ℝ Unit
  have huniv : topologicalKrullDim ↥(Set.univ : Set (Unit → ℝ)) =
      topologicalKrullDim (Unit → ℝ) :=
    (Homeomorph.Set.univ (Unit → ℝ)).isHomeomorph.topologicalKrullDim_eq
  rw [← huniv, ← zariskiClosure_posRayRealOne]
  exact topologicalKrullDim_zariskiClosure_posRayRealOne

end LinearMatroidExample

/-! ### 4. Global and Generic Identifiability Definitions and Matroid Criteria -/

section IdentifiabilityCriteria

/-- **Definition `def:glb_iden`**: a family of models `M : ι → Set (Matrix V V ℝ)` is globally
identifiable if `M k₁ ∩ M k₂ = ∅` for every distinct pair `k₁ ≠ k₂`. -/
def GloballyIdentifiable {ι V : Type*} (M : ι → Set (Matrix V V ℝ)) : Prop :=
  ∀ k₁ k₂ : ι, k₁ ≠ k₂ → M k₁ ∩ M k₂ = ∅

theorem globallyIdentifiable_def {ι V : Type*} (M : ι → Set (Matrix V V ℝ)) :
    GloballyIdentifiable M = ∀ k₁ k₂ : ι, k₁ ≠ k₂ → M k₁ ∩ M k₂ = ∅ := rfl

@[simp, grind =]
theorem globallyIdentifiable_iff {ι V : Type*} {M : ι → Set (Matrix V V ℝ)} :
    GloballyIdentifiable M ↔ ∀ k₁ k₂ : ι, k₁ ≠ k₂ → M k₁ ∩ M k₂ = ∅ := .rfl

/-- **Definition `def:gene_iden_min`**: strict generic identifiability requiring
`covAlgDim (M k₁ ∩ M k₂) < min (covAlgDim (M k₁)) (covAlgDim (M k₂))` for all `k₁ ≠ k₂`. -/
def GenIdentifiableMin {ι V : Type*} (M : ι → Set (Matrix V V ℝ)) : Prop :=
  ∀ k₁ k₂ : ι, k₁ ≠ k₂ → covAlgDim (M k₁ ∩ M k₂) < min (covAlgDim (M k₁)) (covAlgDim (M k₂))

theorem genIdentifiableMin_def {ι V : Type*} (M : ι → Set (Matrix V V ℝ)) :
    GenIdentifiableMin M = ∀ k₁ k₂ : ι, k₁ ≠ k₂ →
      covAlgDim (M k₁ ∩ M k₂) < min (covAlgDim (M k₁)) (covAlgDim (M k₂)) := rfl

@[simp, grind =]
theorem genIdentifiableMin_iff {ι V : Type*} {M : ι → Set (Matrix V V ℝ)} :
    GenIdentifiableMin M ↔ ∀ k₁ k₂ : ι, k₁ ≠ k₂ →
      covAlgDim (M k₁ ∩ M k₂) < min (covAlgDim (M k₁)) (covAlgDim (M k₂)) := .rfl

/-- **Definition `def:gene_iden_max`**: generic identifiability requiring
`covAlgDim (M k₁ ∩ M k₂) < max (covAlgDim (M k₁)) (covAlgDim (M k₂))` for all `k₁ ≠ k₂`. -/
def GenIdentifiableMax {ι V : Type*} (M : ι → Set (Matrix V V ℝ)) : Prop :=
  ∀ k₁ k₂ : ι, k₁ ≠ k₂ → covAlgDim (M k₁ ∩ M k₂) < max (covAlgDim (M k₁)) (covAlgDim (M k₂))

theorem genIdentifiableMax_def {ι V : Type*} (M : ι → Set (Matrix V V ℝ)) :
    GenIdentifiableMax M = ∀ k₁ k₂ : ι, k₁ ≠ k₂ →
      covAlgDim (M k₁ ∩ M k₂) < max (covAlgDim (M k₁)) (covAlgDim (M k₂)) := rfl

@[simp, grind =]
theorem genIdentifiableMax_iff {ι V : Type*} {M : ι → Set (Matrix V V ℝ)} :
    GenIdentifiableMax M ↔ ∀ k₁ k₂ : ι, k₁ ≠ k₂ →
      covAlgDim (M k₁ ∩ M k₂) < max (covAlgDim (M k₁)) (covAlgDim (M k₂)) := .rfl

/-- Every family satisfying `GenIdentifiableMin` also satisfies `GenIdentifiableMax`. -/
theorem GenIdentifiableMin.genIdentifiableMax {ι V : Type*} {M : ι → Set (Matrix V V ℝ)}
    (h : GenIdentifiableMin M) : GenIdentifiableMax M :=
  fun k₁ k₂ hne ↦ (h k₁ k₂ hne).trans_le (min_le_max)

/-- When all models in a family have equal algebraic dimension, `GenIdentifiableMin` and
`GenIdentifiableMax` are equivalent. -/
theorem genIdentifiableMin_iff_genIdentifiableMax_of_eq_dim {ι V : Type*}
    {M : ι → Set (Matrix V V ℝ)} (heq : ∀ k₁ k₂ : ι, covAlgDim (M k₁) = covAlgDim (M k₂)) :
    GenIdentifiableMin M ↔ GenIdentifiableMax M := by
  refine ⟨GenIdentifiableMin.genIdentifiableMax, fun h k₁ k₂ hne ↦ ?_⟩
  have hmax := h k₁ k₂ hne
  rw [heq k₁ k₂, max_self] at hmax
  rwa [heq k₁ k₂, min_self]

/-- Every globally identifiable family of stationary `VAR(1)` models is generically identifiable
under both `GenIdentifiableMin` and `GenIdentifiableMax`. -/
theorem GloballyIdentifiable.genIdentifiableMin_var1Model {ι V : Type*} [Fintype V] [DecidableEq V]
    {G : ι → Digraph V} (h : GloballyIdentifiable (fun k ↦ var1Model (G k))) :
    GenIdentifiableMin (fun k ↦ var1Model (G k)) := by
  intro k₁ k₂ hne
  let _ : TopologicalSpace (Sym2 V → ℝ) := AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V)
  have hemp : covZariskiClosure (var1Model (G k₁) ∩ var1Model (G k₂)) = ∅ := by
    rw [covZariskiClosure_def, h k₁ k₂ hne, Set.image_empty]
    have hclosed : IsClosed (∅ : Set (Sym2 V → ℝ)) := isClosed_empty
    rwa [AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure] at hclosed
  have hsub_empty : IsEmpty {y // y ∈ covZariskiClosure (var1Model (G k₁) ∩ var1Model (G k₂))} :=
    ⟨fun y ↦ by simpa [hemp] using y.2⟩
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds
      {y // y ∈ covZariskiClosure (var1Model (G k₁) ∩ var1Model (G k₂))}) :=
    ⟨fun C ↦ C.isIrreducible.nonempty.elim fun y _ ↦ hsub_empty.false y⟩
  rw [covAlgDim_def, topologicalKrullDim, Order.krullDim_eq_bot,
    covAlgDim_var1Model_eq_modelDim, covAlgDim_var1Model_eq_modelDim]
  exact lt_min (WithBot.bot_lt_coe _) (WithBot.bot_lt_coe _)

/-- **Proposition `prop:gene_iden_diff` (pairwise form)**: any two models `M₁, M₂` with
`covAlgDim M₁ ≠ covAlgDim M₂` satisfy `covAlgDim (M₁ ∩ M₂) < max (covAlgDim M₁) (covAlgDim M₂)`. -/
theorem covAlgDim_inter_lt_max_of_ne {V : Type*} {M₁ M₂ : Set (Matrix V V ℝ)}
    (hne : covAlgDim M₁ ≠ covAlgDim M₂) :
    covAlgDim (M₁ ∩ M₂) < max (covAlgDim M₁) (covAlgDim M₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact (covAlgDim_mono Set.inter_subset_left).trans_lt hlt
  · rw [max_eq_left hgt.le]
    exact (covAlgDim_mono Set.inter_subset_right).trans_lt hgt

/-- **Proposition `prop:gene_iden_diff` (family form)**: if `k ↦ covAlgDim (M k)` is injective,
then the family `M` satisfies `GenIdentifiableMax M`. -/
theorem genIdentifiableMax_of_covAlgDim_inj {ι V : Type*} {M : ι → Set (Matrix V V ℝ)}
    (hinj : Function.Injective (fun k ↦ covAlgDim (M k))) : GenIdentifiableMax M :=
  fun _ _ hne ↦ covAlgDim_inter_lt_max_of_ne (fun heq ↦ hne (hinj heq))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hollering–Sullivant Dimension Drop on Zariski Closures**: if `S ⊆ Sym2 V` is independent in
`jacobianMatroid G₂` and dependent in `jacobianMatroid G₁`, then the intersection of the Zariski
closures of `var1Model G₁` and `var1Model G₂` has topological Krull dimension strictly less than
`modelDim G₂`. -/
theorem topologicalKrullDim_inter_covZariskiClosure_lt_of_jacobianMatroid_sdiff
    {G₁ G₂ : Digraph V} {S : Set (Sym2 V)}
    (hS₂ : (jacobianMatroid G₂).Indep S) (hS₁ : ¬ (jacobianMatroid G₁).Indep S) :
    @topologicalKrullDim
        {y // y ∈ covZariskiClosure (var1Model G₁) ∩ covZariskiClosure (var1Model G₂)}
        (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V))) <
      (modelDim G₂ : WithBot ℕ∞) := by
  classical
  rw [covZariskiClosure_def, covZariskiClosure_def, image_sym2CovOf_var1Model_eq_ratEval_image,
    image_sym2CovOf_var1Model_eq_ratEval_image, modelDim_eq_rank]
  exact AlgebraicGeometry.topologicalKrullDim_inter_ratEval_lt_of_indep_not_indep
    (sigmaSym2NumPoly G₁) (sigmaDenomPoly G₁) (sigmaSym2NumPoly G₂) (sigmaDenomPoly G₂)
    (vanishingIdeal_paramSpaceOpen G₁) (paramSpaceOpen_subset_sigmaDenomPoly_ne_zero G₁)
    (vanishingIdeal_paramSpaceOpen G₂) (paramSpaceOpen_subset_sigmaDenomPoly_ne_zero G₂)
    hS₂ hS₁

/-- Coordinate-subset witness implies
`covAlgDim (var1Model G₁ ∩ var1Model G₂) < covAlgDim (var1Model G₂)`. -/
theorem covAlgDim_inter_var1Model_lt_of_jacobianMatroid_sdiff {G₁ G₂ : Digraph V}
    {S : Set (Sym2 V)} (hS₂ : (jacobianMatroid G₂).Indep S)
    (hS₁ : ¬ (jacobianMatroid G₁).Indep S) :
    covAlgDim (var1Model G₁ ∩ var1Model G₂) < covAlgDim (var1Model G₂) := by
  let _ : TopologicalSpace (Sym2 V → ℝ) := AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 V)
  rw [covAlgDim_var1Model_eq_modelDim]
  exact (AlgebraicGeometry.topologicalKrullDim_subspace_mono
    (covZariskiClosure_inter_var1Model_subset G₁ G₂)).trans_lt
    (topologicalKrullDim_inter_covZariskiClosure_lt_of_jacobianMatroid_sdiff hS₂ hS₁)

/-- **Proposition `prop:gene_iden_J_dim`**: for stationary
`VAR(1)` models `var1Model G₁` and `var1Model G₂` with
`covAlgDim (var1Model G₂) ≤ covAlgDim (var1Model G₁)`, if there exists `S : Set (Sym2 V)`
independent in `jacobianMatroid G₂` and not independent in `jacobianMatroid G₁`, then
`covAlgDim (var1Model G₁ ∩ var1Model G₂)` is strictly less than
`min (covAlgDim (var1Model G₁)) (covAlgDim (var1Model G₂))`. -/
theorem covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff {G₁ G₂ : Digraph V}
    (hdim : covAlgDim (var1Model G₂) ≤ covAlgDim (var1Model G₁)) {S : Set (Sym2 V)}
    (hS₂ : (jacobianMatroid G₂).Indep S) (hS₁ : ¬ (jacobianMatroid G₁).Indep S) :
    covAlgDim (var1Model G₁ ∩ var1Model G₂) <
      min (covAlgDim (var1Model G₁)) (covAlgDim (var1Model G₂)) := by
  rw [min_eq_right hdim]
  exact covAlgDim_inter_var1Model_lt_of_jacobianMatroid_sdiff hS₂ hS₁

/-- **Proposition `prop:gene_iden_J_same_dim`**: a family of
stationary `VAR(1)` models of equal algebraic dimension is generically identifiable (under both
`GenIdentifiableMin` and `GenIdentifiableMax`) whenever every distinct pair `k₁ ≠ k₂` admits a
coordinate subset `S` belonging to one Jacobian matroid and not the other. -/
theorem genIdentifiable_of_eq_dim_of_jacobianMatroid_sdiff {ι : Type*} {G : ι → Digraph V}
    (hdim : ∀ k₁ k₂ : ι, covAlgDim (var1Model (G k₁)) = covAlgDim (var1Model (G k₂)))
    (hmat : ∀ k₁ k₂ : ι, k₁ ≠ k₂ → ∃ S : Set (Sym2 V),
      ((jacobianMatroid (G k₁)).Indep S ∧ ¬ (jacobianMatroid (G k₂)).Indep S) ∨
        ((jacobianMatroid (G k₂)).Indep S ∧ ¬ (jacobianMatroid (G k₁)).Indep S)) :
    GenIdentifiableMin (fun k ↦ var1Model (G k)) ∧
      GenIdentifiableMax (fun k ↦ var1Model (G k)) := by
  have hmin : GenIdentifiableMin (fun k ↦ var1Model (G k)) := by
    intro k₁ k₂ hne
    obtain ⟨S, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hmat k₁ k₂ hne
    · rw [Set.inter_comm, min_comm]
      exact covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff (hdim k₁ k₂).le h1 h2
    · exact covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff (hdim k₂ k₁).le h2 h1
  exact ⟨hmin, hmin.genIdentifiableMax⟩

end IdentifiabilityCriteria

/-! ### 5. Maximal-Class Identifiability Theorems (`thm:iden_maxc_dim` & `thm:iden_maxc`) -/

section MaximalClassIdentifiability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `i` and `j` do not share a maximal class in `G`, then no subset containing `s(i, j)` can be
independent in `jacobianMatroid G`. -/
theorem not_jacobianMatroid_indep_of_not_sameMaximalClass {G : Digraph V} {i j : V}
    (hnot : ¬ SameMaximalClass G i j) {S : Set (Sym2 V)} (hmem : s(i, j) ∈ S) :
    ¬ (jacobianMatroid G).Indep S := by
  intro hind
  rw [jacobianMatroid_def, AlgebraicGeometry.ratJacobianMatroid_indep_iff,
    linearIndependent_iff'] at hind
  let x₀ : S := ⟨s(i, j), hmem⟩
  have hfrac0 : AlgebraicGeometry.ratFrac (sigmaSym2NumPoly G) (sigmaDenomPoly G) s(i, j) = 0 := by
    rw [AlgebraicGeometry.ratFrac_apply, sigmaSym2NumPoly_mk,
      sigmaNumPoly_eq_zero_of_not_sameMaximalClass hnot, map_zero, zero_div]
  have hzero_vec : (fun r : ParamIdx G ↦
      AlgebraicGeometry.fracPDeriv r
        (AlgebraicGeometry.ratFrac (sigmaSym2NumPoly G) (sigmaDenomPoly G) x₀.1)) = 0 := by
    ext r; change AlgebraicGeometry.fracPDeriv r
      (AlgebraicGeometry.ratFrac (sigmaSym2NumPoly G) (sigmaDenomPoly G) s(i, j)) = 0
    rw [hfrac0, map_zero]
  have hsum : ∑ x ∈ ({x₀} : Finset S),
      (1 : FractionRing (MvPolynomial (ParamIdx G) ℝ)) •
        (fun r : ParamIdx G ↦ AlgebraicGeometry.fracPDeriv r
          (AlgebraicGeometry.ratFrac (sigmaSym2NumPoly G) (sigmaDenomPoly G) x.1)) = 0 := by
    rw [Finset.sum_singleton, hzero_vec, smul_zero]
  exact one_ne_zero (hind {x₀} (fun _ ↦ 1) hsum x₀ (Finset.mem_singleton_self x₀))

/-- Under `HasSelfLoops G`, the singleton `{s(i, j)}` is independent in `jacobianMatroid G` if and
only if `SameMaximalClass G i j`. -/
theorem jacobianMatroid_indep_singleton_iff_sameMaximalClass {G : Digraph V}
    (hloop : HasSelfLoops G) (i j : V) :
    (jacobianMatroid G).Indep ({s(i, j)} : Set (Sym2 V)) ↔ SameMaximalClass G i j := by
  refine ⟨fun hind ↦ by_contra fun hnot ↦
      not_jacobianMatroid_indep_of_not_sameMaximalClass hnot (Set.mem_singleton _) hind,
    fun hmc ↦ ?_⟩
  obtain ⟨x, hx, hgen⟩ := exists_mem_genericInteractionSet hloop
  let Λ := matrixOfEdgeVec G x
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hx
  have hcol_ne : (jacobianMatrix G Λ 1).col s(i, j) ≠ 0 := by
    intro h0
    exact (jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass hgen 1).mp h0 hmc
  have hind_at : (jacobianMatrix G Λ 1).colMatroid.Indep ({s(i, j)} : Set (Sym2 V)) := by
    rw [Matrix.colMatroid_indep_iff, linearIndependent_unique_iff]
    exact hcol_ne
  exact jacobianMatroid_indep_of_colMatroid_indep (supportedOn_matrixOfEdgeVec G x) hu 1 hind_at

private lemma exists_colMatroid_pair_indep {m n : Type*} [Finite m] [Fintype n]
    (J : Matrix m n ℝ) (hrk : 2 ≤ J.rank) {c₀ : n} (hc₀ : J.col c₀ ≠ 0) :
    ∃ c' : n, c' ≠ c₀ ∧ J.colMatroid.Indep ({c₀, c'} : Set n) := by
  classical
  cases nonempty_fintype m
  have hex : ∃ c' : n, J.col c' ∉ Submodule.span ℝ ({J.col c₀} : Set (m → ℝ)) := by
    by_contra hall; push Not at hall
    let φ : ℝ →ₗ[ℝ] (m → ℝ) :=
      { toFun := fun t ↦ t • J.col c₀
        map_add' := fun a b ↦ add_smul a b (J.col c₀)
        map_smul' := fun a b ↦ by simp [mul_smul] }
    have hspan : Submodule.span ℝ (Set.range J.col) ≤ LinearMap.range φ := by
      rw [Submodule.span_le]
      rintro _ ⟨c', rfl⟩
      exact Submodule.mem_span_singleton.mp (hall c')
    have hle : J.rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_span_cols]
      calc Module.finrank ℝ (Submodule.span ℝ (Set.range J.col))
          ≤ Module.finrank ℝ (LinearMap.range φ) := Submodule.finrank_mono hspan
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le φ
        _ = 1 := Module.finrank_self ℝ
    omega
  obtain ⟨c', hc'_not⟩ := hex
  have hc'_ne : c' ≠ c₀ := by
    rintro rfl; exact hc'_not (Submodule.subset_span rfl)
  refine ⟨c', hc'_ne, ?_⟩
  rw [Matrix.colMatroid_indep_iff, Fintype.linearIndependent_iff]
  intro g hg
  let x₀ : ({c₀, c'} : Set n) := ⟨c₀, by simp⟩
  let x₁ : ({c₀, c'} : Set n) := ⟨c', by simp⟩
  have hx_ne : x₀ ≠ x₁ := fun h ↦ hc'_ne (congrArg Subtype.val h).symm
  have huniv : (Finset.univ : Finset ({c₀, c'} : Set n)) = {x₀, x₁} := by
    ext ⟨z, hz⟩; simpa [x₀, x₁] using hz
  rw [huniv, Finset.sum_pair hx_ne] at hg
  have hg₁ : g x₁ = 0 := by
    by_contra hne₁
    apply hc'_not
    rw [Submodule.mem_span_singleton]
    refine ⟨-(g x₁)⁻¹ * g x₀, ?_⟩
    ext r
    have hr := congrFun hg r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
    calc -(g x₁)⁻¹ * g x₀ * J.col c₀ r
        = (g x₁)⁻¹ * (-(g x₀ * J r x₀.1)) := by simp [x₀]; ring
      _ = (g x₁)⁻¹ * (g x₁ * J r x₁.1) := by congr 1; linarith
      _ = J.col c' r := by simp [x₁, inv_mul_cancel_left₀ hne₁]
  have hg₀ : g x₀ = 0 := by
    rw [hg₁, zero_smul, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hc₀
  intro x
  have hx : x = x₀ ∨ x = x₁ := by
    rcases Set.mem_insert_iff.mp x.2 with h0 | h1
    · exact .inl (Subtype.ext h0)
    · exact .inr (Subtype.ext (Set.mem_singleton_iff.mp h1))
  rcases hx with rfl | rfl
  · exact hg₀
  · exact hg₁

/-- **Two-Column Jacobian Matroid Witness** (core step in the proof of `\label{thm:iden_maxc_dim}`,
`main.tex` lines 1220–1236): if `HasSelfLoops G₁`, `SameMaximalClass G₁ a b`, and
`¬ SameMaximalClass G₂ a b`, then there exists `c' ≠ s(a, b)` such that `{s(a, b), c'}` is
independent in `jacobianMatroid G₁` and dependent in `jacobianMatroid G₂`. -/
theorem exists_pair_jacobianMatroid_indep_not_indep {G₁ G₂ : Digraph V}
    (hloop₁ : HasSelfLoops G₁) {a b : V} (hmc₁ : SameMaximalClass G₁ a b)
    (hnot₂ : ¬ SameMaximalClass G₂ a b) :
    ∃ c' : Sym2 V, c' ≠ s(a, b) ∧
      (jacobianMatroid G₁).Indep ({s(a, b), c'} : Set (Sym2 V)) ∧
        ¬ (jacobianMatroid G₂).Indep ({s(a, b), c'} : Set (Sym2 V)) := by
  classical
  have hab_ne : a ≠ b := fun h ↦ hnot₂ (h ▸ SameMaximalClass.refl G₂ a)
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, hab_ne⟩
  obtain ⟨x, hx, hgen⟩ := exists_mem_genericInteractionSet hloop₁
  let Λ := matrixOfEdgeVec G₁ x
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hx
  have hrk : 2 ≤ (jacobianMatrix G₁ Λ 1).rank :=
    hcard.trans (card_le_rank_jacobianMatrix hloop₁ hgen one_ne_zero)
  have hcol_ne : (jacobianMatrix G₁ Λ 1).col s(a, b) ≠ 0 :=
    fun h0 ↦ (jacobianMatrix_col_eq_zero_iff_not_sameMaximalClass hgen 1).mp h0 hmc₁
  obtain ⟨c', hc'_ne, hind_at⟩ := exists_colMatroid_pair_indep (jacobianMatrix G₁ Λ 1) hrk hcol_ne
  exact ⟨c', hc'_ne,
    jacobianMatroid_indep_of_colMatroid_indep (supportedOn_matrixOfEdgeVec G₁ x) hu 1 hind_at,
    not_jacobianMatroid_indep_of_not_sameMaximalClass hnot₂ (Set.mem_insert _ _)⟩

/-- **Theorem `thm:iden_maxc_dim`**: if a family of stationary
`VAR(1)` models associated with graphs `G : ι → Digraph V` (satisfying the standing self-loop
assumption `HasSelfLoops`) all have the same algebraic dimension and pairwise distinct sets of
maximal classes, then the models are generically identifiable under both `GenIdentifiableMin` and
`GenIdentifiableMax`. -/
theorem genIdentifiable_of_eq_dim_of_maximalClasses_ne {ι : Type*} {G : ι → Digraph V}
    (hloop : ∀ k : ι, HasSelfLoops (G k))
    (hdim : ∀ k₁ k₂ : ι, covAlgDim (var1Model (G k₁)) = covAlgDim (var1Model (G k₂)))
    (hmc : ∀ k₁ k₂ : ι, k₁ ≠ k₂ → maximalClasses (G k₁) ≠ maximalClasses (G k₂)) :
    GenIdentifiableMin (fun k ↦ var1Model (G k)) ∧
      GenIdentifiableMax (fun k ↦ var1Model (G k)) := by
  refine genIdentifiable_of_eq_dim_of_jacobianMatroid_sdiff hdim fun k₁ k₂ hne ↦ ?_
  have hnot_iff : ¬ ∀ a b : V, (SameMaximalClass (G k₁) a b ↔ SameMaximalClass (G k₂) a b) :=
    mt maximalClasses_eq_iff_sameMaximalClass_iff.mpr (hmc k₁ k₂ hne)
  push Not at hnot_iff
  obtain ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hnot_iff
  · obtain ⟨c', _, hind₁, hdep₂⟩ := exists_pair_jacobianMatroid_indep_not_indep (hloop k₁) h1 h2
    exact ⟨{s(a, b), c'}, .inl ⟨hind₁, hdep₂⟩⟩
  · obtain ⟨c', _, hind₂, hdep₁⟩ := exists_pair_jacobianMatroid_indep_not_indep (hloop k₂) h2 h1
    exact ⟨{s(a, b), c'}, .inr ⟨hind₂, hdep₁⟩⟩

/-- **Theorem `thm:iden_maxc`**: for any family of stationary `VAR(1)`
models (not necessarily of equal dimension) with `HasSelfLoops`, if for every distinct pair
`k₁ ≠ k₂` there exist `i, j` sharing a maximal class in `G k₁` but not in `G k₂` and `s, t` sharing
a maximal class in `G k₂` but not in `G k₁`, then the models are generically identifiable under
both `GenIdentifiableMin` and `GenIdentifiableMax`. -/
theorem genIdentifiable_of_incomparable_sameMaximalClass {ι : Type*} {G : ι → Digraph V}
    (hloop : ∀ k : ι, HasSelfLoops (G k))
    (hcond : ∀ k₁ k₂ : ι, k₁ ≠ k₂ →
      (∃ i j : V, SameMaximalClass (G k₁) i j ∧ ¬ SameMaximalClass (G k₂) i j) ∧
        (∃ s t : V, SameMaximalClass (G k₂) s t ∧ ¬ SameMaximalClass (G k₁) s t)) :
    GenIdentifiableMin (fun k ↦ var1Model (G k)) ∧
      GenIdentifiableMax (fun k ↦ var1Model (G k)) := by
  have hmin : GenIdentifiableMin (fun k ↦ var1Model (G k)) := by
    intro k₁ k₂ hne
    obtain ⟨⟨i, j, hij₁, hij₂⟩, ⟨s, t, hst₂, hst₁⟩⟩ := hcond k₁ k₂ hne
    obtain ⟨c₁, _, hind₁, hdep₂⟩ :=
      exists_pair_jacobianMatroid_indep_not_indep (hloop k₁) hij₁ hij₂
    obtain ⟨c₂, _, hind₂, hdep₁⟩ :=
      exists_pair_jacobianMatroid_indep_not_indep (hloop k₂) hst₂ hst₁
    rcases le_total (covAlgDim (var1Model (G k₂))) (covAlgDim (var1Model (G k₁))) with hle | hle
    · exact covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff hle hind₂ hdep₁
    · rw [Set.inter_comm, min_comm]
      exact covAlgDim_inter_var1Model_lt_min_of_jacobianMatroid_sdiff hle hind₁ hdep₂
  exact ⟨hmin, hmin.genIdentifiableMax⟩

/-- Pairwise dimension-difference identifiability for graphs without multi-edges (Section 5.2):
if `G₁` and `G₂` satisfy `HasSelfLoops` and `NoMultiEdges` with
`min (nrCount G₁) (ncPrime G₁) ≠ min (nrCount G₂) (ncPrime G₂)`, then
`covAlgDim (var1Model G₁ ∩ var1Model G₂)` is strictly less than
`max (covAlgDim (var1Model G₁)) (covAlgDim (var1Model G₂))`. -/
theorem covAlgDim_inter_var1Model_lt_max_of_noMultiEdges_min_ne {G₁ G₂ : Digraph V}
    (hloop₁ : HasSelfLoops G₁) (hno₁ : NoMultiEdges G₁)
    (hloop₂ : HasSelfLoops G₂) (hno₂ : NoMultiEdges G₂)
    (hne : min (nrCount G₁) (ncPrime G₁) ≠ min (nrCount G₂) (ncPrime G₂)) :
    covAlgDim (var1Model G₁ ∩ var1Model G₂) <
      max (covAlgDim (var1Model G₁)) (covAlgDim (var1Model G₂)) := by
  refine covAlgDim_inter_lt_max_of_ne ?_
  rw [covAlgDim_var1Model_eq_min_of_noMultiEdges hloop₁ hno₁,
    covAlgDim_var1Model_eq_min_of_noMultiEdges hloop₂ hno₂]
  intro heq
  exact hne (Nat.cast_injective (WithBot.coe_inj.mp heq))

/-- **Edge-Count Identifiability Without Multi-Edges** (`main.tex` Section 5.2, line 1544): for a
family of graphs satisfying `HasSelfLoops`, `NoMultiEdges`, and `nrCount (G k) ≤ ncPrime (G k)`
(in particular `nrCount (G k) < ncPrime (G k)`), if `k ↦ edgeCount (G k)` is injective, then the
stationary `VAR(1)` models satisfy `GenIdentifiableMax`. -/
theorem genIdentifiableMax_of_noMultiEdges_edgeCount_inj {ι : Type*} {G : ι → Digraph V}
    (hloop : ∀ k : ι, HasSelfLoops (G k)) (hno : ∀ k : ι, NoMultiEdges (G k))
    (hle : ∀ k : ι, nrCount (G k) ≤ ncPrime (G k))
    (hinj : Function.Injective (fun k ↦ edgeCount (G k))) :
    GenIdentifiableMax (fun k ↦ var1Model (G k)) := by
  intro k₁ k₂ hne
  refine covAlgDim_inter_var1Model_lt_max_of_noMultiEdges_min_ne
    (hloop k₁) (hno k₁) (hloop k₂) (hno k₂) ?_
  rw [min_eq_left (hle k₁), min_eq_left (hle k₂), nrCount_def, nrCount_def]
  intro heq
  exact hne (hinj (Nat.add_right_cancel heq))

end MaximalClassIdentifiability

end Papers.arxiv_2504_03466
