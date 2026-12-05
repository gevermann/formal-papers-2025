module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li, "A
   novel STAP algorithm via volume cross-correlation function on the Grassmann manifold",
   arXiv:2501.03255 (v1), https://arxiv.org/abs/2501.03255. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.DisjointnessAngle
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# Volume Cross-Correlation Function on the Grassmann Manifold

This module formalizes the geometric theory of unions of linear subspaces, matrix volumes via
singular values, the volume cross-correlation function (VCF) between subspaces and its exact
factorization in terms of principal angles, the induced similarity function on the complex
Grassmann manifold, and existence of global minimizers for the weighted Grassmann VCF clutter
covariance estimation objective under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_03255.matrixColSpanReal`,
  `Papers.arxiv_2501_03255.unionOfSubspacesReal`,
  `Papers.arxiv_2501_03255.grassmannPointSet`: real matrix column-space models, unions of
  linear subspaces, Grassmannian point sets, and their equivalence with families of
  full-column-rank basis matrices.
* `Papers.arxiv_2501_03255.colSpanEuclidean`,
  `Papers.arxiv_2501_03255.matrixVol`: complex Euclidean column spaces and the $d$-dimensional
  singular-value volume $\mathrm{vol}_d(S) = \prod_{i=1}^d \sigma_i(S)$, together with its
  identifications with `LinearMap.normDet`, $\sqrt{\mathrm{Re}\,\det(S^{\mathrm{H}} S)}$, exterior
  blade norms, right $\mathrm{GL}$-scaling, unitary invariance, and unit volume on orthonormal
  frames.
* `Papers.arxiv_2501_03255.hcatMatrices`,
  `Papers.arxiv_2501_03255.vcf`,
  `Papers.arxiv_2501_03255.matrixVol_hcatMatrices_eq`,
  `Papers.arxiv_2501_03255.vcf_eq_sinDisjointness`,
  `Papers.arxiv_2501_03255.vcf_eq_prod_principalCosines`,
  `Papers.arxiv_2501_03255.vcf_eq_prod_sin_arccos_principalCosines`,
  `Papers.arxiv_2501_03255.vcf_eq_prod_sin_principalAngles`: horizontal matrix concatenation,
  the volume cross-correlation function, unconditional exterior wedge-volume factorization,
  principal-angle product identities, right $\mathrm{GL}$-invariance, symmetry, $[0, 1]$ bounds,
  and boundary characterizations ($0$ iff nontrivial intersection, $1$ iff orthogonality).
* `Papers.arxiv_2501_03255.vcf_orthonormal_eq_matrixVol_hcatMatrices`,
  `Papers.arxiv_2501_03255.printedTruncatedVol`,
  `Papers.arxiv_2501_03255.errata2THPDMatrix`,
  `Papers.arxiv_2501_03255.errata2UnitBasis`,
  `Papers.arxiv_2501_03255.errata2_printedTruncatedVol_ne_vcf_witness`: the repaired
  orthonormal-frame identity $\mathrm{VCF}(U_1, U_2) = \mathrm{vol}_{2s}([U_1, U_2])$ alongside
  the explicit $4 \times 4$ Toeplitz Hermitian positive definite dominant-eigenvector witness
  separating it from the truncated $s$-singular-value product.
* `Papers.arxiv_2501_03255.grassmannToEuclideanSubmodule`,
  `Papers.arxiv_2501_03255.grassmannVCF`,
  `Papers.arxiv_2501_03255.gvcfObjective`,
  `Papers.arxiv_2501_03255.continuous_grassmannVCF_right`,
  `Papers.arxiv_2501_03255.continuous_gvcfObjective`,
  `Papers.arxiv_2501_03255.exists_isMinOn_gvcfObjective`: the well-defined Grassmann VCF on
  `TauCeti.finiteGrassmannian ℂ s K`, its continuity in the quotient topology, and existence of a
  global minimizer for the weighted Grassmann VCF objective when $s \le K$.

## Source correspondence

* `arXiv:2501.03255v1`, Section 2.3 ("VCF on the Grassmann manifold"):
  * Eq. (16): `matrixColSpanReal`, `unionOfSubspacesReal`,
    `mem_matrixColSpanReal_iff`, `mem_unionOfSubspacesReal_iff`.
  * Eq. (17): `grassmannPointSet`, `colMatrixToGrassmannReal`,
    `unionOfSubspacesReal_eq_iUnion_colMatrixToGrassmannReal`,
    `exists_fullColRankMatrices_of_grassmannFamily`,
    `exists_grassmannFamily_iUnion_eq_iff`.
  * Eq. (18): `matrixVol`, `matrixVol_eq_fin_prod`, `matrixVol_eq_normDet`,
    `matrixVol_eq_sqrt_re_det`, `matrixVol_eq_norm_ιMulti`.
  * Eq. (19): `vcf`, `matrixVol_hcatMatrices_eq`, `vcf_eq_sinDisjointness`,
    `vcf_eq_prod_principalCosines`, `vcf_eq_prod_sin_arccos_principalCosines`,
    `vcf_eq_prod_sin_principalAngles`.
* `arXiv:2501.03255v1`, Section 3.3 ("Estimation of CCM based on GVCF"):
  * Eq. (30): `vcf`, `grassmannVCF`, `grassmannVCF_frameSpan`,
    `grassmannVCF_eq_prod_sin_principalAngles`.
  * Eq. (31): `matrixVol_eq_one_of_conjTranspose_mul_self_eq_one`,
    `linearIndependent_of_conjTranspose_mul_self_eq_one`.
  * Eq. (32): `vcf_orthonormal_eq_matrixVol_hcatMatrices` (repaired $\mathrm{vol}_{2s}$ form) and
    `errata2_printedTruncatedVol_ne_vcf_witness`.
  * Eq. (33): `gvcfObjective`, `continuous_gvcfObjective`, `exists_isMinOn_gvcfObjective`.

## Formalization Notes

* In `arXiv:2501.03255v1`, Section 3.3, Eq. (32) (lines 445–447), substituting the orthonormal
  basis volume $\mathrm{vol}_s(\mathbf{U}_{q,s}) = 1$ from Eq. (31) into
  $\mathrm{VCF}_G(\mathbf{U}_{i,s}, \mathbf{U}_{j,s}) =
  \mathrm{vol}_{2s}([\mathbf{U}_{i,s}, \mathbf{U}_{j,s}]) /
  (\mathrm{vol}_s(\mathbf{U}_{i,s}) \mathrm{vol}_s(\mathbf{U}_{j,s}))$ of Eq. (30) is printed as
  $\mathrm{vol}_s([\mathbf{U}_{1,s}, \mathbf{U}_{2,s}])$, replacing the volume order $2s$ by $s$
  and the general sample indices $i, j$ by $1, 2$. Because $[\mathbf{U}_{i,s}, \mathbf{U}_{j,s}]$
  has $2s$ columns, the product of only its first $s$ singular values does not equal the VCF: for
  the normalized dominant eigenvector $\mathbf{U}_{1,1} = \frac{1}{2}[1, 1, 1, 1]^{\mathrm{T}}$ of
  the $4 \times 4$ Toeplitz Hermitian positive definite covariance matrix
  $3 I_4 + \mathbf{1}_4 \mathbf{1}_4^{\mathrm{T}}$ ($M = N = 2$, $s = 1$), the true self-VCF is
  $\mathrm{vol}_2([\mathbf{U}_{1,1}, \mathbf{U}_{1,1}]) = 0$, whereas the first singular value of
  $[\mathbf{U}_{1,1}, \mathbf{U}_{1,1}]$ is $\sqrt{2} > 1$
  (`errata2_printedTruncatedVol_ne_vcf_witness`). Keeping volume order $2s$ and indices $i, j$
  gives the exact identity `vcf_orthonormal_eq_matrixVol_hcatMatrices`.
-/

@[expose] public section

noncomputable section

open Module Matrix Set Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace Papers.arxiv_2501_03255

/-! ### Real Subspace Unions and Grassmannian Point Sets -/

/-- The column space $\{X a \mid a \in \mathbb{R}^k\} \le \mathbb{R}^N$ of a real $N \times k$
matrix $X$. -/
def matrixColSpanReal {N k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ) : Submodule ℝ (Fin N → ℝ) :=
  LinearMap.range (Matrix.mulVecLin X)

/-- Definitional expansion of `matrixColSpanReal`. -/
theorem matrixColSpanReal_def {N k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ) :
    matrixColSpanReal X = LinearMap.range (Matrix.mulVecLin X) :=
  rfl

/-- A vector $x \in \mathbb{R}^N$ belongs to `matrixColSpanReal X` if and only if $X a = x$ for
some coefficient vector $a \in \mathbb{R}^k$. -/
@[simp, grind =]
theorem mem_matrixColSpanReal_iff {N k : ℕ} {X : Matrix (Fin N) (Fin k) ℝ} {x : Fin N → ℝ} :
    x ∈ matrixColSpanReal X ↔ ∃ a : Fin k → ℝ, X *ᵥ a = x :=
  LinearMap.mem_range

/-- The column space of $X$ coincides with the linear span of its column vectors in
$\mathbb{R}^N$. -/
theorem matrixColSpanReal_eq_span_cols {N k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ) :
    matrixColSpanReal X = Submodule.span ℝ (Set.range fun j : Fin k ↦ fun i : Fin N ↦ X i j) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change X *ᵥ a ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fun i : Fin N ↦ X i j)
    have hmul : X *ᵥ a = ∑ j : Fin k, a j • fun i : Fin N ↦ X i j := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro j
    change (fun i : Fin N ↦ X i j) ∈ matrixColSpanReal X
    rw [mem_matrixColSpanReal_iff]
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp

/-- If the columns of $X \in \mathbb{R}^{N \times k}$ are linearly independent, then
`matrixColSpanReal X` has dimension $k$. -/
theorem finrank_matrixColSpanReal_of_linearIndependent {N k : ℕ} {X : Matrix (Fin N) (Fin k) ℝ}
    (hX : LinearIndependent ℝ fun j : Fin k ↦ fun i : Fin N ↦ X i j) :
    Module.finrank ℝ (matrixColSpanReal X) = k := by
  rw [matrixColSpanReal_eq_span_cols, finrank_span_eq_card hX, Fintype.card_fin]

/-- The union $\bigcup_{i=1}^L X_i \subseteq \mathbb{R}^N$ of the column spaces of a finite family
of $L$ real $N \times k$ matrices. -/
def unionOfSubspacesReal {N k L : ℕ} (X : Fin L → Matrix (Fin N) (Fin k) ℝ) :
    Set (Fin N → ℝ) :=
  ⋃ i : Fin L, (matrixColSpanReal (X i) : Set (Fin N → ℝ))

/-- Definitional expansion of `unionOfSubspacesReal`. -/
theorem unionOfSubspacesReal_def {N k L : ℕ} (X : Fin L → Matrix (Fin N) (Fin k) ℝ) :
    unionOfSubspacesReal X = ⋃ i : Fin L, (matrixColSpanReal (X i) : Set (Fin N → ℝ)) :=
  rfl

/-- Membership in `unionOfSubspacesReal X` holds if and only if $x = X_i a$ for some index $i$ and
coefficient vector $a \in \mathbb{R}^k$. -/
@[simp, grind =]
theorem mem_unionOfSubspacesReal_iff {N k L : ℕ} {X : Fin L → Matrix (Fin N) (Fin k) ℝ}
    {x : Fin N → ℝ} :
    x ∈ unionOfSubspacesReal X ↔ ∃ i : Fin L, ∃ a : Fin k → ℝ, X i *ᵥ a = x := by
  simp [unionOfSubspacesReal]

/-- The finite subset $\{X_1, \dots, X_L\}$ of the Grassmannian `TauCeti.finiteGrassmannian 𝕜 k N`
determined by an $L$-tuple of $k$-dimensional subspaces. -/
def grassmannPointSet {𝕜 : Type*} [Field 𝕜] {k N L : ℕ}
    (X : Fin L → TauCeti.finiteGrassmannian 𝕜 k N) :
    Set (TauCeti.finiteGrassmannian 𝕜 k N) :=
  Set.range X

/-- Definitional expansion of `grassmannPointSet`. -/
theorem grassmannPointSet_def {𝕜 : Type*} [Field 𝕜] {k N L : ℕ}
    (X : Fin L → TauCeti.finiteGrassmannian 𝕜 k N) :
    grassmannPointSet X = Set.range X :=
  rfl

/-- A Grassmannian point belongs to `grassmannPointSet X` if and only if it is one of the indexed
subspaces $X_i$. -/
@[simp, grind =]
theorem mem_grassmannPointSet_iff {𝕜 : Type*} [Field 𝕜] {k N L : ℕ}
    {X : Fin L → TauCeti.finiteGrassmannian 𝕜 k N} {W : TauCeti.finiteGrassmannian 𝕜 k N} :
    W ∈ grassmannPointSet X ↔ ∃ i : Fin L, X i = W :=
  Set.mem_range

/-- Associates a full-column-rank real $N \times k$ matrix $X$ with the $k$-dimensional point of
`TauCeti.finiteGrassmannian ℝ k N` spanned by its columns. -/
def colMatrixToGrassmannReal {N k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ)
    (hX : LinearIndependent ℝ fun j : Fin k ↦ fun i : Fin N ↦ X i j) :
    TauCeti.finiteGrassmannian ℝ k N :=
  TauCeti.finiteGrassmannian.frameSpan ⟨fun j i ↦ X i j, hX⟩

/-- The underlying submodule of `colMatrixToGrassmannReal X hX` is `matrixColSpanReal X`. -/
@[simp, grind =]
theorem coe_colMatrixToGrassmannReal {N k : ℕ} (X : Matrix (Fin N) (Fin k) ℝ)
    (hX : LinearIndependent ℝ fun j : Fin k ↦ fun i : Fin N ↦ X i j) :
    (colMatrixToGrassmannReal X hX : Submodule ℝ (Fin N → ℝ)) = matrixColSpanReal X := by
  rw [colMatrixToGrassmannReal, TauCeti.finiteGrassmannian.coe_frameSpan,
    matrixColSpanReal_eq_span_cols]

/-- For a family of full-column-rank real $N \times k$ matrices, `unionOfSubspacesReal X` equals
the union of the corresponding Grassmannian subspaces. -/
theorem unionOfSubspacesReal_eq_iUnion_colMatrixToGrassmannReal {N k L : ℕ}
    (X : Fin L → Matrix (Fin N) (Fin k) ℝ)
    (hX : ∀ l : Fin L, LinearIndependent ℝ fun j : Fin k ↦ fun i : Fin N ↦ X l i j) :
    unionOfSubspacesReal X =
      ⋃ l : Fin L, ((colMatrixToGrassmannReal (X l) (hX l)).1 : Set (Fin N → ℝ)) := by
  simp [unionOfSubspacesReal]

/-- Every $L$-tuple of points in `TauCeti.finiteGrassmannian ℝ k N` is represented by a family of
full-column-rank $N \times k$ basis matrices whose column-space union equals $\bigcup_l W_l$. -/
theorem exists_fullColRankMatrices_of_grassmannFamily {N k L : ℕ}
    (W : Fin L → TauCeti.finiteGrassmannian ℝ k N) :
    ∃ (X : Fin L → Matrix (Fin N) (Fin k) ℝ)
      (hX : ∀ l : Fin L, LinearIndependent ℝ fun j : Fin k ↦ fun i : Fin N ↦ X l i j),
      (∀ l : Fin L, colMatrixToGrassmannReal (X l) (hX l) = W l) ∧
        unionOfSubspacesReal X = ⋃ l : Fin L, ((W l).1 : Set (Fin N → ℝ)) := by
  choose f hf using fun l ↦ TauCeti.finiteGrassmannian.frameSpan_surjective (W l)
  refine ⟨fun l ↦ Matrix.of fun i j ↦ (f l).1 j i, fun l ↦ ?_, fun l ↦ ?_, ?_⟩
  · simpa using (f l).2
  · simpa [colMatrixToGrassmannReal] using hf l
  · simp only [unionOfSubspacesReal, ← hf, TauCeti.finiteGrassmannian.coe_frameSpan,
      matrixColSpanReal_eq_span_cols, Matrix.of_apply]

/-- A subset $S \subseteq \mathbb{R}^N$ is the union of an $L$-tuple of $k$-dimensional subspaces
in `TauCeti.finiteGrassmannian ℝ k N` if and only if it is `unionOfSubspacesReal X` for a family of
full-column-rank $N \times k$ matrices $X$. -/
theorem exists_grassmannFamily_iUnion_eq_iff {N k L : ℕ} (S : Set (Fin N → ℝ)) :
    (∃ W : Fin L → TauCeti.finiteGrassmannian ℝ k N,
      S = ⋃ l : Fin L, ((W l).1 : Set (Fin N → ℝ))) ↔
      ∃ X : Fin L → Matrix (Fin N) (Fin k) ℝ,
        (∀ l : Fin L, LinearIndependent ℝ fun j : Fin k ↦ fun i : Fin N ↦ X l i j) ∧
          S = unionOfSubspacesReal X := by
  constructor
  · rintro ⟨W, rfl⟩
    obtain ⟨X, hX, -, hU⟩ := exists_fullColRankMatrices_of_grassmannFamily W
    exact ⟨X, hX, hU.symm⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨fun l ↦ colMatrixToGrassmannReal (X l) (hX l),
      unionOfSubspacesReal_eq_iUnion_colMatrixToGrassmannReal X hX⟩

/-! ### Complex Euclidean Column Spaces and Matrix Singular-Value Volume -/

/-- Private helper sending a $K \times d$ complex matrix to its $d$-tuple of columns in
`EuclideanSpace ℂ (Fin K)`. -/
private def euclideanCols {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    Fin d → EuclideanSpace ℂ (Fin K) :=
  fun j ↦ WithLp.toLp 2 (fun i : Fin K ↦ S i j)

private lemma linearIndependent_euclideanCols_iff {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    LinearIndependent ℂ (euclideanCols S) ↔
      LinearIndependent ℂ (fun j : Fin d ↦ fun i : Fin K ↦ S i j) := by
  let e : EuclideanSpace ℂ (Fin K) ≃ₗ[ℂ] (Fin K → ℂ) := WithLp.linearEquiv 2 ℂ (Fin K → ℂ)
  constructor
  · intro h
    have hm := h.map' e.toLinearMap e.ker
    have hfun : (e.toLinearMap ∘ euclideanCols S) = fun j i ↦ S i j := rfl
    rwa [hfun] at hm
  · intro h
    exact h.map' e.symm.toLinearMap e.symm.ker

private lemma gram_euclideanCols {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    Matrix.gram ℂ (euclideanCols S) = Sᴴ * S := by
  ext a b
  simp only [Matrix.gram_apply, euclideanCols, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]

/-- The complex Euclidean column space of $S \in \mathbb{C}^{K \times d}$, defined as the range of
`Matrix.toEuclideanLin S` inside `EuclideanSpace ℂ (Fin K)`. -/
def colSpanEuclidean {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin K)) :=
  LinearMap.range (Matrix.toEuclideanLin S)

/-- Definitional expansion of `colSpanEuclidean`. -/
theorem colSpanEuclidean_def {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    colSpanEuclidean S = LinearMap.range (Matrix.toEuclideanLin S) :=
  rfl

/-- Membership in `colSpanEuclidean S` holds if and only if $x$ is in the image of
`Matrix.toEuclideanLin S`. -/
@[simp, grind =]
theorem mem_colSpanEuclidean_iff {K d : ℕ} {S : Matrix (Fin K) (Fin d) ℂ}
    {x : EuclideanSpace ℂ (Fin K)} :
    x ∈ colSpanEuclidean S ↔ ∃ a : EuclideanSpace ℂ (Fin d), Matrix.toEuclideanLin S a = x :=
  LinearMap.mem_range

/-- The Euclidean column space `colSpanEuclidean S` equals the complex span of the columns of $S$
viewed in `EuclideanSpace ℂ (Fin K)`. -/
theorem colSpanEuclidean_eq_span_cols {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    colSpanEuclidean S =
      Submodule.span ℂ
        (Set.range fun j : Fin d ↦ (WithLp.toLp 2 (fun i : Fin K ↦ S i j) :
          EuclideanSpace ℂ (Fin K))) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have ha : Matrix.toEuclideanLin S a =
        ∑ j : Fin d, a j • (WithLp.toLp 2 (fun i : Fin K ↦ S i j) : EuclideanSpace ℂ (Fin K)) := by
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [ha]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro j
    change (WithLp.toLp 2 (fun i : Fin K ↦ S i j) : EuclideanSpace ℂ (Fin K)) ∈
      colSpanEuclidean S
    rw [mem_colSpanEuclidean_iff]
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    ext i
    simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

/-- If the columns of $S \in \mathbb{C}^{K \times d}$ are linearly independent over $\mathbb{C}$,
then `colSpanEuclidean S` has complex dimension $d$. -/
theorem finrank_colSpanEuclidean_of_linearIndependent {K d : ℕ} {S : Matrix (Fin K) (Fin d) ℂ}
    (hS : LinearIndependent ℂ fun j : Fin d ↦ fun i : Fin K ↦ S i j) :
    Module.finrank ℂ (colSpanEuclidean S) = d := by
  have hli : LinearIndependent ℂ
      (fun j : Fin d ↦ (WithLp.toLp 2 (fun i : Fin K ↦ S i j) : EuclideanSpace ℂ (Fin K))) :=
    (linearIndependent_euclideanCols_iff S).mpr hS
  rw [colSpanEuclidean_eq_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

/-- Right multiplication by an invertible $d \times d$ matrix preserves `colSpanEuclidean`. -/
theorem colSpanEuclidean_mul_right_of_isUnit_det {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A.det) :
    colSpanEuclidean (S * A) = colSpanEuclidean S := by
  have hcomp : Matrix.toEuclideanLin (S * A) =
      Matrix.toEuclideanLin S ∘ₗ (A.toEuclideanCLE hA.ne_zero).toLinearEquiv.toLinearMap := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [colSpanEuclidean_def, colSpanEuclidean_def, hcomp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]

/-- The $d$-dimensional singular-value volume $\mathrm{vol}_d(S) = \prod_{i=0}^{d-1} \sigma_i(S)$
of a complex $K \times d$ matrix $S$. -/
def matrixVol {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) : ℝ :=
  ∏ i ∈ Finset.range d, (Matrix.toEuclideanLin S).singularValues i

/-- Definitional expansion of `matrixVol`. -/
theorem matrixVol_def {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol S = ∏ i ∈ Finset.range d, (Matrix.toEuclideanLin S).singularValues i :=
  rfl

/-- Product expression for `matrixVol S` indexed over `Fin d`. -/
theorem matrixVol_eq_fin_prod {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol S = ∏ i : Fin d, (Matrix.toEuclideanLin S).singularValues i :=
  (Fin.prod_univ_eq_prod_range _ d).symm

/-- The singular-value volume `matrixVol S` coincides with the geometric Jacobian
`(Matrix.toEuclideanLin S).normDet`. -/
theorem matrixVol_eq_normDet {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol S = (Matrix.toEuclideanLin S).normDet := by
  rw [LinearMap.normDet_eq_prod_singularValues, finrank_euclideanSpace_fin, matrixVol_def]

/-- The matrix volume `matrixVol S` is always nonnegative. -/
theorem matrixVol_nonneg {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) : 0 ≤ matrixVol S := by
  rw [matrixVol_eq_normDet]
  exact LinearMap.normDet_nonneg _

/-- The squared matrix volume equals the real part of the Gram determinant
$\det(S^{\mathrm{H}} S)$. -/
theorem matrixVol_sq_eq_re_det_conjTranspose_mul {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol S ^ 2 = (Sᴴ * S).det.re := by
  have hsq : ((matrixVol S ^ 2 : ℝ) : ℂ) =
      ((Matrix.toEuclideanLin S).adjoint ∘ₗ Matrix.toEuclideanLin S).det := by
    rw [matrixVol_eq_normDet]
    exact (Matrix.toEuclideanLin S).normDet_sq
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hsq
  have hmul : Matrix.toEuclideanLin Sᴴ ∘ₗ Matrix.toEuclideanLin S =
      Matrix.toEuclideanLin (Sᴴ * S) := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul, LinearMap.det_toLpLin] at hsq
  have hre := congrArg Complex.re hsq
  simpa only [Complex.ofReal_re] using hre

/-- The matrix volume equals $\sqrt{\mathrm{Re}\,\det(S^{\mathrm{H}} S)}$. -/
theorem matrixVol_eq_sqrt_re_det {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol S = Real.sqrt (Sᴴ * S).det.re := by
  rw [← matrixVol_sq_eq_re_det_conjTranspose_mul, Real.sqrt_sq (matrixVol_nonneg S)]

/-- The matrix volume `matrixVol S` equals the norm of the exterior product of the columns of $S$
in $\bigwedge^d \mathbb{C}^K$. -/
theorem matrixVol_eq_norm_ιMulti {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol S =
      ‖exteriorPower.ιMulti ℂ d
        (fun j : Fin d ↦ (WithLp.toLp 2 (fun i : Fin K ↦ S i j) : EuclideanSpace ℂ (Fin K)))‖ := by
  refine (sq_eq_sq₀ (matrixVol_nonneg S) (norm_nonneg _)).1 ?_
  rw [matrixVol_sq_eq_re_det_conjTranspose_mul, exteriorPower.norm_ιMulti_sq_complex]
  change (Sᴴ * S).det.re = (Matrix.gram ℂ (euclideanCols S)).det.re
  rw [gram_euclideanCols]

/-- `matrixVol S` is strictly positive if and only if the columns of $S$ are linearly independent
over $\mathbb{C}$. -/
theorem matrixVol_pos_iff {K d : ℕ} {S : Matrix (Fin K) (Fin d) ℂ} :
    0 < matrixVol S ↔ LinearIndependent ℂ (fun j : Fin d ↦ fun i : Fin K ↦ S i j) := by
  have hpos : 0 < matrixVol S ↔ (Matrix.toEuclideanLin S).ker = ⊥ := by
    rw [matrixVol_eq_normDet, lt_iff_le_and_ne, and_iff_right (LinearMap.normDet_nonneg _),
      Ne, eq_comm, not_iff_comm, LinearMap.normDet_eq_zero_iff_ker_ne_bot, Ne, not_iff_not]
  rw [hpos, eq_bot_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hker g hg j
    have hx : WithLp.toLp 2 g ∈ (Matrix.toEuclideanLin S).ker := by
      rw [LinearMap.mem_ker]
      ext i
      have hi := congrFun hg i
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    have h0 : WithLp.toLp 2 g = 0 := (Submodule.mem_bot ℂ).mp (hker hx)
    exact congrFun (congrArg WithLp.ofLp h0) j
  · intro hli x hx
    rw [LinearMap.mem_ker] at hx
    have hg : ∑ j : Fin d, x.ofLp j • (fun i : Fin K ↦ S i j) = 0 := by
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hx) i
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    have h0 : x.ofLp = 0 := funext (hli x.ofLp hg)
    exact (Submodule.mem_bot ℂ).mpr (WithLp.ofLp_injective 2 h0)

/-- `matrixVol S` vanishes if and only if the columns of $S$ are linearly dependent over
$\mathbb{C}$. -/
@[simp, grind =]
theorem matrixVol_eq_zero_iff {K d : ℕ} {S : Matrix (Fin K) (Fin d) ℂ} :
    matrixVol S = 0 ↔ ¬ LinearIndependent ℂ (fun j : Fin d ↦ fun i : Fin K ↦ S i j) := by
  rw [← matrixVol_pos_iff]
  exact ⟨fun h hp ↦ (h ▸ hp).false, fun h ↦
    le_antisymm (not_lt.mp h) (matrixVol_nonneg S)⟩

/-- Right multiplication of $S \in \mathbb{C}^{K \times d}$ by $A \in \mathbb{C}^{d \times d}$
scales `matrixVol` by $\|\det A\|$. -/
theorem matrixVol_mul_right {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixVol (S * A) = matrixVol S * ‖A.det‖ := by
  have hcomp : Matrix.toEuclideanLin (S * A) =
      Matrix.toEuclideanLin S ∘ₗ Matrix.toEuclideanLin A := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [matrixVol_eq_normDet, matrixVol_eq_normDet, hcomp,
    LinearMap.normDet_comp_of_finrank_eq (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin S) rfl,
    LinearMap.normDet_eq_norm_det, LinearMap.det_toLpLin]

/-- Left multiplication by a unitary $K \times K$ matrix preserves `matrixVol`. -/
@[simp, grind =]
theorem matrixVol_unitary_mul_left {K d : ℕ} (U : Matrix.unitaryGroup (Fin K) ℂ)
    (S : Matrix (Fin K) (Fin d) ℂ) :
    matrixVol ((U : Matrix (Fin K) (Fin K) ℂ) * S) = matrixVol S := by
  simp only [matrixVol, Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary $d \times d$ matrix preserves `matrixVol`. -/
@[simp, grind =]
theorem matrixVol_mul_unitary_right {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixVol (S * (V : Matrix (Fin d) (Fin d) ℂ)) = matrixVol S := by
  simp only [matrixVol, Matrix.singularValues_toEuclideanLin_mul_unitary]

/-- An isometric frame matrix $S \in \mathbb{C}^{K \times d}$ satisfying $S^{\mathrm{H}} S = I_d$
has unit $d$-volume $\mathrm{vol}_d(S) = 1$. -/
theorem matrixVol_eq_one_of_conjTranspose_mul_self_eq_one {K d : ℕ}
    {S : Matrix (Fin K) (Fin d) ℂ} (hS : Sᴴ * S = 1) :
    matrixVol S = 1 := by
  rw [matrixVol_eq_sqrt_re_det, hS, Matrix.det_one, Complex.one_re, Real.sqrt_one]

/-- If $S^{\mathrm{H}} S = I_d$, then the columns of $S$ are linearly independent over
$\mathbb{C}$. -/
theorem linearIndependent_of_conjTranspose_mul_self_eq_one {K d : ℕ}
    {S : Matrix (Fin K) (Fin d) ℂ} (hS : Sᴴ * S = 1) :
    LinearIndependent ℂ (fun j : Fin d ↦ fun i : Fin K ↦ S i j) := by
  rw [← matrixVol_pos_iff, matrixVol_eq_one_of_conjTranspose_mul_self_eq_one hS]
  exact zero_lt_one

/-! ### Volume Cross-Correlation Function and Principal Angles -/

/-- Horizontal concatenation $[S_1, S_2] \in \mathbb{C}^{K \times (d_1 + d_2)}$ of two matrices
with $K$ rows. -/
def hcatMatrices {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) : Matrix (Fin K) (Fin (d₁ + d₂)) ℂ :=
  Matrix.of fun i j ↦ Fin.append (fun a ↦ S₁ i a) (fun b ↦ S₂ i b) j

/-- Definitional expansion of `hcatMatrices`. -/
theorem hcatMatrices_def {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    hcatMatrices S₁ S₂ = Matrix.of fun i j ↦ Fin.append (fun a ↦ S₁ i a) (fun b ↦ S₂ i b) j :=
  rfl

/-- Evaluating `hcatMatrices S₁ S₂` on a left column index returns the corresponding entry of
$S_1$. -/
@[simp, grind =]
theorem hcatMatrices_apply_castAdd {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) (i : Fin K) (a : Fin d₁) :
    hcatMatrices S₁ S₂ i (Fin.castAdd d₂ a) = S₁ i a := by
  simp [hcatMatrices]

/-- Evaluating `hcatMatrices S₁ S₂` on a right column index returns the corresponding entry of
$S_2$. -/
@[simp, grind =]
theorem hcatMatrices_apply_natAdd {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) (i : Fin K) (b : Fin d₂) :
    hcatMatrices S₁ S₂ i (Fin.natAdd d₁ b) = S₂ i b := by
  simp [hcatMatrices]

private lemma euclideanCols_hcatMatrices {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    euclideanCols (hcatMatrices S₁ S₂) = Fin.append (euclideanCols S₁) (euclideanCols S₂) := by
  funext j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · ext i
    simp [euclideanCols]
  · ext i
    simp [euclideanCols]

private lemma mul_hcatMatrices {K M d₁ d₂ : ℕ} (A : Matrix (Fin M) (Fin K) ℂ)
    (S₁ : Matrix (Fin K) (Fin d₁) ℂ) (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    A * hcatMatrices S₁ S₂ = hcatMatrices (A * S₁) (A * S₂) := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

/-- The volume cross-correlation function
$\mathrm{VCF}(S_1, S_2) = \mathrm{vol}_{d_1 + d_2}([S_1, S_2]) /
(\mathrm{vol}_{d_1}(S_1) \mathrm{vol}_{d_2}(S_2))$ of two complex matrices with $K$ rows. -/
def vcf {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ) (S₂ : Matrix (Fin K) (Fin d₂) ℂ) : ℝ :=
  matrixVol (hcatMatrices S₁ S₂) / (matrixVol S₁ * matrixVol S₂)

/-- Definitional expansion of `vcf`. -/
theorem vcf_def {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    vcf S₁ S₂ = matrixVol (hcatMatrices S₁ S₂) / (matrixVol S₁ * matrixVol S₂) :=
  rfl

/-- **Wedge-volume factorization**: for all $S_1 \in \mathbb{C}^{K \times d_1}$ and
$S_2 \in \mathbb{C}^{K \times d_2}$ (without rank assumptions), the concatenated volume factors as
$\mathrm{vol}_{d_1 + d_2}([S_1, S_2]) = \mathrm{vol}_{d_1}(S_1) \mathrm{vol}_{d_2}(S_2)
\sin\Upsilon(\mathrm{span}(S_1), \mathrm{span}(S_2))$. -/
theorem matrixVol_hcatMatrices_eq {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    matrixVol (hcatMatrices S₁ S₂) =
      matrixVol S₁ * matrixVol S₂ *
        (colSpanEuclidean S₁).sinDisjointness (colSpanEuclidean S₂) := by
  rw [matrixVol_eq_norm_ιMulti, matrixVol_eq_norm_ιMulti, matrixVol_eq_norm_ιMulti]
  change ‖exteriorPower.ιMulti ℂ (d₁ + d₂) (euclideanCols (hcatMatrices S₁ S₂))‖ =
    ‖exteriorPower.ιMulti ℂ d₁ (euclideanCols S₁)‖ *
      ‖exteriorPower.ιMulti ℂ d₂ (euclideanCols S₂)‖ * _
  rw [euclideanCols_hcatMatrices, exteriorPower.norm_ιMulti_append_complex,
    colSpanEuclidean_eq_span_cols, colSpanEuclidean_eq_span_cols]
  rfl

/-- For full-column-rank matrices $S_1$ and $S_2$, `vcf S₁ S₂` equals the subspace disjointness
factor `(colSpanEuclidean S₁).sinDisjointness (colSpanEuclidean S₂)`. -/
theorem vcf_eq_sinDisjointness {K d₁ d₂ : ℕ} {S₁ : Matrix (Fin K) (Fin d₁) ℂ}
    {S₂ : Matrix (Fin K) (Fin d₂) ℂ}
    (h₁ : LinearIndependent ℂ fun j : Fin d₁ ↦ fun i : Fin K ↦ S₁ i j)
    (h₂ : LinearIndependent ℂ fun j : Fin d₂ ↦ fun i : Fin K ↦ S₂ i j) :
    vcf S₁ S₂ = (colSpanEuclidean S₁).sinDisjointness (colSpanEuclidean S₂) := by
  have hv₁ : matrixVol S₁ ≠ 0 := (matrixVol_pos_iff.mpr h₁).ne'
  have hv₂ : matrixVol S₂ ≠ 0 := (matrixVol_pos_iff.mpr h₂).ne'
  rw [vcf_def, matrixVol_hcatMatrices_eq, mul_div_cancel_left₀ _ (mul_ne_zero hv₁ hv₂)]

/-- For full-column-rank matrices $S_1 \in \mathbb{C}^{K \times d_1}$ and
$S_2 \in \mathbb{C}^{K \times d_2}$, `vcf S₁ S₂` equals
$\prod_{i < \min(d_1, d_2)} \sqrt{1 - \cos^2 \theta_i}$ over the principal cosines of their
column spaces. -/
theorem vcf_eq_prod_principalCosines {K d₁ d₂ : ℕ} {S₁ : Matrix (Fin K) (Fin d₁) ℂ}
    {S₂ : Matrix (Fin K) (Fin d₂) ℂ}
    (h₁ : LinearIndependent ℂ fun j : Fin d₁ ↦ fun i : Fin K ↦ S₁ i j)
    (h₂ : LinearIndependent ℂ fun j : Fin d₂ ↦ fun i : Fin K ↦ S₂ i j) :
    vcf S₁ S₂ =
      ∏ i ∈ Finset.range (min d₁ d₂),
        √(1 - (colSpanEuclidean S₁).principalCosines (colSpanEuclidean S₂) i ^ 2) := by
  rw [vcf_eq_sinDisjointness h₁ h₂, Submodule.sinDisjointness_eq_prod_principalCosines,
    finrank_colSpanEuclidean_of_linearIndependent h₁,
    finrank_colSpanEuclidean_of_linearIndependent h₂]

/-- For full-column-rank matrices $S_1 \in \mathbb{C}^{K \times d_1}$ and
$S_2 \in \mathbb{C}^{K \times d_2}$, `vcf S₁ S₂` equals the product of the sines of the arccosines
of the $\min(d_1, d_2)$ principal cosines between their column spaces. -/
theorem vcf_eq_prod_sin_arccos_principalCosines {K d₁ d₂ : ℕ} {S₁ : Matrix (Fin K) (Fin d₁) ℂ}
    {S₂ : Matrix (Fin K) (Fin d₂) ℂ}
    (h₁ : LinearIndependent ℂ fun j : Fin d₁ ↦ fun i : Fin K ↦ S₁ i j)
    (h₂ : LinearIndependent ℂ fun j : Fin d₂ ↦ fun i : Fin K ↦ S₂ i j) :
    vcf S₁ S₂ =
      ∏ i ∈ Finset.range (min d₁ d₂),
        Real.sin
          (Real.arccos ((colSpanEuclidean S₁).principalCosines (colSpanEuclidean S₂) i)) := by
  rw [vcf_eq_prod_principalCosines h₁ h₂]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.sin_arccos _).symm

/-- **Equal-dimension principal-angle product formula**: for full-column-rank matrices
$S_1, S_2 \in \mathbb{C}^{K \times s}$, `vcf S₁ S₂` equals $\prod_{i=0}^{s-1} \sin \theta_i$ over
the $s$ principal angles between their column spaces. -/
theorem vcf_eq_prod_sin_principalAngles {K s : ℕ} {S₁ S₂ : Matrix (Fin K) (Fin s) ℂ}
    (h₁ : LinearIndependent ℂ fun j : Fin s ↦ fun i : Fin K ↦ S₁ i j)
    (h₂ : LinearIndependent ℂ fun j : Fin s ↦ fun i : Fin K ↦ S₂ i j) :
    vcf S₁ S₂ =
      ∏ i ∈ Finset.range s,
        Real.sin ((colSpanEuclidean S₁).principalAngles (colSpanEuclidean S₂) i) := by
  rw [vcf_eq_sinDisjointness h₁ h₂, Submodule.sinDisjointness_eq_prod_principalSines,
    finrank_colSpanEuclidean_of_linearIndependent h₁]
  exact Finset.prod_congr rfl fun i _ ↦ (Submodule.sin_principalAngles _ _ i).symm

/-- **Right $\mathrm{GL}$-invariance of the VCF**: right-multiplying $S_1$ and $S_2$ by invertible
square matrices leaves `vcf S₁ S₂` unchanged (even when $S_1$ or $S_2$ is rank-deficient). -/
theorem vcf_mul_right_isUnit {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) {A₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {A₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hA₁ : IsUnit A₁.det) (hA₂ : IsUnit A₂.det) :
    vcf (S₁ * A₁) (S₂ * A₂) = vcf S₁ S₂ := by
  rw [vcf_def, vcf_def, matrixVol_hcatMatrices_eq, matrixVol_hcatMatrices_eq,
    colSpanEuclidean_mul_right_of_isUnit_det S₁ hA₁,
    colSpanEuclidean_mul_right_of_isUnit_det S₂ hA₂,
    matrixVol_mul_right, matrixVol_mul_right]
  by_cases hm : matrixVol S₁ * matrixVol S₂ = 0
  · have hm' : matrixVol S₁ * ‖A₁.det‖ * (matrixVol S₂ * ‖A₂.det‖) = 0 := by
      calc matrixVol S₁ * ‖A₁.det‖ * (matrixVol S₂ * ‖A₂.det‖)
          = (matrixVol S₁ * matrixVol S₂) * (‖A₁.det‖ * ‖A₂.det‖) := by ring
        _ = 0 := by rw [hm, zero_mul]
    simp [hm, hm']
  · have hc : ‖A₁.det‖ * ‖A₂.det‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hA₁.ne_zero) (norm_ne_zero_iff.mpr hA₂.ne_zero)
    have hm' : matrixVol S₁ * ‖A₁.det‖ * (matrixVol S₂ * ‖A₂.det‖) ≠ 0 := by
      rw [show matrixVol S₁ * ‖A₁.det‖ * (matrixVol S₂ * ‖A₂.det‖) =
          (matrixVol S₁ * matrixVol S₂) * (‖A₁.det‖ * ‖A₂.det‖) by ring]
      exact mul_ne_zero hm hc
    rw [mul_div_cancel_left₀ _ hm', mul_div_cancel_left₀ _ hm]

/-- Left multiplication of both arguments by an ambient unitary matrix preserves `vcf`. -/
@[simp, grind =]
theorem vcf_unitary_mul_left {K d₁ d₂ : ℕ} (U : Matrix.unitaryGroup (Fin K) ℂ)
    (S₁ : Matrix (Fin K) (Fin d₁) ℂ) (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    vcf ((U : Matrix (Fin K) (Fin K) ℂ) * S₁) ((U : Matrix (Fin K) (Fin K) ℂ) * S₂) =
      vcf S₁ S₂ := by
  rw [vcf_def, ← mul_hcatMatrices, matrixVol_unitary_mul_left, matrixVol_unitary_mul_left,
    matrixVol_unitary_mul_left, ← vcf_def]

/-- **Symmetry of `vcf`** for arbitrary matrices $S_1 \in \mathbb{C}^{K \times d_1}$ and
$S_2 \in \mathbb{C}^{K \times d_2}$ without rank or equal-dimension hypotheses. -/
theorem vcf_comm {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    vcf S₁ S₂ = vcf S₂ S₁ := by
  rw [vcf_def, vcf_def, matrixVol_hcatMatrices_eq, matrixVol_hcatMatrices_eq,
    mul_comm (matrixVol S₁) (matrixVol S₂),
    (colSpanEuclidean S₁).sinDisjointness_comm (colSpanEuclidean S₂)]

/-- `vcf S₁ S₂` is always nonnegative. -/
theorem vcf_nonneg {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    0 ≤ vcf S₁ S₂ :=
  div_nonneg (matrixVol_nonneg _) (mul_nonneg (matrixVol_nonneg _) (matrixVol_nonneg _))

/-- `vcf S₁ S₂` is always bounded above by $1$. -/
theorem vcf_le_one {K d₁ d₂ : ℕ} (S₁ : Matrix (Fin K) (Fin d₁) ℂ)
    (S₂ : Matrix (Fin K) (Fin d₂) ℂ) :
    vcf S₁ S₂ ≤ 1 := by
  rw [vcf_def, matrixVol_hcatMatrices_eq]
  by_cases hm : matrixVol S₁ * matrixVol S₂ = 0
  · simp [hm]
  · rw [mul_div_cancel_left₀ _ hm]
    exact (colSpanEuclidean S₁).sinDisjointness_le_one (colSpanEuclidean S₂)

/-- For full-column-rank matrices $S_1$ and $S_2$, `vcf S₁ S₂ = 0` if and only if their column
spaces intersect nontrivially. -/
theorem vcf_eq_zero_iff {K d₁ d₂ : ℕ} {S₁ : Matrix (Fin K) (Fin d₁) ℂ}
    {S₂ : Matrix (Fin K) (Fin d₂) ℂ}
    (h₁ : LinearIndependent ℂ fun j : Fin d₁ ↦ fun i : Fin K ↦ S₁ i j)
    (h₂ : LinearIndependent ℂ fun j : Fin d₂ ↦ fun i : Fin K ↦ S₂ i j) :
    vcf S₁ S₂ = 0 ↔ colSpanEuclidean S₁ ⊓ colSpanEuclidean S₂ ≠ ⊥ := by
  rw [vcf_eq_sinDisjointness h₁ h₂, Submodule.sinDisjointness_eq_zero_iff]

/-- The self-VCF of a full-column-rank matrix $S \in \mathbb{C}^{K \times d}$ with $d > 0$ is
$0$. -/
theorem vcf_self_eq_zero {K d : ℕ} {S : Matrix (Fin K) (Fin d) ℂ} (hd : 0 < d)
    (hS : LinearIndependent ℂ fun j : Fin d ↦ fun i : Fin K ↦ S i j) :
    vcf S S = 0 := by
  rw [vcf_eq_sinDisjointness hS hS]
  exact (colSpanEuclidean S).sinDisjointness_self_of_finrank_pos
    (by rwa [finrank_colSpanEuclidean_of_linearIndependent hS])

/-- For full-column-rank matrices $S_1$ and $S_2$, `vcf S₁ S₂ = 1` if and only if their column
spaces are mutually orthogonal. -/
theorem vcf_eq_one_iff {K d₁ d₂ : ℕ} {S₁ : Matrix (Fin K) (Fin d₁) ℂ}
    {S₂ : Matrix (Fin K) (Fin d₂) ℂ}
    (h₁ : LinearIndependent ℂ fun j : Fin d₁ ↦ fun i : Fin K ↦ S₁ i j)
    (h₂ : LinearIndependent ℂ fun j : Fin d₂ ↦ fun i : Fin K ↦ S₂ i j) :
    vcf S₁ S₂ = 1 ↔ colSpanEuclidean S₁ ⟂ colSpanEuclidean S₂ := by
  rw [vcf_eq_sinDisjointness h₁ h₂, Submodule.sinDisjointness_eq_one_iff]

/-! ### Orthonormal-Basis VCF Formula and Truncated-Volume Counterexample -/

/-- **Orthonormal-basis VCF reduction**: for orthonormal frame matrices
$U_1, U_2 \in \mathbb{C}^{K \times s}$ satisfying $U_1^{\mathrm{H}} U_1 = I_s$ and
$U_2^{\mathrm{H}} U_2 = I_s$, the VCF reduces to the $2s$-dimensional volume
`matrixVol (hcatMatrices U₁ U₂)` of the $K \times (s + s)$ concatenated matrix $[U_1, U_2]$. -/
theorem vcf_orthonormal_eq_matrixVol_hcatMatrices {K s : ℕ}
    {U₁ U₂ : Matrix (Fin K) (Fin s) ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    vcf U₁ U₂ = matrixVol (hcatMatrices U₁ U₂) := by
  rw [vcf_def, matrixVol_eq_one_of_conjTranspose_mul_self_eq_one hU₁,
    matrixVol_eq_one_of_conjTranspose_mul_self_eq_one hU₂, mul_one, div_one]

/-- The product $\prod_{l=0}^{s-1} \sigma_l(S)$ of the first $s$ singular values of a matrix
$S \in \mathbb{C}^{K \times d}$ (corresponding to the literal subscript $s$ when applied to a
$K \times 2s$ concatenated matrix). -/
def printedTruncatedVol (s : ℕ) {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) : ℝ :=
  ∏ l ∈ Finset.range s, (Matrix.toEuclideanLin S).singularValues l

/-- Definitional expansion of `printedTruncatedVol`. -/
theorem printedTruncatedVol_def (s : ℕ) {K d : ℕ} (S : Matrix (Fin K) (Fin d) ℂ) :
    printedTruncatedVol s S = ∏ l ∈ Finset.range s, (Matrix.toEuclideanLin S).singularValues l :=
  rfl

/-- Concrete $4 \times 1$ unit-norm dominant eigenvector matrix
$\mathbf{U}_{1,1} = \frac{1}{2}[1, 1, 1, 1]^{\mathrm{T}} \in \mathbb{C}^{4 \times 1}$ ($M = N = 2$,
$K = MN = 4$, $s = 1$). -/
def errata2UnitBasis : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℂ)

/-- Concrete $4 \times 4$ Toeplitz Hermitian positive definite covariance matrix
$3 I_4 + \mathbf{1}_4 \mathbf{1}_4^{\mathrm{T}} \in \mathbb{C}^{4 \times 4}$ whose unique dominant
eigenvalue is $7$ with normalized eigenvector `errata2UnitBasis`. -/
def errata2THPDMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + Matrix.of fun _ _ ↦ (1 : ℂ)

/-- `errata2THPDMatrix` is constant along every diagonal, i.e., Toeplitz. -/
theorem errata2THPDMatrix_toeplitz (i j i' j' : Fin 4)
    (h : (i : ℤ) - j = (i' : ℤ) - j') :
    errata2THPDMatrix i j = errata2THPDMatrix i' j' := by
  have hij : (i = j) ↔ (i' = j') := by
    simp only [Fin.ext_iff]
    omega
  simp only [errata2THPDMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases heq : i = j
  · have heq' : i' = j' := hij.mp heq
    simp [heq, heq']
  · have heq' : i' ≠ j' := mt hij.mpr heq
    simp [heq, heq']

/-- `errata2THPDMatrix` is Hermitian positive definite (`Matrix.PosDef`). -/
theorem errata2THPDMatrix_posDef : errata2THPDMatrix.PosDef := by
  have hsmul : ((3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    simp [Complex.real_smul]
  have h3 : ((3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).PosDef := by
    rw [hsmul]
    exact (Matrix.PosDef.one (n := Fin 4) (R := ℂ)).smul (by norm_num)
  have hall : (Matrix.of fun _ _ : Fin 4 ↦ (1 : ℂ)) =
      (4 : ℝ) • (errata2UnitBasis * errata2UnitBasisᴴ) := by
    ext i j
    simp [errata2UnitBasis, Matrix.mul_apply, Complex.real_smul]
    norm_num
  have hpsd : (Matrix.of fun _ _ : Fin 4 ↦ (1 : ℂ)).PosSemidef := by
    rw [hall]
    exact (Matrix.posSemidef_self_mul_conjTranspose errata2UnitBasis).smul (by norm_num)
  exact h3.add_posSemidef hpsd

/-- `errata2UnitBasis` is an eigenvector of `errata2THPDMatrix` for the largest eigenvalue $7$. -/
theorem errata2THPDMatrix_mul_errata2UnitBasis :
    errata2THPDMatrix * errata2UnitBasis = (7 : ℂ) • errata2UnitBasis := by
  ext i j
  fin_cases j
  fin_cases i <;>
    · simp [errata2THPDMatrix, errata2UnitBasis, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply]
      norm_num

/-- `errata2UnitBasis` has orthonormal columns (`errata2UnitBasisᴴ * errata2UnitBasis = 1`). -/
theorem errata2UnitBasis_conjTranspose_mul_self :
    errata2UnitBasisᴴ * errata2UnitBasis = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [errata2UnitBasis, Matrix.mul_apply]
  norm_num

/-- `errata2UnitBasis` has unit $1$-volume. -/
theorem matrixVol_errata2UnitBasis : matrixVol errata2UnitBasis = 1 :=
  matrixVol_eq_one_of_conjTranspose_mul_self_eq_one errata2UnitBasis_conjTranspose_mul_self

/-- The self-VCF of `errata2UnitBasis` vanishes, as does the $2$-volume of
`hcatMatrices errata2UnitBasis errata2UnitBasis`. -/
theorem vcf_errata2UnitBasis_self :
    vcf errata2UnitBasis errata2UnitBasis = 0 ∧
      matrixVol (hcatMatrices errata2UnitBasis errata2UnitBasis) = 0 := by
  have hvcf : vcf errata2UnitBasis errata2UnitBasis = 0 :=
    vcf_self_eq_zero Nat.one_pos
      (linearIndependent_of_conjTranspose_mul_self_eq_one errata2UnitBasis_conjTranspose_mul_self)
  refine ⟨hvcf, ?_⟩
  rw [← vcf_orthonormal_eq_matrixVol_hcatMatrices errata2UnitBasis_conjTranspose_mul_self
    errata2UnitBasis_conjTranspose_mul_self]
  exact hvcf

/-- Evaluating the truncated $1$-singular-value product `printedTruncatedVol 1` on the $4 \times 2$
concatenated matrix `[errata2UnitBasis, errata2UnitBasis]` yields $\sqrt{2}$. -/
theorem printedTruncatedVol_errata2UnitBasis_self :
    printedTruncatedVol 1 (hcatMatrices errata2UnitBasis errata2UnitBasis) = Real.sqrt 2 := by
  have hM : ∀ i j, hcatMatrices errata2UnitBasis errata2UnitBasis i j = (1 / 2 : ℂ) :=
    fun i j ↦ Fin.addCases
      (fun a ↦ by
        rw [hcatMatrices_apply_castAdd]
        simp [errata2UnitBasis])
      (fun b ↦ by
        rw [hcatMatrices_apply_natAdd]
        simp [errata2UnitBasis]) j
  set M : Matrix (Fin 4) (Fin (1 + 1)) ℂ := hcatMatrices errata2UnitBasis errata2UnitBasis
  rw [printedTruncatedVol_def, Finset.prod_range_one]
  set A := Matrix.toEuclideanLin M
  apply le_antisymm
  · refine LinearMap.singularValues_le_of_norm_apply_le (Real.sqrt_nonneg 2) (fun x ↦ ?_) 0
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]
    have hx (i : Fin 4) : A x i = (1 / 2 : ℂ) * (x 0 + x 1) := by
      simp [A, M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM, mul_add]
    have hterm (i : Fin 4) : ‖A x i‖ ^ 2 = (1 / 4 : ℝ) * ‖x 0 + x 1‖ ^ 2 := by
      rw [hx i, norm_mul]
      norm_num
      ring
    simp only [hterm]
    have htri : ‖x 0 + x 1‖ ≤ ‖x 0‖ + ‖x 1‖ := norm_add_le (x 0) (x 1)
    have hcs : (‖x 0‖ + ‖x 1‖) ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
    have hsq_add : ‖x 0 + x 1‖ ^ 2 ≤ (‖x 0‖ + ‖x 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith
  · rw [← A.norm_toContinuousLinearMap_eq_singularValues_zero]
    let v : EuclideanSpace ℂ (Fin (1 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt zero_le_two]
      simp [v]
      norm_num
    have hAv_norm : ‖A.toContinuousLinearMap v‖ = 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp ?_
      change ‖A v‖ ^ 2 = 2 ^ 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hcoord (i : Fin 4) : A v i = 1 := by
        simp [A, M, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hM]
      simp [hcoord]
      norm_num
    have hle := A.toContinuousLinearMap.le_opNorm v
    rw [hAv_norm, hv_norm] at hle
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hmul : Real.sqrt 2 * Real.sqrt 2 ≤ Real.sqrt 2 * ‖A.toContinuousLinearMap‖ := by
      calc Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        _ ≤ ‖A.toContinuousLinearMap‖ * Real.sqrt 2 := hle
        _ = Real.sqrt 2 * ‖A.toContinuousLinearMap‖ := mul_comm _ _
    exact (mul_le_mul_iff_right₀ hsqrt_pos).mp hmul

/-- **Counterexample witness for the truncated-singular-value print**: for the normalized dominant
eigenvector `errata2UnitBasis` of the $4 \times 4$ Toeplitz Hermitian positive definite matrix
`errata2THPDMatrix` ($M = N = 2$, $s = 1$), `errata2UnitBasis` is orthonormal, its true self-VCF
and $2s$-volume vanish, whereas the $s$-truncated singular-value product equals $\sqrt{2} > 1$ and
therefore differs from `vcf errata2UnitBasis errata2UnitBasis`. -/
theorem errata2_printedTruncatedVol_ne_vcf_witness :
    errata2THPDMatrix.PosDef ∧
      errata2THPDMatrix * errata2UnitBasis = (7 : ℂ) • errata2UnitBasis ∧
      errata2UnitBasisᴴ * errata2UnitBasis = 1 ∧
      matrixVol errata2UnitBasis = 1 ∧
      vcf errata2UnitBasis errata2UnitBasis = 0 ∧
      matrixVol (hcatMatrices errata2UnitBasis errata2UnitBasis) = 0 ∧
      printedTruncatedVol 1 (hcatMatrices errata2UnitBasis errata2UnitBasis) = Real.sqrt 2 ∧
      1 < printedTruncatedVol 1 (hcatMatrices errata2UnitBasis errata2UnitBasis) ∧
      printedTruncatedVol 1 (hcatMatrices errata2UnitBasis errata2UnitBasis) ≠
        vcf errata2UnitBasis errata2UnitBasis := by
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  refine ⟨errata2THPDMatrix_posDef, errata2THPDMatrix_mul_errata2UnitBasis,
    errata2UnitBasis_conjTranspose_mul_self, matrixVol_errata2UnitBasis,
    vcf_errata2UnitBasis_self.1, vcf_errata2UnitBasis_self.2,
    printedTruncatedVol_errata2UnitBasis_self, ?_, ?_⟩
  · rwa [printedTruncatedVol_errata2UnitBasis_self]
  · rw [printedTruncatedVol_errata2UnitBasis_self, vcf_errata2UnitBasis_self.1]
    exact (zero_lt_one.trans hgt).ne'

/-! ### Induced Grassmannian VCF, Continuity, and Global Minimizer Existence -/

/-- Transports a point $W$ of `TauCeti.finiteGrassmannian ℂ s K` (an $s$-dimensional subspace of
`Fin K → ℂ`) to the corresponding $s$-dimensional subspace of `EuclideanSpace ℂ (Fin K)`. -/
def grassmannToEuclideanSubmodule {K s : ℕ} (W : TauCeti.finiteGrassmannian ℂ s K) :
    Submodule ℂ (EuclideanSpace ℂ (Fin K)) :=
  W.1.map (WithLp.linearEquiv 2 ℂ (Fin K → ℂ)).symm.toLinearMap

/-- Definitional expansion of `grassmannToEuclideanSubmodule`. -/
theorem grassmannToEuclideanSubmodule_def {K s : ℕ} (W : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannToEuclideanSubmodule W =
      W.1.map (WithLp.linearEquiv 2 ℂ (Fin K → ℂ)).symm.toLinearMap :=
  rfl

/-- Membership in `grassmannToEuclideanSubmodule W` holds if and only if `x.ofLp` belongs to
$W$. -/
@[simp, grind =]
theorem mem_grassmannToEuclideanSubmodule_iff {K s : ℕ} {W : TauCeti.finiteGrassmannian ℂ s K}
    {x : EuclideanSpace ℂ (Fin K)} :
    x ∈ grassmannToEuclideanSubmodule W ↔ x.ofLp ∈ W.1 := by
  let e : (Fin K → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin K) :=
    (WithLp.linearEquiv 2 ℂ (Fin K → ℂ)).symm
  rw [grassmannToEuclideanSubmodule_def]
  change x ∈ W.1.map e.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  rfl

/-- `grassmannToEuclideanSubmodule` is injective. -/
theorem grassmannToEuclideanSubmodule_injective {K s : ℕ} :
    Function.Injective (grassmannToEuclideanSubmodule (K := K) (s := s)) := by
  intro W₁ W₂ h
  apply Subtype.ext
  ext y
  have hy := (mem_grassmannToEuclideanSubmodule_iff (W := W₁) (x := WithLp.toLp 2 y)).symm.trans <|
    (by rw [h] : WithLp.toLp 2 y ∈ grassmannToEuclideanSubmodule W₁ ↔
      WithLp.toLp 2 y ∈ grassmannToEuclideanSubmodule W₂).trans
      (mem_grassmannToEuclideanSubmodule_iff (W := W₂) (x := WithLp.toLp 2 y))
  simpa using hy

/-- The complex dimension of `grassmannToEuclideanSubmodule W` is $s$. -/
@[simp]
theorem finrank_grassmannToEuclideanSubmodule {K s : ℕ} (W : TauCeti.finiteGrassmannian ℂ s K) :
    Module.finrank ℂ (grassmannToEuclideanSubmodule W) = s := by
  rw [grassmannToEuclideanSubmodule_def, LinearEquiv.finrank_map_eq, W.2]

/-- Converts a full-rank $s$-frame $f$ in `Fin K → ℂ` into the $K \times s$ column matrix whose
$j$-th column is $f_j$. -/
def frameToColMatrix {K s : ℕ} (f : TauCeti.finiteFullRankFrame ℂ s K) :
    Matrix (Fin K) (Fin s) ℂ :=
  Matrix.of fun k j ↦ f.1 j k

/-- Entrywise evaluation of `frameToColMatrix`. -/
@[simp, grind =]
theorem frameToColMatrix_apply {K s : ℕ} (f : TauCeti.finiteFullRankFrame ℂ s K)
    (k : Fin K) (j : Fin s) :
    frameToColMatrix f k j = f.1 j k :=
  rfl

/-- The columns of `frameToColMatrix f` are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_frameToColMatrix {K s : ℕ} (f : TauCeti.finiteFullRankFrame ℂ s K) :
    LinearIndependent ℂ fun j : Fin s ↦ fun k : Fin K ↦ frameToColMatrix f k j :=
  f.2

/-- The Euclidean column space of `frameToColMatrix f` coincides with
`grassmannToEuclideanSubmodule (frameSpan f)`. -/
theorem colSpanEuclidean_frameToColMatrix {K s : ℕ} (f : TauCeti.finiteFullRankFrame ℂ s K) :
    colSpanEuclidean (frameToColMatrix f) =
      grassmannToEuclideanSubmodule (TauCeti.finiteGrassmannian.frameSpan f) := by
  rw [grassmannToEuclideanSubmodule_def, TauCeti.finiteGrassmannian.coe_frameSpan,
    Submodule.map_span, ← Set.range_comp, colSpanEuclidean_eq_span_cols]
  rfl

/-- For an orthonormal frame $f$, `frameToColMatrix f.toFullRankFrame` satisfies
$U^{\mathrm{H}} U = I_s$. -/
theorem conjTranspose_mul_self_frameToColMatrix_toFullRankFrame {K s : ℕ}
    (f : TauCeti.finiteOrthonormalFrame ℂ s K) :
    (frameToColMatrix f.toFullRankFrame)ᴴ * frameToColMatrix f.toFullRankFrame = 1 := by
  rw [← gram_euclideanCols]
  have hcols : euclideanCols (frameToColMatrix f.toFullRankFrame) =
      fun j : Fin s ↦ (WithLp.toLp 2 (f.1 j) : EuclideanSpace ℂ (Fin K)) := by
    funext j
    ext k
    simp [euclideanCols]
  rw [hcols]
  exact Matrix.gram_eq_one_iff_orthonormal.mpr f.2

/-- The well-defined volume cross-correlation function $\mathrm{VCF}_G(W_1, W_2)$ on the complex
Grassmannian `TauCeti.finiteGrassmannian ℂ s K`. -/
def grassmannVCF {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) : ℝ :=
  (grassmannToEuclideanSubmodule W₁).sinDisjointness (grassmannToEuclideanSubmodule W₂)

/-- Definitional expansion of `grassmannVCF`. -/
theorem grassmannVCF_def {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W₁ W₂ =
      (grassmannToEuclideanSubmodule W₁).sinDisjointness (grassmannToEuclideanSubmodule W₂) :=
  rfl

/-- Evaluating `grassmannVCF` on the spans of two full-rank frames recovers the matrix `vcf` of
their column matrices. -/
theorem grassmannVCF_frameSpan {K s : ℕ} (f₁ f₂ : TauCeti.finiteFullRankFrame ℂ s K) :
    grassmannVCF (TauCeti.finiteGrassmannian.frameSpan f₁)
        (TauCeti.finiteGrassmannian.frameSpan f₂) =
      vcf (frameToColMatrix f₁) (frameToColMatrix f₂) := by
  rw [vcf_eq_sinDisjointness (linearIndependent_frameToColMatrix f₁)
      (linearIndependent_frameToColMatrix f₂),
    colSpanEuclidean_frameToColMatrix, colSpanEuclidean_frameToColMatrix, grassmannVCF_def]

/-- Principal-angle product formula for `grassmannVCF`. -/
theorem grassmannVCF_eq_prod_sin_principalAngles {K s : ℕ}
    (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W₁ W₂ =
      ∏ i ∈ Finset.range s,
        Real.sin
          ((grassmannToEuclideanSubmodule W₁).principalAngles
            (grassmannToEuclideanSubmodule W₂) i) := by
  rw [grassmannVCF_def, Submodule.sinDisjointness_eq_prod_principalSines,
    finrank_grassmannToEuclideanSubmodule]
  exact Finset.prod_congr rfl fun i _ ↦ (Submodule.sin_principalAngles _ _ i).symm

/-- `grassmannVCF` is symmetric. -/
theorem grassmannVCF_comm {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W₁ W₂ = grassmannVCF W₂ W₁ :=
  (grassmannToEuclideanSubmodule W₁).sinDisjointness_comm (grassmannToEuclideanSubmodule W₂)

/-- `grassmannVCF` is nonnegative. -/
theorem grassmannVCF_nonneg {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    0 ≤ grassmannVCF W₁ W₂ :=
  (grassmannToEuclideanSubmodule W₁).sinDisjointness_nonneg (grassmannToEuclideanSubmodule W₂)

/-- `grassmannVCF` is bounded above by $1$. -/
theorem grassmannVCF_le_one {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W₁ W₂ ≤ 1 :=
  (grassmannToEuclideanSubmodule W₁).sinDisjointness_le_one (grassmannToEuclideanSubmodule W₂)

/-- For positive subspace rank $s > 0$, `grassmannVCF W W = 0`. -/
theorem grassmannVCF_self_of_pos {K s : ℕ} (hs : 0 < s) (W : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W W = 0 :=
  (grassmannToEuclideanSubmodule W).sinDisjointness_self_of_finrank_pos
    (by rwa [finrank_grassmannToEuclideanSubmodule])

/-- `grassmannVCF W₁ W₂ = 0` if and only if $W_1 \cap W_2 \ne \{0\}$. -/
theorem grassmannVCF_eq_zero_iff {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W₁ W₂ = 0 ↔ W₁.1 ⊓ W₂.1 ≠ ⊥ := by
  rw [grassmannVCF_def, Submodule.sinDisjointness_eq_zero_iff, Ne, Ne, not_iff_not,
    eq_bot_iff, eq_bot_iff]
  constructor
  · intro h y hy
    have hmem : WithLp.toLp 2 y ∈
        grassmannToEuclideanSubmodule W₁ ⊓ grassmannToEuclideanSubmodule W₂ :=
      ⟨mem_grassmannToEuclideanSubmodule_iff.mpr hy.1,
        mem_grassmannToEuclideanSubmodule_iff.mpr hy.2⟩
    have h0 : WithLp.toLp 2 y = 0 := (Submodule.mem_bot ℂ).mp (h hmem)
    exact (Submodule.mem_bot ℂ).mpr (by simpa using congrArg WithLp.ofLp h0)
  · intro h x hx
    have hy : x.ofLp ∈ W₁.1 ⊓ W₂.1 :=
      ⟨mem_grassmannToEuclideanSubmodule_iff.mp hx.1,
        mem_grassmannToEuclideanSubmodule_iff.mp hx.2⟩
    have h0 : x.ofLp = 0 := (Submodule.mem_bot ℂ).mp (h hy)
    exact (Submodule.mem_bot ℂ).mpr (WithLp.ofLp_injective 2 h0)

/-- `grassmannVCF W₁ W₂ = 1` if and only if the Euclidean realizations of $W_1$ and $W_2$ are
orthogonal. -/
theorem grassmannVCF_eq_one_iff {K s : ℕ} (W₁ W₂ : TauCeti.finiteGrassmannian ℂ s K) :
    grassmannVCF W₁ W₂ = 1 ↔
      grassmannToEuclideanSubmodule W₁ ⟂ grassmannToEuclideanSubmodule W₂ := by
  rw [grassmannVCF_def, Submodule.sinDisjointness_eq_one_iff]

private lemma continuous_frameToColMatrix_orthonormal {K s : ℕ} :
    Continuous fun f : TauCeti.finiteOrthonormalFrame ℂ s K ↦
      frameToColMatrix f.toFullRankFrame := by
  refine continuous_matrix fun k j ↦ ?_
  have hfun : (fun f : TauCeti.finiteOrthonormalFrame ℂ s K ↦
      frameToColMatrix f.toFullRankFrame k j) = fun f ↦ f.1 j k := by
    funext f
    rw [frameToColMatrix_apply]
    exact congrFun (congrFun (TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame f) j) k
  rw [hfun]
  exact (continuous_apply k).comp ((continuous_apply j).comp continuous_subtype_val)

private lemma continuous_hcatMatrices {K d₁ d₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {g₁ : X → Matrix (Fin K) (Fin d₁) ℂ} {g₂ : X → Matrix (Fin K) (Fin d₂) ℂ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous fun x ↦ hcatMatrices (g₁ x) (g₂ x) := by
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · have hfun : (fun x ↦ hcatMatrices (g₁ x) (g₂ x) i (Fin.castAdd d₂ a)) =
        fun x ↦ g₁ x i a := funext fun x ↦ hcatMatrices_apply_castAdd _ _ i a
    rw [hfun]
    exact (continuous_apply_apply i a).comp hg₁
  · have hfun : (fun x ↦ hcatMatrices (g₁ x) (g₂ x) i (Fin.natAdd d₁ b)) =
        fun x ↦ g₂ x i b := funext fun x ↦ hcatMatrices_apply_natAdd _ _ i b
    rw [hfun]
    exact (continuous_apply_apply i b).comp hg₂

private lemma continuous_matrixVol {K d : ℕ} :
    Continuous (matrixVol : Matrix (Fin K) (Fin d) ℂ → ℝ) := by
  have heq : (matrixVol : Matrix (Fin K) (Fin d) ℂ → ℝ) =
      fun S ↦ Real.sqrt (Sᴴ * S).det.re :=
    funext matrixVol_eq_sqrt_re_det
  rw [heq]
  have hct : Continuous fun S : Matrix (Fin K) (Fin d) ℂ ↦ Sᴴ * S :=
    (continuous_id.matrix_conjTranspose).matrix_mul continuous_id
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp hct.matrix_det)

/-- For each fixed subspace $W_0$, `W ↦ grassmannVCF W₀ W` is continuous on
`TauCeti.finiteGrassmannian ℂ s K`. -/
@[fun_prop]
theorem continuous_grassmannVCF_right {K s : ℕ} (W₀ : TauCeti.finiteGrassmannian ℂ s K) :
    Continuous fun W : TauCeti.finiteGrassmannian ℂ s K ↦ grassmannVCF W₀ W := by
  obtain ⟨f₀, rfl⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective W₀
  rw [TauCeti.finiteGrassmannian.isQuotientMap_frameSpan_toFullRankFrame.continuous_iff]
  have hfun : ((fun W ↦ grassmannVCF (TauCeti.finiteGrassmannian.frameSpan f₀.toFullRankFrame) W) ∘
        fun f : TauCeti.finiteOrthonormalFrame ℂ s K ↦
          TauCeti.finiteGrassmannian.frameSpan f.toFullRankFrame) =
      fun f : TauCeti.finiteOrthonormalFrame ℂ s K ↦
        matrixVol (hcatMatrices (frameToColMatrix f₀.toFullRankFrame)
          (frameToColMatrix f.toFullRankFrame)) := by
    funext f
    rw [Function.comp_apply, grassmannVCF_frameSpan,
      vcf_orthonormal_eq_matrixVol_hcatMatrices
        (conjTranspose_mul_self_frameToColMatrix_toFullRankFrame f₀)
        (conjTranspose_mul_self_frameToColMatrix_toFullRankFrame f)]
  rw [hfun]
  exact continuous_matrixVol.comp
    (continuous_hcatMatrices continuous_const continuous_frameToColMatrix_orthonormal)

/-- For each fixed subspace $W_0$, `W ↦ grassmannVCF W W₀` is continuous on
`TauCeti.finiteGrassmannian ℂ s K`. -/
@[fun_prop]
theorem continuous_grassmannVCF_left {K s : ℕ} (W₀ : TauCeti.finiteGrassmannian ℂ s K) :
    Continuous fun W : TauCeti.finiteGrassmannian ℂ s K ↦ grassmannVCF W W₀ := by
  simpa only [grassmannVCF_comm _ W₀] using continuous_grassmannVCF_right W₀

/-- The weighted Grassmann VCF clutter covariance subspace objective
$J(W) = \sum_{q=1}^Q w_q\,\mathrm{VCF}_G(W_q, W)$ on `TauCeti.finiteGrassmannian ℂ s K`. -/
def gvcfObjective {K s Q : ℕ} (w : Fin Q → ℝ)
    (Wq : Fin Q → TauCeti.finiteGrassmannian ℂ s K)
    (W : TauCeti.finiteGrassmannian ℂ s K) : ℝ :=
  ∑ q : Fin Q, w q * grassmannVCF (Wq q) W

/-- Definitional expansion of `gvcfObjective`. -/
theorem gvcfObjective_def {K s Q : ℕ} (w : Fin Q → ℝ)
    (Wq : Fin Q → TauCeti.finiteGrassmannian ℂ s K)
    (W : TauCeti.finiteGrassmannian ℂ s K) :
    gvcfObjective w Wq W = ∑ q : Fin Q, w q * grassmannVCF (Wq q) W :=
  rfl

/-- When the training weights $w_q$ are nonnegative, `gvcfObjective w Wq W` is nonnegative. -/
theorem gvcfObjective_nonneg {K s Q : ℕ} {w : Fin Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (Wq : Fin Q → TauCeti.finiteGrassmannian ℂ s K)
    (W : TauCeti.finiteGrassmannian ℂ s K) :
    0 ≤ gvcfObjective w Wq W :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (grassmannVCF_nonneg (Wq q) W)

/-- When the training weights satisfy $w_q \ge 0$ and $\sum_q w_q = 1$, `gvcfObjective w Wq W` lies
in $[0, 1]$. -/
theorem gvcfObjective_le_one {K s Q : ℕ} {w : Fin Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hsum : ∑ q : Fin Q, w q = 1)
    (Wq : Fin Q → TauCeti.finiteGrassmannian ℂ s K)
    (W : TauCeti.finiteGrassmannian ℂ s K) :
    gvcfObjective w Wq W ≤ 1 := by
  calc gvcfObjective w Wq W
      ≤ ∑ q : Fin Q, w q * 1 :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (grassmannVCF_le_one (Wq q) W) (hw q)
    _ = 1 := by simpa using hsum

/-- The weighted Grassmann VCF objective `gvcfObjective w Wq` is continuous on
`TauCeti.finiteGrassmannian ℂ s K`. -/
@[fun_prop]
theorem continuous_gvcfObjective {K s Q : ℕ} (w : Fin Q → ℝ)
    (Wq : Fin Q → TauCeti.finiteGrassmannian ℂ s K) :
    Continuous (gvcfObjective w Wq) :=
  continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_grassmannVCF_right (Wq q))

/-- **Existence of a global minimizer for the weighted Grassmann VCF objective**: whenever
$s \le K$, the objective `gvcfObjective w Wq` attains its global minimum on the compact Grassmann
manifold `TauCeti.finiteGrassmannian ℂ s K`. -/
theorem exists_isMinOn_gvcfObjective {K s Q : ℕ} (hs : s ≤ K) (w : Fin Q → ℝ)
    (Wq : Fin Q → TauCeti.finiteGrassmannian ℂ s K) :
    ∃ W_opt : TauCeti.finiteGrassmannian ℂ s K,
      ∀ W : TauCeti.finiteGrassmannian ℂ s K,
        gvcfObjective w Wq W_opt ≤ gvcfObjective w Wq W := by
  have hne : (Set.univ : Set (TauCeti.finiteGrassmannian ℂ s K)).Nonempty := by
    have : Nonempty (TauCeti.finiteGrassmannian ℂ s K) :=
      TauCeti.finiteGrassmannian.nonempty_iff_le.mpr hs
    exact Set.univ_nonempty
  obtain ⟨W_opt, -, hmin⟩ := isCompact_univ.exists_isMinOn hne
    (continuous_gvcfObjective w Wq).continuousOn
  exact ⟨W_opt, isMinOn_univ_iff.mp hmin⟩

end Papers.arxiv_2501_03255
