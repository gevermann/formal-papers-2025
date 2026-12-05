module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Core Definitions for GPS Localization and Euclidean Distance Matrices

This module formalizes the geometric, matrix-theoretic, and optimization objects studied in
A. Y. Alfakih, *"A Note on Global Positioning System (GPS) and Euclidean Distance Matrices"*
(`arXiv:2507.04358v1`), under standard Lean axioms.

Given `n` satellites at positions `p : Fin n → EuclideanSpace ℝ (Fin r)` affinely spanning `ℝ^r`
with centroid at the origin, their pairwise squared Euclidean distances form an `n × n` Euclidean
distance matrix (EDM) `D` of embedding dimension `r`. Noisy squared pseudorange measurements
`dm : EuclideanSpace ℝ (Fin n)` from a receiver induce an EDM completion and projection problem:
find `y : EuclideanSpace ℝ (Fin n)` closest to `dm` in Euclidean norm such that the bordered
`(n + 1) × (n + 1)` matrix `augmentedEDM D y` remains an EDM of embedding dimension `r`, and
recover the receiver position `q : EuclideanSpace ℝ (Fin r)`.

## Main declarations

- `Papers.«arxiv-2507.04358».onesVec`, `Papers.«arxiv-2507.04358».onesEuclidean`: the all-ones
  vector in `Fin n → ℝ` and in `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2507.04358».distMatrix`, `Papers.«arxiv-2507.04358».IsEDM`,
  `Papers.«arxiv-2507.04358».IsEDMOfEmbeddingDim`: pairwise squared-distance matrices, Euclidean
  distance matrix predicate, and affine embedding dimension predicate.
- `Papers.«arxiv-2507.04358».centeringMatrix`, `Papers.«arxiv-2507.04358».embeddingDim`:
  orthogonal centering projector `J = I - (1/n) e eᵀ` and Schoenberg–Young–Householder rank
  formula for the embedding dimension.
- `Papers.«arxiv-2507.04358».configMatrix`, `Papers.«arxiv-2507.04358».IsCenteredSpanningConfig`,
  `Papers.«arxiv-2507.04358».gramMatrix`: satellite configuration matrix `P`, origin-centered
  affinely spanning hypothesis, and Gram matrix `B = P Pᵀ`.
- `Papers.«arxiv-2507.04358».helmertOrthogonal`, `Papers.«arxiv-2507.04358».IsHelmertSubmatrix`,
  `Papers.«arxiv-2507.04358».stdHelmertSubmatrix`,
  `Papers.«arxiv-2507.04358».isHelmertSubmatrix_stdHelmertSubmatrix`,
  `Papers.«arxiv-2507.04358».projectedGram`: Helmert orthogonal completions `Q = [e/√n  V]`,
  explicit classical Helmert submatrix witness for every `n ≥ 1`, and projected Gram matrix
  `X = -(1/2) Vᵀ D V`.
- `Papers.«arxiv-2507.04358».augmentedEDM`, `Papers.«arxiv-2507.04358».edmBorderMatrix`,
  `Papers.«arxiv-2507.04358».galeSpace`, `Papers.«arxiv-2507.04358».IsGaleMatrix`: bordered
  `(n + 1) × (n + 1)` matrix, Schoenberg border matrix `d eᵀ + e dᵀ - D`, Gale null space, and
  Gale basis matrices.
- `Papers.«arxiv-2507.04358».IsSelfConsistent`, `Papers.«arxiv-2507.04358».IsFaulty`,
  `Papers.«arxiv-2507.04358».helmertBorderRaw`, `Papers.«arxiv-2507.04358».helmertBorderMatrix`,
  `Papers.«arxiv-2507.04358».kappa`: pseudorange self-consistency and faultiness, Helmert-congruent
  `(1 + (n - 1)) × (1 + (n - 1))` border matrices, and the quadratic functional `κ_n(y)`.
- `Papers.«arxiv-2507.04358».gpsObjective`, `Papers.«arxiv-2507.04358».IsOptimalGPS`,
  `Papers.«arxiv-2507.04358».nlpObjective`, `Papers.«arxiv-2507.04358».IsOptimalNLP`,
  `Papers.«arxiv-2507.04358».IsOptimalBorderGPS`: primary EDM-constrained, unconstrained nonlinear
  least-squares, and PSD-rank-constrained GPS optimization formulations.
- `Papers.«arxiv-2507.04358».IsOptimalKappa4`, `Papers.«arxiv-2507.04358».IsPinvSpectralBasis4`,
  `Papers.«arxiv-2507.04358».spectralCoeff4`, `Papers.«arxiv-2507.04358».IsOptimalSpectral4`,
  `Papers.«arxiv-2507.04358».lagrangian4`, `Papers.«arxiv-2507.04358».kktX4`,
  `Papers.«arxiv-2507.04358».secularH4`, `Papers.«arxiv-2507.04358».secularG4Matrix`,
  `Papers.«arxiv-2507.04358».secularG4`, `Papers.«arxiv-2507.04358».optimalY4`: four-satellite
  spectral QCQP reduction, Lagrangian, KKT primal map, secular function `g(λ)`, and optimal range
  recovery.
- `Papers.«arxiv-2507.04358».IsProjectedGramEigenbasis`,
  `Papers.«arxiv-2507.04358».IsOptimalGaleKappa`, `Papers.«arxiv-2507.04358».quarticObjective`,
  `Papers.«arxiv-2507.04358».IsOptimalQuartic`, `Papers.«arxiv-2507.04358».quarticOptimalY`,
  `Papers.«arxiv-2507.04358».qcqpObjective5`, `Papers.«arxiv-2507.04358».IsOptimalQCQP5`,
  `Papers.«arxiv-2507.04358».IsGramSpectralBasis3`, `Papers.«arxiv-2507.04358».kktX`,
  `Papers.«arxiv-2507.04358».kktS`, `Papers.«arxiv-2507.04358».secularW`,
  `Papers.«arxiv-2507.04358».secularHPrime`, `Papers.«arxiv-2507.04358».secularFMatrix`,
  `Papers.«arxiv-2507.04358».secularF`, `Papers.«arxiv-2507.04358».optimalY5`: multi-satellite
  (`n ≥ 5`) Gale-constrained, unconstrained quartic, and spectral QCQP formulations together with
  secular function `f(λ)` and optimal range recovery.
- `Papers.«arxiv-2507.04358».receiverPos`: closed-form linear estimator recovering the receiver
  position `q` from the optimal squared-distance vector `y*`.

## Source correspondence

All declarations correspond to `gps.tex` (`arXiv:2507.04358v1`):
- Eq. `\label{defD}`, `\label{prob1}`, `\label{nlp}`: `distMatrix`, `gpsObjective`,
  `IsOptimalGPS`, `nlpObjective`, `IsOptimalNLP`.
- Eq. `\label{defP}`, `\label{pe}`, `\label{defVQ}`, `\label{defB}`, `\label{BD}`, `\label{defZ}`:
  `configMatrix`, `IsCenteredSpanningConfig`, `helmertOrthogonal`, `IsHelmertSubmatrix`,
  `stdHelmertSubmatrix`, `projectedGram`, `gramMatrix`, `centeringMatrix`, `embeddingDim`,
  `augmentedEDM`, `edmBorderMatrix`, `galeSpace`, `IsGaleMatrix`.
- Eq. `\label{np1EDM}`, `\label{matX}`, `\label{mat1}`, `\label{mat2}`, `\label{prob11}`,
  `\label{defk}`: `IsSelfConsistent`, `IsFaulty`, `helmertBorderRaw`, `helmertBorderMatrix`,
  `IsOptimalBorderGPS`, `kappa`.
- Eq. `\label{prob3}`, `\label{prob4}`, `\label{xlam}` and Section 3.1: `IsOptimalKappa4`,
  `IsPinvSpectralBasis4`, `spectralCoeff4`, `IsOptimalSpectral4`, `lagrangian4`, `kktX4`,
  `secularH4`, `secularG4Matrix`, `secularG4`, `optimalY4`.
- Eq. `\label{mat1n}`, `\label{prob3n}`, `\label{prob4n}`, `\label{prob5n}`, `\label{newx}`,
  `\label{news}` and Section 4: `IsProjectedGramEigenbasis`, `IsOptimalGaleKappa`,
  `quarticObjective`, `IsOptimalQuartic`, `quarticOptimalY`, `qcqpObjective5`, `IsOptimalQCQP5`,
  `IsGramSpectralBasis3`, `kktX`, `kktS`, `secularW`, `secularHPrime`, `secularFMatrix`,
  `secularF`, `optimalY5`.
- Eq. `\label{feq1}` and Section 5: `receiverPos`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

/-! ### All-ones vectors, centering matrix, and Euclidean distance matrices -/

/-- The all-ones coordinate vector `e : Fin n → ℝ` with every entry equal to `1`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl
/-- Every coordinate of `onesVec n` equals `1`. -/
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- The dot product of `onesVec n` with itself equals `(n : ℝ)`. -/
@[simp] theorem dotProduct_onesVec_self (n : ℕ) :
    dotProduct (onesVec n) (onesVec n) = (n : ℝ) := by
  simp [dotProduct]

/-- Left dot product with `onesVec n` sums the entries of a vector. -/
theorem dotProduct_onesVec_left {n : ℕ} (v : Fin n → ℝ) :
    dotProduct (onesVec n) v = ∑ i : Fin n, v i := by
  simp [dotProduct]

/-- Right dot product with `onesVec n` sums the entries of a vector. -/
theorem dotProduct_onesVec_right {n : ℕ} (v : Fin n → ℝ) :
    dotProduct v (onesVec n) = ∑ i : Fin n, v i := by
  simp [dotProduct]

/-- The all-ones vector `e` equipped with the Euclidean `L²` norm on `Fin n`. -/
def onesEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (onesVec n)
/-- Definitional unfolding of `onesEuclidean`. -/
theorem onesEuclidean_def (n : ℕ) : onesEuclidean n = WithLp.toLp 2 (onesVec n) := by rfl
/-- Underlying coordinate function of `onesEuclidean n`. -/
@[simp, grind =] theorem ofLp_onesEuclidean (n : ℕ) :
    (onesEuclidean n).ofLp = onesVec n := by rfl
/-- Coordinate evaluation of `onesEuclidean n` at index `i`. -/
theorem onesEuclidean_apply (n : ℕ) (i : Fin n) : onesEuclidean n i = 1 := by rfl

/-- The squared Euclidean norm of `onesEuclidean n` equals `(n : ℝ)`. -/
@[simp] theorem norm_sq_onesEuclidean (n : ℕ) : ‖onesEuclidean n‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp

/-- The pairwise squared Euclidean distance matrix `D_{ij} = ‖p_i - p_j‖²` generated by a family
of points `p : ι → EuclideanSpace ℝ (Fin r)`. -/
noncomputable def distMatrix {ι : Type*} {r : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin r)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2
/-- Definitional unfolding of `distMatrix`. -/
theorem distMatrix_def {ι : Type*} {r : ℕ} (p : ι → EuclideanSpace ℝ (Fin r)) :
    distMatrix p = Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2 := by rfl
/-- Entry `(i, j)` of `distMatrix p` is the squared Euclidean distance `‖p i - p j‖ ^ 2`. -/
@[simp, grind =] theorem distMatrix_apply {ι : Type*} {r : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin r)) (i j : ι) :
    distMatrix p i j = ‖p i - p j‖ ^ 2 := by rfl

/-- Every diagonal entry of `distMatrix p` vanishes. -/
theorem distMatrix_apply_self {ι : Type*} {r : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin r)) (i : ι) : distMatrix p i i = 0 := by
  simp

/-- Every pairwise squared-distance matrix `distMatrix p` is symmetric. -/
theorem isSymm_distMatrix {ι : Type*} {r : ℕ} (p : ι → EuclideanSpace ℝ (Fin r)) :
    (distMatrix p).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- Every entry of `distMatrix p` is nonnegative. -/
theorem distMatrix_nonneg {ι : Type*} {r : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin r)) (i j : ι) : 0 ≤ distMatrix p i j := by
  simp only [distMatrix_apply]
  positivity

/-- A square matrix `D : Matrix ι ι ℝ` is a Euclidean distance matrix (EDM) if its entries arise
as pairwise squared Euclidean distances `‖p_i - p_j‖²` of points in some Euclidean space `ℝ^m`. -/
def IsEDM {ι : Type*} (D : Matrix ι ι ℝ) : Prop :=
  ∃ (m : ℕ) (p : ι → EuclideanSpace ℝ (Fin m)), D = distMatrix p
/-- Characterization of `IsEDM D` via generating points in `EuclideanSpace ℝ (Fin m)`. -/
@[simp, grind =] theorem isEDM_iff {ι : Type*} {D : Matrix ι ι ℝ} :
    IsEDM D ↔ ∃ (m : ℕ) (p : ι → EuclideanSpace ℝ (Fin m)), D = distMatrix p := by rfl

/-- A matrix `D : Matrix ι ι ℝ` is a Euclidean distance matrix of embedding dimension `r` if it
is generated by points `p : ι → EuclideanSpace ℝ (Fin m)` whose affine span has dimension `r`
(measured by `Module.finrank ℝ (vectorSpan ℝ (Set.range p))`). -/
def IsEDMOfEmbeddingDim {ι : Type*} (D : Matrix ι ι ℝ) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (p : ι → EuclideanSpace ℝ (Fin m)),
    D = distMatrix p ∧ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = r
/-- Characterization of `IsEDMOfEmbeddingDim D r` by generating points of affine dimension `r`. -/
@[simp, grind =] theorem isEDMOfEmbeddingDim_iff {ι : Type*} {D : Matrix ι ι ℝ} {r : ℕ} :
    IsEDMOfEmbeddingDim D r ↔
      ∃ (m : ℕ) (p : ι → EuclideanSpace ℝ (Fin m)),
        D = distMatrix p ∧ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = r := by rfl

/-- Every EDM of embedding dimension `r` is an EDM. -/
theorem IsEDMOfEmbeddingDim.isEDM {ι : Type*} {D : Matrix ι ι ℝ} {r : ℕ}
    (h : IsEDMOfEmbeddingDim D r) : IsEDM D := by
  rcases h with ⟨m, p, rfl, -⟩
  exact ⟨m, p, rfl⟩

/-- The `n × n` orthogonal centering matrix `J = I - (1 / n) e eᵀ`. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (1 / (n : ℝ)) • Matrix.vecMulVec (onesVec n) (onesVec n)
/-- Definitional unfolding of `centeringMatrix`. -/
theorem centeringMatrix_def (n : ℕ) :
    centeringMatrix n = 1 - (1 / (n : ℝ)) • Matrix.vecMulVec (onesVec n) (onesVec n) := by rfl

/-- Entry `(i, j)` of `centeringMatrix n`. -/
theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j - 1 / (n : ℝ) := by
  simp [centeringMatrix_def, Matrix.vecMulVec_apply]

/-- The centering matrix `centeringMatrix n` is symmetric. -/
theorem isSymm_centeringMatrix (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j
  simp [centeringMatrix_apply, Matrix.one_apply, eq_comm]

/-- For `0 < n`, `centeringMatrix n` annihilates `onesVec n`. -/
theorem centeringMatrix_mulVec_onesVec {n : ℕ} (hn : 0 < n) :
    centeringMatrix n *ᵥ onesVec n = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i
  simp [centeringMatrix_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hnR]

/-- The centering matrix `centeringMatrix n` is idempotent for every `n : ℕ`. -/
theorem centeringMatrix_mul_self (n : ℕ) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact Fin.elim0 i
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    ext i j
    simp only [Matrix.mul_apply, centeringMatrix_apply, Matrix.one_apply]
    have hsum :
        ∑ k : Fin n,
          ((if i = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) *
            ((if k = j then (1 : ℝ) else 0) - 1 / (n : ℝ)) =
          (if i = j then (1 : ℝ) else 0) - 2 * (1 / (n : ℝ)) +
            (n : ℝ) * ((1 / (n : ℝ)) * (1 / (n : ℝ))) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      simp
      ring
    rw [hsum]
    field_simp [hnR]
    ring

/-- Algebraic embedding dimension `rank(-(1/2) J D J)` associated with an `n × n` matrix `D`. -/
noncomputable def embeddingDim {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (- (1 / 2 : ℝ) • (centeringMatrix n * D * centeringMatrix n)).rank
/-- Definitional unfolding of `embeddingDim`. -/
theorem embeddingDim_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    embeddingDim D = (- (1 / 2 : ℝ) • (centeringMatrix n * D * centeringMatrix n)).rank := by rfl

/-! ### Configuration matrix, Gram matrix, Helmert submatrices, border matrices, and Gale space -/

/-- The `n × r` configuration matrix `P` whose `i`-th row consists of the coordinates of `p i`. -/
def configMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (p i).ofLp j
/-- Definitional unfolding of `configMatrix`. -/
theorem configMatrix_def {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    configMatrix p = Matrix.of fun i j ↦ (p i).ofLp j := by rfl
/-- Entry `(i, j)` of `configMatrix p` is the `j`-th coordinate of `p i`. -/
@[simp, grind =] theorem configMatrix_apply {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (i : Fin n) (j : Fin r) :
    configMatrix p i j = (p i).ofLp j := by rfl

/-- Action of `(configMatrix p)ᵀ` on a weight vector `v : Fin n → ℝ` at coordinate `j`. -/
theorem mulVec_configMatrix_transpose {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (v : Fin n → ℝ) (j : Fin r) :
    ((configMatrix p)ᵀ *ᵥ v) j = ∑ i : Fin n, (p i).ofLp j * v i := by
  simp [Matrix.mulVec, dotProduct]

/-- Entry `(i, j)` of `configMatrix p * (configMatrix p)ᵀ` equals `⟪p i, p j⟫`. -/
theorem configMatrix_mul_transpose_apply {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (i j : Fin n) :
    (configMatrix p * (configMatrix p)ᵀ) i j = ⟪p i, p j⟫ := by
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- A point configuration `p : Fin n → EuclideanSpace ℝ (Fin r)` is origin-centered and affinely
spanning if its affine span is `⊤` and `(configMatrix p)ᵀ *ᵥ e = 0`. -/
def IsCenteredSpanningConfig {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) : Prop :=
  affineSpan ℝ (Set.range p) = ⊤ ∧ (configMatrix p)ᵀ *ᵥ onesVec n = 0
/-- Characterization of `IsCenteredSpanningConfig p` by full affine span and zero centroid sum. -/
@[simp, grind =] theorem isCenteredSpanningConfig_iff {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} :
    IsCenteredSpanningConfig p ↔
      affineSpan ℝ (Set.range p) = ⊤ ∧ (configMatrix p)ᵀ *ᵥ onesVec n = 0 := by rfl

/-- The `n × n` Gram matrix `B = P Pᵀ` of a configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`. -/
def gramMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) : Matrix (Fin n) (Fin n) ℝ :=
  configMatrix p * (configMatrix p)ᵀ
/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    gramMatrix p = configMatrix p * (configMatrix p)ᵀ := by rfl
/-- Entry `(i, j)` of `gramMatrix p` equals the real inner product `⟪p i, p j⟫`. -/
@[simp, grind =] theorem gramMatrix_apply {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (i j : Fin n) :
    gramMatrix p i j = ⟪p i, p j⟫ :=
  configMatrix_mul_transpose_apply p i j

/-- Diagonal entry `i` of `gramMatrix p` equals the squared Euclidean norm `‖p i‖ ^ 2`. -/
theorem diag_gramMatrix_apply {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    Matrix.diag (gramMatrix p) i = ‖p i‖ ^ 2 := by
  simp

/-- Every Gram matrix `gramMatrix p` is symmetric. -/
theorem isSymm_gramMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    (gramMatrix p).IsSymm := by
  rw [gramMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every Gram matrix `gramMatrix p` is positive semidefinite. -/
theorem posSemidef_gramMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    (gramMatrix p).PosSemidef := by
  rw [gramMatrix_def]
  exact Matrix.posSemidef_self_mul_conjTranspose (configMatrix p)

/-- The `n × (1 + (n - 1))` matrix `Q = [e / √n  V]` formed by adjoining the normalized all-ones
column to `V : Matrix (Fin n) (Fin (n - 1)) ℝ`. -/
noncomputable def helmertOrthogonal {n : ℕ} (V : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    Matrix (Fin n) (Fin 1 ⊕ Fin (n - 1)) ℝ :=
  Matrix.fromCols (Matrix.replicateCol (Fin 1) ((1 / √(n : ℝ)) • onesVec n)) V
/-- Definitional unfolding of `helmertOrthogonal`. -/
theorem helmertOrthogonal_def {n : ℕ} (V : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    helmertOrthogonal V =
      Matrix.fromCols (Matrix.replicateCol (Fin 1) ((1 / √(n : ℝ)) • onesVec n)) V := by rfl
/-- Left block column of `helmertOrthogonal V` equals `1 / √n`. -/
@[simp, grind =] theorem helmertOrthogonal_apply_inl {n : ℕ}
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (i : Fin n) (j : Fin 1) :
    helmertOrthogonal V i (Sum.inl j) = 1 / √(n : ℝ) := by
  simp [helmertOrthogonal_def]
/-- Right block columns of `helmertOrthogonal V` agree with `V`. -/
@[simp, grind =] theorem helmertOrthogonal_apply_inr {n : ℕ}
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (i : Fin n) (j : Fin (n - 1)) :
    helmertOrthogonal V i (Sum.inr j) = V i j := by rfl

/-- `V : Matrix (Fin n) (Fin (n - 1)) ℝ` is a Helmert submatrix if `1 ≤ n` and the augmented
matrix `helmertOrthogonal V = [e / √n  V]` is two-sided orthogonal. -/
def IsHelmertSubmatrix {n : ℕ} (V : Matrix (Fin n) (Fin (n - 1)) ℝ) : Prop :=
  1 ≤ n ∧ (helmertOrthogonal V)ᵀ * helmertOrthogonal V = 1 ∧
    helmertOrthogonal V * (helmertOrthogonal V)ᵀ = 1
/-- Characterization of `IsHelmertSubmatrix V` by `1 ≤ n` and orthogonality of
`helmertOrthogonal V`. -/
@[simp, grind =] theorem isHelmertSubmatrix_iff {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ} :
    IsHelmertSubmatrix V ↔
      1 ≤ n ∧ (helmertOrthogonal V)ᵀ * helmertOrthogonal V = 1 ∧
        helmertOrthogonal V * (helmertOrthogonal V)ᵀ = 1 := by rfl

/-- Columns of a Helmert submatrix `V` are orthonormal: `Vᵀ * V = 1`. -/
theorem IsHelmertSubmatrix.transpose_mul_self {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) : Vᵀ * V = 1 := by
  ext j₁ j₂
  have h := congr_fun (congr_fun hV.2.1 (Sum.inr j₁)) (Sum.inr j₂)
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Columns of a Helmert submatrix `V` are orthogonal to the all-ones vector: `Vᵀ *ᵥ e = 0`. -/
theorem IsHelmertSubmatrix.transpose_mulVec_onesVec {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) : Vᵀ *ᵥ onesVec n = 0 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hV.1
  have hnsqrt : (1 / √(n : ℝ)) ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr hnpos)
  ext j
  have h := congr_fun (congr_fun hV.2.1 (Sum.inr j)) (Sum.inl 0)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inr,
    helmertOrthogonal_apply_inl, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
    ← Finset.sum_mul] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, onesVec_apply, mul_one,
    Pi.zero_apply]
  exact (mul_eq_zero.mp h).resolve_right hnsqrt

/-- Outer product of a Helmert submatrix `V` equals the centering matrix: `V * Vᵀ = J`. -/
theorem IsHelmertSubmatrix.mul_transpose {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) : V * Vᵀ = centeringMatrix n := by
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  ext i₁ i₂
  have h := congr_fun (congr_fun hV.2.2 i₁) i₂
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.transpose_apply,
    helmertOrthogonal_apply_inl, helmertOrthogonal_apply_inr] at h
  have hsq : (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = 1 / (n : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hnpos]
  rw [centeringMatrix_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  linarith [h, hsq]

/-- Explicit classical `n × (n - 1)` Helmert submatrix whose `j`-th column averages the first
`j + 1` coordinates against the `(j + 2)`-th coordinate. -/
noncomputable def stdHelmertSubmatrix (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then 1 / √(((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
    else if i.1 = j.1 + 1 then - ((j.1 : ℝ) + 1) / √(((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
    else 0
/-- Definitional unfolding of `stdHelmertSubmatrix`. -/
theorem stdHelmertSubmatrix_def (n : ℕ) :
    stdHelmertSubmatrix n =
      Matrix.of fun i j ↦
        if i.1 ≤ j.1 then 1 / √(((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
        else if i.1 = j.1 + 1 then - ((j.1 : ℝ) + 1) / √(((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
        else 0 := by rfl
/-- Entry `(i, j)` of `stdHelmertSubmatrix n`. -/
theorem stdHelmertSubmatrix_apply (n : ℕ) (i : Fin n) (j : Fin (n - 1)) :
    stdHelmertSubmatrix n i j =
      if i.1 ≤ j.1 then 1 / √(((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
      else if i.1 = j.1 + 1 then - ((j.1 : ℝ) + 1) / √(((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
      else 0 := by rfl

private noncomputable def helmertEntry (j i : ℕ) : ℝ :=
  if i ≤ j then 1 / √(((j : ℝ) + 1) * ((j : ℝ) + 2))
  else if i = j + 1 then - ((j : ℝ) + 1) / √(((j : ℝ) + 1) * ((j : ℝ) + 2))
  else 0

private theorem helmertEntry_eq_zero_of_lt {j i : ℕ} (h : j + 1 < i) :
    helmertEntry j i = 0 := by
  unfold helmertEntry
  split_ifs <;> first | rfl | omega

private theorem sum_range_helmertEntry (j : ℕ) :
    ∑ i ∈ Finset.range (j + 2), helmertEntry j i = 0 := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range (j + 1), helmertEntry j i =
      ((j : ℝ) + 1) * (1 / √(((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
    have hconst : ∀ i ∈ Finset.range (j + 1),
        helmertEntry j i = 1 / √(((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      unfold helmertEntry
      split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  have h2 : helmertEntry j (j + 1) =
      - ((j : ℝ) + 1) / √(((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    unfold helmertEntry
    split_ifs <;> first | rfl | omega
  rw [h1, h2]
  ring

private theorem sum_range_helmertEntry_sq (j : ℕ) :
    ∑ i ∈ Finset.range (j + 2), helmertEntry j i * helmertEntry j i = 1 := by
  set d : ℝ := ((j : ℝ) + 1) * ((j : ℝ) + 2)
  have hd_pos : 0 < d := by positivity
  have hsqrt_sq : √d * √d = d := Real.mul_self_sqrt hd_pos.le
  rw [Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range (j + 1), helmertEntry j i * helmertEntry j i =
      ((j : ℝ) + 1) * ((1 / √d) * (1 / √d)) := by
    have hconst : ∀ i ∈ Finset.range (j + 1),
        helmertEntry j i * helmertEntry j i = (1 / √d) * (1 / √d) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have he : helmertEntry j i = 1 / √d := by
        unfold helmertEntry
        split_ifs <;> first | rfl | omega
      rw [he]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  have h2 : helmertEntry j (j + 1) = - ((j : ℝ) + 1) / √d := by
    unfold helmertEntry
    split_ifs <;> first | rfl | omega
  rw [h1, h2]
  have hsq1 : (1 / √d) * (1 / √d) = 1 / d := by rw [one_div_mul_one_div, hsqrt_sq]
  have hsq2 : (- ((j : ℝ) + 1) / √d) * (- ((j : ℝ) + 1) / √d) = ((j : ℝ) + 1) ^ 2 / d := by
    rw [div_mul_div_comm, neg_mul_neg, sq, hsqrt_sq]
  rw [hsq1, hsq2]
  have hnum : ((j : ℝ) + 1) * (1 / d) + ((j : ℝ) + 1) ^ 2 / d = d / d := by
    dsimp [d]
    ring
  rw [hnum, div_self hd_pos.ne']

private theorem sum_stdHelmertSubmatrix_col {n : ℕ} (j : Fin (n - 1)) :
    ∑ i : Fin n, stdHelmertSubmatrix n i j = 0 := by
  have hconv : ∀ i : Fin n, stdHelmertSubmatrix n i j = helmertEntry j.1 i.1 := fun _ ↦ rfl
  simp_rw [hconv]
  rw [Fin.sum_univ_eq_sum_range (helmertEntry j.1)]
  have hsub : Finset.range (j.1 + 2) ⊆ Finset.range n := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · exact sum_range_helmertEntry j.1
  · intro i _ hi
    rw [Finset.mem_range] at hi
    exact helmertEntry_eq_zero_of_lt (by omega)

/-- For every `n ≥ 1`, `stdHelmertSubmatrix n` is a genuine Helmert submatrix. -/
theorem isHelmertSubmatrix_stdHelmertSubmatrix {n : ℕ} (hn : 1 ≤ n) :
    IsHelmertSubmatrix (stdHelmertSubmatrix n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQTQ :
      (helmertOrthogonal (stdHelmertSubmatrix n))ᵀ *
        helmertOrthogonal (stdHelmertSubmatrix n) = 1 := by
    ext c₁ c₂
    rcases c₁ with a₁ | j₁ <;> rcases c₂ with a₂ | j₂
    · rw [Subsingleton.elim a₁ a₂]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inl,
        Matrix.one_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      exact mul_one_div_cancel hn_pos.ne'
    · simp [Matrix.mul_apply, ← Finset.mul_sum, sum_stdHelmertSubmatrix_col j₂]
    · simp [Matrix.mul_apply, ← Finset.sum_mul, sum_stdHelmertSubmatrix_col j₁]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inr,
        Matrix.one_apply, Sum.inr.injEq]
      have hconv : ∀ i : Fin n,
          stdHelmertSubmatrix n i j₁ * stdHelmertSubmatrix n i j₂ =
            helmertEntry j₁.1 i.1 * helmertEntry j₂.1 i.1 := fun _ ↦ rfl
      simp_rw [hconv]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ helmertEntry j₁.1 i * helmertEntry j₂.1 i)]
      by_cases hjeq : j₁ = j₂
      · subst hjeq
        simp only [↓reduceIte]
        have hsub : Finset.range (j₁.1 + 2) ⊆ Finset.range n := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · exact sum_range_helmertEntry_sq j₁.1
        · intro i _ hi
          rw [Finset.mem_range] at hi
          rw [helmertEntry_eq_zero_of_lt (by omega), zero_mul]
      · simp only [hjeq, ↓reduceIte]
        have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hjeq (Fin.ext h)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have hsub : Finset.range (j₁.1 + 2) ⊆ Finset.range n := Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · have hconst : ∀ i ∈ Finset.range (j₁.1 + 2),
                helmertEntry j₁.1 i * helmertEntry j₂.1 i =
                  helmertEntry j₁.1 i * (1 / √(((j₂.1 : ℝ) + 1) * ((j₂.1 : ℝ) + 2))) := by
              intro i hi
              rw [Finset.mem_range] at hi
              congr 1
              unfold helmertEntry
              split_ifs <;> first | rfl | omega
            rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sum_range_helmertEntry, zero_mul]
          · intro i _ hi
            rw [Finset.mem_range] at hi
            rw [helmertEntry_eq_zero_of_lt (j := j₁.1) (by omega), zero_mul]
        · have hsub : Finset.range (j₂.1 + 2) ⊆ Finset.range n := Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · have hconst : ∀ i ∈ Finset.range (j₂.1 + 2),
                helmertEntry j₁.1 i * helmertEntry j₂.1 i =
                  (1 / √(((j₁.1 : ℝ) + 1) * ((j₁.1 : ℝ) + 2))) * helmertEntry j₂.1 i := by
              intro i hi
              rw [Finset.mem_range] at hi
              congr 1
              unfold helmertEntry
              split_ifs <;> first | rfl | omega
            rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, sum_range_helmertEntry, mul_zero]
          · intro i _ hi
            rw [Finset.mem_range] at hi
            rw [helmertEntry_eq_zero_of_lt (j := j₂.1) (by omega), mul_zero]
  have hcard : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = Fintype.card (Fin n) := by
    simp
    omega
  exact ⟨hn, hQTQ, (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp hQTQ⟩

/-- The `(n - 1) × (n - 1)` projected Gram matrix `X = -(1/2) Vᵀ D V` associated with `D` and
`V`. -/
noncomputable def projectedGram {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  - (1 / 2 : ℝ) • (Vᵀ * D * V)
/-- Definitional unfolding of `projectedGram`. -/
theorem projectedGram_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    projectedGram D V = - (1 / 2 : ℝ) • (Vᵀ * D * V) := by rfl
/-- Entry `(i, j)` of `projectedGram D V`. -/
theorem projectedGram_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (i j : Fin (n - 1)) :
    projectedGram D V i j = - ((1 / 2 : ℝ) * (Vᵀ * D * V) i j) := by
  simp [projectedGram_def]

/-- If `D` is symmetric, then `projectedGram D V` is symmetric. -/
theorem isSymm_projectedGram {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (V : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    (projectedGram D V).IsSymm := by
  rw [projectedGram_def, Matrix.IsSymm, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD.eq,
    Matrix.mul_assoc]

/-- The `(n + 1) × (n + 1)` augmented distance matrix with `(0, 0)` entry `0`, first row and
column `y`, and principal trailing `n × n` submatrix `D`. -/
def augmentedEDM {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 (fun j' ↦ y.ofLp j') j)
      (fun i' ↦ Fin.cases (y.ofLp i') (fun j' ↦ D i' j') j) i
/-- Definitional unfolding of `augmentedEDM`. -/
theorem augmentedEDM_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    augmentedEDM D y =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 0 (fun j' ↦ y.ofLp j') j)
          (fun i' ↦ Fin.cases (y.ofLp i') (fun j' ↦ D i' j') j) i := by rfl
/-- Top-left `(0, 0)` entry of `augmentedEDM D y` is `0`. -/
@[simp, grind =] theorem augmentedEDM_zero_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : augmentedEDM D y 0 0 = 0 := by
  simp [augmentedEDM_def]
/-- Entry `(0, j.succ)` of `augmentedEDM D y` is `y j`. -/
@[simp, grind =] theorem augmentedEDM_zero_succ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) : augmentedEDM D y 0 j.succ = y.ofLp j := by
  simp [augmentedEDM_def]
/-- Entry `(i.succ, 0)` of `augmentedEDM D y` is `y i`. -/
@[simp, grind =] theorem augmentedEDM_succ_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : augmentedEDM D y i.succ 0 = y.ofLp i := by
  simp [augmentedEDM_def]
/-- Entry `(i.succ, j.succ)` of `augmentedEDM D y` is `D i j`. -/
@[simp, grind =] theorem augmentedEDM_succ_succ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : augmentedEDM D y i.succ j.succ = D i j := by
  simp [augmentedEDM_def]

/-- If `D` is symmetric, then `augmentedEDM D y` is symmetric. -/
theorem isSymm_augmentedEDM {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (y : EuclideanSpace ℝ (Fin n)) :
    (augmentedEDM D y).IsSymm := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simpa using hD.apply i' j'

/-- The `n × n` Schoenberg border matrix `d eᵀ + e dᵀ - D` characterizing when `augmentedEDM D d`
is an EDM. -/
def edmBorderMatrix {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec d.ofLp (onesVec n) + Matrix.vecMulVec (onesVec n) d.ofLp - D
/-- Definitional unfolding of `edmBorderMatrix`. -/
theorem edmBorderMatrix_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    edmBorderMatrix D d =
      Matrix.vecMulVec d.ofLp (onesVec n) + Matrix.vecMulVec (onesVec n) d.ofLp - D := by rfl
/-- Entry `(i, j)` of `edmBorderMatrix D d` equals `d i + d j - D i j`. -/
@[simp, grind =] theorem edmBorderMatrix_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    edmBorderMatrix D d i j = d.ofLp i + d.ofLp j - D i j := by
  simp [edmBorderMatrix_def, Matrix.vecMulVec_apply]

/-- If `D` is symmetric, then `edmBorderMatrix D d` is symmetric. -/
theorem isSymm_edmBorderMatrix {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (d : EuclideanSpace ℝ (Fin n)) :
    (edmBorderMatrix D d).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, edmBorderMatrix_apply, hD.apply j i]
  ring

/-- The Gale space `gal(D)` associated with a configuration matrix `P : Matrix (Fin n) (Fin r) ℝ`,
defined as the null space of the stacked `(r + 1) × n` matrix `[Pᵀ ; eᵀ]`. -/
def galeSpace {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.fromRows Pᵀ (Matrix.replicateRow (Fin 1) (onesVec n))))
/-- Definitional unfolding of `galeSpace`. -/
theorem galeSpace_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    galeSpace P =
      LinearMap.ker
        (Matrix.mulVecLin (Matrix.fromRows Pᵀ (Matrix.replicateRow (Fin 1) (onesVec n)))) := by rfl

/-- Membership in `galeSpace P`: a vector `z : Fin n → ℝ` lies in `galeSpace P` if and only if
`Pᵀ *ᵥ z = 0` and `dotProduct (onesVec n) z = 0`. -/
@[simp, grind =] theorem mem_galeSpace_iff {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {z : Fin n → ℝ} :
    z ∈ galeSpace P ↔ Pᵀ *ᵥ z = 0 ∧ dotProduct (onesVec n) z = 0 := by
  rw [galeSpace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · ext k
      have h := congr_fun hz (Sum.inl k)
      simpa [Matrix.mulVec, dotProduct] using h
    · have h := congr_fun hz (Sum.inr 0)
      simpa [Matrix.mulVec, dotProduct] using h
  · rintro ⟨hP, he⟩
    ext k
    rcases k with k | k
    · have h := congr_fun hP k
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa [Matrix.mulVec, dotProduct] using he

/-- A matrix `Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ` is a Gale matrix for `P` if its columns are
linearly independent over `ℝ` and span `galeSpace P`. -/
def IsGaleMatrix {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ) : Prop :=
  LinearIndependent ℝ (fun j i ↦ Z i j) ∧
    Submodule.span ℝ (Set.range (fun j i ↦ Z i j)) = galeSpace P
/-- Characterization of `IsGaleMatrix P Z` by column linear independence and span equal to
`galeSpace P`. -/
@[simp, grind =] theorem isGaleMatrix_iff {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ} :
    IsGaleMatrix P Z ↔
      LinearIndependent ℝ (fun j i ↦ Z i j) ∧
        Submodule.span ℝ (Set.range (fun j i ↦ Z i j)) = galeSpace P := by rfl

/-! ### Self-consistency, Helmert-transformed border matrices, `κ_n`, and GPS formulations -/

/-- A squared-distance vector `y : EuclideanSpace ℝ (Fin n)` is self-consistent with `(D, r)` if
`augmentedEDM D y` is a Euclidean distance matrix of embedding dimension `r`. -/
def IsSelfConsistent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsEDMOfEmbeddingDim (augmentedEDM D y) r
/-- Characterization of `IsSelfConsistent D r y` via `IsEDMOfEmbeddingDim (augmentedEDM D y) r`. -/
@[simp, grind =] theorem isSelfConsistent_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} :
    IsSelfConsistent D r y ↔ IsEDMOfEmbeddingDim (augmentedEDM D y) r := by rfl

/-- A squared-distance vector `y : EuclideanSpace ℝ (Fin n)` is faulty for `(D, r)` if it is not
self-consistent. -/
def IsFaulty {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ IsSelfConsistent D r y
/-- Characterization of `IsFaulty D r y` as the negation of `IsSelfConsistent D r y`. -/
@[simp, grind =] theorem isFaulty_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} :
    IsFaulty D r y ↔ ¬ IsSelfConsistent D r y := by rfl

/-- Raw `(1 + (n - 1)) × (1 + (n - 1))` block matrix obtained by conjugating
`edmBorderMatrix D y` by `helmertOrthogonal V`, expressed in terms of `D`, `V`, and `y`. -/
noncomputable def helmertBorderRaw {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦
      2 * dotProduct (onesVec n) y.ofLp - dotProduct (onesVec n) (D *ᵥ onesVec n) / (n : ℝ))
    (Matrix.replicateRow (Fin 1)
      (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (Dᵀ *ᵥ onesVec n)))))
    (Matrix.replicateCol (Fin 1)
      (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (D *ᵥ onesVec n)))))
    (- (Vᵀ * D * V))
/-- Definitional unfolding of `helmertBorderRaw`. -/
theorem helmertBorderRaw_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    helmertBorderRaw D V y =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦
          2 * dotProduct (onesVec n) y.ofLp - dotProduct (onesVec n) (D *ᵥ onesVec n) / (n : ℝ))
        (Matrix.replicateRow (Fin 1)
          (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (Dᵀ *ᵥ onesVec n)))))
        (Matrix.replicateCol (Fin 1)
          (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (D *ᵥ onesVec n)))))
        (- (Vᵀ * D * V)) := by rfl
/-- Top-left `(inl, inl)` entry of `helmertBorderRaw D V y`. -/
@[simp, grind =] theorem helmertBorderRaw_inl_inl {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin 1) :
    helmertBorderRaw D V y (Sum.inl i) (Sum.inl j) =
      2 * dotProduct (onesVec n) y.ofLp - dotProduct (onesVec n) (D *ᵥ onesVec n) / (n : ℝ) := by
  rfl
/-- Top-right `(inl, inr)` entry of `helmertBorderRaw D V y`. -/
@[simp, grind =] theorem helmertBorderRaw_inl_inr {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin 1) (j : Fin (n - 1)) :
    helmertBorderRaw D V y (Sum.inl i) (Sum.inr j) =
      √(n : ℝ) * (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (Dᵀ *ᵥ onesVec n))) j := by rfl
/-- Bottom-left `(inr, inl)` entry of `helmertBorderRaw D V y`. -/
@[simp, grind =] theorem helmertBorderRaw_inr_inl {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) (j : Fin 1) :
    helmertBorderRaw D V y (Sum.inr i) (Sum.inl j) =
      √(n : ℝ) * (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (D *ᵥ onesVec n))) i := by rfl
/-- Bottom-right `(inr, inr)` entry of `helmertBorderRaw D V y`. -/
@[simp, grind =] theorem helmertBorderRaw_inr_inr {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i j : Fin (n - 1)) :
    helmertBorderRaw D V y (Sum.inr i) (Sum.inr j) = - ((Vᵀ * D * V) i j) := by rfl

/-- Simplified `(1 + (n - 1)) × (1 + (n - 1))` Helmert-transformed border matrix expressed in
terms of `b = Matrix.diag B`, `V`, and the projected Gram matrix `X`. -/
noncomputable def helmertBorderMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ 2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B))
    (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))
    (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))
    ((2 : ℝ) • X)
/-- Definitional unfolding of `helmertBorderMatrix`. -/
theorem helmertBorderMatrix_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    helmertBorderMatrix B V X y =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ 2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B))
        (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))
        (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))
        ((2 : ℝ) • X) := by rfl
/-- Top-left `(inl, inl)` entry of `helmertBorderMatrix B V X y`. -/
@[simp, grind =] theorem helmertBorderMatrix_inl_inl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin 1) :
    helmertBorderMatrix B V X y (Sum.inl i) (Sum.inl j) =
      2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) := by rfl
/-- Top-right `(inl, inr)` entry of `helmertBorderMatrix B V X y`. -/
@[simp, grind =] theorem helmertBorderMatrix_inl_inr {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin 1) (j : Fin (n - 1)) :
    helmertBorderMatrix B V X y (Sum.inl i) (Sum.inr j) =
      √(n : ℝ) * (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)) j := by rfl
/-- Bottom-left `(inr, inl)` entry of `helmertBorderMatrix B V X y`. -/
@[simp, grind =] theorem helmertBorderMatrix_inr_inl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) (j : Fin 1) :
    helmertBorderMatrix B V X y (Sum.inr i) (Sum.inl j) =
      √(n : ℝ) * (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)) i := by rfl
/-- Bottom-right `(inr, inr)` entry of `helmertBorderMatrix B V X y`. -/
@[simp, grind =] theorem helmertBorderMatrix_inr_inr {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin (n - 1)) :
    helmertBorderMatrix B V X y (Sum.inr i) (Sum.inr j) = 2 * X i j := by rfl

/-- If `X` is symmetric, then `helmertBorderMatrix B V X y` is symmetric. -/
theorem isSymm_helmertBorderMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) {X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hX : X.IsSymm) (y : EuclideanSpace ℝ (Fin n)) :
    (helmertBorderMatrix B V X y).IsSymm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp
  · simp
  · simp
  · simp [hX.apply j i]

/-- The quadratic consistency functional
`κ_n(y) = (4 / n) eᵀ (y - b) - (y - b)ᵀ B† (y - b)` where `b = Matrix.diag B` and `B.pinv` is the
Moore–Penrose pseudoinverse of `B`. -/
noncomputable def kappa (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 / (n : ℝ)) * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
    dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B))
/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kappa n B y =
      (4 / (n : ℝ)) * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
        dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B)) := by rfl

/-- For `n = 4`, `kappa 4 B y` simplifies to `eᵀ (y - b) - (y - b)ᵀ B† (y - b)`. -/
theorem kappa_four_eq (B : Matrix (Fin 4) (Fin 4) ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    kappa 4 B y =
      dotProduct (onesVec 4) (y.ofLp - Matrix.diag B) -
        dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B)) := by
  rw [kappa_def]
  norm_num

/-- Squared Euclidean residual objective `‖y - dm‖ ^ 2` of the GPS EDM projection problem. -/
noncomputable def gpsObjective {n : ℕ} (dm y : EuclideanSpace ℝ (Fin n)) : ℝ := ‖y - dm‖ ^ 2
/-- Definitional unfolding of `gpsObjective`. -/
theorem gpsObjective_def {n : ℕ} (dm y : EuclideanSpace ℝ (Fin n)) :
    gpsObjective dm y = ‖y - dm‖ ^ 2 := by rfl

/-- `yStar` is a global optimal solution of the EDM-constrained GPS problem if `yStar` is
self-consistent for `(D, r)` and minimizes `gpsObjective dm y` over all self-consistent `y`. -/
def IsOptimalGPS {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (dm yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSelfConsistent D r yStar ∧
    ∀ y : EuclideanSpace ℝ (Fin n), IsSelfConsistent D r y →
      gpsObjective dm yStar ≤ gpsObjective dm y
/-- Characterization of `IsOptimalGPS D r dm yStar`. -/
@[simp, grind =] theorem isOptimalGPS_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    {dm yStar : EuclideanSpace ℝ (Fin n)} :
    IsOptimalGPS D r dm yStar ↔
      IsSelfConsistent D r yStar ∧
        ∀ y : EuclideanSpace ℝ (Fin n), IsSelfConsistent D r y →
          gpsObjective dm yStar ≤ gpsObjective dm y := by rfl

/-- Unconstrained nonlinear least-squares objective `∑ i, (‖p_i - q‖² - dm_i)²` over receiver
positions `q : EuclideanSpace ℝ (Fin r)`. -/
noncomputable def nlpObjective {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r))
    (dm : EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ i : Fin n, (‖p i - q‖ ^ 2 - dm.ofLp i) ^ 2
/-- Definitional unfolding of `nlpObjective`. -/
theorem nlpObjective_def {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r))
    (dm : EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin r)) :
    nlpObjective p dm q = ∑ i : Fin n, (‖p i - q‖ ^ 2 - dm.ofLp i) ^ 2 := by rfl

/-- `qStar` is a global minimizer of the unconstrained nonlinear least-squares problem
`nlpObjective p dm`. -/
def IsOptimalNLP {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r))
    (dm : EuclideanSpace ℝ (Fin n)) (qStar : EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ q : EuclideanSpace ℝ (Fin r), nlpObjective p dm qStar ≤ nlpObjective p dm q
/-- Characterization of `IsOptimalNLP p dm qStar`. -/
@[simp, grind =] theorem isOptimalNLP_iff {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    {dm : EuclideanSpace ℝ (Fin n)} {qStar : EuclideanSpace ℝ (Fin r)} :
    IsOptimalNLP p dm qStar ↔
      ∀ q : EuclideanSpace ℝ (Fin r), nlpObjective p dm qStar ≤ nlpObjective p dm q := by rfl

/-- `yStar` is a global optimal solution of the Helmert-bordered PSD rank-`r` reformulation of
the GPS optimization problem. -/
def IsOptimalBorderGPS {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (r : ℕ) (dm yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (helmertBorderMatrix B V X yStar).PosSemidef ∧ (helmertBorderMatrix B V X yStar).rank = r ∧
    ∀ y : EuclideanSpace ℝ (Fin n),
      (helmertBorderMatrix B V X y).PosSemidef → (helmertBorderMatrix B V X y).rank = r →
        gpsObjective dm yStar ≤ gpsObjective dm y
/-- Characterization of `IsOptimalBorderGPS B V X r dm yStar`. -/
@[simp, grind =] theorem isOptimalBorderGPS_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} {X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    {r : ℕ} {dm yStar : EuclideanSpace ℝ (Fin n)} :
    IsOptimalBorderGPS B V X r dm yStar ↔
      (helmertBorderMatrix B V X yStar).PosSemidef ∧ (helmertBorderMatrix B V X yStar).rank = r ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          (helmertBorderMatrix B V X y).PosSemidef → (helmertBorderMatrix B V X y).rank = r →
            gpsObjective dm yStar ≤ gpsObjective dm y := by rfl

/-! ### Four-satellite (`n = 4, r = 3`) spectral QCQP formulation and secular equation -/

/-- `yStar` solves the four-satellite quadratically constrained problem minimizing `‖y - dm‖ ^ 2`
subject to `kappa 4 B y = 0`. -/
def IsOptimalKappa4 (B : Matrix (Fin 4) (Fin 4) ℝ)
    (dm yStar : EuclideanSpace ℝ (Fin 4)) : Prop :=
  kappa 4 B yStar = 0 ∧
    ∀ y : EuclideanSpace ℝ (Fin 4), kappa 4 B y = 0 → ‖yStar - dm‖ ^ 2 ≤ ‖y - dm‖ ^ 2
/-- Characterization of `IsOptimalKappa4 B dm yStar`. -/
@[simp, grind =] theorem isOptimalKappa4_iff {B : Matrix (Fin 4) (Fin 4) ℝ}
    {dm yStar : EuclideanSpace ℝ (Fin 4)} :
    IsOptimalKappa4 B dm yStar ↔
      kappa 4 B yStar = 0 ∧
        ∀ y : EuclideanSpace ℝ (Fin 4), kappa 4 B y = 0 → ‖yStar - dm‖ ^ 2 ≤ ‖y - dm‖ ^ 2 := by rfl

/-- `(S, μ)` is an ordered orthogonal spectral decomposition of `B.pinv` for a `4 × 4` centered
rank-`3` Gram matrix `B`, with eigenvalues `μ 0 ≥ μ 1 ≥ μ 2 > μ 3 = 0` and fourth eigenvector
column `(1 / 2) • onesVec 4`. -/
def IsPinvSpectralBasis4 (B : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ) : Prop :=
  Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧ B.pinv = S * Matrix.diagonal μ * Sᵀ ∧
    μ 0 ≥ μ 1 ∧ μ 1 ≥ μ 2 ∧ 0 < μ 2 ∧ μ 3 = 0 ∧ (fun i ↦ S i 3) = (1 / 2 : ℝ) • onesVec 4
/-- Characterization of `IsPinvSpectralBasis4 B S μ`. -/
@[simp, grind =] theorem isPinvSpectralBasis4_iff {B : Matrix (Fin 4) (Fin 4) ℝ}
    {S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ} :
    IsPinvSpectralBasis4 B S μ ↔
      Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧ B.pinv = S * Matrix.diagonal μ * Sᵀ ∧
        μ 0 ≥ μ 1 ∧ μ 1 ≥ μ 2 ∧ 0 < μ 2 ∧ μ 3 = 0 ∧
          (fun i ↦ S i 3) = (1 / 2 : ℝ) • onesVec 4 := by rfl

/-- Linear term vector `c = - Λ Sᵀ (dm - b) + (1 / 2) Sᵀ e` in the four-satellite spectral QCQP
after substituting `y = S x + dm`. -/
noncomputable def spectralCoeff4 (B S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ)
    (dm : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ :=
  - ((Matrix.diagonal μ * Sᵀ) *ᵥ (dm.ofLp - Matrix.diag B)) + (1 / 2 : ℝ) • (Sᵀ *ᵥ onesVec 4)
/-- Definitional unfolding of `spectralCoeff4`. -/
theorem spectralCoeff4_def (B S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ)
    (dm : EuclideanSpace ℝ (Fin 4)) :
    spectralCoeff4 B S μ dm =
      - ((Matrix.diagonal μ * Sᵀ) *ᵥ (dm.ofLp - Matrix.diag B)) +
        (1 / 2 : ℝ) • (Sᵀ *ᵥ onesVec 4) := by rfl
/-- Coordinate `i` of `spectralCoeff4 B S μ dm`. -/
@[simp, grind =] theorem spectralCoeff4_apply (B S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ)
    (dm : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    spectralCoeff4 B S μ dm i =
      - (μ i * (Sᵀ *ᵥ (dm.ofLp - Matrix.diag B)) i) + (1 / 2 : ℝ) * (Sᵀ *ᵥ onesVec 4) i := by
  simp [spectralCoeff4_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- `xStar` solves the diagonalized four-satellite QCQP minimizing `‖x‖ ^ 2` subject to
`xᵀ Λ x - 2 cᵀ x - κ = 0`. -/
def IsOptimalSpectral4 (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 4)) : Prop :=
  dotProduct xStar.ofLp (Matrix.diagonal μ *ᵥ xStar.ofLp) - 2 * dotProduct c xStar.ofLp - κ = 0 ∧
    ∀ x : EuclideanSpace ℝ (Fin 4),
      dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ = 0 →
        ‖xStar‖ ^ 2 ≤ ‖x‖ ^ 2
/-- Characterization of `IsOptimalSpectral4 μ c κ xStar`. -/
@[simp, grind =] theorem isOptimalSpectral4_iff {μ : Fin 4 → ℝ} {c : Fin 4 → ℝ} {κ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin 4)} :
    IsOptimalSpectral4 μ c κ xStar ↔
      dotProduct xStar.ofLp (Matrix.diagonal μ *ᵥ xStar.ofLp) -
          2 * dotProduct c xStar.ofLp - κ = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin 4),
          dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ = 0 →
            ‖xStar‖ ^ 2 ≤ ‖x‖ ^ 2 := by rfl

/-- Lagrangian `L(x, λ) = ‖x‖² - λ (xᵀ Λ x - 2 cᵀ x - κ)` of the diagonalized four-satellite
QCQP. -/
noncomputable def lagrangian4 (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) : ℝ :=
  ‖x‖ ^ 2 - lam * (dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ)
/-- Definitional unfolding of `lagrangian4`. -/
theorem lagrangian4_def (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    lagrangian4 μ c κ x lam =
      ‖x‖ ^ 2 -
        lam *
          (dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ) := by rfl

/-- Primal KKT stationary candidate `x(λ) = - λ (I - λ Λ)⁻¹ c` for the four-satellite spectral
QCQP. -/
noncomputable def kktX4 (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (- (lam • ((1 - lam • Matrix.diagonal μ)⁻¹ *ᵥ c)))
/-- Definitional unfolding of `kktX4`. -/
theorem kktX4_def (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (lam : ℝ) :
    kktX4 μ c lam = WithLp.toLp 2 (- (lam • ((1 - lam • Matrix.diagonal μ)⁻¹ *ᵥ c))) := by rfl
/-- Underlying coordinate vector of `kktX4 μ c lam`. -/
@[simp, grind =] theorem ofLp_kktX4 (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (lam : ℝ) :
    (kktX4 μ c lam).ofLp = - (lam • ((1 - lam • Matrix.diagonal μ)⁻¹ *ᵥ c)) := by rfl

/-- Constant shift `h = κ + ∑_{i < 3} c_i² / μ_i` appearing in the four-satellite secular
equation. -/
noncomputable def secularH4 (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ : ℝ) : ℝ :=
  κ + ∑ i : Fin 3, (c i.castSucc) ^ 2 / μ i.castSucc
/-- Definitional unfolding of `secularH4`. -/
theorem secularH4_def (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ : ℝ) :
    secularH4 μ c κ = κ + ∑ i : Fin 3, (c i.castSucc) ^ 2 / μ i.castSucc := by rfl

/-- Unreduced matrix form `λ² cᵀ (I - λ Λ)⁻¹ Λ (I - λ Λ)⁻¹ c + 2 λ cᵀ (I - λ Λ)⁻¹ c - κ` of the
four-satellite secular function `g(λ)`. -/
noncomputable def secularG4Matrix (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ lam : ℝ) : ℝ :=
  lam ^ 2 * dotProduct c
      (((1 - lam • Matrix.diagonal μ)⁻¹ * Matrix.diagonal μ *
        (1 - lam • Matrix.diagonal μ)⁻¹) *ᵥ c) +
    2 * lam * dotProduct c ((1 - lam • Matrix.diagonal μ)⁻¹ *ᵥ c) - κ
/-- Definitional unfolding of `secularG4Matrix`. -/
theorem secularG4Matrix_def (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ lam : ℝ) :
    secularG4Matrix μ c κ lam =
      lam ^ 2 * dotProduct c
          (((1 - lam • Matrix.diagonal μ)⁻¹ * Matrix.diagonal μ *
            (1 - lam • Matrix.diagonal μ)⁻¹) *ᵥ c) +
        2 * lam * dotProduct c ((1 - lam • Matrix.diagonal μ)⁻¹ *ᵥ c) - κ := by rfl

/-- Rational scalar form `g(λ) = ∑_{i < 3} c_i² / (μ_i (1 - λ μ_i)²) + 2 λ - h` of the
four-satellite secular function. -/
noncomputable def secularG4 (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ lam : ℝ) : ℝ :=
  (∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - lam * μ i.castSucc) ^ 2)) +
    2 * lam - secularH4 μ c κ
/-- Definitional unfolding of `secularG4`. -/
theorem secularG4_def (μ : Fin 4 → ℝ) (c : Fin 4 → ℝ) (κ lam : ℝ) :
    secularG4 μ c κ lam =
      (∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - lam * μ i.castSucc) ^ 2)) +
        2 * lam - secularH4 μ c κ := by rfl

/-- Closed-form optimal four-satellite squared-distance vector
`y* = - λ* S (I - λ* Λ)⁻¹ c + dm` recovered from the secular root `λ*`. -/
noncomputable def optimalY4 (S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ)
    (c : Fin 4 → ℝ) (dm : EuclideanSpace ℝ (Fin 4)) (lamStar : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (- (lamStar • (S *ᵥ ((1 - lamStar • Matrix.diagonal μ)⁻¹ *ᵥ c))) + dm.ofLp)
/-- Definitional unfolding of `optimalY4`. -/
theorem optimalY4_def (S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ)
    (c : Fin 4 → ℝ) (dm : EuclideanSpace ℝ (Fin 4)) (lamStar : ℝ) :
    optimalY4 S μ c dm lamStar =
      WithLp.toLp 2
        (- (lamStar • (S *ᵥ ((1 - lamStar • Matrix.diagonal μ)⁻¹ *ᵥ c))) + dm.ofLp) := by rfl
/-- Underlying coordinate vector of `optimalY4 S μ c dm lamStar`. -/
@[simp, grind =] theorem ofLp_optimalY4 (S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ)
    (c : Fin 4 → ℝ) (dm : EuclideanSpace ℝ (Fin 4)) (lamStar : ℝ) :
    (optimalY4 S μ c dm lamStar).ofLp =
      - (lamStar • (S *ᵥ ((1 - lamStar • Matrix.diagonal μ)⁻¹ *ᵥ c))) + dm.ofLp := by rfl

/-! ### Multi-satellite (`n ≥ 5`) Gale, quartic, and spectral QCQP formulations -/

/-- `(W, U, δ)` is a partitioned orthogonal eigenbasis of an `m × m` positive semidefinite matrix
`X` of rank `r ≤ m` (applied with `m = n - 1` for the projected Gram matrix), where `W` holds
orthonormal eigenvectors for the positive eigenvalues `δ > 0` and `U` spans the kernel of `X`. -/
def IsProjectedGramEigenbasis {m r : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin m) (Fin (m - r)) ℝ) (δ : Fin r → ℝ) : Prop :=
  r ≤ m ∧ (Matrix.fromCols W U)ᵀ * Matrix.fromCols W U = 1 ∧
    Matrix.fromCols W U * (Matrix.fromCols W U)ᵀ = 1 ∧ (∀ i, 0 < δ i) ∧
    X = W * Matrix.diagonal δ * Wᵀ ∧ X * U = 0
/-- Characterization of `IsProjectedGramEigenbasis X W U δ`. -/
@[simp, grind =] theorem isProjectedGramEigenbasis_iff {m r : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {W : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ} :
    IsProjectedGramEigenbasis X W U δ ↔
      r ≤ m ∧ (Matrix.fromCols W U)ᵀ * Matrix.fromCols W U = 1 ∧
        Matrix.fromCols W U * (Matrix.fromCols W U)ᵀ = 1 ∧ (∀ i, 0 < δ i) ∧
        X = W * Matrix.diagonal δ * Wᵀ ∧ X * U = 0 := by rfl

/-- `yStar` solves the Gale- and `κ_n`-constrained GPS problem minimizing `‖y - dm‖ ^ 2` subject
to `Zᵀ (y - b) = 0` and `kappa n B y = 0`. -/
def IsOptimalGaleKappa {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (dm yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Zᵀ *ᵥ (yStar.ofLp - Matrix.diag B) = 0 ∧ kappa n B yStar = 0 ∧
    ∀ y : EuclideanSpace ℝ (Fin n),
      Zᵀ *ᵥ (y.ofLp - Matrix.diag B) = 0 → kappa n B y = 0 → ‖yStar - dm‖ ^ 2 ≤ ‖y - dm‖ ^ 2
/-- Characterization of `IsOptimalGaleKappa B Z dm yStar`. -/
@[simp, grind =] theorem isOptimalGaleKappa_iff {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {dm yStar : EuclideanSpace ℝ (Fin n)} :
    IsOptimalGaleKappa B Z dm yStar ↔
      Zᵀ *ᵥ (yStar.ofLp - Matrix.diag B) = 0 ∧ kappa n B yStar = 0 ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          Zᵀ *ᵥ (y.ofLp - Matrix.diag B) = 0 → kappa n B y = 0 →
            ‖yStar - dm‖ ^ 2 ≤ ‖y - dm‖ ^ 2 := by rfl

/-- Reduced unconstrained quartic objective in `x : EuclideanSpace ℝ (Fin r)` obtained from
`y - b = P x + s e` and `s = ‖x‖² / 4`. -/
noncomputable def quarticObjective {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (n : ℝ) * (‖x‖ ^ 2) ^ 2 / 16 + dotProduct x.ofLp ((Pᵀ * P) *ᵥ x.ofLp) +
    (‖x‖ ^ 2) * dotProduct (onesVec n) (Matrix.diag B - dm.ofLp) / 2 +
    2 * dotProduct x.ofLp (Pᵀ *ᵥ (Matrix.diag B - dm.ofLp))
/-- Definitional unfolding of `quarticObjective`. -/
theorem quarticObjective_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin r)) :
    quarticObjective P B dm x =
      (n : ℝ) * (‖x‖ ^ 2) ^ 2 / 16 + dotProduct x.ofLp ((Pᵀ * P) *ᵥ x.ofLp) +
        (‖x‖ ^ 2) * dotProduct (onesVec n) (Matrix.diag B - dm.ofLp) / 2 +
        2 * dotProduct x.ofLp (Pᵀ *ᵥ (Matrix.diag B - dm.ofLp)) := by rfl

/-- `xStar` is a global minimizer of `quarticObjective P B dm`. -/
def IsOptimalQuartic {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin r), quarticObjective P B dm xStar ≤ quarticObjective P B dm x
/-- Characterization of `IsOptimalQuartic P B dm xStar`. -/
@[simp, grind =] theorem isOptimalQuartic_iff {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {dm : EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin r)} :
    IsOptimalQuartic P B dm xStar ↔
      ∀ x : EuclideanSpace ℝ (Fin r),
        quarticObjective P B dm xStar ≤ quarticObjective P B dm x := by rfl

/-- Optimal squared-distance vector `y* = P x* + (1 / 4) ‖x*‖² e + b` recovered from a minimizer
`x*` of `quarticObjective P B dm`. -/
noncomputable def quarticOptimalY {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (xStar : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (P *ᵥ xStar.ofLp + ((1 / 4 : ℝ) * ‖xStar‖ ^ 2) • onesVec n + Matrix.diag B)
/-- Definitional unfolding of `quarticOptimalY`. -/
theorem quarticOptimalY_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (xStar : EuclideanSpace ℝ (Fin r)) :
    quarticOptimalY P B xStar =
      WithLp.toLp 2
        (P *ᵥ xStar.ofLp + ((1 / 4 : ℝ) * ‖xStar‖ ^ 2) • onesVec n + Matrix.diag B) := by rfl
/-- Underlying coordinate vector of `quarticOptimalY P B xStar`. -/
@[simp, grind =] theorem ofLp_quarticOptimalY {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (xStar : EuclideanSpace ℝ (Fin r)) :
    (quarticOptimalY P B xStar).ofLp =
      P *ᵥ xStar.ofLp + ((1 / 4 : ℝ) * ‖xStar‖ ^ 2) • onesVec n + Matrix.diag B := by rfl

/-- Objective `xᵀ Pᵀ P x - 2 xᵀ Pᵀ (dm - b) + n s² - 2 s eᵀ (dm - b)` of the multi-satellite
quadratically constrained quadratic program in `(x, s)`. -/
noncomputable def qcqpObjective5 {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin r)) (s : ℝ) : ℝ :=
  dotProduct x.ofLp ((Pᵀ * P) *ᵥ x.ofLp) -
    2 * dotProduct x.ofLp (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) +
    (n : ℝ) * s ^ 2 - 2 * s * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B)
/-- Definitional unfolding of `qcqpObjective5`. -/
theorem qcqpObjective5_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin r)) (s : ℝ) :
    qcqpObjective5 P B dm x s =
      dotProduct x.ofLp ((Pᵀ * P) *ᵥ x.ofLp) -
        2 * dotProduct x.ofLp (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) +
        (n : ℝ) * s ^ 2 - 2 * s * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) := by rfl

/-- `(xStar, sStar)` solves the multi-satellite QCQP minimizing `qcqpObjective5 P B dm x s`
subject to `‖x‖ ^ 2 - 4 * s = 0`. -/
def IsOptimalQCQP5 {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin r)) (sStar : ℝ) : Prop :=
  ‖xStar‖ ^ 2 - 4 * sStar = 0 ∧
    ∀ (x : EuclideanSpace ℝ (Fin r)) (s : ℝ),
      ‖x‖ ^ 2 - 4 * s = 0 → qcqpObjective5 P B dm xStar sStar ≤ qcqpObjective5 P B dm x s
/-- Characterization of `IsOptimalQCQP5 P B dm xStar sStar`. -/
@[simp, grind =] theorem isOptimalQCQP5_iff {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {dm : EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin r)} {sStar : ℝ} :
    IsOptimalQCQP5 P B dm xStar sStar ↔
      ‖xStar‖ ^ 2 - 4 * sStar = 0 ∧
        ∀ (x : EuclideanSpace ℝ (Fin r)) (s : ℝ),
          ‖x‖ ^ 2 - 4 * s = 0 →
            qcqpObjective5 P B dm xStar sStar ≤ qcqpObjective5 P B dm x s := by rfl

/-- `(S', ν)` is an ordered orthogonal spectral decomposition of the `3 × 3` positive definite
matrix `Pᵀ * P`, with eigenvalues `ν 0 ≥ ν 1 ≥ ν 2 > 0`. -/
def IsGramSpectralBasis3 {n : ℕ} (P : Matrix (Fin n) (Fin 3) ℝ)
    (S' : Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → ℝ) : Prop :=
  S'ᵀ * S' = 1 ∧ S' * S'ᵀ = 1 ∧ Pᵀ * P = S' * Matrix.diagonal ν * S'ᵀ ∧
    ν 0 ≥ ν 1 ∧ ν 1 ≥ ν 2 ∧ 0 < ν 2
/-- Characterization of `IsGramSpectralBasis3 P S' ν`. -/
@[simp, grind =] theorem isGramSpectralBasis3_iff {n : ℕ} {P : Matrix (Fin n) (Fin 3) ℝ}
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ} :
    IsGramSpectralBasis3 P S' ν ↔
      S'ᵀ * S' = 1 ∧ S' * S'ᵀ = 1 ∧ Pᵀ * P = S' * Matrix.diagonal ν * S'ᵀ ∧
        ν 0 ≥ ν 1 ∧ ν 1 ≥ ν 2 ∧ 0 < ν 2 := by rfl

/-- Primal KKT vector `x(λ) = (Pᵀ P - λ I)⁻¹ Pᵀ (dm - b)` for the multi-satellite QCQP. -/
noncomputable def kktX {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 ((Pᵀ * P - lam • 1)⁻¹ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)))
/-- Definitional unfolding of `kktX`. -/
theorem kktX_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    kktX P B dm lam =
      WithLp.toLp 2 ((Pᵀ * P - lam • 1)⁻¹ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B))) := by rfl
/-- Underlying coordinate vector of `kktX P B dm lam`. -/
@[simp, grind =] theorem ofLp_kktX {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    (kktX P B dm lam).ofLp =
      (Pᵀ * P - lam • 1)⁻¹ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) := by rfl

/-- Primal KKT scalar `s(λ) = (1 / n) (eᵀ (dm - b) - 2 λ)` for the multi-satellite QCQP. -/
noncomputable def kktS {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  (1 / (n : ℝ)) * (dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) - 2 * lam)
/-- Definitional unfolding of `kktS`. -/
theorem kktS_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    kktS B dm lam =
      (1 / (n : ℝ)) * (dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) - 2 * lam) := by rfl

/-- Spectral projection vector `w = S'ᵀ Pᵀ (dm - b)` appearing in the multi-satellite secular
equation. -/
def secularW {n : ℕ} (P : Matrix (Fin n) (Fin 3) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (S' : Matrix (Fin 3) (Fin 3) ℝ) (dm : EuclideanSpace ℝ (Fin n)) : Fin 3 → ℝ :=
  S'ᵀ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B))
/-- Definitional unfolding of `secularW`. -/
theorem secularW_def {n : ℕ} (P : Matrix (Fin n) (Fin 3) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (S' : Matrix (Fin 3) (Fin 3) ℝ) (dm : EuclideanSpace ℝ (Fin n)) :
    secularW P B S' dm = S'ᵀ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) := by rfl
/-- Coordinate `i` of `secularW P B S' dm`. -/
@[simp, grind =] theorem secularW_apply {n : ℕ} (P : Matrix (Fin n) (Fin 3) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (S' : Matrix (Fin 3) (Fin 3) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) (i : Fin 3) :
    secularW P B S' dm i = (S'ᵀ *ᵥ (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B))) i := by rfl

/-- Constant term `h' = 4 eᵀ (dm - b) / n` appearing in the multi-satellite secular equation. -/
noncomputable def secularHPrime {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) : ℝ :=
  4 * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) / (n : ℝ)
/-- Definitional unfolding of `secularHPrime`. -/
theorem secularHPrime_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) :
    secularHPrime B dm = 4 * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) / (n : ℝ) := by rfl

/-- Matrix-form multi-satellite secular function
`f(λ) = (dm - b)ᵀ P S' (Λ' - λ I)⁻² S'ᵀ Pᵀ (dm - b) + (8 / n) λ - (4 / n) eᵀ (dm - b)`. -/
noncomputable def secularFMatrix {n : ℕ} (P : Matrix (Fin n) (Fin 3) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (S' : Matrix (Fin 3) (Fin 3) ℝ)
    (ν : Fin 3 → ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  dotProduct (dm.ofLp - Matrix.diag B)
      ((P * S' * ((Matrix.diagonal ν - lam • 1)⁻¹) ^ 2 * S'ᵀ * Pᵀ) *ᵥ
        (dm.ofLp - Matrix.diag B)) +
    (8 / (n : ℝ)) * lam - (4 / (n : ℝ)) * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B)
/-- Definitional unfolding of `secularFMatrix`. -/
theorem secularFMatrix_def {n : ℕ} (P : Matrix (Fin n) (Fin 3) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (S' : Matrix (Fin 3) (Fin 3) ℝ)
    (ν : Fin 3 → ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    secularFMatrix P B S' ν dm lam =
      dotProduct (dm.ofLp - Matrix.diag B)
          ((P * S' * ((Matrix.diagonal ν - lam • 1)⁻¹) ^ 2 * S'ᵀ * Pᵀ) *ᵥ
            (dm.ofLp - Matrix.diag B)) +
        (8 / (n : ℝ)) * lam -
        (4 / (n : ℝ)) * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B) := by rfl

/-- Rational scalar form `f(λ) = ∑_{i < 3} w_i² / (ν_i - λ)² + (8 / n) λ - h'` of the
multi-satellite secular function. -/
noncomputable def secularF {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ν w : Fin 3 → ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  (∑ i : Fin 3, (w i) ^ 2 / (ν i - lam) ^ 2) + (8 / (n : ℝ)) * lam - secularHPrime B dm
/-- Definitional unfolding of `secularF`. -/
theorem secularF_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ν w : Fin 3 → ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    secularF B ν w dm lam =
      (∑ i : Fin 3, (w i) ^ 2 / (ν i - lam) ^ 2) +
        (8 / (n : ℝ)) * lam - secularHPrime B dm := by rfl

/-- Closed-form optimal multi-satellite squared-distance vector
`y* = P x(λ*) + s(λ*) e + b` recovered from the secular root `λ*`. -/
noncomputable def optimalY5 {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (lamStar : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (P *ᵥ (kktX P B dm lamStar).ofLp + (kktS B dm lamStar) • onesVec n + Matrix.diag B)
/-- Definitional unfolding of `optimalY5`. -/
theorem optimalY5_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lamStar : ℝ) :
    optimalY5 P B dm lamStar =
      WithLp.toLp 2
        (P *ᵥ (kktX P B dm lamStar).ofLp + (kktS B dm lamStar) • onesVec n + Matrix.diag B) := by
  rfl
/-- Underlying coordinate vector of `optimalY5 P B dm lamStar`. -/
@[simp, grind =] theorem ofLp_optimalY5 {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n)) (lamStar : ℝ) :
    (optimalY5 P B dm lamStar).ofLp =
      P *ᵥ (kktX P B dm lamStar).ofLp + (kktS B dm lamStar) • onesVec n + Matrix.diag B := by rfl

/-! ### Receiver position recovery -/

/-- Closed-form receiver position estimator `q = (1 / 2) (Pᵀ P)⁻¹ Pᵀ (b - y*)` recovering the
receiver coordinates in `EuclideanSpace ℝ (Fin r)` from `y*`. -/
noncomputable def receiverPos {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (yStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ (Matrix.diag B - yStar.ofLp))))
/-- Definitional unfolding of `receiverPos`. -/
theorem receiverPos_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (yStar : EuclideanSpace ℝ (Fin n)) :
    receiverPos P B yStar =
      WithLp.toLp 2
        ((1 / 2 : ℝ) • ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ (Matrix.diag B - yStar.ofLp)))) := by rfl
/-- Underlying coordinate vector of `receiverPos P B yStar`. -/
@[simp, grind =] theorem ofLp_receiverPos {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (yStar : EuclideanSpace ℝ (Fin n)) :
    (receiverPos P B yStar).ofLp =
      (1 / 2 : ℝ) • ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ (Matrix.diag B - yStar.ofLp))) := by rfl

end Papers.arxiv_2507_04358
