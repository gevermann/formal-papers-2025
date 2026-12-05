module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.SaddlePoint

/-!
# Block Carriers and Primal-Dual DAMA Definitions

Foundational Euclidean block carriers, consensus projections, distributed minimax objectives, and
unified primal-dual recursion definitions for the Decentralized Accelerated Minimax Approach
(**DAMA**).

## Main declarations

* `LocalVec`, `BlockVec`, `BlockMat`, `blockCol`, `blockSlice`, `blockColEquiv`: local Euclidean
  spaces `ℝ^d`, network-augmented stacked spaces `ℝ^{K d}`, and the linear equivalence between
  `K`-tuples of local vectors and stacked block vectors.
* `matAct`: action of real matrices on `EuclideanSpace` equipped with its canonical `L²` inner
  product and operator norm.
* `centroid`, `consensusVec`, `onesMat`, `consensusMat`, `IsInConsensus`: network average, stacked
  consensus embedding `𝟙_K ⊗ x̄`, consensus projection matrix `(K⁻¹ 𝟙_K 𝟙_Kᵀ) ⊗ I_d`, and
  orthogonal consensus-disagreement decomposition.
* `globalCost`, `onlineLocalCost`, `offlineLocalCost`, `networkCost`, `stackedGradX`,
  `stackedGradY`: distributed minimax objectives, online/offline local losses, consensus saddle
  equivalence, and stacked local gradient operators.
* `HasConsensusNullspace`, `primalAugLagrangian`, `dualAugLagrangian`, `damaDetPenaltyStep`,
  `damaDetStep`: consensus nullspace condition, two-level augmented Lagrangians, and deterministic
  primal-dual recursions with exact equivalence under `C = I - C̄`.
* `CombinationMatrices`, `PrimalDualState`, `damaPrimalDualStep`, `damaTrajectory`: combination
  matrix tuple `(𝒜_x, 𝒜_y, ℬ_x, ℬ_y, 𝒞_x, 𝒞_y)` and stochastic primal-dual DAMA recursion.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Sections 1 and 2.1, and Section 3.1 preamble):
  equations `\eqref{main:sec1:problem}`–`\eqref{main:sec1:problem_stochastic}`,
  `\eqref{main:sec1:problem_stochastic2}`, `\eqref{main:sec2.1:two_level_X}`,
  `\eqref{main:BxbYyCxCy}`, `\eqref{main:sec2.1:two_level_X_formu1}`,
  `\eqref{main:sec2.1:two_level_X_formu2}`,
  `\eqref{main:sec2.1:two_level_Y_reformu1}`–`\eqref{main:sec2.1:two_level_Y_reformu4}`,
  `\eqref{main:sec2.1:determin_final1}`–`\eqref{main:sec2.1:determin_final4}`,
  `\eqref{main:X_update}`–`\eqref{main:Uy_update}`, and
  `\eqref{main:convergence_criterion}`–`1101`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_13920

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator Kronecker

noncomputable section

/-! ### 1. Euclidean Local & Network-Augmented Block Spaces -/

/-- Local Euclidean parameter space `ℝ^d` owned by each agent. -/
abbrev LocalVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Network-augmented block Euclidean space `ℝ^{K d}` stacking `K` local vectors in `ℝ^d`. -/
abbrev BlockVec (K d : ℕ) : Type := EuclideanSpace ℝ (Fin K × Fin d)

/-- Real square block matrix acting on `BlockVec K d`. -/
abbrev BlockMat (K d : ℕ) : Type := Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ

/-- Stacks `K` local vectors `x : Fin K → LocalVec d` into `col{x_1, …, x_K} ∈ ℝ^{K d}`. -/
def blockCol {K d : ℕ} (x : Fin K → LocalVec d) : BlockVec K d :=
  WithLp.toLp 2 (fun p : Fin K × Fin d ↦ (x p.1).ofLp p.2)

theorem blockCol_def {K d : ℕ} (x : Fin K → LocalVec d) :
    blockCol x = WithLp.toLp 2 (fun p : Fin K × Fin d ↦ (x p.1).ofLp p.2) := rfl

@[simp, grind =] theorem blockCol_apply {K d : ℕ} (x : Fin K → LocalVec d) (p : Fin K × Fin d) :
    blockCol x p = x p.1 p.2 := rfl

/-- Extracts the `k`-th agent's local vector `x_k ∈ ℝ^d` from `X ∈ ℝ^{K d}`. -/
def blockSlice {K d : ℕ} (X : BlockVec K d) (k : Fin K) : LocalVec d :=
  WithLp.toLp 2 (fun j : Fin d ↦ X.ofLp (k, j))

theorem blockSlice_def {K d : ℕ} (X : BlockVec K d) (k : Fin K) :
    blockSlice X k = WithLp.toLp 2 (fun j : Fin d ↦ X.ofLp (k, j)) := rfl

@[simp, grind =] theorem blockSlice_apply {K d : ℕ} (X : BlockVec K d) (k : Fin K) (j : Fin d) :
    blockSlice X k j = X (k, j) := rfl

/-- Two block vectors are equal if and only if all `K` of their local block slices agree. -/
theorem blockVec_ext {K d : ℕ} {X Y : BlockVec K d}
    (h : ∀ k : Fin K, blockSlice X k = blockSlice Y k) : X = Y := by
  ext ⟨k, j⟩; exact congrArg (fun v : LocalVec d ↦ v j) (h k)

@[simp, grind =] theorem blockSlice_blockCol {K d : ℕ} (x : Fin K → LocalVec d) (k : Fin K) :
    blockSlice (blockCol x) k = x k := by ext j; rfl
@[simp, grind =] theorem blockCol_blockSlice {K d : ℕ} (X : BlockVec K d) :
    blockCol (blockSlice X) = X := by ext ⟨k, j⟩; rfl
@[simp, grind =] theorem blockSlice_zero {K d : ℕ} (k : Fin K) :
    blockSlice (0 : BlockVec K d) k = 0 := by ext j; rfl
@[simp, grind =] theorem blockSlice_add {K d : ℕ} (X Y : BlockVec K d) (k : Fin K) :
    blockSlice (X + Y) k = blockSlice X k + blockSlice Y k := by ext j; rfl
@[simp, grind =] theorem blockSlice_sub {K d : ℕ} (X Y : BlockVec K d) (k : Fin K) :
    blockSlice (X - Y) k = blockSlice X k - blockSlice Y k := by ext j; rfl
@[simp, grind =] theorem blockSlice_neg {K d : ℕ} (X : BlockVec K d) (k : Fin K) :
    blockSlice (-X) k = -blockSlice X k := by ext j; rfl
@[simp, grind =] theorem blockSlice_smul {K d : ℕ} (c : ℝ) (X : BlockVec K d) (k : Fin K) :
    blockSlice (c • X) k = c • blockSlice X k := by ext j; rfl

@[simp, grind =] theorem blockSlice_sum {ι : Type*} {K d : ℕ} (s : Finset ι)
    (f : ι → BlockVec K d) (k : Fin K) :
    blockSlice (∑ i ∈ s, f i) k = ∑ i ∈ s, blockSlice (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem blockCol_zero {K d : ℕ} :
    blockCol (0 : Fin K → LocalVec d) = 0 := by ext ⟨k, j⟩; rfl
@[simp, grind =] theorem blockCol_add {K d : ℕ} (x y : Fin K → LocalVec d) :
    blockCol (x + y) = blockCol x + blockCol y := by ext ⟨k, j⟩; rfl
@[simp, grind =] theorem blockCol_sub {K d : ℕ} (x y : Fin K → LocalVec d) :
    blockCol (x - y) = blockCol x - blockCol y := by ext ⟨k, j⟩; rfl
@[simp, grind =] theorem blockCol_neg {K d : ℕ} (x : Fin K → LocalVec d) :
    blockCol (-x) = -blockCol x := by ext ⟨k, j⟩; rfl
@[simp, grind =] theorem blockCol_smul {K d : ℕ} (c : ℝ) (x : Fin K → LocalVec d) :
    blockCol (c • x) = c • blockCol x := by ext ⟨k, j⟩; rfl

/-- Canonical `ℝ`-linear equivalence `(Fin K → LocalVec d) ≃ₗ[ℝ] BlockVec K d` stacking `K` local
vectors into a network block vector and slicing back into agent components. -/
def blockColEquiv (K d : ℕ) : (Fin K → LocalVec d) ≃ₗ[ℝ] BlockVec K d where
  toFun := blockCol
  invFun := blockSlice
  map_add' := blockCol_add
  map_smul' := blockCol_smul
  left_inv x := funext (blockSlice_blockCol x)
  right_inv := blockCol_blockSlice

@[simp, grind =] theorem blockColEquiv_apply (K d : ℕ) (x : Fin K → LocalVec d) :
    blockColEquiv K d x = blockCol x := rfl
@[simp, grind =] theorem blockColEquiv_symm_apply (K d : ℕ) (X : BlockVec K d) :
    (blockColEquiv K d).symm X = blockSlice X := rfl

/-- The Euclidean inner product on `BlockVec K d` decomposes as the sum of agentwise local inner
products. -/
theorem inner_blockVec_eq_sum {K d : ℕ} (X Y : BlockVec K d) :
    ⟪X, Y⟫ = ∑ k : Fin K, ⟪blockSlice X k, blockSlice Y k⟫ := by
  simp only [PiLp.inner_apply, blockSlice_apply]; exact Fintype.sum_prod_type _

/-- The squared Euclidean norm on `BlockVec K d` equals the sum of squared local norms across
agents. -/
theorem norm_blockVec_sq_eq_sum {K d : ℕ} (X : BlockVec K d) :
    ‖X‖ ^ 2 = ∑ k : Fin K, ‖blockSlice X k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, blockSlice_apply]; exact Fintype.sum_prod_type _

/-- The squared Euclidean norm of `blockCol x` equals `∑ k, ‖x k‖ ^ 2`. -/
@[simp, grind =] theorem norm_blockCol_sq {K d : ℕ} (x : Fin K → LocalVec d) :
    ‖blockCol x‖ ^ 2 = ∑ k : Fin K, ‖x k‖ ^ 2 := by simp [norm_blockVec_sq_eq_sum]

/-- Action of a real matrix `A : Matrix κ ι ℝ` on `EuclideanSpace ℝ ι` via matrix-vector
multiplication. -/
def matAct {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ κ := WithLp.toLp 2 (A *ᵥ v.ofLp)

theorem matAct_def {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matAct A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

@[simp, grind =] theorem ofLp_matAct {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : (matAct A v).ofLp = A *ᵥ v.ofLp := rfl

/-- Agreement between `matAct A` and `Matrix.toEuclideanLin A`. -/
theorem matAct_eq_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matAct A v = Matrix.toEuclideanLin A v := by rw [matAct, Matrix.toLpLin_apply]

@[simp, grind =] theorem matAct_zero {ι κ : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    matAct (0 : Matrix κ ι ℝ) v = 0 := by ext i; simp [matAct]
@[simp, grind =] theorem matAct_zero_right {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) :
    matAct A (0 : EuclideanSpace ℝ ι) = 0 := by ext i; simp [matAct]
@[simp, grind =] theorem matAct_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : matAct (1 : Matrix ι ι ℝ) v = v := by ext i; simp [matAct]
@[simp, grind =] theorem matAct_add {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (u v : EuclideanSpace ℝ ι) : matAct A (u + v) = matAct A u + matAct A v := by
  ext i; simp [matAct, Matrix.mulVec_add]
@[simp, grind =] theorem matAct_sub {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (u v : EuclideanSpace ℝ ι) : matAct A (u - v) = matAct A u - matAct A v := by
  ext i; simp [matAct, Matrix.mulVec_sub]
@[simp, grind =] theorem matAct_neg {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : matAct A (-v) = -matAct A v := by
  ext i; simp [matAct, Matrix.mulVec_neg]
@[simp, grind =] theorem matAct_smul {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ ι) : matAct A (c • v) = c • matAct A v := by
  ext i; simp [matAct, Matrix.mulVec_smul]
@[simp, grind =] theorem matAct_add_left {ι κ : Type*} [Fintype ι] (A B : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : matAct (A + B) v = matAct A v + matAct B v := by
  ext i; simp [matAct, Matrix.add_mulVec]
@[simp, grind =] theorem matAct_sub_left {ι κ : Type*} [Fintype ι] (A B : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : matAct (A - B) v = matAct A v - matAct B v := by
  ext i; simp [matAct, Matrix.sub_mulVec]
@[simp, grind =] theorem matAct_neg_left {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : matAct (-A) v = -matAct A v := by
  ext i; simp [matAct, Matrix.neg_mulVec]
@[simp, grind =] theorem matAct_smul_left {ι κ : Type*} [Fintype ι] (c : ℝ) (A : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) : matAct (c • A) v = c • matAct A v := by
  ext i; simp [matAct, Matrix.smul_mulVec]

/-- Associativity of `matAct` with matrix multiplication. -/
@[simp, grind =] theorem matAct_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix μ κ ℝ) (B : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matAct (A * B) v = matAct A (matAct B v) := by ext i; simp [matAct, Matrix.mulVec_mulVec]

/-- Euclidean adjointness of `matAct A` with respect to matrix transpose `Aᵀ`. -/
theorem inner_matAct_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪matAct A u, v⟫ = ⟪u, matAct Aᵀ v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_matAct, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem inner_matAct_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪u, matAct A v⟫ = ⟪matAct Aᵀ u, v⟫ := by
  rw [real_inner_comm, inner_matAct_left, real_inner_comm]

/-- Submultiplicative `L²` operator-norm bound `‖matAct A v‖ ≤ ‖A‖ * ‖v‖`. -/
theorem norm_matAct_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖matAct A v‖ ≤ ‖A‖ * ‖v‖ := by simpa [matAct] using Matrix.l2_opNorm_mulVec A v

/-- Action of a Kronecker-lifted mixing matrix `W ⊗ₖ I_d` on the `k`-th block slice. -/
@[simp, grind =] theorem blockSlice_matAct_kronecker_one {K d : ℕ}
    (W : Matrix (Fin K) (Fin K) ℝ) (X : BlockVec K d) (k : Fin K) :
    blockSlice (matAct (W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) X) k =
      ∑ l : Fin K, W k l • blockSlice X l := by
  ext j; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, WithLp.ofLp_sum]

/-! ### 2. Network Centroid & Consensus Subspace (`\eqref{main:convergence_criterion}`–`1101`) -/

/-- Network centroid `(1 / K) ∑_{k=1}^K x_k ∈ ℝ^d` of a stacked block vector `X ∈ ℝ^{K d}`. -/
def centroid {K d : ℕ} (X : BlockVec K d) : LocalVec d :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, blockSlice X k

theorem centroid_def {K d : ℕ} (X : BlockVec K d) :
    centroid X = (K : ℝ)⁻¹ • ∑ k : Fin K, blockSlice X k := rfl

/-- Consensus block vector `𝟙_K ⊗ x̄ = col{x̄, …, x̄} ∈ ℝ^{K d}` replicating `x̄ ∈ ℝ^d`. -/
def consensusVec (K : ℕ) {d : ℕ} (xBar : LocalVec d) : BlockVec K d := blockCol (fun _ ↦ xBar)

theorem consensusVec_def (K : ℕ) {d : ℕ} (xBar : LocalVec d) :
    consensusVec K xBar = blockCol (fun _ ↦ xBar) := rfl

/-- All-ones `K × K` real matrix `𝟙_K 𝟙_Kᵀ`. -/
def onesMat (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem onesMat_def (K : ℕ) : onesMat K = Matrix.of (fun _ _ ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem onesMat_apply (K : ℕ) (k l : Fin K) : onesMat K k l = 1 := rfl
@[simp] theorem onesMat_transpose (K : ℕ) : (onesMat K)ᵀ = onesMat K := by ext k l; rfl
@[simp] theorem onesMat_mul_self (K : ℕ) : onesMat K * onesMat K = (K : ℝ) • onesMat K := by
  ext k l; simp [Matrix.mul_apply]

/-- Network consensus projection matrix `((1 / K) 𝟙_K 𝟙_Kᵀ) ⊗ₖ I_d`. -/
def consensusMat (K d : ℕ) : BlockMat K d :=
  ((K : ℝ)⁻¹ • onesMat K) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem consensusMat_def (K d : ℕ) :
    consensusMat K d = ((K : ℝ)⁻¹ • onesMat K) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =] theorem blockSlice_consensusVec (K : ℕ) {d : ℕ} (xBar : LocalVec d) (k : Fin K) :
    blockSlice (consensusVec K xBar) k = xBar := blockSlice_blockCol (fun _ ↦ xBar) k
@[simp, grind =] theorem consensusVec_zero (K d : ℕ) :
    consensusVec K (0 : LocalVec d) = 0 := by apply blockVec_ext; intro k; simp
@[simp, grind =] theorem consensusVec_add (K : ℕ) {d : ℕ} (x y : LocalVec d) :
    consensusVec K (x + y) = consensusVec K x + consensusVec K y := by
  apply blockVec_ext; intro k; simp
@[simp, grind =] theorem consensusVec_sub (K : ℕ) {d : ℕ} (x y : LocalVec d) :
    consensusVec K (x - y) = consensusVec K x - consensusVec K y := by
  apply blockVec_ext; intro k; simp
@[simp, grind =] theorem consensusVec_neg (K : ℕ) {d : ℕ} (x : LocalVec d) :
    consensusVec K (-x) = -consensusVec K x := by apply blockVec_ext; intro k; simp
@[simp, grind =] theorem consensusVec_smul (K : ℕ) {d : ℕ} (c : ℝ) (x : LocalVec d) :
    consensusVec K (c • x) = c • consensusVec K x := by apply blockVec_ext; intro k; simp
@[simp, grind =] theorem norm_consensusVec_sq (K : ℕ) {d : ℕ} (xBar : LocalVec d) :
    ‖consensusVec K xBar‖ ^ 2 = (K : ℝ) * ‖xBar‖ ^ 2 := by simp [norm_blockVec_sq_eq_sum]

@[simp, grind =] theorem centroid_zero {K d : ℕ} :
    centroid (0 : BlockVec K d) = 0 := by simp [centroid]
@[simp, grind =] theorem centroid_add {K d : ℕ} (X Y : BlockVec K d) :
    centroid (X + Y) = centroid X + centroid Y := by
  simp [centroid, Finset.sum_add_distrib, smul_add]
@[simp, grind =] theorem centroid_sub {K d : ℕ} (X Y : BlockVec K d) :
    centroid (X - Y) = centroid X - centroid Y := by
  simp [centroid, Finset.sum_sub_distrib, smul_sub]
@[simp, grind =] theorem centroid_neg {K d : ℕ} (X : BlockVec K d) :
    centroid (-X) = -centroid X := by simp [centroid]
@[simp, grind =] theorem centroid_smul {K d : ℕ} (c : ℝ) (X : BlockVec K d) :
    centroid (c • X) = c • centroid X := by
  simp only [centroid, blockSlice_smul, ← Finset.smul_sum, smul_smul]; rw [mul_comm]

@[simp, grind =] theorem centroid_consensusVec {K d : ℕ} [NeZero K] (xBar : LocalVec d) :
    centroid (consensusVec K xBar) = xBar := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [centroid]
  simp only [blockSlice_consensusVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, inv_mul_cancel₀ hK, one_smul]

/-- Applying `consensusMat K d` projects any block vector `X` onto `consensusVec K (centroid X)`. -/
@[simp, grind =] theorem matAct_consensusMat {K d : ℕ} (X : BlockVec K d) :
    matAct (consensusMat K d) X = consensusVec K (centroid X) := by
  apply blockVec_ext; intro k; simp [consensusMat, centroid, Finset.smul_sum]

@[simp] theorem consensusMat_transpose (K d : ℕ) :
    (consensusMat K d)ᵀ = consensusMat K d := by
  ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  simp [consensusMat, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

/-- Idempotence `(consensusMat K d)^2 = consensusMat K d` for `K ≠ 0`. -/
@[simp] theorem consensusMat_mul_self (K d : ℕ) [NeZero K] :
    consensusMat K d * consensusMat K d = consensusMat K d := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [consensusMat, ← Matrix.mul_kronecker_mul, smul_mul_smul_comm, onesMat_mul_self, mul_one,
    smul_smul]
  congr 2
  field_simp [hK]

/-- Every consensus vector `𝟙_K ⊗ x̄` is orthogonal to `X - 𝟙_K ⊗ centroid X`. -/
@[simp] theorem inner_consensusVec_sub_centroid_eq_zero {K d : ℕ} [NeZero K]
    (xBar : LocalVec d) (X : BlockVec K d) :
    ⟪consensusVec K xBar, X - consensusVec K (centroid X)⟫ = 0 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [inner_blockVec_eq_sum]
  simp only [blockSlice_consensusVec, blockSlice_sub, ← inner_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [centroid, smul_smul, mul_inv_cancel₀ hK, one_smul, sub_self, inner_zero_right]

@[simp] theorem inner_sub_centroid_consensusVec_eq_zero {K d : ℕ} [NeZero K]
    (X : BlockVec K d) (xBar : LocalVec d) :
    ⟪X - consensusVec K (centroid X), consensusVec K xBar⟫ = 0 := by
  rw [real_inner_comm, inner_consensusVec_sub_centroid_eq_zero]

/-- Disagreement norm identity `‖X - 𝟙_K ⊗ centroid X‖² = ∑_{k=1}^K ‖x_k - centroid X‖²`. -/
theorem norm_sub_consensusVec_centroid_sq {K d : ℕ} (X : BlockVec K d) :
    ‖X - consensusVec K (centroid X)‖ ^ 2 =
      ∑ k : Fin K, ‖blockSlice X k - centroid X‖ ^ 2 := by simp [norm_blockVec_sq_eq_sum]

/-- Pythagorean consensus-disagreement decomposition
`‖X‖² = K ‖centroid X‖² + ‖X - 𝟙_K ⊗ centroid X‖²`. -/
theorem norm_sq_eq_consensus_add_disagreement {K d : ℕ} [NeZero K] (X : BlockVec K d) :
    ‖X‖ ^ 2 = (K : ℝ) * ‖centroid X‖ ^ 2 + ‖X - consensusVec K (centroid X)‖ ^ 2 := by
  have hsplit : X = consensusVec K (centroid X) + (X - consensusVec K (centroid X)) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, inner_consensusVec_sub_centroid_eq_zero, norm_consensusVec_sq]
  ring

/-- Consensus predicate `x_1 = ⋯ = x_K` on a network block vector `X ∈ ℝ^{K d}`. -/
def IsInConsensus {K d : ℕ} (X : BlockVec K d) : Prop :=
  ∀ k₁ k₂ : Fin K, blockSlice X k₁ = blockSlice X k₂

theorem isInConsensus_iff {K d : ℕ} (X : BlockVec K d) :
    IsInConsensus X ↔ ∀ k₁ k₂ : Fin K, blockSlice X k₁ = blockSlice X k₂ := Iff.rfl

@[simp] theorem isInConsensus_consensusVec (K : ℕ) {d : ℕ} (xBar : LocalVec d) :
    IsInConsensus (consensusVec K xBar) := fun _ _ ↦ by simp

@[simp] theorem isInConsensus_zero {K d : ℕ} : IsInConsensus (0 : BlockVec K d) :=
  fun _ _ ↦ by simp

/-- For `K ≠ 0`, `X` is in consensus iff `X = consensusVec K xBar` for some `xBar ∈ ℝ^d`. -/
theorem isInConsensus_iff_exists_consensusVec {K d : ℕ} [NeZero K] (X : BlockVec K d) :
    IsInConsensus X ↔ ∃ xBar : LocalVec d, X = consensusVec K xBar := by
  refine ⟨fun h ↦ ⟨blockSlice X ⟨0, NeZero.pos K⟩, blockVec_ext fun k ↦ ?_⟩, ?_⟩
  · simpa using h k ⟨0, NeZero.pos K⟩
  · rintro ⟨xBar, rfl⟩; exact isInConsensus_consensusVec K xBar

/-- For `K ≠ 0`, `X` is in consensus iff `X = consensusVec K (centroid X)`. -/
theorem isInConsensus_iff_eq_consensusVec_centroid {K d : ℕ} [NeZero K] (X : BlockVec K d) :
    IsInConsensus X ↔ X = consensusVec K (centroid X) := by
  rw [isInConsensus_iff_exists_consensusVec]
  exact ⟨by rintro ⟨xBar, rfl⟩; simp, fun h ↦ ⟨centroid X, h⟩⟩

/-! ### 3. Distributed Minimax Objective & Primal-Dual DAMA Formulation -/

/-- Global minimax objective `J(x, y) = K⁻¹ ∑_{k=1}^K J_k(x, y)` (`\eqref{main:sec1:problem}`). -/
def globalCost {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (x : LocalVec d₁) (y : LocalVec d₂) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, JLoc k x y

theorem globalCost_def {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (x : LocalVec d₁) (y : LocalVec d₂) :
    globalCost JLoc x y = (K : ℝ)⁻¹ * ∑ k : Fin K, JLoc k x y := rfl

/-- Online local objective `J_k(x, y) = ∫ Q_k(x, y; ξ) dμ(ξ)`
(`\eqref{main:sec1:problem_stochastic}`). -/
def onlineLocalCost {d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : MeasureTheory.Measure Ξ) (Q : LocalVec d₁ → LocalVec d₂ → Ξ → ℝ)
    (x : LocalVec d₁) (y : LocalVec d₂) : ℝ := ∫ ξ, Q x y ξ ∂μ

theorem onlineLocalCost_def {d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : MeasureTheory.Measure Ξ) (Q : LocalVec d₁ → LocalVec d₂ → Ξ → ℝ)
    (x : LocalVec d₁) (y : LocalVec d₂) : onlineLocalCost μ Q x y = ∫ ξ, Q x y ξ ∂μ := rfl

/-- Offline empirical local objective `J_k(x, y) = N⁻¹ ∑_{s=1}^N Q_k(x, y; ζ_k(s))`
(`\eqref{main:sec1:problem_stochastic}`). -/
def offlineLocalCost {N d₁ d₂ : ℕ} {Ξ : Type*} (samples : Fin N → Ξ)
    (Q : LocalVec d₁ → LocalVec d₂ → Ξ → ℝ) (x : LocalVec d₁) (y : LocalVec d₂) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, Q x y (samples s)

theorem offlineLocalCost_def {N d₁ d₂ : ℕ} {Ξ : Type*} (samples : Fin N → Ξ)
    (Q : LocalVec d₁ → LocalVec d₂ → Ξ → ℝ) (x : LocalVec d₁) (y : LocalVec d₂) :
    offlineLocalCost samples Q x y = (N : ℝ)⁻¹ * ∑ s : Fin N, Q x y (samples s) := rfl

/-- Network-augmented objective `𝒥(𝒳, 𝒴) = K⁻¹ ∑_{k=1}^K J_k(x_k, y_k)`
(`\eqref{main:sec1:problem_stochastic2}`). -/
def networkCost {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, JLoc k (blockSlice X k) (blockSlice Y k)

theorem networkCost_def {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    networkCost JLoc X Y = (K : ℝ)⁻¹ * ∑ k : Fin K, JLoc k (blockSlice X k) (blockSlice Y k) := rfl

/-- Evaluating `networkCost` on consensus vectors recovers `globalCost`
(`\eqref{main:sec1:problem_stochastic2}`). -/
@[simp, grind =] theorem networkCost_consensusVec {K d₁ d₂ : ℕ}
    (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ) (x : LocalVec d₁) (y : LocalVec d₂) :
    networkCost JLoc (consensusVec K x) (consensusVec K y) = globalCost JLoc x y := by
  simp [networkCost, globalCost]

/-- Saddle-point equivalence between the unconstrained global minimax problem
`\eqref{main:sec1:problem}` and the consensus-constrained network minimax problem
`\eqref{main:sec1:problem_stochastic2}`. -/
@[simp] theorem isSaddlePointOn_consensus_consensusVec_iff {K d₁ d₂ : ℕ} [NeZero K]
    (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (xStar : LocalVec d₁) (yStar : LocalVec d₂) :
    IsSaddlePointOn {X : BlockVec K d₁ | IsInConsensus X} {Y : BlockVec K d₂ | IsInConsensus Y}
        (networkCost JLoc) (consensusVec K xStar) (consensusVec K yStar) ↔
      IsSaddlePointOn Set.univ Set.univ (globalCost JLoc) xStar yStar := by
  constructor
  · intro h x _ y _
    simpa [networkCost_consensusVec] using
      h (consensusVec K x) (isInConsensus_consensusVec K x)
        (consensusVec K y) (isInConsensus_consensusVec K y)
  · intro h X hX Y hY
    rw [(isInConsensus_iff_eq_consensusVec_centroid X).mp hX,
      (isInConsensus_iff_eq_consensusVec_centroid Y).mp hY]
    simpa [networkCost_consensusVec] using h (centroid X) trivial (centroid Y) trivial

/-- A consensus pair `(XStar, YStar)` is a consensus-constrained saddle point of `networkCost` iff
it solves the coupled two-player consensus minimization game `\eqref{main:sec2.1:two_level_X}`. -/
theorem isSaddlePointOn_consensus_iff_coupled_min {K d₁ d₂ : ℕ}
    (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    {XStar : BlockVec K d₁} {YStar : BlockVec K d₂}
    (hX : IsInConsensus XStar) (hY : IsInConsensus YStar) :
    IsSaddlePointOn {X : BlockVec K d₁ | IsInConsensus X} {Y : BlockVec K d₂ | IsInConsensus Y}
        (networkCost JLoc) XStar YStar ↔
      (∀ X : BlockVec K d₁, IsInConsensus X →
          networkCost JLoc XStar YStar ≤ networkCost JLoc X YStar) ∧
        (∀ Y : BlockVec K d₂, IsInConsensus Y →
          -networkCost JLoc XStar YStar ≤ -networkCost JLoc XStar Y) := by
  refine ⟨fun h ↦ ⟨fun X hX' ↦ h X hX' YStar hY, fun Y hY' ↦ neg_le_neg (h XStar hX Y hY')⟩, ?_⟩
  rintro ⟨hminX, hminY⟩ X hX' Y hY'
  exact (neg_le_neg_iff.mp (hminY Y hY')).trans (hminX X hX')

/-- Stacked local `x`-gradient `col{∇_x J_1(x_1, y_1), …, ∇_x J_K(x_K, y_K)} ∈ ℝ^{K d_1}`. -/
def stackedGradX {K d₁ d₂ : ℕ} (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) : BlockVec K d₁ :=
  blockCol (fun k ↦ gradXJ k (blockSlice X k) (blockSlice Y k))

theorem stackedGradX_def {K d₁ d₂ : ℕ} (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    stackedGradX gradXJ X Y = blockCol (fun k ↦ gradXJ k (blockSlice X k) (blockSlice Y k)) := rfl

@[simp, grind =] theorem blockSlice_stackedGradX {K d₁ d₂ : ℕ}
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) (k : Fin K) :
    blockSlice (stackedGradX gradXJ X Y) k = gradXJ k (blockSlice X k) (blockSlice Y k) := by
  simp [stackedGradX]

/-- Stacked local `y`-gradient `col{∇_y J_1(x_1, y_1), …, ∇_y J_K(x_K, y_K)} ∈ ℝ^{K d_2}`. -/
def stackedGradY {K d₁ d₂ : ℕ} (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) : BlockVec K d₂ :=
  blockCol (fun k ↦ gradYJ k (blockSlice X k) (blockSlice Y k))

theorem stackedGradY_def {K d₁ d₂ : ℕ} (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    stackedGradY gradYJ X Y = blockCol (fun k ↦ gradYJ k (blockSlice X k) (blockSlice Y k)) := rfl

@[simp, grind =] theorem blockSlice_stackedGradY {K d₁ d₂ : ℕ}
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) (k : Fin K) :
    blockSlice (stackedGradY gradYJ X Y) k = gradYJ k (blockSlice X k) (blockSlice Y k) := by
  simp [stackedGradY]

/-- The centroid of `stackedGradX` at consensus arguments equals `K⁻¹ ∑_{k=1}^K ∇_x J_k(x, y)`. -/
@[simp, grind =] theorem centroid_stackedGradX_consensusVec {K d₁ d₂ : ℕ}
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (x : LocalVec d₁) (y : LocalVec d₂) :
    centroid (stackedGradX gradXJ (consensusVec K x) (consensusVec K y)) =
      (K : ℝ)⁻¹ • ∑ k : Fin K, gradXJ k x y := by simp [centroid]

/-- The centroid of `stackedGradY` at consensus arguments equals `K⁻¹ ∑_{k=1}^K ∇_y J_k(x, y)`. -/
@[simp, grind =] theorem centroid_stackedGradY_consensusVec {K d₁ d₂ : ℕ}
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (x : LocalVec d₁) (y : LocalVec d₂) :
    centroid (stackedGradY gradYJ (consensusVec K x) (consensusVec K y)) =
      (K : ℝ)⁻¹ • ∑ k : Fin K, gradYJ k x y := by simp [centroid]

/-- Nullspace condition `null(B) = {X ∈ ℝ^{K d} | x_1 = ⋯ = x_K}` (`\eqref{main:BxbYyCxCy}`). -/
def HasConsensusNullspace {K d : ℕ} (B : BlockMat K d) : Prop :=
  ∀ X : BlockVec K d, matAct B X = 0 ↔ IsInConsensus X

theorem hasConsensusNullspace_iff {K d : ℕ} (B : BlockMat K d) :
    HasConsensusNullspace B ↔ ∀ X : BlockVec K d, matAct B X = 0 ↔ IsInConsensus X := Iff.rfl

/-- Equivalence of linear-constraint saddle points `\eqref{main:sec2.1:two_level_X_formu1}` with
consensus-constrained saddle points `\eqref{main:sec1:problem_stochastic2}` under
`HasConsensusNullspace`. -/
theorem isSaddlePointOn_linearConstraint_iff_consensus {K d₁ d₂ : ℕ}
    (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    {Bx : BlockMat K d₁} {By : BlockMat K d₂}
    (hBx : HasConsensusNullspace Bx) (hBy : HasConsensusNullspace By)
    (XStar : BlockVec K d₁) (YStar : BlockVec K d₂) :
    IsSaddlePointOn {X | matAct Bx X = 0} {Y | matAct By Y = 0} (networkCost JLoc) XStar YStar ↔
      IsSaddlePointOn {X | IsInConsensus X} {Y | IsInConsensus Y}
        (networkCost JLoc) XStar YStar := by
  constructor <;> intro h X hX Y hY
  · exact h X ((hBx X).mpr hX) Y ((hBy Y).mpr hY)
  · exact h X ((hBx X).mp hX) Y ((hBy Y).mp hY)

/-- The disagreement projection `I - consensusMat K d` is positive semidefinite and satisfies
`HasConsensusNullspace`, providing a canonical witness for `\eqref{main:BxbYyCxCy}`. -/
theorem hasConsensusNullspace_and_posSemidef_one_sub_consensusMat {K d : ℕ} [NeZero K] :
    HasConsensusNullspace ((1 : BlockMat K d) - consensusMat K d) ∧
      ((1 : BlockMat K d) - consensusMat K d).PosSemidef := by
  refine ⟨fun X ↦ ?_, ?_⟩
  · rw [matAct_sub_left, matAct_one, matAct_consensusMat, sub_eq_zero,
      isInConsensus_iff_eq_consensusVec_centroid]
  · set P : BlockMat K d := (1 : BlockMat K d) - consensusMat K d
    have hP_tr : Pᵀ = P := by simp [P]
    have hP_idem : P * P = P := by simp [P, sub_mul, mul_sub]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hP_tr],
      fun x ↦ ?_⟩
    let X : BlockVec K d := WithLp.toLp 2 x
    have hdot : star x ⬝ᵥ (P *ᵥ x) = ⟪X, matAct P X⟫ := by
      simp [X, PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, ← hP_idem, matAct_mul, inner_matAct_right, hP_tr, real_inner_self_eq_norm_sq]
    positivity

/-- Primal (`x`-player) augmented Lagrangian
`𝒥(𝒳, 𝒴) + μ_x⁻¹ ⟪𝒟_x, ℬ_x 𝒳⟫ + (2 μ_x)⁻¹ ⟪𝒳, 𝒞̄_x 𝒳⟫`
(`\eqref{main:sec2.1:two_level_X_formu2}`). -/
def primalAugLagrangian {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (Bx CxBar : BlockMat K d₁) (μx : ℝ)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) (Dx : BlockVec K d₁) : ℝ :=
  networkCost JLoc X Y + (1 / μx) * ⟪Dx, matAct Bx X⟫ + (1 / (2 * μx)) * ⟪X, matAct CxBar X⟫

theorem primalAugLagrangian_def {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (Bx CxBar : BlockMat K d₁) (μx : ℝ)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) (Dx : BlockVec K d₁) :
    primalAugLagrangian JLoc Bx CxBar μx X Y Dx =
      networkCost JLoc X Y + (1 / μx) * ⟪Dx, matAct Bx X⟫ +
        (1 / (2 * μx)) * ⟪X, matAct CxBar X⟫ := rfl

/-- Maximizer (`y`-player) augmented Lagrangian
`-𝒥(𝒳, 𝒴) + μ_y⁻¹ ⟪𝒟_y, ℬ_y 𝒴⟫ + (2 μ_y)⁻¹ ⟪𝒴, 𝒞̄_y 𝒴⟫`
(`\eqref{main:sec2.1:two_level_X_formu2}`). -/
def dualAugLagrangian {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (By CyBar : BlockMat K d₂) (μy : ℝ)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) (Dy : BlockVec K d₂) : ℝ :=
  -networkCost JLoc X Y + (1 / μy) * ⟪Dy, matAct By Y⟫ + (1 / (2 * μy)) * ⟪Y, matAct CyBar Y⟫

theorem dualAugLagrangian_def {K d₁ d₂ : ℕ} (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    (By CyBar : BlockMat K d₂) (μy : ℝ)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) (Dy : BlockVec K d₂) :
    dualAugLagrangian JLoc By CyBar μy X Y Dy =
      -networkCost JLoc X Y + (1 / μy) * ⟪Dy, matAct By Y⟫ +
        (1 / (2 * μy)) * ⟪Y, matAct CyBar Y⟫ := rfl

/-- On the consensus subspace, `primalAugLagrangian` coincides with `networkCost`. -/
theorem primalAugLagrangian_eq_networkCost_of_isInConsensus {K d₁ d₂ : ℕ}
    (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    {Bx CxBar : BlockMat K d₁} (hBx : HasConsensusNullspace Bx)
    (hCx : HasConsensusNullspace CxBar) (μx : ℝ)
    {X : BlockVec K d₁} (hX : IsInConsensus X) (Y : BlockVec K d₂) (Dx : BlockVec K d₁) :
    primalAugLagrangian JLoc Bx CxBar μx X Y Dx = networkCost JLoc X Y := by
  simp [primalAugLagrangian, (hBx X).mpr hX, (hCx X).mpr hX]

/-- On the consensus subspace, `dualAugLagrangian` coincides with `-networkCost`. -/
theorem dualAugLagrangian_eq_neg_networkCost_of_isInConsensus {K d₁ d₂ : ℕ}
    (JLoc : Fin K → LocalVec d₁ → LocalVec d₂ → ℝ)
    {By CyBar : BlockMat K d₂} (hBy : HasConsensusNullspace By)
    (hCy : HasConsensusNullspace CyBar) (μy : ℝ)
    (X : BlockVec K d₁) {Y : BlockVec K d₂} (hY : IsInConsensus Y) (Dy : BlockVec K d₂) :
    dualAugLagrangian JLoc By CyBar μy X Y Dy = -networkCost JLoc X Y := by
  simp [dualAugLagrangian, (hBy Y).mpr hY, (hCy Y).mpr hY]

/-- Block combination matrices `(𝒜_x, 𝒜_y, ℬ_x, ℬ_y, 𝒞_x, 𝒞_y)` parameterizing unified DAMA
primal-dual decentralized strategies. -/
@[ext]
structure CombinationMatrices (K d₁ d₂ : ℕ) where
  /-- Outer primal (`x`) mixing matrix `𝒜_x ∈ ℝ^{K d_1 × K d_1}`. -/
  matAx : BlockMat K d₁
  /-- Outer maximizer (`y`) mixing matrix `𝒜_y ∈ ℝ^{K d_2 × K d_2}`. -/
  matAy : BlockMat K d₂
  /-- Primal (`x`) consensus-constraint matrix `ℬ_x ∈ ℝ^{K d_1 × K d_1}`. -/
  matBx : BlockMat K d₁
  /-- Maximizer (`y`) consensus-constraint matrix `ℬ_y ∈ ℝ^{K d_2 × K d_2}`. -/
  matBy : BlockMat K d₂
  /-- Inner primal (`x`) combination matrix `𝒞_x ∈ ℝ^{K d_1 × K d_1}`. -/
  matCx : BlockMat K d₁
  /-- Inner maximizer (`y`) combination matrix `𝒞_y ∈ ℝ^{K d_2 × K d_2}`. -/
  matCy : BlockMat K d₂

/-- Network-augmented primal-dual iterate `(𝒳_i, 𝒴_i, 𝒟_{x,i}, 𝒟_{y,i})` of DAMA
(`\eqref{main:X_update}`–`\eqref{main:Uy_update}`). -/
@[ext]
structure PrimalDualState (K d₁ d₂ : ℕ) where
  /-- Stacked primal minimization iterate `𝒳_i ∈ ℝ^{K d_1}`. -/
  x : BlockVec K d₁
  /-- Stacked primal maximization iterate `𝒴_i ∈ ℝ^{K d_2}`. -/
  y : BlockVec K d₂
  /-- Stacked dual multiplier `𝒟_{x,i} ∈ ℝ^{K d_1}` for `ℬ_x 𝒳 = 0`. -/
  dx : BlockVec K d₁
  /-- Stacked dual multiplier `𝒟_{y,i} ∈ ℝ^{K d_2}` for `ℬ_y 𝒴 = 0`. -/
  dy : BlockVec K d₂

/-- Deterministic penalty-form primal-dual iteration before substituting `𝒞 = I - 𝒞̄`
(`\eqref{main:sec2.1:two_level_Y_reformu1}`–`\eqref{main:sec2.1:two_level_Y_reformu4}`). -/
def damaDetPenaltyStep {K d₁ d₂ : ℕ}
    (Ax Bx CxBar : BlockMat K d₁) (Ay By CyBar : BlockMat K d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) : PrimalDualState K d₁ d₂ :=
  let xNext :=
    matAct Ax (s.x - μx • stackedGradX gradXJ s.x s.y - matAct CxBar s.x) - matAct Bx s.dx
  let yNext :=
    matAct Ay (s.y + μy • stackedGradY gradYJ s.x s.y - matAct CyBar s.y) - matAct By s.dy
  { x := xNext, y := yNext, dx := s.dx + matAct Bx xNext, dy := s.dy + matAct By yNext }

/-- One stochastic/approximate-gradient primal-dual step of **DAMA**
(`\eqref{main:X_update}`–`\eqref{main:Uy_update}`). -/
def damaPrimalDualStep {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) (My : BlockVec K d₂) :
    PrimalDualState K d₁ d₂ :=
  let xNext := matAct M.matAx (matAct M.matCx s.x - μx • Mx) - matAct M.matBx s.dx
  let yNext := matAct M.matAy (matAct M.matCy s.y + μy • My) - matAct M.matBy s.dy
  { x := xNext, y := yNext, dx := s.dx + matAct M.matBx xNext, dy := s.dy + matAct M.matBy yNext }

@[simp, grind =] theorem damaPrimalDualStep_x {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) (My : BlockVec K d₂) :
    (damaPrimalDualStep M μx μy s Mx My).x =
      matAct M.matAx (matAct M.matCx s.x - μx • Mx) - matAct M.matBx s.dx := rfl
@[simp, grind =] theorem damaPrimalDualStep_y {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) (My : BlockVec K d₂) :
    (damaPrimalDualStep M μx μy s Mx My).y =
      matAct M.matAy (matAct M.matCy s.y + μy • My) - matAct M.matBy s.dy := rfl
@[simp, grind =] theorem damaPrimalDualStep_dx {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) (My : BlockVec K d₂) :
    (damaPrimalDualStep M μx μy s Mx My).dx =
      s.dx + matAct M.matBx
        (matAct M.matAx (matAct M.matCx s.x - μx • Mx) - matAct M.matBx s.dx) := rfl
@[simp, grind =] theorem damaPrimalDualStep_dy {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) (My : BlockVec K d₂) :
    (damaPrimalDualStep M μx μy s Mx My).dy =
      s.dy + matAct M.matBy
        (matAct M.matAy (matAct M.matCy s.y + μy • My) - matAct M.matBy s.dy) := rfl

/-- Simplified deterministic **DAMA** iteration using exact stacked gradients
(`\eqref{main:sec2.1:determin_final1}`–`\eqref{main:sec2.1:determin_final4}`). -/
def damaDetStep {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) : PrimalDualState K d₁ d₂ :=
  damaPrimalDualStep M μx μy s (stackedGradX gradXJ s.x s.y) (stackedGradY gradYJ s.x s.y)

theorem damaDetStep_def {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (μx μy : ℝ) (s : PrimalDualState K d₁ d₂) :
    damaDetStep M gradXJ gradYJ μx μy s =
      damaPrimalDualStep M μx μy s
        (stackedGradX gradXJ s.x s.y) (stackedGradY gradYJ s.x s.y) := rfl

/-- Exact equivalence between the penalty-form deterministic recursion
`\eqref{main:sec2.1:two_level_Y_reformu1}`–`\eqref{main:sec2.1:two_level_Y_reformu4}` and the
simplified deterministic **DAMA** recursion
`\eqref{main:sec2.1:determin_final1}`–`\eqref{main:sec2.1:determin_final4}` under
`𝒞_x = I - 𝒞̄_x` and `𝒞_y = I - 𝒞̄_y`. -/
theorem damaDetPenaltyStep_eq_damaDetStep {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    {CxBar : BlockMat K d₁} {CyBar : BlockMat K d₂}
    (hCx : M.matCx = 1 - CxBar) (hCy : M.matCy = 1 - CyBar)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (μx μy : ℝ) :
    damaDetPenaltyStep M.matAx M.matBx CxBar M.matAy M.matBy CyBar gradXJ gradYJ μx μy =
      damaDetStep M gradXJ gradYJ μx μy := by
  funext s
  have hx : s.x - μx • stackedGradX gradXJ s.x s.y - matAct CxBar s.x =
      matAct M.matCx s.x - μx • stackedGradX gradXJ s.x s.y := by
    rw [hCx, matAct_sub_left, matAct_one]; abel
  have hy : s.y + μy • stackedGradY gradYJ s.x s.y - matAct CyBar s.y =
      matAct M.matCy s.y + μy • stackedGradY gradYJ s.x s.y := by
    rw [hCy, matAct_sub_left, matAct_one]; abel
  ext <;> simp [damaDetPenaltyStep, damaDetStep, hx, hy]

/-- Primal-dual **DAMA** trajectory generated from initial state `init` by a sequence of block
gradient estimators `(Mx, My)` (`\eqref{main:X_update}`–`\eqref{main:Uy_update}`). -/
def damaTrajectory {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    ℕ → PrimalDualState K d₁ d₂
  | 0 => init
  | i + 1 => damaPrimalDualStep M μx μy (damaTrajectory M μx μy init Mx My i) (Mx i) (My i)

@[simp, grind =] theorem damaTrajectory_zero {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    damaTrajectory M μx μy init Mx My 0 = init := rfl
@[simp, grind =] theorem damaTrajectory_succ {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    damaTrajectory M μx μy init Mx My (i + 1) =
      damaPrimalDualStep M μx μy (damaTrajectory M μx μy init Mx My i) (Mx i) (My i) := rfl

/-- Exact dual update identity `𝒟_{x,i+1} = 𝒟_{x,i} + ℬ_x 𝒳_{i+1}` (`\eqref{main:Ux_update}`). -/
theorem damaTrajectory_dx_succ {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 1)).dx =
      (damaTrajectory M μx μy init Mx My i).dx +
        matAct M.matBx (damaTrajectory M μx μy init Mx My (i + 1)).x := rfl

/-- Exact dual update identity `𝒟_{y,i+1} = 𝒟_{y,i} + ℬ_y 𝒴_{i+1}` (`\eqref{main:Uy_update}`). -/
theorem damaTrajectory_dy_succ {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 1)).dy =
      (damaTrajectory M μx μy init Mx My i).dy +
        matAct M.matBy (damaTrajectory M μx μy init Mx My (i + 1)).y := rfl

end

end Papers.arxiv_2512_13920
