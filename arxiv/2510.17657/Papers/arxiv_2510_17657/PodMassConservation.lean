module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmaria Viola, Alessandro Della Pia,
   Ioannis Kevrekidis, Lucia Russo, Constantinos Siettos, "PDE-Free Mass-Constrained Learning of
   Complex Systems with Hidden States", arXiv:2510.17657v3,
   https://arxiv.org/abs/2510.17657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Proper Orthogonal Decomposition, Equation-Free Lifting, and Mass Conservation

This module formalizes under standard Lean axioms the three-tier Equation-Free reduced-order
modeling architecture, Proper Orthogonal Decomposition (POD) via Sirovich's method of snapshots and
truncated singular value decomposition, and mass conservation of POD reconstruction and lifting
from `arXiv:2510.17657v3`:

1. **Snapshot matrices and mass normalization (`onesVec`, `snapshotMass`, `snapshotCol`,
   `IsMassNormalized`)**: discrete spatial grid mass `∑ i, x i = 1_N ⬝ᵥ x`, Euclidean snapshot
   columns, and columnwise unit-mass normalization `1_Nᵀ X = 1_Mᵀ`.
2. **Three-tier Equation-Free operators (`latentToPhysicalStep`, `equationFreeOperator`,
   `preimageError`)**: composition `S_T^X = L ∘ S_T ∘ Φ` of encoder `Φ`, latent evolution `S_T`,
   and lifting operator `L`, pre-image consistency error `‖Φ(L(y*)) - y*‖₂`, and exact transfer of
   total mass conservation from `L` to single-step and `k`-step iterated latent rollouts for any
   surrogate dynamics `S_T`.
3. **Temporal centering and exact rank drop (`centeringMatrix`, `temporalMean`,
   `centeredSnapshots`, `rank_centeredSnapshots_add_one`)**: symmetry, idempotence, and all-ones
   kernel of `H = I_M - M⁻¹ 1_M 1_Mᵀ`, entrywise fluctuation decomposition `X̃ = X H`, unit mass of
   the temporal mean, zero column mass `1_Nᵀ X̃ = 0_Mᵀ` of centered snapshots, and the exact rank
   identity `rank(X̃) + 1 = rank(X)` for unit-mass normalized datasets.
4. **Sirovich method of snapshots (`podSnapshotGram`, `sirovichMode`)**: symmetry and positive
   semidefiniteness of `Xᵀ X`, orthonormality and spatial covariance eigenvector property of
   snapshot modes `φ_i = λ_i⁻¹/² X ψ_i`, and zero fluctuation mass for centered snapshots.
5. **Full SVD left singular bases and POD mass conservation (`podSigmaMatrix`,
   `IsLeftSingularBasis`, `podModeMatrix`, `podEncode`, `podReconstruct`, `podDecode`)**:
   unconditional existence of full left singular bases aligned with `Matrix.truncatedSVD`,
   Mirsky–Eckart–Young optimality and spectral-gap uniqueness of `U_d U_dᵀ A`, unconditional mass
   conservation `1_Nᵀ X̂ = 1_Mᵀ` of POD reconstruction for all `d ≤ N`, active-mode orthogonality
   `1_Nᵀ U_d = 0_dᵀ` and out-of-sample affine POD decoding mass conservation for
   `d ≤ rank(X̃)`, and a strictly positive normalized `2 × 3` counterexample showing that
   `1_Nᵀ U_d = 0_dᵀ` fails at `d = rank(X)` while `1_Nᵀ X̂ = 1_Mᵀ` still holds.

## Main declarations

- `Papers.«arxiv-2510.17657».onesVec`, `Papers.«arxiv-2510.17657».snapshotMass`,
  `Papers.«arxiv-2510.17657».snapshotCol`, `Papers.«arxiv-2510.17657».IsMassNormalized`,
  `Papers.«arxiv-2510.17657».isMassNormalized_iff_vecMul_onesVec`: snapshot mass and row-vector
  characterization `1_Nᵀ X = 1_Mᵀ`.
- `Papers.«arxiv-2510.17657».latentToPhysicalStep`,
  `Papers.«arxiv-2510.17657».equationFreeOperator`, `Papers.«arxiv-2510.17657».preimageError`,
  `Papers.«arxiv-2510.17657».snapshotMass_latentToPhysicalStep`,
  `Papers.«arxiv-2510.17657».snapshotMass_equationFreeOperator`,
  `Papers.«arxiv-2510.17657».snapshotMass_equationFreeOperator_iterate`: three-tier Equation-Free
  lifting and horizon-uniform mass conservation.
- `Papers.«arxiv-2510.17657».centeringMatrix`, `Papers.«arxiv-2510.17657».temporalMean`,
  `Papers.«arxiv-2510.17657».centeredSnapshots`,
  `Papers.«arxiv-2510.17657».vecMul_onesVec_centeredSnapshots`,
  `Papers.«arxiv-2510.17657».rank_centeredSnapshots_add_one`: temporal centering, zero centered
  column sums, and exact rank drop `rank(X̃) = rank(X) - 1`.
- `Papers.«arxiv-2510.17657».podSnapshotGram`, `Papers.«arxiv-2510.17657».sirovichMode`,
  `Papers.«arxiv-2510.17657».sirovichMode_orthonormal_pair`,
  `Papers.«arxiv-2510.17657».snapshotMass_sirovichMode_centeredSnapshots`: Sirovich method of
  snapshots and centered mode mass neutrality.
- `Papers.«arxiv-2510.17657».podSigmaMatrix`, `Papers.«arxiv-2510.17657».IsLeftSingularBasis`,
  `Papers.«arxiv-2510.17657».exists_isLeftSingularBasis`,
  `Papers.«arxiv-2510.17657».podModeMatrix`, `Papers.«arxiv-2510.17657».podEncode`,
  `Papers.«arxiv-2510.17657».podReconstruct`, `Papers.«arxiv-2510.17657».podDecode`,
  `Papers.«arxiv-2510.17657».podModeMatrix_mul_eq_truncatedSVD`,
  `Papers.«arxiv-2510.17657».isMassNormalized_podReconstruct`,
  `Papers.«arxiv-2510.17657».vecMul_onesVec_podReconstruct`,
  `Papers.«arxiv-2510.17657».isMassNormalized_truncatedSVD_add_mean`,
  `Papers.«arxiv-2510.17657».vecMul_onesVec_podModeMatrix_eq_zero`,
  `Papers.«arxiv-2510.17657».snapshotMass_podDecode`,
  `Papers.«arxiv-2510.17657».exists_podModeMatrix_vecMul_onesVec_ne_zero_at_rank`: SVD POD bases,
  mass-preserving POD reconstruction and out-of-sample decoding, and boundary rank witness.

## Source correspondence

From `main_revised.tex` (`arXiv:2510.17657v3`):

- Section 2 (`\label{sec:three-tier}`), Eq. `\label{eq:snapshot}` (Eq. (1)): `onesVec`,
  `snapshotMass`, `snapshotCol`, `IsMassNormalized`, `isMassNormalized_iff_vecMul_onesVec`.
- Section 2, Eq. `\label{eq:HD2LDmap}` (Eq. (2)), Eqs. (3)–(5), and Section 2.1
  (`\label{subsec:pca}`), Eq. `\label{liftOP}` (Eq. (6)): `latentToPhysicalStep`,
  `equationFreeOperator`, `preimageError`, `snapshotMass_latentToPhysicalStep`,
  `snapshotMass_equationFreeOperator`, `snapshotMass_latentToPhysicalStep_iterate`,
  `snapshotMass_equationFreeOperator_iterate`.
- Section 2.1.1 (`\label{subsubsec:POD}`), Eq. `\label{eq:POD_def}` (Eq. (7)) and
  Eq. `\label{eq:eigprobQQt}` (Eq. (8)): `temporalMean`, `centeringMatrix`, `centeredSnapshots`,
  `podSnapshotGram`, `sirovichMode`, `podEncode`, `sirovichMode_orthonormal_pair`,
  `snapshotMass_sirovichMode_centeredSnapshots`.
- Section 2.1.1, Proposition 1 (`\label{prop1}`), Eq. `\label{eq:recon_theorem}` (Eq. (11)), and
  Eqs. (9)–(16) (including Eq. (14) on the centered vs. uncentered rank bound):
  `IsLeftSingularBasis`, `exists_isLeftSingularBasis`, `podModeMatrix`, `podReconstruct`,
  `podDecode`, `vecMul_onesVec_centeredSnapshots`, `rank_centeredSnapshots_add_one`,
  `isMassNormalized_podReconstruct`, `vecMul_onesVec_podReconstruct`,
  `isMassNormalized_truncatedSVD_add_mean`, `vecMul_onesVec_podModeMatrix_eq_zero`,
  `snapshotMass_podDecode`, `exists_podModeMatrix_vecMul_onesVec_ne_zero_at_rank`.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2510_17657

/-! ### 1. Snapshot matrices and unit-mass normalization -/

/-- The all-ones vector `(1, …, 1) ∈ ℝⁿ` used to compute discrete grid mass via inner products and
matrix-vector products. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

/-- Every coordinate of `onesVec n` equals `1`. -/
@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- The dot product of `onesVec n` with itself equals `(n : ℝ)`. -/
@[simp, grind =]
theorem onesVec_dotProduct_onesVec (n : ℕ) : onesVec n ⬝ᵥ onesVec n = (n : ℝ) := by
  simp [dotProduct]

/-- Total discrete mass `∑ i, x i` of a spatial snapshot vector `x : Fin N → ℝ`. -/
def snapshotMass {N : ℕ} (x : Fin N → ℝ) : ℝ := ∑ i : Fin N, x i

/-- Definitional formula for `snapshotMass`. -/
theorem snapshotMass_def {N : ℕ} (x : Fin N → ℝ) : snapshotMass x = ∑ i : Fin N, x i := by rfl

/-- The zero vector has zero total mass. -/
@[simp, grind =]
theorem snapshotMass_zero (N : ℕ) : snapshotMass (0 : Fin N → ℝ) = 0 := by
  simp [snapshotMass]

/-- Total mass is additive across spatial fields. -/
@[simp]
theorem snapshotMass_add {N : ℕ} (x y : Fin N → ℝ) :
    snapshotMass (x + y) = snapshotMass x + snapshotMass y := by
  simp [snapshotMass, Finset.sum_add_distrib]

/-- Total mass commutes with negation. -/
@[simp]
theorem snapshotMass_neg {N : ℕ} (x : Fin N → ℝ) :
    snapshotMass (-x) = -snapshotMass x := by
  simp [snapshotMass]

/-- Total mass commutes with subtraction. -/
@[simp]
theorem snapshotMass_sub {N : ℕ} (x y : Fin N → ℝ) :
    snapshotMass (x - y) = snapshotMass x - snapshotMass y := by
  simp [snapshotMass, sub_eq_add_neg, Finset.sum_add_distrib]

/-- Total mass is homogeneous under scalar multiplication. -/
@[simp]
theorem snapshotMass_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    snapshotMass (c • x) = c * snapshotMass x := by
  simp [snapshotMass, Finset.mul_sum]

/-- The all-ones vector on `Fin N` has total mass `(N : ℝ)`. -/
@[simp, grind =]
theorem snapshotMass_onesVec (N : ℕ) : snapshotMass (onesVec N) = (N : ℝ) := by
  simp [snapshotMass]

/-- Total mass equals the dot product against the all-ones vector `onesVec N`. -/
theorem snapshotMass_eq_onesVec_dotProduct {N : ℕ} (x : Fin N → ℝ) :
    snapshotMass x = onesVec N ⬝ᵥ x := by
  simp [snapshotMass, dotProduct]

/-- Left-multiplying a matrix `X` by `onesVec N` computes the total mass of each column. -/
@[simp, grind =]
theorem vecMul_onesVec_apply {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (m : Fin M) :
    (onesVec N ᵥ* X) m = ∑ i : Fin N, X i m := by
  simp [Matrix.vecMul, dotProduct]

/-- The `m`-th column of a snapshot matrix `X ∈ ℝ^{N × M}` viewed in `EuclideanSpace ℝ (Fin N)`. -/
def snapshotCol {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (m : Fin M) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ X i m)

/-- Definitional formula for `snapshotCol`. -/
theorem snapshotCol_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (m : Fin M) :
    snapshotCol X m = WithLp.toLp 2 (fun i ↦ X i m) := by rfl

/-- Coordinate access for `snapshotCol`. -/
@[simp, grind =]
theorem snapshotCol_apply {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (m : Fin M) (i : Fin N) :
    snapshotCol X m i = X i m := by rfl

/-- The total mass of `(snapshotCol X m).ofLp` agrees with entry `m` of `onesVec N ᵥ* X`. -/
theorem snapshotMass_snapshotCol {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (m : Fin M) :
    snapshotMass (snapshotCol X m).ofLp = (onesVec N ᵥ* X) m := by
  simp [snapshotMass, snapshotCol]

/-- A snapshot matrix `X ∈ ℝ^{N × M}` is *unit-mass normalized* if each snapshot column sums to
`1`. -/
def IsMassNormalized {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  ∀ m : Fin M, ∑ i : Fin N, X i m = 1

/-- Definitional unfolding of `IsMassNormalized`. -/
theorem isMassNormalized_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    IsMassNormalized X ↔ ∀ m : Fin M, ∑ i : Fin N, X i m = 1 := by rfl

/-- Simplification characterization of `IsMassNormalized`. -/
@[simp, grind =]
theorem isMassNormalized_iff {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ} :
    IsMassNormalized X ↔ ∀ m : Fin M, ∑ i : Fin N, X i m = 1 := by rfl

/-- Reformulation of `IsMassNormalized` in terms of `snapshotMass` on columns. -/
theorem isMassNormalized_iff_snapshotMass {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ} :
    IsMassNormalized X ↔ ∀ m : Fin M, snapshotMass (fun i ↦ X i m) = 1 := by rfl

/-- Matrix-vector row-sum characterization of unit-mass normalization: every column of `X` sums to
`1` if and only if `1_Nᵀ X = 1_Mᵀ` (`onesVec N ᵥ* X = onesVec M`). -/
theorem isMassNormalized_iff_vecMul_onesVec {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ} :
    IsMassNormalized X ↔ onesVec N ᵥ* X = onesVec M := by
  rw [isMassNormalized_iff, funext_iff]
  simp

/-! ### 2. Three-tier Equation-Free reduced-order operators -/

/-- Latent-to-physical one-step lifting `y ↦ L(S_T(y))`, mapping a latent state `y ∈ ℝᵈ` through a
reduced-order evolution operator `S_T` and lifting decoder `L` back to `ℝᴺ`. -/
def latentToPhysicalStep {N d : ℕ} (L : (Fin d → ℝ) → (Fin N → ℝ))
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) : Fin N → ℝ :=
  L (S_T y)

/-- Definitional formula for `latentToPhysicalStep`. -/
theorem latentToPhysicalStep_def {N d : ℕ} (L : (Fin d → ℝ) → (Fin N → ℝ))
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) :
    latentToPhysicalStep L S_T y = L (S_T y) := by rfl

/-- Evaluation rule for `latentToPhysicalStep`. -/
@[simp, grind =]
theorem latentToPhysicalStep_apply {N d : ℕ} (L : (Fin d → ℝ) → (Fin N → ℝ))
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) :
    latentToPhysicalStep L S_T y = L (S_T y) := by rfl

/-- Full three-tier Equation-Free apparent solution operator `S_T^X = L ∘ S_T ∘ Φ : ℝᴺ → ℝᴺ`
combining manifold encoding `Φ`, latent evolution `S_T`, and lifting `L`. -/
def equationFreeOperator {N d : ℕ} (Φ : (Fin N → ℝ) → (Fin d → ℝ))
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (L : (Fin d → ℝ) → (Fin N → ℝ)) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  L ∘ S_T ∘ Φ

/-- Definitional formula for `equationFreeOperator`. -/
theorem equationFreeOperator_def {N d : ℕ} (Φ : (Fin N → ℝ) → (Fin d → ℝ))
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (L : (Fin d → ℝ) → (Fin N → ℝ)) :
    equationFreeOperator Φ S_T L = L ∘ S_T ∘ Φ := by rfl

/-- Pointwise evaluation of `equationFreeOperator`. -/
@[simp, grind =]
theorem equationFreeOperator_apply {N d : ℕ} (Φ : (Fin N → ℝ) → (Fin d → ℝ))
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (L : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    equationFreeOperator Φ S_T L x = L (S_T (Φ x)) := by rfl

/-- `equationFreeOperator` factors through `latentToPhysicalStep` after encoding by `Φ`. -/
theorem equationFreeOperator_eq_latentToPhysicalStep_comp {N d : ℕ}
    (Φ : (Fin N → ℝ) → (Fin d → ℝ)) (S_T : (Fin d → ℝ) → (Fin d → ℝ))
    (L : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) :
    equationFreeOperator Φ S_T L x = latentToPhysicalStep L S_T (Φ x) := by rfl

/-- Euclidean pre-image consistency residual `‖Φ(L(y*)) - y*‖₂` measuring how accurately a lifting
operator `L` inverts the encoder `Φ` at an out-of-sample latent point `y* ∈ ℝᵈ`. -/
noncomputable def preimageError {N d : ℕ} (Φ : (Fin N → ℝ) → (Fin d → ℝ))
    (L : (Fin d → ℝ) → (Fin N → ℝ)) (yStar : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Φ (L yStar) - yStar)‖

/-- Definitional formula for `preimageError`. -/
theorem preimageError_def {N d : ℕ} (Φ : (Fin N → ℝ) → (Fin d → ℝ))
    (L : (Fin d → ℝ) → (Fin N → ℝ)) (yStar : Fin d → ℝ) :
    preimageError Φ L yStar = ‖WithLp.toLp 2 (Φ (L yStar) - yStar)‖ := by rfl

/-- Pre-image error is nonnegative. -/
theorem preimageError_nonneg {N d : ℕ} (Φ : (Fin N → ℝ) → (Fin d → ℝ))
    (L : (Fin d → ℝ) → (Fin N → ℝ)) (yStar : Fin d → ℝ) :
    0 ≤ preimageError Φ L yStar :=
  norm_nonneg _

/-- Pre-image error vanishes at `y*` if and only if `Φ(L(y*)) = y*` exactly. -/
@[simp, grind =]
theorem preimageError_eq_zero_iff {N d : ℕ} {Φ : (Fin N → ℝ) → (Fin d → ℝ)}
    {L : (Fin d → ℝ) → (Fin N → ℝ)} {yStar : Fin d → ℝ} :
    preimageError Φ L yStar = 0 ↔ Φ (L yStar) = yStar := by
  rw [preimageError, norm_eq_zero, ← (WithLp.ofLp_injective 2).eq_iff]
  exact sub_eq_zero

/-- **Mass conservation transfer for latent-to-physical lifting.** If the lifting operator `L`
maps every latent vector to a physical field of mass `m`, then `latentToPhysicalStep L S_T` has
mass `m` for *every* latent evolution operator `S_T`. -/
theorem snapshotMass_latentToPhysicalStep {N d : ℕ} {L : (Fin d → ℝ) → (Fin N → ℝ)} {m : ℝ}
    (hL : ∀ y : Fin d → ℝ, snapshotMass (L y) = m)
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (y : Fin d → ℝ) :
    snapshotMass (latentToPhysicalStep L S_T y) = m := by
  rw [latentToPhysicalStep_apply, hL]

/-- **Mass conservation transfer for the Equation-Free solution operator.** If `L` preserves mass
`m` across all latent states, then `equationFreeOperator Φ S_T L` preserves mass `m` for every
encoder `Φ` and latent dynamics `S_T`. -/
theorem snapshotMass_equationFreeOperator {N d : ℕ} {L : (Fin d → ℝ) → (Fin N → ℝ)} {m : ℝ}
    (hL : ∀ y : Fin d → ℝ, snapshotMass (L y) = m)
    (Φ : (Fin N → ℝ) → (Fin d → ℝ)) (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin N → ℝ) :
    snapshotMass (equationFreeOperator Φ S_T L x) = m := by
  rw [equationFreeOperator_apply, hL]

/-- Multi-horizon latent rollout `(S_T^[k])` followed by `L` preserves mass `m` at every prediction
horizon `k : ℕ`. -/
theorem snapshotMass_latentToPhysicalStep_iterate {N d : ℕ} {L : (Fin d → ℝ) → (Fin N → ℝ)}
    {m : ℝ} (hL : ∀ y : Fin d → ℝ, snapshotMass (L y) = m)
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ) (y : Fin d → ℝ) :
    snapshotMass (latentToPhysicalStep L (S_T^[k]) y) = m :=
  snapshotMass_latentToPhysicalStep hL (S_T^[k]) y

/-- Multi-horizon Equation-Free rollout `L ∘ (S_T^[k]) ∘ Φ` preserves mass `m` at every prediction
horizon `k : ℕ`. -/
theorem snapshotMass_equationFreeOperator_iterate {N d : ℕ} {L : (Fin d → ℝ) → (Fin N → ℝ)}
    {m : ℝ} (hL : ∀ y : Fin d → ℝ, snapshotMass (L y) = m)
    (Φ : (Fin N → ℝ) → (Fin d → ℝ)) (S_T : (Fin d → ℝ) → (Fin d → ℝ))
    (k : ℕ) (x : Fin N → ℝ) :
    snapshotMass (equationFreeOperator Φ (S_T^[k]) L x) = m :=
  snapshotMass_equationFreeOperator hL Φ (S_T^[k]) x

/-! ### 3. Centering matrix, temporal mean, centered snapshots, and exact rank drop -/

/-- The `M × M` temporal centering matrix `H = I_M - M⁻¹ 1_M 1_Mᵀ` (with Mathlib's `0⁻¹ = 0` at
`M = 0`). -/
noncomputable def centeringMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  1 - (M : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional formula for `centeringMatrix`. -/
theorem centeringMatrix_def (M : ℕ) :
    centeringMatrix M = 1 - (M : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

/-- Entrywise formula for `centeringMatrix M`. -/
theorem centeringMatrix_apply (M : ℕ) (i j : Fin M) :
    centeringMatrix M i j = (if i = j then 1 else 0) - (M : ℝ)⁻¹ := by
  simp [centeringMatrix, Matrix.one_apply]

/-- `centeringMatrix M` is symmetric for every `M : ℕ`. -/
@[simp]
theorem transpose_centeringMatrix (M : ℕ) :
    (centeringMatrix M)ᵀ = centeringMatrix M := by
  ext i j
  simp [centeringMatrix, Matrix.one_apply, eq_comm]

/-- `centeringMatrix M` is idempotent (`H * H = H`) for every `0 < M`. -/
theorem centeringMatrix_mul_self {M : ℕ} (hM : 0 < M) :
    centeringMatrix M * centeringMatrix M = centeringMatrix M := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let J : Matrix (Fin M) (Fin M) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (M : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  change (1 - (M : ℝ)⁻¹ • J) * (1 - (M : ℝ)⁻¹ • J) = 1 - (M : ℝ)⁻¹ • J
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
  have hinv : (M : ℝ)⁻¹ * (M : ℝ)⁻¹ * (M : ℝ) = (M : ℝ)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hM0, mul_one]
  rw [hinv, sub_self, sub_zero]

/-- `centeringMatrix M` annihilates the all-ones column vector `onesVec M` on the right when
`0 < M`. -/
theorem centeringMatrix_mulVec_onesVec {M : ℕ} (hM : 0 < M) :
    centeringMatrix M *ᵥ onesVec M = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [centeringMatrix, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, onesVec_apply, smul_eq_mul, mul_one, Pi.zero_apply]
  rw [Finset.sum_sub_distrib]
  simp [mul_inv_cancel₀ hM0]

/-- `centeringMatrix M` annihilates the all-ones row vector `onesVec M` on the left when
`0 < M`. -/
theorem vecMul_onesVec_centeringMatrix {M : ℕ} (hM : 0 < M) :
    onesVec M ᵥ* centeringMatrix M = 0 := by
  conv_lhs => rw [← transpose_centeringMatrix M]
  rw [Matrix.vecMul_transpose]
  exact centeringMatrix_mulVec_onesVec hM

/-- Temporal mean field `x̄_i = M⁻¹ ∑_{m=1}^M X_{im}` across the `M` snapshots. -/
noncomputable def temporalMean {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) : Fin N → ℝ :=
  fun i ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, X i m

/-- Definitional formula for `temporalMean`. -/
theorem temporalMean_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    temporalMean X = fun i ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, X i m := by rfl

/-- Coordinate access for `temporalMean`. -/
@[simp, grind =]
theorem temporalMean_apply {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    temporalMean X i = (M : ℝ)⁻¹ * ∑ m : Fin M, X i m := by rfl

/-- Matrix-vector representation of `temporalMean`:
`temporalMean X = (M : ℝ)⁻¹ • (X *ᵥ onesVec M)`. -/
theorem temporalMean_eq_smul_mulVec_onesVec {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    temporalMean X = (M : ℝ)⁻¹ • (X *ᵥ onesVec M) := by
  ext i
  simp [temporalMean, Matrix.mulVec, dotProduct]

/-- Centered snapshot matrix `X̃ = X H` subtracting the temporal mean from every column. -/
noncomputable def centeredSnapshots {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  X * centeringMatrix M

/-- Definitional formula for `centeredSnapshots`. -/
theorem centeredSnapshots_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    centeredSnapshots X = X * centeringMatrix M := by rfl

/-- Entrywise centering formula: `(X H)_{im} = X_{im} - x̄_i`. -/
@[simp, grind =]
theorem centeredSnapshots_apply {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (m : Fin M) :
    centeredSnapshots X i m = X i m - temporalMean X i := by
  rw [centeredSnapshots_def, centeringMatrix_def]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, temporalMean_apply]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' _ m (fun k ↦ X i k)]
  simp only [Finset.mem_univ, ↓reduceIte, sub_right_inj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `X * (1 - centeringMatrix M)` is the rank-at-most-one matrix whose every column equals
`temporalMean X`. -/
theorem mul_one_sub_centeringMatrix {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    X * (1 - centeringMatrix M) = Matrix.of (fun i _ ↦ temporalMean X i) := by
  ext i m
  rw [centeringMatrix_def, sub_sub_cancel]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    temporalMean_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Additive decomposition of the snapshot matrix into centered fluctuations plus replicated
temporal mean: `centeredSnapshots X + X * (1 - centeringMatrix M) = X`. -/
@[simp]
theorem centeredSnapshots_add_mul_one_sub_centeringMatrix {N M : ℕ}
    (X : Matrix (Fin N) (Fin M) ℝ) :
    centeredSnapshots X + X * (1 - centeringMatrix M) = X := by
  rw [centeredSnapshots_def, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- If `X` is unit-mass normalized and `0 < M`, then `temporalMean X` has total mass `1`. -/
theorem snapshotMass_temporalMean {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) (hM : 0 < M) :
    snapshotMass (temporalMean X) = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  calc snapshotMass (temporalMean X)
      = ∑ i : Fin N, (M : ℝ)⁻¹ * ∑ m : Fin M, X i m := by rfl
    _ = (M : ℝ)⁻¹ * ∑ i : Fin N, ∑ m : Fin M, X i m := (Finset.mul_sum _ _ _).symm
    _ = (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ i : Fin N, X i m := by rw [Finset.sum_comm]
    _ = (M : ℝ)⁻¹ * ∑ _m : Fin M, (1 : ℝ) := by simp_rw [hX _]
    _ = 1 := by simp [inv_mul_cancel₀ hM0]

/-- If `X` is unit-mass normalized, every column of `centeredSnapshots X` has zero total mass:
`1_Nᵀ X̃ = 0_Mᵀ`. -/
theorem vecMul_onesVec_centeredSnapshots {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) :
    onesVec N ᵥ* centeredSnapshots X = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · ext m
    exact m.elim0
  · rw [centeredSnapshots_def, ← Matrix.vecMul_vecMul, isMassNormalized_iff_vecMul_onesVec.mp hX,
      vecMul_onesVec_centeringMatrix hM]

/-- Every vector in the column space of `centeredSnapshots X` has zero total mass when `X` is
unit-mass normalized. -/
theorem snapshotMass_centeredSnapshots_mulVec {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) (v : Fin M → ℝ) :
    snapshotMass (centeredSnapshots X *ᵥ v) = 0 := by
  rw [snapshotMass_eq_onesVec_dotProduct, Matrix.dotProduct_mulVec,
    vecMul_onesVec_centeredSnapshots hX, zero_dotProduct]

/-- **Exact rank-drop theorem for centered mass-normalized snapshots.** For every unit-mass
normalized snapshot matrix `X ∈ ℝ^{N × M}` with `0 < M`, centering removes the one-dimensional
temporal-mean mass direction and reduces the matrix rank by `1`:
`(centeredSnapshots X).rank + 1 = X.rank`. -/
theorem rank_centeredSnapshots_add_one {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) (hM : 0 < M) :
    (centeredSnapshots X).rank + 1 = X.rank := by
  let R₁ : Submodule ℝ (Fin N → ℝ) := LinearMap.range (centeredSnapshots X).mulVecLin
  let μ : Fin N → ℝ := temporalMean X
  let Rμ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ {μ}
  let R : Submodule ℝ (Fin N → ℝ) := LinearMap.range X.mulVecLin
  have hR₁_le : R₁ ≤ R := by
    rintro _ ⟨v, rfl⟩
    refine ⟨centeringMatrix M *ᵥ v, ?_⟩
    simp [centeredSnapshots_def, Matrix.mulVec_mulVec]
  have hμ_mem : μ ∈ R := by
    refine ⟨(M : ℝ)⁻¹ • onesVec M, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, ← temporalMean_eq_smul_mulVec_onesVec]
  have hsup : R₁ ⊔ Rμ = R := by
    refine le_antisymm (sup_le hR₁_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hμ_mem)))
      ?_
    rintro _ ⟨v, rfl⟩
    have hsplit : X *ᵥ v = centeredSnapshots X *ᵥ v + (∑ m : Fin M, v m) • μ := by
      calc X *ᵥ v
          = (centeredSnapshots X + X * (1 - centeringMatrix M)) *ᵥ v := by
            rw [centeredSnapshots_add_mul_one_sub_centeringMatrix]
        _ = centeredSnapshots X *ᵥ v + Matrix.of (fun i _ ↦ μ i) *ᵥ v := by
            rw [Matrix.add_mulVec, mul_one_sub_centeringMatrix]
        _ = centeredSnapshots X *ᵥ v + (∑ m : Fin M, v m) • μ := by
            congr 1
            ext i
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [Matrix.mulVecLin_apply, hsplit]
    exact Submodule.add_mem_sup ⟨v, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self μ))
  have hμ_mass : snapshotMass μ = 1 := snapshotMass_temporalMean hX hM
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have : snapshotMass μ = 0 := by rw [h0, snapshotMass_zero]
    linarith
  have hinf : R₁ ⊓ Rμ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rcases hz with ⟨⟨v, rfl⟩, hzμ⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzμ
    have hm1 : snapshotMass (c • μ) = c := by rw [snapshotMass_smul, hμ_mass, mul_one]
    have hm2 : snapshotMass (centeredSnapshots X *ᵥ v) = 0 :=
      snapshotMass_centeredSnapshots_mulVec hX v
    have hc0 : c = 0 := by
      rw [← hm1, hc, Matrix.mulVecLin_apply, hm2]
    rw [← hc, hc0, zero_smul]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq R₁ Rμ
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hμ_ne] at hdim
  exact hdim.symm

/-- Subtracted form of the centered rank-drop theorem: `(centeredSnapshots X).rank = X.rank - 1`
whenever `IsMassNormalized X` and `0 < M`. -/
theorem rank_centeredSnapshots {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) (hM : 0 < M) :
    (centeredSnapshots X).rank = X.rank - 1 := by
  have h := rank_centeredSnapshots_add_one hX hM
  omega

/-! ### 4. Sirovich method of snapshots -/

/-- The `M × M` snapshot Gram (temporal correlation) matrix `Xᵀ X` used in Sirovich's method of
snapshots. -/
def podSnapshotGram {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Xᵀ * X

/-- Definitional formula for `podSnapshotGram`. -/
theorem podSnapshotGram_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    podSnapshotGram X = Xᵀ * X := by rfl

/-- `podSnapshotGram X` is symmetric (`(Xᵀ X)ᵀ = Xᵀ X`). -/
@[simp]
theorem transpose_podSnapshotGram {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    (podSnapshotGram X)ᵀ = podSnapshotGram X := by
  simp [podSnapshotGram_def, Matrix.transpose_mul]

/-- `Matrix.IsSymm` wrapper for `podSnapshotGram X`. -/
theorem isSymm_podSnapshotGram {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    (podSnapshotGram X).IsSymm :=
  transpose_podSnapshotGram X

/-- `podSnapshotGram X` is positive semidefinite for every `X : Matrix (Fin N) (Fin M) ℝ`. -/
theorem posSemidef_podSnapshotGram {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    (podSnapshotGram X).PosSemidef := by
  simpa only [podSnapshotGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self X

/-- Spatial POD mode `φ = λ⁻¹/² X ψ` constructed from a temporal eigenvector `ψ` and eigenvalue
`λ` via Sirovich's method of snapshots. -/
noncomputable def sirovichMode {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (ψ : Fin M → ℝ)
    (lam : ℝ) : Fin N → ℝ :=
  (Real.sqrt lam)⁻¹ • (X *ᵥ ψ)

/-- Definitional formula for `sirovichMode`. -/
theorem sirovichMode_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (ψ : Fin M → ℝ) (lam : ℝ) :
    sirovichMode X ψ lam = (Real.sqrt lam)⁻¹ • (X *ᵥ ψ) := by rfl

/-- Coordinate access for `sirovichMode`. -/
@[simp, grind =]
theorem sirovichMode_apply {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (ψ : Fin M → ℝ) (lam : ℝ)
    (i : Fin N) :
    sirovichMode X ψ lam i = (Real.sqrt lam)⁻¹ * (X *ᵥ ψ) i := by rfl

private lemma mulVec_dotProduct_mulVec_eq_podSnapshotGram {N M : ℕ}
    (X : Matrix (Fin N) (Fin M) ℝ) (ψ₁ ψ₂ : Fin M → ℝ) :
    (X *ᵥ ψ₁) ⬝ᵥ (X *ᵥ ψ₂) = ψ₁ ⬝ᵥ (podSnapshotGram X *ᵥ ψ₂) := by
  rw [podSnapshotGram_def, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Every Sirovich mode built from an eigenvector `ψ` of `Xᵀ X` with eigenvalue `λ` is an
eigenvector of the spatial covariance matrix `X Xᵀ` with the same eigenvalue `λ`. -/
theorem mul_transpose_mulVec_sirovichMode {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {ψ : Fin M → ℝ} {lam : ℝ} (hψ : podSnapshotGram X *ᵥ ψ = lam • ψ) :
    (X * Xᵀ) *ᵥ sirovichMode X ψ lam = lam • sirovichMode X ψ lam := by
  rw [sirovichMode_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← podSnapshotGram_def, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul, smul_comm]

/-- Two Sirovich modes associated with orthogonal temporal vectors `ψ₁ ⬝ᵥ ψ₂ = 0` where `ψ₂` is an
eigenvector of `podSnapshotGram X` are orthogonal in `ℝᴺ`. -/
theorem sirovichMode_dotProduct_eq_zero {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {ψ₁ ψ₂ : Fin M → ℝ} {lam₁ lam₂ : ℝ}
    (hψ₂ : podSnapshotGram X *ᵥ ψ₂ = lam₂ • ψ₂) (horth : ψ₁ ⬝ᵥ ψ₂ = 0) :
    sirovichMode X ψ₁ lam₁ ⬝ᵥ sirovichMode X ψ₂ lam₂ = 0 := by
  rw [sirovichMode_def, sirovichMode_def, smul_dotProduct, dotProduct_smul,
    mulVec_dotProduct_mulVec_eq_podSnapshotGram, hψ₂, dotProduct_smul, horth]
  simp

/-- A Sirovich mode built from a unit eigenvector `ψ` (`ψ ⬝ᵥ ψ = 1`) of `podSnapshotGram X` with
positive eigenvalue `0 < lam` has unit Euclidean norm. -/
theorem norm_sirovichMode_eq_one {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {ψ : Fin M → ℝ} {lam : ℝ}
    (hψ : podSnapshotGram X *ᵥ ψ = lam • ψ) (hunit : ψ ⬝ᵥ ψ = 1) (hlam : 0 < lam) :
    ‖WithLp.toLp 2 (sirovichMode X ψ lam)‖ = 1 := by
  have hdot : sirovichMode X ψ lam ⬝ᵥ sirovichMode X ψ lam = 1 := by
    rw [sirovichMode_def, smul_dotProduct, dotProduct_smul,
      mulVec_dotProduct_mulVec_eq_podSnapshotGram, hψ, dotProduct_smul, hunit]
    simp only [smul_eq_mul, mul_one]
    have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hne]
    exact (Real.sq_sqrt hlam.le).symm
  refine (sq_eq_one_iff.mp ?_).resolve_right
    (by linarith [norm_nonneg (WithLp.toLp 2 (sirovichMode X ψ lam))])
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct] using hdot

/-- **Orthonormality of Sirovich snapshot modes.** For unit mutually orthogonal eigenvectors
`ψ₁, ψ₂` of `podSnapshotGram X` with positive eigenvalues `0 < lam₁`, `0 < lam₂`, the resulting
spatial modes `sirovichMode X ψ₁ lam₁` and `sirovichMode X ψ₂ lam₂` have unit Euclidean norm and
zero Euclidean inner product. -/
theorem sirovichMode_orthonormal_pair {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {ψ₁ ψ₂ : Fin M → ℝ} {lam₁ lam₂ : ℝ}
    (hψ₁ : podSnapshotGram X *ᵥ ψ₁ = lam₁ • ψ₁) (hψ₂ : podSnapshotGram X *ᵥ ψ₂ = lam₂ • ψ₂)
    (hunit₁ : ψ₁ ⬝ᵥ ψ₁ = 1) (hunit₂ : ψ₂ ⬝ᵥ ψ₂ = 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (horth : ψ₁ ⬝ᵥ ψ₂ = 0) :
    ‖WithLp.toLp 2 (sirovichMode X ψ₁ lam₁)‖ = 1 ∧
      ‖WithLp.toLp 2 (sirovichMode X ψ₂ lam₂)‖ = 1 ∧
      ⟪WithLp.toLp 2 (sirovichMode X ψ₁ lam₁), WithLp.toLp 2 (sirovichMode X ψ₂ lam₂)⟫_ℝ = 0 := by
  refine ⟨norm_sirovichMode_eq_one hψ₁ hunit₁ hlam₁, norm_sirovichMode_eq_one hψ₂ hunit₂ hlam₂, ?_⟩
  have hd := sirovichMode_dotProduct_eq_zero (lam₁ := lam₁) hψ₂ horth
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← hd]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every Sirovich mode extracted from centered unit-mass normalized snapshots `centeredSnapshots X`
has zero total mass. -/
theorem snapshotMass_sirovichMode_centeredSnapshots {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) (ψ : Fin M → ℝ) (lam : ℝ) :
    snapshotMass (sirovichMode (centeredSnapshots X) ψ lam) = 0 := by
  rw [sirovichMode_def, snapshotMass_smul, snapshotMass_centeredSnapshots_mulVec hX, mul_zero]

/-! ### 5. Full SVD left singular bases, POD reconstruction, and mass conservation -/

/-- Rectangular `N × M` singular-value matrix `Σ(A)` placing the ordered singular values
`(Matrix.toEuclideanLin A).singularValues i` along the main diagonal `(i : ℕ) = (j : ℕ)`. -/
noncomputable def podSigmaMatrix {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then (Matrix.toEuclideanLin A).singularValues i else 0

/-- Definitional formula for `podSigmaMatrix`. -/
theorem podSigmaMatrix_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    podSigmaMatrix A =
      Matrix.of fun (i : Fin N) (j : Fin M) ↦
        if (i : ℕ) = (j : ℕ) then (Matrix.toEuclideanLin A).singularValues i else 0 := by rfl

/-- Entrywise evaluation of `podSigmaMatrix`. -/
@[simp, grind =]
theorem podSigmaMatrix_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    podSigmaMatrix A i j =
      if (i : ℕ) = (j : ℕ) then (Matrix.toEuclideanLin A).singularValues i else 0 := by rfl

/-- `U ∈ ℝ^{N × N}` is a *full left singular basis* of `A ∈ ℝ^{N × M}` if `U` is orthogonal
(`Uᵀ * U = 1`) and participates in a full singular value decomposition `A = U Σ(A) Vᵀ` with an
orthogonal right singular matrix `V ∈ ℝ^{M × M}` (`Vᵀ * V = 1`). -/
def IsLeftSingularBasis {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ ∃ V : Matrix (Fin M) (Fin M) ℝ, Vᵀ * V = 1 ∧ A = U * podSigmaMatrix A * Vᵀ

/-- Definitional unfolding of `IsLeftSingularBasis`. -/
theorem isLeftSingularBasis_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) :
    IsLeftSingularBasis A U ↔
      Uᵀ * U = 1 ∧ ∃ V : Matrix (Fin M) (Fin M) ℝ, Vᵀ * V = 1 ∧ A = U * podSigmaMatrix A * Vᵀ := by
  rfl

/-- Simplification characterization of `IsLeftSingularBasis`. -/
@[simp, grind =]
theorem isLeftSingularBasis_iff {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} :
    IsLeftSingularBasis A U ↔
      Uᵀ * U = 1 ∧ ∃ V : Matrix (Fin M) (Fin M) ℝ, Vᵀ * V = 1 ∧ A = U * podSigmaMatrix A * Vᵀ := by
  rfl

/-- Leading `d`-mode POD matrix `U_d = [u_1, …, u_d] ∈ ℝ^{N × d}` consisting of the first `d`
columns of `U ∈ ℝ^{N × N}` (`d ≤ N`). -/
def podModeMatrix {N d : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ U i (Fin.castLE hd j)

/-- Definitional formula for `podModeMatrix`. -/
theorem podModeMatrix_def {N d : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) :
    podModeMatrix U hd = Matrix.of fun i j ↦ U i (Fin.castLE hd j) := by rfl

/-- Entrywise evaluation of `podModeMatrix`. -/
@[simp, grind =]
theorem podModeMatrix_apply {N d : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N)
    (i : Fin N) (j : Fin d) :
    podModeMatrix U hd i j = U i (Fin.castLE hd j) := by rfl

/-- At `d = N`, `podModeMatrix U hd` equals the full `N × N` matrix `U`. -/
@[simp]
theorem podModeMatrix_self {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (hd : N ≤ N) :
    podModeMatrix U hd = U := by
  ext i j
  simp [podModeMatrix_apply, Fin.castLE]

/-- If `U` has orthonormal columns (`Uᵀ * U = 1`), then its leading `d`-column truncation
`podModeMatrix U hd` also has orthonormal columns (`U_dᵀ * U_d = I_d`). -/
theorem transpose_podModeMatrix_mul_self {N d : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : Uᵀ * U = 1) (hd : d ≤ N) :
    (podModeMatrix U hd)ᵀ * podModeMatrix U hd = 1 := by
  ext r s
  have h := congrFun (congrFun hU (Fin.castLE hd r)) (Fin.castLE hd s)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using h

/-- Linear POD encoder `Φ(x) = Wᵀ *ᵥ x` projecting a spatial state `x ∈ ℝᴺ` onto `d` modal
coordinates via `W ∈ ℝ^{N × d}`. -/
def podEncode {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ) (x : Fin N → ℝ) : Fin d → ℝ :=
  Wᵀ *ᵥ x

/-- Definitional formula for `podEncode`. -/
theorem podEncode_def {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ) (x : Fin N → ℝ) :
    podEncode W x = Wᵀ *ᵥ x := by rfl

/-- Coordinate formula for `podEncode`. -/
@[simp, grind =]
theorem podEncode_apply {N d : ℕ} (W : Matrix (Fin N) (Fin d) ℝ) (x : Fin N → ℝ) (j : Fin d) :
    podEncode W x j = ∑ i : Fin N, W i j * x i := by
  simp [podEncode_def, Matrix.mulVec, dotProduct]

/-- POD reconstructed snapshot matrix `X̂ = U_d U_dᵀ X̃ + X (I_M - H)` adding the rank-`d` modal
projection of centered fluctuations to the replicated temporal mean. -/
noncomputable def podReconstruct {N M d : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) : Matrix (Fin N) (Fin M) ℝ :=
  podModeMatrix U hd * (podModeMatrix U hd)ᵀ * centeredSnapshots X + X * (1 - centeringMatrix M)

/-- Definitional formula for `podReconstruct`. -/
theorem podReconstruct_def {N M d : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) :
    podReconstruct X U hd =
      podModeMatrix U hd * (podModeMatrix U hd)ᵀ * centeredSnapshots X +
        X * (1 - centeringMatrix M) := by rfl

/-- Out-of-sample affine POD lifting operator `L(y*) = x̄ + U_d y*` reconstructing a physical
density field from arbitrary reduced coordinates `y* ∈ ℝᵈ`. -/
noncomputable def podDecode {N M d : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) (yStar : Fin d → ℝ) : Fin N → ℝ :=
  temporalMean X + podModeMatrix U hd *ᵥ yStar

/-- Definitional formula for `podDecode`. -/
theorem podDecode_def {N M d : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) (yStar : Fin d → ℝ) :
    podDecode X U hd yStar = temporalMean X + podModeMatrix U hd *ᵥ yStar := by rfl

/-- Pointwise evaluation of `podDecode`. -/
@[simp, grind =]
theorem podDecode_apply {N M d : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) (yStar : Fin d → ℝ) (i : Fin N) :
    podDecode X U hd yStar i = temporalMean X i + (podModeMatrix U hd *ᵥ yStar) i := by rfl

/-- Each column `m` of `podReconstruct X U hd` equals `podDecode X U hd` applied to the centered
modal coordinates `podEncode (podModeMatrix U hd) (fun i ↦ centeredSnapshots X i m)`. -/
theorem podReconstruct_col_eq_podDecode {N M d : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) (m : Fin M) :
    (fun i ↦ podReconstruct X U hd i m) =
      podDecode X U hd (podEncode (podModeMatrix U hd) (fun i ↦ centeredSnapshots X i m)) := by
  ext i
  rw [podReconstruct_def, Matrix.add_apply, mul_one_sub_centeringMatrix, Matrix.of_apply,
    podDecode_apply, add_comm _ (temporalMean X i), add_left_cancel_iff, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma mul_transpose_self_of_transpose_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ

private lemma podModeMatrix_mul_transpose_mul_self {N d : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : Uᵀ * U = 1) (hd : d ≤ N) :
    podModeMatrix U hd * (podModeMatrix U hd)ᵀ * U =
      Matrix.of fun (i : Fin N) (k : Fin N) ↦ if (k : ℕ) < d then U i k else 0 := by
  have hUtU : (podModeMatrix U hd)ᵀ * U =
      Matrix.of fun (r : Fin d) (k : Fin N) ↦ if (r : ℕ) = (k : ℕ) then 1 else 0 := by
    ext r k
    have h := congrFun (congrFun hU (Fin.castLE hd r)) k
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  rw [Matrix.mul_assoc, hUtU]
  ext i k
  simp only [Matrix.mul_apply, podModeMatrix_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hk : (k : ℕ) < d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [Finset.sum_eq_single ⟨k, hk⟩
      (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hr) (by simp)]
    simp [Fin.castLE]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ r.isLt) hk

private lemma mul_right_eq_mul_podSigmaMatrix {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : Vᵀ * V = 1) (hA : A = U * podSigmaMatrix A * Vᵀ) :
    A * V = U * podSigmaMatrix A := by
  conv_lhs => rw [hA]
  rw [Matrix.mul_assoc, hV, Matrix.mul_one]

private lemma podModeMatrix_mul_eq_truncate_cols {N M d : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A = U * podSigmaMatrix A * Vᵀ) (hd : d ≤ N) :
    podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A =
      (Matrix.of fun (i : Fin N) (j : Fin M) ↦ if (j : ℕ) < d then (A * V) i j else 0) * Vᵀ := by
  have hAV := mul_right_eq_mul_podSigmaMatrix hV hA
  conv_lhs => rw [hA]
  have hassoc : podModeMatrix U hd * (podModeMatrix U hd)ᵀ * (U * podSigmaMatrix A * Vᵀ) =
      ((podModeMatrix U hd * (podModeMatrix U hd)ᵀ * U) * podSigmaMatrix A) * Vᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, podModeMatrix_mul_transpose_mul_self hU hd]
  congr 1
  ext i j
  rw [hAV]
  simp only [Matrix.mul_apply, Matrix.of_apply, podSigmaMatrix_apply]
  by_cases hj : (j : ℕ) < d
  · have hjN : (j : ℕ) < N := hj.trans_le hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    rw [Finset.sum_eq_single ⟨j, hjN⟩
      (fun k _ hk ↦ by simp [show (k : ℕ) ≠ j from fun h ↦ hk (Fin.ext h)]) (by simp),
      Finset.sum_eq_single ⟨j, hjN⟩
      (fun k _ hk ↦ by simp [show (k : ℕ) ≠ j from fun h ↦ hk (Fin.ext h)]) (by simp)]
    simp [hj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : (k : ℕ) = (j : ℕ)
    · simp [hkj, hj]
    · simp [hkj]

private lemma transpose_mul_self_of_orthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (Matrix.of fun (i : Fin n) (j : Fin n) ↦ b j i)ᵀ *
      (Matrix.of fun (i : Fin n) (j : Fin n) ↦ b j i) = 1 := by
  ext j₁ j₂
  have horth := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  rw [PiLp.inner_apply] at horth
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    RCLike.inner_apply, conj_trivial] at horth ⊢
  rw [← horth]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toEuclideanLin_transpose_orthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (k r : Fin n) :
    (Matrix.toEuclideanLin (Matrix.of fun (m : Fin n) (s : Fin n) ↦ b s m)ᵀ (b k)) r =
      if r = k then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp b.orthonormal r k
  rw [PiLp.inner_apply] at horth
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, RCLike.inner_apply, conj_trivial] at horth ⊢
  rw [← horth]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- **Canonical full left singular basis aligned with `Matrix.truncatedSVD`.** Every matrix
`A ∈ ℝ^{N × M}` admits an orthogonal left singular basis `U` (`IsLeftSingularBasis A U`) such that
for *every* truncation order `d ≤ N` (without any singular-value multiplicity restriction),
`podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A = A.truncatedSVD d`. -/
theorem exists_isLeftSingularBasis_podModeMatrix_mul_eq_truncatedSVD {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ U : Matrix (Fin N) (Fin N) ℝ,
      IsLeftSingularBasis A U ∧
        ∀ (d : ℕ) (hd : d ≤ N),
          podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A = A.truncatedSVD d := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by simp
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  obtain ⟨w₀, hw₀⟩ := (Matrix.toEuclideanLin A).exists_orthonormalBasis_apply_eq_leftSingularVector
  let v : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)) :=
    (Matrix.toEuclideanLin A).rightSingularBasis.reindex (finCongr hm)
  let w : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) := w₀.reindex (finCongr hn)
  have hU_orth : (Matrix.of fun i j ↦ w j i)ᵀ * (Matrix.of fun i j ↦ w j i) = 1 :=
    transpose_mul_self_of_orthonormalBasis w
  have hV_orth : (Matrix.of fun m k ↦ v k m)ᵀ * (Matrix.of fun m k ↦ v k m) = 1 :=
    transpose_mul_self_of_orthonormalBasis v
  have hVt_eq (k : Fin M) :
      Matrix.toEuclideanLin (Matrix.of fun m s ↦ v s m)ᵀ (v k) = EuclideanSpace.single k 1 := by
    ext r; rw [toEuclideanLin_transpose_orthonormalBasis]
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hAV_col (k : Fin M) (i : Fin N) :
      (A * Matrix.of fun m s ↦ v s m) i k = (Matrix.toEuclideanLin A (v k)) i := by
    simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hA_eq : A = (Matrix.of fun i j ↦ w j i) * podSigmaMatrix A *
      (Matrix.of fun m s ↦ v s m)ᵀ := by
    refine Matrix.toEuclideanLin.injective (v.toBasis.ext fun k ↦ ?_)
    ext i; rw [OrthonormalBasis.coe_toBasis]
    have hmul : Matrix.toEuclideanLin
        ((Matrix.of fun p j ↦ w j p) * podSigmaMatrix A * (Matrix.of fun m s ↦ v s m)ᵀ) (v k) =
        Matrix.toEuclideanLin ((Matrix.of fun p j ↦ w j p) * podSigmaMatrix A)
          (Matrix.toEuclideanLin (Matrix.of fun m s ↦ v s m)ᵀ (v k)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, hVt_eq k]
    conv_rhs =>
      simp only [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Matrix.mulVec_single_one, Matrix.col_apply, WithLp.ofLp_toLp, Matrix.mul_apply,
        Matrix.of_apply, podSigmaMatrix_apply]
    let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) := (finCongr hm).symm k
    have hk₀_val : (k₀ : ℕ) = (k : ℕ) := rfl
    have hvk : v k = (Matrix.toEuclideanLin A).rightSingularBasis k₀ := by simp [v, k₀]
    by_cases hkN : (k : ℕ) < N
    · conv_rhs =>
        rw [Finset.sum_eq_single ⟨k, hkN⟩
          (fun j _ hj ↦ by simp [show (j : ℕ) ≠ k from fun h ↦ hj (Fin.ext h)]) (by simp)]
        simp only [↓reduceIte]
      by_cases hσ : (Matrix.toEuclideanLin A).singularValues k = 0
      · rw [hvk, ((Matrix.toEuclideanLin A).apply_rightSingularBasis_eq_zero_iff (i := k₀)).mpr
          (hk₀_val ▸ hσ), hσ, mul_zero]; rfl
      · let j₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) := (finCongr hn).symm ⟨k, hkN⟩
        have hj₀ : w ⟨k, hkN⟩ = (Matrix.toEuclideanLin A).leftSingularVector k₀ := by
          simpa [w, j₀] using hw₀ k₀ j₀ rfl (hk₀_val ▸ hσ)
        rw [hvk]
        have happly := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i)
          ((Matrix.toEuclideanLin A).apply_rightSingularBasis k₀)
        simp only [PiLp.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_real_eq_id, id_eq,
          hk₀_val, ← hj₀] at happly
        exact happly.trans (mul_comm _ _)
    · have hσ : (Matrix.toEuclideanLin A).singularValues k = 0 :=
        (Matrix.toEuclideanLin A).singularValues_of_finrank_le_right (hn.trans_le (not_lt.mp hkN))
      rw [hvk, ((Matrix.toEuclideanLin A).apply_rightSingularBasis_eq_zero_iff (i := k₀)).mpr
        (hk₀_val ▸ hσ), Finset.sum_eq_zero fun j _ ↦ by
          simp [show (j : ℕ) ≠ k from fun h ↦ hkN (h ▸ j.isLt)]]; rfl
  refine ⟨Matrix.of fun i j ↦ w j i, ⟨hU_orth, Matrix.of fun m s ↦ v s m, hV_orth, hA_eq⟩,
    fun d hd ↦ Matrix.toEuclideanLin.injective (v.toBasis.ext fun k ↦ ?_)⟩
  rw [OrthonormalBasis.coe_toBasis]
  let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) := (finCongr hm).symm k
  have hk₀_val : (k₀ : ℕ) = (k : ℕ) := rfl
  have hvk : v k = (Matrix.toEuclideanLin A).rightSingularBasis k₀ := by simp [v, k₀]
  have htr : Matrix.toEuclideanLin (A.truncatedSVD d) (v k) =
      if (k : ℕ) < d then Matrix.toEuclideanLin A (v k) else 0 := by
    let V_span := (Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {idx | (idx : ℕ) < d}
    have hdef : Matrix.toEuclideanLin (A.truncatedSVD d)
        ((Matrix.toEuclideanLin A).rightSingularBasis k₀) =
        Matrix.toEuclideanLin A
          (V_span.starProjection ((Matrix.toEuclideanLin A).rightSingularBasis k₀)) := by
      simp [Matrix.truncatedSVD_def, V_span]
    rw [hvk, hdef]
    by_cases hkd : (k : ℕ) < d
    · rw [Submodule.starProjection_eq_self_iff.mpr
          ((Matrix.toEuclideanLin A).rightSingularBasis.mem_spanIndices_of_mem
            (hk₀_val ▸ hkd : (k₀ : ℕ) < d)),
        ite_eq_left_iff.mpr fun h ↦ absurd hkd h]
    · have horth : (Matrix.toEuclideanLin A).rightSingularBasis k₀ ∈ V_spanᗮ :=
        (Matrix.toEuclideanLin A).rightSingularBasis.orthogonal_spanIndices _ ▸
          (Matrix.toEuclideanLin A).rightSingularBasis.mem_spanIndices_of_mem
            (hk₀_val ▸ hkd : ¬ (k₀ : ℕ) < d)
      rw [(Submodule.starProjection_apply_eq_zero_iff V_span).mpr horth, map_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkd]
  rw [htr, podModeMatrix_mul_eq_truncate_cols hU_orth hV_orth hA_eq hd]
  ext i
  have hmul : Matrix.toEuclideanLin
      ((Matrix.of fun (p : Fin N) (r : Fin M) ↦
        if (r : ℕ) < d then (A * Matrix.of fun m s ↦ v s m) p r else 0) *
          (Matrix.of fun m s ↦ v s m)ᵀ) (v k) =
      Matrix.toEuclideanLin (Matrix.of fun (p : Fin N) (r : Fin M) ↦
        if (r : ℕ) < d then (A * Matrix.of fun m s ↦ v s m) p r else 0)
        (Matrix.toEuclideanLin (Matrix.of fun m s ↦ v s m)ᵀ (v k)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul, hVt_eq k]
  simp only [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec_single_one, Matrix.col_apply, WithLp.ofLp_toLp, Matrix.of_apply]
  by_cases hkd : (k : ℕ) < d <;> simp [hkd, hAV_col]

/-- **Unconditional existence of a full SVD left singular basis.** Every real matrix
`A ∈ ℝ^{N × M}` admits at least one orthogonal left singular basis `U ∈ ℝ^{N × N}` satisfying
`IsLeftSingularBasis A U`. -/
theorem exists_isLeftSingularBasis {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ U : Matrix (Fin N) (Fin N) ℝ, IsLeftSingularBasis A U :=
  let ⟨U, hU, _⟩ := exists_isLeftSingularBasis_podModeMatrix_mul_eq_truncatedSVD A
  ⟨U, hU⟩

/-- For every left singular basis `U` of `A` and every `d ≤ N`, the POD projection
`podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A` has matrix rank at most `d`. -/
theorem rank_podModeMatrix_mul_le {N M d : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    (U : Matrix (Fin N) (Fin N) ℝ) (hd : d ≤ N) :
    (podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A).rank ≤ d := by
  rw [Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left (podModeMatrix U hd) _).trans
    (by simpa using Matrix.rank_le_card_width (podModeMatrix U hd))

open scoped Matrix.Norms.Frobenius in
/-- **Mirsky–Eckart–Young Frobenius optimality for every left singular basis.** For *every*
`U` satisfying `IsLeftSingularBasis A U` and every `d ≤ N`, `U_d U_dᵀ A` attains the exact
best rank-`d` Frobenius approximation error `‖A - A.truncatedSVD d‖ ^ 2`. -/
theorem frobenius_norm_sub_podModeMatrix_mul_sq {N M d : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} (hU : IsLeftSingularBasis A U) (hd : d ≤ N) :
    ‖A - podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A‖ ^ 2 = ‖A - A.truncatedSVD d‖ ^ 2 := by
  rcases hU with ⟨hU_orth, V, hV_orth, hA_eq⟩
  have hVVt : V * Vᵀ = 1 := mul_transpose_self_of_transpose_mul_self hV_orth
  have hAV := mul_right_eq_mul_podSigmaMatrix hV_orth hA_eq
  let B := podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A
  let S : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) ∧ d ≤ (j : ℕ) then (Matrix.toEuclideanLin A).singularValues i else 0
  have hdiff : A - B = U * S * Vᵀ := by
    have hBV : B * V =
        Matrix.of fun (i : Fin N) (j : Fin M) ↦ if (j : ℕ) < d then (A * V) i j else 0 := by
      dsimp only [B]
      rw [podModeMatrix_mul_eq_truncate_cols hU_orth hV_orth hA_eq hd, Matrix.mul_assoc, hV_orth,
        Matrix.mul_one]
    calc A - B
        = (A * V - B * V) * Vᵀ := by rw [← Matrix.sub_mul, Matrix.mul_assoc, hVVt, Matrix.mul_one]
      _ = U * S * Vᵀ := by
        congr 1
        rw [hBV, hAV]
        ext i j
        simp only [S, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, podSigmaMatrix_apply]
        by_cases hj : (j : ℕ) < d
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, sub_self, eq_comm]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : ¬ ((k : ℕ) = (j : ℕ) ∧ d ≤ (j : ℕ)) := fun h ↦ not_le_of_gt hj h.2
          simp [hnot]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, sub_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          by_cases hkj : (k : ℕ) = (j : ℕ)
          · simp [hkj, not_lt.mp hj]
          · simp [hkj]
  have htrace_orth : ∀ X₀ : Matrix (Fin N) (Fin M) ℝ, ‖X₀‖ ^ 2 = Matrix.trace (X₀ᵀ * X₀) := by
    intro X₀
    rw [Matrix.frobenius_norm_def]
    set s : ℝ := ∑ i : Fin N, ∑ j : Fin M, ‖X₀ i j‖ ^ (2 : ℝ)
    have hs : 0 ≤ s :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
      norm_num
    rw [hpow]
    simp only [s, Real.rpow_ofNat, Real.norm_eq_abs, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, sq, abs_mul_abs_self]
    rw [Finset.sum_comm]
  rw [htrace_orth (A - B), hdiff, Matrix.frobenius_norm_sub_truncatedSVD_sq]
  have htr : Matrix.trace ((U * S * Vᵀ)ᵀ * (U * S * Vᵀ)) = Matrix.trace (Sᵀ * S) := by
    have h1 : (U * S * Vᵀ)ᵀ * (U * S * Vᵀ) = V * (Sᵀ * S) * Vᵀ := by
      calc (U * S * Vᵀ)ᵀ * (U * S * Vᵀ)
          = V * Sᵀ * (Uᵀ * U) * S * Vᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = V * (Sᵀ * S) * Vᵀ := by rw [hU_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hV_orth, Matrix.one_mul]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, S,
    Matrix.of_apply]
  have hcol (j : Fin M) :
      (∑ i : Fin N, (if (i : ℕ) = (j : ℕ) ∧ d ≤ (j : ℕ) then
        (Matrix.toEuclideanLin A).singularValues i else 0) *
        if (i : ℕ) = (j : ℕ) ∧ d ≤ (j : ℕ) then
          (Matrix.toEuclideanLin A).singularValues i else 0) =
        if d ≤ (j : ℕ) ∧ (j : ℕ) < N then
          (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0 := by
    by_cases hj : d ≤ (j : ℕ) ∧ (j : ℕ) < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single ⟨j, hj.2⟩
        (fun i _ hi ↦ by simp [show (i : ℕ) ≠ j from fun h ↦ hi (Fin.ext h)]) (by simp)]
      simp [hj.1, sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show ¬ ((i : ℕ) = (j : ℕ) ∧ d ≤ (j : ℕ)) from fun h ↦ hj ⟨h.2, h.1 ▸ i.isLt⟩]
  simp_rw [hcol, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact lt_min j.isLt (Finset.mem_filter.mp hj).2.2⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.ext_iff] using h)) ?_ (fun _ _ ↦ rfl)
  intro k hk
  have hklt : (k : ℕ) < min M N := k.isLt.trans_eq (by simp)
  exact ⟨⟨k, hklt.trans_le (min_le_left _ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hk).2, hklt.trans_le (min_le_right _ _)⟩, Fin.ext rfl⟩

/-- **Exact identification with `Matrix.truncatedSVD` under singular-value separation.** Whenever
`IsLeftSingularBasis A U`, `hd : d ≤ N`, and either `d = 0`, `σ_d(A) = 0`, or there is a strict
singular-value gap `σ_d(A) < σ_{d-1}(A)` (the distinct-eigenvalue regime `λ₁ > ⋯ > λ_M` of
snapshot POD), `podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A = A.truncatedSVD d`. -/
theorem podModeMatrix_mul_eq_truncatedSVD {N M d : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} (hU : IsLeftSingularBasis A U) (hd : d ≤ N)
    (hgap : d = 0 ∨ (Matrix.toEuclideanLin A).singularValues d = 0 ∨
      (Matrix.toEuclideanLin A).singularValues d <
        (Matrix.toEuclideanLin A).singularValues (d - 1)) :
    podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A = A.truncatedSVD d := by
  rcases hgap with rfl | hσ0 | hlt
  · rw [Matrix.truncatedSVD_zero]; ext i j; simp [Matrix.mul_apply]
  · open scoped Matrix.Norms.Frobenius in
    have htr0 : ‖A - A.truncatedSVD d‖ ^ 2 = 0 := by
      rw [Matrix.frobenius_norm_sub_truncatedSVD_sq]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle : (Matrix.toEuclideanLin A).singularValues j ≤ 0 :=
        hσ0 ▸ (Matrix.toEuclideanLin A).singularValues_antitone (Finset.mem_filter.mp hj).2
      rw [le_antisymm hle ((Matrix.toEuclideanLin A).singularValues_nonneg j), zero_pow two_ne_zero]
    have hB0 : ‖A - podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A‖ ^ 2 = 0 := by
      rw [frobenius_norm_sub_podModeMatrix_mul_sq hU hd, htr0]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hB0))).symm.trans
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp htr0)))
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ lt_irrefl _ (hd0 ▸ hlt)
    rcases hU with ⟨hU_orth, V, hV_orth, hA_eq⟩
    have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by simp
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
    have hdM : d ≤ M := by
      have hne := (((Matrix.toEuclideanLin A).singularValues_nonneg d).trans_lt hlt).ne'
      have hltM : d - 1 < M := lt_of_not_ge fun hge ↦
        hne ((Matrix.toEuclideanLin A).singularValues_of_finrank_le (hm.trans_le hge))
      omega
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin M) ℝ := by
      rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    let v' : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)) :=
      (EuclideanSpace.basisFun (Fin M) ℝ).map
        (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV_unit⟩)
    have hv'_apply (r : Fin M) : v' r = WithLp.toLp 2 (fun m ↦ V m r) := by
      ext m; simp [v', OrthonormalBasis.map_apply]
    have hAtA : Aᵀ * A * V =
        V * Matrix.diagonal (fun r : Fin M ↦ (Matrix.toEuclideanLin A).singularValues r ^ 2) := by
      have hAV := mul_right_eq_mul_podSigmaMatrix hV_orth hA_eq
      have hstep1 : Aᵀ * A * V = V * ((podSigmaMatrix A)ᵀ * podSigmaMatrix A) := by
        rw [Matrix.mul_assoc, hAV]
        conv_lhs => enter [1]; rw [hA_eq]
        calc (U * podSigmaMatrix A * Vᵀ)ᵀ * (U * podSigmaMatrix A)
            = V * (podSigmaMatrix A)ᵀ * (Uᵀ * U) * podSigmaMatrix A := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = V * ((podSigmaMatrix A)ᵀ * podSigmaMatrix A) := by
              rw [hU_orth, Matrix.mul_one, Matrix.mul_assoc]
      rw [hstep1]; congr 1; ext r₁ r₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, podSigmaMatrix_apply]
      rcases eq_or_ne r₁ r₂ with rfl | hne
      · rw [Matrix.diagonal_apply_eq]
        by_cases hrN : (r₁ : ℕ) < N
        · rw [Finset.sum_eq_single ⟨r₁, hrN⟩
            (fun i _ hi ↦ by simp [show (i : ℕ) ≠ r₁ from fun h ↦ hi (Fin.ext h)]) (by simp)]
          simp [sq]
        · rw [(Matrix.toEuclideanLin A).singularValues_of_finrank_le_right
              (hn.trans_le (not_lt.mp hrN)), zero_pow two_ne_zero,
            Finset.sum_eq_zero fun i _ ↦ by simp [show (i : ℕ) ≠ r₁ from fun h ↦ hrN (h ▸ i.isLt)]]
      · rw [Matrix.diagonal_apply_ne _ hne]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi1 : (i : ℕ) = (r₁ : ℕ) <;>
          simp [hi1, show (r₁ : ℕ) ≠ r₂ from Fin.val_ne_of_ne hne]
    have hv'_eig (r : Fin M) :
        (LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A) (v' r) =
          ((Matrix.toEuclideanLin A).singularValues r ^ 2) • v' r := by
      have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
          Matrix.toEuclideanLin (Aᵀ * A) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        ext x; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hadj, hv'_apply]; ext m
      have h := congrFun (congrFun hAtA m) r
      rw [Matrix.mul_diagonal] at h
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp,
        PiLp.smul_apply, smul_eq_mul]
      simpa only [Matrix.mul_apply] using h.trans (mul_comm _ _)
    have hV'_le : v'.spanIndices {r | (r : ℕ) < d} ≤
        (Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < d} := by
      rw [OrthonormalBasis.spanIndices_eq_span, Submodule.span_le]
      rintro _ ⟨r, hr : (r : ℕ) < d, rfl⟩
      have horth_compl : v' r ∈
          ((Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | ¬ (i : ℕ) < d})ᗮ := by
        rw [OrthonormalBasis.spanIndices_eq_span, Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
        rcases hy with ⟨i, hi : ¬ (i : ℕ) < d, rfl⟩
        have hsymm := (Matrix.toEuclideanLin A).isSymmetric_adjoint_comp_self (v' r)
          ((Matrix.toEuclideanLin A).rightSingularBasis i)
        rw [hv'_eig r, (Matrix.toEuclideanLin A).adjoint_comp_self_rightSingularBasis i,
          inner_smul_left, inner_smul_right] at hsymm
        simp only [RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq] at hsymm
        have hstrict : (Matrix.toEuclideanLin A).singularValues i <
            (Matrix.toEuclideanLin A).singularValues r :=
          (((Matrix.toEuclideanLin A).singularValues_antitone (not_lt.mp hi)).trans_lt hlt).trans_le
            ((Matrix.toEuclideanLin A).singularValues_antitone (by omega))
        have hsq_lt : (Matrix.toEuclideanLin A).singularValues i ^ 2 <
            (Matrix.toEuclideanLin A).singularValues r ^ 2 :=
          pow_lt_pow_left₀ hstrict ((Matrix.toEuclideanLin A).singularValues_nonneg i) two_ne_zero
        have hsub : ((Matrix.toEuclideanLin A).singularValues r ^ 2 -
            (Matrix.toEuclideanLin A).singularValues i ^ 2) *
            ⟪v' r, (Matrix.toEuclideanLin A).rightSingularBasis i⟫_ℝ = 0 := by linarith
        rw [real_inner_comm]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hsq_lt.ne')
      have hcompl :
          ((Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | ¬ (i : ℕ) < d})ᗮ =
            (Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < d} := by
        change ((Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < d}ᶜ)ᗮ = _
        rw [← (Matrix.toEuclideanLin A).rightSingularBasis.orthogonal_spanIndices,
          Submodule.orthogonal_orthogonal]
      rwa [hcompl] at horth_compl
    have hV'_eq : v'.spanIndices {r | (r : ℕ) < d} =
        (Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < d} := by
      refine Submodule.eq_of_le_of_finrank_eq hV'_le ?_
      rw [v'.finrank_spanIndices_set,
        (Matrix.toEuclideanLin A).rightSingularBasis.finrank_spanIndices_set,
        ← Finset.coe_filter_univ, ← Finset.coe_filter_univ, Set.ncard_coe_finset,
        Set.ncard_coe_finset, Fin.card_filter_val_lt, Fin.card_filter_val_lt, hm, min_eq_right hdM]
    refine Matrix.toEuclideanLin.injective (v'.toBasis.ext fun r ↦ ?_)
    rw [OrthonormalBasis.coe_toBasis]
    have htr : Matrix.toEuclideanLin (A.truncatedSVD d) (v' r) =
        if (r : ℕ) < d then Matrix.toEuclideanLin A (v' r) else 0 := by
      have hdef : Matrix.toEuclideanLin (A.truncatedSVD d) (v' r) =
          Matrix.toEuclideanLin A
            (((Matrix.toEuclideanLin A).rightSingularBasis.spanIndices
              {i | (i : ℕ) < d}).starProjection (v' r)) := by
        simp [Matrix.truncatedSVD_def]
      rw [hdef, ← hV'_eq]
      by_cases hrd : (r : ℕ) < d
      · rw [Submodule.starProjection_eq_self_iff.mpr (v'.mem_spanIndices_of_mem hrd),
          ite_eq_left_iff.mpr fun h ↦ absurd hrd h]
      · have horth : v' r ∈ (v'.spanIndices {s | (s : ℕ) < d})ᗮ :=
          v'.orthogonal_spanIndices _ ▸ v'.mem_spanIndices_of_mem hrd
        rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr horth, map_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hrd]
    rw [htr, podModeMatrix_mul_eq_truncate_cols hU_orth hV_orth hA_eq hd]
    have hVt_v' : Matrix.toEuclideanLin Vᵀ (v' r) = EuclideanSpace.single r 1 := by
      ext s
      have h := congrFun (congrFun hV_orth s) r
      rw [hv'_apply]
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
        EuclideanSpace.single, PiLp.single_apply] using h
    ext i
    have hmul : Matrix.toEuclideanLin
        ((Matrix.of fun (p : Fin N) (s : Fin M) ↦ if (s : ℕ) < d then (A * V) p s else 0) * Vᵀ)
          (v' r) =
        Matrix.toEuclideanLin
          (Matrix.of fun (p : Fin N) (s : Fin M) ↦ if (s : ℕ) < d then (A * V) p s else 0)
          (Matrix.toEuclideanLin Vᵀ (v' r)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, hVt_v']
    simp only [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Matrix.mulVec_single_one, Matrix.col_apply, WithLp.ofLp_toLp, Matrix.of_apply]
    by_cases hrd : (r : ℕ) < d
    · rw [hv'_apply]
      simp [hrd, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [hrd]

private lemma vecMul_onesVec_podModeMatrix_mul_eq_zero {N M d : ℕ}
    {A : Matrix (Fin N) (Fin M) ℝ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hA0 : onesVec N ᵥ* A = 0) (hU : IsLeftSingularBasis A U) (hd : d ≤ N) :
    onesVec N ᵥ* (podModeMatrix U hd * (podModeMatrix U hd)ᵀ * A) = 0 := by
  rcases hU with ⟨hU_orth, V, hV_orth, hA_eq⟩
  rw [podModeMatrix_mul_eq_truncate_cols hU_orth hV_orth hA_eq hd, ← Matrix.vecMul_vecMul]
  have htrunc :
      onesVec N ᵥ*
        (Matrix.of fun (i : Fin N) (j : Fin M) ↦ if (j : ℕ) < d then (A * V) i j else 0) = 0 := by
    ext j
    simp only [vecMul_onesVec_apply, Matrix.of_apply, Pi.zero_apply]
    by_cases hj : (j : ℕ) < d
    · simp only [hj, ↓reduceIte]
      have hAV0 : onesVec N ᵥ* (A * V) = 0 := by
        rw [← Matrix.vecMul_vecMul, hA0, Matrix.zero_vecMul]
      simpa only [vecMul_onesVec_apply, Pi.zero_apply] using congrFun hAV0 j
    · simp [hj]
  rw [htrunc, Matrix.zero_vecMul]

/-- **Row-vector form of POD reconstruction mass conservation.** For *every* `N M d : ℕ`
(`hd : d ≤ N`), every unit-mass normalized snapshot matrix `X ∈ ℝ^{N × M}`, and *every* full left
singular basis `U` of `centeredSnapshots X`, the POD reconstruction `podReconstruct X U hd`
satisfies `1_Nᵀ X̂ = 1_Mᵀ` (`onesVec N ᵥ* podReconstruct X U hd = onesVec M`). -/
theorem vecMul_onesVec_podReconstruct {N M d : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMassNormalized X) (hU : IsLeftSingularBasis (centeredSnapshots X) U) (hd : d ≤ N) :
    onesVec N ᵥ* podReconstruct X U hd = onesVec M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · ext m
    exact m.elim0
  · rw [podReconstruct_def, Matrix.vecMul_add,
      vecMul_onesVec_podModeMatrix_mul_eq_zero (vecMul_onesVec_centeredSnapshots hX) hU hd,
      zero_add, ← Matrix.vecMul_vecMul, isMassNormalized_iff_vecMul_onesVec.mp hX,
      Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_onesVec_centeringMatrix hM, sub_zero]

/-- **Mass conservation of POD reconstruction.** For *every* `N M d : ℕ` (`hd : d ≤ N`), every
unit-mass normalized snapshot matrix `X ∈ ℝ^{N × M}`, and *every* full left singular basis `U` of
`centeredSnapshots X`, every reconstructed column of `podReconstruct X U hd` sums to `1`. -/
theorem isMassNormalized_podReconstruct {N M d : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMassNormalized X) (hU : IsLeftSingularBasis (centeredSnapshots X) U) (hd : d ≤ N) :
    IsMassNormalized (podReconstruct X U hd) :=
  isMassNormalized_iff_vecMul_onesVec.mpr (vecMul_onesVec_podReconstruct hX hU hd)

/-- **Basis-free `Matrix.truncatedSVD` mass conservation.** For every unit-mass normalized snapshot
matrix `X ∈ ℝ^{N × M}` and every truncation order `d : ℕ`, adding
`(centeredSnapshots X).truncatedSVD d` to the replicated temporal mean `X * (1 - centeringMatrix M)`
yields a unit-mass normalized snapshot matrix. -/
theorem isMassNormalized_truncatedSVD_add_mean {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsMassNormalized X) (d : ℕ) :
    IsMassNormalized ((centeredSnapshots X).truncatedSVD d + X * (1 - centeringMatrix M)) := by
  by_cases hd : d ≤ N
  · obtain ⟨U, hU, htr⟩ :=
      exists_isLeftSingularBasis_podModeMatrix_mul_eq_truncatedSVD (centeredSnapshots X)
    rw [← htr d hd]
    exact isMassNormalized_podReconstruct hX hU hd
  · have htr_eq : (centeredSnapshots X).truncatedSVD d = centeredSnapshots X := by
      open scoped Matrix.Norms.Frobenius in
      have hsq : ‖centeredSnapshots X - (centeredSnapshots X).truncatedSVD d‖ ^ 2 = 0 := by
        rw [Matrix.frobenius_norm_sub_truncatedSVD_sq]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : (j : ℕ) < min M N := j.isLt.trans_eq (by simp)
        have hjN : (j : ℕ) < N := hjlt.trans_le (min_le_right _ _)
        exact absurd ((Finset.mem_filter.mp hj).2.trans hjN.le) hd
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
    rw [htr_eq, centeredSnapshots_add_mul_one_sub_centeringMatrix]
    exact hX

/-- **Active-mode mass neutrality.** If `X` is unit-mass normalized, `U` is a full left singular
basis of `centeredSnapshots X`, and `d ≤ (centeredSnapshots X).rank` (`hd : d ≤ N`), then every
active POD mode in `podModeMatrix U hd` is orthogonal to `onesVec N`:
`1_Nᵀ U_d = 0_dᵀ` (`onesVec N ᵥ* podModeMatrix U hd = 0`). -/
theorem vecMul_onesVec_podModeMatrix_eq_zero {N M d : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMassNormalized X) (hU : IsLeftSingularBasis (centeredSnapshots X) U)
    (hd : d ≤ N) (hrank : d ≤ (centeredSnapshots X).rank) :
    onesVec N ᵥ* podModeMatrix U hd = 0 := by
  set A := centeredSnapshots X
  rcases hU with ⟨_, V, hV_orth, hA_eq⟩
  have hAV := mul_right_eq_mul_podSigmaMatrix hV_orth hA_eq
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by simp
  ext r
  have hr_lt : (r : ℕ) < Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact r.isLt.trans_le hrank
  have hσ_pos : 0 < (Matrix.toEuclideanLin A).singularValues r :=
    (Matrix.toEuclideanLin A).singularValues_pos_iff_lt_finrank_range.mpr hr_lt
  have hσ_ne : (Matrix.toEuclideanLin A).singularValues r ≠ 0 := hσ_pos.ne'
  have hrM : (r : ℕ) < M :=
    lt_of_not_ge fun hge ↦
      hσ_ne ((Matrix.toEuclideanLin A).singularValues_of_finrank_le (hm.trans_le hge))
  let j : Fin M := ⟨r, hrM⟩
  let k : Fin N := Fin.castLE hd r
  have hcol_eq (i : Fin N) : (A * V) i j = U i k * (Matrix.toEuclideanLin A).singularValues r := by
    rw [hAV]
    simp only [Matrix.mul_apply, podSigmaMatrix_apply]
    rw [Finset.sum_eq_single k (fun p _ hp ↦ by
      have hpne : (p : ℕ) ≠ (j : ℕ) := fun h ↦ hp (Fin.ext h)
      simp [hpne]) (by simp)]
    simp [k, j]
  have hsum_zero : (∑ i : Fin N, U i k) * (Matrix.toEuclideanLin A).singularValues r = 0 := by
    rw [Finset.sum_mul]
    simp_rw [← hcol_eq]
    have hAV0 : onesVec N ᵥ* (A * V) = 0 := by
      rw [← Matrix.vecMul_vecMul, vecMul_onesVec_centeredSnapshots hX, Matrix.zero_vecMul]
    simpa only [vecMul_onesVec_apply, Pi.zero_apply] using congrFun hAV0 j
  have hUk0 : ∑ i : Fin N, U i k = 0 := (mul_eq_zero.mp hsum_zero).resolve_right hσ_ne
  simpa [k] using hUk0

/-- **Mass conservation of out-of-sample affine POD decoding.** Whenever `X` is unit-mass
normalized with `0 < M`, `U` is a full left singular basis of `centeredSnapshots X`, and
`d ≤ (centeredSnapshots X).rank` (`hd : d ≤ N`), the affine POD lifting operator `podDecode X U hd`
conserves unit total mass (`snapshotMass (podDecode X U hd yStar) = 1`) for *every* out-of-sample
latent coordinate vector `yStar : Fin d → ℝ`. -/
theorem snapshotMass_podDecode {N M d : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMassNormalized X) (hM : 0 < M) (hU : IsLeftSingularBasis (centeredSnapshots X) U)
    (hd : d ≤ N) (hrank : d ≤ (centeredSnapshots X).rank) (yStar : Fin d → ℝ) :
    snapshotMass (podDecode X U hd yStar) = 1 := by
  rw [podDecode_def, snapshotMass_add, snapshotMass_temporalMean hX hM,
    snapshotMass_eq_onesVec_dotProduct, Matrix.dotProduct_mulVec,
    vecMul_onesVec_podModeMatrix_eq_zero hX hU hd hrank, zero_dotProduct, add_zero]

/-- **Equation-Free rollout mass conservation with POD decoding.** Under the hypotheses of
`snapshotMass_podDecode`, the full three-tier Equation-Free operator
`equationFreeOperator (podEncode (podModeMatrix U hd)) (S_T^[k]) (podDecode X U hd)` preserves unit
mass at every prediction horizon `k : ℕ` for any latent surrogate map `S_T`. -/
theorem snapshotMass_equationFreeOperator_podDecode_iterate {N M d : ℕ}
    {X : Matrix (Fin N) (Fin M) ℝ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMassNormalized X) (hM : 0 < M) (hU : IsLeftSingularBasis (centeredSnapshots X) U)
    (hd : d ≤ N) (hrank : d ≤ (centeredSnapshots X).rank)
    (S_T : (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ) (x : Fin N → ℝ) :
    snapshotMass
      (equationFreeOperator (podEncode (podModeMatrix U hd)) (S_T^[k]) (podDecode X U hd) x) =
      1 :=
  snapshotMass_equationFreeOperator_iterate (snapshotMass_podDecode hX hM hU hd hrank) _ S_T k x

/-- **Sharpness counterexample at `d = rank(X)` vs `rank(X̃) = rank(X) - 1`.** There exists a
strictly positive unit-mass normalized `2 × 3` snapshot matrix `X` of rank `2` (hence centered rank
`1`) such that for *every* full left singular basis `U` of `centeredSnapshots X`, at truncation
dimension `d = X.rank = 2` (`hd : 2 ≤ 2`), `onesVec 2 ᵥ* podModeMatrix U hd ≠ 0` and out-of-sample
affine POD decoding `podDecode X U hd` fails unit-mass conservation, while the in-sample
reconstructed snapshot matrix `podReconstruct X U hd` still satisfies `IsMassNormalized`. -/
theorem exists_podModeMatrix_vecMul_onesVec_ne_zero_at_rank :
    ∃ X : Matrix (Fin 2) (Fin 3) ℝ,
      (∀ (i : Fin 2) (m : Fin 3), 0 < X i m) ∧
      IsMassNormalized X ∧
      X.rank = 2 ∧
      (centeredSnapshots X).rank = 1 ∧
      ∀ U : Matrix (Fin 2) (Fin 2) ℝ,
        IsLeftSingularBasis (centeredSnapshots X) U →
          onesVec 2 ᵥ* podModeMatrix U (le_rfl : 2 ≤ 2) ≠ 0 ∧
            (∃ yStar : Fin 2 → ℝ, snapshotMass (podDecode X U (le_rfl : 2 ≤ 2) yStar) ≠ 1) ∧
            IsMassNormalized (podReconstruct X U (le_rfl : 2 ≤ 2)) := by
  let X : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ) / 4, 1 / 2, 3 / 4], ![3 / 4, 1 / 2, 1 / 4]]
  have hpos : ∀ (i : Fin 2) (m : Fin 3), 0 < X i m := by
    intro i m
    fin_cases i <;> fin_cases m <;> norm_num [X]
  have hnorm : IsMassNormalized X := by
    intro m
    fin_cases m <;> simp [X, Fin.sum_univ_two] <;> norm_num
  have hrank : X.rank = 2 := by
    have hsurj : LinearMap.range X.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro b
      refine ⟨![-(1 / 2) * b 0 + (3 / 2) * b 1, 0, (3 / 2) * b 0 - (1 / 2) * b 1], ?_⟩
      ext i
      fin_cases i <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    change Module.finrank ℝ (LinearMap.range X.mulVecLin) = 2
    rw [hsurj, finrank_top]
    simp
  have hcrank : (centeredSnapshots X).rank = 1 := by
    have h := rank_centeredSnapshots_add_one hnorm (by decide : 0 < 3)
    omega
  refine ⟨X, hpos, hnorm, hrank, hcrank, fun U hU ↦ ?_⟩
  have hne : onesVec 2 ᵥ* podModeMatrix U (le_rfl : 2 ≤ 2) ≠ 0 := by
    rw [podModeMatrix_self]
    intro hzero
    have hUUt : U * Uᵀ = 1 := mul_transpose_self_of_transpose_mul_self hU.1
    have h1 : onesVec 2 = 0 := by
      calc onesVec 2
          = onesVec 2 ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) := (Matrix.vecMul_one _).symm
        _ = onesVec 2 ᵥ* (U * Uᵀ) := by rw [hUUt]
        _ = (onesVec 2 ᵥ* U) ᵥ* Uᵀ := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hzero, Matrix.zero_vecMul]
    have h10 : (1 : ℝ) = 0 := congrFun h1 0
    norm_num at h10
  refine ⟨hne, ?_, isMassNormalized_podReconstruct hnorm hU le_rfl⟩
  let w : Fin 2 → ℝ := onesVec 2 ᵥ* podModeMatrix U (le_rfl : 2 ≤ 2)
  refine ⟨w, fun hmass ↦ hne ?_⟩
  rw [podDecode_def, snapshotMass_add, snapshotMass_temporalMean hnorm (by decide : 0 < 3),
    snapshotMass_eq_onesVec_dotProduct, Matrix.dotProduct_mulVec] at hmass
  have hw0 : w ⬝ᵥ w = 0 := by linarith
  exact dotProduct_self_eq_zero.mp hw0

end Papers.arxiv_2510_17657
