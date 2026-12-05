module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.TSVD
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for TNF and TNF+ Tensor Robust PCA (`arXiv:2505.04063v1`)

This module defines the paper-specific objects for third-order real tensor robust PCA on top of
the canonical t-product framework (`PaperLib.NumericalAnalysis.LinearAlgebra.TProduct`) and
matrix Schatten norms (`PaperLib.Analysis.Matrix.SchattenNorm`):

* `Tensor3`, `Tensor3Vec`, `toVec`, `ofVec`: canonical slice tensor carrier
  `Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ` and its isometric identification with `EuclideanSpace`.
* `IsSkinnyTSVD`: skinny t-SVD `A = U * S * Vᵀ` with `IsTOrthonormalCols U, V` (Section 2.1).
* `tensorNuclearNorm`, `tensorSpectralNorm`, `tensorOpNorm`, `tensorL1Norm`, `tnfNorm`: normalized
  tensor nuclear norm `(1 / n₃) ∑_k ‖Ā^{(k)}‖_*`, spectral norm, operator norm, `ℓ₁` norm, and
  TNF functional `‖A‖_* / ‖A‖_F` (eqs. (2), (5), Definitions S.1–S.3).
* `colBasis`, `rowBasis`, `tubeBasis`, `unitTensor`, `SatisfiesIncoherence`: basis tensors and
  tensor incoherence conditions (Section 2.3, Definition 2.3).
* `projT`, `projTPerp`, `projSupport`, `tensorSupport`, `tensorSign`: tangent-space, orthogonal,
  and support projections and entrywise sign tensor (Appendix B).
* `tnfObjective`, `IsLocalMinTNF`, `tnfPlusObjective`, `TNFState`, `tnfLagrangian`,
  `IsTNFADMMSeq`, `TNFPlusState`, `tnfPlusLagrangian`, `IsTNFPlusADMMSeq`: optimization models,
  augmented Lagrangians `L₁, L₂`, and ADMM iterate predicates (eqs. (6), (10)–(11), (20),
  (22)–(23)).
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

/-- Third-order real tensor of size `n₁ × n₂ × n₃`, carried directly by its frontal slices
`Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ` for full compatibility with `Matrix.tMul`, `Matrix.tFftReal`,
`Matrix.IsFullTSVD`, and `Matrix.tubalRank`. -/
abbrev Tensor3 (n₁ n₂ n₃ : ℕ) :=
  Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ

/-- Euclidean vector carrier `EuclideanSpace ℝ (Fin n₃ × Fin n₁ × Fin n₂)` isometric to `Tensor3`
under the Frobenius norm. -/
abbrev Tensor3Vec (n₁ n₂ n₃ : ℕ) :=
  EuclideanSpace ℝ (Fin n₃ × Fin n₁ × Fin n₂)

/-- `ℝ`-linear equivalence flattening `Tensor3 n₁ n₂ n₃` to `Tensor3Vec n₁ n₂ n₃`. -/
def toVec {n₁ n₂ n₃ : ℕ} : Tensor3 n₁ n₂ n₃ ≃ₗ[ℝ] Tensor3Vec n₁ n₂ n₃ where
  toFun A := WithLp.toLp 2 fun p : Fin n₃ × Fin n₁ × Fin n₂ ↦ A p.1 p.2.1 p.2.2
  invFun v k := Matrix.of fun i j ↦ v (k, i, j)
  left_inv A := by ext k i j; rfl
  right_inv v := by ext ⟨k, i, j⟩; rfl
  map_add' A B := by ext ⟨k, i, j⟩; rfl
  map_smul' c A := by ext ⟨k, i, j⟩; rfl

/-- Inverse `ℝ`-linear equivalence reshaping `Tensor3Vec n₁ n₂ n₃` into `Tensor3 n₁ n₂ n₃`. -/
def ofVec {n₁ n₂ n₃ : ℕ} : Tensor3Vec n₁ n₂ n₃ ≃ₗ[ℝ] Tensor3 n₁ n₂ n₃ :=
  toVec.symm

lemma toVec_def {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    toVec A = WithLp.toLp 2 fun p : Fin n₃ × Fin n₁ × Fin n₂ ↦ A p.1 p.2.1 p.2.2 := by rfl

lemma ofVec_def {n₁ n₂ n₃ : ℕ} (v : Tensor3Vec n₁ n₂ n₃) :
    ofVec v = toVec.symm v := by rfl

@[simp]
lemma toVec_apply {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) (p : Fin n₃ × Fin n₁ × Fin n₂) :
    toVec A p = A p.1 p.2.1 p.2.2 := by rfl

@[simp]
lemma ofVec_apply {n₁ n₂ n₃ : ℕ} (v : Tensor3Vec n₁ n₂ n₃)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    ofVec v k i j = v (k, i, j) := by rfl

@[simp]
lemma ofVec_toVec {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) : ofVec (toVec A) = A := by
  exact toVec.left_inv A

@[simp]
lemma toVec_ofVec {n₁ n₂ n₃ : ℕ} (v : Tensor3Vec n₁ n₂ n₃) : toVec (ofVec v) = v := by
  exact toVec.right_inv v

@[simp] lemma toVec_zero {n₁ n₂ n₃ : ℕ} : toVec (0 : Tensor3 n₁ n₂ n₃) = 0 := map_zero toVec
@[simp] lemma toVec_add {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    toVec (A + B) = toVec A + toVec B := map_add toVec A B
@[simp] lemma toVec_sub {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    toVec (A - B) = toVec A - toVec B := map_sub toVec A B
@[simp] lemma toVec_neg {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    toVec (-A) = -toVec A := map_neg toVec A
lemma toVec_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    toVec (c • A) = c • toVec A := map_smul toVec c A

@[simp] lemma ofVec_zero {n₁ n₂ n₃ : ℕ} : ofVec (0 : Tensor3Vec n₁ n₂ n₃) = 0 := map_zero ofVec
@[simp] lemma ofVec_add {n₁ n₂ n₃ : ℕ} (u v : Tensor3Vec n₁ n₂ n₃) :
    ofVec (u + v) = ofVec u + ofVec v := map_add ofVec u v
@[simp] lemma ofVec_sub {n₁ n₂ n₃ : ℕ} (u v : Tensor3Vec n₁ n₂ n₃) :
    ofVec (u - v) = ofVec u - ofVec v := map_sub ofVec u v
@[simp] lemma ofVec_neg {n₁ n₂ n₃ : ℕ} (v : Tensor3Vec n₁ n₂ n₃) :
    ofVec (-v) = -ofVec v := map_neg ofVec v
lemma ofVec_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (v : Tensor3Vec n₁ n₂ n₃) :
    ofVec (c • v) = c • ofVec v := map_smul ofVec c v

/-! ### Skinny t-SVD and Tensor Norms (Section 2.1–2.2, Definitions S.1–S.3) -/

/-- Skinny t-SVD of `A : Tensor3 n₁ n₂ n₃` with tubal rank bound `r`: `A = U * S * Vᵀ` where
`U, V` have t-orthonormal lateral slices (`IsTOrthonormalCols`) and `S` is `f`-diagonal with
nonnegative real Fourier singular values (Section 2.1). -/
def IsSkinnyTSVD {n₁ n₂ n₃ r : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃)
    (U : Tensor3 n₁ r n₃) (S : Tensor3 r r n₃) (V : Tensor3 n₂ r n₃) : Prop :=
  IsTOrthonormalCols U ∧ IsTOrthonormalCols V ∧ IsFDiagonal S ∧
    (∀ (ξ : Fin n₃) (j : Fin r), 0 ≤ (tFftReal S ξ j j).re ∧ (tFftReal S ξ j j).im = 0) ∧
    A = tMul (tMul U S) (tTranspose V)

lemma isSkinnyTSVD_def {n₁ n₂ n₃ r : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃)
    (U : Tensor3 n₁ r n₃) (S : Tensor3 r r n₃) (V : Tensor3 n₂ r n₃) :
    IsSkinnyTSVD A U S V ↔
      IsTOrthonormalCols U ∧ IsTOrthonormalCols V ∧ IsFDiagonal S ∧
        (∀ (ξ : Fin n₃) (j : Fin r),
          0 ≤ (tFftReal S ξ j j).re ∧ (tFftReal S ξ j j).im = 0) ∧
        A = tMul (tMul U S) (tTranspose V) := Iff.rfl

/-- Tensor nuclear norm `‖A‖_* = (1 / n₃) ∑_k ‖Ā^{(k)}‖_*` (eq. (2)). -/
noncomputable def tensorNuclearNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) : ℝ :=
  (n₃ : ℝ)⁻¹ * ∑ k : Fin n₃, Matrix.schattenNorm 1 (tFftReal A k)

lemma tensorNuclearNorm_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm A =
      (n₃ : ℝ)⁻¹ * ∑ k : Fin n₃, Matrix.schattenNorm 1 (tFftReal A k) := by rfl

section SpectralOpNorm
open scoped Matrix.Norms.L2Operator

/-- Tensor spectral norm `‖A‖ = max_k ‖Ā^{(k)}‖_{op}` (Definition S.3). -/
noncomputable def tensorSpectralNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin n₃ ↦ ‖tFftReal A k‖

lemma tensorSpectralNorm_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin n₃ ↦ ‖tFftReal A k‖ := by rfl

end SpectralOpNorm

/-- Tensor operator norm `‖F‖_{op} = sup_{‖X‖_F ≤ 1} ‖F(X)‖_F` (Definitions S.1–S.2). -/
noncomputable def tensorOpNorm {n₁ n₂ n₃ n₄ : ℕ}
    (F : Tensor3 n₁ n₂ n₃ →ₗ[ℝ] Tensor3 n₄ n₂ n₃) : ℝ :=
  ‖((toVec.toLinearMap.comp F).comp ofVec.toLinearMap).toContinuousLinearMap‖

lemma tensorOpNorm_def {n₁ n₂ n₃ n₄ : ℕ}
    (F : Tensor3 n₁ n₂ n₃ →ₗ[ℝ] Tensor3 n₄ n₂ n₃) :
    tensorOpNorm F =
      ‖((toVec.toLinearMap.comp F).comp ofVec.toLinearMap).toContinuousLinearMap‖ := by rfl

/-- Entrywise `ℓ₁` norm `‖A‖₁ = ∑_{k,i,j} |A k i j|` (Table 1). -/
def tensorL1Norm {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) : ℝ :=
  ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, |A k i j|

lemma tensorL1Norm_def {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm A = ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, |A k i j| := by rfl

/-- The TNF regularization functional `‖A‖_{TNF} := ‖A‖_* / ‖A‖_F` (eq. (5)). -/
noncomputable def tnfNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) : ℝ :=
  tensorNuclearNorm A / tFrobNorm A

lemma tnfNorm_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tnfNorm A = tensorNuclearNorm A / tFrobNorm A := by rfl

/-! ### Basis Tensors, Incoherence, Projections, and Sign Tensor (Section 2.3 & Appendix B) -/

/-- Column basis tensor `e⃗_i ∈ ℝ^{n₁ × 1 × n₃}` with entry `1` at `(0, i, 0)` (Section 2.3). -/
def colBasis {n₁ n₃ : ℕ} [NeZero n₃] (i : Fin n₁) : Tensor3 n₁ 1 n₃ :=
  fun k ↦ Matrix.of fun a _ ↦ if k = 0 ∧ a = i then 1 else 0

lemma colBasis_def {n₁ n₃ : ℕ} [NeZero n₃] (i : Fin n₁) :
    colBasis (n₃ := n₃) i = fun k ↦ Matrix.of fun a _ ↦ if k = 0 ∧ a = i then 1 else 0 := by
  rfl

@[simp]
lemma colBasis_apply {n₁ n₃ : ℕ} [NeZero n₃] (i : Fin n₁) (k : Fin n₃) (a : Fin n₁) (b : Fin 1) :
    colBasis i k a b = if k = 0 ∧ a = i then 1 else 0 := by rfl

/-- Row basis tensor `e⃗_j^* ∈ ℝ^{1 × n₂ × n₃}` (Section 2.3). -/
def rowBasis {n₂ n₃ : ℕ} [NeZero n₃] (j : Fin n₂) : Tensor3 1 n₂ n₃ :=
  tTranspose (colBasis j)

lemma rowBasis_def {n₂ n₃ : ℕ} [NeZero n₃] (j : Fin n₂) :
    rowBasis (n₃ := n₃) j = tTranspose (colBasis j) := by rfl

/-- Tube basis tensor `ė_l ∈ ℝ^{1 × 1 × n₃}` with entry `1` at `(l, 0, 0)` (Section 2.3). -/
def tubeBasis {n₃ : ℕ} (l : Fin n₃) : Tensor3 1 1 n₃ :=
  fun k ↦ Matrix.of fun _ _ ↦ if k = l then 1 else 0

lemma tubeBasis_def {n₃ : ℕ} (l : Fin n₃) :
    tubeBasis l = fun k ↦ Matrix.of fun _ _ ↦ if k = l then 1 else 0 := by rfl

@[simp]
lemma tubeBasis_apply {n₃ : ℕ} (l k : Fin n₃) (a b : Fin 1) :
    tubeBasis l k a b = if k = l then 1 else 0 := by rfl

/-- Standard unit tensor `e_{ijl} ∈ ℝ^{n₁ × n₂ × n₃}` with single entry `1` at `(l, i, j)`
(Section 2.3). -/
def unitTensor {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (l : Fin n₃) : Tensor3 n₁ n₂ n₃ :=
  fun k ↦ Matrix.of fun a b ↦ if k = l ∧ a = i ∧ b = j then 1 else 0

lemma unitTensor_def {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (l : Fin n₃) :
    unitTensor i j l = fun k ↦ Matrix.of fun a b ↦ if k = l ∧ a = i ∧ b = j then 1 else 0 := by
  rfl

@[simp]
lemma unitTensor_apply {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) (l k : Fin n₃)
    (a : Fin n₁) (b : Fin n₂) :
    unitTensor i j l k a b = if k = l ∧ a = i ∧ b = j then 1 else 0 := by rfl

/-- Tensor incoherence conditions with parameter `μ > 0` for skinny t-SVD factors `(U, V)`
(Definition 2.3, eq. (7)). -/
def SatisfiesIncoherence {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (μ : ℝ) : Prop :=
  0 < μ ∧
    (∀ i : Fin n₁, tFrobNorm (tMul (tTranspose U) (colBasis i)) ≤
      Real.sqrt (μ * r / ((n₁ : ℝ) * n₃))) ∧
    (∀ j : Fin n₂, tFrobNorm (tMul (tTranspose V) (colBasis j)) ≤
      Real.sqrt (μ * r / ((n₂ : ℝ) * n₃))) ∧
    tInfNorm (tMul U (tTranspose V)) ≤ Real.sqrt (μ * r / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2))

lemma satisfiesIncoherence_def {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (μ : ℝ) :
    SatisfiesIncoherence U V μ ↔
      0 < μ ∧
        (∀ i : Fin n₁, tFrobNorm (tMul (tTranspose U) (colBasis i)) ≤
          Real.sqrt (μ * r / ((n₁ : ℝ) * n₃))) ∧
        (∀ j : Fin n₂, tFrobNorm (tMul (tTranspose V) (colBasis j)) ≤
          Real.sqrt (μ * r / ((n₂ : ℝ) * n₃))) ∧
        tInfNorm (tMul U (tTranspose V)) ≤
          Real.sqrt (μ * r / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)) := Iff.rfl

/-- Projection `P_T(Z) = U * Uᵀ * Z + Z * V * Vᵀ - U * Uᵀ * Z * V * Vᵀ` (eq. (S.2)). -/
def projT {n₁ n₂ n₃ r : ℕ}
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) : Tensor3 n₁ n₂ n₃ :=
  let PU := tMul U (tTranspose U)
  let PV := tMul V (tTranspose V)
  tMul PU Z + tMul Z PV - tMul (tMul PU Z) PV

lemma projT_def {n₁ n₂ n₃ r : ℕ}
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) :
    projT U V Z =
      tMul (tMul U (tTranspose U)) Z + tMul Z (tMul V (tTranspose V)) -
        tMul (tMul (tMul U (tTranspose U)) Z) (tMul V (tTranspose V)) := by rfl

/-- Orthogonal complement projection `P_{T^⊥}(Z) = Z - P_T(Z)` (eq. (S.2)). -/
def projTPerp {n₁ n₂ n₃ r : ℕ}
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) : Tensor3 n₁ n₂ n₃ :=
  Z - projT U V Z

lemma projTPerp_def {n₁ n₂ n₃ r : ℕ}
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (Z : Tensor3 n₁ n₂ n₃) :
    projTPerp U V Z = Z - projT U V Z := by rfl

/-- Coordinate projection `P_Ω(Z)` onto an index subset `Ω ⊆ Fin n₃ × Fin n₁ × Fin n₂`
(Appendix B). -/
def projSupport {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (Z : Tensor3 n₁ n₂ n₃) : Tensor3 n₁ n₂ n₃ :=
  fun k ↦ Matrix.of fun i j ↦ if (k, i, j) ∈ Ω then Z k i j else 0

lemma projSupport_def {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (Z : Tensor3 n₁ n₂ n₃) :
    projSupport Ω Z = fun k ↦ Matrix.of fun i j ↦ if (k, i, j) ∈ Ω then Z k i j else 0 := by rfl

@[simp]
lemma projSupport_apply {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (Z : Tensor3 n₁ n₂ n₃)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    projSupport Ω Z k i j = if (k, i, j) ∈ Ω then Z k i j else 0 := by rfl

/-- Support finset `supp(E) = {(k, i, j) | E k i j ≠ 0}` of a tensor `E`. -/
noncomputable def tensorSupport {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) :
    Finset (Fin n₃ × Fin n₁ × Fin n₂) := by
  classical
  exact Finset.univ.filter fun p : Fin n₃ × Fin n₁ × Fin n₂ ↦ E p.1 p.2.1 p.2.2 ≠ 0

lemma mem_tensorSupport {n₁ n₂ n₃ : ℕ} {E : Tensor3 n₁ n₂ n₃}
    {p : Fin n₃ × Fin n₁ × Fin n₂} :
    p ∈ tensorSupport E ↔ E p.1 p.2.1 p.2.2 ≠ 0 := by
  classical
  simp [tensorSupport]

/-- Entrywise sign tensor `sgn(E)` with entries in `{-1, 0, 1}`. -/
noncomputable def tensorSign {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) : Tensor3 n₁ n₂ n₃ :=
  fun k ↦ Matrix.of fun i j ↦ if 0 < E k i j then (1 : ℝ) else if E k i j < 0 then -1 else 0

lemma tensorSign_def {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) :
    tensorSign E = fun k ↦ Matrix.of fun i j ↦
      if 0 < E k i j then (1 : ℝ) else if E k i j < 0 then -1 else 0 := by rfl

@[simp]
lemma tensorSign_apply {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    tensorSign E k i j = if 0 < E k i j then (1 : ℝ) else if E k i j < 0 then -1 else 0 := by rfl

/-! ### TNF and TNF+ Optimization Models, Augmented Lagrangians, and ADMM Schemes -/

/-- Objective function of the TNF model: `‖L‖_* / ‖L‖_F + λ ‖E‖₁` (eq. (6)). -/
noncomputable def tnfObjective {n₁ n₂ n₃ : ℕ} [NeZero n₃] (lam : ℝ)
    (L E : Tensor3 n₁ n₂ n₃) : ℝ :=
  tnfNorm L + lam * tensorL1Norm E

lemma tnfObjective_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (lam : ℝ) (L E : Tensor3 n₁ n₂ n₃) :
    tnfObjective lam L E = tnfNorm L + lam * tensorL1Norm E := by rfl

/-- Local minimality of `(L₀, E₀)` for the TNF model (6) along `L + E = L₀ + E₀`
(cf. eq. (S.15)). -/
def IsLocalMinTNF {n₁ n₂ n₃ : ℕ} [NeZero n₃] (lam : ℝ) (L₀ E₀ : Tensor3 n₁ n₂ n₃) : Prop :=
  ∃ tBar : ℝ, 0 < tBar ∧
    ∀ Z : Tensor3 n₁ n₂ n₃, tFrobNorm Z ≤ tBar →
      tnfObjective lam L₀ E₀ ≤ tnfObjective lam (L₀ + Z) (E₀ - Z)

lemma isLocalMinTNF_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (lam : ℝ) (L₀ E₀ : Tensor3 n₁ n₂ n₃) :
    IsLocalMinTNF lam L₀ E₀ ↔
      ∃ tBar : ℝ, 0 < tBar ∧
        ∀ Z : Tensor3 n₁ n₂ n₃, tFrobNorm Z ≤ tBar →
          tnfObjective lam L₀ E₀ ≤ tnfObjective lam (L₀ + Z) (E₀ - Z) := Iff.rfl

/-- Objective function of the TNF+ model: `‖L‖_* / ‖L‖_F + λ ‖E‖₁ / ‖E‖_F` (eq. (20)). -/
noncomputable def tnfPlusObjective {n₁ n₂ n₃ : ℕ} [NeZero n₃] (lam : ℝ)
    (L E : Tensor3 n₁ n₂ n₃) : ℝ :=
  tnfNorm L + lam * (tensorL1Norm E / tFrobNorm E)

lemma tnfPlusObjective_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (lam : ℝ) (L E : Tensor3 n₁ n₂ n₃) :
    tnfPlusObjective lam L E = tnfNorm L + lam * (tensorL1Norm E / tFrobNorm E) := by rfl

/-- Five-block Hilbert state space `C = (L, H, E, Y, Z)` for TNF-ADMM. -/
abbrev TNFState (n₁ n₂ n₃ : ℕ) :=
  PiLp 2 (fun _ : Fin 5 ↦ Tensor3Vec n₁ n₂ n₃)

/-- Pack five `Tensor3Vec` blocks `(L, H, E, Y, Z)` into a `TNFState`. -/
def mkTNFStateVec {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3Vec n₁ n₂ n₃) : TNFState n₁ n₂ n₃ :=
  WithLp.toLp 2 ![L, H, E, Y, Z]

/-- Pack five `Tensor3` blocks `(L, H, E, Y, Z)` into a `TNFState`. -/
def mkTNFState {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) : TNFState n₁ n₂ n₃ :=
  mkTNFStateVec (toVec L) (toVec H) (toVec E) (toVec Y) (toVec Z)

lemma mkTNFState_def {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) :
    mkTNFState L H E Y Z =
      mkTNFStateVec (toVec L) (toVec H) (toVec E) (toVec Y) (toVec Z) := by rfl

@[simp] lemma mkTNFStateVec_0 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3Vec n₁ n₂ n₃) :
    mkTNFStateVec L H E Y Z 0 = L := by rfl
@[simp] lemma mkTNFStateVec_1 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3Vec n₁ n₂ n₃) :
    mkTNFStateVec L H E Y Z 1 = H := by rfl
@[simp] lemma mkTNFStateVec_2 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3Vec n₁ n₂ n₃) :
    mkTNFStateVec L H E Y Z 2 = E := by rfl
@[simp] lemma mkTNFStateVec_3 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3Vec n₁ n₂ n₃) :
    mkTNFStateVec L H E Y Z 3 = Y := by rfl
@[simp] lemma mkTNFStateVec_4 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3Vec n₁ n₂ n₃) :
    mkTNFStateVec L H E Y Z 4 = Z := by rfl

@[simp] lemma mkTNFState_0 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) :
    mkTNFState L H E Y Z 0 = toVec L := by rfl
@[simp] lemma mkTNFState_1 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) :
    mkTNFState L H E Y Z 1 = toVec H := by rfl
@[simp] lemma mkTNFState_2 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) :
    mkTNFState L H E Y Z 2 = toVec E := by rfl
@[simp] lemma mkTNFState_3 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) :
    mkTNFState L H E Y Z 3 = toVec Y := by rfl
@[simp] lemma mkTNFState_4 {n₁ n₂ n₃ : ℕ} (L H E Y Z : Tensor3 n₁ n₂ n₃) :
    mkTNFState L H E Y Z 4 = toVec Z := by rfl

/-- Augmented Lagrangian `L₁(L, H, E, Y, Z)` for the TNF model (eq. (10)). -/
noncomputable def tnfLagrangian {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (C : TNFState n₁ n₂ n₃) : ℝ :=
  tensorNuclearNorm (ofVec (C 0)) / ‖C 1‖ + lam * tensorL1Norm (ofVec (C 2)) +
    (μ₁ / 2) * ‖C 0 - C 1‖ ^ 2 + ⟪C 3, C 0 - C 1⟫_ℝ +
    (μ₂ / 2) * ‖C 0 + C 2 - toVec X‖ ^ 2 + ⟪C 4, C 0 + C 2 - toVec X⟫_ℝ

lemma tnfLagrangian_def {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (C : TNFState n₁ n₂ n₃) :
    tnfLagrangian X lam μ₁ μ₂ C =
      tensorNuclearNorm (ofVec (C 0)) / ‖C 1‖ + lam * tensorL1Norm (ofVec (C 2)) +
        (μ₁ / 2) * ‖C 0 - C 1‖ ^ 2 + ⟪C 3, C 0 - C 1⟫_ℝ +
        (μ₂ / 2) * ‖C 0 + C 2 - toVec X‖ ^ 2 + ⟪C 4, C 0 + C 2 - toVec X⟫_ℝ := by rfl

/-- Predicate expressing that `C : ℕ → TNFState n₁ n₂ n₃` is a sequence of TNF-ADMM iterates
generated by eq. (11) (global minimizers of the `L`, `H ≠ 0`, `E` subproblems and dual updates for
`Y`, `Z`). -/
def IsTNFADMMSeq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (C : ℕ → TNFState n₁ n₂ n₃) : Prop :=
  ∀ k : ℕ,
    (∀ L' : Tensor3Vec n₁ n₂ n₃,
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3) (C k 4)) ≤
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L' (C k 1) (C k 2) (C k 3) (C k 4))) ∧
    C (k + 1) 1 ≠ 0 ∧
    (∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
      tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3) (C k 4)) ≤
      tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) H' (C k 2) (C k 3) (C k 4))) ∧
    (∀ E' : Tensor3Vec n₁ n₂ n₃,
      tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 3) (C k 4)) ≤
      tnfLagrangian X lam μ₁ μ₂
        (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) E' (C k 3) (C k 4))) ∧
    C (k + 1) 3 = C k 3 + μ₁ • (C (k + 1) 0 - C (k + 1) 1) ∧
    C (k + 1) 4 = C k 4 + μ₂ • (C (k + 1) 0 + C (k + 1) 2 - toVec X)

lemma isTNFADMMSeq_def {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (C : ℕ → TNFState n₁ n₂ n₃) :
    IsTNFADMMSeq X lam μ₁ μ₂ C ↔
      ∀ k : ℕ,
        (∀ L' : Tensor3Vec n₁ n₂ n₃,
          tnfLagrangian X lam μ₁ μ₂
            (mkTNFStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3) (C k 4)) ≤
          tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L' (C k 1) (C k 2) (C k 3) (C k 4))) ∧
        C (k + 1) 1 ≠ 0 ∧
        (∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
          tnfLagrangian X lam μ₁ μ₂
            (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3) (C k 4)) ≤
          tnfLagrangian X lam μ₁ μ₂
            (mkTNFStateVec (C (k + 1) 0) H' (C k 2) (C k 3) (C k 4))) ∧
        (∀ E' : Tensor3Vec n₁ n₂ n₃,
          tnfLagrangian X lam μ₁ μ₂
            (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 3) (C k 4)) ≤
          tnfLagrangian X lam μ₁ μ₂
            (mkTNFStateVec (C (k + 1) 0) (C (k + 1) 1) E' (C k 3) (C k 4))) ∧
        C (k + 1) 3 = C k 3 + μ₁ • (C (k + 1) 0 - C (k + 1) 1) ∧
        C (k + 1) 4 = C k 4 + μ₂ • (C (k + 1) 0 + C (k + 1) 2 - toVec X) := Iff.rfl

/-- Seven-block Hilbert state space `C = (L, H, E, D, Y, Z, U)` for TNF+-ADMM. -/
abbrev TNFPlusState (n₁ n₂ n₃ : ℕ) :=
  PiLp 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃)

/-- Pack seven `Tensor3Vec` blocks `(L, H, E, D, Y, Z, U)` into a `TNFPlusState`. -/
def mkTNFPlusStateVec {n₁ n₂ n₃ : ℕ}
    (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) : TNFPlusState n₁ n₂ n₃ :=
  WithLp.toLp 2 ![L, H, E, D, Y, Z, U]

/-- Pack seven `Tensor3` blocks `(L, H, E, D, Y, Z, U)` into a `TNFPlusState`. -/
def mkTNFPlusState {n₁ n₂ n₃ : ℕ}
    (L H E D Y Z U : Tensor3 n₁ n₂ n₃) : TNFPlusState n₁ n₂ n₃ :=
  mkTNFPlusStateVec (toVec L) (toVec H) (toVec E) (toVec D) (toVec Y) (toVec Z) (toVec U)

lemma mkTNFPlusState_def {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3 n₁ n₂ n₃) :
    mkTNFPlusState L H E D Y Z U =
      mkTNFPlusStateVec (toVec L) (toVec H) (toVec E) (toVec D)
        (toVec Y) (toVec Z) (toVec U) := by rfl

@[simp] lemma mkTNFPlusStateVec_0 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 0 = L := by rfl
@[simp] lemma mkTNFPlusStateVec_1 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 1 = H := by rfl
@[simp] lemma mkTNFPlusStateVec_2 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 2 = E := by rfl
@[simp] lemma mkTNFPlusStateVec_3 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 3 = D := by rfl
@[simp] lemma mkTNFPlusStateVec_4 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 4 = Y := by rfl
@[simp] lemma mkTNFPlusStateVec_5 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 5 = Z := by rfl
@[simp] lemma mkTNFPlusStateVec_6 {n₁ n₂ n₃ : ℕ} (L H E D Y Z U : Tensor3Vec n₁ n₂ n₃) :
    mkTNFPlusStateVec L H E D Y Z U 6 = U := by rfl

/-- Augmented Lagrangian `L₂(L, H, E, D, Y, Z, U)` for the TNF+ model (eq. (22)). -/
noncomputable def tnfPlusLagrangian {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (C : TNFPlusState n₁ n₂ n₃) : ℝ :=
  tensorNuclearNorm (ofVec (C 0)) / ‖C 1‖ + lam * (tensorL1Norm (ofVec (C 2)) / ‖C 3‖) +
    (μ₁ / 2) * ‖C 0 - C 1‖ ^ 2 + ⟪C 4, C 0 - C 1⟫_ℝ +
    (μ₂ / 2) * ‖C 0 + C 2 - toVec X‖ ^ 2 + ⟪C 5, C 0 + C 2 - toVec X⟫_ℝ +
    (μ₃ / 2) * ‖C 2 - C 3‖ ^ 2 + ⟪C 6, C 2 - C 3⟫_ℝ

lemma tnfPlusLagrangian_def {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (C : TNFPlusState n₁ n₂ n₃) :
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ C =
      tensorNuclearNorm (ofVec (C 0)) / ‖C 1‖ + lam * (tensorL1Norm (ofVec (C 2)) / ‖C 3‖) +
        (μ₁ / 2) * ‖C 0 - C 1‖ ^ 2 + ⟪C 4, C 0 - C 1⟫_ℝ +
        (μ₂ / 2) * ‖C 0 + C 2 - toVec X‖ ^ 2 + ⟪C 5, C 0 + C 2 - toVec X⟫_ℝ +
        (μ₃ / 2) * ‖C 2 - C 3‖ ^ 2 + ⟪C 6, C 2 - C 3⟫_ℝ := by rfl

/-- Predicate expressing that `C : ℕ → TNFPlusState n₁ n₂ n₃` is a sequence of TNF+-ADMM
iterates generated by eq. (23). -/
def IsTNFPlusADMMSeq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (C : ℕ → TNFPlusState n₁ n₂ n₃) : Prop :=
  ∀ k : ℕ,
    (∀ L' : Tensor3Vec n₁ n₂ n₃,
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3) (C k 4) (C k 5) (C k 6)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec L' (C k 1) (C k 2) (C k 3) (C k 4) (C k 5) (C k 6))) ∧
    C (k + 1) 1 ≠ 0 ∧
    (∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3)
          (C k 4) (C k 5) (C k 6)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) H' (C k 2) (C k 3) (C k 4) (C k 5) (C k 6))) ∧
    (∀ E' : Tensor3Vec n₁ n₂ n₃,
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 3)
          (C k 4) (C k 5) (C k 6)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) E' (C k 3)
          (C k 4) (C k 5) (C k 6))) ∧
    C (k + 1) 3 ≠ 0 ∧
    (∀ D' : Tensor3Vec n₁ n₂ n₃, D' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C (k + 1) 3)
          (C k 4) (C k 5) (C k 6)) ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃
        (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) D'
          (C k 4) (C k 5) (C k 6))) ∧
    C (k + 1) 4 = C k 4 + μ₁ • (C (k + 1) 0 - C (k + 1) 1) ∧
    C (k + 1) 5 = C k 5 + μ₂ • (C (k + 1) 0 + C (k + 1) 2 - toVec X) ∧
    C (k + 1) 6 = C k 6 + μ₃ • (C (k + 1) 2 - C (k + 1) 3)

lemma isTNFPlusADMMSeq_def {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (C : ℕ → TNFPlusState n₁ n₂ n₃) :
    IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C ↔
      ∀ k : ℕ,
        (∀ L' : Tensor3Vec n₁ n₂ n₃,
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) (C k 1) (C k 2) (C k 3)
              (C k 4) (C k 5) (C k 6)) ≤
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec L' (C k 1) (C k 2) (C k 3) (C k 4) (C k 5) (C k 6))) ∧
        C (k + 1) 1 ≠ 0 ∧
        (∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C k 2) (C k 3)
              (C k 4) (C k 5) (C k 6)) ≤
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) H' (C k 2) (C k 3) (C k 4) (C k 5) (C k 6))) ∧
        (∀ E' : Tensor3Vec n₁ n₂ n₃,
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C k 3)
              (C k 4) (C k 5) (C k 6)) ≤
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) E' (C k 3)
              (C k 4) (C k 5) (C k 6))) ∧
        C (k + 1) 3 ≠ 0 ∧
        (∀ D' : Tensor3Vec n₁ n₂ n₃, D' ≠ 0 →
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) (C (k + 1) 3)
              (C k 4) (C k 5) (C k 6)) ≤
          tnfPlusLagrangian X lam μ₁ μ₂ μ₃
            (mkTNFPlusStateVec (C (k + 1) 0) (C (k + 1) 1) (C (k + 1) 2) D'
              (C k 4) (C k 5) (C k 6))) ∧
        C (k + 1) 4 = C k 4 + μ₁ • (C (k + 1) 0 - C (k + 1) 1) ∧
        C (k + 1) 5 = C k 5 + μ₂ • (C (k + 1) 0 + C (k + 1) 2 - toVec X) ∧
        C (k + 1) 6 = C k 6 + μ₃ • (C (k + 1) 2 - C (k + 1) 3) := Iff.rfl

end Papers.arxiv_2505_04063
