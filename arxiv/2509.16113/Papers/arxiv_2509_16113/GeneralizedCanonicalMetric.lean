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

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import PaperLib.Geometry.Riemannian.IndefiniteStiefel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2509_16113.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Generalized Canonical Metric on the Indefinite Stiefel Manifold
Formalization of Section 3 (`\label{sec:metric}`, lines 327–586) of Dinh Van Tiep, Duong Thi
Viet An, Nguyen Thi Ngoc Oanh, and Nguyen Thanh Son, *A generalized canonical metric for
optimization on the indefinite Stiefel manifold* (`arXiv:2509.16113`).
## Main declarations
* Kronecker solving-free criterion (`\eqref{eq:Lya_Uxy_2}`): `blockMetricInv`,
  `transpose_mul_blockMetricInv_mul_self`, `kroneckerSum_eq_two_smul_one_iff`,
  `kroneckerSum_blockCoeff_eq_two_smul_one_iff`, `lyapunovMap_scalar_blockCoeff_eq_iff`.
* Generalized canonical metric (`\eqref{eq:explicitMx_2}`, `\eqref{eq:M_X_general}`):
  `genCanonMetricInv`, `genCanonMetric`, `genCanonMetric_mul_genCanonMetricInv`,
  `posDef_genCanonMetricInv`, `posDef_genCanonMetric`, `genCanonInner`, `genCanonInner_decompose`.
* Smooth parameter choices (`\eqref{eq:Mx_choice1}`, `\eqref{eq:Xperp_2}`):
  `genCanonMetricChoice1`, `genCanonMetric_choice1_eq`, `genCanonRiemannianMetric1`,
  `orthComplement_proj_eq_one_sub`, `genCanonMetricChoice2`, `genCanonMetric_choice2_eq`,
  `genCanonRiemannianMetric2`, `choice1_second_term_indep`, `choice2_second_term_indep`.
* Normal space, projections, gradients & reductions (`prop:normsp2`, `prop:projectiongrho`,
  `prop:gradf_gen`): `genCanonNormalSubmodule`, `tractableNormalSubmodule_genCanonMetric_eq`,
  `genCanonTangentProj`, `genCanonNormalProj`, `genCanonGrad`, `genCanonGradChoice1`,
  `genCanonGradChoice2`, `mvfderiv_coe_mgradient_genCanonRiemannianMetric1`,
  `mvfderiv_coe_mgradient_genCanonRiemannianMetric2`, literature reductions, and
  `minkowski32_genCanon_witness`.
## Source correspondence
* Section 3 (`\label{sec:metric}`, lines 327–586) of `JOTA_2026_iSt_Canon_Metric.tex`.
## Formalization Notes
* Line 419 (Choice 2 substitution): the source writes
  $X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} \Gamma_3
  (X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top
  = X_\perp (X_\perp^\top X_\perp)^{-1} X_\perp^\top$ with $\Gamma_3$ in place of $\Gamma_3^{-1}$.
  `line419_counterexample` constructs a counterexample on
  $\mathrm{iSt}_{\mathrm{diag}(1,2), 1}(1, 2)$, and `line419_repaired_inv` proves the corrected
  identity with $\Gamma_3^{-1}$.
-/

@[expose] public section
open Bundle Function Manifold Module Set Submodule
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius Topology
attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace
noncomputable section
namespace Papers.arxiv_2509_16113

/-! ### 1. Block Metric Inverse and Kronecker Solving-Free Criterion -/
section BlockAndKronecker
private lemma posDef_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : M.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.isHermitian
private lemma matrix_inv_inv {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ}
    (hM : IsUnit M.det) : M⁻¹⁻¹ = M := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hM)
private lemma matrix_inv_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)
private lemma tr_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : (A⁻¹)ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hA.eq]
private lemma isUnit_gram_det {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (hM : Function.Injective M.mulVec) : IsUnit (Mᵀ * M).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp ((injective_mulVec_iff_isUnit_transpose_mul M).mp hM)
private lemma isUnit_orthGram_det {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin k) (Fin k) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (h1 : Function.Injective Xperp.mulVec) (h2 : Xᵀ * Xperp = 0) :
    IsUnit (Xperpᵀ * A⁻¹ * Xperp).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_transpose_inv_mul_orthComplement hA hAdet hJ2 hX h1 h2)
private lemma isSymm_orthGram {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) : (Xperpᵀ * (A⁻¹ * Xperp)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    tr_inv hA, Matrix.mul_assoc]
/-- General block metric inverse $\mathbf{M}_X^{-1} = E \Gamma E^\top$ with block matrix
$\Gamma = \begin{bmatrix} \Gamma_1 & \Gamma_2 \\ \Gamma_2^\top & \Gamma_3 \end{bmatrix}$ and
$E = [X \;\; A^{-1} X_\perp]$. -/
def blockMetricInv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (Γ₁ : Matrix (Fin k) (Fin k) ℝ)
    (Γ₂ : Matrix (Fin k) (Fin (n - k)) ℝ) (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  complementFrame A X Xperp * Matrix.fromBlocks Γ₁ Γ₂ Γ₂ᵀ Γ₃ * (complementFrame A X Xperp)ᵀ
theorem blockMetricInv_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (Γ₁ : Matrix (Fin k) (Fin k) ℝ)
    (Γ₂ : Matrix (Fin k) (Fin (n - k)) ℝ) (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    blockMetricInv A X Xperp Γ₁ Γ₂ Γ₃ = complementFrame A X Xperp *
      Matrix.fromBlocks Γ₁ Γ₂ Γ₂ᵀ Γ₃ * (complementFrame A X Xperp)ᵀ := rfl
theorem isSymm_blockMetricInv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ)
    {Γ₁ : Matrix (Fin k) (Fin k) ℝ} (Γ₂ : Matrix (Fin k) (Fin (n - k)) ℝ)
    {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₁ : Γ₁.IsSymm) (hΓ₃ : Γ₃.IsSymm) :
    (blockMetricInv A X Xperp Γ₁ Γ₂ Γ₃).IsSymm := by
  rw [Matrix.IsSymm, blockMetricInv_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.fromBlocks_transpose, hΓ₁.eq, hΓ₃.eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]
section
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
private lemma transpose_complementFrame_mul_self (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_orth : Xᵀ * Xperp = 0) :
    Xᵀ * A * complementFrame A X Xperp = Matrix.fromCols J 0 := by
  have h := congrArg Matrix.transpose (complementFrame_transpose_mul_self hA hAdet hX hXperp_orth)
  have hL : ((complementFrame A X Xperp)ᵀ * A * X)ᵀ = Xᵀ * A * complementFrame A X Xperp := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  exact hL.symm.trans (h.trans (by rw [Matrix.transpose_fromRows, hJ.eq, Matrix.transpose_zero]))
/-- Reduction of the Lyapunov coefficient: $X^\top A \mathbf{M}_X^{-1} A X = J \Gamma_1 J$. -/
theorem transpose_mul_blockMetricInv_mul_self (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_orth : Xᵀ * Xperp = 0) (Γ₁ : Matrix (Fin k) (Fin k) ℝ)
    (Γ₂ : Matrix (Fin k) (Fin (n - k)) ℝ) (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    Xᵀ * A * blockMetricInv A X Xperp Γ₁ Γ₂ Γ₃ * A * X = J * Γ₁ * J := by
  rw [show Xᵀ * A * blockMetricInv A X Xperp Γ₁ Γ₂ Γ₃ * A * X =
      (Xᵀ * A * complementFrame A X Xperp) * Matrix.fromBlocks Γ₁ Γ₂ Γ₂ᵀ Γ₃ *
      ((complementFrame A X Xperp)ᵀ * A * X) by simp only [blockMetricInv_def, Matrix.mul_assoc],
    transpose_complementFrame_mul_self hA hAdet hJ hX hXperp_orth,
    complementFrame_transpose_mul_self hA hAdet hX hXperp_orth, Matrix.fromCols_mul_fromBlocks,
    Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero, Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, add_zero]
/-- Lyapunov operator identity for `blockMetricInv`. -/
theorem lyapunovMap_blockCoeff_eq (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) (hXperp_orth : Xᵀ * Xperp = 0)
    (Γ₁ : Matrix (Fin k) (Fin k) ℝ) (Γ₂ : Matrix (Fin k) (Fin (n - k)) ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (U : Matrix (Fin k) (Fin k) ℝ) :
    Matrix.lyapunovMap (Xᵀ * A * blockMetricInv A X Xperp Γ₁ Γ₂ Γ₃ * A * X) U =
      Matrix.lyapunovMap (J * Γ₁ * J) U := by
  rw [transpose_mul_blockMetricInv_mul_self hA hAdet hJ hX hXperp_orth]
end
/-- **Kronecker solving-free equivalence**: `Mᵀ ⊕ₖ M = (2 * ρ) • I_{k²}` iff `M = ρ • I_k`. -/
theorem kroneckerSum_eq_two_smul_one_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (ρ : ℝ) :
    Matrix.kroneckerSum Mᵀ M = (2 * ρ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) ↔
      M = ρ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  constructor
  · intro h; ext i j
    by_cases hij : i = j
    · subst hij; have hii := congr_fun (congr_fun h (i, i)) (i, i)
      simp only [Matrix.kroneckerSum_apply, Matrix.transpose_apply, ↓reduceIte,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hii
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; linarith
    · have hji := congr_fun (congr_fun h (j, j)) (i, j)
      simp only [Matrix.kroneckerSum_apply, Matrix.transpose_apply, ↓reduceIte, Ne.symm hij,
        Matrix.smul_apply, Matrix.one_apply_ne (fun h0 ↦ hij (Prod.mk.inj h0).1.symm),
        smul_eq_mul, mul_zero, add_zero] at hji
      simp [hij, hji]
  · rintro rfl; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerSum_apply, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, Prod.mk.injEq, two_mul]
/-- Vectorized Kronecker-sum form of `Matrix.lyapunovMap (J * Γ₁ * J) U`. -/
theorem vec_lyapunovMap_blockCoeff {k : ℕ} (J Γ₁ U : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.lyapunovMap (J * Γ₁ * J) U).vec =
      Matrix.kroneckerSum (J * Γ₁ * J)ᵀ (J * Γ₁ * J) *ᵥ U.vec :=
  Matrix.vec_lyapunovMap (J * Γ₁ * J) U
/-- Solving-free criterion for the reduced Lyapunov coefficient `J * Γ₁ * J` when `J * J = 1`. -/
theorem kroneckerSum_blockCoeff_eq_two_smul_one_iff {k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ2 : J * J = 1) (Γ₁ : Matrix (Fin k) (Fin k) ℝ) (ρ : ℝ) :
    Matrix.kroneckerSum (J * Γ₁ * J)ᵀ (J * Γ₁ * J) =
        (2 * ρ) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) ↔
      Γ₁ = ρ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [kroneckerSum_eq_two_smul_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ2]⟩
  calc Γ₁ = (J * J) * Γ₁ * (J * J) := by rw [hJ2, Matrix.one_mul, Matrix.mul_one]
    _ = J * (J * Γ₁ * J) * J := by simp only [Matrix.mul_assoc]
    _ = ρ • 1 := by rw [h]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ2]
/-- Closed-form solution $U_{X, Y} = \rho^{-1} \mathrm{sym}(X^\top A Y)$ when
$\Gamma_1 = \rho I_k$ ($\rho \ne 0$). -/
theorem lyapunovMap_scalar_blockCoeff_eq_iff {n k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ2 : J * J = 1) {ρ : ℝ} (hρ : ρ ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) (U : Matrix (Fin k) (Fin k) ℝ) :
    (J * (ρ • (1 : Matrix (Fin k) (Fin k) ℝ)) * J) * U +
        U * (J * (ρ • (1 : Matrix (Fin k) (Fin k) ℝ)) * J) =
        (2 : ℝ) • Matrix.symPart (Xᵀ * A * Y) ↔ U = ρ⁻¹ • Matrix.symPart (Xᵀ * A * Y) := by
  rw [show J * (ρ • (1 : Matrix (Fin k) (Fin k) ℝ)) * J = ρ • 1 by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ2],
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← two_smul ℝ (ρ • U),
    smul_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul]; congr 1; field_simp⟩
  have h1 := congrArg ((2 * ρ)⁻¹ • ·) h
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hρ), one_smul, smul_smul] at h1
  rw [h1]; congr 1; field_simp
/-- Existence and uniqueness of $U_{X, Y} = \rho^{-1}\mathrm{sym}(X^\top A Y)$ for the scalar
block-diagonal Lyapunov equation. -/
theorem existsUnique_lyapunov_scalar_blockCoeff {n k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ2 : J * J = 1) {ρ : ℝ} (hρ : ρ ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) :
    ∃! U : Matrix (Fin k) (Fin k) ℝ,
      (J * (ρ • (1 : Matrix (Fin k) (Fin k) ℝ)) * J) * U +
        U * (J * (ρ • (1 : Matrix (Fin k) (Fin k) ℝ)) * J) =
        (2 : ℝ) • Matrix.symPart (Xᵀ * A * Y) :=
  ⟨ρ⁻¹ • Matrix.symPart (Xᵀ * A * Y),
    (lyapunovMap_scalar_blockCoeff_eq_iff hJ2 hρ A X Y _).mpr rfl,
    fun U hU ↦ (lyapunovMap_scalar_blockCoeff_eq_iff hJ2 hρ A X Y U).mp hU⟩

end BlockAndKronecker

/-! ### 2. Generalized Canonical Metric ($\mathbf{M}_X^{-1}$, $\mathbf{M}_X$, SPD, $g$) -/
section GenCanonMetricBase
/-- Generalized canonical inverse metric
$\mathbf{M}_X^{-1} = E \mathrm{diag}(\rho I_k, \Gamma_3) E^\top$. -/
def genCanonMetricInv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  complementFrame A X Xperp * Matrix.fromBlocks (ρ • 1) 0 0 Γ₃ * (complementFrame A X Xperp)ᵀ
theorem genCanonMetricInv_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : genCanonMetricInv A X Xperp ρ Γ₃ =
    complementFrame A X Xperp * Matrix.fromBlocks (ρ • 1) 0 0 Γ₃ * (complementFrame A X Xperp)ᵀ :=
  rfl
theorem genCanonMetricInv_eq_blockMetricInv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    genCanonMetricInv A X Xperp ρ Γ₃ = blockMetricInv A X Xperp (ρ • 1) 0 Γ₃ := by
  rw [genCanonMetricInv_def, blockMetricInv_def, Matrix.transpose_zero]
/-- Generalized canonical metric matrix
$\mathbf{M}_X = E_{\mathrm{inv}}^\top \mathrm{diag}(\rho^{-1} I_k, \Gamma_3^{-1}) E_{\mathrm{inv}}$.
-/
def genCanonMetric {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (complementFrameInv A J X Xperp)ᵀ * Matrix.fromBlocks (ρ⁻¹ • 1) 0 0 Γ₃⁻¹ *
    complementFrameInv A J X Xperp
theorem genCanonMetric_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : genCanonMetric A J X Xperp ρ Γ₃ =
    (complementFrameInv A J X Xperp)ᵀ * Matrix.fromBlocks (ρ⁻¹ • 1) 0 0 Γ₃⁻¹ *
      complementFrameInv A J X Xperp := rfl
/-- Generalized canonical inner product
$g_{\rho, X_\perp}(Z_1, Z_2) = \mathrm{tr}(Z_1^\top \mathbf{M}_X Z_2)$. -/
def genCanonInner {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  tractableInner (genCanonMetric A J X Xperp ρ Γ₃) Z₁ Z₂
theorem genCanonInner_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    genCanonInner A J X Xperp ρ Γ₃ Z₁ Z₂ =
      tractableInner (genCanonMetric A J X Xperp ρ Γ₃) Z₁ Z₂ := rfl
private lemma posDef_fromBlocks_diag {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    {B₁ : Matrix m₁ m₁ ℝ} {B₂ : Matrix m₂ m₂ ℝ} (h₁ : B₁.PosDef) (h₂ : B₂.PosDef) :
    (Matrix.fromBlocks B₁ 0 0 B₂).PosDef := by
  have := Fintype.ofFinite m₁; have := Fintype.ofFinite m₂; classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · have hs1 : B₁ᵀ = B₁ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h₁.1.eq
    have hs2 : B₂ᵀ = B₂ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h₂.1.eq
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hs1, hs2]
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.dotProduct_block]
    have hsplit : z ∘ Sum.inl ≠ 0 ∨ z ∘ Sum.inr ≠ 0 := by
      by_contra h0; push Not at h0
      exact hz (funext (by rintro (a | b); exacts [congr_fun h0.1 a, congr_fun h0.2 b]))
    rcases hsplit with hne | hne
    · exact add_pos_of_pos_of_nonneg (by simpa using h₁.dotProduct_mulVec_pos hne)
        (by simpa using h₂.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
    · exact add_pos_of_nonneg_of_pos
        (by simpa using h₁.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
        (by simpa using h₂.dotProduct_mulVec_pos hne)
section
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
/-- Expansion $\mathbf{M}_X^{-1} = \rho X X^\top + A^{-1} X_\perp \Gamma_3 X_\perp^\top A^{-1}$. -/
theorem genCanonMetricInv_eq (hA : A.IsSymm) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    genCanonMetricInv A X Xperp ρ Γ₃ = ρ • (X * Xᵀ) + A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹ := by
  rw [genCanonMetricInv_def, complementFrame_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_mul, tr_inv hA, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_one, Matrix.mul_assoc]
theorem isSymm_genCanonMetricInv (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.IsSymm) :
    (genCanonMetricInv A X Xperp ρ Γ₃).IsSymm :=
  (genCanonMetricInv_eq_blockMetricInv A X Xperp ρ Γ₃) ▸
    isSymm_blockMetricInv A X Xperp 0 (Matrix.isSymm_one.smul ρ) hΓ₃
/-- Expansion of $\mathbf{M}_X$: $\rho^{-1} A X X^\top A +
X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} \Gamma_3^{-1}
(X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top$. -/
theorem genCanonMetric_eq (hA : A.IsSymm) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    genCanonMetric A J X Xperp ρ Γ₃ = ρ⁻¹ • (A * X * Xᵀ * A) +
      Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Γ₃⁻¹ * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ := by
  rw [genCanonMetric_def, complementFrameInv_def, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromCols_mul_fromRows]
  rw [show (J * Xᵀ * A)ᵀ * (ρ⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) * (J * Xᵀ * A) =
      ρ⁻¹ • (A * X * Xᵀ * A) by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hJ.eq,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J J (Xᵀ * A), hJ2, Matrix.one_mul],
    show ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ)ᵀ * Γ₃⁻¹ * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ) =
      Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Γ₃⁻¹ * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [(isSymm_orthGram hA Xperp).inv.eq]]
theorem isSymm_genCanonMetric (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.IsSymm) :
    (genCanonMetric A J X Xperp ρ Γ₃).IsSymm := by
  simp only [Matrix.IsSymm, genCanonMetric_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_zero, hΓ₃.inv.eq, Matrix.mul_assoc]
/-- Right-inverse identity $\mathbf{M}_X \mathbf{M}_X^{-1} = I_n$. -/
theorem genCanonMetric_mul_genCanonMetricInv (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : ρ ≠ 0) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : IsUnit Γ₃.det) :
    genCanonMetric A J X Xperp ρ Γ₃ * genCanonMetricInv A X Xperp ρ Γ₃ = 1 := by
  have hk : k ≤ n := by simpa using IndefiniteStiefel.card_le_of_isIndefiniteStiefel hJ2 hX
  have hEEinv := complementFrame_mul_complementFrameInv hk hA hAdet hJ2 hX hXperp_inj hXperp_orth
  have hEinvE := complementFrameInv_mul_complementFrame hA hAdet hJ2 hX hXperp_inj hXperp_orth
  have hD : Matrix.fromBlocks (ρ⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) 0 0 Γ₃⁻¹ *
      Matrix.fromBlocks (ρ • 1) 0 0 Γ₃ = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [smul_smul, hρ, Matrix.nonsing_inv_mul _ hΓ₃]
  calc _ = (complementFrameInv A J X Xperp)ᵀ * (Matrix.fromBlocks (ρ⁻¹ • 1) 0 0 Γ₃⁻¹ *
        ((complementFrameInv A J X Xperp * complementFrame A X Xperp) *
        Matrix.fromBlocks (ρ • 1) 0 0 Γ₃)) * (complementFrame A X Xperp)ᵀ := by
        simp only [genCanonMetric_def, genCanonMetricInv_def, Matrix.mul_assoc]
    _ = 1 := by rw [hEinvE, Matrix.one_mul, hD, Matrix.mul_one, ← Matrix.transpose_mul, hEEinv,
        Matrix.transpose_one]
/-- Left-inverse identity $\mathbf{M}_X^{-1} \mathbf{M}_X = I_n$. -/
theorem genCanonMetricInv_mul_genCanonMetric (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : ρ ≠ 0) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : IsUnit Γ₃.det) :
    genCanonMetricInv A X Xperp ρ Γ₃ * genCanonMetric A J X Xperp ρ Γ₃ = 1 := by
  have h := genCanonMetric_mul_genCanonMetricInv hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h)
theorem inv_genCanonMetric (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : ρ ≠ 0) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : IsUnit Γ₃.det) :
    (genCanonMetric A J X Xperp ρ Γ₃)⁻¹ = genCanonMetricInv A X Xperp ρ Γ₃ :=
  Matrix.inv_eq_right_inv
    (genCanonMetric_mul_genCanonMetricInv hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
theorem inv_genCanonMetricInv (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : ρ ≠ 0) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : IsUnit Γ₃.det) :
    (genCanonMetricInv A X Xperp ρ Γ₃)⁻¹ = genCanonMetric A J X Xperp ρ Γ₃ :=
  Matrix.inv_eq_right_inv
    (genCanonMetricInv_mul_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
/-- Positive-definiteness of $\mathbf{M}_X^{-1}$ for $\rho > 0$ and $\Gamma_3 \in \mathrm{SPD}$. -/
theorem posDef_genCanonMetricInv (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef) :
    (genCanonMetricInv A X Xperp ρ Γ₃).PosDef := by
  have hk : k ≤ n := by simpa using IndefiniteStiefel.card_le_of_isIndefiniteStiefel hJ2 hX
  have hEEinv := complementFrame_mul_complementFrameInv hk hA hAdet hJ2 hX hXperp_inj hXperp_orth
  have hEt_inj : Function.Injective (complementFrame A X Xperp)ᵀ.mulVec := fun u v huv ↦ by
    have hL : (complementFrameInv A J X Xperp)ᵀ * (complementFrame A X Xperp)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
    simpa only [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] using
      congrArg (complementFrameInv A J X Xperp)ᵀ.mulVec huv
  simpa [genCanonMetricInv_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.mul_assoc] using
    (posDef_fromBlocks_diag (Matrix.PosDef.one.smul hρ) hΓ₃).conjTranspose_mul_mul_same hEt_inj
/-- Positive-definiteness of $\mathbf{M}_X$ for $\rho > 0$ and $\Gamma_3 \in \mathrm{SPD}$. -/
theorem posDef_genCanonMetric (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef) :
    (genCanonMetric A J X Xperp ρ Γ₃).PosDef := by
  rw [← inv_genCanonMetricInv hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ.ne'
    ((Matrix.isUnit_iff_isUnit_det Γ₃).mp hΓ₃.isUnit)]
  exact (posDef_genCanonMetricInv hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃).inv
theorem genCanonInner_symm (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.IsSymm)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    genCanonInner A J X Xperp ρ Γ₃ Z₁ Z₂ = genCanonInner A J X Xperp ρ Γ₃ Z₂ Z₁ :=
  tractableInner_symm (isSymm_genCanonMetric A J X Xperp ρ hΓ₃) Z₁ Z₂
/-- Explicit block formula: for $Z_i = X W_i + A^{-1} X_\perp K_i$,
$g_{\rho, X_\perp}(Z_1, Z_2) = \rho^{-1} \mathrm{tr}(W_1^\top W_2) +
\mathrm{tr}(K_1^\top \Gamma_3^{-1} K_2)$. -/
theorem genCanonInner_decompose (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    (ρ : ℝ) (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ)
    (W₁ W₂ : Matrix (Fin k) (Fin k) ℝ) (K₁ K₂ : Matrix (Fin (n - k)) (Fin k) ℝ) :
    genCanonInner A J X Xperp ρ Γ₃ (X * W₁ + A⁻¹ * Xperp * K₁)
        (X * W₂ + A⁻¹ * Xperp * K₂) = ρ⁻¹ * (W₁ᵀ * W₂).trace + (K₁ᵀ * Γ₃⁻¹ * K₂).trace := by
  have hEinvE := complementFrameInv_mul_complementFrame hA hAdet hJ2 hX hXperp_inj hXperp_orth
  have hZ (W : Matrix (Fin k) (Fin k) ℝ) (K : Matrix (Fin (n - k)) (Fin k) ℝ) :
      X * W + A⁻¹ * Xperp * K = complementFrame A X Xperp * Matrix.fromRows W K := by
    rw [complementFrame_def, Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]
  rw [genCanonInner_def, tractableInner_def, hZ W₁ K₁, hZ W₂ K₂, genCanonMetric_def]
  have hmat : (complementFrame A X Xperp * Matrix.fromRows W₁ K₁)ᵀ *
      ((complementFrameInv A J X Xperp)ᵀ * Matrix.fromBlocks (ρ⁻¹ • 1) 0 0 Γ₃⁻¹ *
      complementFrameInv A J X Xperp) * (complementFrame A X Xperp * Matrix.fromRows W₂ K₂) =
      ρ⁻¹ • (W₁ᵀ * W₂) + K₁ᵀ * Γ₃⁻¹ * K₂ := by
    calc _ = ((complementFrame A X Xperp * Matrix.fromRows W₁ K₁)ᵀ *
            (complementFrameInv A J X Xperp)ᵀ) * Matrix.fromBlocks (ρ⁻¹ • 1) 0 0 Γ₃⁻¹ *
            (complementFrameInv A J X Xperp *
            (complementFrame A X Xperp * Matrix.fromRows W₂ K₂)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.fromCols (W₁ᵀ * (ρ⁻¹ • 1)) (K₁ᵀ * Γ₃⁻¹) * Matrix.fromRows W₂ K₂ := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc _ (complementFrame A X Xperp)ᵀ,
              ← Matrix.transpose_mul (complementFrameInv A J X Xperp), hEinvE,
              Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc (complementFrameInv _ _ _ _),
              hEinvE, Matrix.one_mul, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks]
            simp only [Matrix.mul_zero, add_zero, zero_add]
      _ = ρ⁻¹ • (W₁ᵀ * W₂) + K₁ᵀ * Γ₃⁻¹ * K₂ := by
            rw [Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hmat, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
/-- Coordinate form of `genCanonInner` for arbitrary $Z_1, Z_2 \in \mathbb{R}^{n \times k}$. -/
theorem genCanonInner_eq_trace_add_trace (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    (ρ : ℝ) (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    genCanonInner A J X Xperp ρ Γ₃ Z₁ Z₂ =
      ρ⁻¹ * ((J * Xᵀ * A * Z₁)ᵀ * (J * Xᵀ * A * Z₂)).trace +
        (((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z₁)ᵀ * Γ₃⁻¹ *
          ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z₂)).trace := by
  conv_lhs => rw [decompose_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth Z₁,
    decompose_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth Z₂]
  exact genCanonInner_decompose hA hAdet hJ2 hX hXperp_inj hXperp_orth ρ Γ₃ _ _ _ _
end

end GenCanonMetricBase

/-! ### 3. Parameter Choices, $X_\perp$-Independence, Smooth Metrics, and Erratum -/
section MetricChoices
/-- Choice 1 metric matrix: $\mathbf{M}_X = \rho^{-1} A X X^\top A + (A (I_n - X J X^\top A))^2$. -/
def genCanonMetricChoice1 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • (A * X * Xᵀ * A) + (A * (1 - X * J * Xᵀ * A)) ^ 2
theorem genCanonMetricChoice1_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) :
    genCanonMetricChoice1 A J X ρ = ρ⁻¹ • (A * X * Xᵀ * A) + (A * (1 - X * J * Xᵀ * A)) ^ 2 := rfl
/-- Choice 2 metric matrix:
$\mathbf{M}_X = \rho^{-1} A X X^\top A + I_n - X (X^\top X)^{-1} X^\top$. -/
def genCanonMetricChoice2 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ρ⁻¹ • (A * X * Xᵀ * A) + (1 - X * (Xᵀ * X)⁻¹ * Xᵀ)
theorem genCanonMetricChoice2_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) :
    genCanonMetricChoice2 A X ρ = ρ⁻¹ • (A * X * Xᵀ * A) + (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) := rfl
section
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
theorem isSymm_genCanonMetricChoice1 (hA : A.IsSymm) (hJ : J.IsSymm)
    (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) : (genCanonMetricChoice1 A J X ρ).IsSymm := by
  have hP : (A * (1 - X * J * Xᵀ * A)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, hA.eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hJ.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, genCanonMetricChoice1_def, Matrix.transpose_add, Matrix.transpose_smul]
  congr 1
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  · rw [sq, Matrix.transpose_mul, hP.eq]
/-- Under Choice 1 ($\Gamma_3 = (X_\perp^\top X_\perp)^{-1}$), `genCanonMetric` equals
`genCanonMetricChoice1`. -/
theorem genCanonMetric_choice1_eq (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) (ρ : ℝ) :
    genCanonMetric A J X Xperp ρ (Xperpᵀ * Xperp)⁻¹ = genCanonMetricChoice1 A J X ρ := by
  have hP : A * (1 - X * J * Xᵀ * A) = Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ := by
    rw [sub_eq_of_eq_add' (one_eq_complement_proj_add hA hAdet hJ2 hX hXperp_inj hXperp_orth)]
    simp only [← Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
  rw [genCanonMetric_eq hA hJ hJ2, matrix_inv_inv (isUnit_gram_det Xperp hXperp_inj),
    genCanonMetricChoice1_def]; congr 1; rw [sq, hP]; simp only [Matrix.mul_assoc]
/-- Symmetric positive-definiteness of `genCanonMetricChoice1` for $\rho > 0$. -/
theorem posDef_genCanonMetricChoice1 (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) {ρ : ℝ} (hρ : 0 < ρ) :
    (genCanonMetricChoice1 A J X ρ).PosDef := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  rw [← genCanonMetric_choice1_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ]
  exact posDef_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ
    ((injective_mulVec_iff_posDef_transpose_mul Xperp).mp hXperp_inj).inv
/-- Resolution of the identity for orthogonal complements in the Euclidean inner product:
$X_\perp (X_\perp^\top X_\perp)^{-1} X_\perp^\top = I_n - X (X^\top X)^{-1} X^\top$. -/
theorem orthComplement_proj_eq_one_sub (hX_inj : Function.Injective X.mulVec)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ = 1 - X * (Xᵀ * X)⁻¹ * Xᵀ := by
  have hk : k ≤ n := by
    have hinj : Function.Injective X.mulVecLin := hX_inj
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hinj
  have hXpX : Xperpᵀ * X = 0 := by
    rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hXperp_orth, Matrix.transpose_zero]
  have hright := (Matrix.fromCols_mul_fromRows_eq_one_comm (complementSumEquiv hk).symm
    X Xperp ((Xᵀ * X)⁻¹ * Xᵀ) ((Xperpᵀ * Xperp)⁻¹ * Xperpᵀ)).mpr (by
      rw [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one,
        show (Xᵀ * X)⁻¹ * Xᵀ * X = 1 by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_gram_det X hX_inj)],
        show (Xᵀ * X)⁻¹ * Xᵀ * Xperp = 0 by rw [Matrix.mul_assoc, hXperp_orth, Matrix.mul_zero],
        show (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ * X = 0 by rw [Matrix.mul_assoc, hXpX, Matrix.mul_zero],
        show (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ * Xperp = 1 by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_gram_det Xperp hXperp_inj)]])
  rw [Matrix.fromCols_mul_fromRows] at hright; simp only [← Matrix.mul_assoc] at hright
  exact eq_sub_of_add_eq' hright
theorem isSymm_genCanonMetricChoice2 (hA : A.IsSymm) (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) :
    (genCanonMetricChoice2 A X ρ).IsSymm := by
  have hXtX : (Xᵀ * X).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [Matrix.IsSymm, genCanonMetricChoice2_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one]
  congr 1
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  · congr 1; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXtX.inv.eq,
      Matrix.mul_assoc]
private lemma choice2_gamma3_inv (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    let B := Xperpᵀ * A⁻¹ * Xperp
    (B⁻¹ * (Xperpᵀ * Xperp) * B⁻¹)⁻¹ = B * (Xperpᵀ * Xperp)⁻¹ * B := by
  have hB := isUnit_orthGram_det hA hAdet hJ2 hX hXperp_inj hXperp_orth
  refine Matrix.inv_eq_right_inv ?_
  calc _ = (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ *
          (Xperpᵀ * A⁻¹ * Xperp)) * (Xperpᵀ * Xperp)⁻¹ * (Xperpᵀ * A⁻¹ * Xperp) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hB, Matrix.mul_one, show (Xperpᵀ * A⁻¹ * Xperp)⁻¹ *
          (Xperpᵀ * Xperp) * (Xperpᵀ * Xperp)⁻¹ * (Xperpᵀ * A⁻¹ * Xperp) = (Xperpᵀ * A⁻¹ * Xperp)⁻¹
          * ((Xperpᵀ * Xperp) * (Xperpᵀ * Xperp)⁻¹) * (Xperpᵀ * A⁻¹ * Xperp) by
          simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv _ (isUnit_gram_det Xperp hXperp_inj),
          Matrix.mul_one, Matrix.nonsing_inv_mul _ hB]
/-- Repaired identity for Choice 2 using $\Gamma_3^{-1}$: when
$\Gamma_3 = (X_\perp^\top A^{-1} X_\perp)^{-1} (X_\perp^\top X_\perp)
(X_\perp^\top A^{-1} X_\perp)^{-1}$,
$X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} \Gamma_3^{-1}
(X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top =
X_\perp (X_\perp^\top X_\perp)^{-1} X_\perp^\top$. -/
theorem line419_repaired_inv (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hΓ₃ : Γ₃ = (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹) :
    Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Γ₃⁻¹ * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ =
      Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ := by
  have hB := isUnit_orthGram_det hA hAdet hJ2 hX hXperp_inj hXperp_orth
  rw [hΓ₃, choice2_gamma3_inv hA hAdet hJ2 hX hXperp_inj hXperp_orth]
  calc _ = Xperp * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * A⁻¹ * Xperp)) * (Xperpᵀ * Xperp)⁻¹ *
          ((Xperpᵀ * A⁻¹ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹) * Xperpᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ := by
        rw [Matrix.nonsing_inv_mul _ hB, Matrix.mul_nonsing_inv _ hB]; simp only [Matrix.mul_one]
/-- Under Choice 2 ($\Gamma_3 = (X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top X_\perp
(X_\perp^\top A^{-1} X_\perp)^{-1}$), `genCanonMetric` equals `genCanonMetricChoice2`. -/
theorem genCanonMetric_choice2_eq (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) (ρ : ℝ) :
    genCanonMetric A J X Xperp ρ
        ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹) =
      genCanonMetricChoice2 A X ρ := by
  rw [genCanonMetric_eq hA hJ hJ2, line419_repaired_inv hA hAdet hJ2 hX hXperp_inj hXperp_orth rfl,
    orthComplement_proj_eq_one_sub (hX.mulVec_injective_of_sq_eq_one hJ2) hXperp_inj hXperp_orth,
    genCanonMetricChoice2_def]
private lemma posDef_choice2_gamma3 (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹).PosDef := by
  have hBunit := isUnit_transpose_inv_mul_orthComplement hA hAdet hJ2 hX hXperp_inj hXperp_orth
  have hBs : (Xperpᵀ * A⁻¹ * Xperp).IsSymm := by
    rw [Matrix.mul_assoc]; exact isSymm_orthGram hA Xperp
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hBs.inv.eq] using
    ((injective_mulVec_iff_posDef_transpose_mul Xperp).mp hXperp_inj).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_nonsing_inv_iff).mpr hBunit))
/-- Positive-definiteness of `genCanonMetricChoice2` for $\rho > 0$ (independent of $X_\perp$). -/
theorem posDef_genCanonMetricChoice2 (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) {ρ : ℝ} (hρ : 0 < ρ) :
    (genCanonMetricChoice2 A X ρ).PosDef := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  rw [← genCanonMetric_choice2_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ]
  exact posDef_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ
    (posDef_choice2_gamma3 hA hAdet hJ2 hX hXperp_inj hXperp_orth)
/-- Explicit inverse of `genCanonMetricChoice1`. -/
theorem inv_genCanonMetricChoice1 (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) {ρ : ℝ} (hρ : 0 < ρ) :
    (genCanonMetricChoice1 A J X ρ)⁻¹ = ρ • (X * Xᵀ) + A⁻¹ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * A⁻¹ := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  have hXtX := ((injective_mulVec_iff_posDef_transpose_mul Xperp).mp hXperp_inj).inv
  rw [← genCanonMetric_choice1_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ,
    inv_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ.ne'
      ((Matrix.isUnit_iff_isUnit_det _).mp hXtX.isUnit), genCanonMetricInv_eq hA,
    show A⁻¹ * Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ * A⁻¹ =
        A⁻¹ * (Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ) * A⁻¹ by simp only [Matrix.mul_assoc],
    orthComplement_proj_eq_one_sub (hX.mulVec_injective_of_sq_eq_one hJ2) hXperp_inj hXperp_orth]
private lemma complement_proj_mul_transpose (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) :
    A⁻¹ * Xperp * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹) *
        Xperpᵀ * A⁻¹ = (1 - X * J * Xᵀ * A) * (1 - X * J * Xᵀ * A)ᵀ := by
  have hP : 1 - X * J * Xᵀ * A = A⁻¹ * Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ :=
    sub_eq_of_eq_add' (one_eq_complement_proj_add hA hAdet hJ2 hX hXperp_inj hXperp_orth)
  have hPt : (1 - X * J * Xᵀ * A)ᵀ = Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * A⁻¹ := by
    rw [hP]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, tr_inv hA,
      Matrix.mul_assoc]; rw [(isSymm_orthGram hA Xperp).inv.eq]
  rw [hPt, hP]; simp only [Matrix.mul_assoc]
/-- Explicit inverse of `genCanonMetricChoice2`. -/
theorem inv_genCanonMetricChoice2 (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) {ρ : ℝ} (hρ : 0 < ρ) :
    (genCanonMetricChoice2 A X ρ)⁻¹ =
      ρ • (X * Xᵀ) + (1 - X * J * Xᵀ * A) * (1 - X * J * Xᵀ * A)ᵀ := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  have hΓ₃ := posDef_choice2_gamma3 hA hAdet hJ2 hX hXperp_inj hXperp_orth
  rw [← genCanonMetric_choice2_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ,
    inv_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ.ne'
      ((Matrix.isUnit_iff_isUnit_det _).mp hΓ₃.isUnit),
    genCanonMetricInv_eq hA, complement_proj_mul_transpose hA hAdet hJ2 hX hXperp_inj hXperp_orth]
end

/-! #### Smoothness of Choice 1 and Choice 2 Metrics -/
private noncomputable def matrixEntryCLM (m p : Type*) [Fintype m] [Fintype p] (i : m) (j : p) :
    Matrix m p ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private noncomputable def matrixOfProdCLM (m p : Type*) [Fintype m] [Fintype p] :
    (m × p → ℝ) →L[ℝ] Matrix m p ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma contDiff_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m p : Type*} [Fintype m] [Fintype p] {F : E → Matrix m p ℝ}
    (hF : ∀ i j, ContDiff ℝ ∞ fun x ↦ F x i j) : ContDiff ℝ ∞ F :=
  (matrixOfProdCLM m p).contDiff.comp (contDiff_pi.mpr fun ij ↦ hF ij.1 ij.2)
private lemma contDiffAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m p : Type*} [Fintype m] [Fintype p] {F : E → Matrix m p ℝ} {x₀ : E}
    (hF : ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ F x i j) x₀) : ContDiffAt ℝ ∞ F x₀ :=
  (matrixOfProdCLM m p).contDiff.contDiffAt.comp x₀ (contDiffAt_pi.mpr fun ij ↦ hF ij.1 ij.2)
private lemma contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m p : Type*} [Fintype l] [Fintype m] [Fintype p] {F : E → Matrix l m ℝ}
    {G : E → Matrix m p ℝ} {x₀ : E} (hF : ContDiffAt ℝ ∞ F x₀) (hG : ContDiffAt ℝ ∞ G x₀) :
    ContDiffAt ℝ ∞ (fun x ↦ F x * G x) x₀ := by
  refine contDiffAt_matrix_of_entries fun i j ↦ ?_; simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ ↦ ((matrixEntryCLM l m i r).contDiff.contDiffAt.comp x₀ hF).mul
    ((matrixEntryCLM m p r j).contDiff.contDiffAt.comp x₀ hG)
private lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m p : Type*} [Fintype l] [Fintype m] [Fintype p] {F : E → Matrix l m ℝ}
    {G : E → Matrix m p ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun x ↦ F x * G x :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_matrix_mul hF.contDiffAt hG.contDiffAt
private lemma contDiff_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m p : Type*} [Fintype m] [Fintype p] {F : E → Matrix m p ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun x ↦ (F x)ᵀ :=
  contDiff_matrix_of_entries fun i j ↦ (matrixEntryCLM m p j i).contDiff.comp hF
private lemma real_ringInverse_eq_inv (r : ℝ) : Ring.inverse r = r⁻¹ := by
  by_cases hr : r = 0
  · subst hr; simp
  · let _ : Invertible r := invertibleOfNonzero hr; rw [Ring.inverse_invertible, invOf_eq_inv]
/-- Smoothness (`C^∞`) of the Choice 1 metric matrix field on $\mathbb{R}^{n \times k}$. -/
theorem contDiff_genCanonMetricChoice1 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (ρ : ℝ) :
    ContDiff ℝ ∞ fun X : Matrix (Fin n) (Fin k) ℝ ↦ genCanonMetricChoice1 A J X ρ := by
  have hX : ContDiff ℝ ∞ (id : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ) := contDiff_id
  have hXt := contDiff_matrix_transpose hX
  have h1 : ContDiff ℝ ∞ fun X : Matrix (Fin n) (Fin k) ℝ ↦ A * X * Xᵀ * A :=
    contDiff_matrix_mul (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const hX) hXt)
      contDiff_const
  have hP : ContDiff ℝ ∞ fun X : Matrix (Fin n) (Fin k) ℝ ↦ A * (1 - X * J * Xᵀ * A) :=
    contDiff_matrix_mul contDiff_const <| contDiff_const.sub <|
      contDiff_matrix_mul (contDiff_matrix_mul (contDiff_matrix_mul hX contDiff_const) hXt)
        contDiff_const
  simpa only [genCanonMetricChoice1, sq] using (h1.const_smul ρ⁻¹).add (contDiff_matrix_mul hP hP)
/-- Smoothness (`C^∞`) of the Choice 1 metric matrix field on `IndefiniteStiefelManifold A J`. -/
theorem contMDiff_genCanonMetricChoice1 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] (ρ : ℝ) :
    ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦ genCanonMetricChoice1 A J X.1 ρ :=
  (contDiff_genCanonMetricChoice1 A J ρ).contMDiff.comp
    (IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
      (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)).contMDiff
/-- Smooth (`C^∞`) Choice 1 generalized canonical Riemannian metric. -/
def genCanonRiemannianMetric1 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (ρ : ℝ) (hAdet : IsUnit A.det) (hρ : 0 < ρ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :=
  tractableRiemannianMetric A J (fun X ↦ genCanonMetricChoice1 A J X.1 ρ) le_rfl
    (contMDiff_genCanonMetricChoice1 A J ρ)
    fun X ↦ posDef_genCanonMetricChoice1 Fact.out hAdet Fact.out Fact.out X.2 hρ
/-- Smoothness (`C^∞`) of $Y \mapsto (Y^\top Y)^{-1}$ at any full-column-rank matrix $X$. -/
theorem contDiffAt_transpose_mul_self_inv {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX_inj : Function.Injective X.mulVec) :
    ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ (Yᵀ * Y)⁻¹) X := by
  have hGram : ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin k) ℝ ↦ Yᵀ * Y :=
    contDiff_matrix_mul (contDiff_matrix_transpose contDiff_id) contDiff_id
  have hDet : ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin k) ℝ ↦ (Yᵀ * Y).det :=
    ContDiff.matrix_det fun i j ↦ (matrixEntryCLM (Fin k) (Fin k) i j).contDiff.comp hGram
  have hDetInv := hDet.contDiffAt.inv (isUnit_gram_det X hX_inj).ne_zero
  have hAdj : ContDiff ℝ ∞ fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.adjugate := by
    refine contDiff_matrix_of_entries fun i j ↦ ?_; simp_rw [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; rw [show (fun M : Matrix (Fin k) (Fin k) ℝ ↦
          M.updateRow a (Pi.single i (1 : ℝ)) a b) =
          fun _ : Matrix (Fin k) (Fin k) ℝ ↦ (Pi.single i (1 : ℝ) : Fin k → ℝ) b from
          funext fun M ↦ by simp [Matrix.updateRow_self]]; exact contDiff_const
    · rw [show (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.updateRow j (Pi.single i (1 : ℝ)) a b) =
          fun M ↦ M a b from funext fun M ↦ by simp [Matrix.updateRow_ne ha]]
      exact (matrixEntryCLM (Fin k) (Fin k) a b).contDiff.comp contDiff_id
  rw [show (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ (Yᵀ * Y)⁻¹) =
      fun Y ↦ ((Yᵀ * Y).det)⁻¹ • (Yᵀ * Y).adjugate from
      funext fun Y ↦ by rw [Matrix.inv_def, real_ringInverse_eq_inv]]
  exact hDetInv.smul (hAdj.comp hGram).contDiffAt
/-- Smoothness (`C^∞`) of `genCanonMetricChoice2` at any full-column-rank matrix $X$. -/
theorem contDiffAt_genCanonMetricChoice2 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX_inj : Function.Injective X.mulVec) :
    ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ genCanonMetricChoice2 A Y ρ) X := by
  have hY : ContDiffAt ℝ ∞ (id : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ) X :=
    contDiffAt_id
  have hYt : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ Yᵀ) X :=
    (contDiff_matrix_transpose contDiff_id).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ A * Y * Yᵀ * A) X :=
    contDiffAt_matrix_mul (contDiffAt_matrix_mul (contDiffAt_matrix_mul contDiffAt_const hY) hYt)
      contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ Y * (Yᵀ * Y)⁻¹ * Yᵀ) X :=
    contDiffAt_matrix_mul (contDiffAt_matrix_mul hY (contDiffAt_transpose_mul_self_inv hX_inj)) hYt
  simpa only [genCanonMetricChoice2] using (h1.const_smul ρ⁻¹).add (contDiffAt_const.sub h2)
/-- Smoothness (`C^∞`) of the Choice 2 metric matrix field on `IndefiniteStiefelManifold A J`. -/
theorem contMDiff_genCanonMetricChoice2 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] (ρ : ℝ) :
    ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦ genCanonMetricChoice2 A X.1 ρ :=
  fun X ↦ (contDiffAt_genCanonMetricChoice2 A ρ
    (X.2.mulVec_injective_of_sq_eq_one Fact.out)).contMDiffAt.comp X
      ((IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
        (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)).contMDiff X)
/-- Smooth (`C^∞`) Choice 2 generalized canonical Riemannian metric. -/
def genCanonRiemannianMetric2 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (ρ : ℝ) (hAdet : IsUnit A.det) (hρ : 0 < ρ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) ∞
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X) :=
  tractableRiemannianMetric A J (fun X ↦ genCanonMetricChoice2 A X.1 ρ) le_rfl
    (contMDiff_genCanonMetricChoice2 A J ρ)
    fun X ↦ posDef_genCanonMetricChoice2 Fact.out hAdet Fact.out Fact.out X.2 hρ

/-! #### Source Erratum Counterexample: $\Gamma_3$ vs. $\Gamma_3^{-1}$ -/
/-- Counterexample on $\mathrm{iSt}_{\mathrm{diag}(1,2), 1}(1, 2)$ showing that
$X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} \Gamma_3 (X_\perp^\top A^{-1} X_\perp)^{-1}
X_\perp^\top \ne X_\perp (X_\perp^\top X_\perp)^{-1} X_\perp^\top$ when $\Gamma_3$ satisfies
$(X_\perp^\top A^{-1} X_\perp)^{-1} (X_\perp^\top X_\perp) (X_\perp^\top A^{-1} X_\perp)^{-1}
= \Gamma_3$: all standing assumptions hold, while the $(1, 1)$ entry is $16 \ne 1$. -/
theorem line419_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let J : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Xperp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let Γ₃ : Matrix (Fin 1) (Fin 1) ℝ :=
      (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹
    A.IsSymm ∧ A.PosDef ∧ IsUnit A.det ∧ J.IsSymm ∧ J * J = 1 ∧
      IndefiniteStiefel.IsIndefiniteStiefel A J X ∧
      Function.Injective Xperp.mulVec ∧ Xᵀ * Xperp = 0 ∧ Γ₃.PosDef ∧
      Xperp * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Γ₃ * (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ ≠
        Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ := by
  intro A J X Xperp Γ₃
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (2 : ℝ)⁻¹] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hBinv : (Xperpᵀ * A⁻¹ * Xperp)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show Xperpᵀ * A⁻¹ * Xperp = (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      rw [hAinv]; ext i j; fin_cases i; fin_cases j; simp [Xperp, Matrix.mul_apply]]
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
  have hC : Xperpᵀ * Xperp = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Xperp, Matrix.mul_apply]
  have hΓ₃eq : Γ₃ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [Γ₃]; rw [hBinv, hC, Matrix.mul_one]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]; norm_num
  refine ⟨Matrix.isSymm_diagonal _, Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    by dsimp only [A]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num,
    Matrix.isSymm_one, Matrix.mul_one 1, by
      rw [IndefiniteStiefel.isIndefiniteStiefel_iff]; ext i j; fin_cases i; fin_cases j
      simp [A, J, X, Matrix.mul_apply],
    fun u v huv ↦ by
      ext i; fin_cases i; simpa [Xperp, Matrix.mulVec, dotProduct] using congr_fun huv 1,
    by ext i j; fin_cases i; fin_cases j; simp [X, Xperp, Matrix.mul_apply],
    by rw [hΓ₃eq]; exact Matrix.PosDef.one.smul (by norm_num), ?_⟩
  intro hEq; have h11 := congr_fun (congr_fun hEq 1) 1
  rw [hBinv, hC, matrix_inv_one, hΓ₃eq] at h11; simp [Xperp, Matrix.mul_apply] at h11
  norm_num at h11

/-! #### Remarks: $X_\perp$-Independence and Reduction to the Standard Canonical Metric -/
section
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
/-- Choice 1 second term rewritten without $X_\perp$:
$K_1^\top ((X_\perp^\top X_\perp)^{-1})^{-1} K_2 =
(A (I_n - X J X^\top A) Z_1)^\top (A (I_n - X J X^\top A) Z_2)$. -/
theorem choice1_second_term_eq (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    let K₁ := (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z₁
    let K₂ := (Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z₂
    K₁ᵀ * ((Xperpᵀ * Xperp)⁻¹)⁻¹ * K₂ =
      (A * (1 - X * J * Xᵀ * A) * Z₁)ᵀ * (A * (1 - X * J * Xᵀ * A) * Z₂) := by
  intro K₁ K₂
  have hK (Z : Matrix (Fin n) (Fin k) ℝ) :
      Xperp * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z) = A * (1 - X * J * Xᵀ * A) * Z := by
    have hcomp : A⁻¹ * Xperp * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z) =
        (1 - X * J * Xᵀ * A) * Z := by
      rw [Matrix.sub_mul, Matrix.one_mul]; simpa only [Matrix.mul_assoc] using
        (eq_sub_of_add_eq' (decompose_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth Z).symm)
    calc _ = (A * A⁻¹) * Xperp * ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * Xperpᵀ * Z) := by
            rw [Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
      _ = A * (1 - X * J * Xᵀ * A) * Z := by simp only [Matrix.mul_assoc] at hcomp ⊢; rw [← hcomp]
  rw [matrix_inv_inv (isUnit_gram_det Xperp hXperp_inj),
    show K₁ᵀ * (Xperpᵀ * Xperp) * K₂ = (Xperp * K₁)ᵀ * (Xperp * K₂) by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc], hK Z₁, hK Z₂]
/-- $X_\perp$-independence of the Choice 1 second term across any two complements. -/
theorem choice1_second_term_indep {Xperp₁ Xperp₂ : Matrix (Fin n) (Fin (n - k)) ℝ} (hA : A.IsSymm)
    (hAdet : IsUnit A.det) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (h₁_inj : Function.Injective Xperp₁.mulVec) (h₁_orth : Xᵀ * Xperp₁ = 0)
    (h₂_inj : Function.Injective Xperp₂.mulVec) (h₂_orth : Xᵀ * Xperp₂ = 0)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    ((Xperp₁ᵀ * A⁻¹ * Xperp₁)⁻¹ * Xperp₁ᵀ * Z₁)ᵀ * ((Xperp₁ᵀ * Xperp₁)⁻¹)⁻¹ *
        ((Xperp₁ᵀ * A⁻¹ * Xperp₁)⁻¹ * Xperp₁ᵀ * Z₂) =
      ((Xperp₂ᵀ * A⁻¹ * Xperp₂)⁻¹ * Xperp₂ᵀ * Z₁)ᵀ * ((Xperp₂ᵀ * Xperp₂)⁻¹)⁻¹ *
        ((Xperp₂ᵀ * A⁻¹ * Xperp₂)⁻¹ * Xperp₂ᵀ * Z₂) :=
  (choice1_second_term_eq hA hAdet hJ2 hX h₁_inj h₁_orth Z₁ Z₂).trans
    (choice1_second_term_eq hA hAdet hJ2 hX h₂_inj h₂_orth Z₁ Z₂).symm
/-- Choice 2 second term rewritten without $X_\perp$:
$K_1^\top \Gamma_3^{-1} K_2 = Z_1^\top (I_n - X (X^\top X)^{-1} X^\top) Z_2$. -/
theorem choice2_second_term_eq (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    let B := Xperpᵀ * A⁻¹ * Xperp; let Γ₃ := B⁻¹ * (Xperpᵀ * Xperp) * B⁻¹
    let K₁ := B⁻¹ * Xperpᵀ * Z₁; let K₂ := B⁻¹ * Xperpᵀ * Z₂
    K₁ᵀ * Γ₃⁻¹ * K₂ = Z₁ᵀ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * Z₂ := by
  intro B Γ₃ K₁ K₂
  have hB := isUnit_orthGram_det hA hAdet hJ2 hX hXperp_inj hXperp_orth
  have hK₁t : K₁ᵀ = Z₁ᵀ * Xperp * B⁻¹ := by
    simp only [K₁, B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [(isSymm_orthGram hA Xperp).inv.eq]
  calc K₁ᵀ * Γ₃⁻¹ * K₂
      = Z₁ᵀ * Xperp * B⁻¹ * (B * (Xperpᵀ * Xperp)⁻¹ * B) * (B⁻¹ * Xperpᵀ * Z₂) := by
          rw [hK₁t, choice2_gamma3_inv hA hAdet hJ2 hX hXperp_inj hXperp_orth]
    _ = Z₁ᵀ * Xperp * (B⁻¹ * B) * (Xperpᵀ * Xperp)⁻¹ * (B * B⁻¹) * Xperpᵀ * Z₂ := by
          simp only [Matrix.mul_assoc]
    _ = Z₁ᵀ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * Z₂ := by
          rw [Matrix.nonsing_inv_mul _ hB, Matrix.mul_nonsing_inv _ hB]; simp only [Matrix.mul_one]
          rw [show Z₁ᵀ * Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ * Z₂ =
              Z₁ᵀ * (Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ) * Z₂ by simp only [Matrix.mul_assoc],
            orthComplement_proj_eq_one_sub (hX.mulVec_injective_of_sq_eq_one hJ2)
              hXperp_inj hXperp_orth]
/-- $X_\perp$-independence of the Choice 2 second term across any two complements. -/
theorem choice2_second_term_indep {Xperp₁ Xperp₂ : Matrix (Fin n) (Fin (n - k)) ℝ} (hA : A.IsSymm)
    (hAdet : IsUnit A.det) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (h₁_inj : Function.Injective Xperp₁.mulVec) (h₁_orth : Xᵀ * Xperp₁ = 0)
    (h₂_inj : Function.Injective Xperp₂.mulVec) (h₂_orth : Xᵀ * Xperp₂ = 0)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    let B₁ := Xperp₁ᵀ * A⁻¹ * Xperp₁; let Γ₃₁ := B₁⁻¹ * (Xperp₁ᵀ * Xperp₁) * B₁⁻¹
    let B₂ := Xperp₂ᵀ * A⁻¹ * Xperp₂; let Γ₃₂ := B₂⁻¹ * (Xperp₂ᵀ * Xperp₂) * B₂⁻¹
    (B₁⁻¹ * Xperp₁ᵀ * Z₁)ᵀ * Γ₃₁⁻¹ * (B₁⁻¹ * Xperp₁ᵀ * Z₂) =
      (B₂⁻¹ * Xperp₂ᵀ * Z₁)ᵀ * Γ₃₂⁻¹ * (B₂⁻¹ * Xperp₂ᵀ * Z₂) :=
  (choice2_second_term_eq hA hAdet hJ2 hX h₁_inj h₁_orth Z₁ Z₂).trans
    (choice2_second_term_eq hA hAdet hJ2 hX h₂_inj h₂_orth Z₁ Z₂).symm
theorem genCanonInner_choice1_eq_tractableInner (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) (ρ : ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    genCanonInner A J X Xperp ρ (Xperpᵀ * Xperp)⁻¹ Z₁ Z₂ =
      tractableInner (genCanonMetricChoice1 A J X ρ) Z₁ Z₂ := by
  rw [genCanonInner_def, genCanonMetric_choice1_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ]
theorem genCanonInner_choice2_eq_tractableInner (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0) (ρ : ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin k) ℝ) :
    genCanonInner A J X Xperp ρ
        ((Xperpᵀ * A⁻¹ * Xperp)⁻¹ * (Xperpᵀ * Xperp) * (Xperpᵀ * A⁻¹ * Xperp)⁻¹) Z₁ Z₂ =
      tractableInner (genCanonMetricChoice2 A X ρ) Z₁ Z₂ := by
  rw [genCanonInner_def, genCanonMetric_choice2_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ]
end
/-- Reduction of `genCanonMetricChoice1` at $A = I_n, J = I_k, \rho = 2$ to
$I_n - \frac{1}{2} X X^\top$. -/
theorem genCanonMetricChoice1_one_one_two {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X) :
    genCanonMetricChoice1 (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) X 2 =
      1 - (2 : ℝ)⁻¹ • (X * Xᵀ) := by
  have hXtX : Xᵀ * X = 1 := by
    simpa only [IndefiniteStiefel.isIndefiniteStiefel_iff, Matrix.mul_one] using hX
  have hP2 : (1 - X * Xᵀ) ^ 2 = 1 - X * Xᵀ := by
    rw [sq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      show X * Xᵀ * (X * Xᵀ) = X * (Xᵀ * X) * Xᵀ by simp only [Matrix.mul_assoc],
      hXtX, Matrix.mul_one]; abel
  rw [genCanonMetricChoice1_def]; simp only [Matrix.one_mul, Matrix.mul_one, hP2]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- Reduction of `genCanonMetricChoice2` at $A = I_n, J = I_k, \rho = 2$ to
$I_n - \frac{1}{2} X X^\top$. -/
theorem genCanonMetricChoice2_one_one_two {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X) :
    genCanonMetricChoice2 (1 : Matrix (Fin n) (Fin n) ℝ) X 2 = 1 - (2 : ℝ)⁻¹ • (X * Xᵀ) := by
  have hXtX : Xᵀ * X = 1 := by
    simpa only [IndefiniteStiefel.isIndefiniteStiefel_iff, Matrix.mul_one] using hX
  rw [genCanonMetricChoice2_def, Matrix.one_mul, Matrix.mul_one, hXtX, matrix_inv_one,
    Matrix.mul_one]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

end MetricChoices

/-! ### 4. Normal Space, Orthogonal Projections, and Riemannian Gradient -/
section GeometryAndGradient
/-- The generalized canonical normal space $\{X U \mid J U \in \mathrm{Sym}(k)\}$ at $X$,
independent of $X_\perp$, $\rho$, and $\Gamma_3$. -/
def genCanonNormalSubmodule {n k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : Submodule ℝ (Matrix (Fin n) (Fin k) ℝ) where
  carrier := {N | ∃ U : Matrix (Fin k) (Fin k) ℝ, (J * U).IsSymm ∧ N = X * U}
  zero_mem' := ⟨0, by simp [Matrix.isSymm_zero], (Matrix.mul_zero X).symm⟩
  add_mem' := by rintro _ _ ⟨U₁, h₁, rfl⟩ ⟨U₂, h₂, rfl⟩; exact ⟨U₁ + U₂,
    by rw [Matrix.mul_add]; exact h₁.add h₂, (Matrix.mul_add X U₁ U₂).symm⟩
  smul_mem' := by rintro c _ ⟨U, hU, rfl⟩; exact ⟨c • U,
    by rw [Matrix.mul_smul]; exact hU.smul c, (Matrix.mul_smul X c U).symm⟩
theorem mem_genCanonNormalSubmodule_def {n k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (X N : Matrix (Fin n) (Fin k) ℝ) : N ∈ genCanonNormalSubmodule J X ↔
    ∃ U : Matrix (Fin k) (Fin k) ℝ, (J * U).IsSymm ∧ N = X * U := Iff.rfl
@[simp, grind =] theorem mem_genCanonNormalSubmodule_iff {n k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (X N : Matrix (Fin n) (Fin k) ℝ) : N ∈ genCanonNormalSubmodule J X ↔
    ∃ U : Matrix (Fin k) (Fin k) ℝ, (J * U).IsSymm ∧ N = X * U := Iff.rfl
/-- Orthogonal tangent projection: $\mathscr{P}_X(Y) = Y - X J \mathrm{sym}(X^\top A Y)$. -/
def genCanonTangentProj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ := Y - X * J * Matrix.symPart (Xᵀ * A * Y)
theorem genCanonTangentProj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj A J X Y = Y - X * J * Matrix.symPart (Xᵀ * A * Y) := rfl
theorem genCanonTangentProj_eq_indefiniteStiefel_tangentProj {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj A J X Y = IndefiniteStiefel.tangentProj A J X Y := rfl
/-- Orthogonal normal projection: $\mathscr{P}_X^\perp(Y) = X J \mathrm{sym}(X^\top A Y)$. -/
def genCanonNormalProj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ := X * J * Matrix.symPart (Xᵀ * A * Y)
theorem genCanonNormalProj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonNormalProj A J X Y = X * J * Matrix.symPart (Xᵀ * A * Y) := rfl
@[simp] theorem genCanonTangentProj_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj A J X 0 = 0 := by simp [genCanonTangentProj_def]
@[simp] theorem genCanonNormalProj_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    genCanonNormalProj A J X 0 = 0 := by simp [genCanonNormalProj_def]
theorem genCanonTangentProj_add_genCanonNormalProj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj A J X Y + genCanonNormalProj A J X Y = Y := by
  rw [genCanonTangentProj_def, genCanonNormalProj_def, sub_add_cancel]
/-- Alternative expanded form:
$\mathscr{P}_X(Y) = X J \mathrm{skew}(X^\top A Y) + (I_n - X J X^\top A) Y$. -/
theorem genCanonTangentProj_eq_skewPart_add {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj A J X Y =
      X * J * Matrix.skewPart (Xᵀ * A * Y) + (1 - X * J * Xᵀ * A) * Y := by
  rw [genCanonTangentProj_def, Matrix.sub_mul, Matrix.one_mul, show X * J * Xᵀ * A * Y =
    X * J * Matrix.symPart (Xᵀ * A * Y) + X * J * Matrix.skewPart (Xᵀ * A * Y) by
      rw [← Matrix.mul_add, Matrix.symPart_add_skewPart]; simp only [Matrix.mul_assoc]]; abel
/-- General closed-form Riemannian gradient under the generalized canonical metric:
$\mathrm{grad}_{gc}f(X) = \rho X J \mathrm{skew}(J X^\top \nabla \bar{f}(X)) +
A^{-1} X_\perp \Gamma_3 X_\perp^\top A^{-1} \nabla \bar{f}(X)$. -/
def genCanonGrad {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  ρ • (X * J * Matrix.skewPart (J * Xᵀ * gradient fbar X)) +
    A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹ * gradient fbar X
theorem genCanonGrad_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Xperp : Matrix (Fin n) (Fin (n - k)) ℝ) (ρ : ℝ)
    (Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    genCanonGrad A J X Xperp ρ Γ₃ fbar = ρ • (X * J * Matrix.skewPart (J * Xᵀ * gradient fbar X)) +
      A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹ * gradient fbar X := rfl
/-- Practical closed-form Riemannian gradient for Choice 1:
$\rho X J \mathrm{skew}(J X^\top \nabla \bar{f}(X)) +
A^{-1}(I_n - X(X^\top X)^{-1} X^\top) A^{-1} \nabla \bar{f}(X)$. -/
def genCanonGradChoice1 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  ρ • (X * J * Matrix.skewPart (J * Xᵀ * gradient fbar X)) +
    A⁻¹ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * A⁻¹ * gradient fbar X
theorem genCanonGradChoice1_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ)
    (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) : genCanonGradChoice1 A J X ρ fbar =
    ρ • (X * J * Matrix.skewPart (J * Xᵀ * gradient fbar X)) +
      A⁻¹ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * A⁻¹ * gradient fbar X := rfl
/-- Practical closed-form Riemannian gradient for Choice 2 (avoids inverting $A$):
$\rho X J \mathrm{skew}(J X^\top \nabla \bar{f}(X)) +
(I_n - X J X^\top A)(I_n - X J X^\top A)^\top \nabla \bar{f}(X)$. -/
def genCanonGradChoice2 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  ρ • (X * J * Matrix.skewPart (J * Xᵀ * gradient fbar X)) +
    (1 - X * J * Xᵀ * A) * (1 - X * J * Xᵀ * A)ᵀ * gradient fbar X
theorem genCanonGradChoice2_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) (ρ : ℝ)
    (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) : genCanonGradChoice2 A J X ρ fbar =
    ρ • (X * J * Matrix.skewPart (J * Xᵀ * gradient fbar X)) +
      (1 - X * J * Xᵀ * A) * (1 - X * J * Xᵀ * A)ᵀ * gradient fbar X := rfl
section
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  {X : Matrix (Fin n) (Fin k) ℝ} {Xperp : Matrix (Fin n) (Fin (n - k)) ℝ}
private lemma tractableNormalSubmodule_genCanonMetric_aux {M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hM_pos : M.PosDef) (hMinv : M⁻¹ = genCanonMetricInv A X Xperp ρ Γ₃) :
    tractableNormalSubmodule A M X = genCanonNormalSubmodule J X := by
  have hXpX : Xperpᵀ * X = 0 := by
    rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hXperp_orth, Matrix.transpose_zero]
  have hMinvAX : M⁻¹ * A * X = X * (ρ • J) := by
    rw [hMinv, genCanonMetricInv_eq hA, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, show (X * Xᵀ) * A * X = X * J by
        rw [Matrix.mul_assoc X Xᵀ A, Matrix.mul_assoc X (Xᵀ * A) X,
          (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX],
      show (A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹) * A * X = 0 by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A⁻¹ A X,
          Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul, hXpX, Matrix.mul_zero,
          Matrix.mul_zero, Matrix.mul_zero],
      add_zero, ← Matrix.mul_smul]
  ext N; rw [mem_tractableNormalSubmodule_iff_exists_symm hA hAdet hJ2 hX hM_pos,
    mem_genCanonNormalSubmodule_iff]
  refine ⟨fun ⟨V, hV, hN⟩ ↦ ⟨ρ • (J * V), ?_, ?_⟩, fun ⟨U, hJU, hN⟩ ↦ ⟨ρ⁻¹ • (J * U), ?_, ?_⟩⟩
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hJ2, Matrix.one_mul]; exact hV.smul ρ
  · simpa only [hMinvAX, Matrix.mul_assoc, Matrix.smul_mul] using hN
  · exact hJU.smul ρ⁻¹
  · rw [hN, hMinvAX]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc J J U, hJ2,
        Matrix.one_mul]
/-- Normal space characterization for `genCanonMetric`:
$T_X \mathrm{iSt}_{A, J}(k, n)_\rho^\perp = \{X U \mid J U \in \mathrm{Sym}(k)\}$. -/
theorem tractableNormalSubmodule_genCanonMetric_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef) :
    tractableNormalSubmodule A (genCanonMetric A J X Xperp ρ Γ₃) X = genCanonNormalSubmodule J X :=
  tractableNormalSubmodule_genCanonMetric_aux hA hAdet hJ2 hX hXperp_orth hρ
    (posDef_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
    (inv_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ.ne'
      ((Matrix.isUnit_iff_isUnit_det Γ₃).mp hΓ₃.isUnit))
theorem mem_genCanonNormalSubmodule_tractable_iff (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef)
    (N : Matrix (Fin n) (Fin k) ℝ) :
    N ∈ tractableNormalSubmodule A (genCanonMetric A J X Xperp ρ Γ₃) X ↔
      ∃ U : Matrix (Fin k) (Fin k) ℝ, (J * U).IsSymm ∧ N = X * U := by
  rw [tractableNormalSubmodule_genCanonMetric_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃,
    mem_genCanonNormalSubmodule_iff]
/-- Choice 1 normal space equals `genCanonNormalSubmodule J X`, independent of $X_\perp, \rho$. -/
theorem normalSubmodule_genCanonMetricChoice1_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) :
    tractableNormalSubmodule A (genCanonMetricChoice1 A J X ρ) X = genCanonNormalSubmodule J X := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  rw [← genCanonMetric_choice1_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ]
  exact tractableNormalSubmodule_genCanonMetric_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ
    ((injective_mulVec_iff_posDef_transpose_mul Xperp).mp hXperp_inj).inv
/-- Choice 2 normal space equals `genCanonNormalSubmodule J X`, independent of $X_\perp, \rho$. -/
theorem normalSubmodule_genCanonMetricChoice2_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) :
    tractableNormalSubmodule A (genCanonMetricChoice2 A X ρ) X = genCanonNormalSubmodule J X := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  rw [← genCanonMetric_choice2_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ]
  exact tractableNormalSubmodule_genCanonMetric_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ
    (posDef_choice2_gamma3 hA hAdet hJ2 hX hXperp_inj hXperp_orth)
theorem isCompl_tangentSpaceSubmodule_genCanonNormalSubmodule (hA : A.IsSymm)
    (hAdet : IsUnit A.det) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) :
    IsCompl (IndefiniteStiefel.tangentSpaceSubmodule A X) (genCanonNormalSubmodule J X) := by
  rw [← normalSubmodule_genCanonMetricChoice1_eq hA hAdet hJ hJ2 hX zero_lt_one]
  exact isCompl_tangentSpaceSubmodule_tractableNormalSubmodule hA hAdet hJ2 hX
    (posDef_genCanonMetricChoice1 hA hAdet hJ hJ2 hX zero_lt_one)
theorem genCanonTangentProj_mem_tangentSpaceSubmodule (hA : A.IsSymm) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj A J X Y ∈ IndefiniteStiefel.tangentSpaceSubmodule A X :=
  IndefiniteStiefel.tangentProj_mem_tangentSpaceSubmodule hA hJ hJ2 hX Y
theorem genCanonNormalProj_mem_genCanonNormalSubmodule (hJ2 : J * J = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonNormalProj A J X Y ∈ genCanonNormalSubmodule J X := by
  refine ⟨J * Matrix.symPart (Xᵀ * A * Y), ?_, by rw [genCanonNormalProj_def, Matrix.mul_assoc]⟩
  rw [← Matrix.mul_assoc, hJ2, Matrix.one_mul]; exact Matrix.isSymm_symPart _
private lemma tractableProj_eq_genCanonProj_of_normal {M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm) (hJ2 : J * J = 1)
    (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X) (hM : M.PosDef)
    (hNorm : tractableNormalSubmodule A M X = genCanonNormalSubmodule J X)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A M X Y = genCanonTangentProj A J X Y ∧
      tractableNormalProj A M X Y = genCanonNormalProj A J X Y := by
  have h := eq_tractableTangentProj_and_tractableNormalProj_of_add_eq hA hAdet hJ2 hX hM
    (genCanonTangentProj_mem_tangentSpaceSubmodule hA hJ hJ2 hX Y)
    (hNorm ▸ genCanonNormalProj_mem_genCanonNormalSubmodule hJ2 A X Y)
    (genCanonTangentProj_add_genCanonNormalProj A J X Y)
  exact ⟨h.1.symm, h.2.symm⟩
/-- `tractableTangentProj` for `genCanonMetric` coincides with `genCanonTangentProj`. -/
theorem tractableTangentProj_genCanonMetric_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A (genCanonMetric A J X Xperp ρ Γ₃) X Y = genCanonTangentProj A J X Y :=
  (tractableProj_eq_genCanonProj_of_normal hA hAdet hJ hJ2 hX
    (posDef_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
    (tractableNormalSubmodule_genCanonMetric_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
    Y).1
/-- `tractableNormalProj` for `genCanonMetric` coincides with `genCanonNormalProj`. -/
theorem tractableNormalProj_genCanonMetric_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableNormalProj A (genCanonMetric A J X Xperp ρ Γ₃) X Y = genCanonNormalProj A J X Y :=
  (tractableProj_eq_genCanonProj_of_normal hA hAdet hJ hJ2 hX
    (posDef_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
    (tractableNormalSubmodule_genCanonMetric_eq hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃)
    Y).2
/-- `tractableTangentProj` for `genCanonMetricChoice1` coincides with `genCanonTangentProj`. -/
theorem tractableTangentProj_genCanonMetricChoice1_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A (genCanonMetricChoice1 A J X ρ) X Y = genCanonTangentProj A J X Y :=
  (tractableProj_eq_genCanonProj_of_normal hA hAdet hJ hJ2 hX
    (posDef_genCanonMetricChoice1 hA hAdet hJ hJ2 hX hρ)
    (normalSubmodule_genCanonMetricChoice1_eq hA hAdet hJ hJ2 hX hρ) Y).1
/-- `tractableNormalProj` for `genCanonMetricChoice1` coincides with `genCanonNormalProj`. -/
theorem tractableNormalProj_genCanonMetricChoice1_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableNormalProj A (genCanonMetricChoice1 A J X ρ) X Y = genCanonNormalProj A J X Y :=
  (tractableProj_eq_genCanonProj_of_normal hA hAdet hJ hJ2 hX
    (posDef_genCanonMetricChoice1 hA hAdet hJ hJ2 hX hρ)
    (normalSubmodule_genCanonMetricChoice1_eq hA hAdet hJ hJ2 hX hρ) Y).2
/-- `tractableTangentProj` for `genCanonMetricChoice2` coincides with `genCanonTangentProj`. -/
theorem tractableTangentProj_genCanonMetricChoice2_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A (genCanonMetricChoice2 A X ρ) X Y = genCanonTangentProj A J X Y :=
  (tractableProj_eq_genCanonProj_of_normal hA hAdet hJ hJ2 hX
    (posDef_genCanonMetricChoice2 hA hAdet hJ hJ2 hX hρ)
    (normalSubmodule_genCanonMetricChoice2_eq hA hAdet hJ hJ2 hX hρ) Y).1
/-- `tractableNormalProj` for `genCanonMetricChoice2` coincides with `genCanonNormalProj`. -/
theorem tractableNormalProj_genCanonMetricChoice2_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableNormalProj A (genCanonMetricChoice2 A X ρ) X Y = genCanonNormalProj A J X Y :=
  (tractableProj_eq_genCanonProj_of_normal hA hAdet hJ hJ2 hX
    (posDef_genCanonMetricChoice2 hA hAdet hJ hJ2 hX hρ)
    (normalSubmodule_genCanonMetricChoice2_eq hA hAdet hJ hJ2 hX hρ) Y).2
/-- `tractableGrad` under `genCanonMetric` equals `genCanonGrad`. -/
theorem tractableGrad_genCanonMetric_eq (hA : A.IsSymm) (hAdet : IsUnit A.det) (hJ : J.IsSymm)
    (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    (hXperp_inj : Function.Injective Xperp.mulVec) (hXperp_orth : Xᵀ * Xperp = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {Γ₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hΓ₃ : Γ₃.PosDef)
    (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    tractableGrad A (genCanonMetric A J X Xperp ρ Γ₃) X fbar =
      genCanonGrad A J X Xperp ρ Γ₃ fbar := by
  have hMinv := inv_genCanonMetric hA hAdet hJ2 hX hXperp_inj hXperp_orth hρ.ne'
    ((Matrix.isUnit_iff_isUnit_det Γ₃).mp hΓ₃.isUnit)
  set G := gradient fbar X
  change tractableTangentProj A (genCanonMetric A J X Xperp ρ Γ₃) X
    ((genCanonMetric A J X Xperp ρ Γ₃)⁻¹ * G) = _
  rw [tractableTangentProj_genCanonMetric_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth hρ hΓ₃,
    genCanonTangentProj_eq_skewPart_add, hMinv, genCanonMetricInv_eq hA]
  have hvan : Xᵀ * A * (A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹ * G) = 0 := by
    calc _ = (Xᵀ * (A * A⁻¹) * Xperp) * Γ₃ * Xperpᵀ * A⁻¹ * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one, hXperp_orth]; simp
  rw [show Xᵀ * A * ((ρ • (X * Xᵀ) + A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹) * G) = ρ • (J * Xᵀ * G) by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hvan, add_zero,
        show Xᵀ * A * (X * Xᵀ * G) = (Xᵀ * A * X) * Xᵀ * G by simp only [Matrix.mul_assoc],
        (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX],
    show (1 - X * J * Xᵀ * A) * ((ρ • (X * Xᵀ) + A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹) * G) =
      A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹ * G by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, show
        (1 - X * J * Xᵀ * A) * (X * Xᵀ * G) = 0 by rw [Matrix.sub_mul, Matrix.one_mul,
          show X * J * Xᵀ * A * (X * Xᵀ * G) = X * (J * (Xᵀ * A * X)) * Xᵀ * G by
            simp only [Matrix.mul_assoc], (IndefiniteStiefel.isIndefiniteStiefel_iff A J X).mp hX,
          hJ2, Matrix.mul_one, sub_self], smul_zero, zero_add, Matrix.sub_mul, Matrix.one_mul,
        show X * J * Xᵀ * A * (A⁻¹ * Xperp * Γ₃ * Xperpᵀ * A⁻¹ * G) =
          X * J * (Xᵀ * (A * A⁻¹) * Xperp) * Γ₃ * Xperpᵀ * A⁻¹ * G by simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one, hXperp_orth]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero],
    Matrix.skewPart_smul, Matrix.mul_smul, genCanonGrad_def]
/-- `tractableGrad` under `genCanonMetricChoice1` equals `genCanonGradChoice1`. -/
theorem tractableGrad_genCanonMetricChoice1_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    tractableGrad A (genCanonMetricChoice1 A J X ρ) X fbar = genCanonGradChoice1 A J X ρ fbar := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  rw [← genCanonMetric_choice1_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ,
    tractableGrad_genCanonMetric_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth hρ
      ((injective_mulVec_iff_posDef_transpose_mul Xperp).mp hXperp_inj).inv fbar,
    genCanonGrad_def, genCanonGradChoice1_def]
  congr 2; rw [show A⁻¹ * Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ * A⁻¹ =
    A⁻¹ * (Xperp * (Xperpᵀ * Xperp)⁻¹ * Xperpᵀ) * A⁻¹ by simp only [Matrix.mul_assoc],
    orthComplement_proj_eq_one_sub (hX.mulVec_injective_of_sq_eq_one hJ2) hXperp_inj hXperp_orth]
/-- `tractableGrad` under `genCanonMetricChoice2` equals `genCanonGradChoice2`. -/
theorem tractableGrad_genCanonMetricChoice2_eq (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    tractableGrad A (genCanonMetricChoice2 A X ρ) X fbar = genCanonGradChoice2 A J X ρ fbar := by
  obtain ⟨Xperp, hXperp_inj, hXperp_orth⟩ := exists_orthComplement hJ2 hX
  rw [← genCanonMetric_choice2_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth ρ,
    tractableGrad_genCanonMetric_eq hA hAdet hJ hJ2 hX hXperp_inj hXperp_orth hρ
      (posDef_choice2_gamma3 hA hAdet hJ2 hX hXperp_inj hXperp_orth) fbar,
    genCanonGrad_def, genCanonGradChoice2_def,
    complement_proj_mul_transpose hA hAdet hJ2 hX hXperp_inj hXperp_orth]
theorem genCanonGradChoice1_mem_tangentSpaceSubmodule (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    genCanonGradChoice1 A J X ρ fbar ∈ IndefiniteStiefel.tangentSpaceSubmodule A X := by
  rw [← tractableGrad_genCanonMetricChoice1_eq hA hAdet hJ hJ2 hX hρ fbar, tractableGrad_def]
  exact tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX
    (posDef_genCanonMetricChoice1 hA hAdet hJ hJ2 hX hρ) _
theorem genCanonGradChoice2_mem_tangentSpaceSubmodule (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hJ : J.IsSymm) (hJ2 : J * J = 1) (hX : IndefiniteStiefel.IsIndefiniteStiefel A J X)
    {ρ : ℝ} (hρ : 0 < ρ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    genCanonGradChoice2 A J X ρ fbar ∈ IndefiniteStiefel.tangentSpaceSubmodule A X := by
  rw [← tractableGrad_genCanonMetricChoice2_eq hA hAdet hJ hJ2 hX hρ fbar, tractableGrad_def]
  exact tractableTangentProj_mem_tangentSpaceSubmodule hA hAdet hJ2 hX
    (posDef_genCanonMetricChoice2 hA hAdet hJ hJ2 hX hρ) _
end
/-- Direct equality between `TauCeti.Manifold.mgradient` under `genCanonRiemannianMetric1` and
`genCanonGradChoice1`. -/
theorem mvfderiv_coe_mgradient_genCanonRiemannianMetric1 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (hAdet : IsUnit A.det) {ρ : ℝ} (hρ : 0 < ρ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (hfbar : DifferentiableAt ℝ fbar X.1) :
    let g₁ := genCanonRiemannianMetric1 A J ρ hAdet hρ
    let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    mvfderiv I (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g₁ X) (TauCeti.Manifold.mgradient I
        (fbar ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g₁ X)) = genCanonGradChoice1 A J X.1 ρ fbar :=
  (mvfderiv_coe_mgradient_tractableRiemannianMetric A J hAdet
    (fun Y ↦ genCanonMetricChoice1 A J Y.1 ρ) le_rfl (contMDiff_genCanonMetricChoice1 A J ρ)
    (fun Y ↦ posDef_genCanonMetricChoice1 Fact.out hAdet Fact.out Fact.out Y.2 hρ) fbar X
    hfbar).trans (tractableGrad_genCanonMetricChoice1_eq
      Fact.out hAdet Fact.out Fact.out X.2 hρ fbar)
/-- Direct equality between `TauCeti.Manifold.mgradient` under `genCanonRiemannianMetric2` and
`genCanonGradChoice2`. -/
theorem mvfderiv_coe_mgradient_genCanonRiemannianMetric2 {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin k) (Fin k) ℝ) [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)]
    (hAdet : IsUnit A.det) {ρ : ℝ} (hρ : 0 < ρ) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ)
    (X : IndefiniteStiefel.IndefiniteStiefelManifold A J) (hfbar : DifferentiableAt ℝ fbar X.1) :
    let g₂ := genCanonRiemannianMetric2 A J ρ hAdet hρ
    let I := 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
    mvfderiv I (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g₂ X) (TauCeti.Manifold.mgradient I
        (fbar ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g₂ X)) = genCanonGradChoice2 A J X.1 ρ fbar :=
  (mvfderiv_coe_mgradient_tractableRiemannianMetric A J hAdet
    (fun Y ↦ genCanonMetricChoice2 A Y.1 ρ) le_rfl (contMDiff_genCanonMetricChoice2 A J ρ)
    (fun Y ↦ posDef_genCanonMetricChoice2 Fact.out hAdet Fact.out Fact.out Y.2 hρ) fbar X
    hfbar).trans (tractableGrad_genCanonMetricChoice2_eq
      Fact.out hAdet Fact.out Fact.out X.2 hρ fbar)

end GeometryAndGradient

/-! ### 5. Literature Reductions and Non-Degenerate Witness -/
section ReductionsAndWitness
private lemma two_smul_skewPart_mul {n k : ℕ} (X G : Matrix (Fin n) (Fin k) ℝ) :
    (2 : ℝ) • (X * Matrix.skewPart (Xᵀ * G)) = X * (Xᵀ * G - Gᵀ * X) := by
  rw [Matrix.skewPart_def, Matrix.mul_smul, smul_smul]; norm_num [Matrix.transpose_mul]
/-- Orthogonal Stiefel projection reduction ($A = I_n$, $J = I_k$):
`genCanonTangentProj 1 1 X Y = Matrix.stiefelTangentProj X Y`. -/
theorem genCanonTangentProj_one_one_eq_stiefelTangentProj {n k : ℕ}
    (X Y : Matrix (Fin n) (Fin k) ℝ) :
    genCanonTangentProj (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) X Y =
      Matrix.stiefelTangentProj X Y := by
  rw [genCanonTangentProj_def, Matrix.mul_one, Matrix.mul_one,
    Matrix.stiefelTangentProj_eq_sub_symm, Matrix.symPart_def, one_div, Matrix.transpose_mul,
    Matrix.transpose_transpose]
/-- Under $\mathbf{M}_X = I_n$ on the orthogonal Stiefel manifold ($A = I_n, J = I_k$), the
Lyapunov equation admits the closed-form solution $U_{X, Y} = \mathrm{sym}(X^\top Y)$. -/
theorem tractableMultiplier_one_one_one {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableMultiplier (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) X Y =
      Matrix.symPart (Xᵀ * Y) := by
  symm; refine tractableMultiplier_unique Matrix.isSymm_one (by simp) (Matrix.mul_one 1) hX
    Matrix.PosDef.one ?_
  rw [show tractableCoeff (1 : Matrix (Fin n) (Fin n) ℝ) 1 X = 1 by
    rw [tractableCoeff_def, matrix_inv_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    simpa [IndefiniteStiefel.isIndefiniteStiefel_iff] using hX,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, two_smul]
/-- Under $\mathbf{M}_X = I_n$ on the orthogonal Stiefel manifold,
`tractableTangentProj 1 1 X Y = Matrix.stiefelTangentProj X Y`. -/
theorem tractableTangentProj_one_one_one {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X) (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) X Y =
      Matrix.stiefelTangentProj X Y := by
  rw [tractableTangentProj_def, matrix_inv_one, Matrix.one_mul, Matrix.one_mul,
    tractableMultiplier_one_one_one hX Y, Matrix.stiefelTangentProj_eq_sub_symm,
    Matrix.symPart_def, one_div, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- At $A = I_n, J = I_k, \rho = 2$, `genCanonGradChoice1` coincides with
`Matrix.stiefelCanonicalGrad X (gradient fbar X)`. -/
theorem genCanonGradChoice1_one_one_two {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    genCanonGradChoice1 (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) X 2 fbar =
      Matrix.stiefelCanonicalGrad X (gradient fbar X) := by
  have hXtX : Xᵀ * X = 1 := by
    simpa only [IndefiniteStiefel.isIndefiniteStiefel_iff, Matrix.mul_one] using hX
  rw [genCanonGradChoice1_def, matrix_inv_one, hXtX, matrix_inv_one]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.stiefelCanonicalGrad_eq_complProj_add]
  rw [two_smul_skewPart_mul, add_comm]
/-- At $A = I_n, J = I_k, \rho = 2$, `genCanonGradChoice2` coincides with
`Matrix.stiefelCanonicalGrad X (gradient fbar X)`. -/
theorem genCanonGradChoice2_one_one_two {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : IndefiniteStiefel.IsIndefiniteStiefel (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) X) (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) :
    genCanonGradChoice2 (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) X 2 fbar =
      Matrix.stiefelCanonicalGrad X (gradient fbar X) := by
  have hXtX : Xᵀ * X = 1 := by
    simpa only [IndefiniteStiefel.isIndefiniteStiefel_iff, Matrix.mul_one] using hX
  have hP2 : (1 - X * Xᵀ) * (1 - X * Xᵀ) = 1 - X * Xᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      show X * Xᵀ * (X * Xᵀ) = X * (Xᵀ * X) * Xᵀ by simp only [Matrix.mul_assoc],
      hXtX, Matrix.mul_one]; abel
  rw [genCanonGradChoice2_def]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hP2, two_smul_skewPart_mul, Matrix.stiefelCanonicalGrad_eq_complProj_add, add_comm]
/-- On the generalized Stiefel manifold ($A \in \mathrm{SPD}(n)$, $X^\top A X = I_k$), choosing
$\mathbf{M}_X = A$ simplifies the Lyapunov coefficient matrix to $X^\top A A^{-1} A X = I_k$. -/
theorem tractableCoeff_posDef_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : WeightedStiefel.IsWeightedStiefel A X) :
    tractableCoeff A A X = 1 := by
  calc tractableCoeff A A X = Xᵀ * (A * A⁻¹) * A * X := by
        simp only [tractableCoeff_def, Matrix.mul_assoc]
    _ = Xᵀ * A * X := by
        rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
          Matrix.mul_one]
    _ = 1 := (WeightedStiefel.isWeightedStiefel_iff A X).mp hX
/-- On the generalized Stiefel manifold with $\mathbf{M}_X = A$, the Lyapunov multiplier has the
closed-form value $U_{X, Y} = \mathrm{sym}(X^\top A Y)$. -/
theorem tractableMultiplier_posDef_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : WeightedStiefel.IsWeightedStiefel A X)
    (Y : Matrix (Fin n) (Fin k) ℝ) : tractableMultiplier A A X Y = Matrix.symPart (Xᵀ * A * Y) := by
  symm; refine tractableMultiplier_unique (posDef_isSymm hA)
    ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit) (Matrix.mul_one 1)
    ((IndefiniteStiefel.isIndefiniteStiefel_one_iff_isWeightedStiefel A X).mpr hX) hA ?_
  rw [tractableCoeff_posDef_self hA hX, Matrix.one_mul, Matrix.mul_one, two_smul]
/-- On the generalized Stiefel manifold with $\mathbf{M}_X = A$, the tractable tangent projection
coincides with `genCanonTangentProj A 1 X Y` and `WeightedStiefel.weightedStiefelProj A X Y`. -/
theorem tractableTangentProj_posDef_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : WeightedStiefel.IsWeightedStiefel A X)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    tractableTangentProj A A X Y = genCanonTangentProj A 1 X Y ∧
      tractableTangentProj A A X Y = WeightedStiefel.weightedStiefelProj A X Y := by
  have hEq : tractableTangentProj A A X Y = Y - X * Matrix.symPart (Xᵀ * A * Y) := by
    rw [tractableTangentProj_def, tractableMultiplier_posDef_self hA hX Y, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mul]
  exact ⟨by rw [hEq, genCanonTangentProj_def, Matrix.mul_one],
    by rw [hEq, WeightedStiefel.weightedStiefelProj_def]⟩
/-- Closed-form Riemannian gradient on the generalized Stiefel manifold with $\mathbf{M}_X = A$:
$\mathrm{grad}_A f(X) = A^{-1} \nabla \bar{f}(X) - X\,\mathrm{sym}(X^\top \nabla \bar{f}(X))$. -/
theorem tractableGrad_posDef_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : WeightedStiefel.IsWeightedStiefel A X)
    (fbar : Matrix (Fin n) (Fin k) ℝ → ℝ) : tractableGrad A A X fbar =
    A⁻¹ * gradient fbar X - X * Matrix.symPart (Xᵀ * gradient fbar X) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [tractableGrad_def, tractableMultiplier_posDef_self hA hX, Matrix.nonsing_inv_mul A hAdet,
    Matrix.one_mul, show Xᵀ * A * (A⁻¹ * gradient fbar X) = Xᵀ * (A * A⁻¹) * gradient fbar X by
      simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
theorem minkowski32_J_sq :
    Matrix.diagonal (![1, -1] : Fin 2 → ℝ) * Matrix.diagonal ![1, -1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem minkowski32_X0_mem :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    X₀ ∈ IndefiniteStiefel.indefiniteStiefelSet A J := by
  rw [IndefiniteStiefel.mem_indefiniteStiefelSet_iff, IndefiniteStiefel.isIndefiniteStiefel_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- Non-degenerate witness on $\mathrm{iSt}_{\mathrm{diag}(1,-1,1), \mathrm{diag}(1,-1)}(2, 3)$
instantiating both smooth Riemannian metrics `genCanonRiemannianMetric1` and
`genCanonRiemannianMetric2` ($\rho = 2$) and verifying exact agreement of
`TauCeti.Manifold.mgradient` with `genCanonGradChoice1` and `genCanonGradChoice2`. -/
theorem minkowski32_genCanon_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let _ : Fact A.IsSymm := ⟨Matrix.isSymm_diagonal _⟩
    let _ : Fact J.IsSymm := ⟨Matrix.isSymm_diagonal _⟩
    let _ : Fact (J * J = 1) := ⟨minkowski32_J_sq⟩
    have hAdet : IsUnit A.det := by
      dsimp only [A]; rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
    let X₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let X : IndefiniteStiefel.IndefiniteStiefelManifold A J := ⟨X₀, minkowski32_X0_mem⟩
    let C : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let fbar : Matrix (Fin 3) (Fin 2) ℝ → ℝ := fun Y ↦ (Cᵀ * Y).trace
    let g₁ := genCanonRiemannianMetric1 A J 2 hAdet two_pos
    let g₂ := genCanonRiemannianMetric2 A J 2 hAdet two_pos
    let I := 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ)
    (genCanonMetricChoice1 A J X.1 2).PosDef ∧ (genCanonMetricChoice2 A X.1 2).PosDef ∧
      mvfderiv I (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g₁ X) (TauCeti.Manifold.mgradient I
          (fbar ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric g₁ X)) = genCanonGradChoice1 A J X.1 2 fbar ∧
      mvfderiv I (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g₂ X) (TauCeti.Manifold.mgradient I
          (fbar ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric g₂ X)) = genCanonGradChoice2 A J X.1 2 fbar ∧
      genCanonGradChoice1 A J X.1 2 fbar ≠ 0 ∧ genCanonGradChoice2 A J X.1 2 fbar ≠ 0 := by
  intro A J _ _ _ hAdet X₀ X C fbar g₁ g₂ I
  let L : Matrix (Fin 3) (Fin 2) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ (Cᵀ * Y).trace
      map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  have hfbar : DifferentiableAt ℝ fbar X.1 := L.differentiableAt
  have hgradC : gradient fbar X.1 = C := by
    refine ext_inner_right ℝ fun Z ↦ ?_
    let instN : NormedAddCommGroup (Matrix (Fin 3) (Fin 2) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let instI : InnerProductSpace ℝ (Matrix (Fin 3) (Fin 2) ℝ) := Matrix.frobeniusInnerProductSpace
    have hmod : instI.toNormedSpace.toModule = Matrix.module := Module.ext (funext fun r ↦ funext
      fun M ↦ @ext_inner_right ℝ (Matrix (Fin 3) (Fin 2) ℝ) _ _ instI _ _ fun B ↦ by
        have h0 := @inner_smul_left ℝ _ _ instN.toSeminormedAddCommGroup instI M B r
        rw [starRingEnd_apply, star_trivial] at h0; refine h0.trans ?_
        change r * ⟪M, B⟫_ℝ = ⟪r • M, B⟫_ℝ; rw [Matrix.frobenius_inner_smul_left]; simp)
    have h1 : (@fderiv ℝ _ _ instN.toAddCommGroup Matrix.module
        instN.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ fbar X.1) Z =
        ⟪gradient fbar X.1, Z⟫_ℝ := by rw [← hmod]; exact (inner_gradient_left (𝕜 := ℝ)
          (F := Matrix (Fin 3) (Fin 2) ℝ) (f := fbar) (x := X.1) (y := Z)).symm
    have h2 : (@fderiv ℝ _ _ instN.toAddCommGroup Matrix.module
        instN.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ fbar X.1) Z = L Z :=
      congrArg (fun D ↦ D Z) L.hasFDerivAt.fderiv
    rw [← h1, h2]; simpa [L, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.frobenius_inner_eq_trace_conjTranspose_mul C Z).symm
  have hnz1 : genCanonGradChoice1 A J X.1 2 fbar ≠ 0 := by
    intro h0; have he := congr_fun (congr_fun h0 0) 1; rw [genCanonGradChoice1_def, hgradC] at he
    rw [show A⁻¹ = A from Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three]),
      show X.1ᵀ * X.1 = 1 from by ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, X₀, Matrix.mul_apply, Fin.sum_univ_three], matrix_inv_one, Matrix.mul_one] at he
    simp [A, J, X, X₀, C, Matrix.mul_apply, Matrix.skewPart_apply, Fin.sum_univ_two,
      Fin.sum_univ_three] at he
  have hnz2 : genCanonGradChoice2 A J X.1 2 fbar ≠ 0 := by
    intro h0; have he := congr_fun (congr_fun h0 2) 0; rw [genCanonGradChoice2_def, hgradC] at he
    simp [A, J, X, X₀, C, Matrix.mul_apply, Matrix.skewPart_apply, Fin.sum_univ_two,
      Fin.sum_univ_three] at he
  exact ⟨posDef_genCanonMetricChoice1 Fact.out hAdet Fact.out Fact.out X.2 two_pos,
    posDef_genCanonMetricChoice2 Fact.out hAdet Fact.out Fact.out X.2 two_pos,
    mvfderiv_coe_mgradient_genCanonRiemannianMetric1 A J hAdet two_pos fbar X hfbar,
    mvfderiv_coe_mgradient_genCanonRiemannianMetric2 A J hAdet two_pos fbar X hfbar, hnz1, hnz2⟩

end ReductionsAndWitness

end Papers.arxiv_2509_16113
end
