module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2509_14500.BestCirculant
public import Papers.arxiv_2509_14500.DiskConditioning

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 5 Preconditioners, Spectral Conditioning, Regularization, and Singularity

Formalization of the single-element Trefftz preconditioning families from Section 5 (and Section 6
Hermiticity remarks) of Joseph Coyle and Nilima Nigam, *"The whys and hows of conditioning of DG
plane wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`, under standard Lean axioms.

## Main declarations

- **Unitary change of basis (Modified Gram–Schmidt)**: `mgsTransformedMatrix`,
  `isHermitian_mgsTransformedMatrix`, `posDef_mgsTransformedMatrix`,
  `l2_opNorm_mgsTransformedMatrix`, `isUnit_mgsTransformedMatrix_iff`,
  `l2CondNumber_mgsTransformedMatrix`, `mgsTransformedMatrix_mulVec_eq_iff`.
- **Spectral diagonal preconditioner**: `spectralEigMat`, `spectralDiagPrecond`,
  `isHermitian_spectralEigMat`, `isHermitian_spectralDiagPrecond`, `spectral_decomp_eq`,
  `l2CondNumber_spectralEigMat`, `l2CondNumber_spectralDiagPrecond`.
- **Circulant and square-root preconditioners $\mathtt{P}_1$–$\mathtt{P}_7$**:
  `circulantInvPrecond`, `diskMassInvSqrtPrecond`, `diskSystemInvSqrtPrecond`,
  `firstRowCirculantMassPrecond`, `firstRowCirculantSystemPrecond`, `bestCirculantMassPrecond`,
  `regDiskMassPrecond`, `singDiskMassPrecond`, together with circulant membership and discrete
  Fourier eigenvalue formulas.
- **Positivity, exact cancellation, conditioning, regularization, and singularity**:
  `circulantEig_diskSystemMatrix_pos`, `circulantEig_bestCirculant_pos`, Hermiticity and
  definiteness of $\mathtt{P}_1, \mathtt{P}_2, \mathtt{P}_5, \mathtt{P}_6, \mathtt{P}_7$, exact
  two-sided/left/right cancellation identities, square-root condition-number scaling
  (`l2CondNumber_diskMassInvSqrtPrecond_sq`, `l2CondNumber_diskMassInvSqrtPrecond_lt_inv`,
  `tendsto_l2CondNumber_diskMassInvSqrtPrecond_atTop`,
  `l2CondNumber_diskSystemInvSqrtPrecond_sq`), operator-norm reduction of $\mathtt{P}_6$
  (`norm_regDiskMassPrecond_le_diskMassInvSqrtPrecond`), singularity of $\mathtt{P}_7$
  (`not_isUnit_singDiskMassPrecond_of_lt`, `not_isUnit_singDiskMassPrecond_benchmark`), and
  refutation of the literal $\kappa$-scaling formula (`erratum_eq_P1P2_kappa_scaling`).

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 5 (lines 969–975): `mgsTransformedMatrix`, `spectralEigMat`,
  `spectralDiagPrecond`, and their unitary/spectral conditioning invariance.
- `CoyleNigamArxiv_2025.tex`, Section 5 (lines 1006–1061) and Section 6 (line 1238):
  `circulantInvPrecond`,
  `diskMassInvSqrtPrecond` ($\mathtt{P}_1$), `diskSystemInvSqrtPrecond` ($\mathtt{P}_2$),
  `firstRowCirculantMassPrecond` ($\mathtt{P}_3$), `firstRowCirculantSystemPrecond`
  ($\mathtt{P}_4$), `bestCirculantMassPrecond` ($\mathtt{P}_5$), `regDiskMassPrecond`
  ($\mathtt{P}_6$), `singDiskMassPrecond` ($\mathtt{P}_7$), exact cancellation, conditioning,
  regularization, and benchmark singularity.

## Formalization Notes

- In `CoyleNigamArxiv_2025.tex` (`\label{eq:P1P2}`, line 1031, and line 1041), $\mathtt{P}_1$ and
  $\mathtt{P}_6$ are written with leading factor $\kappa$ instead of $|\kappa|^{-1}$ (whereas
  `\label{eq:P7}` on line 1046 writes $1 / \kappa$). As proved in
  `erratum_eq_P1P2_kappa_scaling`, the literal $\kappa$ formula fails exact two-sided cancellation
  at $\kappa = 2, h = 1, p = 1$ (giving $16 I$ instead of $I$) and loses positive definiteness at
  $\kappa = -1, h = 1, p = 1$. The definitions `diskMassInvSqrtPrecond`,
  `bestCirculantMassPrecond`, `regDiskMassPrecond`, and `singDiskMassPrecond` use the repaired
  prefactor $|\kappa|^{-1}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### 1. Modified Gram–Schmidt / Unitary Change of Basis -/

/-- Unitary-congruence transformed matrix
$\tilde{\mathtt{M}} = \mathtt{Q}^* \mathtt{M} \mathtt{Q}$ from an orthogonal change of basis. -/
def mgsTransformedMatrix {p : ℕ} (Q M : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Qᴴ * M * Q

/-- Definitional expansion of `mgsTransformedMatrix`. -/
theorem mgsTransformedMatrix_def {p : ℕ} (Q M : Matrix (Fin p) (Fin p) ℂ) :
    mgsTransformedMatrix Q M = Qᴴ * M * Q := by rfl

/-- Congruence `Qᴴ * M * Q` preserves Hermiticity. -/
theorem isHermitian_mgsTransformedMatrix {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ)
    {M : Matrix (Fin p) (Fin p) ℂ} (hM : M.IsHermitian) :
    (mgsTransformedMatrix Q M).IsHermitian := by
  rw [mgsTransformedMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- Unitary congruence `Qᴴ * M * Q` preserves strict positive definiteness. -/
theorem posDef_mgsTransformedMatrix {p : ℕ} (Q : Matrix.unitaryGroup (Fin p) ℂ)
    {M : Matrix (Fin p) (Fin p) ℂ} (hM : M.PosDef) :
    (mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) hM.isHermitian) fun v hv ↦ ?_
  have hQmul : (Q : Matrix (Fin p) (Fin p) ℂ)ᴴ * (Q : Matrix (Fin p) (Fin p) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQv_ne : (Q : Matrix (Fin p) (Fin p) ℂ) *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have h1 := congrArg ((Q : Matrix (Fin p) (Fin p) ℂ)ᴴ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hQmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hquad : star v ⬝ᵥ (mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) M *ᵥ v) =
      star ((Q : Matrix (Fin p) (Fin p) ℂ) *ᵥ v) ⬝ᵥ
        (M *ᵥ ((Q : Matrix (Fin p) (Fin p) ℂ) *ᵥ v)) := by
    rw [mgsTransformedMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
      Matrix.vecMul_conjTranspose]
  rw [hquad]
  exact hM.dotProduct_mulVec_pos hQv_ne

/-- Unitary congruence preserves the Euclidean $\ell_2$ operator norm. -/
theorem l2_opNorm_mgsTransformedMatrix {p : ℕ} (Q : Matrix.unitaryGroup (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    ‖mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) M‖ = ‖M‖ := by
  rw [mgsTransformedMatrix_def, Matrix.l2_opNorm_mul_unitary _ Q]
  exact Matrix.l2_opNorm_unitary_mul (star Q) M

/-- Unitary congruence preserves nonsingularity. -/
theorem isUnit_mgsTransformedMatrix_iff {p : ℕ} (Q : Matrix.unitaryGroup (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    IsUnit (mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) M) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, mgsTransformedMatrix_def,
    Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff,
    and_iff_left (Matrix.UnitaryGroup.det_isUnit Q)]
  exact and_iff_right (Matrix.UnitaryGroup.det_isUnit (star Q))

/-- Unitary congruence leaves the Euclidean $\ell_2$ condition number unchanged. -/
theorem l2CondNumber_mgsTransformedMatrix {p : ℕ} (Q : Matrix.unitaryGroup (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    (mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) M).l2CondNumber = M.l2CondNumber := by
  rw [mgsTransformedMatrix_def]
  exact Matrix.l2CondNumber_unitary_mul_mul M (star Q).2 Q.2

/-- Exact linear-system equivalence under unitary change of basis:
$(\mathtt{Q}^* \mathtt{M} \mathtt{Q}) y = \mathtt{Q}^* f \iff \mathtt{M} (\mathtt{Q} y) = f$. -/
theorem mgsTransformedMatrix_mulVec_eq_iff {p : ℕ} (Q : Matrix.unitaryGroup (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin p) ℂ) (y f : Fin p → ℂ) :
    mgsTransformedMatrix (Q : Matrix (Fin p) (Fin p) ℂ) M *ᵥ y =
        (Q : Matrix (Fin p) (Fin p) ℂ)ᴴ *ᵥ f ↔
      M *ᵥ ((Q : Matrix (Fin p) (Fin p) ℂ) *ᵥ y) = f := by
  have hQQh : (Q : Matrix (Fin p) (Fin p) ℂ) * (Q : Matrix (Fin p) (Fin p) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Q.2
  rw [mgsTransformedMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h1 := congrArg ((Q : Matrix (Fin p) (Fin p) ℂ) *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, hQQh, Matrix.one_mulVec] at h1
    rw [Matrix.mulVec_mulVec (M := (Q : Matrix (Fin p) (Fin p) ℂ)), hQQh, Matrix.one_mulVec] at h1
    exact h1
  · intro h
    rw [h]

/-! ### 2. Spectral Diagonal Preconditioner -/

/-- Diagonal matrix $\Lambda(\mathtt{A})$ of real eigenvalues of a Hermitian matrix `A`. -/
def spectralEigMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)

/-- Definitional expansion of `spectralEigMat`. -/
theorem spectralEigMat_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    spectralEigMat hA = Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ) := by rfl

/-- Spectral diagonal preconditioner $\Lambda(\mathtt{A})^{-1}$ of a Hermitian matrix `A`. -/
def spectralDiagPrecond {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin p) (Fin p) ℂ :=
  (spectralEigMat hA)⁻¹

/-- Definitional expansion of `spectralDiagPrecond`. -/
theorem spectralDiagPrecond_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    spectralDiagPrecond hA = (spectralEigMat hA)⁻¹ := by rfl

/-- The diagonal eigenvalue matrix `spectralEigMat hA` is Hermitian. -/
theorem isHermitian_spectralEigMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    (spectralEigMat hA).IsHermitian := by
  rw [spectralEigMat_def, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; ext i; simp

/-- The spectral diagonal preconditioner `spectralDiagPrecond hA` is Hermitian. -/
theorem isHermitian_spectralDiagPrecond {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) : (spectralDiagPrecond hA).IsHermitian := by
  rw [spectralDiagPrecond_def, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (isHermitian_spectralEigMat hA).eq]

/-- Unitary spectral decomposition $\mathtt{A} = \mathtt{X} \Lambda(\mathtt{A}) \mathtt{X}^*$ of a
Hermitian matrix `A`. -/
theorem spectral_decomp_eq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) * spectralEigMat hA *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)ᴴ := by
  simpa [spectralEigMat_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem

/-- The diagonal eigenvalue matrix $\Lambda(\mathtt{A})$ has the same Euclidean condition number
as $\mathtt{A}$. -/
theorem l2CondNumber_spectralEigMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) :
    (spectralEigMat hA).l2CondNumber = A.l2CondNumber := by
  conv_rhs => rw [spectral_decomp_eq hA]
  exact (Matrix.l2CondNumber_unitary_mul_mul (spectralEigMat hA)
    hA.eigenvectorUnitary.2 (star hA.eigenvectorUnitary).2).symm

/-- The spectral diagonal preconditioner $\Lambda(\mathtt{A})^{-1}$ has the same Euclidean
condition number as $\mathtt{A}$. -/
theorem l2CondNumber_spectralDiagPrecond {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) : (spectralDiagPrecond hA).l2CondNumber = A.l2CondNumber := by
  rw [spectralDiagPrecond_def, Matrix.l2CondNumber_inv, l2CondNumber_spectralEigMat]

/-! ### 3. Circulant Inverse and Square-Root Preconditioners $\mathtt{P}_1$–$\mathtt{P}_7$ -/

private lemma isCirculantMatrix_spectralCirculant_all {p : ℕ} (d : Fin p → ℂ) :
    IsCirculantMatrix (spectralCirculant d) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact (isCirculantMatrix_iff _).mpr ⟨Fin.elim0, Matrix.ext fun i ↦ i.elim0⟩
  · have : NeZero p := ⟨hp.ne'⟩
    exact isCirculantMatrix_spectralCirculant d

/-- Spectral circulant inverse preconditioner
$\mathtt{U} \Lambda(\mathtt{A})^{-1} \mathtt{U}^*$. -/
def circulantInvPrecond {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦ (circulantEig A q)⁻¹

/-- Definitional expansion of `circulantInvPrecond`. -/
theorem circulantInvPrecond_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    circulantInvPrecond A = spectralCirculant fun q ↦ (circulantEig A q)⁻¹ := by rfl

/-- `circulantInvPrecond A` is circulant. -/
theorem isCirculantMatrix_circulantInvPrecond {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    IsCirculantMatrix (circulantInvPrecond A) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `circulantInvPrecond A`. -/
@[simp]
theorem circulantEig_circulantInvPrecond {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℂ)
    (q : Fin p) : circulantEig (circulantInvPrecond A) q = (circulantEig A q)⁻¹ :=
  circulantEig_spectralCirculant _ q

/-- Disk inverse-square-root mass preconditioner
$\mathtt{P}_1 = |\kappa|^{-1} \mathtt{U} \Lambda(\mathtt{M}^{\mathrm{disk}})^{-1/2} \mathtt{U}^*$.
-/
def diskMassInvSqrtPrecond (κ h : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦
    ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig (diskMassMatrix κ h p) q).re : ℝ) : ℂ)⁻¹

/-- Definitional expansion of `diskMassInvSqrtPrecond`. -/
theorem diskMassInvSqrtPrecond_def (κ h : ℝ) (p : ℕ) :
    diskMassInvSqrtPrecond κ h p = spectralCirculant fun q ↦
      ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig (diskMassMatrix κ h p) q).re : ℝ) : ℂ)⁻¹ :=
  by rfl

/-- `diskMassInvSqrtPrecond κ h p` is circulant. -/
theorem isCirculantMatrix_diskMassInvSqrtPrecond (κ h : ℝ) (p : ℕ) :
    IsCirculantMatrix (diskMassInvSqrtPrecond κ h p) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `diskMassInvSqrtPrecond κ h p`. -/
@[simp]
theorem circulantEig_diskMassInvSqrtPrecond (κ h : ℝ) {p : ℕ} [NeZero p] (q : Fin p) :
    circulantEig (diskMassInvSqrtPrecond κ h p) q =
      ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig (diskMassMatrix κ h p) q).re : ℝ) : ℂ)⁻¹ :=
  circulantEig_spectralCirculant _ q

/-- Disk inverse-square-root system preconditioner
$\mathtt{P}_2 = \mathtt{U} \Lambda(\mathtt{SyS}^{\mathrm{disk}})^{-1/2} \mathtt{U}^*$. -/
def diskSystemInvSqrtPrecond (κ h : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦
    ((Real.sqrt (circulantEig (diskSystemMatrix κ h p) q).re : ℝ) : ℂ)⁻¹

/-- Definitional expansion of `diskSystemInvSqrtPrecond`. -/
theorem diskSystemInvSqrtPrecond_def (κ h : ℝ) (p : ℕ) :
    diskSystemInvSqrtPrecond κ h p = spectralCirculant fun q ↦
      ((Real.sqrt (circulantEig (diskSystemMatrix κ h p) q).re : ℝ) : ℂ)⁻¹ := by rfl

/-- `diskSystemInvSqrtPrecond κ h p` is circulant. -/
theorem isCirculantMatrix_diskSystemInvSqrtPrecond (κ h : ℝ) (p : ℕ) :
    IsCirculantMatrix (diskSystemInvSqrtPrecond κ h p) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `diskSystemInvSqrtPrecond κ h p`. -/
@[simp]
theorem circulantEig_diskSystemInvSqrtPrecond (κ h : ℝ) {p : ℕ} [NeZero p] (q : Fin p) :
    circulantEig (diskSystemInvSqrtPrecond κ h p) q =
      ((Real.sqrt (circulantEig (diskSystemMatrix κ h p) q).re : ℝ) : ℂ)⁻¹ :=
  circulantEig_spectralCirculant _ q

/-- First-row circulant mass preconditioner
$\mathtt{P}_3 = \mathtt{U} (\kappa^2 \Lambda(\mathtt{C}_{R, \mathtt{M}}^K))^{-1/2} \mathtt{U}^*$.
-/
def firstRowCirculantMassPrecond (κ : ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦
    ((κ : ℂ) ^ 2 * circulantEig (firstRowCirculant M) q) ^ (-1 / 2 : ℂ)

/-- Definitional expansion of `firstRowCirculantMassPrecond`. -/
theorem firstRowCirculantMassPrecond_def (κ : ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    firstRowCirculantMassPrecond κ M = spectralCirculant fun q ↦
      ((κ : ℂ) ^ 2 * circulantEig (firstRowCirculant M) q) ^ (-1 / 2 : ℂ) := by rfl

/-- `firstRowCirculantMassPrecond κ M` is circulant. -/
theorem isCirculantMatrix_firstRowCirculantMassPrecond (κ : ℝ) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) ℂ) :
    IsCirculantMatrix (firstRowCirculantMassPrecond κ M) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `firstRowCirculantMassPrecond κ M`. -/
@[simp]
theorem circulantEig_firstRowCirculantMassPrecond (κ : ℝ) {p : ℕ} [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig (firstRowCirculantMassPrecond κ M) q =
      ((κ : ℂ) ^ 2 * circulantEig (firstRowCirculant M) q) ^ (-1 / 2 : ℂ) :=
  circulantEig_spectralCirculant _ q

/-- First-row circulant system preconditioner
$\mathtt{P}_4 = (\mathtt{C}_{R, \mathtt{SyS}}^K)^{-1/2}$. -/
def firstRowCirculantSystemPrecond {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦ (circulantEig (firstRowCirculant S) q) ^ (-1 / 2 : ℂ)

/-- Definitional expansion of `firstRowCirculantSystemPrecond`. -/
theorem firstRowCirculantSystemPrecond_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) :
    firstRowCirculantSystemPrecond S =
      spectralCirculant fun q ↦ (circulantEig (firstRowCirculant S) q) ^ (-1 / 2 : ℂ) := by rfl

/-- `firstRowCirculantSystemPrecond S` is circulant. -/
theorem isCirculantMatrix_firstRowCirculantSystemPrecond {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℂ) :
    IsCirculantMatrix (firstRowCirculantSystemPrecond S) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `firstRowCirculantSystemPrecond S`. -/
@[simp]
theorem circulantEig_firstRowCirculantSystemPrecond {p : ℕ} [NeZero p]
    (S : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig (firstRowCirculantSystemPrecond S) q =
      (circulantEig (firstRowCirculant S) q) ^ (-1 / 2 : ℂ) :=
  circulantEig_spectralCirculant _ q

/-- Best-circulant mass preconditioner
$\mathtt{P}_5 = |\kappa|^{-1} \mathtt{U}
\Lambda(\mathtt{C}_{\mathrm{best}}^K)^{-1/2} \mathtt{U}^*$. -/
def bestCirculantMassPrecond (κ : ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦
    ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig (bestCirculant M) q).re : ℝ) : ℂ)⁻¹

/-- Definitional expansion of `bestCirculantMassPrecond`. -/
theorem bestCirculantMassPrecond_def (κ : ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    bestCirculantMassPrecond κ M = spectralCirculant fun q ↦
      ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig (bestCirculant M) q).re : ℝ) : ℂ)⁻¹ := by rfl

/-- `bestCirculantMassPrecond κ M` is circulant. -/
theorem isCirculantMatrix_bestCirculantMassPrecond (κ : ℝ) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) ℂ) :
    IsCirculantMatrix (bestCirculantMassPrecond κ M) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `bestCirculantMassPrecond κ M`. -/
@[simp]
theorem circulantEig_bestCirculantMassPrecond (κ : ℝ) {p : ℕ} [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig (bestCirculantMassPrecond κ M) q =
      ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig (bestCirculant M) q).re : ℝ) : ℂ)⁻¹ :=
  circulantEig_spectralCirculant _ q

/-- Regularized nonsingular disk mass preconditioner $\mathtt{P}_6$, replacing eigenvalues of
$\mathtt{M}^{\mathrm{disk}}$ with magnitude at most `δ` by `1`. -/
def regDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦
    let μ := (circulantEig (diskMassMatrix κ h p) q).re
    ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (if δ < |μ| then μ else 1) : ℝ) : ℂ)⁻¹

/-- Definitional expansion of `regDiskMassPrecond`. -/
theorem regDiskMassPrecond_def (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    regDiskMassPrecond κ h p δ = spectralCirculant fun q ↦
      let μ := (circulantEig (diskMassMatrix κ h p) q).re
      ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (if δ < |μ| then μ else 1) : ℝ) : ℂ)⁻¹ := by rfl

/-- `regDiskMassPrecond κ h p δ` is circulant. -/
theorem isCirculantMatrix_regDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    IsCirculantMatrix (regDiskMassPrecond κ h p δ) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `regDiskMassPrecond κ h p δ`. -/
@[simp]
theorem circulantEig_regDiskMassPrecond (κ h : ℝ) {p : ℕ} [NeZero p] (δ : ℝ) (q : Fin p) :
    circulantEig (regDiskMassPrecond κ h p δ) q =
      let μ := (circulantEig (diskMassMatrix κ h p) q).re
      ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (if δ < |μ| then μ else 1) : ℝ) : ℂ)⁻¹ :=
  circulantEig_spectralCirculant _ q

/-- Regularized singular disk mass preconditioner $\mathtt{P}_7$, zeroing out eigenvalues of
$\mathtt{M}^{\mathrm{disk}}$ with magnitude strictly less than `δ`. -/
def singDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  spectralCirculant fun q ↦
    let μ := (circulantEig (diskMassMatrix κ h p) q).re
    if δ ≤ |μ| then ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt μ : ℝ) : ℂ)⁻¹ else 0

/-- Definitional expansion of `singDiskMassPrecond`. -/
theorem singDiskMassPrecond_def (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    singDiskMassPrecond κ h p δ = spectralCirculant fun q ↦
      let μ := (circulantEig (diskMassMatrix κ h p) q).re
      if δ ≤ |μ| then ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt μ : ℝ) : ℂ)⁻¹ else 0 := by rfl

/-- `singDiskMassPrecond κ h p δ` is circulant. -/
theorem isCirculantMatrix_singDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    IsCirculantMatrix (singDiskMassPrecond κ h p δ) :=
  isCirculantMatrix_spectralCirculant_all _

/-- Discrete Fourier eigenvalues of `singDiskMassPrecond κ h p δ`. -/
@[simp]
theorem circulantEig_singDiskMassPrecond (κ h : ℝ) {p : ℕ} [NeZero p] (δ : ℝ) (q : Fin p) :
    circulantEig (singDiskMassPrecond κ h p δ) q =
      let μ := (circulantEig (diskMassMatrix κ h p) q).re
      if δ ≤ |μ| then ((|κ|⁻¹ : ℝ) : ℂ) * ((Real.sqrt μ : ℝ) : ℂ)⁻¹ else 0 :=
  circulantEig_spectralCirculant _ q

/-! ### 4. Positivity, Hermiticity, Exact Cancellation, Conditioning, and Singularity -/

private lemma dotProduct_circulantEigvec_self' {p : ℕ} (q : Fin p) :
    star (circulantEigvec q) ⬝ᵥ circulantEigvec q = (p : ℂ) := by
  rw [dotProduct]
  have hterm : ∀ m : Fin p, star (circulantEigvec q m) * circulantEigvec q m = 1 := fun m ↦ by
    have hconj : conj (-Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ)) +
        -Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ) = 0 := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
      ring
    rw [circulantEigvec_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      hconj, Complex.exp_zero]
  simp_rw [Pi.star_apply, hterm]
  simp

private lemma circulantEig_pos_of_posDef' {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) (hpos : C.PosDef) (q : Fin p) : 0 < (circulantEig C q).re := by
  have : NeZero p := ⟨q.pos.ne'⟩
  have hv_ne : circulantEigvec q ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, q.pos⟩
    simp [circulantEigvec_apply] at h
  have hquad := hpos.dotProduct_mulVec_pos hv_ne
  rw [hC.mulVec_circulantEigvec q, dotProduct_smul, smul_eq_mul,
    dotProduct_circulantEigvec_self' q] at hquad
  have hre : 0 < (circulantEig C q * (p : ℂ)).re := (Complex.lt_def.mp hquad).1
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
  exact pos_of_mul_pos_left hre (Nat.cast_nonneg p)

private lemma circulantEig_im_eq_zero_of_isHermitian {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) (hH : C.IsHermitian) (q : Fin p) : (circulantEig C q).im = 0 := by
  have : NeZero p := ⟨q.pos.ne'⟩
  have hspec : spectralCirculant (fun r ↦ star (circulantEig C r)) =
      spectralCirculant (circulantEig C) := by
    rw [← spectralCirculant_conjTranspose, ← hC.eq_spectralCirculant, hH.eq]
  have hstar : star (circulantEig C q) = circulantEig C q := by
    have h := congrArg (fun M ↦ circulantEig M q) hspec
    simpa [circulantEig_spectralCirculant] using h
  exact Complex.conj_eq_iff_im.mp hstar

private lemma isHermitian_spectralCirculant_of_star {p : ℕ} {d : Fin p → ℂ}
    (hd : ∀ q : Fin p, star (d q) = d q) : (spectralCirculant d).IsHermitian := by
  rw [Matrix.IsHermitian, spectralCirculant_conjTranspose]
  congr 1; exact funext hd

private lemma spectralCirculant_quadForm_ofReal {p : ℕ} (r : Fin p → ℝ) (v : Fin p → ℂ) :
    star v ⬝ᵥ (spectralCirculant (fun q ↦ (r q : ℂ)) *ᵥ v) =
      ((∑ q : Fin p, r q * ‖((unitaryDFT p)ᴴ *ᵥ v) q‖ ^ 2 : ℝ) : ℂ) := by
  let w : Fin p → ℂ := (unitaryDFT p)ᴴ *ᵥ v
  have hq : star v ⬝ᵥ (spectralCirculant (fun q ↦ (r q : ℂ)) *ᵥ v) =
      star w ⬝ᵥ (Matrix.diagonal (fun q ↦ (r q : ℂ)) *ᵥ w) := by
    have hsw : star w = star v ᵥ* unitaryDFT p := by
      simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [spectralCirculant_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hsw]
  rw [hq, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply,
    show star (w q) * ((r q : ℂ) * w q) = (r q : ℂ) * (w q * star (w q)) by ring,
    RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma posDef_spectralCirculant_of_eq_real {p : ℕ} {d : Fin p → ℂ} {r : Fin p → ℝ}
    (hd : ∀ q, d q = (r q : ℂ)) (hr : ∀ q, 0 < r q) : (spectralCirculant d).PosDef := by
  rw [show d = fun q ↦ (r q : ℂ) from funext hd]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_spectralCirculant_of_star fun _ ↦ by simp) fun v hv ↦ ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact absurd (funext fun i ↦ i.elim0) hv
  · have : NeZero p := ⟨hp.ne'⟩
    rw [spectralCirculant_quadForm_ofReal, Complex.zero_lt_real]
    have hw_ne : (unitaryDFT p)ᴴ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      have h1 := congrArg (unitaryDFT p *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, unitaryDFT_mul_conjTranspose_self, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hw_ne
    refine Finset.sum_pos' (fun q _ ↦ mul_nonneg (hr q).le (sq_nonneg _))
      ⟨q₀, Finset.mem_univ q₀, mul_pos (hr q₀) (sq_pos_of_pos (norm_pos_iff.mpr hq₀))⟩

private lemma posSemidef_spectralCirculant_of_eq_real {p : ℕ} {d : Fin p → ℂ} {r : Fin p → ℝ}
    (hd : ∀ q, d q = (r q : ℂ)) (hr : ∀ q, 0 ≤ r q) : (spectralCirculant d).PosSemidef := by
  rw [show d = fun q ↦ (r q : ℂ) from funext hd]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_spectralCirculant_of_star fun _ ↦ by simp) fun v ↦ ?_
  rw [spectralCirculant_quadForm_ofReal, Complex.zero_le_real]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hr q) (sq_nonneg _)

/-- Every discrete Fourier eigenvalue of `diskSystemMatrix κ h p` has positive real part for
`κ ≠ 0` and `h > 0`. -/
theorem circulantEig_diskSystemMatrix_pos {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) {p : ℕ}
    (q : Fin p) : 0 < (circulantEig (diskSystemMatrix κ h p) q).re :=
  circulantEig_pos_of_posDef' (isCirculantMatrix_diskSystemMatrix hh p)
    (posDef_diskSystemMatrix hκ hh p) q

/-- Every discrete Fourier eigenvalue of `bestCirculant A` has positive real part whenever `A` is
strictly positive definite. -/
theorem circulantEig_bestCirculant_pos {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef)
    (q : Fin p) : 0 < (circulantEig (bestCirculant A) q).re :=
  circulantEig_pos_of_posDef' (isCirculantMatrix_bestCirculant A) (posDef_bestCirculant hA) q

/-- `diskMassInvSqrtPrecond κ h p` is Hermitian. -/
theorem isHermitian_diskMassInvSqrtPrecond (κ h : ℝ) (p : ℕ) :
    (diskMassInvSqrtPrecond κ h p).IsHermitian :=
  isHermitian_spectralCirculant_of_star fun _ ↦ by simp

/-- `diskSystemInvSqrtPrecond κ h p` is Hermitian. -/
theorem isHermitian_diskSystemInvSqrtPrecond (κ h : ℝ) (p : ℕ) :
    (diskSystemInvSqrtPrecond κ h p).IsHermitian :=
  isHermitian_spectralCirculant_of_star fun _ ↦ by simp

/-- `bestCirculantMassPrecond κ A` is Hermitian. -/
theorem isHermitian_bestCirculantMassPrecond (κ : ℝ) {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    (bestCirculantMassPrecond κ A).IsHermitian :=
  isHermitian_spectralCirculant_of_star fun _ ↦ by simp

/-- `regDiskMassPrecond κ h p δ` is Hermitian. -/
theorem isHermitian_regDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    (regDiskMassPrecond κ h p δ).IsHermitian :=
  isHermitian_spectralCirculant_of_star fun _ ↦ by simp

/-- `singDiskMassPrecond κ h p δ` is Hermitian. -/
theorem isHermitian_singDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    (singDiskMassPrecond κ h p δ).IsHermitian :=
  isHermitian_spectralCirculant_of_star fun q ↦ by dsimp only; split_ifs <;> simp

/-- `diskMassInvSqrtPrecond κ h p` is strictly positive definite for `κ ≠ 0` and `h > 0`. -/
theorem posDef_diskMassInvSqrtPrecond {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) (p : ℕ) :
    (diskMassInvSqrtPrecond κ h p).PosDef :=
  posDef_spectralCirculant_of_eq_real
    (r := fun q ↦ |κ|⁻¹ * (Real.sqrt (circulantEig (diskMassMatrix κ h p) q).re)⁻¹)
    (fun _ ↦ by simp) fun q ↦
      mul_pos (inv_pos.mpr (abs_pos.mpr hκ))
        (inv_pos.mpr (Real.sqrt_pos.mpr (circulantEig_diskMassMatrix_pos hκ hh q)))

/-- `diskSystemInvSqrtPrecond κ h p` is strictly positive definite for `κ ≠ 0` and `h > 0`. -/
theorem posDef_diskSystemInvSqrtPrecond {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) (p : ℕ) :
    (diskSystemInvSqrtPrecond κ h p).PosDef :=
  posDef_spectralCirculant_of_eq_real
    (r := fun q ↦ (Real.sqrt (circulantEig (diskSystemMatrix κ h p) q).re)⁻¹)
    (fun _ ↦ by simp) fun q ↦
      inv_pos.mpr (Real.sqrt_pos.mpr (circulantEig_diskSystemMatrix_pos hκ hh q))

/-- `bestCirculantMassPrecond κ A` is strictly positive definite when `κ ≠ 0` and `A.PosDef`. -/
theorem posDef_bestCirculantMassPrecond {κ : ℝ} (hκ : κ ≠ 0) {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef) :
    (bestCirculantMassPrecond κ A).PosDef :=
  posDef_spectralCirculant_of_eq_real
    (r := fun q ↦ |κ|⁻¹ * (Real.sqrt (circulantEig (bestCirculant A) q).re)⁻¹)
    (fun _ ↦ by simp) fun q ↦
      mul_pos (inv_pos.mpr (abs_pos.mpr hκ))
        (inv_pos.mpr (Real.sqrt_pos.mpr (circulantEig_bestCirculant_pos hA q)))

/-- `regDiskMassPrecond κ h p δ` is strictly positive definite for `κ ≠ 0`, `h > 0`, and `δ`. -/
theorem posDef_regDiskMassPrecond {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) (p : ℕ) (δ : ℝ) :
    (regDiskMassPrecond κ h p δ).PosDef :=
  posDef_spectralCirculant_of_eq_real
    (r := fun q ↦ let μ := (circulantEig (diskMassMatrix κ h p) q).re
      |κ|⁻¹ * (Real.sqrt (if δ < |μ| then μ else 1))⁻¹)
    (fun _ ↦ by simp) fun q ↦ by
      refine mul_pos (inv_pos.mpr (abs_pos.mpr hκ)) (inv_pos.mpr (Real.sqrt_pos.mpr ?_))
      split_ifs
      · exact circulantEig_diskMassMatrix_pos hκ hh q
      · exact one_pos

/-- `singDiskMassPrecond κ h p δ` is positive semidefinite for all `κ, h, p, δ`. -/
theorem posSemidef_singDiskMassPrecond (κ h : ℝ) (p : ℕ) (δ : ℝ) :
    (singDiskMassPrecond κ h p δ).PosSemidef :=
  posSemidef_spectralCirculant_of_eq_real
    (r := fun q ↦ let μ := (circulantEig (diskMassMatrix κ h p) q).re
      if δ ≤ |μ| then |κ|⁻¹ * (Real.sqrt μ)⁻¹ else 0)
    (fun _ ↦ by dsimp only; split_ifs <;> simp) fun q ↦ by
      dsimp only; split_ifs
      · positivity
      · exact le_rfl

private lemma spectralCirculant_one {p : ℕ} [NeZero p] :
    spectralCirculant (fun _ : Fin p ↦ (1 : ℂ)) = 1 := by
  rw [spectralCirculant_def, Matrix.diagonal_one, mul_one, unitaryDFT_mul_conjTranspose_self]

/-- Exact left-inverse cancellation `circulantInvPrecond C * C = 1` for every nonsingular
circulant matrix `C`. -/
theorem circulantInvPrecond_mul_self {p : ℕ} [NeZero p] {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) (hunit : IsUnit C) : circulantInvPrecond C * C = 1 := by
  have hne := hC.isUnit_iff_circulantEig_ne_zero.mp hunit
  conv_lhs => rw [circulantInvPrecond_def]; rhs; rw [hC.eq_spectralCirculant]
  rw [spectralCirculant_mul, show (fun q ↦ (circulantEig C q)⁻¹) * circulantEig C =
      fun _ ↦ (1 : ℂ) from funext fun q ↦ inv_mul_cancel₀ (hne q), spectralCirculant_one]

private lemma spectralCirculant_invSqrt_cancellations {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hpos : C.PosDef)
    {c : ℝ} (hc : c ≠ 0) :
    let P := spectralCirculant fun q ↦
      ((|c|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig C q).re : ℝ) : ℂ)⁻¹
    P * (((c : ℂ) ^ 2) • C) * P = 1 ∧
      P * P * (((c : ℂ) ^ 2) • C) = 1 ∧
      (((c : ℂ) ^ 2) • C) * (P * P) = 1 := by
  dsimp only
  let dP : Fin p → ℂ :=
    fun q ↦ ((|c|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig C q).re : ℝ) : ℂ)⁻¹
  have hsmul : ((c : ℂ) ^ 2) • C = spectralCirculant fun q ↦ (c : ℂ) ^ 2 * circulantEig C q := by
    have hsm : IsCirculantMatrix (((c : ℂ) ^ 2) • C) := by
      rcases (isCirculantMatrix_iff C).mp hC with ⟨v, rfl⟩
      exact (isCirculantMatrix_iff _).mpr ⟨((c : ℂ) ^ 2) • v, (Matrix.rowCirculant_smul _ _).symm⟩
    conv_lhs => rw [hsm.eq_spectralCirculant]
    congr 1; ext q; exact circulantEig_smul _ _ q
  have hpt : ∀ q : Fin p, dP q * dP q * ((c : ℂ) ^ 2 * circulantEig C q) = 1 := fun q ↦ by
    have hμ : 0 < (circulantEig C q).re := circulantEig_pos_of_posDef' hC hpos q
    have him : (circulantEig C q).im = 0 :=
      circulantEig_im_eq_zero_of_isHermitian hC hpos.isHermitian q
    have hEqC : circulantEig C q = ((circulantEig C q).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hc_abs : (|c| : ℝ) ≠ 0 := abs_ne_zero.mpr hc
    have hsq : Real.sqrt (circulantEig C q).re ^ 2 = (circulantEig C q).re := Real.sq_sqrt hμ.le
    have hreal : (|c|⁻¹ * (Real.sqrt (circulantEig C q).re)⁻¹) *
        (|c|⁻¹ * (Real.sqrt (circulantEig C q).re)⁻¹) * (c ^ 2 * (circulantEig C q).re) = 1 := by
      have hsr : Real.sqrt (circulantEig C q).re ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have hsq_c : |c| ^ 2 = c ^ 2 := sq_abs c
      field_simp [hc_abs, hsr]
      rw [hsq, hsq_c]
    have hrealC : (((|c|⁻¹ * (Real.sqrt (circulantEig C q).re)⁻¹) *
        (|c|⁻¹ * (Real.sqrt (circulantEig C q).re)⁻¹) *
        (c ^ 2 * (circulantEig C q).re) : ℝ) : ℂ) = 1 := by exact_mod_cast hreal
    rw [hEqC]
    simpa [dP, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] using hrealC
  rw [hsmul]
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralCirculant_mul, spectralCirculant_mul,
      show dP * (fun q ↦ (c : ℂ) ^ 2 * circulantEig C q) * dP = fun _ ↦ (1 : ℂ) from
        funext fun q ↦ by simpa [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hpt q,
      spectralCirculant_one]
  · rw [spectralCirculant_mul, spectralCirculant_mul,
      show dP * dP * (fun q ↦ (c : ℂ) ^ 2 * circulantEig C q) = fun _ ↦ (1 : ℂ) from
        funext fun q ↦ by simpa [Pi.mul_apply, mul_assoc] using hpt q,
      spectralCirculant_one]
  · rw [spectralCirculant_mul, spectralCirculant_mul,
      show (fun q ↦ (c : ℂ) ^ 2 * circulantEig C q) * (dP * dP) = fun _ ↦ (1 : ℂ) from
        funext fun q ↦ by simpa [Pi.mul_apply, mul_assoc, mul_comm] using hpt q,
      spectralCirculant_one]

/-- Exact two-sided cancellation for $\mathtt{P}_1$:
$\mathtt{P}_1 (\kappa^2 \mathtt{M}^{\mathrm{disk}}) \mathtt{P}_1 = I$. -/
theorem diskMassInvSqrtPrecond_mul_smul_diskMassMatrix_mul_self {κ h : ℝ} (hκ : κ ≠ 0)
    (hh : 0 < h) {p : ℕ} [NeZero p] :
    diskMassInvSqrtPrecond κ h p * (((κ : ℂ) ^ 2) • diskMassMatrix κ h p) *
      diskMassInvSqrtPrecond κ h p = 1 :=
  (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_diskMassMatrix hh p)
    (posDef_diskMassMatrix hκ hh p) hκ).1

/-- Exact left cancellation for $\mathtt{P}_1^2$:
$\mathtt{P}_1^2 (\kappa^2 \mathtt{M}^{\mathrm{disk}}) = I$. -/
theorem diskMassInvSqrtPrecond_sq_mul_smul_diskMassMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    diskMassInvSqrtPrecond κ h p * diskMassInvSqrtPrecond κ h p *
      (((κ : ℂ) ^ 2) • diskMassMatrix κ h p) = 1 :=
  (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_diskMassMatrix hh p)
    (posDef_diskMassMatrix hκ hh p) hκ).2.1

/-- Exact right cancellation for $\mathtt{P}_1^2$:
$(\kappa^2 \mathtt{M}^{\mathrm{disk}}) \mathtt{P}_1^2 = I$. -/
theorem smul_diskMassMatrix_mul_diskMassInvSqrtPrecond_sq {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (((κ : ℂ) ^ 2) • diskMassMatrix κ h p) *
      (diskMassInvSqrtPrecond κ h p * diskMassInvSqrtPrecond κ h p) = 1 :=
  (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_diskMassMatrix hh p)
    (posDef_diskMassMatrix hκ hh p) hκ).2.2

private lemma diskSystemInvSqrtPrecond_eq_one_scale (κ h : ℝ) (p : ℕ) :
    diskSystemInvSqrtPrecond κ h p = spectralCirculant fun q ↦
      ((|(1 : ℝ)|⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (circulantEig (diskSystemMatrix κ h p) q).re : ℝ) : ℂ)⁻¹ := by
  rw [diskSystemInvSqrtPrecond_def]; congr 1; ext q; simp

/-- Exact two-sided cancellation for $\mathtt{P}_2$:
$\mathtt{P}_2 \mathtt{SyS}^{\mathrm{disk}} \mathtt{P}_2 = I$. -/
theorem diskSystemInvSqrtPrecond_mul_diskSystemMatrix_mul_self {κ h : ℝ} (hκ : κ ≠ 0)
    (hh : 0 < h) {p : ℕ} [NeZero p] :
    diskSystemInvSqrtPrecond κ h p * diskSystemMatrix κ h p *
      diskSystemInvSqrtPrecond κ h p = 1 := by
  have h1 := (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_diskSystemMatrix hh p)
    (posDef_diskSystemMatrix hκ hh p) one_ne_zero).1
  rw [← diskSystemInvSqrtPrecond_eq_one_scale] at h1
  simpa using h1

/-- Exact left cancellation for $\mathtt{P}_2^2$:
$\mathtt{P}_2^2 \mathtt{SyS}^{\mathrm{disk}} = I$. -/
theorem diskSystemInvSqrtPrecond_sq_mul_diskSystemMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    diskSystemInvSqrtPrecond κ h p * diskSystemInvSqrtPrecond κ h p *
      diskSystemMatrix κ h p = 1 := by
  have h1 := (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_diskSystemMatrix hh p)
    (posDef_diskSystemMatrix hκ hh p) one_ne_zero).2.1
  rw [← diskSystemInvSqrtPrecond_eq_one_scale] at h1
  simpa using h1

/-- Exact right cancellation for $\mathtt{P}_2^2$:
$\mathtt{SyS}^{\mathrm{disk}} \mathtt{P}_2^2 = I$. -/
theorem diskSystemMatrix_mul_diskSystemInvSqrtPrecond_sq {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    diskSystemMatrix κ h p *
      (diskSystemInvSqrtPrecond κ h p * diskSystemInvSqrtPrecond κ h p) = 1 := by
  have h1 := (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_diskSystemMatrix hh p)
    (posDef_diskSystemMatrix hκ hh p) one_ne_zero).2.2
  rw [← diskSystemInvSqrtPrecond_eq_one_scale] at h1
  simpa using h1

/-- Exact two-sided cancellation for $\mathtt{P}_5$:
$\mathtt{P}_5 (\kappa^2 \mathtt{C}_{\mathrm{best}}) \mathtt{P}_5 = I$ whenever `A.PosDef`. -/
theorem bestCirculantMassPrecond_mul_smul_bestCirculant_mul_self {κ : ℝ} (hκ : κ ≠ 0)
    {p : ℕ} [NeZero p] {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef) :
    bestCirculantMassPrecond κ A * (((κ : ℂ) ^ 2) • bestCirculant A) *
      bestCirculantMassPrecond κ A = 1 :=
  (spectralCirculant_invSqrt_cancellations (isCirculantMatrix_bestCirculant A)
    (posDef_bestCirculant hA) hκ).1

/-- Two-sided preconditioning of $\kappa^2 \mathtt{M}^{\mathrm{disk}}$ by $\mathtt{P}_1$ achieves
optimal condition number `1`. -/
theorem l2CondNumber_twoSided_diskMassInvSqrtPrecond {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (diskMassInvSqrtPrecond κ h p * (((κ : ℂ) ^ 2) • diskMassMatrix κ h p) *
      diskMassInvSqrtPrecond κ h p).l2CondNumber = 1 := by
  rw [diskMassInvSqrtPrecond_mul_smul_diskMassMatrix_mul_self hκ hh, Matrix.l2CondNumber_one]

/-- Two-sided preconditioning of $\mathtt{SyS}^{\mathrm{disk}}$ by $\mathtt{P}_2$ achieves optimal
condition number `1`. -/
theorem l2CondNumber_twoSided_diskSystemInvSqrtPrecond {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (diskSystemInvSqrtPrecond κ h p * diskSystemMatrix κ h p *
      diskSystemInvSqrtPrecond κ h p).l2CondNumber = 1 := by
  rw [diskSystemInvSqrtPrecond_mul_diskSystemMatrix_mul_self hκ hh, Matrix.l2CondNumber_one]

private lemma l2CondNumber_spectralCirculant_invSqrt_sq {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hpos : C.PosDef)
    {c : ℝ} (hc : c ≠ 0) :
    (spectralCirculant fun q ↦
      ((|c|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (circulantEig C q).re : ℝ) : ℂ)⁻¹).l2CondNumber ^ 2 =
      C.l2CondNumber := by
  let μ : Fin p → ℝ := fun q ↦ (circulantEig C q).re
  let d : Fin p → ℂ := fun q ↦ ((|c|⁻¹ : ℝ) : ℂ) * ((Real.sqrt (μ q) : ℝ) : ℂ)⁻¹
  have hμ_pos : ∀ q : Fin p, 0 < μ q := fun q ↦ circulantEig_pos_of_posDef' hC hpos q
  have hnorm_C : ∀ q : Fin p, ‖circulantEig C q‖ = μ q := fun q ↦ by
    have him : (circulantEig C q).im = 0 :=
      circulantEig_im_eq_zero_of_isHermitian hC hpos.isHermitian q
    have hEq : circulantEig C q = (μ q : ℂ) := Complex.ext rfl (by simp [him])
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hμ_pos q)]
  have hnorm_d : ∀ q : Fin p, ‖d q‖ = |c|⁻¹ * (Real.sqrt (μ q))⁻¹ := fun q ↦ by
    dsimp [d]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (abs_pos.mpr hc)),
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hμ_pos q))]
  have hd_ne : ∀ q : Fin p, d q ≠ 0 := fun q ↦ by
    rw [← norm_ne_zero_iff, hnorm_d q]
    exact mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr hc))
      (inv_ne_zero (Real.sqrt_pos.mpr (hμ_pos q)).ne')
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hμ_pos q
  have hM_pos : 0 < M := lt_of_lt_of_le (hμ_pos 0) (Finset.le_sup' μ (Finset.mem_univ 0))
  obtain ⟨qmax, -, hqmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
  obtain ⟨qmin, -, hqmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ
  have hsup_d : Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖d q‖) =
      |c|⁻¹ * (Real.sqrt m)⁻¹ := by
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · rw [hnorm_d q]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr hm_pos)
          (Real.sqrt_le_sqrt (Finset.inf'_le μ (Finset.mem_univ q))))
        (inv_nonneg.mpr (abs_nonneg c))
    · have hle := Finset.le_sup' (fun q ↦ ‖d q‖) (Finset.mem_univ qmin)
      rwa [hnorm_d qmin, ← hqmin] at hle
  have hinf_d : Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖d q‖) =
      |c|⁻¹ * (Real.sqrt M)⁻¹ := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun q _ ↦ ?_)
    · have hle := Finset.inf'_le (fun q ↦ ‖d q‖) (Finset.mem_univ qmax)
      rwa [hnorm_d qmax, ← hqmax] at hle
    · rw [hnorm_d q]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (hμ_pos q))
          (Real.sqrt_le_sqrt (Finset.le_sup' μ (Finset.mem_univ q))))
        (inv_nonneg.mpr (abs_nonneg c))
  have hcond_C : C.l2CondNumber = M / m := by
    rw [hC.l2CondNumber_eq_div hpos.isUnit]; simp_rw [hnorm_C]; rfl
  rw [hcond_C]
  change (spectralCirculant d).l2CondNumber ^ 2 = M / m
  rw [l2CondNumber_spectralCirculant hd_ne, hsup_d, hinf_d]
  have hc_ne : |c|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hc)
  rw [mul_div_mul_left _ _ hc_ne, inv_div_inv, div_pow, Real.sq_sqrt hM_pos.le,
    Real.sq_sqrt hm_pos.le]

/-- Square-root condition-number identity for $\mathtt{P}_1$:
$\kappa_2(\mathtt{P}_1)^2 = \kappa_2(\mathtt{M}^{\mathrm{disk}})$. -/
theorem l2CondNumber_diskMassInvSqrtPrecond_sq {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (diskMassInvSqrtPrecond κ h p).l2CondNumber ^ 2 = (diskMassMatrix κ h p).l2CondNumber :=
  l2CondNumber_spectralCirculant_invSqrt_sq (isCirculantMatrix_diskMassMatrix hh p)
    (posDef_diskMassMatrix hκ hh p) hκ

/-- Scaling invariance for the inverse mass preconditioner:
$\kappa_2((\kappa^2 \mathtt{M}^{\mathrm{disk}})^{-1}) = \kappa_2(\mathtt{M}^{\mathrm{disk}})$. -/
theorem l2CondNumber_inv_smul_diskMassMatrix {κ h : ℝ} (hκ : κ ≠ 0) (p : ℕ) :
    ((((κ : ℂ) ^ 2) • diskMassMatrix κ h p)⁻¹).l2CondNumber =
      (diskMassMatrix κ h p).l2CondNumber := by
  rw [Matrix.l2CondNumber_inv,
    Matrix.l2CondNumber_smul_of_ne_zero _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ))]

/-- Whenever $\kappa_2(\mathtt{M}^{\mathrm{disk}}) > 1$, the square-root preconditioner
$\mathtt{P}_1$ is strictly better conditioned than
$(\kappa^2 \mathtt{M}^{\mathrm{disk}})^{-1}$. -/
theorem l2CondNumber_diskMassInvSqrtPrecond_lt_inv {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] (hgt : 1 < (diskMassMatrix κ h p).l2CondNumber) :
    (diskMassInvSqrtPrecond κ h p).l2CondNumber <
      ((((κ : ℂ) ^ 2) • diskMassMatrix κ h p)⁻¹).l2CondNumber := by
  rw [l2CondNumber_inv_smul_diskMassMatrix hκ p]
  set x : ℝ := (diskMassInvSqrtPrecond κ h p).l2CondNumber
  have hx0 : 0 ≤ x := Matrix.l2CondNumber_nonneg _
  have hsq : x ^ 2 = (diskMassMatrix κ h p).l2CondNumber :=
    l2CondNumber_diskMassInvSqrtPrecond_sq hκ hh
  have hx1 : 1 < x := by
    by_contra hle
    have hle' : x ≤ 1 := not_lt.mp hle
    have hsq_le : x ^ 2 ≤ 1 := by nlinarith
    linarith
  nlinarith

/-- Even though $\mathtt{P}_1$ takes the square root of the condition number,
$\kappa_2(\mathtt{P}_1) \to +\infty$ as $p \to \infty$. -/
theorem tendsto_l2CondNumber_diskMassInvSqrtPrecond_atTop {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) :
    Filter.Tendsto (fun p : ℕ ↦ (diskMassInvSqrtPrecond κ h p).l2CondNumber)
      Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max B 0 ^ 2, fun x hx ↦ ?_⟩
    calc B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  refine (hsqrt.comp (tendsto_l2CondNumber_diskMassMatrix_atTop hκ hh)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  have : NeZero p := ⟨by omega⟩
  dsimp only [Function.comp_def]
  rw [← l2CondNumber_diskMassInvSqrtPrecond_sq hκ hh (p := p),
    Real.sqrt_sq (Matrix.l2CondNumber_nonneg _)]

/-- Square-root condition-number identity for $\mathtt{P}_2$:
$\kappa_2(\mathtt{P}_2)^2 = \kappa_2(\mathtt{SyS}^{\mathrm{disk}})$. -/
theorem l2CondNumber_diskSystemInvSqrtPrecond_sq {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (diskSystemInvSqrtPrecond κ h p).l2CondNumber ^ 2 =
      (diskSystemMatrix κ h p).l2CondNumber := by
  rw [diskSystemInvSqrtPrecond_eq_one_scale]
  exact l2CondNumber_spectralCirculant_invSqrt_sq (isCirculantMatrix_diskSystemMatrix hh p)
    (posDef_diskSystemMatrix hκ hh p) one_ne_zero

/-- For any tolerance `δ ≤ 1`, the regularized preconditioner $\mathtt{P}_6$ has Euclidean
operator norm bounded above by that of $\mathtt{P}_1$. -/
theorem norm_regDiskMassPrecond_le_diskMassInvSqrtPrecond {κ h δ : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    (hδ1 : δ ≤ 1) {p : ℕ} [NeZero p] :
    ‖regDiskMassPrecond κ h p δ‖ ≤ ‖diskMassInvSqrtPrecond κ h p‖ := by
  rw [regDiskMassPrecond_def, diskMassInvSqrtPrecond_def, l2_opNorm_spectralCirculant,
    l2_opNorm_spectralCirculant]
  refine Finset.sup'_le _ _ fun q _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup' (fun r ↦ ‖((|κ|⁻¹ : ℝ) : ℂ) *
    ((Real.sqrt (circulantEig (diskMassMatrix κ h p) r).re : ℝ) : ℂ)⁻¹‖) (Finset.mem_univ q))
  set μ : ℝ := (circulantEig (diskMassMatrix κ h p) q).re
  have hμ_pos : 0 < μ := circulantEig_diskMassMatrix_pos hκ hh q
  by_cases hlt : δ < |μ|
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, Real.sqrt_one, Complex.ofReal_one, inv_one, mul_one]
    have hμ_le_one : μ ≤ 1 := by
      have habs : |μ| ≤ δ := not_lt.mp hlt
      rw [abs_of_pos hμ_pos] at habs
      exact habs.trans hδ1
    have hsqrt_le : Real.sqrt μ ≤ 1 := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hμ_le_one
    have h1_le_inv : 1 ≤ (Real.sqrt μ)⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.mpr hμ_pos)).mpr hsqrt_le
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (abs_pos.mpr hκ)),
      abs_of_pos (Real.sqrt_pos.mpr hμ_pos)]
    exact le_mul_of_one_le_right (inv_nonneg.mpr (abs_nonneg κ)) h1_le_inv

/-- Whenever some discrete Fourier eigenvalue of `diskMassMatrix κ h p` has magnitude strictly
less than `δ`, the thresholded preconditioner $\mathtt{P}_7$ is singular and has a nonzero kernel
vector. -/
theorem not_isUnit_singDiskMassPrecond_of_lt {κ h δ : ℝ} {p : ℕ}
    (hex : ∃ q : Fin p, |(circulantEig (diskMassMatrix κ h p) q).re| < δ) :
    ¬ IsUnit (singDiskMassPrecond κ h p δ) ∧
      ∃ v : Fin p → ℂ, v ≠ 0 ∧ singDiskMassPrecond κ h p δ *ᵥ v = 0 := by
  obtain ⟨q, hq⟩ := hex
  have : NeZero p := ⟨q.pos.ne'⟩
  have heig0 : circulantEig (singDiskMassPrecond κ h p δ) q = 0 := by
    rw [circulantEig_singDiskMassPrecond]
    exact ite_eq_right_iff.mpr fun hge ↦ False.elim (not_lt_of_ge hge hq)
  refine ⟨?_, circulantEigvec q, ?_, ?_⟩
  · intro hunit
    exact (isCirculantMatrix_singDiskMassPrecond κ h p δ).isUnit_iff_circulantEig_ne_zero.mp
      hunit q heig0
  · intro h0
    have h := congrFun h0 ⟨0, q.pos⟩
    simp [circulantEigvec_apply] at h
  · rw [(isCirculantMatrix_singDiskMassPrecond κ h p δ).mulVec_circulantEigvec q, heig0,
      zero_smul]

/-- At the benchmark parameters $\kappa = 0.2 \pi$, $h = 0.1$, $p = 10$, $\delta = 10^{-10}$, the
Nyquist eigenvalue of $\mathtt{M}^{\mathrm{disk}}$ falls strictly below $\delta$, so
$\mathtt{P}_7$ is singular with a nontrivial kernel. -/
theorem not_isUnit_singDiskMassPrecond_benchmark :
    ¬ IsUnit (singDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10) ∧
      ∃ v : Fin 10 → ℂ, v ≠ 0 ∧
        singDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10 *ᵥ v = 0 := by
  refine not_isUnit_singDiskMassPrecond_of_lt ⟨⟨5, by decide⟩, ?_⟩
  let κ : ℝ := 0.2 * Real.pi
  let h : ℝ := 0.1
  have hh : 0 < h := by norm_num [h]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hkh_pos : 0 < κ * h := by dsimp [κ, h]; positivity
  have hkh_lt : |κ * h| < 2 / 25 := by rw [abs_of_pos hkh_pos]; dsimp [κ, h]; linarith
  have hkh_sq_lt : |κ * h| ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_abs]
    exact hkh_lt.le.trans (by norm_num)
  have hexp_lt : Real.exp (|κ * h| ^ 2) < 3 :=
    (Real.exp_le_exp.mpr hkh_sq_lt).trans_lt (by linarith [Real.exp_one_lt_d9])
  have hbound := norm_circulantEig_diskMassMatrix_half_le (κ := κ) hh (p := 10)
  have hre_le : |(circulantEig (diskMassMatrix κ h 10) ⟨5, by decide⟩).re| ≤
      ‖circulantEig (diskMassMatrix κ h 10) ⟨5, by decide⟩‖ := Complex.abs_re_le_norm _
  have hpref : 2 * Real.pi * h * (10 : ℝ) * (1 + 2 * Real.exp (|κ * h| ^ 2)) ≤ 56 := by
    have h1 : 2 * Real.pi * h * (10 : ℝ) < 8 := by dsimp [h]; linarith
    have h2 : 1 + 2 * Real.exp (|κ * h| ^ 2) < 7 := by linarith
    have h1_nn : 0 ≤ 2 * Real.pi * h * (10 : ℝ) := by dsimp [h]; positivity
    have h2_nn : 0 ≤ 1 + 2 * Real.exp (|κ * h| ^ 2) := by positivity
    nlinarith
  have hpow_le : |κ * h| ^ 10 / ((10 : ℕ).factorial : ℝ) ≤
      (2 / 25 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hkh_lt.le 10) (by positivity)
  have hnum : (56 : ℝ) * ((2 / 25 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) < 1e-10 := by
    norm_num [Nat.factorial]
  calc |(circulantEig (diskMassMatrix κ h 10) ⟨5, by decide⟩).re|
      ≤ ‖circulantEig (diskMassMatrix κ h 10) ⟨5, by decide⟩‖ := hre_le
    _ ≤ 2 * Real.pi * h * (10 : ℝ) * (1 + 2 * Real.exp (|κ * h| ^ 2)) *
          (|κ * h| ^ 10 / ((10 : ℕ).factorial : ℝ)) := by simpa using hbound
    _ ≤ 56 * ((2 / 25 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) :=
        mul_le_mul hpref hpow_le (by positivity) (by norm_num)
    _ < 1e-10 := hnum

/-- Refutation of the literal $\kappa$-prefactor formulas for $\mathtt{P}_1$ and $\mathtt{P}_6$:
at $\kappa = 2, h = 1, p = 1$ the literal two-sided preconditioned mass matrix is $16 I \neq I$,
and at $\kappa = -1, h = 1, p = 1$ neither literal $\mathtt{P}_1$ nor literal $\mathtt{P}_6$ (for
any $\delta \in \mathbb{R}$) is strictly positive definite. -/
theorem erratum_eq_P1P2_kappa_scaling :
    let P1_lit : ℝ → ℝ → ∀ p : ℕ, Matrix (Fin p) (Fin p) ℂ :=
      fun κ h p ↦ spectralCirculant fun q ↦
        (κ : ℂ) * ((Real.sqrt (circulantEig (diskMassMatrix κ h p) q).re : ℝ) : ℂ)⁻¹
    let P6_lit : ℝ → ℝ → ∀ p : ℕ, ℝ → Matrix (Fin p) (Fin p) ℂ :=
      fun κ h p δ ↦ spectralCirculant fun q ↦
        let μ := (circulantEig (diskMassMatrix κ h p) q).re
        (κ : ℂ) * ((Real.sqrt (if δ < |μ| then μ else 1) : ℝ) : ℂ)⁻¹
    P1_lit 2 1 1 * (((2 : ℝ) : ℂ) ^ 2 • diskMassMatrix 2 1 1) * P1_lit 2 1 1 =
        (16 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      P1_lit 2 1 1 * (((2 : ℝ) : ℂ) ^ 2 • diskMassMatrix 2 1 1) * P1_lit 2 1 1 ≠ 1 ∧
      ¬ (P1_lit (-1) 1 1).PosDef ∧
      ∀ δ : ℝ, ¬ (P6_lit (-1) 1 1 δ).PosDef := by
  dsimp only
  have hM_eig : ∀ (κ : ℝ) (q : Fin 1),
      circulantEig (diskMassMatrix κ 1 1) q = ((2 * Real.pi : ℝ) : ℂ) := fun κ q ↦ by
    have hq : q = 0 := Subsingleton.elim q 0
    subst hq
    rw [circulantEig_diskMassMatrix one_pos 0]
    simp [diskMassGenFun_def, dirAngle_zero]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
  have hP1_prod :
      (spectralCirculant fun q : Fin 1 ↦
          ((2 : ℝ) : ℂ) * ((Real.sqrt (circulantEig (diskMassMatrix 2 1 1) q).re : ℝ) : ℂ)⁻¹) *
        (((2 : ℝ) : ℂ) ^ 2 • diskMassMatrix 2 1 1) *
        (spectralCirculant fun q : Fin 1 ↦
          ((2 : ℝ) : ℂ) * ((Real.sqrt (circulantEig (diskMassMatrix 2 1 1) q).re : ℝ) : ℂ)⁻¹) =
        (16 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hsmul : (((2 : ℝ) : ℂ) ^ 2 • diskMassMatrix 2 1 1) =
        spectralCirculant fun _ : Fin 1 ↦ (4 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
      have hC : IsCirculantMatrix (((2 : ℝ) : ℂ) ^ 2 • diskMassMatrix 2 1 1) := by
        rcases (isCirculantMatrix_iff _).mp (isCirculantMatrix_diskMassMatrix (κ := 2) one_pos 1)
          with ⟨v, hv⟩
        exact (isCirculantMatrix_iff _).mpr
          ⟨(((2 : ℝ) : ℂ) ^ 2) • v, by rw [hv, Matrix.rowCirculant_smul]⟩
      conv_lhs => rw [hC.eq_spectralCirculant]
      congr 1; ext q; rw [circulantEig_smul, hM_eig 2 q]; norm_num
    rw [hsmul, spectralCirculant_mul, spectralCirculant_mul]
    have hconst : (spectralCirculant fun _ : Fin 1 ↦ (16 : ℂ)) =
        (16 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [spectralCirculant_def, show Matrix.diagonal (fun _ : Fin 1 ↦ (16 : ℂ)) =
          (16 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by ext i j; fin_cases i; fin_cases j; simp,
        Matrix.mul_smul, Matrix.smul_mul, mul_one, unitaryDFT_mul_conjTranspose_self]
    rw [← hconst]
    congr 1; ext q
    simp only [Pi.mul_apply, hM_eig 2 q, Complex.ofReal_re]
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = ((2 * Real.pi : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt h2pi_pos.le
    have hsr : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    field_simp [hsr]
    rw [← hsq]; norm_num; ring
  have h16_ne : (16 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) h
    norm_num at h00
  have hneg_not_posDef : ∀ (r : ℝ), r < 0 →
      ¬ (spectralCirculant fun _ : Fin 1 ↦ (r : ℂ)).PosDef := fun r hr hpd ↦ by
    have hv : (fun _ : Fin 1 ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; norm_num at this
    have hquad := hpd.dotProduct_mulVec_pos hv
    rw [spectralCirculant_quadForm_ofReal, Complex.zero_lt_real] at hquad
    have hterm : r * ‖((unitaryDFT 1)ᴴ *ᵥ fun _ : Fin 1 ↦ (1 : ℂ)) 0‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg _)
    simp only [Fin.sum_univ_one] at hquad
    linarith
  refine ⟨hP1_prod, hP1_prod ▸ h16_ne, ?_, ?_⟩
  · have hEq : (spectralCirculant fun q : Fin 1 ↦
        ((-1 : ℝ) : ℂ) *
          ((Real.sqrt (circulantEig (diskMassMatrix (-1) 1 1) q).re : ℝ) : ℂ)⁻¹) =
        spectralCirculant fun _ : Fin 1 ↦ ((-(Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
      congr 1; ext q; simp [hM_eig (-1) q]
    rw [hEq]
    exact hneg_not_posDef _ (neg_lt_zero.mpr (inv_pos.mpr hsqrt_pos))
  · intro δ
    set c : ℝ := if δ < |2 * Real.pi| then 2 * Real.pi else 1
    have hc_pos : 0 < c := by dsimp [c]; split_ifs; exacts [h2pi_pos, one_pos]
    have hEq : (spectralCirculant fun q : Fin 1 ↦
        let μ := (circulantEig (diskMassMatrix (-1) 1 1) q).re
        ((-1 : ℝ) : ℂ) * ((Real.sqrt (if δ < |μ| then μ else 1) : ℝ) : ℂ)⁻¹) =
        spectralCirculant fun _ : Fin 1 ↦ ((-(Real.sqrt c)⁻¹ : ℝ) : ℂ) := by
      congr 1; ext q; simp [c, hM_eig (-1) q]
    rw [hEq]
    exact hneg_not_posDef _ (neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hc_pos)))

end Papers.arxiv_2509_14500
