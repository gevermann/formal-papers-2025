module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Normal

/-!
# Generalized Characteristic Modes in the Method of Moments

This module formalizes the matrix algebraic and spectral theory of lossless and lossy
characteristic mode analysis (CMA) in the method-of-moments (MoM) discretization of
conducting surfaces (`arXiv:2502.03985v1`, Section II).

Given real symmetric $N \times N$ resistance and reactance matrices $R_0$ and $X_0$ forming the
complex impedance matrix $Z = R_0 + \mathrm{i} X_0$, the lossless characteristic modes satisfy the
real generalized eigenvalue problem $X_0 I_n = \lambda_n R_0 I_n$. Adding a real symmetric
material resistivity matrix $R_\rho$ yields the complex-symmetric generalized eigenvalue problem
$(X_0 - \mathrm{i} R_\rho) I_n = \xi_n R_0 I_n$, whose characteristic numbers decompose via
Hermitian Rayleigh quotients into modal reactance ratios and modal dissipation factors
$\xi_n = \lambda_n - \mathrm{i} \delta_n$.

## Main declarations

* `Papers.arxiv_2502_03985.impedanceMatrix`: the complex MoM impedance matrix
  $Z = R_0 + \mathrm{i} X_0$.
* `Papers.arxiv_2502_03985.lossySystemMatrix`: the complex left-hand matrix
  $X_0 - \mathrm{i} R_\rho$ of the lossy CMA generalized eigenvalue problem.
* `Papers.arxiv_2502_03985.IsCapacitiveMode`, `Papers.arxiv_2502_03985.IsInductiveMode`,
  `Papers.arxiv_2502_03985.IsResonantMode`: modal reactive sign classification ($\lambda < 0$,
  $\lambda > 0$, $\lambda = 0$) and trichotomy
  `Papers.arxiv_2502_03985.isCapacitiveMode_or_isResonantMode_or_isInductiveMode`.
* `Papers.arxiv_2502_03985.IsLosslessCMAMode`, `Papers.arxiv_2502_03985.IsLossyCMAMode`:
  lossless and lossy generalized eigenmode predicates, connected at $R_\rho = 0$ by
  `Papers.arxiv_2502_03985.IsLosslessCMAMode.isLossyCMAMode`.
* `Papers.arxiv_2502_03985.hermitianForm`, `Papers.arxiv_2502_03985.realHermitianQuad`,
  `Papers.arxiv_2502_03985.modalReactanceRatio`,
  `Papers.arxiv_2502_03985.modalDissipationFactor`:
  Hermitian sesquilinear forms, quadratic forms, and normalized Rayleigh quotients induced by real
  matrices on $\mathbb{C}^n$.
* `Papers.arxiv_2502_03985.im_eq_zero_of_complex_mulVec_eq_smul`,
  `Papers.arxiv_2502_03985.IsLosslessCMAMode.lam_eq_rayleigh`,
  `Papers.arxiv_2502_03985.exists_orthonormal_losslessCMAMode_basis`: reality of lossless
  generalized eigenvalues, Rayleigh quotient formula, and existence of a complete $R_0$-orthonormal
  real basis of lossless characteristic modes for positive-definite $R_0$ and symmetric $X_0$.
* `IsLossyCMAMode.xi_eq_modalReactanceRatio_sub_I_mul_modalDissipationFactor` and
  `Papers.arxiv_2502_03985.modalDissipationFactor_nonneg`: Rayleigh quotient decomposition
  $\xi_n = \lambda_n - \mathrm{i} \delta_n$ and nonnegativity $\delta_n \ge 0$ under positive
  semidefinite $R_\rho$.
* `Papers.arxiv_2502_03985.hermitian_lossySystemMatrix_ortho_of_R0_orthonormal`,
  `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_R0_eq_zero_of_ne`,
  `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_lossySystemMatrix_eq_zero_of_ne`,
  `Papers.arxiv_2502_03985.IsLosslessCMAMode.dotProduct_R0_eq_neg_of_rhs_add`,
  `Papers.arxiv_2502_03985.exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute`:
  conditional Hermitian system-matrix orthogonality, unconditional unconjugated transpose
  orthogonality for distinct complex-symmetric lossy modes, failure of $R_0$-orthogonality when
  $R_\rho$ is placed on the right-hand side $X_0 I_n = \lambda_n (R_0 + R_\rho) I_n$
  (`Papers.arxiv_2502_03985.exists_posDef_rhs_add_losslessCMAMode_dotProduct_R0_ne_zero`), and the
  exact commutation criterion $X_0 R_0^{-1} R_\rho = R_\rho R_0^{-1} X_0$ for existence of a
  Hermitian $R_0$-orthonormal basis of lossy characteristic modes (with explicit $2 \times 2$
  positive-definite noncommuting counterexamples
  `Papers.arxiv_2502_03985.exists_posDef_lossyCMAMode_hermitianForm_ne_zero`,
  `Papers.arxiv_2502_03985.exists_posDef_lossyCMAMode_hermitianForm_lossySystemMatrix_ne_zero`,
  and `Papers.arxiv_2502_03985.exists_posDef_not_orthonormal_lossyCMAMode_basis`).

## Source correspondence

* Section II, `\label{eq:impedance matrix}`:
  `Papers.arxiv_2502_03985.impedanceMatrix`, `Papers.arxiv_2502_03985.isSymm_impedanceMatrix`.
* Section II, `\label{eq:CMA}`: `Papers.arxiv_2502_03985.IsLosslessCMAMode`,
  `Papers.arxiv_2502_03985.IsCapacitiveMode`, `Papers.arxiv_2502_03985.IsInductiveMode`,
  `Papers.arxiv_2502_03985.IsResonantMode`,
  `Papers.arxiv_2502_03985.im_eq_zero_of_complex_mulVec_eq_smul`,
  `Papers.arxiv_2502_03985.IsLosslessCMAMode.lam_eq_rayleigh`,
  `Papers.arxiv_2502_03985.exists_orthonormal_losslessCMAMode_basis`.
* Section II, `\label{eq:lossy CMA}`: `Papers.arxiv_2502_03985.lossySystemMatrix`,
  `Papers.arxiv_2502_03985.IsLossyCMAMode`,
  `Papers.arxiv_2502_03985.IsLosslessCMAMode.isLossyCMAMode`.
* Section II, Eqs. (4)–(5) (`main.tex`, ll. 558–561) and Footnote 1 (`main.tex`, l. 562):
  `Papers.arxiv_2502_03985.hermitian_lossySystemMatrix_ortho_of_R0_orthonormal`,
  `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_R0_eq_zero_of_ne`,
  `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_lossySystemMatrix_eq_zero_of_ne`,
  `Papers.arxiv_2502_03985.IsLosslessCMAMode.dotProduct_R0_eq_neg_of_rhs_add`,
  `Papers.arxiv_2502_03985.exists_posDef_rhs_add_losslessCMAMode_dotProduct_R0_ne_zero`,
  `Papers.arxiv_2502_03985.exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute`.
* Section II, `\label{eq:Xi}`:
  `Papers.arxiv_2502_03985.modalReactanceRatio`,
  `Papers.arxiv_2502_03985.modalDissipationFactor`,
  `IsLossyCMAMode.xi_eq_modalReactanceRatio_sub_I_mul_modalDissipationFactor`,
  `Papers.arxiv_2502_03985.modalDissipationFactor_nonneg`.

## Formalization Notes

* Section II, displayed orthogonality equations Eqs. (4)–(5) (`main.tex`, ll. 558–561,
  `arXiv:2502.03985v1`): the text writes Hermitian conjugate-transpose orthogonality
  $I_m^\mathrm{H} R_0 I_n = \delta_{mn}$ and
  $I_m^\mathrm{H} (X_0 - \mathrm{i} R_\rho) I_n = \xi_n \delta_{mn}$ for general complex eigenmodes
  of $(X_0 - \mathrm{i} R_\rho) I_n = \xi_n R_0 I_n$. Because $X_0 - \mathrm{i} R_\rho$ is complex
  symmetric rather than Hermitian when $R_\rho \ne 0$, distinct eigenmodes satisfy the unconjugated
  transpose orthogonality $I_m^\mathrm{T} R_0 I_n = 0$ and
  $I_m^\mathrm{T} (X_0 - \mathrm{i} R_\rho) I_n = 0$
  (`Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_R0_eq_zero_of_ne` and
  `Papers.arxiv_2502_03985.IsLossyCMAMode.dotProduct_lossySystemMatrix_eq_zero_of_ne`, matching
  the transpose form used in Section III of the source), while a Hermitian $R_0$-orthonormal
  eigenbasis exists if and only if $X_0 R_0^{-1} R_\rho = R_\rho R_0^{-1} X_0$
  (`Papers.arxiv_2502_03985.exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute`), refuted
  for both Eqs. (4) and (5) on a common $2 \times 2$ positive-definite witness by
  `Papers.arxiv_2502_03985.exists_posDef_lossyCMAMode_hermitianForm_ne_zero` and
  `Papers.arxiv_2502_03985.exists_posDef_lossyCMAMode_hermitianForm_lossySystemMatrix_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_03985

open Matrix

/-! ### Impedance Matrix and Lossy System Matrix -/

section Matrices

variable {n : Type*}

/-- If `A` is real symmetric, then `A.map Complex.ofReal` is Hermitian. -/
private lemma isHermitian_map_ofReal {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply j i]

/-- The complex method-of-moments impedance matrix $Z = R_0 + \mathrm{i} X_0$ assembled from real
resistance matrix `R₀` and reactance matrix `X₀`. -/
def impedanceMatrix (R₀ X₀ : Matrix n n ℝ) : Matrix n n ℂ :=
  R₀.map Complex.ofReal + Complex.I • X₀.map Complex.ofReal

/-- Unfolding identity for `impedanceMatrix`. -/
theorem impedanceMatrix_def (R₀ X₀ : Matrix n n ℝ) :
    impedanceMatrix R₀ X₀ = R₀.map Complex.ofReal + Complex.I • X₀.map Complex.ofReal := by
  rfl

@[simp, grind =]
theorem impedanceMatrix_apply (R₀ X₀ : Matrix n n ℝ) (i j : n) :
    impedanceMatrix R₀ X₀ i j = (R₀ i j : ℂ) + Complex.I * (X₀ i j : ℂ) := by
  rfl

/-- Real part of an entry of `impedanceMatrix R₀ X₀`. -/
@[grind =]
theorem impedanceMatrix_apply_re (R₀ X₀ : Matrix n n ℝ) (i j : n) :
    (impedanceMatrix R₀ X₀ i j).re = R₀ i j := by
  simp [impedanceMatrix_apply]

/-- Imaginary part of an entry of `impedanceMatrix R₀ X₀`. -/
@[grind =]
theorem impedanceMatrix_apply_im (R₀ X₀ : Matrix n n ℝ) (i j : n) :
    (impedanceMatrix R₀ X₀ i j).im = X₀ i j := by
  simp [impedanceMatrix_apply]

@[simp]
theorem transpose_impedanceMatrix (R₀ X₀ : Matrix n n ℝ) :
    (impedanceMatrix R₀ X₀)ᵀ = impedanceMatrix R₀ᵀ X₀ᵀ := by
  ext i j
  simp

/-- If `R₀` and `X₀` are real symmetric matrices, then `impedanceMatrix R₀ X₀` is complex
symmetric (`Zᵀ = Z`). -/
theorem isSymm_impedanceMatrix {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) :
    (impedanceMatrix R₀ X₀).IsSymm := by
  rw [IsSymm, transpose_impedanceMatrix, hR₀.eq, hX₀.eq]

/-- Conjugate transpose of `impedanceMatrix R₀ X₀` for real symmetric `R₀` and `X₀`. -/
theorem conjTranspose_impedanceMatrix {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) :
    (impedanceMatrix R₀ X₀)ᴴ = R₀.map Complex.ofReal - Complex.I • X₀.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply, impedanceMatrix_apply, hR₀.apply j i, hX₀.apply j i, sub_eq_add_neg]

/-- The complex left-hand system matrix $X_0 - \mathrm{i} R_\rho$ of the lossy characteristic mode
generalized eigenvalue problem, formed from reactance matrix `X₀` and material resistivity matrix
`Rρ`. -/
def lossySystemMatrix (X₀ Rρ : Matrix n n ℝ) : Matrix n n ℂ :=
  X₀.map Complex.ofReal - Complex.I • Rρ.map Complex.ofReal

/-- Unfolding identity for `lossySystemMatrix`. -/
theorem lossySystemMatrix_def (X₀ Rρ : Matrix n n ℝ) :
    lossySystemMatrix X₀ Rρ = X₀.map Complex.ofReal - Complex.I • Rρ.map Complex.ofReal := by
  rfl

@[simp, grind =]
theorem lossySystemMatrix_apply (X₀ Rρ : Matrix n n ℝ) (i j : n) :
    lossySystemMatrix X₀ Rρ i j = (X₀ i j : ℂ) - Complex.I * (Rρ i j : ℂ) := by
  rfl

/-- Real part of an entry of `lossySystemMatrix X₀ Rρ`. -/
@[grind =]
theorem lossySystemMatrix_apply_re (X₀ Rρ : Matrix n n ℝ) (i j : n) :
    (lossySystemMatrix X₀ Rρ i j).re = X₀ i j := by
  simp [lossySystemMatrix_apply]

/-- Imaginary part of an entry of `lossySystemMatrix X₀ Rρ`. -/
@[grind =]
theorem lossySystemMatrix_apply_im (X₀ Rρ : Matrix n n ℝ) (i j : n) :
    (lossySystemMatrix X₀ Rρ i j).im = -Rρ i j := by
  simp [lossySystemMatrix_apply]

@[simp]
theorem transpose_lossySystemMatrix (X₀ Rρ : Matrix n n ℝ) :
    (lossySystemMatrix X₀ Rρ)ᵀ = lossySystemMatrix X₀ᵀ Rρᵀ := by
  ext i j
  simp

/-- If `X₀` and `Rρ` are real symmetric matrices, then `lossySystemMatrix X₀ Rρ` is complex
symmetric (`(X₀ - i Rρ)ᵀ = X₀ - i Rρ`). -/
theorem isSymm_lossySystemMatrix {X₀ Rρ : Matrix n n ℝ} (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) :
    (lossySystemMatrix X₀ Rρ).IsSymm := by
  rw [IsSymm, transpose_lossySystemMatrix, hX₀.eq, hRρ.eq]

/-- Conjugate transpose of `lossySystemMatrix X₀ Rρ` when `X₀` and `Rρ` are real symmetric:
`(X₀ - i Rρ)ᴴ = X₀ + i Rρ`. -/
theorem conjTranspose_lossySystemMatrix {X₀ Rρ : Matrix n n ℝ}
    (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) :
    (lossySystemMatrix X₀ Rρ)ᴴ = X₀.map Complex.ofReal + Complex.I • Rρ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply, lossySystemMatrix_apply, hX₀.apply j i, hRρ.apply j i]

@[simp, grind =]
theorem lossySystemMatrix_zero_right (X₀ : Matrix n n ℝ) :
    lossySystemMatrix X₀ 0 = X₀.map Complex.ofReal := by
  ext i j
  simp

/-- Multiplying the complex matrix `impedanceMatrix Rρ X₀ = Rρ + i X₀` by `-i` yields
`lossySystemMatrix X₀ Rρ = X₀ - i Rρ`. -/
theorem neg_I_smul_impedanceMatrix_swap (Rρ X₀ : Matrix n n ℝ) :
    (-Complex.I) • impedanceMatrix Rρ X₀ = lossySystemMatrix X₀ Rρ := by
  ext i j
  apply Complex.ext <;> simp [Matrix.smul_apply, impedanceMatrix_apply, lossySystemMatrix_apply]

end Matrices

/-! ### Modal Reactive Classification -/

section Classification

/-- A characteristic mode with real modal reactance parameter `lam` is capacitive when `lam < 0`
(net electric stored energy exceeds magnetic stored energy). -/
def IsCapacitiveMode (lam : ℝ) : Prop :=
  lam < 0

/-- Unfolding identity for `IsCapacitiveMode`. -/
theorem isCapacitiveMode_def (lam : ℝ) : IsCapacitiveMode lam = (lam < 0) := by
  rfl

@[simp, grind =]
theorem isCapacitiveMode_iff {lam : ℝ} : IsCapacitiveMode lam ↔ lam < 0 := by
  rfl

/-- A characteristic mode with real modal reactance parameter `lam` is inductive when `0 < lam`
(net magnetic stored energy exceeds electric stored energy). -/
def IsInductiveMode (lam : ℝ) : Prop :=
  0 < lam

/-- Unfolding identity for `IsInductiveMode`. -/
theorem isInductiveMode_def (lam : ℝ) : IsInductiveMode lam = (0 < lam) := by
  rfl

@[simp, grind =]
theorem isInductiveMode_iff {lam : ℝ} : IsInductiveMode lam ↔ 0 < lam := by
  rfl

/-- A characteristic mode with real modal reactance parameter `lam` is externally resonant when
`lam = 0`. -/
def IsResonantMode (lam : ℝ) : Prop :=
  lam = 0

/-- Unfolding identity for `IsResonantMode`. -/
theorem isResonantMode_def (lam : ℝ) : IsResonantMode lam = (lam = 0) := by
  rfl

@[simp, grind =]
theorem isResonantMode_iff {lam : ℝ} : IsResonantMode lam ↔ lam = 0 := by
  rfl

/-- Every real characteristic number `lam` is capacitive (`lam < 0`), resonant (`lam = 0`), or
inductive (`0 < lam`). -/
theorem isCapacitiveMode_or_isResonantMode_or_isInductiveMode (lam : ℝ) :
    IsCapacitiveMode lam ∨ IsResonantMode lam ∨ IsInductiveMode lam := by
  simp only [isCapacitiveMode_iff, isResonantMode_iff, isInductiveMode_iff]
  exact lt_trichotomy lam 0

/-- A capacitive mode is not resonant. -/
theorem IsCapacitiveMode.not_isResonantMode {lam : ℝ} (h : IsCapacitiveMode lam) :
    ¬ IsResonantMode lam := by
  rw [isCapacitiveMode_iff] at h
  rw [isResonantMode_iff]
  exact h.ne

/-- A capacitive mode is not inductive. -/
theorem IsCapacitiveMode.not_isInductiveMode {lam : ℝ} (h : IsCapacitiveMode lam) :
    ¬ IsInductiveMode lam := by
  rw [isCapacitiveMode_iff] at h
  rw [isInductiveMode_iff]
  exact asymm h

/-- A resonant mode is not inductive. -/
theorem IsResonantMode.not_isInductiveMode {lam : ℝ} (h : IsResonantMode lam) :
    ¬ IsInductiveMode lam := by
  rw [isResonantMode_iff] at h
  simp [h]

end Classification

/-! ### Lossless and Lossy CMA Mode Predicates -/

section ModePredicates

variable {n : Type*} [Fintype n]

/-- `IsLosslessCMAMode R₀ X₀ lam I` states that `I` is a nonzero real characteristic current
satisfying the lossless generalized eigenvalue equation $X_0 I = \lambda R_0 I$. -/
def IsLosslessCMAMode (R₀ X₀ : Matrix n n ℝ) (lam : ℝ) (I : n → ℝ) : Prop :=
  I ≠ 0 ∧ X₀ *ᵥ I = lam • (R₀ *ᵥ I)

/-- Unfolding identity for `IsLosslessCMAMode`. -/
theorem isLosslessCMAMode_def (R₀ X₀ : Matrix n n ℝ) (lam : ℝ) (I : n → ℝ) :
    IsLosslessCMAMode R₀ X₀ lam I = (I ≠ 0 ∧ X₀ *ᵥ I = lam • (R₀ *ᵥ I)) := by
  rfl

@[simp, grind =]
theorem isLosslessCMAMode_iff {R₀ X₀ : Matrix n n ℝ} {lam : ℝ} {I : n → ℝ} :
    IsLosslessCMAMode R₀ X₀ lam I ↔ I ≠ 0 ∧ X₀ *ᵥ I = lam • (R₀ *ᵥ I) := by
  rfl

/-- A lossless CMA mode current is nonzero. -/
theorem IsLosslessCMAMode.ne_zero {R₀ X₀ : Matrix n n ℝ} {lam : ℝ} {I : n → ℝ}
    (h : IsLosslessCMAMode R₀ X₀ lam I) : I ≠ 0 :=
  (isLosslessCMAMode_iff.mp h).1

/-- Generalized eigenvalue equation $X_0 I = \lambda R_0 I$ of a lossless CMA mode. -/
theorem IsLosslessCMAMode.mulVec_eq {R₀ X₀ : Matrix n n ℝ} {lam : ℝ} {I : n → ℝ}
    (h : IsLosslessCMAMode R₀ X₀ lam I) : X₀ *ᵥ I = lam • (R₀ *ᵥ I) :=
  (isLosslessCMAMode_iff.mp h).2

/-- Nonzero real scalar multiples of a lossless CMA mode remain lossless CMA modes with the same
characteristic number. -/
theorem IsLosslessCMAMode.smul {R₀ X₀ : Matrix n n ℝ} {lam c : ℝ} {I : n → ℝ}
    (h : IsLosslessCMAMode R₀ X₀ lam I) (hc : c ≠ 0) :
    IsLosslessCMAMode R₀ X₀ lam (c • I) := by
  rw [isLosslessCMAMode_iff]
  refine ⟨smul_ne_zero hc h.ne_zero, ?_⟩
  rw [mulVec_smul, h.mulVec_eq, mulVec_smul, smul_comm]

/-- `IsLossyCMAMode R₀ X₀ Rρ ξ I` states that `I` is a nonzero complex characteristic current
satisfying the lossy generalized eigenvalue equation $(X_0 - \mathrm{i} R_\rho) I = \xi R_0 I$. -/
def IsLossyCMAMode (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  I ≠ 0 ∧ lossySystemMatrix X₀ Rρ *ᵥ I = ξ • (R₀.map Complex.ofReal *ᵥ I)

/-- Unfolding identity for `IsLossyCMAMode`. -/
theorem isLossyCMAMode_def (R₀ X₀ Rρ : Matrix n n ℝ) (ξ : ℂ) (I : n → ℂ) :
    IsLossyCMAMode R₀ X₀ Rρ ξ I =
      (I ≠ 0 ∧ lossySystemMatrix X₀ Rρ *ᵥ I = ξ • (R₀.map Complex.ofReal *ᵥ I)) := by
  rfl

@[simp, grind =]
theorem isLossyCMAMode_iff {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsLossyCMAMode R₀ X₀ Rρ ξ I ↔
      I ≠ 0 ∧ lossySystemMatrix X₀ Rρ *ᵥ I = ξ • (R₀.map Complex.ofReal *ᵥ I) := by
  rfl

/-- A lossy CMA mode current is nonzero. -/
theorem IsLossyCMAMode.ne_zero {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I) : I ≠ 0 :=
  (isLossyCMAMode_iff.mp h).1

/-- Generalized eigenvalue equation $(X_0 - \mathrm{i} R_\rho) I = \xi R_0 I$ of a lossy CMA
mode. -/
theorem IsLossyCMAMode.mulVec_eq {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I) :
    lossySystemMatrix X₀ Rρ *ᵥ I = ξ • (R₀.map Complex.ofReal *ᵥ I) :=
  (isLossyCMAMode_iff.mp h).2

/-- Nonzero complex scalar multiples of a lossy CMA mode remain lossy CMA modes with the same
characteristic number. -/
theorem IsLossyCMAMode.smul {R₀ X₀ Rρ : Matrix n n ℝ} {ξ c : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I) (hc : c ≠ 0) :
    IsLossyCMAMode R₀ X₀ Rρ ξ (c • I) := by
  rw [isLossyCMAMode_iff]
  refine ⟨smul_ne_zero hc h.ne_zero, ?_⟩
  rw [mulVec_smul, h.mulVec_eq, mulVec_smul, smul_comm]

/-- Every lossless CMA mode `(lam, I)` embeds via real-to-complex coercion into a lossy CMA mode
at zero material loss (`Rρ = 0`) with characteristic number `(lam : ℂ)` and current
`Complex.ofReal ∘ I`. -/
theorem IsLosslessCMAMode.isLossyCMAMode {R₀ X₀ : Matrix n n ℝ} {lam : ℝ} {I : n → ℝ}
    (h : IsLosslessCMAMode R₀ X₀ lam I) :
    IsLossyCMAMode R₀ X₀ 0 (lam : ℂ) (Complex.ofReal ∘ I) := by
  rw [isLossyCMAMode_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    apply h.ne_zero
    ext i
    exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
  · rw [lossySystemMatrix_zero_right]
    have hmap (M : Matrix n n ℝ) :
        M.map Complex.ofReal *ᵥ (Complex.ofReal ∘ I) = Complex.ofReal ∘ (M *ᵥ I) := by
      ext i
      simp [mulVec, dotProduct]
    rw [hmap X₀, hmap R₀, h.mulVec_eq]
    ext i
    simp

end ModePredicates

/-! ### Hermitian Sesquilinear Forms, Quadratic Forms, and Modal Quotients -/

section HermitianForms

variable {n : Type*} [Fintype n]

/-- The sesquilinear form $u^\mathrm{H} A v = \overline{u} \cdot (A v)$ on $\mathbb{C}^n$ induced
by a real matrix `A`. -/
def hermitianForm (A : Matrix n n ℝ) (u v : n → ℂ) : ℂ :=
  star u ⬝ᵥ (A.map Complex.ofReal *ᵥ v)

/-- Unfolding identity for `hermitianForm`. -/
theorem hermitianForm_def (A : Matrix n n ℝ) (u v : n → ℂ) :
    hermitianForm A u v = star u ⬝ᵥ (A.map Complex.ofReal *ᵥ v) := by
  rfl

@[simp]
theorem hermitianForm_zero_left (A : Matrix n n ℝ) (v : n → ℂ) :
    hermitianForm A 0 v = 0 := by
  simp [hermitianForm_def]

@[simp]
theorem hermitianForm_zero_right (A : Matrix n n ℝ) (u : n → ℂ) :
    hermitianForm A u 0 = 0 := by
  simp [hermitianForm_def]

@[simp]
theorem hermitianForm_zero_matrix (u v : n → ℂ) :
    hermitianForm (0 : Matrix n n ℝ) u v = 0 := by
  have hzero : (0 : Matrix n n ℝ).map Complex.ofReal = 0 := by
    ext i j
    simp
  simp [hermitianForm_def, hzero]

/-- Additivity of `hermitianForm` in its first vector argument. -/
theorem hermitianForm_add_left (A : Matrix n n ℝ) (u₁ u₂ v : n → ℂ) :
    hermitianForm A (u₁ + u₂) v = hermitianForm A u₁ v + hermitianForm A u₂ v := by
  simp [hermitianForm_def, add_dotProduct]

/-- Additivity of `hermitianForm` in its second vector argument. -/
theorem hermitianForm_add_right (A : Matrix n n ℝ) (u v₁ v₂ : n → ℂ) :
    hermitianForm A u (v₁ + v₂) = hermitianForm A u v₁ + hermitianForm A u v₂ := by
  simp [hermitianForm_def, mulVec_add, dotProduct_add]

/-- Subtraction law of `hermitianForm` in its first vector argument. -/
theorem hermitianForm_sub_left (A : Matrix n n ℝ) (u₁ u₂ v : n → ℂ) :
    hermitianForm A (u₁ - u₂) v = hermitianForm A u₁ v - hermitianForm A u₂ v := by
  simp [hermitianForm_def, sub_dotProduct]

/-- Subtraction law of `hermitianForm` in its second vector argument. -/
theorem hermitianForm_sub_right (A : Matrix n n ℝ) (u v₁ v₂ : n → ℂ) :
    hermitianForm A u (v₁ - v₂) = hermitianForm A u v₁ - hermitianForm A u v₂ := by
  simp [hermitianForm_def, mulVec_sub, dotProduct_sub]

@[simp]
theorem hermitianForm_neg_left (A : Matrix n n ℝ) (u v : n → ℂ) :
    hermitianForm A (-u) v = -hermitianForm A u v := by
  simp [hermitianForm_def]

@[simp]
theorem hermitianForm_neg_right (A : Matrix n n ℝ) (u v : n → ℂ) :
    hermitianForm A u (-v) = -hermitianForm A u v := by
  rw [hermitianForm_def, mulVec_neg, dotProduct_neg, ← hermitianForm_def]

/-- Conjugate-linearity of `hermitianForm` in its first vector argument. -/
theorem hermitianForm_smul_left (A : Matrix n n ℝ) (c : ℂ) (u v : n → ℂ) :
    hermitianForm A (c • u) v = star c * hermitianForm A u v := by
  simp [hermitianForm_def, star_smul, smul_dotProduct]

/-- Complex linearity of `hermitianForm` in its second vector argument. -/
theorem hermitianForm_smul_right (A : Matrix n n ℝ) (c : ℂ) (u v : n → ℂ) :
    hermitianForm A u (c • v) = c * hermitianForm A u v := by
  simp [hermitianForm_def, mulVec_smul, dotProduct_smul]

/-- Additivity of `hermitianForm` in the matrix argument. -/
theorem hermitianForm_add_matrix (A B : Matrix n n ℝ) (u v : n → ℂ) :
    hermitianForm (A + B) u v = hermitianForm A u v + hermitianForm B u v := by
  have hmap : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
    ext i j
    simp
  simp [hermitianForm_def, hmap, add_mulVec, dotProduct_add]

/-- Real-scalar homogeneity of `hermitianForm` in the matrix argument. -/
theorem hermitianForm_smul_matrix (c : ℝ) (A : Matrix n n ℝ) (u v : n → ℂ) :
    hermitianForm (c • A) u v = (c : ℂ) * hermitianForm A u v := by
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
    ext i j
    simp
  simp [hermitianForm_def, hmap, smul_mulVec, dotProduct_smul]

/-- Evaluation of `hermitianForm` on real vectors coerced into `n → ℂ`. -/
theorem hermitianForm_ofReal_comp (A : Matrix n n ℝ) (x y : n → ℝ) :
    hermitianForm A (Complex.ofReal ∘ x) (Complex.ofReal ∘ y) = ((x ⬝ᵥ (A *ᵥ y) : ℝ) : ℂ) := by
  simp [hermitianForm_def, dotProduct, mulVec]

/-- Conjugate symmetry $\overline{u^\mathrm{H} A v} = v^\mathrm{H} A u$ for real symmetric `A`. -/
theorem hermitianForm_conj_symm {A : Matrix n n ℝ} (hA : A.IsSymm) (u v : n → ℂ) :
    star (hermitianForm A u v) = hermitianForm A v u := by
  rw [hermitianForm_def, hermitianForm_def, star_dotProduct, star_star, star_mulVec,
    (isHermitian_map_ofReal hA).eq, dotProduct_mulVec, dotProduct_comm]

/-- For real symmetric `A`, the diagonal Hermitian form $I^\mathrm{H} A I$ has zero imaginary
part. -/
theorem hermitianForm_self_im_eq_zero {A : Matrix n n ℝ} (hA : A.IsSymm) (I : n → ℂ) :
    (hermitianForm A I I).im = 0 := by
  have h := congrArg Complex.im (hermitianForm_conj_symm hA I I)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Decomposition of the sesquilinear pairing of `lossySystemMatrix X₀ Rρ` into Hermitian forms of
`X₀` and `Rρ`. -/
theorem hermitianForm_lossySystemMatrix (X₀ Rρ : Matrix n n ℝ) (u v : n → ℂ) :
    star u ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ v) =
      hermitianForm X₀ u v - Complex.I * hermitianForm Rρ u v := by
  rw [lossySystemMatrix_def, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hermitianForm_def, hermitianForm_def]

/-- The real quadratic quantity $\mathrm{Re}(I^\mathrm{H} A I)$ associated with a real matrix `A`
and complex current vector `I`. When `A` is symmetric, $I^\mathrm{H} A I$ is purely real and equals
`(realHermitianQuad A I : ℂ)`. -/
def realHermitianQuad (A : Matrix n n ℝ) (I : n → ℂ) : ℝ :=
  (hermitianForm A I I).re

/-- Unfolding identity for `realHermitianQuad`. -/
theorem realHermitianQuad_def (A : Matrix n n ℝ) (I : n → ℂ) :
    realHermitianQuad A I = (hermitianForm A I I).re := by
  rfl

@[simp]
theorem realHermitianQuad_zero_right (A : Matrix n n ℝ) :
    realHermitianQuad A 0 = 0 := by
  simp [realHermitianQuad_def]

@[simp]
theorem realHermitianQuad_zero_left (I : n → ℂ) :
    realHermitianQuad (0 : Matrix n n ℝ) I = 0 := by
  simp [realHermitianQuad_def]

/-- Quadratic scaling of `realHermitianQuad` by `Complex.normSq c` under complex scalar
multiplication. -/
theorem realHermitianQuad_smul (A : Matrix n n ℝ) (c : ℂ) (I : n → ℂ) :
    realHermitianQuad A (c • I) = Complex.normSq c * realHermitianQuad A I := by
  have hnorm : star c * c = (Complex.normSq c : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [realHermitianQuad_def, hermitianForm_smul_left, hermitianForm_smul_right, ← mul_assoc,
    hnorm, Complex.re_ofReal_mul, realHermitianQuad_def]

/-- Evaluation of `realHermitianQuad` on a real vector coerced into `n → ℂ`. -/
theorem realHermitianQuad_ofReal_comp (A : Matrix n n ℝ) (x : n → ℝ) :
    realHermitianQuad A (Complex.ofReal ∘ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [realHermitianQuad_def, hermitianForm_ofReal_comp, Complex.ofReal_re]

/-- Decomposition of `realHermitianQuad A I` into the sum of the real quadratic forms on the real
and imaginary parts of `I`. -/
theorem realHermitianQuad_eq_add_dotProduct (A : Matrix n n ℝ) (I : n → ℂ) :
    realHermitianQuad A I =
      (fun i ↦ (I i).re) ⬝ᵥ (A *ᵥ fun i ↦ (I i).re) +
        (fun i ↦ (I i).im) ⬝ᵥ (A *ᵥ fun i ↦ (I i).im) := by
  rw [realHermitianQuad_def, hermitianForm_def]
  simp only [dotProduct, mulVec, map_apply, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For real symmetric `A`, the complex Hermitian quadratic form $I^\mathrm{H} A I$ equals the
coerced real value `(realHermitianQuad A I : ℂ)`. -/
theorem hermitianForm_self_eq_ofReal_realHermitianQuad {A : Matrix n n ℝ} (hA : A.IsSymm)
    (I : n → ℂ) :
    hermitianForm A I I = (realHermitianQuad A I : ℂ) := by
  apply Complex.ext
  · exact realHermitianQuad_def A I
  · simp [hermitianForm_self_im_eq_zero hA I]

/-- If `A` is real positive semidefinite, then `realHermitianQuad A I` is nonnegative for every
complex vector `I`. -/
theorem realHermitianQuad_nonneg_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (I : n → ℂ) :
    0 ≤ realHermitianQuad A I := by
  rw [realHermitianQuad_eq_add_dotProduct]
  have hre : 0 ≤ (fun i ↦ (I i).re) ⬝ᵥ (A *ᵥ fun i ↦ (I i).re) := by
    simpa using hA.dotProduct_mulVec_nonneg fun i ↦ (I i).re
  have him : 0 ≤ (fun i ↦ (I i).im) ⬝ᵥ (A *ᵥ fun i ↦ (I i).im) := by
    simpa using hA.dotProduct_mulVec_nonneg fun i ↦ (I i).im
  exact add_nonneg hre him

/-- If `R₀` is real positive definite and `I ≠ 0`, then `0 < realHermitianQuad R₀ I`. -/
theorem realHermitianQuad_pos_of_posDef {R₀ : Matrix n n ℝ} (hR₀ : R₀.PosDef)
    {I : n → ℂ} (hI : I ≠ 0) :
    0 < realHermitianQuad R₀ I := by
  rw [realHermitianQuad_eq_add_dotProduct]
  have hne : (fun i ↦ (I i).re) ≠ 0 ∨ (fun i ↦ (I i).im) ≠ 0 := by
    by_contra! h
    apply hI
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  rcases hne with hre_ne | him_ne
  · have hre : 0 < (fun i ↦ (I i).re) ⬝ᵥ (R₀ *ᵥ fun i ↦ (I i).re) := by
      simpa using hR₀.dotProduct_mulVec_pos hre_ne
    have him : 0 ≤ (fun i ↦ (I i).im) ⬝ᵥ (R₀ *ᵥ fun i ↦ (I i).im) := by
      simpa using hR₀.posSemidef.dotProduct_mulVec_nonneg fun i ↦ (I i).im
    exact add_pos_of_pos_of_nonneg hre him
  · have hre : 0 ≤ (fun i ↦ (I i).re) ⬝ᵥ (R₀ *ᵥ fun i ↦ (I i).re) := by
      simpa using hR₀.posSemidef.dotProduct_mulVec_nonneg fun i ↦ (I i).re
    have him : 0 < (fun i ↦ (I i).im) ⬝ᵥ (R₀ *ᵥ fun i ↦ (I i).im) := by
      simpa using hR₀.dotProduct_mulVec_pos him_ne
    exact add_pos_of_nonneg_of_pos hre him

/-- If `R₀` is real positive definite and `I ≠ 0`, then $I^\mathrm{H} R_0 I \ne 0$. -/
theorem hermitianForm_self_ne_zero_of_posDef {R₀ : Matrix n n ℝ} (hR₀ : R₀.PosDef)
    {I : n → ℂ} (hI : I ≠ 0) :
    hermitianForm R₀ I I ≠ 0 := by
  intro h0
  have hpos := realHermitianQuad_pos_of_posDef hR₀ hI
  rw [realHermitianQuad_def, h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The modal reactance Rayleigh quotient $(I^\mathrm{H} X_0 I) / (I^\mathrm{H} R_0 I)$, giving
the real part $\lambda_n$ of a lossy characteristic number $\xi_n = \lambda_n - \mathrm{i}\delta_n$.
-/
def modalReactanceRatio (R₀ X₀ : Matrix n n ℝ) (I : n → ℂ) : ℝ :=
  realHermitianQuad X₀ I / realHermitianQuad R₀ I

/-- Unfolding identity for `modalReactanceRatio`. -/
theorem modalReactanceRatio_def (R₀ X₀ : Matrix n n ℝ) (I : n → ℂ) :
    modalReactanceRatio R₀ X₀ I = realHermitianQuad X₀ I / realHermitianQuad R₀ I := by
  rfl

@[simp, grind =]
theorem modalReactanceRatio_zero_right (R₀ : Matrix n n ℝ) (I : n → ℂ) :
    modalReactanceRatio R₀ 0 I = 0 := by
  simp [modalReactanceRatio_def]

/-- Evaluation of `modalReactanceRatio` on a real vector coerced into `n → ℂ`. -/
theorem modalReactanceRatio_ofReal_comp (R₀ X₀ : Matrix n n ℝ) (x : n → ℝ) :
    modalReactanceRatio R₀ X₀ (Complex.ofReal ∘ x) = (x ⬝ᵥ (X₀ *ᵥ x)) / (x ⬝ᵥ (R₀ *ᵥ x)) := by
  simp [modalReactanceRatio_def, realHermitianQuad_ofReal_comp]

/-- The modal dissipation factor $\delta_n = (I^\mathrm{H} R_\rho I) / (I^\mathrm{H} R_0 I)$,
giving the negated imaginary part of a lossy characteristic number
$\xi_n = \lambda_n - \mathrm{i}\delta_n$. -/
def modalDissipationFactor (R₀ Rρ : Matrix n n ℝ) (I : n → ℂ) : ℝ :=
  realHermitianQuad Rρ I / realHermitianQuad R₀ I

/-- Unfolding identity for `modalDissipationFactor`. -/
theorem modalDissipationFactor_def (R₀ Rρ : Matrix n n ℝ) (I : n → ℂ) :
    modalDissipationFactor R₀ Rρ I = realHermitianQuad Rρ I / realHermitianQuad R₀ I := by
  rfl

@[simp, grind =]
theorem modalDissipationFactor_zero_right (R₀ : Matrix n n ℝ) (I : n → ℂ) :
    modalDissipationFactor R₀ 0 I = 0 := by
  simp [modalDissipationFactor_def]

/-- When `R₀` is positive definite and `Rρ` is positive semidefinite, the modal dissipation factor
is nonnegative. -/
theorem modalDissipationFactor_nonneg {R₀ Rρ : Matrix n n ℝ}
    (hR₀ : R₀.PosDef) (hRρ : Rρ.PosSemidef) (I : n → ℂ) :
    0 ≤ modalDissipationFactor R₀ Rρ I :=
  div_nonneg (realHermitianQuad_nonneg_of_posSemidef hRρ I)
    (realHermitianQuad_nonneg_of_posSemidef hR₀.posSemidef I)

/-- When both `R₀` and `Rρ` are positive definite and `I ≠ 0`, the modal dissipation factor is
strictly positive. -/
theorem modalDissipationFactor_pos_of_posDef {R₀ Rρ : Matrix n n ℝ}
    (hR₀ : R₀.PosDef) (hRρ : Rρ.PosDef) {I : n → ℂ} (hI : I ≠ 0) :
    0 < modalDissipationFactor R₀ Rρ I :=
  div_pos (realHermitianQuad_pos_of_posDef hRρ hI) (realHermitianQuad_pos_of_posDef hR₀ hI)

end HermitianForms

/-! ### Positive-Definite Inverse Square-Root and Gram Helpers -/

section SqrtHelpers

open scoped MatrixOrder

variable {n : Type*} [Fintype n]

/-- Entry `(m, k)` of `Vᵀ * A * V` equals `(fun i ↦ V i m) ⬝ᵥ (A *ᵥ fun i ↦ V i k)`. -/
private lemma transpose_mul_mul_apply (V A : Matrix n n ℝ) (m k : n) :
    (Vᵀ * A * V) m k = (fun i ↦ V i m) ⬝ᵥ (A *ᵥ fun i ↦ V i k) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Entry `(m, k)` of `Vᴴ * B * V` equals `star (fun i ↦ V i m) ⬝ᵥ (B *ᵥ fun i ↦ V i k)`. -/
private lemma conjTranspose_mul_mul_apply (V B : Matrix n n ℂ) (m k : n) :
    (Vᴴ * B * V) m k = star (fun i ↦ V i m) ⬝ᵥ (B *ᵥ fun i ↦ V i k) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Existence of symmetric square root `C` and symmetric inverse square root `S = C⁻¹` for a real
positive-definite matrix `R₀`. -/
private lemma exists_posDef_sqrt_inv [DecidableEq n] {R₀ : Matrix n n ℝ} (hR₀ : R₀.PosDef) :
    ∃ C S : Matrix n n ℝ,
      C.IsSymm ∧ S.IsSymm ∧ C * C = R₀ ∧ C * S = 1 ∧ S * C = 1 ∧
        S * R₀ * S = 1 ∧ S * S = R₀⁻¹ := by
  let C := CFC.sqrt R₀
  let S := C⁻¹
  have hC_sq : C * C = R₀ := CFC.sqrt_mul_sqrt_self R₀ hR₀.posSemidef.nonneg
  have hC_symm : C.IsSymm := by
    rw [← isHermitian_iff_isSymm]
    exact (CFC.sqrt_nonneg R₀).posSemidef.isHermitian
  have hdet_ne : C.det ≠ 0 := fun h0 ↦ by
    have hpos := hR₀.det_pos
    rw [← hC_sq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hC_det : IsUnit C.det := Ne.isUnit hdet_ne
  have hCS : C * S = 1 := mul_nonsing_inv C hC_det
  have hSC : S * C = 1 := nonsing_inv_mul C hC_det
  have hS_symm : S.IsSymm := by
    rw [IsSymm]
    calc
      Sᵀ = (Cᵀ)⁻¹ := transpose_nonsing_inv C
      _ = S := by rw [hC_symm.eq]
  have hSRS : S * R₀ * S = 1 := by
    calc
      S * R₀ * S = (S * C) * (C * S) := by rw [← hC_sq]; noncomm_ring
      _ = 1 := by rw [hSC, hCS, mul_one]
  have hSS : S * S = R₀⁻¹ := by
    have hmul : R₀ * (S * S) = 1 := by
      calc
        R₀ * (S * S) = C * (C * S) * S := by rw [← hC_sq]; noncomm_ring
        _ = 1 := by rw [hCS, mul_one, hCS]
    exact (Matrix.inv_eq_right_inv hmul).symm
  exact ⟨C, S, hC_symm, hS_symm, hC_sq, hCS, hSC, hSRS, hSS⟩

end SqrtHelpers

/-! ### Lossless CMA Spectral Theorems -/

section LosslessSpectral

variable {n : Type*} [Fintype n]

/-- Every complex generalized eigenpair of `(R₀, X₀)` with positive-definite `R₀` and real
symmetric `X₀` has a real eigenvalue (`ξ.im = 0`). -/
theorem im_eq_zero_of_complex_mulVec_eq_smul {R₀ X₀ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hI : I ≠ 0)
    (hEq : X₀.map Complex.ofReal *ᵥ I = ξ • (R₀.map Complex.ofReal *ᵥ I)) :
    ξ.im = 0 := by
  have hR₀_symm : R₀.IsSymm := isHermitian_iff_isSymm.mp hR₀.isHermitian
  have hpair : hermitianForm X₀ I I = ξ * hermitianForm R₀ I I := by
    rw [hermitianForm_def, hEq, dotProduct_smul, smul_eq_mul, hermitianForm_def]
  rw [hermitianForm_self_eq_ofReal_realHermitianQuad hX₀ I,
    hermitianForm_self_eq_ofReal_realHermitianQuad hR₀_symm I] at hpair
  have him := congrArg Complex.im hpair
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
  have hpos : realHermitianQuad R₀ I ≠ 0 := (realHermitianQuad_pos_of_posDef hR₀ hI).ne'
  exact (mul_eq_zero.mp him.symm).resolve_right hpos

/-- For positive-definite `R₀`, the radiated power quadratic form $I^\mathrm{T} R_0 I$ of any
lossless CMA mode is strictly positive. -/
theorem IsLosslessCMAMode.dotProduct_R0_pos {R₀ X₀ : Matrix n n ℝ} {lam : ℝ} {I : n → ℝ}
    (h : IsLosslessCMAMode R₀ X₀ lam I) (hR₀ : R₀.PosDef) :
    0 < I ⬝ᵥ (R₀ *ᵥ I) := by
  simpa using hR₀.dotProduct_mulVec_pos h.ne_zero

/-- Rayleigh quotient representation $\lambda = (I^\mathrm{T} X_0 I) / (I^\mathrm{T} R_0 I)$ of a
lossless characteristic number when `R₀` is positive definite. -/
theorem IsLosslessCMAMode.lam_eq_rayleigh {R₀ X₀ : Matrix n n ℝ} {lam : ℝ} {I : n → ℝ}
    (h : IsLosslessCMAMode R₀ X₀ lam I) (hR₀ : R₀.PosDef) :
    lam = (I ⬝ᵥ (X₀ *ᵥ I)) / (I ⬝ᵥ (R₀ *ᵥ I)) := by
  have hpos : I ⬝ᵥ (R₀ *ᵥ I) ≠ 0 := (h.dotProduct_R0_pos hR₀).ne'
  rw [h.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hpos]

/-- For positive-definite `R₀`, a lossless CMA mode is capacitive iff its reactive quadratic form
$I^\mathrm{T} X_0 I$ is strictly negative. -/
theorem IsLosslessCMAMode.isCapacitiveMode_iff_dotProduct_neg {R₀ X₀ : Matrix n n ℝ}
    {lam : ℝ} {I : n → ℝ} (h : IsLosslessCMAMode R₀ X₀ lam I) (hR₀ : R₀.PosDef) :
    IsCapacitiveMode lam ↔ I ⬝ᵥ (X₀ *ᵥ I) < 0 := by
  rw [isCapacitiveMode_iff, h.lam_eq_rayleigh hR₀, div_lt_iff₀ (h.dotProduct_R0_pos hR₀), zero_mul]

/-- For positive-definite `R₀`, a lossless CMA mode is inductive iff its reactive quadratic form
$I^\mathrm{T} X_0 I$ is strictly positive. -/
theorem IsLosslessCMAMode.isInductiveMode_iff_dotProduct_pos {R₀ X₀ : Matrix n n ℝ}
    {lam : ℝ} {I : n → ℝ} (h : IsLosslessCMAMode R₀ X₀ lam I) (hR₀ : R₀.PosDef) :
    IsInductiveMode lam ↔ 0 < I ⬝ᵥ (X₀ *ᵥ I) := by
  rw [isInductiveMode_iff, h.lam_eq_rayleigh hR₀, lt_div_iff₀ (h.dotProduct_R0_pos hR₀), zero_mul]

/-- For positive-definite `R₀`, a lossless CMA mode is resonant iff its reactive quadratic form
$I^\mathrm{T} X_0 I$ vanishes. -/
theorem IsLosslessCMAMode.isResonantMode_iff_dotProduct_eq_zero {R₀ X₀ : Matrix n n ℝ}
    {lam : ℝ} {I : n → ℝ} (h : IsLosslessCMAMode R₀ X₀ lam I) (hR₀ : R₀.PosDef) :
    IsResonantMode lam ↔ I ⬝ᵥ (X₀ *ᵥ I) = 0 := by
  rw [isResonantMode_iff, h.lam_eq_rayleigh hR₀, div_eq_zero_iff]
  exact ⟨fun h0 ↦ h0.resolve_right (h.dotProduct_R0_pos hR₀).ne', Or.inl⟩

/-- Distinct lossless CMA modes of symmetric `(R₀, X₀)` are `R₀`-orthogonal:
$I_1^\mathrm{T} R_0 I_2 = 0$ whenever $\lambda_1 \ne \lambda_2$. -/
theorem IsLosslessCMAMode.dotProduct_R0_eq_zero_of_ne {R₀ X₀ : Matrix n n ℝ}
    {lam₁ lam₂ : ℝ} {I₁ I₂ : n → ℝ}
    (h₁ : IsLosslessCMAMode R₀ X₀ lam₁ I₁) (h₂ : IsLosslessCMAMode R₀ X₀ lam₂ I₂)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hne : lam₁ ≠ lam₂) :
    I₁ ⬝ᵥ (R₀ *ᵥ I₂) = 0 := by
  have hleft : I₁ ⬝ᵥ (X₀ *ᵥ I₂) = lam₂ * (I₁ ⬝ᵥ (R₀ *ᵥ I₂)) := by
    rw [h₂.mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hright : I₁ ⬝ᵥ (X₀ *ᵥ I₂) = lam₁ * (I₁ ⬝ᵥ (R₀ *ᵥ I₂)) := by
    calc
      I₁ ⬝ᵥ (X₀ *ᵥ I₂) = (X₀ᵀ *ᵥ I₁) ⬝ᵥ I₂ := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (X₀ *ᵥ I₁) ⬝ᵥ I₂ := by rw [hX₀.eq]
      _ = lam₁ * ((R₀ *ᵥ I₁) ⬝ᵥ I₂) := by rw [h₁.mulVec_eq, smul_dotProduct, smul_eq_mul]
      _ = lam₁ * (I₁ ⬝ᵥ (R₀ᵀ *ᵥ I₂)) := by rw [← vecMul_transpose, ← dotProduct_mulVec]
      _ = lam₁ * (I₁ ⬝ᵥ (R₀ *ᵥ I₂)) := by rw [hR₀.eq]
  have hsub : (lam₁ - lam₂) * (I₁ ⬝ᵥ (R₀ *ᵥ I₂)) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Distinct lossless CMA modes of symmetric `(R₀, X₀)` are `X₀`-orthogonal:
$I_1^\mathrm{T} X_0 I_2 = 0$ whenever $\lambda_1 \ne \lambda_2$. -/
theorem IsLosslessCMAMode.dotProduct_X0_eq_zero_of_ne {R₀ X₀ : Matrix n n ℝ}
    {lam₁ lam₂ : ℝ} {I₁ I₂ : n → ℝ}
    (h₁ : IsLosslessCMAMode R₀ X₀ lam₁ I₁) (h₂ : IsLosslessCMAMode R₀ X₀ lam₂ I₂)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hne : lam₁ ≠ lam₂) :
    I₁ ⬝ᵥ (X₀ *ᵥ I₂) = 0 := by
  rw [h₂.mulVec_eq, dotProduct_smul, smul_eq_mul,
    h₁.dotProduct_R0_eq_zero_of_ne h₂ hR₀ hX₀ hne, mul_zero]

/-- Placing a symmetric material matrix `Rρ` on the right-hand side of the lossless CMA equation
$X_0 I_k = \lambda_k (R_0 + R_\rho) I_k$ couples radiation-resistance pairing to ohmic-loss
pairing: for distinct eigenvalues $\lambda_1 \ne \lambda_2$,
$I_1^\mathrm{T} R_0 I_2 = - I_1^\mathrm{T} R_\rho I_2$. -/
theorem IsLosslessCMAMode.dotProduct_R0_eq_neg_of_rhs_add {R₀ X₀ Rρ : Matrix n n ℝ}
    {lam₁ lam₂ : ℝ} {I₁ I₂ : n → ℝ}
    (h₁ : IsLosslessCMAMode (R₀ + Rρ) X₀ lam₁ I₁)
    (h₂ : IsLosslessCMAMode (R₀ + Rρ) X₀ lam₂ I₂)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) (hne : lam₁ ≠ lam₂) :
    I₁ ⬝ᵥ (R₀ *ᵥ I₂) = -(I₁ ⬝ᵥ (Rρ *ᵥ I₂)) := by
  have hsum : I₁ ⬝ᵥ ((R₀ + Rρ) *ᵥ I₂) = 0 :=
    h₁.dotProduct_R0_eq_zero_of_ne h₂ (hR₀.add hRρ) hX₀ hne
  rw [add_mulVec, dotProduct_add] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- **Lossless CMA Spectral Theorem**: for positive-definite `R₀` and real symmetric `X₀`, there
exists a complete family of real lossless characteristic modes `(lam k, I k)` that simultaneously
orthonormalizes `R₀` ($I_m^\mathrm{T} R_0 I_k = \delta_{mk}$) and diagonalizes `X₀`
($I_m^\mathrm{T} X_0 I_k = \lambda_k \delta_{mk}$). -/
theorem exists_orthonormal_losslessCMAMode_basis [DecidableEq n] {R₀ X₀ : Matrix n n ℝ}
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) :
    ∃ (lam : n → ℝ) (I : n → (n → ℝ)),
      (∀ k, IsLosslessCMAMode R₀ X₀ (lam k) (I k)) ∧
        (∀ m k, I m ⬝ᵥ (R₀ *ᵥ I k) = if m = k then 1 else 0) ∧
        (∀ m k, I m ⬝ᵥ (X₀ *ᵥ I k) = if m = k then lam k else 0) := by
  obtain ⟨C, S, _, hS_symm, hC_sq, hCS, _, hSRS, _⟩ := exists_posDef_sqrt_inv hR₀
  let A : Matrix n n ℝ := S * X₀ * S
  have hA_herm : A.IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm]
    calc
      (S * X₀ * S)ᵀ = Sᵀ * X₀ᵀ * Sᵀ := by simp [transpose_mul, Matrix.mul_assoc]
      _ = S * X₀ * S := by rw [hS_symm.eq, hX₀.eq]
  let U : Matrix n n ℝ := hA_herm.eigenvectorUnitary
  have hU_mem : U ∈ unitaryGroup n ℝ := hA_herm.eigenvectorUnitary.2
  have hU_left : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
  let V : Matrix n n ℝ := S * U
  let lam : n → ℝ := hA_herm.eigenvalues
  let I : n → (n → ℝ) := fun k i ↦ V i k
  have hIk_eq (k : n) : I k = S *ᵥ ⇑(hA_herm.eigenvectorBasis k) := by
    rw [← hA_herm.eigenvectorUnitary_mulVec k, mulVec_mulVec]
    ext i
    simp [I, V, U, mulVec, dotProduct, Pi.single_apply]
  have hV_ortho : Vᵀ * R₀ * V = 1 := by
    calc
      (S * U)ᵀ * R₀ * (S * U) = Uᵀ * (S * R₀ * S) * U := by
        rw [transpose_mul, hS_symm.eq]
        noncomm_ring
      _ = 1 := by rw [hSRS, mul_one, hU_left]
  have hOrtho : ∀ m k, I m ⬝ᵥ (R₀ *ᵥ I k) = if m = k then 1 else 0 := by
    intro m k
    rw [← transpose_mul_mul_apply V R₀ m k, hV_ortho, Matrix.one_apply]
  have hEig : ∀ k, X₀ *ᵥ I k = lam k • (R₀ *ᵥ I k) := by
    intro k
    have hAk : A *ᵥ ⇑(hA_herm.eigenvectorBasis k) = lam k • ⇑(hA_herm.eigenvectorBasis k) :=
      hA_herm.mulVec_eigenvectorBasis k
    have hCA : C * A = X₀ * S := by
      calc
        C * (S * X₀ * S) = (C * S) * X₀ * S := by noncomm_ring
        _ = X₀ * S := by rw [hCS, one_mul]
    have hRS : R₀ * S = C := by
      calc
        R₀ * S = C * (C * S) := by rw [← hC_sq, Matrix.mul_assoc]
        _ = C := by rw [hCS, mul_one]
    rw [hIk_eq k]
    calc
      X₀ *ᵥ (S *ᵥ ⇑(hA_herm.eigenvectorBasis k)) =
          (X₀ * S) *ᵥ ⇑(hA_herm.eigenvectorBasis k) := by rw [mulVec_mulVec]
      _ = C *ᵥ (A *ᵥ ⇑(hA_herm.eigenvectorBasis k)) := by rw [← hCA, ← mulVec_mulVec]
      _ = lam k • (C *ᵥ ⇑(hA_herm.eigenvectorBasis k)) := by rw [hAk, mulVec_smul]
      _ = lam k • (R₀ *ᵥ (S *ᵥ ⇑(hA_herm.eigenvectorBasis k))) := by rw [← hRS, mulVec_mulVec]
  refine ⟨lam, I, ?_, hOrtho, ?_⟩
  · intro k
    rw [isLosslessCMAMode_iff]
    refine ⟨?_, hEig k⟩
    intro h0
    have h1 := hOrtho k k
    simp [h0] at h1
  · intro m k
    rw [hEig k, dotProduct_smul, smul_eq_mul, hOrtho m k]
    split_ifs <;> ring

end LosslessSpectral

/-! ### Lossy CMA Rayleigh Quotient and Orthogonality Theorems -/

section LossySpectral

variable {n : Type*} [Fintype n]

/-- **Rayleigh Quotient Decomposition of Lossy Characteristic Numbers**: for positive-definite `R₀`
and real symmetric `X₀` and `Rρ`, every lossy characteristic number `ξ` decomposes as the modal
reactance ratio minus `i` times the modal dissipation factor. -/
theorem IsLossyCMAMode.xi_eq_modalReactanceRatio_sub_I_mul_modalDissipationFactor
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) :
    ξ = (modalReactanceRatio R₀ X₀ I : ℂ) - Complex.I * (modalDissipationFactor R₀ Rρ I : ℂ) := by
  have hR₀_symm : R₀.IsSymm := isHermitian_iff_isSymm.mp hR₀.isHermitian
  have hden_pos : 0 < realHermitianQuad R₀ I := realHermitianQuad_pos_of_posDef hR₀ h.ne_zero
  have hden_ne : (realHermitianQuad R₀ I : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hpair : star I ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I) = ξ * hermitianForm R₀ I I := by
    rw [h.mulVec_eq, dotProduct_smul, smul_eq_mul, hermitianForm_def]
  rw [hermitianForm_lossySystemMatrix,
    hermitianForm_self_eq_ofReal_realHermitianQuad hX₀ I,
    hermitianForm_self_eq_ofReal_realHermitianQuad hRρ I,
    hermitianForm_self_eq_ofReal_realHermitianQuad hR₀_symm I] at hpair
  rw [modalReactanceRatio_def, modalDissipationFactor_def, Complex.ofReal_div, Complex.ofReal_div]
  apply mul_right_cancel₀ hden_ne
  calc
    ξ * (realHermitianQuad R₀ I : ℂ) =
        (realHermitianQuad X₀ I : ℂ) - Complex.I * (realHermitianQuad Rρ I : ℂ) := hpair.symm
    _ = ((realHermitianQuad X₀ I : ℂ) / (realHermitianQuad R₀ I : ℂ) -
          Complex.I * ((realHermitianQuad Rρ I : ℂ) / (realHermitianQuad R₀ I : ℂ))) *
        (realHermitianQuad R₀ I : ℂ) := by
      rw [sub_mul, div_mul_cancel₀ _ hden_ne, mul_assoc, div_mul_cancel₀ _ hden_ne]

/-- The real part of a lossy characteristic number equals `modalReactanceRatio R₀ X₀ I`. -/
theorem IsLossyCMAMode.re_eq_modalReactanceRatio
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) :
    ξ.re = modalReactanceRatio R₀ X₀ I := by
  rw [h.xi_eq_modalReactanceRatio_sub_I_mul_modalDissipationFactor hR₀ hX₀ hRρ]
  simp

/-- The imaginary part of a lossy characteristic number equals `-modalDissipationFactor R₀ Rρ I`. -/
theorem IsLossyCMAMode.im_eq_neg_modalDissipationFactor
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) :
    ξ.im = -modalDissipationFactor R₀ Rρ I := by
  rw [h.xi_eq_modalReactanceRatio_sub_I_mul_modalDissipationFactor hR₀ hX₀ hRρ]
  simp

/-- When `R₀` is positive definite, `X₀` is symmetric, and `Rρ` is positive semidefinite, every
lossy characteristic number lies in the closed lower half-plane (`ξ.im ≤ 0`). -/
theorem IsLossyCMAMode.im_nonpos
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.PosSemidef) :
    ξ.im ≤ 0 := by
  have hRρ_symm : Rρ.IsSymm := isHermitian_iff_isSymm.mp hRρ.isHermitian
  rw [h.im_eq_neg_modalDissipationFactor hR₀ hX₀ hRρ_symm, neg_nonpos]
  exact modalDissipationFactor_nonneg hR₀ hRρ I

/-- When `R₀` and `Rρ` are positive definite and `X₀` is symmetric, every lossy characteristic
number lies in the open lower half-plane (`ξ.im < 0`). -/
theorem IsLossyCMAMode.im_neg_of_posDef
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (h : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.PosDef) :
    ξ.im < 0 := by
  have hRρ_symm : Rρ.IsSymm := isHermitian_iff_isSymm.mp hRρ.isHermitian
  rw [h.im_eq_neg_modalDissipationFactor hR₀ hX₀ hRρ_symm, neg_lt_zero]
  exact modalDissipationFactor_pos_of_posDef hR₀ hRρ h.ne_zero

/-- Conditional Hermitian system-matrix orthogonality: any family of lossy CMA modes satisfying
Hermitian `R₀`-orthonormality $I_m^\mathrm{H} R_0 I_k = \delta_{mk}$ also satisfies
$I_m^\mathrm{H} (X_0 - \mathrm{i} R_\rho) I_k = \xi_k \delta_{mk}$. -/
theorem hermitian_lossySystemMatrix_ortho_of_R0_orthonormal [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : n → ℂ} {I : n → (n → ℂ)}
    (hMode : ∀ k, IsLossyCMAMode R₀ X₀ Rρ (ξ k) (I k))
    (hOrtho : ∀ m k, hermitianForm R₀ (I m) (I k) = if m = k then 1 else 0) :
    ∀ m k, star (I m) ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I k) = if m = k then ξ k else 0 := by
  intro m k
  rw [(hMode k).mulVec_eq, dotProduct_smul, smul_eq_mul, ← hermitianForm_def, hOrtho m k]
  split_ifs <;> ring

/-- **Complex-Symmetric Transpose `R₀`-Orthogonality**: for real symmetric `R₀`, `X₀`, and `Rρ`,
any two lossy CMA modes with distinct eigenvalues `ξ₁ ≠ ξ₂` satisfy the unconjugated transpose
orthogonality $I_1^\mathrm{T} R_0 I_2 = 0$. -/
theorem IsLossyCMAMode.dotProduct_R0_eq_zero_of_ne {R₀ X₀ Rρ : Matrix n n ℝ}
    {ξ₁ ξ₂ : ℂ} {I₁ I₂ : n → ℂ}
    (h₁ : IsLossyCMAMode R₀ X₀ Rρ ξ₁ I₁) (h₂ : IsLossyCMAMode R₀ X₀ Rρ ξ₂ I₂)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) (hne : ξ₁ ≠ ξ₂) :
    I₁ ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I₂) = 0 := by
  have hL_symm : (lossySystemMatrix X₀ Rρ).IsSymm := isSymm_lossySystemMatrix hX₀ hRρ
  have hR₀ℂ_symm : (R₀.map Complex.ofReal).IsSymm := by
    ext i j
    simp [hR₀.apply j i]
  have hleft : I₁ ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I₂) =
      ξ₂ * (I₁ ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I₂)) := by
    rw [h₂.mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hright : I₁ ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I₂) =
      ξ₁ * (I₁ ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I₂)) := by
    calc
      I₁ ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I₂) =
          ((lossySystemMatrix X₀ Rρ)ᵀ *ᵥ I₁) ⬝ᵥ I₂ := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (lossySystemMatrix X₀ Rρ *ᵥ I₁) ⬝ᵥ I₂ := by rw [hL_symm.eq]
      _ = ξ₁ * ((R₀.map Complex.ofReal *ᵥ I₁) ⬝ᵥ I₂) := by
        rw [h₁.mulVec_eq, smul_dotProduct, smul_eq_mul]
      _ = ξ₁ * (I₁ ⬝ᵥ ((R₀.map Complex.ofReal)ᵀ *ᵥ I₂)) := by
        rw [← vecMul_transpose, ← dotProduct_mulVec]
      _ = ξ₁ * (I₁ ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I₂)) := by rw [hR₀ℂ_symm.eq]
  have hsub : (ξ₁ - ξ₂) * (I₁ ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I₂)) = 0 := by
    rw [sub_mul, hright.symm, hleft, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- **Complex-Symmetric Transpose System-Matrix Orthogonality**: for real symmetric `R₀`, `X₀`,
and `Rρ`, any two lossy CMA modes with distinct eigenvalues `ξ₁ ≠ ξ₂` satisfy the unconjugated
transpose orthogonality $I_1^\mathrm{T} (X_0 - \mathrm{i} R_\rho) I_2 = 0$. -/
theorem IsLossyCMAMode.dotProduct_lossySystemMatrix_eq_zero_of_ne {R₀ X₀ Rρ : Matrix n n ℝ}
    {ξ₁ ξ₂ : ℂ} {I₁ I₂ : n → ℂ}
    (h₁ : IsLossyCMAMode R₀ X₀ Rρ ξ₁ I₁) (h₂ : IsLossyCMAMode R₀ X₀ Rρ ξ₂ I₂)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) (hne : ξ₁ ≠ ξ₂) :
    I₁ ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I₂) = 0 := by
  rw [h₂.mulVec_eq, dotProduct_smul, smul_eq_mul,
    h₁.dotProduct_R0_eq_zero_of_ne h₂ hR₀ hX₀ hRρ hne, mul_zero]

/-! ### Sharp Commutation Criterion for Hermitian `R₀`-Orthonormal Lossy Modes -/

/-- Equivalence between normality of `lossySystemMatrix A B` and commutation `A * B = B * A` for
real symmetric matrices `A` and `B`. -/
private lemma isStarNormal_lossySystemMatrix_iff_commute {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    IsStarNormal (lossySystemMatrix A B) ↔ A * B = B * A := by
  classical
  let Φ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hL : lossySystemMatrix A B = Φ A - Complex.I • Φ B := lossySystemMatrix_def A B
  have hstar : star (lossySystemMatrix A B) = Φ A + Complex.I • Φ B := by
    rw [star_eq_conjTranspose, conjTranspose_lossySystemMatrix hA hB]
    rfl
  have hII : (Complex.I : ℂ) • (Complex.I : ℂ) • Φ (B * B) = -Φ (B * B) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hmul1 : lossySystemMatrix A B * star (lossySystemMatrix A B) =
      Φ (A * A + B * B) + Complex.I • Φ (A * B - B * A) := by
    rw [hstar, hL, sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hII, map_add, map_sub, smul_sub]
    abel
  have hmul2 : star (lossySystemMatrix A B) * lossySystemMatrix A B =
      Φ (A * A + B * B) + Complex.I • Φ (B * A - A * B) := by
    rw [hstar, hL, add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hII, map_add, map_sub, smul_sub]
    abel
  constructor
  · intro hNorm
    have hcomm : star (lossySystemMatrix A B) * lossySystemMatrix A B =
        lossySystemMatrix A B * star (lossySystemMatrix A B) := hNorm.star_comm_self
    rw [hmul1, hmul2, add_right_inj] at hcomm
    have hΦ_eq : Φ (B * A - A * B) = Φ (A * B - B * A) :=
      smul_right_injective (Matrix n n ℂ) Complex.I_ne_zero hcomm
    ext i j
    have hij : ((Φ (B * A - A * B)) i j).re = ((Φ (A * B - B * A)) i j).re :=
      congrArg (fun M : Matrix n n ℂ ↦ (M i j).re) hΦ_eq
    change ((B * A - A * B) i j : ℂ).re = ((A * B - B * A) i j : ℂ).re at hij
    rw [Complex.ofReal_re, Complex.ofReal_re, Matrix.sub_apply, Matrix.sub_apply] at hij
    linarith
  · intro hAB
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, hmul1, hmul2, hAB, sub_self, map_zero, smul_zero]

/-- Any matrix unitarily similar to a complex diagonal matrix is normal (`IsStarNormal`). -/
private lemma isStarNormal_of_unitary_conj_diagonal [DecidableEq n] {M U : Matrix n n ℂ}
    {ξ : n → ℂ} (hU : U ∈ unitaryGroup n ℂ) (hM : M = U * diagonal ξ * star U) :
    IsStarNormal M := by
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hM_star : star M = U * star (diagonal ξ) * star U := by
    rw [hM, star_mul, star_star, star_mul, Matrix.mul_assoc]
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, hM_star, hM]
  have hdiag_comm : star (diagonal ξ) * diagonal ξ = diagonal ξ * star (diagonal ξ) := by
    simp [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, mul_comm]
  calc
    (U * star (diagonal ξ) * star U) * (U * diagonal ξ * star U) =
        U * (star (diagonal ξ) * (star U * U) * diagonal ξ) * star U := by noncomm_ring
    _ = U * (diagonal ξ * (star U * U) * star (diagonal ξ)) * star U := by
      rw [hU_left, mul_one, mul_one, hdiag_comm]
    _ = (U * diagonal ξ * star U) * (U * star (diagonal ξ) * star U) := by noncomm_ring

/-- Equivalence between existence of a Hermitian `R₀`-orthonormal basis of lossy CMA modes and
unitary diagonalizability (hence normality) of the whitened matrix `S * (X₀ - i Rρ) * S`. -/
private lemma exists_orthonormal_lossyCMAMode_basis_iff_isStarNormal [DecidableEq n]
    {R₀ X₀ Rρ C S : Matrix n n ℝ} (hC_symm : C.IsSymm) (hS_symm : S.IsSymm)
    (hC_sq : C * C = R₀) (hCS : C * S = 1) (hSC : S * C = 1) (hSRS : S * R₀ * S = 1) :
    (∃ (ξ : n → ℂ) (I : n → (n → ℂ)),
      (∀ k, IsLossyCMAMode R₀ X₀ Rρ (ξ k) (I k)) ∧
        (∀ m k, hermitianForm R₀ (I m) (I k) = if m = k then 1 else 0)) ↔
      IsStarNormal (lossySystemMatrix (S * X₀ * S) (S * Rρ * S)) := by
  let Φ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hΦ_apply (M : Matrix n n ℝ) : Φ M = M.map Complex.ofReal := rfl
  let Cℂ : Matrix n n ℂ := Φ C
  let Sℂ : Matrix n n ℂ := Φ S
  let R₀ℂ : Matrix n n ℂ := Φ R₀
  have hCSℂ : Cℂ * Sℂ = 1 := by rw [← map_mul, hCS, map_one]
  have hSCℂ : Sℂ * Cℂ = 1 := by rw [← map_mul, hSC, map_one]
  have hCCℂ : Cℂ * Cℂ = R₀ℂ := by rw [← map_mul, hC_sq]
  have hSRSℂ : Sℂ * R₀ℂ * Sℂ = 1 := by rw [← map_mul, ← map_mul, hSRS, map_one]
  have hCℂ_herm : Cℂᴴ = Cℂ := isHermitian_map_ofReal hC_symm
  have hSℂ_herm : Sℂᴴ = Sℂ := isHermitian_map_ofReal hS_symm
  have hSLS : Sℂ * lossySystemMatrix X₀ Rρ * Sℂ =
      lossySystemMatrix (S * X₀ * S) (S * Rρ * S) := by
    rw [lossySystemMatrix_def, lossySystemMatrix_def, ← hΦ_apply X₀, ← hΦ_apply Rρ,
      ← hΦ_apply (S * X₀ * S), ← hΦ_apply (S * Rρ * S), mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  constructor
  · rintro ⟨ξ, I, hMode, hOrtho⟩
    set V : Matrix n n ℂ := Matrix.of fun i k ↦ I k i
    set U : Matrix n n ℂ := Cℂ * V with hU_def
    have hV_ortho : Vᴴ * R₀ℂ * V = 1 := by
      ext m k
      rw [conjTranspose_mul_mul_apply, Matrix.one_apply]
      simpa [V, R₀ℂ, hΦ_apply, hermitianForm_def] using hOrtho m k
    have hU_mem : U ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff'.mpr <| by
      rw [star_eq_conjTranspose, hU_def, conjTranspose_mul, hCℂ_herm]
      calc
        Vᴴ * Cℂ * (Cℂ * V) = Vᴴ * (Cℂ * Cℂ) * V := by noncomm_ring
        _ = 1 := by rw [hCCℂ, hV_ortho]
    have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU_mem
    have hSV : V = Sℂ * U := by rw [hU_def, ← Matrix.mul_assoc, hSCℂ, one_mul]
    have hLV : lossySystemMatrix X₀ Rρ * V = R₀ℂ * V * diagonal ξ := by
      ext i k
      rw [mul_diagonal]
      have hk := congrFun (hMode k).mulVec_eq i
      simp only [V, R₀ℂ, hΦ_apply, Matrix.mul_apply, of_apply]
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
      rw [hk]
      ring
    have hMU : lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U = U * diagonal ξ := by
      calc
        lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U =
            Sℂ * (lossySystemMatrix X₀ Rρ * V) := by rw [← hSLS, hSV]; noncomm_ring
        _ = (Sℂ * R₀ℂ * Sℂ) * U * diagonal ξ := by rw [hLV, hSV]; noncomm_ring
        _ = U * diagonal ξ := by rw [hSRSℂ, one_mul]
    exact isStarNormal_of_unitary_conj_diagonal hU_mem (by
      rw [← hMU, Matrix.mul_assoc _ U (star U), hU_right, mul_one])
  · intro hNorm
    obtain ⟨U, hU_mem, ξ, hU_diag⟩ :=
      Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal
        (lossySystemMatrix (S * X₀ * S) (S * Rρ * S))
    have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU_mem
    have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU_mem
    let V : Matrix n n ℂ := Sℂ * U
    let I : n → (n → ℂ) := fun k i ↦ V i k
    have hV_ortho : Vᴴ * R₀ℂ * V = 1 := by
      calc
        (Sℂ * U)ᴴ * R₀ℂ * (Sℂ * U) = star U * (Sℂ * R₀ℂ * Sℂ) * U := by
          rw [conjTranspose_mul, hSℂ_herm, ← star_eq_conjTranspose]
          noncomm_ring
        _ = 1 := by rw [hSRSℂ, mul_one, hU_left]
    have hOrtho : ∀ m k, hermitianForm R₀ (I m) (I k) = if m = k then 1 else 0 := by
      intro m k
      rw [hermitianForm_def, ← hΦ_apply R₀, ← conjTranspose_mul_mul_apply V R₀ℂ m k,
        hV_ortho, Matrix.one_apply]
    have hMU : lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U = U * diagonal ξ := by
      calc
        lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U =
            (U * star U) * lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U := by
          rw [hU_right, one_mul]
        _ = U * (star U * lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U) := by noncomm_ring
        _ = U * diagonal ξ := by rw [hU_diag]
    have hRSℂ : R₀ℂ * Sℂ = Cℂ := by
      rw [← hCCℂ, Matrix.mul_assoc, hCSℂ, mul_one]
    have hLV : lossySystemMatrix X₀ Rρ * V = R₀ℂ * V * diagonal ξ := by
      calc
        lossySystemMatrix X₀ Rρ * V = (Cℂ * Sℂ) * lossySystemMatrix X₀ Rρ * (Sℂ * U) := by
          rw [hCSℂ, one_mul]
        _ = Cℂ * (lossySystemMatrix (S * X₀ * S) (S * Rρ * S) * U) := by
          rw [← hSLS]; noncomm_ring
        _ = (R₀ℂ * Sℂ) * U * diagonal ξ := by rw [hMU, hRSℂ]; noncomm_ring
        _ = R₀ℂ * V * diagonal ξ := by simp only [V]; noncomm_ring
    refine ⟨ξ, I, fun k ↦ isLossyCMAMode_iff.mpr ⟨?_, ?_⟩, hOrtho⟩
    · intro h0
      have h1 := hOrtho k k
      simp [h0] at h1
    · ext i
      have hik := congrArg (fun M : Matrix n n ℂ ↦ M i k) hLV
      rw [mul_diagonal] at hik
      simp only [Matrix.mul_apply] at hik
      simp only [I, R₀ℂ, hΦ_apply] at hik ⊢
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [hik]
      ring

/-- **Sharp Hermitian Orthogonality Criterion**: for positive-definite `R₀` and real symmetric
`X₀` and `Rρ`, a Hermitian `R₀`-orthonormal basis of lossy CMA modes satisfying
$I_m^\mathrm{H} R_0 I_k = \delta_{mk}$ exists if and only if
$X_0 R_0^{-1} R_\rho = R_\rho R_0^{-1} X_0$. -/
theorem exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute [DecidableEq n]
    {R₀ X₀ Rρ : Matrix n n ℝ} (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.IsSymm) :
    (∃ (ξ : n → ℂ) (I : n → (n → ℂ)),
      (∀ k, IsLossyCMAMode R₀ X₀ Rρ (ξ k) (I k)) ∧
        (∀ m k, hermitianForm R₀ (I m) (I k) = if m = k then 1 else 0)) ↔
      X₀ * R₀⁻¹ * Rρ = Rρ * R₀⁻¹ * X₀ := by
  obtain ⟨C, S, hC_symm, hS_symm, hC_sq, hCS, hSC, hSRS, hSS⟩ := exists_posDef_sqrt_inv hR₀
  have hA_symm : (S * X₀ * S).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hS_symm.eq, hX₀.eq, Matrix.mul_assoc]
  have hB_symm : (S * Rρ * S).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hS_symm.eq, hRρ.eq, Matrix.mul_assoc]
  rw [exists_orthonormal_lossyCMAMode_basis_iff_isStarNormal hC_symm hS_symm hC_sq hCS hSC hSRS,
    isStarNormal_lossySystemMatrix_iff_commute hA_symm hB_symm]
  constructor
  · intro hAB
    calc
      X₀ * R₀⁻¹ * Rρ = (C * S) * X₀ * (S * S) * Rρ * (S * C) := by
        rw [hCS, hSS, hSC, one_mul, mul_one]
      _ = C * ((S * X₀ * S) * (S * Rρ * S)) * C := by noncomm_ring
      _ = C * ((S * Rρ * S) * (S * X₀ * S)) * C := by rw [hAB]
      _ = (C * S) * Rρ * (S * S) * X₀ * (S * C) := by noncomm_ring
      _ = Rρ * R₀⁻¹ * X₀ := by rw [hCS, hSS, hSC, one_mul, mul_one]
  · intro hComm
    calc
      (S * X₀ * S) * (S * Rρ * S) = S * (X₀ * (S * S) * Rρ) * S := by noncomm_ring
      _ = S * (X₀ * R₀⁻¹ * Rρ) * S := by rw [hSS]
      _ = S * (Rρ * R₀⁻¹ * X₀) * S := by rw [hComm]
      _ = S * (Rρ * (S * S) * X₀) * S := by rw [hSS]
      _ = (S * Rρ * S) * (S * X₀ * S) := by noncomm_ring

end LossySpectral

/-! ### Explicit `2 × 2` Positive-Definite Noncommuting Counterexamples -/

section Counterexamples

private def exampleX₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then -5 else 0

private def exampleRρ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 4 else 3

private lemma isSymm_exampleX₀ : exampleX₀.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleX₀]

private lemma posDef_exampleRρ : exampleRρ.PosDef := by
  have hsymm : exampleRρ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleRρ]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  have hexpand : star x ⬝ᵥ (exampleRρ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + 3 * (x 0 + x 1) ^ 2 := by
    simp only [Fin.sum_univ_two, Fin.isValue, dotProduct, mulVec, Pi.star_apply, star_trivial,
      exampleRρ, of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  rw [hexpand]
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    positivity
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    positivity

/-- Explicit `2 × 2` witness with positive-definite `R₀` and `Rρ` and symmetric `X₀` admitting two
lossy CMA modes with distinct eigenvalues `ξ₁ ≠ ξ₂` whose Hermitian pairing
$I_1^\mathrm{H} R_0 I_2$ is nonzero (equal to `6`). -/
theorem exists_posDef_lossyCMAMode_hermitianForm_ne_zero :
    ∃ (R₀ X₀ Rρ : Matrix (Fin 2) (Fin 2) ℝ) (ξ₁ ξ₂ : ℂ) (I₁ I₂ : Fin 2 → ℂ),
      R₀.PosDef ∧ X₀.IsSymm ∧ Rρ.PosDef ∧
        IsLossyCMAMode R₀ X₀ Rρ ξ₁ I₁ ∧ IsLossyCMAMode R₀ X₀ Rρ ξ₂ I₂ ∧
        ξ₁ ≠ ξ₂ ∧ hermitianForm R₀ I₁ I₂ ≠ 0 := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ξ₁ : ℂ := 4 - 4 * Complex.I
  let ξ₂ : ℂ := -4 - 4 * Complex.I
  let I₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then 3 else -Complex.I
  let I₂ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -3 * Complex.I
  refine ⟨R₀, exampleX₀, exampleRρ, ξ₁, ξ₂, I₁, I₂, PosDef.one, isSymm_exampleX₀,
    posDef_exampleRρ, ?_, ?_, ?_, ?_⟩
  · rw [isLossyCMAMode_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have h00 : I₁ 0 = 0 := congrFun h0 0
      norm_num [I₁] at h00
    · ext i
      fin_cases i <;>
        (apply Complex.ext <;>
          norm_num [lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, exampleX₀,
            exampleRρ, R₀, ξ₁, I₁])
  · rw [isLossyCMAMode_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have h00 : I₂ 0 = 0 := congrFun h0 0
      norm_num [I₂] at h00
    · ext i
      fin_cases i <;>
        (apply Complex.ext <;>
          norm_num [lossySystemMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, exampleX₀,
            exampleRρ, R₀, ξ₂, I₂])
  · intro hEq
    have hre := congrArg Complex.re hEq
    norm_num [ξ₁, ξ₂] at hre
  · have hval : hermitianForm R₀ I₁ I₂ = 6 := by
      apply Complex.ext <;>
        norm_num [hermitianForm_def, dotProduct, mulVec, Fin.sum_univ_two, R₀, I₁, I₂]
    rw [hval]
    norm_num

/-- Explicit `2 × 2` witness with positive-definite `R₀` and `Rρ` and symmetric `X₀` admitting two
lossy CMA modes with distinct eigenvalues `ξ₁ ≠ ξ₂` for which both Hermitian pairings
$I_1^\mathrm{H} R_0 I_2$ and $I_1^\mathrm{H} (X_0 - \mathrm{i} R_\rho) I_2$ are nonzero. -/
theorem exists_posDef_lossyCMAMode_hermitianForm_lossySystemMatrix_ne_zero :
    ∃ (R₀ X₀ Rρ : Matrix (Fin 2) (Fin 2) ℝ) (ξ₁ ξ₂ : ℂ) (I₁ I₂ : Fin 2 → ℂ),
      R₀.PosDef ∧ X₀.IsSymm ∧ Rρ.PosDef ∧
        IsLossyCMAMode R₀ X₀ Rρ ξ₁ I₁ ∧ IsLossyCMAMode R₀ X₀ Rρ ξ₂ I₂ ∧
        ξ₁ ≠ ξ₂ ∧ hermitianForm R₀ I₁ I₂ ≠ 0 ∧
        star I₁ ⬝ᵥ (lossySystemMatrix X₀ Rρ *ᵥ I₂) ≠ 0 := by
  obtain ⟨R₀, X₀, Rρ, ξ₁, ξ₂, I₁, I₂, hR₀, hX₀, hRρ, h₁, h₂, hne, hR₀_ne⟩ :=
    exists_posDef_lossyCMAMode_hermitianForm_ne_zero
  refine ⟨R₀, X₀, Rρ, ξ₁, ξ₂, I₁, I₂, hR₀, hX₀, hRρ, h₁, h₂, hne, hR₀_ne, ?_⟩
  rw [h₂.mulVec_eq, dotProduct_smul, smul_eq_mul, ← hermitianForm_def]
  refine mul_ne_zero (fun hξ₂ ↦ ?_) hR₀_ne
  have him := h₂.im_neg_of_posDef hR₀ hX₀ hRρ
  simp [hξ₂] at him

/-- Explicit `2 × 2` witness with positive-definite `R₀` and `Rρ` and symmetric `X₀` for which no
Hermitian `R₀`-orthonormal basis of lossy CMA modes exists. -/
theorem exists_posDef_not_orthonormal_lossyCMAMode_basis :
    ∃ R₀ X₀ Rρ : Matrix (Fin 2) (Fin 2) ℝ,
      R₀.PosDef ∧ X₀.IsSymm ∧ Rρ.PosDef ∧
        ¬ ∃ (ξ : Fin 2 → ℂ) (I : Fin 2 → Fin 2 → ℂ),
          (∀ k, IsLossyCMAMode R₀ X₀ Rρ (ξ k) (I k)) ∧
            (∀ m k, hermitianForm R₀ (I m) (I k) = if m = k then 1 else 0) := by
  refine ⟨1, exampleX₀, exampleRρ, PosDef.one, isSymm_exampleX₀, posDef_exampleRρ, ?_⟩
  rw [exists_hermitian_orthonormal_lossyCMAMode_basis_iff_commute PosDef.one isSymm_exampleX₀
    (isHermitian_iff_isSymm.mp posDef_exampleRρ.isHermitian)]
  intro hComm
  have h1_inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ))
  rw [h1_inv, mul_one, mul_one] at hComm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hComm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, exampleX₀, exampleRρ,
    of_apply] at h01
  norm_num at h01

/-- Explicit `2 × 2` witness with positive-definite `R₀` and `Rρ` and symmetric `X₀` showing that
placing `Rρ` on the right-hand side $X_0 I_k = \lambda_k (R_0 + R_\rho) I_k$ breaks radiation
orthogonality ($I_1^\mathrm{T} R_0 I_2 \ne 0$ for $\lambda_1 \ne \lambda_2$), whereas placing `Rρ`
on the left-hand side preserves $I_1^\mathrm{T} R_0 I_2 = 0$. -/
theorem exists_posDef_rhs_add_losslessCMAMode_dotProduct_R0_ne_zero :
    ∃ (R₀ X₀ Rρ : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ) (I₁ I₂ : Fin 2 → ℝ),
      R₀.PosDef ∧ X₀.IsSymm ∧ Rρ.PosDef ∧
        IsLosslessCMAMode (R₀ + Rρ) X₀ lam₁ I₁ ∧
        IsLosslessCMAMode (R₀ + Rρ) X₀ lam₂ I₂ ∧
        lam₁ ≠ lam₂ ∧ I₁ ⬝ᵥ (R₀ *ᵥ I₂) ≠ 0 := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let I₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else -1
  let I₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -3
  refine ⟨R₀, exampleX₀, exampleRρ, 5 / 4, -5 / 4, I₁, I₂, PosDef.one, isSymm_exampleX₀,
    posDef_exampleRρ, ?_, ?_, by norm_num, ?_⟩
  · rw [isLosslessCMAMode_iff]
    refine ⟨fun h0 ↦ by have h00 := congrFun h0 0; norm_num [I₁] at h00, ?_⟩
    ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, exampleX₀, exampleRρ, R₀, I₁]
  · rw [isLosslessCMAMode_iff]
    refine ⟨fun h0 ↦ by have h00 := congrFun h0 0; norm_num [I₂] at h00, ?_⟩
    ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, exampleX₀, exampleRρ, R₀, I₂]
  · norm_num [dotProduct, mulVec, Fin.sum_univ_two, R₀, I₁, I₂]

end Counterexamples

end Papers.arxiv_2502_03985

end

end
