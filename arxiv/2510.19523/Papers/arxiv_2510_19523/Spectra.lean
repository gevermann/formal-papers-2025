module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.ComplexRep
public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Quaternionic Cowen--Douglas Class, $S$-Point Spectra, and Complex Eigenspace Bridge

This module formalizes the spectral foundations and complex-to-quaternionic eigenspace bridge of
`arXiv:2510.19523` in Lean with standard Lean axioms:

1. **Quaternionic Cowen--Douglas class (`IsQuatCowenDouglas`, `IsQuatCowenDouglasRed`)**:
   reuses the canonical complex class `ContinuousLinearMap.IsCowenDouglas` for Definition 1.1 and
   introduces the quaternionic $S$-spectrum class $B_n^s(\Omega_q)$ together with its axially
   reduced formulation $B_n^s(\Omega_{\mathrm{red}})$, axial reduction equivalence, and similarity
   and unitary-equivalence invariance.
2. **Right/left eigenvalues, $S$-point spectrum, and spectral radii**: defines `rightEigenspace`,
   `rightEigenvalues`, `leftEigenvalues`, `sPointSpectrum`, `sSpectralRadius`, and
   `sPointSpectralRadius`, and proves the $S$-spectral radius formula
   $r_s(T) = \lim_{m \to \infty} \|T^m\|^{1/m}$ via Gelfand's formula on `toComplexCLM T`.
3. **Axial symmetry, similarity invariance, and $S$-eigenspace factorization**: proves axial
   symmetry of $\sigma_s(T)$, $\sigma_{sp}(T)$, and $\sigma_r(T)$, right $\mathbb{C}_{I_\omega}$-
   linearity and conjugation covariance of right eigenspaces, similarity invariance of all three
   spectra, the factorization $Q_s(T) = (T - \mathbf{I} s)(T - \mathbf{I} \bar{s})$, the equality
   $\sigma_r(T) = \sigma_{sp}(T)$, and $\ker Q_\omega(T) = \bigvee_{\mathbb{H}} \ker(T -
   \mathbf{I}\omega)$ for $\omega \notin \mathbb{R}$.
4. **Complex-to-quaternionic eigenspace basis bridge**: connects `ker (toComplexCLM T - ω • 1)`
   and `ker (sQuadraticPencil (ω : ℍ) T)` for $\mathrm{Im}(\omega) \neq 0$, establishing
   surjectivity equivalence, unique $\mathbf{j}$-decomposition, $\mathbb{H}^{\mathrm{op}}$-vs-
   $\mathbb{C}$ linear-independence and span equivalences, rank equality, and existence of a common
   finite basis.

## Main declarations

- `Papers.arxiv_2510_19523.IsQuatCowenDouglas`,
  `Papers.arxiv_2510_19523.IsQuatCowenDouglasRed`,
  `Papers.arxiv_2510_19523.isQuatCowenDouglas_iff_red`.
- `Papers.arxiv_2510_19523.rightEigenspace`, `Papers.arxiv_2510_19523.rightEigenvalues`,
  `Papers.arxiv_2510_19523.leftEigenvalues`, `Papers.arxiv_2510_19523.sPointSpectrum`,
  `Papers.arxiv_2510_19523.sSpectralRadius`, `Papers.arxiv_2510_19523.sPointSpectralRadius`.
- `Papers.arxiv_2510_19523.sSpectralRadius_eq_gelfandRadius`,
  `Papers.arxiv_2510_19523.tendsto_norm_pow_rpow_inv_sSpectralRadius`.
- `Papers.arxiv_2510_19523.rightEigenvalues_eq_sPointSpectrum`,
  `Papers.arxiv_2510_19523.ker_sQuadraticPencil_eq_quatClosedSpan_rightEigenspace`.
- `Papers.arxiv_2510_19523.surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil`,
  `Papers.arxiv_2510_19523.existsUnique_decomp_mem_ker_sQuadraticPencil`,
  `Papers.arxiv_2510_19523.linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace`,
  `Papers.arxiv_2510_19523.span_quatOp_eq_ker_sQuadraticPencil_iff_complex`,
  `Papers.arxiv_2510_19523.rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM`,
  `Papers.arxiv_2510_19523.exists_complexBasis_rightEigenspace_of_rank_eq`.

## Source correspondence

Corresponds to `sn-article.tex` (lines 177--229, 430--485,
517--655):
- Definition 1.1: reused via `ContinuousLinearMap.IsCowenDouglas`
- Definition 1.3: `IsQuatCowenDouglas`, `IsQuatCowenDouglasRed`,
  `isQuatCowenDouglas_iff_red`
- Definition 2.6: `rightEigenspace`, `rightEigenvalues`, `leftEigenvalues`
- Theorem 2.7: `sSpectralRadius_eq_gelfandRadius`,
  `tendsto_norm_pow_rpow_inv_sSpectralRadius`
- Definition 2.8: `sPointSpectrum`, `sSpectralRadius`, `sPointSpectralRadius`
- Lemma 3.1: `isAxiallySymmetric_sSpectrum_clm`,
  `isAxiallySymmetric_sPointSpectrum`, `ker_sQuadraticPencil_eq_of_mem_sAxialSphere`,
  `isAxiallySymmetric_rightEigenvalues`, `rightEigenspace_smul_complexSlice`,
  `rightEigenspaceSliceSubmodule`, `rightEigenspace_conj`
- Lemma 3.2: `IsQuatSimilarOp.sSpectrum_eq`, `IsQuatSimilarOp.sPointSpectrum_eq`,
  `IsQuatSimilarOp.rightEigenvalues_eq`
- Theorem 3.3: `sQuadraticPencil_apply_eq_rightShift_comp`,
  `rightEigenvalues_eq_sPointSpectrum`, `ker_sQuadraticPencil_eq_span_rightEigenspace`,
  `ker_sQuadraticPencil_eq_quatClosedSpan_rightEigenspace`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal

namespace Papers.arxiv_2510_19523

/-! ### 1. Definitions: Quaternionic Cowen--Douglas Class, Eigenvalues, and $S$-Point Spectrum -/

section BasicHelpers

private theorem coe_stdUpperHalfRep_mem_sAxialSphere (ω : ℍ) :
    (Quaternion.stdUpperHalfRep ω : ℍ) ∈ Quaternion.sAxialSphere ω := by
  have hre : (Quaternion.stdUpperHalfRep ω : ℍ) =
      Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ ⟨ω.re, ‖ω.im‖⟩ := by
    rw [Quaternion.sliceEmbed_imI]
    congr 1
    exact Complex.ext (Quaternion.re_stdUpperHalfRep ω) (im_stdUpperHalfRep_eq_norm_im ω)
  rw [hre]
  exact Quaternion.sliceEmbed_re_norm_im_mem_sAxialSphere Quaternion.imI_mem_imaginaryUnitSphere ω

private theorem smul_coe_real {E : Type*} [AddCommMonoid E] [Module ℝ E] [Module ℍᵐᵒᵖ E]
    [IsScalarTower ℝ ℍᵐᵒᵖ E] (x : E) (r : ℝ) :
    x <• (r : ℍ) = r • x := by
  rw [show (r : ℍ) = r • (1 : ℍ) from Algebra.algebraMap_eq_smul_one r,
    op_smul, smul_assoc, op_one, one_smul]

private theorem smul_op_mul {E : Type*} [AddCommMonoid E] [Module ℍᵐᵒᵖ E]
    (x : E) (p q : ℍ) :
    (x <• p) <• q = x <• (p * q) := by
  rw [← mul_smul, ← op_mul]

private theorem norm_coeComplex_quat (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  rw [← Quaternion.sliceEmbed_imI]
  exact Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere z

private theorem coeComplex_injective_quat {z w : ℂ} (h : (z : ℍ) = (w : ℍ)) : z = w :=
  Complex.ext (by simpa using congrArg QuaternionAlgebra.re h)
    (by simpa using congrArg QuaternionAlgebra.imI h)

private theorem coeComplex_neg_quat (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) := by
  ext <;> simp

private theorem coeComplex_mul_imJ (z : ℂ) :
    (z : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ) = (⟨0, 0, 1, 0⟩ : ℍ) * ((star z : ℂ) : ℍ) := by
  ext <;> simp

private theorem imJ_mul_imJ :
    (⟨0, 0, 1, 0⟩ : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ) = -1 :=
  Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere Quaternion.imJ_mem_imaginaryUnitSphere

private theorem inv_imJ_mul_coeComplex_mul_imJ (z : ℂ) :
    (⟨0, 0, 1, 0⟩ : ℍ)⁻¹ * (z : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ) = star (z : ℍ) := by
  have hj : (⟨0, 0, 1, 0⟩ : ℍ)⁻¹ = -(⟨0, 0, 1, 0⟩ : ℍ) :=
    Quaternion.inv_eq_neg_of_mem_imaginaryUnitSphere Quaternion.imJ_mem_imaginaryUnitSphere
  rw [hj, mul_assoc, coeComplex_mul_imJ, neg_mul, ← mul_assoc, imJ_mul_imJ, neg_mul, one_mul,
    neg_neg]
  ext <;> simp

end BasicHelpers

section SpectralDefinitions

variable {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]

/-- Right eigenspace $\ker(T - \mathbf{I}\omega) = \{x \in E \mid T x = x \omega\}$ of a bounded
right-linear quaternionic operator $T$ at $\omega \in \mathbb{H}$. -/
def rightEigenspace (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) : Set E :=
  {x : E | T x = x <• ω}

/-- Definitional unfolding of `rightEigenspace`. -/
theorem rightEigenspace_def (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) :
    rightEigenspace T ω = {x : E | T x = x <• ω} :=
  rfl

/-- Membership characterization of `rightEigenspace`. -/
@[simp, grind =]
theorem mem_rightEigenspace_iff {T : E →L[ℍᵐᵒᵖ] E} {ω : ℍ} {x : E} :
    x ∈ rightEigenspace T ω ↔ T x = x <• ω :=
  Iff.rfl

/-- Right eigenvalue spectrum $\sigma_r(T) = \{\omega \in \mathbb{H} \mid \exists x \neq 0,\
T x = x \omega\}$ of a bounded right-linear quaternionic operator $T$. -/
def rightEigenvalues (T : E →L[ℍᵐᵒᵖ] E) : Set ℍ :=
  {ω : ℍ | ∃ x : E, x ≠ 0 ∧ T x = x <• ω}

/-- Definitional unfolding of `rightEigenvalues`. -/
theorem rightEigenvalues_def (T : E →L[ℍᵐᵒᵖ] E) :
    rightEigenvalues T = {ω : ℍ | ∃ x : E, x ≠ 0 ∧ T x = x <• ω} :=
  rfl

/-- Membership characterization of `rightEigenvalues`. -/
@[simp, grind =]
theorem mem_rightEigenvalues_iff {T : E →L[ℍᵐᵒᵖ] E} {ω : ℍ} :
    ω ∈ rightEigenvalues T ↔ ∃ x : E, x ≠ 0 ∧ T x = x <• ω :=
  Iff.rfl

/-- Left eigenvalue spectrum $\sigma_l(T) = \{\lambda \in \mathbb{H} \mid \exists y \neq 0,\
T y = \lambda y\}$ of a map on a left $\mathbb{H}$-module. -/
def leftEigenvalues {F : Type*} [AddCommMonoid F] [Module ℍ F] (T : F → F) : Set ℍ :=
  {μ : ℍ | ∃ y : F, y ≠ 0 ∧ T y = μ • y}

/-- Definitional unfolding of `leftEigenvalues`. -/
theorem leftEigenvalues_def {F : Type*} [AddCommMonoid F] [Module ℍ F] (T : F → F) :
    leftEigenvalues T = {μ : ℍ | ∃ y : F, y ≠ 0 ∧ T y = μ • y} :=
  rfl

/-- Membership characterization of `leftEigenvalues`. -/
@[simp, grind =]
theorem mem_leftEigenvalues_iff {F : Type*} [AddCommMonoid F] [Module ℍ F] {T : F → F} {μ : ℍ} :
    μ ∈ leftEigenvalues T ↔ ∃ y : F, y ≠ 0 ∧ T y = μ • y :=
  Iff.rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- $S$-point spectrum $\sigma_{sp}(T) = \{s \in \mathbb{H} \mid \exists v \neq 0,\
Q_s(T) v = 0\}$ of a bounded right-linear quaternionic operator $T$. -/
def sPointSpectrum (T : E →L[ℍᵐᵒᵖ] E) : Set ℍ :=
  {s : ℍ | ∃ v : E, v ≠ 0 ∧ Quaternion.sQuadraticPencil s T v = 0}

/-- Definitional unfolding of `sPointSpectrum`. -/
theorem sPointSpectrum_def (T : E →L[ℍᵐᵒᵖ] E) :
    sPointSpectrum T = {s : ℍ | ∃ v : E, v ≠ 0 ∧ Quaternion.sQuadraticPencil s T v = 0} :=
  rfl

/-- Membership characterization of `sPointSpectrum`. -/
@[simp, grind =]
theorem mem_sPointSpectrum_iff {T : E →L[ℍᵐᵒᵖ] E} {s : ℍ} :
    s ∈ sPointSpectrum T ↔ ∃ v : E, v ≠ 0 ∧ Quaternion.sQuadraticPencil s T v = 0 :=
  Iff.rfl

/-- $S$-spectral radius $r_s(T) = \sup\{\|s\| \mid s \in \sigma_s(T)\}$. -/
noncomputable def sSpectralRadius (T : E →L[ℍᵐᵒᵖ] E) : ℝ :=
  sSup ((fun s : ℍ ↦ ‖s‖) '' Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T)

/-- Definitional unfolding of `sSpectralRadius`. -/
theorem sSpectralRadius_def (T : E →L[ℍᵐᵒᵖ] E) :
    sSpectralRadius T = sSup ((fun s : ℍ ↦ ‖s‖) '' Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T) :=
  rfl

/-- $S$-point spectral radius $r_{sp}(T) = \sup\{\|s\| \mid s \in \sigma_{sp}(T)\}$. -/
noncomputable def sPointSpectralRadius (T : E →L[ℍᵐᵒᵖ] E) : ℝ :=
  sSup ((fun s : ℍ ↦ ‖s‖) '' sPointSpectrum T)

/-- Definitional unfolding of `sPointSpectralRadius`. -/
theorem sPointSpectralRadius_def (T : E →L[ℍᵐᵒᵖ] E) :
    sPointSpectralRadius T = sSup ((fun s : ℍ ↦ ‖s‖) '' sPointSpectrum T) :=
  rfl

/-- The $S$-point spectrum is contained in the $S$-spectrum. -/
theorem sPointSpectrum_subset_sSpectrum (T : E →L[ℍᵐᵒᵖ] E) :
    sPointSpectrum T ⊆ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T := by
  intro s ⟨v, hv0, hQv⟩
  rw [Quaternion.mem_sSpectrum_iff]
  rintro ⟨U, hU⟩
  have h1 : (U⁻¹ : (E →L[ℍᵐᵒᵖ] E)ˣ).val (Quaternion.sQuadraticPencil s T v) = v := by
    rw [← hU]
    exact DFunLike.congr_fun U.inv_mul v
  rw [hQv, map_zero] at h1
  exact hv0 h1.symm

/-- The $S$-spectral radius is nonnegative. -/
theorem sSpectralRadius_nonneg (T : E →L[ℍᵐᵒᵖ] E) : 0 ≤ sSpectralRadius T := by
  rw [sSpectralRadius_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, _, rfl⟩
  exact norm_nonneg s

/-- The $S$-point spectral radius is nonnegative. -/
theorem sPointSpectralRadius_nonneg (T : E →L[ℍᵐᵒᵖ] E) : 0 ≤ sPointSpectralRadius T := by
  rw [sPointSpectralRadius_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, _, rfl⟩
  exact norm_nonneg s

variable [NormSMulClass ℍᵐᵒᵖ E]

open scoped TauCeti.RingOpNorm in
/-- On a complete space, the norm image of the $S$-spectrum is bounded above by $\|T\|$. -/
theorem bddAbove_norm_image_sSpectrum [CompleteSpace E] (T : E →L[ℍᵐᵒᵖ] E) :
    BddAbove ((fun s : ℍ ↦ ‖s‖) '' Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact Quaternion.norm_le_of_mem_sSpectrum hs

/-- The $S$-point spectral radius is bounded above by the $S$-spectral radius. -/
theorem sPointSpectralRadius_le_sSpectralRadius [CompleteSpace E] (T : E →L[ℍᵐᵒᵖ] E) :
    sPointSpectralRadius T ≤ sSpectralRadius T := by
  rcases (sPointSpectrum T).eq_empty_or_nonempty with hne | hne
  · rw [sPointSpectralRadius_def, hne, Set.image_empty, Real.sSup_empty]
    exact sSpectralRadius_nonneg T
  · rw [sPointSpectralRadius_def, sSpectralRadius_def]
    exact csSup_le_csSup (bddAbove_norm_image_sSpectrum T) (hne.image _)
      (Set.image_mono (sPointSpectrum_subset_sSpectrum T))

/-- Quaternionic Cowen--Douglas operator class $B_n^s(\Omega_q)$: bounded right-linear operators
$T$ whose quadratic $S$-pencils $Q_\omega(T)$ are non-invertible, surjective, have right
quaternionic kernel dimension $n$ for every $\omega \in \Omega_q$, and whose kernels have dense
right quaternionic linear span. -/
def IsQuatCowenDouglas (n : ℕ) (Ω_q : Set ℍ) (T : E →L[ℍᵐᵒᵖ] E) : Prop :=
  Ω_q ⊆ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T ∧
  (∀ ω ∈ Ω_q,
    LinearMap.range ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = ⊤) ∧
  quatClosedSpan (⋃ ω ∈ Ω_q,
    (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) : Set E)) =
      ⊤ ∧
  (∀ ω ∈ Ω_q,
    Module.rank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
      (n : Cardinal))

/-- Definitional unfolding of `IsQuatCowenDouglas`. -/
theorem isQuatCowenDouglas_def (n : ℕ) (Ω_q : Set ℍ) (T : E →L[ℍᵐᵒᵖ] E) :
    IsQuatCowenDouglas n Ω_q T =
      (Ω_q ⊆ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T ∧
        (∀ ω ∈ Ω_q,
          LinearMap.range ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) =
            ⊤) ∧
        quatClosedSpan (⋃ ω ∈ Ω_q,
          (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
            Set E)) = ⊤ ∧
        (∀ ω ∈ Ω_q,
          Module.rank ℍᵐᵒᵖ
            (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
            (n : Cardinal))) :=
  rfl

/-- Logical characterization of `IsQuatCowenDouglas`. -/
@[simp, grind =]
theorem isQuatCowenDouglas_iff {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E} :
    IsQuatCowenDouglas n Ω_q T ↔
      Ω_q ⊆ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T ∧
      (∀ ω ∈ Ω_q,
        LinearMap.range ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = ⊤) ∧
      quatClosedSpan (⋃ ω ∈ Ω_q,
        (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
          Set E)) = ⊤ ∧
      (∀ ω ∈ Ω_q,
        Module.rank ℍᵐᵒᵖ
          (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
          (n : Cardinal)) :=
  Iff.rfl

/-- Every point of $\Omega_q$ lies in $\sigma_s(T)$ when `IsQuatCowenDouglas n Ω_q T`. -/
theorem IsQuatCowenDouglas.subset_sSpectrum {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) :
    Ω_q ⊆ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T :=
  hT.1

/-- Range surjectivity of $Q_\omega(T)$ for $\omega \in \Omega_q$. -/
theorem IsQuatCowenDouglas.range_eq_top {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) {ω : ℍ} (hω : ω ∈ Ω_q) :
    LinearMap.range ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = ⊤ :=
  hT.2.1 ω hω

/-- Functional surjectivity of $Q_\omega(T)$ for $\omega \in \Omega_q$. -/
theorem IsQuatCowenDouglas.surjective {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) {ω : ℍ} (hω : ω ∈ Ω_q) :
    Function.Surjective (Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) :=
  LinearMap.range_eq_top.mp (hT.range_eq_top hω)

/-- Density of the right quaternionic span of $\bigcup_{\omega \in \Omega_q} \ker Q_\omega(T)$. -/
theorem IsQuatCowenDouglas.quatClosedSpan_ker_eq_top {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) :
    quatClosedSpan (⋃ ω ∈ Ω_q,
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) : Set E)) =
      ⊤ :=
  hT.2.2.1

/-- Right quaternionic rank of $\ker Q_\omega(T)$ equals $n$ for $\omega \in \Omega_q$. -/
theorem IsQuatCowenDouglas.rank_ker_eq {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) {ω : ℍ} (hω : ω ∈ Ω_q) :
    Module.rank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
      (n : Cardinal) :=
  hT.2.2.2 ω hω

/-- Finite-dimensionality of $\ker Q_\omega(T)$ over $\mathbb{H}^{\mathrm{op}}$. -/
theorem IsQuatCowenDouglas.finiteDimensional_ker {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) {ω : ℍ} (hω : ω ∈ Ω_q) :
    FiniteDimensional ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) :=
  Module.rank_lt_aleph0_iff.mp ((hT.rank_ker_eq hω).trans_lt Cardinal.natCast_lt_aleph0)

/-- Finite right quaternionic dimension of $\ker Q_\omega(T)$ equals $n$. -/
theorem IsQuatCowenDouglas.finrank_ker_eq {n : ℕ} {Ω_q : Set ℍ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas n Ω_q T) {ω : ℍ} (hω : ω ∈ Ω_q) :
    Module.finrank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) = n := by
  rw [Module.finrank, hT.rank_ker_eq hω, Cardinal.toNat_natCast]

/-- Axially reduced quaternionic Cowen--Douglas class $B_n^s(\Omega_{\mathrm{red}})$ on a complex
subset $\Omega_{\mathrm{red}} \subseteq \mathbb{C}$, defined by embedding $\Omega_{\mathrm{red}}$
into $\mathbb{H}$ along the standard slice $\mathbb{C}_{\mathbf{i}}$. -/
def IsQuatCowenDouglasRed (n : ℕ) (Ω_red : Set ℂ) (T : E →L[ℍᵐᵒᵖ] E) : Prop :=
  IsQuatCowenDouglas n (((↑) : ℂ → ℍ) '' Ω_red) T

/-- Definitional unfolding of `IsQuatCowenDouglasRed`. -/
theorem isQuatCowenDouglasRed_def (n : ℕ) (Ω_red : Set ℂ) (T : E →L[ℍᵐᵒᵖ] E) :
    IsQuatCowenDouglasRed n Ω_red T = IsQuatCowenDouglas n (((↑) : ℂ → ℍ) '' Ω_red) T :=
  rfl

/-- Pointwise characterization of `IsQuatCowenDouglasRed` over
$\omega \in \Omega_{\mathrm{red}}$. -/
@[simp, grind =]
theorem isQuatCowenDouglasRed_iff {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E} :
    IsQuatCowenDouglasRed n Ω_red T ↔
      (∀ ω ∈ Ω_red, (ω : ℍ) ∈ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T) ∧
      (∀ ω ∈ Ω_red,
        LinearMap.range ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) =
          ⊤) ∧
      quatClosedSpan (⋃ ω ∈ Ω_red,
        (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
          Set E)) = ⊤ ∧
      (∀ ω ∈ Ω_red,
        Module.rank ℍᵐᵒᵖ
          (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
          (n : Cardinal)) := by
  rw [isQuatCowenDouglasRed_def, isQuatCowenDouglas_iff, Set.image_subset_iff,
    Set.biUnion_image]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-- Convert `IsQuatCowenDouglasRed` to `IsQuatCowenDouglas` on the embedded complex slice. -/
theorem IsQuatCowenDouglasRed.isQuatCowenDouglas {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) :
    IsQuatCowenDouglas n (((↑) : ℂ → ℍ) '' Ω_red) T :=
  hT

/-- Embedded points of $\Omega_{\mathrm{red}}$ lie in $\sigma_s(T)$. -/
theorem IsQuatCowenDouglasRed.subset_sSpectrum {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) :
    ((↑) : ℂ → ℍ) '' Ω_red ⊆ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T :=
  hT.isQuatCowenDouglas.subset_sSpectrum

/-- Range surjectivity of $Q_\omega(T)$ for $\omega \in \Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.range_eq_top {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω : ℂ} (hω : ω ∈ Ω_red) :
    LinearMap.range ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = ⊤ :=
  hT.isQuatCowenDouglas.range_eq_top ⟨ω, hω, rfl⟩

/-- Functional surjectivity of $Q_\omega(T)$ for $\omega \in \Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.surjective {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω : ℂ} (hω : ω ∈ Ω_red) :
    Function.Surjective (Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) :=
  hT.isQuatCowenDouglas.surjective ⟨ω, hω, rfl⟩

/-- Density of the right quaternionic span of kernels over $\Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.quatClosedSpan_ker_eq_top {n : ℕ} {Ω_red : Set ℂ}
    {T : E →L[ℍᵐᵒᵖ] E} (hT : IsQuatCowenDouglasRed n Ω_red T) :
    quatClosedSpan (⋃ ω ∈ Ω_red,
      (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
        Set E)) = ⊤ :=
  (isQuatCowenDouglasRed_iff.mp hT).2.2.1

/-- Right quaternionic rank of $\ker Q_\omega(T)$ equals $n$ for
$\omega \in \Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.rank_ker_eq {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω : ℂ} (hω : ω ∈ Ω_red) :
    Module.rank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
      (n : Cardinal) :=
  hT.isQuatCowenDouglas.rank_ker_eq ⟨ω, hω, rfl⟩

/-- Finite-dimensionality of $\ker Q_\omega(T)$ for $\omega \in \Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.finiteDimensional_ker {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω : ℂ} (hω : ω ∈ Ω_red) :
    FiniteDimensional ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) :=
  hT.isQuatCowenDouglas.finiteDimensional_ker ⟨ω, hω, rfl⟩

/-- Finite right quaternionic dimension of $\ker Q_\omega(T)$ for
$\omega \in \Omega_{\mathrm{red}}$. -/
theorem IsQuatCowenDouglasRed.finrank_ker_eq {n : ℕ} {Ω_red : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed n Ω_red T) {ω : ℂ} (hω : ω ∈ Ω_red) :
    Module.finrank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
      n :=
  hT.isQuatCowenDouglas.finrank_ker_eq ⟨ω, hω, rfl⟩

/-- For any axially symmetric set $\Omega_q \subseteq \mathbb{H}$, membership in $B_n^s(\Omega_q)$
is equivalent to membership in the reduced class $B_n^s(\Omega_{\mathrm{red}})$. -/
theorem isQuatCowenDouglas_iff_red {n : ℕ} {Ω_q : Set ℍ} (hΩ : Quaternion.IsAxiallySymmetric Ω_q)
    (T : E →L[ℍᵐᵒᵖ] E) :
    IsQuatCowenDouglas n Ω_q T ↔ IsQuatCowenDouglasRed n (axiallyReducedSet Ω_q) T := by
  have hsub : ((↑) : ℂ → ℍ) '' axiallyReducedSet Ω_q ⊆ Ω_q := by
    rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    exact hΩ hω (coe_stdUpperHalfRep_mem_sAxialSphere ω)
  have hUnion :
      (⋃ ω ∈ Ω_q,
        (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
          Set E)) =
      (⋃ ω ∈ ((↑) : ℂ → ℍ) '' axiallyReducedSet Ω_q,
        (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
          Set E)) := by
    refine Subset.antisymm ?_ (Set.biUnion_subset_biUnion_left hsub)
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨ω, hω, hxω⟩ := hx
    refine ⟨(Quaternion.stdUpperHalfRep ω : ℍ),
      ⟨Quaternion.stdUpperHalfRep ω, ⟨ω, hω, rfl⟩, rfl⟩, ?_⟩
    rwa [Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere
      (coe_stdUpperHalfRep_mem_sAxialSphere ω) T]
  rw [isQuatCowenDouglasRed_def, isQuatCowenDouglas_iff, isQuatCowenDouglas_iff, hUnion]
  constructor
  · rintro ⟨hs, hr, hspan, hrank⟩
    exact ⟨hsub.trans hs, fun ω hω ↦ hr ω (hsub hω), hspan, fun ω hω ↦ hrank ω (hsub hω)⟩
  · rintro ⟨hs, hr, hspan, hrank⟩
    refine ⟨?_, ?_, hspan, ?_⟩
    · intro ω hω
      have hmem : (Quaternion.stdUpperHalfRep ω : ℍ) ∈ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T :=
        hs ⟨Quaternion.stdUpperHalfRep ω, ⟨ω, hω, rfl⟩, rfl⟩
      rw [Quaternion.mem_sSpectrum_iff,
        Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere
          (coe_stdUpperHalfRep_mem_sAxialSphere ω) T] at hmem
      exact (Quaternion.mem_sSpectrum_iff).mpr hmem
    · intro ω hω
      have h := hr (Quaternion.stdUpperHalfRep ω : ℍ)
        ⟨Quaternion.stdUpperHalfRep ω, ⟨ω, hω, rfl⟩, rfl⟩
      rwa [Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere
        (coe_stdUpperHalfRep_mem_sAxialSphere ω) T] at h
    · intro ω hω
      have h := hrank (Quaternion.stdUpperHalfRep ω : ℍ)
        ⟨Quaternion.stdUpperHalfRep ω, ⟨ω, hω, rfl⟩, rfl⟩
      rwa [Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere
        (coe_stdUpperHalfRep_mem_sAxialSphere ω) T] at h

end SpectralDefinitions

/-! ### 2. $S$-Spectral Radius Formula -/

section SSpectralRadiusFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- On a complete quaternionic Hilbert space, the $S$-spectral radius of $T$ coincides with the
Gelfand radius of its complex representation $T_{\mathbb{C}}$. -/
theorem sSpectralRadius_eq_gelfandRadius (T : E →L[ℍᵐᵒᵖ] E) :
    sSpectralRadius T = gelfandRadius (toComplexCLM T) := by
  by_cases hE : Subsingleton E
  · have hEmpty : Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T = ∅ := by
      ext s
      simp only [Quaternion.mem_sSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨⟨Quaternion.sQuadraticPencil s T, 1, ?_, ?_⟩, rfl⟩ <;>
        exact ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have h0 : toComplexCLM T = 0 :=
      ContinuousLinearMap.ext fun _ ↦ ComplexRep.ext (Subsingleton.elim _ _)
    rw [sSpectralRadius_def, hEmpty, Set.image_empty, Real.sSup_empty, h0, gelfandRadius_zero]
  · have hNontrivE : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    have hNontrivCE : Nontrivial (ComplexRep E) := inferInstance
    have hNontrivAlg : Nontrivial (ComplexRep E →L[ℂ] ComplexRep E) := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (ComplexRep E)
      refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
      have hx : x = 0 := by simpa using DFunLike.congr_fun h x
      have hy : y = 0 := by simpa using DFunLike.congr_fun h y
      exact hxy (hx.trans hy.symm)
    have hImgEq :
        (fun s : ℍ ↦ ‖s‖) '' Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T =
        (fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (toComplexCLM T) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨Quaternion.stdUpperHalfRep s,
          (mem_sSpectrum_iff_stdUpperHalfRep_mem_spectrum T s).mp hs,
          Quaternion.norm_stdUpperHalfRep s⟩
      · rintro _ ⟨z, hz, rfl⟩
        by_cases hzim : 0 ≤ z.im
        · refine ⟨(z : ℍ), ?_, norm_coeComplex_quat z⟩
          rw [mem_sSpectrum_iff_stdUpperHalfRep_mem_spectrum, stdUpperHalfRep_coeComplex hzim]
          exact hz
        · push Not at hzim
          have hsim : 0 ≤ (star z).im := by simp; linarith
          refine ⟨((star z : ℂ) : ℍ), ?_, by dsimp only; rw [norm_coeComplex_quat, norm_star]⟩
          rw [mem_sSpectrum_iff_stdUpperHalfRep_mem_spectrum, stdUpperHalfRep_coeComplex hsim,
            star_mem_spectrum_toComplexCLM_iff]
          exact hz
    have hGelfand := spectrum.spectralRadius_eq_gelfandRadius (toComplexCLM T)
    obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius (toComplexCLM T)
    have hz₀_norm : ‖z₀‖ = gelfandRadius (toComplexCLM T) := by
      have h1 : ENNReal.ofReal ‖z₀‖ = ENNReal.ofReal (gelfandRadius (toComplexCLM T)) := by
        rw [← hGelfand, ← hz₀_eq, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z₀)]
        rfl
      exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg z₀) (gelfandRadius_nonneg _)).mp h1
    have hle : ∀ r ∈ (fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (toComplexCLM T),
        r ≤ gelfandRadius (toComplexCLM T) := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 : ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal (gelfandRadius (toComplexCLM T)) := by
        rw [← hGelfand, spectralRadius_eq_of_unital, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]
        exact le_iSup₂_of_le z hz le_rfl
      exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg _)).mp h1
    rw [sSpectralRadius_def, hImgEq]
    refine le_antisymm (csSup_le ⟨‖z₀‖, ⟨z₀, hz₀_mem, rfl⟩⟩ hle) ?_
    rw [← hz₀_norm]
    exact le_csSup ⟨gelfandRadius (toComplexCLM T), hle⟩ ⟨z₀, hz₀_mem, rfl⟩

open scoped TauCeti.RingOpNorm in
/-- $S$-spectral radius formula: $\lim_{m \to \infty} \|T^m\|^{1/m} = r_s(T)$. -/
theorem tendsto_norm_pow_rpow_inv_sSpectralRadius (T : E →L[ℍᵐᵒᵖ] E) :
    Filter.Tendsto (fun m : ℕ ↦ ‖T ^ m‖ ^ ((m : ℝ)⁻¹)) Filter.atTop (𝓝 (sSpectralRadius T)) := by
  rw [sSpectralRadius_eq_gelfandRadius T]
  refine (@tendsto_gelfandRadius (ComplexRep E →L[ℂ] ComplexRep E)
    ContinuousLinearMap.toSeminormedRing (toComplexCLM T)).congr fun m ↦ ?_
  rw [← toComplexCLM_pow, norm_toComplexCLM]
  rfl

end SSpectralRadiusFormula

/-! ### 3. Axial Symmetry, Similarity Invariance, and $S$-Eigenspace Factorization -/

section AxialSymmetryAndSimilarity

variable {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]

/-- Zero belongs to every right eigenspace $\ker(T - \mathbf{I}\omega)$. -/
theorem rightEigenspace_zero (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) :
    (0 : E) ∈ rightEigenspace T ω := by
  rw [mem_rightEigenspace_iff, map_zero, smul_zero]

/-- Right eigenspaces are closed under addition. -/
theorem rightEigenspace_add (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) {x y : E}
    (hx : x ∈ rightEigenspace T ω) (hy : y ∈ rightEigenspace T ω) :
    x + y ∈ rightEigenspace T ω := by
  rw [mem_rightEigenspace_iff] at hx hy ⊢
  rw [map_add, hx, hy, smul_add]

/-- Right eigenspaces are closed under negation. -/
theorem rightEigenspace_neg (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) {x : E}
    (hx : x ∈ rightEigenspace T ω) :
    -x ∈ rightEigenspace T ω := by
  rw [mem_rightEigenspace_iff] at hx ⊢
  rw [map_neg, hx, smul_neg]

/-- Right eigenspaces $\ker(T - \mathbf{I}\omega)$ are closed under right multiplication by scalars
in the complex slice $\mathbb{C}_{I_\omega}$. -/
theorem rightEigenspace_smul_complexSlice (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) {x : E} {p : ℍ}
    (hx : x ∈ rightEigenspace T ω) (hp : p ∈ complexSlice (imagUnit ω)) :
    x <• p ∈ rightEigenspace T ω := by
  obtain ⟨z, rfl⟩ := hp
  have hcomm : ω * Quaternion.sliceEmbed (imagUnit ω) z =
      Quaternion.sliceEmbed (imagUnit ω) z * ω := by
    have hI := imagUnit_mem_imaginaryUnitSphere ω
    conv_lhs => lhs; rw [← sliceEmbed_imagUnit_stdUpperHalfRep ω]
    conv_rhs => rhs; rw [← sliceEmbed_imagUnit_stdUpperHalfRep ω]
    rw [← Quaternion.sliceEmbed_mul hI, mul_comm, Quaternion.sliceEmbed_mul hI]
  rw [mem_rightEigenspace_iff] at hx ⊢
  calc T (x <• Quaternion.sliceEmbed (imagUnit ω) z)
      = (T x) <• Quaternion.sliceEmbed (imagUnit ω) z := T.map_smul _ x
    _ = (x <• ω) <• Quaternion.sliceEmbed (imagUnit ω) z := by rw [hx]
    _ = x <• (ω * Quaternion.sliceEmbed (imagUnit ω) z) := smul_op_mul x ω _
    _ = x <• (Quaternion.sliceEmbed (imagUnit ω) z * ω) := by rw [hcomm]
    _ = (x <• Quaternion.sliceEmbed (imagUnit ω) z) <• ω := (smul_op_mul x _ ω).symm

/-- Opposite ring homomorphism $\mathbb{C} \to \mathbb{H}^{\mathrm{op}}$ along the slice
$\mathbb{C}_{I_\omega}$. -/
noncomputable def sliceOpRingHom (ω : ℍ) : ℂ →+* ℍᵐᵒᵖ where
  toFun z := op (Quaternion.sliceEmbed (imagUnit ω) z)
  map_one' := by rw [Quaternion.sliceEmbed_one, op_one]
  map_mul' z w := by
    rw [mul_comm z w, Quaternion.sliceEmbed_mul (imagUnit_mem_imaginaryUnitSphere ω), op_mul]
  map_zero' := by rw [Quaternion.sliceEmbed_zero, op_zero]
  map_add' z w := by rw [Quaternion.sliceEmbed_add, op_add]

/-- Definitional unfolding of `sliceOpRingHom`. -/
theorem sliceOpRingHom_def (ω : ℍ) :
    sliceOpRingHom ω =
      { toFun := fun z ↦ op (Quaternion.sliceEmbed (imagUnit ω) z)
        map_one' := by rw [Quaternion.sliceEmbed_one, op_one]
        map_mul' := fun z w ↦ by
          rw [mul_comm z w, Quaternion.sliceEmbed_mul (imagUnit_mem_imaginaryUnitSphere ω), op_mul]
        map_zero' := by rw [Quaternion.sliceEmbed_zero, op_zero]
        map_add' := fun z w ↦ by rw [Quaternion.sliceEmbed_add, op_add] } :=
  rfl

/-- Evaluation formula for `sliceOpRingHom`. -/
@[simp, grind =]
theorem sliceOpRingHom_apply (ω : ℍ) (z : ℂ) :
    sliceOpRingHom ω z = op (Quaternion.sliceEmbed (imagUnit ω) z) :=
  rfl

/-- Right eigenspace $\ker(T - \mathbf{I}\omega)$ bundled as a right $\mathbb{C}_{I_\omega}$-vector
subspace via `sliceOpRingHom ω`. -/
noncomputable def rightEigenspaceSliceSubmodule (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) :
    @Submodule ℂ E _ _ (Module.compHom E (sliceOpRingHom ω)) :=
  let : Module ℂ E := Module.compHom E (sliceOpRingHom ω)
  { carrier := rightEigenspace T ω
    add_mem' := fun hx hy ↦ rightEigenspace_add T ω hx hy
    zero_mem' := rightEigenspace_zero T ω
    smul_mem' := fun z _ hx ↦ rightEigenspace_smul_complexSlice T ω hx ⟨z, rfl⟩ }

/-- Carrier equality for `rightEigenspaceSliceSubmodule`. -/
@[simp, grind =]
theorem coe_rightEigenspaceSliceSubmodule (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) :
    (rightEigenspaceSliceSubmodule T ω : Set E) = rightEigenspace T ω :=
  rfl

/-- Conjugation covariance of right eigenspaces: for $q \neq 0$,
$\ker(T - \mathbf{I} q^{-1}\omega q) = \{x q \mid x \in \ker(T - \mathbf{I}\omega)\}$. -/
theorem rightEigenspace_conj (T : E →L[ℍᵐᵒᵖ] E) (ω : ℍ) {q : ℍ} (hq : q ≠ 0) :
    rightEigenspace T (q⁻¹ * ω * q) = (fun x : E ↦ x <• q) '' rightEigenspace T ω := by
  ext y
  simp only [mem_rightEigenspace_iff, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y <• q⁻¹, ?_, ?_⟩
    · calc T (y <• q⁻¹)
          = (T y) <• q⁻¹ := T.map_smul _ y
        _ = (y <• (q⁻¹ * ω * q)) <• q⁻¹ := by rw [hy]
        _ = y <• (q⁻¹ * ω * q * q⁻¹) := smul_op_mul y _ _
        _ = y <• (q⁻¹ * ω) := by rw [mul_assoc (q⁻¹ * ω), mul_inv_cancel₀ hq, mul_one]
        _ = (y <• q⁻¹) <• ω := (smul_op_mul y _ _).symm
    · rw [smul_op_mul, inv_mul_cancel₀ hq]
      change op (1 : ℍ) • y = y
      rw [op_one, one_smul]
  · rintro ⟨x, hx, rfl⟩
    calc T (x <• q)
        = (T x) <• q := T.map_smul _ x
      _ = (x <• ω) <• q := by rw [hx]
      _ = x <• (ω * q) := smul_op_mul x _ _
      _ = x <• (q * (q⁻¹ * ω * q)) := by
          rw [← mul_assoc q, ← mul_assoc q, mul_inv_cancel₀ hq, one_mul]
      _ = (x <• q) <• (q⁻¹ * ω * q) := (smul_op_mul x _ _).symm

/-- The right eigenvalue set $\sigma_r(T)$ is axially symmetric. -/
theorem isAxiallySymmetric_rightEigenvalues (T : E →L[ℍᵐᵒᵖ] E) :
    Quaternion.IsAxiallySymmetric (rightEigenvalues T) := by
  intro ω hω ω' hω'
  obtain ⟨x, hx0, hx⟩ := hω
  obtain ⟨u, hu_norm, hu_eq⟩ := Quaternion.mem_sAxialSphere_iff_exists_norm_one_conj.mp hω'
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hq0 : u⁻¹ ≠ 0 := inv_ne_zero hu0
  have hω'_eq : (u⁻¹)⁻¹ * ω * u⁻¹ = ω' := by simpa [inv_inv] using hu_eq
  refine ⟨x <• u⁻¹, ?_, ?_⟩
  · intro hx'
    have h1 : (x <• u⁻¹) <• u = 0 := by rw [hx', smul_zero]
    rw [smul_op_mul, inv_mul_cancel₀ hu0] at h1
    change op (1 : ℍ) • x = 0 at h1
    rw [op_one, one_smul] at h1
    exact hx0 h1
  · have hmem : x <• u⁻¹ ∈ rightEigenspace T ((u⁻¹)⁻¹ * ω * u⁻¹) := by
      rw [rightEigenspace_conj T ω hq0]
      exact ⟨x, hx, rfl⟩
    rwa [hω'_eq, mem_rightEigenspace_iff] at hmem

/-- Quaternionic operator similarity preserves right eigenvalues. -/
theorem IsQuatSimilarOp.rightEigenvalues_eq {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (h : IsQuatSimilarOp T₁ T₂) :
    rightEigenvalues T₁ = rightEigenvalues T₂ := by
  have hsub : ∀ {A B : E →L[ℍᵐᵒᵖ] E}, IsQuatSimilarOp A B →
      rightEigenvalues A ⊆ rightEigenvalues B := by
    rintro A B ⟨Q, hQ⟩ ω ⟨x, hx0, hx⟩
    refine ⟨(Q : E →L[ℍᵐᵒᵖ] E) x, ?_, ?_⟩
    · intro hQx
      have h1 : (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) ((Q : E →L[ℍᵐᵒᵖ] E) x) = 0 := by rw [hQx, map_zero]
      have h2 : (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) ((Q : E →L[ℍᵐᵒᵖ] E) x) = x :=
        DFunLike.congr_fun Q.inv_mul x
      exact hx0 (h2.symm.trans h1)
    · calc B ((Q : E →L[ℍᵐᵒᵖ] E) x)
          = (B * (Q : E →L[ℍᵐᵒᵖ] E)) x := rfl
        _ = ((Q : E →L[ℍᵐᵒᵖ] E) * A) x := by rw [hQ]
        _ = (Q : E →L[ℍᵐᵒᵖ] E) (A x) := rfl
        _ = (Q : E →L[ℍᵐᵒᵖ] E) (x <• ω) := by rw [hx]
        _ = ((Q : E →L[ℍᵐᵒᵖ] E) x) <• ω := (Q : E →L[ℍᵐᵒᵖ] E).map_smul _ x
  exact Subset.antisymm (hsub h) (hsub h.symm)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- The $S$-spectrum of a bounded right-linear quaternionic operator is axially symmetric. -/
theorem isAxiallySymmetric_sSpectrum_clm (T : E →L[ℍᵐᵒᵖ] E) :
    Quaternion.IsAxiallySymmetric (Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T) :=
  Quaternion.isAxiallySymmetric_sSpectrum T

/-- The $S$-point spectrum of a bounded right-linear quaternionic operator is axially symmetric. -/
theorem isAxiallySymmetric_sPointSpectrum (T : E →L[ℍᵐᵒᵖ] E) :
    Quaternion.IsAxiallySymmetric (sPointSpectrum T) := by
  intro ω hω ω' hω'
  obtain ⟨v, hv0, hQv⟩ := hω
  refine ⟨v, hv0, ?_⟩
  rwa [Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere hω' T]

/-- Points on the same axial sphere have identical quadratic $S$-pencil kernels. -/
theorem ker_sQuadraticPencil_eq_of_mem_sAxialSphere (T : E →L[ℍᵐᵒᵖ] E) {ω ω' : ℍ}
    (h : ω' ∈ Quaternion.sAxialSphere ω) :
    LinearMap.ker ((Quaternion.sQuadraticPencil ω' T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) =
      LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) := by
  rw [Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere h T]

private theorem mul_sQuadraticPencil_of_conj {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} (Q : (E →L[ℍᵐᵒᵖ] E)ˣ)
    (hQ : (Q : E →L[ℍᵐᵒᵖ] E) * T₁ = T₂ * (Q : E →L[ℍᵐᵒᵖ] E)) (s : ℍ) :
    (Q : E →L[ℍᵐᵒᵖ] E) * Quaternion.sQuadraticPencil s T₁ =
      Quaternion.sQuadraticPencil s T₂ * (Q : E →L[ℍᵐᵒᵖ] E) := by
  have hQ2 : (Q : E →L[ℍᵐᵒᵖ] E) * T₁ ^ 2 = T₂ ^ 2 * (Q : E →L[ℍᵐᵒᵖ] E) := by
    calc (Q : E →L[ℍᵐᵒᵖ] E) * T₁ ^ 2
        = ((Q : E →L[ℍᵐᵒᵖ] E) * T₁) * T₁ := by rw [pow_two, mul_assoc]
      _ = (T₂ * (Q : E →L[ℍᵐᵒᵖ] E)) * T₁ := by rw [hQ]
      _ = T₂ * ((Q : E →L[ℍᵐᵒᵖ] E) * T₁) := by rw [mul_assoc]
      _ = T₂ * (T₂ * (Q : E →L[ℍᵐᵒᵖ] E)) := by rw [hQ]
      _ = T₂ ^ 2 * (Q : E →L[ℍᵐᵒᵖ] E) := by rw [pow_two, mul_assoc]
  rw [Quaternion.sQuadraticPencil_def, Quaternion.sQuadraticPencil_def]
  simp only [mul_add, mul_sub, add_mul, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, one_mul, hQ, hQ2]

/-- Quaternionic operator similarity preserves the $S$-spectrum. -/
theorem IsQuatSimilarOp.sSpectrum_eq {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (h : IsQuatSimilarOp T₁ T₂) :
    Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T₁ = Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T₂ := by
  obtain ⟨Q, hQ⟩ := h
  ext s
  simp only [Quaternion.mem_sSpectrum_iff]
  have hconj : Quaternion.sQuadraticPencil s T₂ =
      (Q : E →L[ℍᵐᵒᵖ] E) * Quaternion.sQuadraticPencil s T₁ * (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) := by
    rw [mul_sQuadraticPencil_of_conj Q hQ s, mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Units.isUnit_mul_units, Units.isUnit_units_mul]

/-- Quaternionic operator similarity preserves the $S$-point spectrum. -/
theorem IsQuatSimilarOp.sPointSpectrum_eq {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (h : IsQuatSimilarOp T₁ T₂) :
    sPointSpectrum T₁ = sPointSpectrum T₂ := by
  have hsub : ∀ {A B : E →L[ℍᵐᵒᵖ] E}, IsQuatSimilarOp A B →
      sPointSpectrum A ⊆ sPointSpectrum B := by
    rintro A B ⟨Q, hQ⟩ s ⟨v, hv0, hv⟩
    refine ⟨(Q : E →L[ℍᵐᵒᵖ] E) v, ?_, ?_⟩
    · intro hQv
      have h1 : (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) ((Q : E →L[ℍᵐᵒᵖ] E) v) = 0 := by rw [hQv, map_zero]
      exact hv0 ((DFunLike.congr_fun Q.inv_mul v).symm.trans h1)
    · calc Quaternion.sQuadraticPencil s B ((Q : E →L[ℍᵐᵒᵖ] E) v)
          = (Quaternion.sQuadraticPencil s B * (Q : E →L[ℍᵐᵒᵖ] E)) v := rfl
        _ = ((Q : E →L[ℍᵐᵒᵖ] E) * Quaternion.sQuadraticPencil s A) v := by
            rw [mul_sQuadraticPencil_of_conj Q hQ s]
        _ = (Q : E →L[ℍᵐᵒᵖ] E) (Quaternion.sQuadraticPencil s A v) := rfl
        _ = 0 := by rw [hv, map_zero]
  exact Subset.antisymm (hsub h) (hsub h.symm)

/-- Quaternionic operator similarity preserves membership in the quaternionic Cowen--Douglas
class $B_n^s(\Omega_q)$. -/
theorem IsQuatSimilarOp.isQuatCowenDouglas [NormSMulClass ℍᵐᵒᵖ E] {n : ℕ} {Ω_q : Set ℍ}
    {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} (h : IsQuatSimilarOp T₁ T₂) (hT₁ : IsQuatCowenDouglas n Ω_q T₁) :
    IsQuatCowenDouglas n Ω_q T₂ := by
  obtain ⟨Q, hQ⟩ := h
  have hQQinv (z : E) : (Q : E →L[ℍᵐᵒᵖ] E) ((↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) z) = z :=
    DFunLike.congr_fun Q.mul_inv z
  have hQinvQ (z : E) : (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) ((Q : E →L[ℍᵐᵒᵖ] E) z) = z :=
    DFunLike.congr_fun Q.inv_mul z
  let eQ : E ≃L[ℍᵐᵒᵖ] E :=
    { toLinearEquiv :=
        { toFun := (Q : E →L[ℍᵐᵒᵖ] E)
          invFun := (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E)
          left_inv := hQinvQ
          right_inv := hQQinv
          map_add' := (Q : E →L[ℍᵐᵒᵖ] E).map_add
          map_smul' := (Q : E →L[ℍᵐᵒᵖ] E).map_smul }
      continuous_toFun := (Q : E →L[ℍᵐᵒᵖ] E).continuous
      continuous_invFun := (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E).continuous }
  have hker (ω : ℍ) :
      LinearMap.ker ((Quaternion.sQuadraticPencil ω T₂ : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) =
        (LinearMap.ker ((Quaternion.sQuadraticPencil ω T₁ : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)).map
          eQ.toLinearEquiv.toLinearMap := by
    ext y
    rw [LinearMap.mem_ker, Submodule.mem_map]
    constructor
    · intro hy
      change Quaternion.sQuadraticPencil ω T₂ y = 0 at hy
      refine ⟨(↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) y, ?_, hQQinv y⟩
      rw [LinearMap.mem_ker]
      change Quaternion.sQuadraticPencil ω T₁ ((↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) y) = 0
      have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_conj Q hQ ω)
        ((↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) y)
      change (Q : E →L[ℍᵐᵒᵖ] E) (Quaternion.sQuadraticPencil ω T₁ ((↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) y)) =
        Quaternion.sQuadraticPencil ω T₂ ((Q : E →L[ℍᵐᵒᵖ] E) ((↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) y)) at hcomm
      rw [hQQinv y, hy] at hcomm
      have hinv := congrArg (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) hcomm
      rw [map_zero] at hinv
      exact (hQinvQ _).symm.trans hinv
    · rintro ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker] at hx
      change Quaternion.sQuadraticPencil ω T₁ x = 0 at hx
      change Quaternion.sQuadraticPencil ω T₂ ((Q : E →L[ℍᵐᵒᵖ] E) x) = 0
      have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_conj Q hQ ω) x
      change (Q : E →L[ℍᵐᵒᵖ] E) (Quaternion.sQuadraticPencil ω T₁ x) =
        Quaternion.sQuadraticPencil ω T₂ ((Q : E →L[ℍᵐᵒᵖ] E) x) at hcomm
      rw [← hcomm, hx, map_zero]
  rw [isQuatCowenDouglas_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (IsQuatSimilarOp.sSpectrum_eq ⟨Q, hQ⟩)]
    exact hT₁.subset_sSpectrum
  · intro ω hω
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := hT₁.surjective hω ((↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) y)
    refine ⟨(Q : E →L[ℍᵐᵒᵖ] E) x, ?_⟩
    change Quaternion.sQuadraticPencil ω T₂ ((Q : E →L[ℍᵐᵒᵖ] E) x) = y
    have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_conj Q hQ ω) x
    change (Q : E →L[ℍᵐᵒᵖ] E) (Quaternion.sQuadraticPencil ω T₁ x) =
      Quaternion.sQuadraticPencil ω T₂ ((Q : E →L[ℍᵐᵒᵖ] E) x) at hcomm
    rw [← hcomm, hx, hQQinv y]
  · have hImg :
        (⋃ ω ∈ Ω_q,
          (LinearMap.ker ((Quaternion.sQuadraticPencil ω T₂ : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
            Set E)) =
        eQ.toLinearEquiv.toLinearMap '' (⋃ ω ∈ Ω_q,
          (LinearMap.ker ((Quaternion.sQuadraticPencil ω T₁ : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
            Set E)) := by
      simp_rw [hker, Set.image_iUnion]
      rfl
    have hcl : (quatClosedSpan (⋃ ω ∈ Ω_q,
          (LinearMap.ker ((Quaternion.sQuadraticPencil ω T₂ : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) :
            Set E)) : Set E) = Set.univ := by
      rw [quatClosedSpan_def, Submodule.topologicalClosure_coe, hImg, ← Submodule.map_span]
      change closure (eQ.toHomeomorph '' _) = Set.univ
      rw [← eQ.toHomeomorph.image_closure, ← Submodule.topologicalClosure_coe,
        ← quatClosedSpan_def, hT₁.quatClosedSpan_ker_eq_top, Submodule.top_coe,
        Set.image_univ, eQ.toHomeomorph.range_coe]
    exact SetLike.coe_injective (hcl.trans Submodule.top_coe.symm)
  · intro ω hω
    rw [hker ω]
    have heq := (eQ.toLinearEquiv.submoduleMap
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T₁ : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E))).rank_eq
    rw [← heq]
    exact hT₁.rank_ker_eq hω

/-- Quaternionic unitary equivalence preserves membership in $B_n^s(\Omega_q)$. -/
theorem IsQuatUnitarilyEquiv.isQuatCowenDouglas {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Module ℍᵐᵒᵖ F] [NormSMulClass ℍᵐᵒᵖ F] [IsScalarTower ℝ ℍᵐᵒᵖ F]
    [CompleteSpace F] {n : ℕ} {Ω_q : Set ℍ} {T₁ T₂ : F →L[ℍᵐᵒᵖ] F}
    (h : IsQuatUnitarilyEquiv T₁ T₂) (hT₁ : IsQuatCowenDouglas n Ω_q T₁) :
    IsQuatCowenDouglas n Ω_q T₂ :=
  h.isQuatSimilarOp.isQuatCowenDouglas hT₁

/-- Pointwise factorization of the quadratic $S$-pencil:
$Q_s(T) y = (T - \mathbf{I} s)((T - \mathbf{I} \bar{s}) y)$. -/
theorem sQuadraticPencil_apply_eq_rightShift_comp (T : E →L[ℍᵐᵒᵖ] E) (s : ℍ) (y : E) :
    Quaternion.sQuadraticPencil s T y = T (T y - y <• star s) - (T y - y <• star s) <• s := by
  have hadd : s + star s = ((2 * s.re : ℝ) : ℍ) := by
    ext <;> simp [two_mul]
  have hmul : star s * s = ((‖s‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  rw [Quaternion.sQuadraticPencil_def]
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, smul_sub]
  change T (T y) - (2 * s.re) • T y + ‖s‖ ^ 2 • y =
    T (T y) - T (y <• star s) - ((T y) <• s - (y <• star s) <• s)
  rw [T.map_smul, smul_op_mul, hmul, smul_coe_real]
  have hlin : (T y) <• star s + (T y) <• s = (2 * s.re) • T y := by
    rw [← add_smul, ← op_add, add_comm, hadd]
    exact smul_coe_real (T y) (2 * s.re)
  rw [← hlin]
  abel

/-- Commuted pointwise factorization of the quadratic $S$-pencil:
$Q_s(T) y = (T - \mathbf{I} \bar{s})((T - \mathbf{I} s) y)$. -/
theorem sQuadraticPencil_apply_eq_rightShift_comp_star (T : E →L[ℍᵐᵒᵖ] E) (s : ℍ) (y : E) :
    Quaternion.sQuadraticPencil s T y = T (T y - y <• s) - (T y - y <• s) <• star s := by
  have h := sQuadraticPencil_apply_eq_rightShift_comp T (star s) y
  rwa [Quaternion.sQuadraticPencil_star, star_star] at h

/-- The right eigenvalue set equals the $S$-point spectrum: $\sigma_r(T) = \sigma_{sp}(T)$. -/
theorem rightEigenvalues_eq_sPointSpectrum (T : E →L[ℍᵐᵒᵖ] E) :
    rightEigenvalues T = sPointSpectrum T := by
  ext s
  simp only [mem_rightEigenvalues_iff, mem_sPointSpectrum_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨x, hx0, ?_⟩
    rw [sQuadraticPencil_apply_eq_rightShift_comp_star, hx, sub_self, map_zero, smul_zero, sub_self]
  · rintro ⟨x, hx0, hx⟩
    rw [sQuadraticPencil_apply_eq_rightShift_comp] at hx
    by_cases hw : T x - x <• star s = 0
    · have hstar : star s ∈ rightEigenvalues T := ⟨x, hx0, sub_eq_zero.mp hw⟩
      have hmem : s ∈ Quaternion.sAxialSphere (star s) :=
        Quaternion.mem_sAxialSphere_comm.mp (Quaternion.star_mem_sAxialSphere s)
      exact isAxiallySymmetric_rightEigenvalues T hstar hmem
    · exact ⟨T x - x <• star s, hw, sub_eq_zero.mp hx⟩

/-- For every non-real $\omega \in \mathbb{H}$, $\ker Q_\omega(T)$ equals the algebraic right
quaternionic linear span of $\ker(T - \mathbf{I}\omega)$. -/
theorem ker_sQuadraticPencil_eq_span_rightEigenspace (T : E →L[ℍᵐᵒᵖ] E) {ω : ℍ} (hω : ω.im ≠ 0) :
    LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) =
      Submodule.span ℍᵐᵒᵖ (rightEigenspace T ω) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    change Quaternion.sQuadraticPencil ω T x = 0 at hx
    have hu : T x - x <• star ω ∈ rightEigenspace T ω := by
      rw [mem_rightEigenspace_iff]
      have h1 := sQuadraticPencil_apply_eq_rightShift_comp T ω x
      rw [hx] at h1
      exact sub_eq_zero.mp h1.symm
    have hw : T x - x <• ω ∈ rightEigenspace T (star ω) := by
      rw [mem_rightEigenspace_iff]
      have h1 := sQuadraticPencil_apply_eq_rightShift_comp_star T ω x
      rw [hx] at h1
      exact sub_eq_zero.mp h1.symm
    obtain ⟨u, hu_norm, hu_eq⟩ :=
      Quaternion.mem_sAxialSphere_iff_exists_norm_one_conj.mp (Quaternion.star_mem_sAxialSphere ω)
    have hu0 : u ≠ 0 := by
      intro h; rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    set q : ℍ := u⁻¹
    have hq0 : q ≠ 0 := inv_ne_zero hu0
    have hstar_eq : q⁻¹ * ω * q = star ω := by simpa [q, inv_inv] using hu_eq
    have hw_img : T x - x <• ω ∈ (fun v : E ↦ v <• q) '' rightEigenspace T ω := by
      rw [← rightEigenspace_conj T ω hq0, hstar_eq]
      exact hw
    obtain ⟨v, hv, hvq⟩ := hw_img
    dsimp only at hvq
    have hdiff : (T x - x <• star ω) - v <• q = x <• (ω - star ω) := by
      rw [hvq]
      rw [op_sub, sub_smul]
      abel
    have hd0 : ω - star ω ≠ 0 := by
      intro h0
      apply hω
      have hre := Quaternion.re_add_im ω
      have hsub : ω - star ω = (2 : ℝ) • ω.im := by
        ext <;> simp [two_mul]
      rw [hsub] at h0
      exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
    have hx_eq : x = ((T x - x <• star ω) - v <• q) <• (ω - star ω)⁻¹ := by
      rw [hdiff, smul_op_mul, mul_inv_cancel₀ hd0]
      change x = op (1 : ℍ) • x
      rw [op_one, one_smul]
    rw [hx_eq]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hu) ?_)
    exact Submodule.smul_mem _ (op q) (Submodule.subset_span hv)
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change Quaternion.sQuadraticPencil ω T x = 0
    rw [sQuadraticPencil_apply_eq_rightShift_comp_star, mem_rightEigenspace_iff.mp hx, sub_self,
      map_zero, smul_zero, sub_self]

/-- For every non-real $\omega \in \mathbb{H}$, $\ker Q_\omega(T)$ coincides with the closed right
quaternionic linear span $\bigvee_{\mathbb{H}} \ker(T - \mathbf{I}\omega)$. -/
theorem ker_sQuadraticPencil_eq_quatClosedSpan_rightEigenspace [NormSMulClass ℍᵐᵒᵖ E]
    (T : E →L[ℍᵐᵒᵖ] E) {ω : ℍ} (hω : ω.im ≠ 0) :
    (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) : Set E) =
      (quatClosedSpan (rightEigenspace T ω) : Set E) := by
  have hclosed : IsClosed
      (LinearMap.ker ((Quaternion.sQuadraticPencil ω T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) : Set E) :=
    isClosed_eq (Quaternion.sQuadraticPencil ω T).continuous continuous_const
  rw [quatClosedSpan_def, Submodule.topologicalClosure_coe,
    ← ker_sQuadraticPencil_eq_span_rightEigenspace T hω, hclosed.closure_eq]

end AxialSymmetryAndSimilarity

/-! ### 4. Complex-to-Quaternionic Eigenspace Basis Bridge -/

section ComplexEigenspaceBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Membership in $\ker(T_{\mathbb{C}} - \omega I)$ is equivalent to membership of the underlying
quaternionic vector in $\ker(T - \mathbf{I}\omega)$. -/
@[grind =]
theorem mem_ker_toComplexCLM_sub_iff (T : E →L[ℍᵐᵒᵖ] E) (ω : ℂ) (v : ComplexRep E) :
    v ∈ LinearMap.ker
      ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
        ComplexRep E →ₗ[ℂ] ComplexRep E) ↔
      v.toQuat ∈ rightEigenspace T (ω : ℍ) := by
  rw [LinearMap.mem_ker, mem_rightEigenspace_iff]
  change toComplexCLM T v - ω • v = 0 ↔ T v.toQuat = v.toQuat <• (ω : ℍ)
  rw [sub_eq_zero, ComplexRep.ext_iff, toComplexCLM_apply, ComplexRep.toQuat_smul_complex]

/-- Surjectivity of $T_{\mathbb{C}} - \bar{\omega} I$ is equivalent to surjectivity of
$T_{\mathbb{C}} - \omega I$. -/
theorem surjective_toComplexCLM_sub_star_iff (T : E →L[ℍᵐᵒᵖ] E) (ω : ℂ) :
    Function.Surjective (toComplexCLM T - star ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) ↔
      Function.Surjective (toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) := by
  have hdir : ∀ z : ℂ,
      Function.Surjective (toComplexCLM T - z • (1 : ComplexRep E →L[ℂ] ComplexRep E)) →
      Function.Surjective (toComplexCLM T - star z • (1 : ComplexRep E →L[ℂ] ComplexRep E)) := by
    intro z hsurj y
    obtain ⟨v, hv⟩ := hsurj (-quatJ y)
    refine ⟨quatJ v, ?_⟩
    rw [← quatJ_sub_smul, hv, map_neg, quatJ_quatJ, neg_neg]
  exact ⟨fun h ↦ by simpa [star_star] using hdir (star ω) h, hdir ω⟩

/-- Surjectivity of $T_{\mathbb{C}} - \omega I$ is equivalent to surjectivity of the quadratic
$S$-pencil $Q_\omega(T)$. -/
theorem surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil
    (T : E →L[ℍᵐᵒᵖ] E) (ω : ℂ) :
    Function.Surjective (toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) ↔
      Function.Surjective (Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) := by
  have hQ_iff :
      Function.Surjective (Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) ↔
      Function.Surjective (toComplexCLM (Quaternion.sQuadraticPencil (ω : ℍ) T)) := by
    constructor
    · intro h y
      obtain ⟨x, hx⟩ := h y.toQuat
      exact ⟨ComplexRep.ofQuat x, ComplexRep.ext hx⟩
    · intro h y
      obtain ⟨v, hv⟩ := h (ComplexRep.ofQuat y)
      exact ⟨v.toQuat, congrArg ComplexRep.toQuat hv⟩
  rw [hQ_iff, toComplexCLM_sQuadraticPencil]
  constructor
  · intro h
    exact h.comp ((surjective_toComplexCLM_sub_star_iff T ω).mpr h)
  · intro h
    change Function.Surjective
      (⇑(toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) ∘
        ⇑(toComplexCLM T - star ω • (1 : ComplexRep E →L[ℂ] ComplexRep E))) at h
    exact h.of_comp

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem rightEigenspace_smul_coeComplex (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} {x : E}
    (hx : x ∈ rightEigenspace T (ω : ℍ)) (z : ℂ) :
    x <• (z : ℍ) ∈ rightEigenspace T (ω : ℍ) := by
  rw [mem_rightEigenspace_iff] at hx ⊢
  calc T (x <• (z : ℍ))
      = (T x) <• (z : ℍ) := T.map_smul _ x
    _ = (x <• (ω : ℍ)) <• (z : ℍ) := by rw [hx]
    _ = x <• ((ω : ℍ) * (z : ℍ)) := smul_op_mul x _ _
    _ = x <• ((z : ℍ) * (ω : ℍ)) := by
        rw [← Quaternion.coeComplex_mul, mul_comm ω z, Quaternion.coeComplex_mul]
    _ = (x <• (z : ℍ)) <• (ω : ℍ) := (smul_op_mul x _ _).symm

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem rightEigenspace_smul_imJ (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} {x : E}
    (hx : x ∈ rightEigenspace T (ω : ℍ)) :
    x <• (⟨0, 0, 1, 0⟩ : ℍ) ∈ rightEigenspace T (star (ω : ℍ)) := by
  have hj0 : (⟨0, 0, 1, 0⟩ : ℍ) ≠ 0 :=
    Quaternion.ne_zero_of_mem_imaginaryUnitSphere Quaternion.imJ_mem_imaginaryUnitSphere
  rw [← inv_imJ_mul_coeComplex_mul_imJ ω, rightEigenspace_conj T (ω : ℍ) hj0]
  exact ⟨x, hx, rfl⟩

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- Every $x \in \ker Q_\omega(T)$ with $\mathrm{Im}(\omega) \neq 0$ admits a unique decomposition
$x = p_1 + p_2 \mathbf{j}$ with $p_1, p_2 \in \ker(T - \mathbf{I}\omega)$. -/
theorem existsUnique_decomp_mem_ker_sQuadraticPencil
    (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} (hω : ω.im ≠ 0) {x : E}
    (hx : x ∈ LinearMap.ker
      ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) :
    ∃! p : E × E, p.1 ∈ rightEigenspace T (ω : ℍ) ∧ p.2 ∈ rightEigenspace T (ω : ℍ) ∧
      x = p.1 + p.2 <• (⟨0, 0, 1, 0⟩ : ℍ) := by
  rw [LinearMap.mem_ker] at hx
  change Quaternion.sQuadraticPencil (ω : ℍ) T x = 0 at hx
  set dℂ : ℂ := ω - star ω
  have hdℂ : dℂ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [dℂ, Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
      Complex.zero_im] at him
    exact hω (by linarith)
  have hd_eq : (dℂ : ℍ) = (ω : ℍ) - star (ω : ℍ) := by
    ext <;> simp [dℂ]
  have hd0 : (dℂ : ℍ) ≠ 0 := by
    intro h0
    exact hdℂ (coeComplex_injective_quat (h0.trans Quaternion.coeComplex_zero.symm))
  set u : E := T x - x <• star (ω : ℍ)
  set w : E := T x - x <• (ω : ℍ)
  have hu : u ∈ rightEigenspace T (ω : ℍ) := by
    rw [mem_rightEigenspace_iff]
    have h1 := sQuadraticPencil_apply_eq_rightShift_comp T (ω : ℍ) x
    rw [hx] at h1
    exact sub_eq_zero.mp h1.symm
  have hw : w ∈ rightEigenspace T (star (ω : ℍ)) := by
    rw [mem_rightEigenspace_iff]
    have h1 := sQuadraticPencil_apply_eq_rightShift_comp_star T (ω : ℍ) x
    rw [hx] at h1
    exact sub_eq_zero.mp h1.symm
  set p₁ : E := u <• ((dℂ⁻¹ : ℂ) : ℍ)
  set p₂ : E := (w <• (((-dℂ)⁻¹ : ℂ) : ℍ)) <• (-(⟨0, 0, 1, 0⟩ : ℍ))
  have hp₁ : p₁ ∈ rightEigenspace T (ω : ℍ) :=
    rightEigenspace_smul_coeComplex T hu dℂ⁻¹
  have hp₂ : p₂ ∈ rightEigenspace T (ω : ℍ) := by
    have hw' : w <• (((-dℂ)⁻¹ : ℂ) : ℍ) ∈ rightEigenspace T (star (ω : ℍ)) := by
      have hstar_eq : star (ω : ℍ) = ((star ω : ℂ) : ℍ) := by ext <;> simp
      rw [hstar_eq] at hw ⊢
      exact rightEigenspace_smul_coeComplex T hw (-dℂ)⁻¹
    have hnj0 : (-(⟨0, 0, 1, 0⟩ : ℍ)) ≠ 0 := neg_ne_zero.mpr
      (Quaternion.ne_zero_of_mem_imaginaryUnitSphere Quaternion.imJ_mem_imaginaryUnitSphere)
    have hconj : (-(⟨0, 0, 1, 0⟩ : ℍ))⁻¹ * star (ω : ℍ) * (-(⟨0, 0, 1, 0⟩ : ℍ)) = (ω : ℍ) := by
      have hinv : (-(⟨0, 0, 1, 0⟩ : ℍ))⁻¹ = (⟨0, 0, 1, 0⟩ : ℍ) := by
        rw [inv_neg, Quaternion.inv_eq_neg_of_mem_imaginaryUnitSphere
          Quaternion.imJ_mem_imaginaryUnitSphere, neg_neg]
      rw [hinv, mul_neg, mul_assoc]
      have hstar_eq : star (ω : ℍ) = ((star ω : ℂ) : ℍ) := by ext <;> simp
      rw [hstar_eq, coeComplex_mul_imJ, star_star, ← mul_assoc, imJ_mul_imJ, neg_mul, one_mul,
        neg_neg]
    rw [← hconj, rightEigenspace_conj T (star (ω : ℍ)) hnj0]
    exact ⟨w <• (((-dℂ)⁻¹ : ℂ) : ℍ), hw', rfl⟩
  have hp₂j : p₂ <• (⟨0, 0, 1, 0⟩ : ℍ) = -(w <• ((dℂ⁻¹ : ℂ) : ℍ)) := by
    dsimp only [p₂]
    rw [smul_op_mul, neg_mul, imJ_mul_imJ, neg_neg]
    change op (1 : ℍ) • (w <• (((-dℂ)⁻¹ : ℂ) : ℍ)) = _
    rw [op_one, one_smul, inv_neg, coeComplex_neg_quat, op_neg, neg_smul]
  have hsum : x = p₁ + p₂ <• (⟨0, 0, 1, 0⟩ : ℍ) := by
    rw [hp₂j]
    dsimp only [p₁]
    rw [← sub_eq_add_neg, ← smul_sub]
    have huw : u - w = x <• (dℂ : ℍ) := by
      dsimp only [u, w]
      rw [hd_eq, op_sub, sub_smul]
      abel
    rw [huw, smul_op_mul, ← Quaternion.coeComplex_mul, mul_inv_cancel₀ hdℂ,
      Quaternion.coeComplex_one]
    change x = op (1 : ℍ) • x
    rw [op_one, one_smul]
  refine ⟨(p₁, p₂), ⟨hp₁, hp₂, hsum⟩, ?_⟩
  rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂, hqsum⟩
  have hq₂j : q₂ <• (⟨0, 0, 1, 0⟩ : ℍ) ∈ rightEigenspace T (star (ω : ℍ)) :=
    rightEigenspace_smul_imJ T hq₂
  have hTx : T x = q₁ <• (ω : ℍ) + (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ)) <• star (ω : ℍ) := by
    rw [hqsum, map_add, mem_rightEigenspace_iff.mp hq₁, mem_rightEigenspace_iff.mp hq₂j]
  have hu_eq : u = q₁ <• (dℂ : ℍ) := by
    dsimp only [u]
    rw [hTx, hqsum, smul_add, hd_eq]
    change (op (ω : ℍ) • q₁ + op (star (ω : ℍ)) • (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ))) -
        (op (star (ω : ℍ)) • q₁ + op (star (ω : ℍ)) • (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ))) =
      op ((ω : ℍ) - star (ω : ℍ)) • q₁
    rw [op_sub, sub_smul]
    abel
  have hw_eq : w = (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ)) <• ((-dℂ : ℂ) : ℍ) := by
    dsimp only [w]
    rw [hTx, hqsum, smul_add, coeComplex_neg_quat, hd_eq]
    change (op (ω : ℍ) • q₁ + op (star (ω : ℍ)) • (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ))) -
        (op (ω : ℍ) • q₁ + op (ω : ℍ) • (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ))) =
      op (-((ω : ℍ) - star (ω : ℍ))) • (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ))
    rw [neg_sub, op_sub, sub_smul]
    abel
  apply Prod.ext
  · dsimp only [p₁]
    rw [hu_eq, smul_op_mul, ← Quaternion.coeComplex_mul, mul_inv_cancel₀ hdℂ,
      Quaternion.coeComplex_one]
    change q₁ = op (1 : ℍ) • q₁
    rw [op_one, one_smul]
  · dsimp only [p₂]
    rw [hw_eq, smul_op_mul (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ)), ← Quaternion.coeComplex_mul,
      mul_inv_cancel₀ (neg_ne_zero.mpr hdℂ), Quaternion.coeComplex_one]
    change q₂ = (op (1 : ℍ) • (q₂ <• (⟨0, 0, 1, 0⟩ : ℍ))) <• (-(⟨0, 0, 1, 0⟩ : ℍ))
    rw [op_one, one_smul, smul_op_mul, mul_neg, imJ_mul_imJ, neg_neg]
    change q₂ = op (1 : ℍ) • q₂
    rw [op_one, one_smul]

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem sum_smul_coeComplex_mem_rightEigenspace (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} {ι : Type*}
    {v : ι → E} (hv : ∀ i, v i ∈ rightEigenspace T (ω : ℍ)) (s : Finset ι) (c : ι → ℂ) :
    (∑ i ∈ s, v i <• (c i : ℍ)) ∈ rightEigenspace T (ω : ℍ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rightEigenspace_add T (ω : ℍ) (rightEigenspace_smul_coeComplex T (hv a) (c a)) ih

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem decomp_sum_quatOp {ι : Type*} (v : ι → E) (s : Finset ι) (q : ι → ℍᵐᵒᵖ) :
    ∑ i ∈ s, q i • v i =
      (∑ i ∈ s, v i <• (Quaternion.cFst (unop (q i)) : ℍ)) +
      (∑ i ∈ s, v i <• (Quaternion.cSnd (unop (q i)) : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_op_mul]
  change op (unop (q i)) • v i =
    op (Quaternion.cFst (unop (q i)) : ℍ) • v i +
    op ((Quaternion.cSnd (unop (q i)) : ℍ) * ⟨0, 0, 1, 0⟩) • v i
  have hjc : (Quaternion.cFst (unop (q i)) : ℍ) +
      (Quaternion.cSnd (unop (q i)) : ℍ) * ⟨0, 0, 1, 0⟩ = unop (q i) :=
    Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (unop (q i))
  rw [← add_smul, ← op_add, hjc]

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem ofQuat_sum_smul_coeComplex {ι : Type*} (v : ι → E) (s : Finset ι) (c : ι → ℂ) :
    ComplexRep.ofQuat (∑ i ∈ s, v i <• (c i : ℍ)) =
      ∑ i ∈ s, c i • ComplexRep.ofQuat (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ComplexRep.ofQuat_add,
      ComplexRep.ofQuat_op_smul_coeComplex, ih]

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- For a family of right $\omega$-eigenvectors ($\mathrm{Im}(\omega) \neq 0$), right quaternionic
linear independence is equivalent to complex linear independence in `(E)_ℂ`. -/
theorem linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace
    (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} (hω : ω.im ≠ 0) {ι : Type*} {v : ι → E}
    (hv : ∀ i, v i ∈ rightEigenspace T (ω : ℍ)) :
    LinearIndependent ℍᵐᵒᵖ v ↔
      LinearIndependent ℂ (fun i ↦ ComplexRep.ofQuat (v i)) := by
  rw [linearIndependent_iff', linearIndependent_iff']
  constructor
  · intro hH s c hsum i hi
    have hq : ∑ k ∈ s, op (c k : ℍ) • v k = 0 := by
      have h1 := congrArg ComplexRep.toQuat hsum
      rw [ComplexRep.toQuat_zero] at h1
      rwa [← ofQuat_sum_smul_coeComplex v s c] at h1
    have h0 := hH s (fun k ↦ op (c k : ℍ)) hq i hi
    have hcoe : (c i : ℍ) = 0 := congrArg unop h0
    exact coeComplex_injective_quat (hcoe.trans Quaternion.coeComplex_zero.symm)
  · intro hC s q hsum i hi
    rw [decomp_sum_quatOp] at hsum
    have hp₁ := sum_smul_coeComplex_mem_rightEigenspace T hv s
      (fun k ↦ Quaternion.cFst (unop (q k)))
    have hp₂ := sum_smul_coeComplex_mem_rightEigenspace T hv s
      (fun k ↦ Quaternion.cSnd (unop (q k)))
    have hzero := existsUnique_decomp_mem_ker_sQuadraticPencil T hω (x := (0 : E)) (by simp)
    have hpair :
        (∑ k ∈ s, v k <• (Quaternion.cFst (unop (q k)) : ℍ),
         ∑ k ∈ s, v k <• (Quaternion.cSnd (unop (q k)) : ℍ)) = ((0 : E), (0 : E)) :=
      hzero.unique
        ⟨hp₁, hp₂, hsum.symm⟩
        ⟨rightEigenspace_zero T (ω : ℍ), rightEigenspace_zero T (ω : ℍ), by simp⟩
    have h1 : ∑ k ∈ s, Quaternion.cFst (unop (q k)) • ComplexRep.ofQuat (v k) = 0 := by
      rw [← ofQuat_sum_smul_coeComplex, (Prod.mk.inj hpair).1, ComplexRep.ofQuat_zero]
    have h2 : ∑ k ∈ s, Quaternion.cSnd (unop (q k)) • ComplexRep.ofQuat (v k) = 0 := by
      rw [← ofQuat_sum_smul_coeComplex, (Prod.mk.inj hpair).2, ComplexRep.ofQuat_zero]
    have hc1 := hC s (fun k ↦ Quaternion.cFst (unop (q k))) h1 i hi
    have hc2 := hC s (fun k ↦ Quaternion.cSnd (unop (q k))) h2 i hi
    have hunop : unop (q i) = 0 := by
      rw [← Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (unop (q i)), hc1, hc2]
      simp
    exact unop_injective hunop

/-- For a family of right $\omega$-eigenvectors ($\mathrm{Im}(\omega) \neq 0$), spanning
$\ker Q_\omega(T)$ over $\mathbb{H}^{\mathrm{op}}$ is equivalent to spanning
$\ker(T_{\mathbb{C}} - \omega I)$ over $\mathbb{C}$. -/
theorem span_quatOp_eq_ker_sQuadraticPencil_iff_complex
    (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} (hω : ω.im ≠ 0) {ι : Type*} {v : ι → E}
    (hv : ∀ i, v i ∈ rightEigenspace T (ω : ℍ)) :
    Submodule.span ℍᵐᵒᵖ (Set.range v) =
      LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) ↔
    Submodule.span ℂ (Set.range (fun i ↦ ComplexRep.ofQuat (v i))) =
      LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
        ComplexRep E →ₗ[ℂ] ComplexRep E) := by
  have hle_H : Submodule.span ℍᵐᵒᵖ (Set.range v) ≤
      LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change Quaternion.sQuadraticPencil (ω : ℍ) T (v i) = 0
    rw [sQuadraticPencil_apply_eq_rightShift_comp_star, mem_rightEigenspace_iff.mp (hv i),
      sub_self, map_zero, smul_zero, sub_self]
  have hle_C : Submodule.span ℂ (Set.range (fun i ↦ ComplexRep.ofQuat (v i))) ≤
      LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
        ComplexRep E →ₗ[ℂ] ComplexRep E) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_ker_toComplexCLM_sub_iff T ω (ComplexRep.ofQuat (v i))).mpr (hv i)
  constructor
  · intro hH
    refine le_antisymm hle_C fun w hw ↦ ?_
    have hwR : w.toQuat ∈ rightEigenspace T (ω : ℍ) :=
      (mem_ker_toComplexCLM_sub_iff T ω w).mp hw
    have hwQ : w.toQuat ∈
        LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) := by
      rw [LinearMap.mem_ker]
      change Quaternion.sQuadraticPencil (ω : ℍ) T w.toQuat = 0
      rw [sQuadraticPencil_apply_eq_rightShift_comp_star, mem_rightEigenspace_iff.mp hwR,
        sub_self, map_zero, smul_zero, sub_self]
    have huniq := existsUnique_decomp_mem_ker_sQuadraticPencil T hω hwQ
    rw [← hH, Finsupp.mem_span_range_iff_exists_finsupp] at hwQ
    obtain ⟨c, hc⟩ := hwQ
    rw [Finsupp.sum] at hc
    have hdecomp := decomp_sum_quatOp v c.support (fun i ↦ c i)
    rw [hc] at hdecomp
    have hpair :
        (w.toQuat, (0 : E)) =
        (∑ i ∈ c.support, v i <• (Quaternion.cFst (unop (c i)) : ℍ),
         ∑ i ∈ c.support, v i <• (Quaternion.cSnd (unop (c i)) : ℍ)) :=
      huniq.unique
        ⟨hwR, rightEigenspace_zero T (ω : ℍ), by simp⟩
        ⟨sum_smul_coeComplex_mem_rightEigenspace T hv c.support
          (fun i ↦ Quaternion.cFst (unop (c i))),
         sum_smul_coeComplex_mem_rightEigenspace T hv c.support
          (fun i ↦ Quaternion.cSnd (unop (c i))),
         hdecomp⟩
    have hw_eq : w = ∑ i ∈ c.support,
        Quaternion.cFst (unop (c i)) • ComplexRep.ofQuat (v i) := by
      rw [← ofQuat_sum_smul_coeComplex, ← (Prod.mk.inj hpair).1]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hC
    refine le_antisymm hle_H fun x hx ↦ ?_
    obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂, hxsum⟩, _⟩ :=
      existsUnique_decomp_mem_ker_sQuadraticPencil T hω hx
    have hmem_span : ∀ y : E, y ∈ rightEigenspace T (ω : ℍ) →
        y ∈ Submodule.span ℍᵐᵒᵖ (Set.range v) := by
      intro y hy
      have hyC : ComplexRep.ofQuat y ∈
          Submodule.span ℂ (Set.range (fun i ↦ ComplexRep.ofQuat (v i))) := by
        rw [hC, mem_ker_toComplexCLM_sub_iff]
        exact hy
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hyC
      obtain ⟨c, hc⟩ := hyC
      rw [Finsupp.sum] at hc
      have hy_eq : y = ∑ i ∈ c.support, op (c i : ℍ) • v i := by
        have h1 := congrArg ComplexRep.toQuat hc
        rw [← ofQuat_sum_smul_coeComplex v c.support (fun i ↦ c i)] at h1
        exact h1.symm
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hxsum]
    exact Submodule.add_mem _ (hmem_span p₁ hp₁)
      (Submodule.smul_mem _ (op (⟨0, 0, 1, 0⟩ : ℍ)) (hmem_span p₂ hp₂))

/-- For $\mathrm{Im}(\omega) \neq 0$, the right quaternionic rank of $\ker Q_\omega(T)$ equals the
complex rank of $\ker(T_{\mathbb{C}} - \omega I)$. -/
theorem rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM
    (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} (hω : ω.im ≠ 0) :
    Module.rank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
    Module.rank ℂ
      (LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
        ComplexRep E →ₗ[ℂ] ComplexRep E)) := by
  set K_H := LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)
  set K_C := LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
    ComplexRep E →ₗ[ℂ] ComplexRep E)
  let b := Module.Basis.ofVectorSpace ℂ K_C
  let ι := Module.Basis.ofVectorSpaceIndex ℂ K_C
  let v : ι → E := fun i ↦ (b i : ComplexRep E).toQuat
  have hv : ∀ i, v i ∈ rightEigenspace T (ω : ℍ) := fun i ↦
    (mem_ker_toComplexCLM_sub_iff T ω (b i : ComplexRep E)).mp (b i).2
  have hvC_eq : (fun i ↦ ComplexRep.ofQuat (v i)) = fun i ↦ (b i : ComplexRep E) := rfl
  have hliC : LinearIndependent ℂ (fun i ↦ ComplexRep.ofQuat (v i)) := by
    rw [hvC_eq]
    exact b.linearIndependent.map' K_C.subtype K_C.ker_subtype
  have hspanC : Submodule.span ℂ (Set.range (fun i ↦ ComplexRep.ofQuat (v i))) = K_C := by
    rw [hvC_eq, show (fun i ↦ (b i : ComplexRep E)) = K_C.subtype ∘ b from rfl,
      Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hliH : LinearIndependent ℍᵐᵒᵖ v :=
    (linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace T hω hv).mpr hliC
  have hspanH : Submodule.span ℍᵐᵒᵖ (Set.range v) = K_H :=
    (span_quatOp_eq_ker_sQuadraticPencil_iff_complex T hω hv).mpr hspanC
  let v' : ι → K_H := fun i ↦ ⟨v i, hspanH ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hliH' : LinearIndependent ℍᵐᵒᵖ v' :=
    LinearIndependent.of_comp K_H.subtype hliH
  have hspanH' : ⊤ ≤ Submodule.span ℍᵐᵒᵖ (Set.range v') := by
    intro x _
    have hx : (x : E) ∈ Submodule.span ℍᵐᵒᵖ (Set.range v) := hspanH.symm ▸ x.2
    rw [show Set.range v = K_H.subtype '' Set.range v' from by rw [← Set.range_comp]; rfl,
      ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact K_H.subtype_injective hyx ▸ hy
  let bH : Module.Basis ι ℍᵐᵒᵖ K_H := Module.Basis.mk hliH' hspanH'
  rw [← bH.mk_eq_rank'', ← b.mk_eq_rank'']

/-- If $\mathrm{rank}_{\mathbb{H}^{\mathrm{op}}} \ker Q_\omega(T) = n$ with
$\mathrm{Im}(\omega) \neq 0$, then there exists an $n$-tuple of right $\omega$-eigenvectors
forming simultaneously an $\mathbb{H}^{\mathrm{op}}$-basis of $\ker Q_\omega(T)$ and a
$\mathbb{C}$-linearly independent family in `(E)_ℂ`. -/
theorem exists_complexBasis_rightEigenspace_of_rank_eq
    (T : E →L[ℍᵐᵒᵖ] E) {ω : ℂ} (hω : ω.im ≠ 0) {n : ℕ}
    (hrank : Module.rank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E)) =
      (n : Cardinal)) :
    ∃ v : Fin n → E,
      (∀ i, v i ∈ rightEigenspace T (ω : ℍ)) ∧
      LinearIndependent ℍᵐᵒᵖ v ∧
      Submodule.span ℍᵐᵒᵖ (Set.range v) =
        LinearMap.ker
          ((Quaternion.sQuadraticPencil (ω : ℍ) T : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) ∧
      LinearIndependent ℂ (fun i ↦ ComplexRep.ofQuat (v i)) := by
  set K_C := LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) :
    ComplexRep E →ₗ[ℂ] ComplexRep E)
  have hrankC : Module.rank ℂ K_C = (n : Cardinal) :=
    (rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM T hω).symm.trans hrank
  have hfd : FiniteDimensional ℂ K_C :=
    Module.rank_lt_aleph0_iff.mp (hrankC.trans_lt Cardinal.natCast_lt_aleph0)
  have hfin : Module.finrank ℂ K_C = n := by
    rw [Module.finrank, hrankC, Cardinal.toNat_natCast]
  let b : Module.Basis (Fin n) ℂ K_C := Module.finBasisOfFinrankEq ℂ K_C hfin
  let v : Fin n → E := fun i ↦ (b i : ComplexRep E).toQuat
  have hv : ∀ i, v i ∈ rightEigenspace T (ω : ℍ) := fun i ↦
    (mem_ker_toComplexCLM_sub_iff T ω (b i : ComplexRep E)).mp (b i).2
  have hvC_eq : (fun i ↦ ComplexRep.ofQuat (v i)) = fun i ↦ (b i : ComplexRep E) := rfl
  have hliC : LinearIndependent ℂ (fun i ↦ ComplexRep.ofQuat (v i)) := by
    rw [hvC_eq]
    exact b.linearIndependent.map' K_C.subtype K_C.ker_subtype
  have hspanC : Submodule.span ℂ (Set.range (fun i ↦ ComplexRep.ofQuat (v i))) = K_C := by
    rw [hvC_eq, show (fun i ↦ (b i : ComplexRep E)) = K_C.subtype ∘ b from rfl,
      Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨v, hv,
    (linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace T hω hv).mpr hliC,
    (span_quatOp_eq_ker_sQuadraticPencil_iff_complex T hω hv).mpr hspanC,
    hliC⟩

end ComplexEigenspaceBridge

end Papers.arxiv_2510_19523
