module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import PaperLib.Analysis.LocallyConvex.Completion
import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions and Distributional API for the Finite-Dimensional Trace Formula

This module defines the paper-specific objects for Tianhong Zhao,
*A finite dimensional trace formula* (`arXiv:2505.14947v1`):

* the spectral determinant `f(k) = det(U(k) - I)` and its simple-zero condition;
* the `1`-eigenspace `fixedSubspace M`, its orthogonal projection `fixedSpaceProj M` and
  corresponding matrix `fixedProjMatrix M`, the Rayleigh expectation `fixedRayleigh M B`,
  and the eigenvalue speed `eigenvalueSpeed U k₀`;
* the unitary generator `D(k) = -i U'(k) U(k)⁻¹` and its Hermitian and positive-definite
  properties;
* uniform matrix boundedness `IsUniformlyBoundedMatrix`, bounded-function tempered
  distributions `boundedFunToTemperedDist`, trace-power distributions `weightedTraceDist` and
  `traceDist`, and a Fréchet/barrelled `HasSum` constructor for series in `𝓢'(ℝ, ℂ)`;
* the crystalline unitary family `crystallineDiag`, `crystallineUnitary`, and the Newton
  remainder `newtonRemainder`.

## Main declarations

* `Papers.«arxiv-2505.14947».spectralDet`
* `Papers.«arxiv-2505.14947».HasSimpleUnitZeros`
* `Papers.«arxiv-2505.14947».fixedSubspace`
* `Papers.«arxiv-2505.14947».fixedSpaceProj`
* `Papers.«arxiv-2505.14947».fixedProjMatrix`
* `Papers.«arxiv-2505.14947».fixedRayleigh`
* `Papers.«arxiv-2505.14947».eigenvalueSpeed`
* `Papers.«arxiv-2505.14947».unitaryGenerator`
* `Papers.«arxiv-2505.14947».IsUniformlyBoundedMatrix`
* `Papers.«arxiv-2505.14947».boundedFunToTemperedDist`
* `Papers.«arxiv-2505.14947».weightedTraceDist`
* `Papers.«arxiv-2505.14947».traceDist`
* `Papers.«arxiv-2505.14947».exists_hasSum_temperedDistribution_of_forall_summable`
* `Papers.«arxiv-2505.14947».crystallineDiag`
* `Papers.«arxiv-2505.14947».crystallineUnitary`
* `Papers.«arxiv-2505.14947».newtonRemainder`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Introduction (lines 99–107), Proof section (lines 135–222), and Section 3 (lines 224–251).
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped Matrix ComplexOrder InnerProductSpace Topology ContDiff ENNReal

namespace Papers.arxiv_2505_14947

section SpectralDet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral determinant `k ↦ det(U(k) - I)` of a one-parameter family of complex matrices. -/
def spectralDet (U : ℝ → Matrix n n ℂ) (k : ℝ) : ℂ :=
  (U k - 1).det

theorem spectralDet_def (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    spectralDet U k = (U k - 1).det := by rfl

@[simp]
theorem spectralDet_apply (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    spectralDet U k = (U k - 1).det := by rfl

/-- `det(U(k) - I) = 0` if and only if `det(I - U(k)) = 0`. -/
theorem spectralDet_eq_zero_iff_det_one_sub (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    spectralDet U k = 0 ↔ ((1 : Matrix n n ℂ) - U k).det = 0 := by
  rw [spectralDet_def]
  have h : (1 : Matrix n n ℂ) - U k = -(U k - 1) := by abel
  rw [h, Matrix.det_neg]
  simp

/-- A matrix family `U` has only simple unit zeros if every real root `k₀` of
`k ↦ det(U(k) - I)` has nonzero derivative. -/
def HasSimpleUnitZeros (U : ℝ → Matrix n n ℂ) : Prop :=
  ∀ k₀ : ℝ, spectralDet U k₀ = 0 → deriv (spectralDet U) k₀ ≠ 0

theorem hasSimpleUnitZeros_def (U : ℝ → Matrix n n ℂ) :
    HasSimpleUnitZeros U ↔ ∀ k₀ : ℝ, spectralDet U k₀ = 0 → deriv (spectralDet U) k₀ ≠ 0 := by
  rfl

@[simp]
theorem hasSimpleUnitZeros_iff (U : ℝ → Matrix n n ℂ) :
    HasSimpleUnitZeros U ↔ ∀ k₀ : ℝ, spectralDet U k₀ = 0 → deriv (spectralDet U) k₀ ≠ 0 := by
  rfl

end SpectralDet

section FixedSubspace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The invariant (`1`-eigenvalue) subspace `{v ∈ ℂ^n | M v = v}` of a complex matrix `M`. -/
def fixedSubspace (M : Matrix n n ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  LinearMap.ker ((M - 1).toEuclideanLin)

theorem fixedSubspace_def (M : Matrix n n ℂ) :
    fixedSubspace M = LinearMap.ker ((M - 1).toEuclideanLin) := by rfl

@[simp]
theorem mem_fixedSubspace_iff (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    v ∈ fixedSubspace M ↔ M.toEuclideanLin v = v := by
  rw [fixedSubspace_def, LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
  simp [Matrix.toEuclideanLin]

/-- The orthogonal projection onto the invariant subspace `fixedSubspace M`. -/
def fixedSpaceProj (M : Matrix n n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  (fixedSubspace M).starProjection

theorem fixedSpaceProj_def (M : Matrix n n ℂ) :
    fixedSpaceProj M = (fixedSubspace M).starProjection := by rfl

/-- The orthogonal projection `fixedSpaceProj M` is idempotent. -/
theorem fixedSpaceProj_idem (M : Matrix n n ℂ) :
    fixedSpaceProj M ∘L fixedSpaceProj M = fixedSpaceProj M := by
  rw [fixedSpaceProj_def]
  exact Submodule.starProjection_comp_starProjection_of_le (le_refl _)

/-- The orthogonal projection `fixedSpaceProj M` is self-adjoint. -/
theorem fixedSpaceProj_isSelfAdjoint (M : Matrix n n ℂ) :
    IsSelfAdjoint (fixedSpaceProj M) := by
  rw [fixedSpaceProj_def]
  exact isSelfAdjoint_starProjection _

/-- `fixedSpaceProj M = 0` if and only if `fixedSubspace M = ⊥`. -/
theorem fixedSpaceProj_eq_zero_iff (M : Matrix n n ℂ) :
    fixedSpaceProj M = 0 ↔ fixedSubspace M = ⊥ := by
  rw [fixedSpaceProj_def]
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 : (fixedSubspace M).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr hv
    rw [h] at h1
    simpa using h1.symm
  · intro h
    rw [h]
    exact Submodule.starProjection_bot

/-- The matrix representing the orthogonal projection `fixedSpaceProj M` in the standard
orthonormal basis of `EuclideanSpace ℂ n`. -/
def fixedProjMatrix (M : Matrix n n ℂ) : Matrix n n ℂ :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (fixedSpaceProj M)

theorem fixedProjMatrix_def (M : Matrix n n ℂ) :
    fixedProjMatrix M = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (fixedSpaceProj M) := by
  rfl

@[simp]
theorem toEuclideanCLM_fixedProjMatrix (M : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (fixedProjMatrix M) = fixedSpaceProj M := by
  rw [fixedProjMatrix_def]
  exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply _

/-- The projection matrix `fixedProjMatrix M` is idempotent. -/
theorem fixedProjMatrix_mul_self (M : Matrix n n ℂ) :
    fixedProjMatrix M * fixedProjMatrix M = fixedProjMatrix M := by
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (fixedProjMatrix M * fixedProjMatrix M) =
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (fixedProjMatrix M)
  rw [map_mul, toEuclideanCLM_fixedProjMatrix]
  exact fixedSpaceProj_idem M

/-- The projection matrix `fixedProjMatrix M` is Hermitian. -/
theorem fixedProjMatrix_conjTranspose (M : Matrix n n ℂ) :
    (fixedProjMatrix M)ᴴ = fixedProjMatrix M := by
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (star (fixedProjMatrix M)) =
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (fixedProjMatrix M)
  rw [map_star, toEuclideanCLM_fixedProjMatrix]
  exact (fixedSpaceProj_isSelfAdjoint M).star_eq

private lemma toEuclideanCLM_vecMulVec_eq_rankOne (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.vecMulVec v.ofLp (star v.ofLp)) =
      InnerProductSpace.rankOne ℂ v v := by
  ext w i
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The trace of `fixedProjMatrix M` equals the complex dimension of `fixedSubspace M`. -/
theorem trace_fixedProjMatrix_eq_finrank (M : Matrix n n ℂ) :
    (fixedProjMatrix M).trace = (Module.finrank ℂ (fixedSubspace M) : ℂ) := by
  have h1 :
      LinearMap.trace ℂ (EuclideanSpace ℂ n) (fixedProjMatrix M).toEuclideanLin =
        (fixedProjMatrix M).trace := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  have h2 :
      (fixedProjMatrix M).toEuclideanLin = (fixedSpaceProj M).toLinearMap := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_fixedProjMatrix]
  rw [← h1, h2, fixedSpaceProj_def]
  let W := fixedSubspace M
  have hsplit : W.starProjection.toLinearMap =
      W.subtype ∘ₗ W.orthogonalProjectionOnto.toLinearMap := rfl
  have hid : W.orthogonalProjectionOnto.toLinearMap ∘ₗ W.subtype = LinearMap.id := by
    ext x
    simp
  rw [hsplit, LinearMap.trace_comp_comm', hid, LinearMap.trace_id]

/-- The Rayleigh trace expectation `tr(P_M B)` of a matrix `B` against the orthogonal projection
`fixedProjMatrix M` onto the `1`-eigenspace of `M`. -/
def fixedRayleigh (M B : Matrix n n ℂ) : ℂ :=
  (fixedProjMatrix M * B).trace

theorem fixedRayleigh_def (M B : Matrix n n ℂ) :
    fixedRayleigh M B = (fixedProjMatrix M * B).trace := by rfl

@[simp]
theorem fixedRayleigh_zero_right (M : Matrix n n ℂ) :
    fixedRayleigh M 0 = 0 := by
  simp [fixedRayleigh_def]

/-- `fixedRayleigh M` is additive in its second matrix argument. -/
theorem fixedRayleigh_add_right (M B₁ B₂ : Matrix n n ℂ) :
    fixedRayleigh M (B₁ + B₂) = fixedRayleigh M B₁ + fixedRayleigh M B₂ := by
  simp [fixedRayleigh_def, mul_add, Matrix.trace_add]

/-- `fixedRayleigh M` is `ℂ`-homogeneous in its second matrix argument. -/
theorem fixedRayleigh_smul_right (M : Matrix n n ℂ) (c : ℂ) (B : Matrix n n ℂ) :
    fixedRayleigh M (c • B) = c * fixedRayleigh M B := by
  simp [fixedRayleigh_def, Matrix.trace_smul]

/-- Evaluating `fixedRayleigh M` at the identity matrix returns the dimension of
`fixedSubspace M`. -/
theorem fixedRayleigh_one_right (M : Matrix n n ℂ) :
    fixedRayleigh M 1 = (Module.finrank ℂ (fixedSubspace M) : ℂ) := by
  rw [fixedRayleigh_def, mul_one, trace_fixedProjMatrix_eq_finrank]

/-- When `fixedSubspace M` is one-dimensional and spanned by a unit vector `v`, the orthogonal
projection matrix `fixedProjMatrix M` equals the rank-one outer product `v vᴴ`. -/
theorem fixedProjMatrix_eq_vecMulVec_of_finrank_eq_one {M : Matrix n n ℂ}
    (hdim : Module.finrank ℂ (fixedSubspace M) = 1) {v : EuclideanSpace ℂ n}
    (hv : M.toEuclideanLin v = v) (hvn : ‖v‖ = 1) :
    fixedProjMatrix M = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
  have hv_mem : v ∈ fixedSubspace M := (mem_fixedSubspace_iff M v).mpr hv
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hvn
    norm_num at hvn
  have hspan : ℂ ∙ v = fixedSubspace M := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem v (fixedSubspace M)).mpr hv_mem
    · rw [finrank_span_singleton hv_ne, hdim]
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (fixedProjMatrix M) =
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.vecMulVec v.ofLp (star v.ofLp))
  rw [toEuclideanCLM_fixedProjMatrix, fixedSpaceProj_def, ← hspan,
    toEuclideanCLM_vecMulVec_eq_rankOne]
  ext w i
  have hw : (ℂ ∙ v).starProjection w = InnerProductSpace.rankOne ℂ v v w := by
    rw [Submodule.starProjection_unit_singleton ℂ hvn w, InnerProductSpace.rankOne_apply]
  exact congrArg (fun u : EuclideanSpace ℂ n ↦ u i) hw

/-- When `fixedSubspace M` is one-dimensional and spanned by a unit vector `v`, the Rayleigh
expectation `fixedRayleigh M B` equals `⟪v, B v⟫`. -/
theorem fixedRayleigh_eq_inner_of_finrank_eq_one {M B : Matrix n n ℂ}
    (hdim : Module.finrank ℂ (fixedSubspace M) = 1) {v : EuclideanSpace ℂ n}
    (hv : M.toEuclideanLin v = v) (hvn : ‖v‖ = 1) :
    fixedRayleigh M B = ⟪v, B.toEuclideanLin v⟫_ℂ := by
  have happly : ∀ i : n, (B.toEuclideanLin v).ofLp i = ∑ j : n, B i j * v.ofLp j := fun i ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  rw [fixedRayleigh_def, fixedProjMatrix_eq_vecMulVec_of_finrank_eq_one hdim hv hvn]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, happly,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The eigenvalue speed `tr(P_{U(k₀)} U'(k₀))` of a matrix family `U` at `k₀`. -/
def eigenvalueSpeed (U : ℝ → Matrix n n ℂ) (k₀ : ℝ) : ℂ :=
  fixedRayleigh (U k₀) (deriv U k₀)

theorem eigenvalueSpeed_def (U : ℝ → Matrix n n ℂ) (k₀ : ℝ) :
    eigenvalueSpeed U k₀ = fixedRayleigh (U k₀) (deriv U k₀) := by rfl

/-- When `fixedSubspace (U k₀)` is one-dimensional and spanned by a unit vector `v`, the
eigenvalue speed equals `⟪v, U'(k₀) v⟫`. -/
theorem eigenvalueSpeed_eq_inner_of_finrank_eq_one {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hdim : Module.finrank ℂ (fixedSubspace (U k₀)) = 1) {v : EuclideanSpace ℂ n}
    (hv : (U k₀).toEuclideanLin v = v) (hvn : ‖v‖ = 1) :
    eigenvalueSpeed U k₀ = ⟪v, (deriv U k₀).toEuclideanLin v⟫_ℂ := by
  rw [eigenvalueSpeed_def]
  exact fixedRayleigh_eq_inner_of_finrank_eq_one hdim hv hvn

end FixedSubspace

section MatrixDerivHelpers

private lemma hasDerivAt_matrix_iff {n : Type*} [Finite n] {F : ℝ → Matrix n n ℂ}
    {F' : Matrix n n ℂ} {k : ℝ} :
    HasDerivAt F F' k ↔ ∀ i j : n, HasDerivAt (fun x ↦ F x i j) (F' i j) k := by
  cases nonempty_fintype n
  open scoped Matrix.Norms.Elementwise in
  let L : Matrix n n ℂ →L[ℝ] (n → n → ℂ) :=
    { (Matrix.ofLinearEquiv ℝ).symm.toLinearMap with cont := continuous_id }
  let Lsymm : (n → n → ℂ) →L[ℝ] Matrix n n ℂ :=
    { (Matrix.ofLinearEquiv ℝ).toLinearMap with cont := continuous_id }
  constructor
  · intro h i j
    have hL : HasDerivAt (fun x ↦ (F x : n → n → ℂ)) (F' : n → n → ℂ) k :=
      L.hasFDerivAt.comp_hasDerivAt k h
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hL i)) j
  · intro h
    have hpi : HasDerivAt (fun x ↦ fun i j : n ↦ F x i j) (fun i j : n ↦ F' i j) k :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
    exact Lsymm.hasFDerivAt.comp_hasDerivAt k hpi

private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n]
    {F G : ℝ → Matrix n n ℂ} {F' G' : Matrix n n ℂ} {k : ℝ}
    (hF : HasDerivAt F F' k) (hG : HasDerivAt G G' k) :
    HasDerivAt (fun x ↦ F x * G x) (F' * G k + F k * G') k := by
  rw [hasDerivAt_matrix_iff] at hF hG ⊢
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun r _ ↦ (hF i r).mul (hG r j)

private lemma hasDerivAt_conjTranspose_of_hasDerivAt {n : Type*} [Finite n]
    {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {k : ℝ} (hF : HasDerivAt F F' k) :
    HasDerivAt (fun x ↦ (F x)ᴴ) F'ᴴ k := by
  rw [hasDerivAt_matrix_iff] at hF ⊢
  intro i j
  simp only [Matrix.conjTranspose_apply]
  have hclm : HasFDerivAt (star : ℂ → ℂ) Complex.conjCLE.toContinuousLinearMap (F k j i) :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  exact hclm.comp_hasDerivAt k (hF j i)

end MatrixDerivHelpers

section UnitaryGenerator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian generator `D(k) = -i U'(k) U(k)⁻¹` of a differentiable matrix family `U`. -/
def unitaryGenerator (U : ℝ → Matrix n n ℂ) (k : ℝ) : Matrix n n ℂ :=
  -Complex.I • (deriv U k * (U k)⁻¹)

theorem unitaryGenerator_def (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    unitaryGenerator U k = -Complex.I • (deriv U k * (U k)⁻¹) := by rfl

private lemma inv_eq_conjTranspose_of_mem_unitaryGroup {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) : M⁻¹ = Mᴴ := by
  have h1 : M * Mᴴ = 1 := Unitary.mul_star_self_of_mem hM
  exact Matrix.inv_eq_right_inv h1

/-- For a unitary matrix `U k`, the generator equals `-i U'(k) U(k)ᴴ`. -/
theorem unitaryGenerator_eq_mul_conjTranspose {U : ℝ → Matrix n n ℂ} {k : ℝ}
    (hU : U k ∈ Matrix.unitaryGroup n ℂ) :
    unitaryGenerator U k = -Complex.I • (deriv U k * (U k)ᴴ) := by
  rw [unitaryGenerator_def, inv_eq_conjTranspose_of_mem_unitaryGroup hU]

/-- For a unitary matrix `U k`, `U'(k) = i D(k) U(k)`. -/
theorem deriv_eq_I_smul_unitaryGenerator_mul {U : ℝ → Matrix n n ℂ} {k : ℝ}
    (hU : U k ∈ Matrix.unitaryGroup n ℂ) :
    deriv U k = Complex.I • (unitaryGenerator U k * U k) := by
  have hstar : (U k)ᴴ * U k = 1 := Unitary.star_mul_self_of_mem hU
  rw [unitaryGenerator_eq_mul_conjTranspose hU, Matrix.smul_mul, smul_smul, mul_assoc,
    hstar, mul_one]
  simp [Complex.I_mul_I]

/-- The generator `D(k) = -i U'(k) U(k)⁻¹` of a differentiable unitary family is Hermitian. -/
theorem isHermitian_unitaryGenerator {U : ℝ → Matrix n n ℂ} {k : ℝ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup n ℂ) (hd : DifferentiableAt ℝ U k) :
    (unitaryGenerator U k).IsHermitian := by
  have h1 : HasDerivAt U (deriv U k) k := by
    open scoped Matrix.Norms.Elementwise in
    exact hd.hasDerivAt
  have h2 : HasDerivAt (fun x ↦ (U x)ᴴ) (deriv U k)ᴴ k :=
    hasDerivAt_conjTranspose_of_hasDerivAt h1
  have hmul : HasDerivAt (fun x ↦ U x * (U x)ᴴ)
      (deriv U k * (U k)ᴴ + U k * (deriv U k)ᴴ) k :=
    hasDerivAt_matrix_mul h1 h2
  have hconst : (fun x ↦ U x * (U x)ᴴ) = fun _ ↦ (1 : Matrix n n ℂ) := by
    funext x
    exact Unitary.mul_star_self_of_mem (hU x)
  rw [hconst] at hmul
  have hzero : deriv U k * (U k)ᴴ + U k * (deriv U k)ᴴ = 0 := by
    open scoped Matrix.Norms.Elementwise in
    exact hmul.unique (hasDerivAt_const k (1 : Matrix n n ℂ))
  have hskew : U k * (deriv U k)ᴴ = -(deriv U k * (U k)ᴴ) := eq_neg_of_add_eq_zero_right hzero
  rw [Matrix.IsHermitian, unitaryGenerator_eq_mul_conjTranspose (hU k),
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hskew, smul_neg]
  simp

/-- For a unitarily evolving matrix with `U(k₀) v = v`, the derivative matrix element satisfies
`⟪v, U'(k₀) v⟫ = i ⟪v, D(k₀) v⟫`. -/
theorem inner_deriv_eq_I_mul_inner_unitaryGenerator {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ) {v : EuclideanSpace ℂ n}
    (hv : (U k₀).toEuclideanLin v = v) :
    ⟪v, (deriv U k₀).toEuclideanLin v⟫_ℂ =
      Complex.I * ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ := by
  have hmul :
      (unitaryGenerator U k₀ * U k₀).toEuclideanLin v =
        (unitaryGenerator U k₀).toEuclideanLin ((U k₀).toEuclideanLin v) := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      ← Matrix.toEuclideanCLM_apply]
    have hm :
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (unitaryGenerator U k₀ * U k₀) =
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (unitaryGenerator U k₀) *
            Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U k₀) :=
      map_mul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) _ _
    rw [hm]
    rfl
  rw [deriv_eq_I_smul_unitaryGenerator_mul hU, map_smul, LinearMap.smul_apply,
    inner_smul_right, hmul, hv]

/-- If the unitary generator `D(k₀)` is positive definite and `v ≠ 0`, then `⟪v, D(k₀) v⟫` has
strictly positive real part. -/
theorem pos_re_inner_unitaryGenerator_of_posDef {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hpos : (unitaryGenerator U k₀).PosDef) {v : EuclideanSpace ℂ n} (hv : v ≠ 0) :
    0 < Complex.re ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ := by
  have hne : v.ofLp ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun h0 i
  have hdot := hpos.re_dotProduct_pos hne
  have heq : ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ =
      star v.ofLp ⬝ᵥ (unitaryGenerator U k₀) *ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [heq]
  simpa using hdot

/-- If the unitary generator `D(k₀)` is positive definite, then `⟪v, D(k₀) v⟫` has zero imaginary
part. -/
theorem im_inner_unitaryGenerator_eq_zero_of_posDef {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hpos : (unitaryGenerator U k₀).PosDef) (v : EuclideanSpace ℂ n) :
    Complex.im ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ = 0 := by
  have hH : (unitaryGenerator U k₀).IsHermitian := hpos.isHermitian
  have hsym : (unitaryGenerator U k₀).toEuclideanLin.IsSymmetric := by
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hH.eq]
  have hconj : starRingEnd ℂ ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ =
      ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ := by
    rw [inner_conj_symm, hsym v v]
  exact Complex.conj_eq_iff_im.mp hconj

/-- If `U(k₀)` is unitary with positive-definite generator `D(k₀)` and `v ≠ 0` is a `1`-eigenvector,
then `⟪v, U'(k₀) v⟫ / ‖⟪v, U'(k₀) v⟫‖ = i`. -/
theorem inner_deriv_div_norm_eq_I_of_posDef {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ) (hpos : (unitaryGenerator U k₀).PosDef)
    {v : EuclideanSpace ℂ n} (hv : (U k₀).toEuclideanLin v = v) (hvne : v ≠ 0) :
    ⟪v, (deriv U k₀).toEuclideanLin v⟫_ℂ / (‖⟪v, (deriv U k₀).toEuclideanLin v⟫_ℂ‖ : ℂ) =
      Complex.I := by
  rw [inner_deriv_eq_I_mul_inner_unitaryGenerator hU hv]
  set z : ℂ := ⟪v, (unitaryGenerator U k₀).toEuclideanLin v⟫_ℂ
  have hre : 0 < z.re := pos_re_inner_unitaryGenerator_of_posDef hpos hvne
  have him : z.im = 0 := im_inner_unitaryGenerator_eq_zero_of_posDef hpos v
  have hz_eq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hnorm : ‖Complex.I * z‖ = z.re := by
    conv_lhs => rw [hz_eq]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hre.le]
  rw [hnorm]
  conv_lhs => rw [hz_eq]
  have hne : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre.ne'
  exact mul_div_cancel_right₀ Complex.I hne

end UnitaryGenerator

section UniformBounded

/-- A matrix-valued family `A : ℝ → Matrix n n ℂ` is uniformly bounded if all its entries are
uniformly bounded in modulus on `ℝ`. -/
def IsUniformlyBoundedMatrix {n : Type*} (A : ℝ → Matrix n n ℂ) : Prop :=
  ∃ M : ℝ, ∀ k : ℝ, ∀ i j : n, ‖A k i j‖ ≤ M

theorem isUniformlyBoundedMatrix_def {n : Type*} (A : ℝ → Matrix n n ℂ) :
    IsUniformlyBoundedMatrix A ↔ ∃ M : ℝ, ∀ k : ℝ, ∀ i j : n, ‖A k i j‖ ≤ M := by
  rfl

@[simp]
theorem isUniformlyBoundedMatrix_iff {n : Type*} (A : ℝ → Matrix n n ℂ) :
    IsUniformlyBoundedMatrix A ↔ ∃ M : ℝ, ∀ k : ℝ, ∀ i j : n, ‖A k i j‖ ≤ M := by
  rfl

end UniformBounded

section TemperedDistributions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Uniform entrywise boundedness of `A : ℝ → Matrix n n ℂ` is equivalent to uniform `L²`-operator
norm boundedness of `k ↦ Matrix.toEuclideanCLM (A k)`. -/
theorem isUniformlyBoundedMatrix_iff_exists_opNorm_le (A : ℝ → Matrix n n ℂ) :
    IsUniformlyBoundedMatrix A ↔
      ∃ M : ℝ, ∀ k : ℝ, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A k)‖ ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨(Fintype.card n : ℝ) * max M 0, fun k ↦ ?_⟩
    open scoped Matrix.Norms.L2Operator in
    have hle := Matrix.l2_opNorm_le_card_mul_of_entry_le (A := A k) (ε := max M 0)
      (le_max_right M 0) (fun i j ↦ (hM k i j).trans (le_max_left M 0))
    open scoped Matrix.Norms.L2Operator in
    rwa [← Matrix.l2_opNorm_toEuclideanCLM] at hle
  · rintro ⟨M, hM⟩
    refine ⟨M, fun k i j ↦ ?_⟩
    open scoped Matrix.Norms.L2Operator in
    have h1 : ‖A k i j‖ ≤ ‖A k‖ := Matrix.norm_apply_le_l2_opNorm (A k) i j
    open scoped Matrix.Norms.L2Operator in
    have h2 : ‖A k‖ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A k)‖ :=
      (Matrix.l2_opNorm_toEuclideanCLM (A k)).symm
    exact h1.trans (h2.le.trans (hM k))

/-- Every unitary matrix family is uniformly bounded. -/
theorem isUniformlyBoundedMatrix_of_mem_unitaryGroup {U : ℝ → Matrix n n ℂ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) :
    IsUniformlyBoundedMatrix U :=
  ⟨1, fun k i j ↦ entry_norm_bound_of_unitary (hU k) i j⟩

/-- Every integer power of a unitary matrix is unitary. -/
theorem zpow_mem_unitaryGroup {M : Matrix n n ℂ} (hM : M ∈ Matrix.unitaryGroup n ℂ) (m : ℤ) :
    M ^ m ∈ Matrix.unitaryGroup n ℂ := by
  have hunit : IsUnit M.det := Matrix.UnitaryGroup.det_isUnit ⟨M, hM⟩
  have hinv : M⁻¹ = Mᴴ := inv_eq_conjTranspose_of_mem_unitaryGroup hM
  rw [Matrix.mem_unitaryGroup_iff']
  calc
    (M ^ m)ᴴ * M ^ m = Mᴴ ^ m * M ^ m := by rw [Matrix.conjTranspose_zpow]
    _ = M⁻¹ ^ m * M ^ m := by rw [← hinv]
    _ = M ^ (-m) * M ^ m := by rw [Matrix.inv_zpow' hunit]
    _ = 1 := Matrix.zpow_neg_mul_zpow_self m hunit

/-- Uniform bound on `‖tr(U(k)^m A(k))‖` when `U(k)` is unitary and `A` has entry bound `M`. -/
theorem norm_trace_zpow_mul_le {U A : ℝ → Matrix n n ℂ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ k : ℝ, ∀ i j : n, ‖A k i j‖ ≤ M) (k : ℝ) (m : ℤ) :
    ‖(U k ^ m * A k).trace‖ ≤ (Fintype.card n : ℝ) ^ 2 * M := by
  open scoped Matrix.Norms.L2Operator in
  have hUm : U k ^ m ∈ Matrix.unitaryGroup n ℂ := zpow_mem_unitaryGroup (hU k) m
  have hUm_norm : ‖U k ^ m‖ ≤ 1 := by
    have hstar : ‖(U k ^ m)ᴴ * U k ^ m‖ = ‖U k ^ m‖ * ‖U k ^ m‖ :=
      Matrix.l2_opNorm_conjTranspose_mul_self (U k ^ m)
    have hone : (U k ^ m)ᴴ * U k ^ m = 1 := Unitary.star_mul_self_of_mem hUm
    rw [hone] at hstar
    have hsq : ‖U k ^ m‖ ^ 2 ≤ 1 := by
      rw [sq, ← hstar]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (U k ^ m)]
  have hA_norm : ‖A k‖ ≤ (Fintype.card n : ℝ) * M :=
    Matrix.l2_opNorm_le_card_mul_of_entry_le hM (hA k)
  calc
    ‖(U k ^ m * A k).trace‖ ≤ (Fintype.card n : ℝ) * ‖U k ^ m * A k‖ :=
      Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card n : ℝ) * (‖U k ^ m‖ * ‖A k‖) := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ (Fintype.card n : ℝ) * (1 * ((Fintype.card n : ℝ) * M)) := by
      gcongr
    _ = (Fintype.card n : ℝ) ^ 2 * M := by ring

/-- The tempered distribution `g ↦ ∫ k, h(k) g(k) dk` associated to a measurable bounded function
`h : ℝ → ℂ` (and `0` if `h` is not a.e. strongly measurable and globally bounded). -/
def boundedFunToTemperedDist (h : ℝ → ℂ) : 𝓢'(ℝ, ℂ) := by
  classical
  exact if hh : AEStronglyMeasurable h volume ∧ ∃ M : ℝ, ∀ k : ℝ, ‖h k‖ ≤ M then
    MeasureTheory.Lp.toTemperedDistribution
      ((MeasureTheory.memLp_top_of_bound hh.1 hh.2.choose
        (Filter.Eventually.of_forall hh.2.choose_spec)).toLp h)
  else 0

/-- Evaluation of `boundedFunToTemperedDist h` on a Schwartz function `g` when `h` is a.e. strongly
measurable and globally bounded. -/
theorem boundedFunToTemperedDist_apply {h : ℝ → ℂ} (hm : AEStronglyMeasurable h volume)
    (hb : ∃ M : ℝ, ∀ k : ℝ, ‖h k‖ ≤ M) (g : 𝓢(ℝ, ℂ)) :
    boundedFunToTemperedDist h g = ∫ k : ℝ, h k * g k := by
  classical
  have hh : AEStronglyMeasurable h volume ∧ ∃ M : ℝ, ∀ k : ℝ, ‖h k‖ ≤ M := ⟨hm, hb⟩
  have hdef : boundedFunToTemperedDist h =
      MeasureTheory.Lp.toTemperedDistribution
        ((MeasureTheory.memLp_top_of_bound hh.1 hh.2.choose
          (Filter.Eventually.of_forall hh.2.choose_spec)).toLp h) := by
    unfold boundedFunToTemperedDist
    split_ifs
    rfl
  rw [hdef, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  have hae := (MeasureTheory.memLp_top_of_bound hh.1 hh.2.choose
    (Filter.Eventually.of_forall hh.2.choose_spec)).coeFn_toLp
  filter_upwards [hae] with k hk
  simp [hk, mul_comm]

/-- The tempered distribution `g ↦ ∫ k, tr(U(k)^m A(k)) g(k) dk` for `m ∈ ℤ`. -/
def weightedTraceDist (U A : ℝ → Matrix n n ℂ) (m : ℤ) : 𝓢'(ℝ, ℂ) :=
  boundedFunToTemperedDist (fun k ↦ (U k ^ m * A k).trace)

theorem weightedTraceDist_def (U A : ℝ → Matrix n n ℂ) (m : ℤ) :
    weightedTraceDist U A m = boundedFunToTemperedDist (fun k ↦ (U k ^ m * A k).trace) := by rfl

/-- The tempered distribution `g ↦ ∫ k, tr(U(k)^m) g(k) dk` for `m ∈ ℤ`. -/
def traceDist (U : ℝ → Matrix n n ℂ) (m : ℤ) : 𝓢'(ℝ, ℂ) :=
  boundedFunToTemperedDist (fun k ↦ (U k ^ m).trace)

theorem traceDist_def (U : ℝ → Matrix n n ℂ) (m : ℤ) :
    traceDist U m = boundedFunToTemperedDist (fun k ↦ (U k ^ m).trace) := by rfl

private lemma continuous_zpow_of_mem_unitaryGroup {U : ℝ → Matrix n n ℂ}
    (hUc : Continuous U) (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) (m : ℤ) :
    Continuous (fun k : ℝ ↦ U k ^ m) := by
  cases m with
  | ofNat r =>
    have hpow : Continuous (fun k : ℝ ↦ U k ^ r) := hUc.pow r
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow
  | negSucc r =>
    have heq : (fun k : ℝ ↦ U k ^ Int.negSucc r) = fun k ↦ (U k)ᴴ ^ (r + 1) := by
      funext k
      rw [zpow_negSucc, ← Matrix.inv_pow', inv_eq_conjTranspose_of_mem_unitaryGroup (hU k)]
    rw [heq]
    exact hUc.matrix_conjTranspose.pow (r + 1)

/-- Evaluation of `weightedTraceDist U A m` on a Schwartz test function `g`. -/
theorem weightedTraceDist_apply {U A : ℝ → Matrix n n ℂ} (hUc : Continuous U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) (hAc : Continuous A)
    (hAb : IsUniformlyBoundedMatrix A) (m : ℤ) (g : 𝓢(ℝ, ℂ)) :
    weightedTraceDist U A m g = ∫ k : ℝ, (U k ^ m * A k).trace * g k := by
  rw [weightedTraceDist_def]
  have htr : Continuous (fun k : ℝ ↦ (U k ^ m * A k).trace) :=
    ((continuous_zpow_of_mem_unitaryGroup hUc hU m).matrix_mul hAc).matrix_trace
  apply boundedFunToTemperedDist_apply htr.aestronglyMeasurable
  obtain ⟨M, hM⟩ := hAb
  exact ⟨(Fintype.card n : ℝ) ^ 2 * max M 0, fun k ↦
    norm_trace_zpow_mul_le hU (le_max_right M 0)
      (fun x i j ↦ (hM x i j).trans (le_max_left M 0)) k m⟩

/-- Evaluation of `traceDist U m` on a Schwartz test function `g`. -/
theorem traceDist_apply {U : ℝ → Matrix n n ℂ} (hUc : Continuous U)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) (m : ℤ) (g : 𝓢(ℝ, ℂ)) :
    traceDist U m g = ∫ k : ℝ, (U k ^ m).trace * g k := by
  rw [traceDist_def]
  apply boundedFunToTemperedDist_apply
  · exact (continuous_zpow_of_mem_unitaryGroup hUc hU m).matrix_trace.aestronglyMeasurable
  · refine ⟨(Fintype.card n : ℝ) ^ 2 * 1, fun k ↦ ?_⟩
    have h := norm_trace_zpow_mul_le (A := fun _ ↦ (1 : Matrix n n ℂ)) hU zero_le_one
      (fun _ i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]) k m
    simpa only [mul_one] using h

private lemma tendsto_sum_Icc_of_hasSum {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    {f : ℤ → α} {s : α} (hf : HasSum f s) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m) atTop (𝓝 s) := by
  refine hf.comp ?_
  change Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop
  rw [tendsto_atTop_atTop]
  intro t
  refine ⟨t.sup (fun m : ℤ ↦ m.natAbs), fun N hN m hm ↦ ?_⟩
  rw [Finset.mem_Icc]
  have hle : m.natAbs ≤ N := (Finset.le_sup (f := fun m : ℤ ↦ m.natAbs) hm).trans hN
  exact ⟨by omega, by omega⟩

private lemma temperedDistribution_sum_apply {ι : Type*} (s : Finset ι) (F : ι → 𝓢'(ℝ, ℂ))
    (g : 𝓢(ℝ, ℂ)) : (∑ i ∈ s, F i) g = ∑ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (F a g + ·) ih

/-- Pointwise summability of a `ℤ`-indexed family of tempered distributions on `𝓢(ℝ, ℂ)` yields
a tempered distribution `S` such that `HasSum T S` in `𝓢'(ℝ, ℂ)` and `S g = ∑' m, T m g`. -/
theorem exists_hasSum_temperedDistribution_of_forall_summable (T : ℤ → 𝓢'(ℝ, ℂ))
    (hsum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ T m g)) :
    ∃ S : 𝓢'(ℝ, ℂ), HasSum T S ∧ ∀ g : 𝓢(ℝ, ℂ), S g = ∑' m : ℤ, T m g := by
  have hfrechet : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  have hbar : BarrelledSpace ℂ 𝓢(ℝ, ℂ) := hfrechet.barrelledSpace
  let partialCLM : ℕ → (𝓢(ℝ, ℂ) →L[ℂ] ℂ) :=
    fun N ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (T m : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
  let limFun : 𝓢(ℝ, ℂ) → ℂ := fun g ↦ ∑' m : ℤ, T m g
  have htendsto : Tendsto (fun N g ↦ partialCLM N g) atTop (𝓝 limFun) := by
    rw [tendsto_pi_nhds]
    intro g
    have hval : (fun N : ℕ ↦ partialCLM N g) =
        fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), T m g := by
      funext N
      have hclm : ∀ s : Finset ℤ,
          (∑ m ∈ s, (T m : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)) g = ∑ m ∈ s, T m g := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (T a g + ·) ih
      exact hclm (Finset.Icc (-(N : ℤ)) (N : ℤ))
    rw [hval]
    exact tendsto_sum_Icc_of_hasSum (hsum g).hasSum
  let Sclm : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := continuousLinearMapOfTendsto partialCLM htendsto
  let S : 𝓢'(ℝ, ℂ) :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ Sclm
  have hS_apply : ∀ g : 𝓢(ℝ, ℂ), S g = ∑' m : ℤ, T m g := fun g ↦ rfl
  refine ⟨S, ?_, hS_apply⟩
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro g
  have heq : (fun s : Finset ℤ ↦ (∑ m ∈ s, T m) g) = fun s : Finset ℤ ↦ ∑ m ∈ s, T m g := by
    funext s
    exact temperedDistribution_sum_apply s T g
  rw [heq, hS_apply g]
  exact (hsum g).hasSum

end TemperedDistributions

section CrystallineDiagBasic

variable {n : Type*} [DecidableEq n]

/-- The diagonal phase matrix `diag(e^{i k ℓ_r})` for real frequencies `ℓ : n → ℝ`. -/
def crystallineDiag (ℓ : n → ℝ) (k : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun r ↦ Complex.exp (Complex.I * (k : ℂ) * (ℓ r : ℂ)))

theorem crystallineDiag_def (ℓ : n → ℝ) (k : ℝ) :
    crystallineDiag ℓ k =
      Matrix.diagonal (fun r ↦ Complex.exp (Complex.I * (k : ℂ) * (ℓ r : ℂ))) := by rfl

@[simp]
theorem crystallineDiag_apply (ℓ : n → ℝ) (k : ℝ) (i j : n) :
    crystallineDiag ℓ k i j =
      if i = j then Complex.exp (Complex.I * (k : ℂ) * (ℓ i : ℂ)) else 0 := by
  simp [crystallineDiag_def, Matrix.diagonal_apply]

/-- Each matrix entry `k ↦ crystallineDiag ℓ k i j` is smooth (`C^∞`). -/
theorem contDiff_crystallineDiag_apply (ℓ : n → ℝ) (i j : n) :
    ContDiff ℝ ∞ (fun k : ℝ ↦ crystallineDiag ℓ k i j) := by
  by_cases hij : i = j
  · subst hij
    simp only [crystallineDiag_apply, ite_true]
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  · simp only [crystallineDiag_apply, hij, ite_false]
    exact contDiff_const

end CrystallineDiagBasic

section CrystallineAndNewton

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `crystallineDiag ℓ k` is unitary for every `k : ℝ`. -/
theorem crystallineDiag_mem_unitaryGroup (ℓ : n → ℝ) (k : ℝ) :
    crystallineDiag ℓ k ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (crystallineDiag ℓ k)ᴴ * crystallineDiag ℓ k = 1
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    rw [Finset.sum_eq_single i]
    · have hdiag : crystallineDiag ℓ k i i = Complex.exp (Complex.I * (k : ℂ) * (ℓ i : ℂ)) := by
        simp [crystallineDiag_apply]
      rw [Matrix.conjTranspose_apply, hdiag, Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : -Complex.I * (k : ℂ) * (ℓ i : ℂ) + Complex.I * (k : ℂ) * (ℓ i : ℂ) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    · intro r _ hri
      simp [crystallineDiag_apply, hri]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hir : r = i
    · subst hir
      simp [crystallineDiag_apply, hij]
    · rw [Matrix.conjTranspose_apply]
      simp [crystallineDiag_apply, hir]

/-- `k ↦ crystallineDiag ℓ k` is smooth (`C^∞`) in the entrywise supremum norm. -/
theorem contDiff_crystallineDiag (ℓ : n → ℝ) :
    open scoped Matrix.Norms.Elementwise in
    ContDiff ℝ ∞ (crystallineDiag ℓ) := by
  open scoped Matrix.Norms.Elementwise in
  change ContDiff ℝ ∞ (fun k : ℝ ↦ (crystallineDiag ℓ k : n → n → ℂ))
  exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_crystallineDiag_apply ℓ i j

/-- The crystalline unitary matrix family `U(k) = diag(e^{i k ℓ_r}) S`. -/
def crystallineUnitary (ℓ : n → ℝ) (S : Matrix n n ℂ) (k : ℝ) : Matrix n n ℂ :=
  crystallineDiag ℓ k * S

theorem crystallineUnitary_def (ℓ : n → ℝ) (S : Matrix n n ℂ) (k : ℝ) :
    crystallineUnitary ℓ S k = crystallineDiag ℓ k * S := by rfl

/-- `crystallineUnitary ℓ S k` is unitary whenever `S` is unitary. -/
theorem crystallineUnitary_mem_unitaryGroup (ℓ : n → ℝ) {S : Matrix n n ℂ}
    (hS : S ∈ Matrix.unitaryGroup n ℂ) (k : ℝ) :
    crystallineUnitary ℓ S k ∈ Matrix.unitaryGroup n ℂ := by
  rw [crystallineUnitary_def]
  exact Submonoid.mul_mem _ (crystallineDiag_mem_unitaryGroup ℓ k) hS

/-- `k ↦ crystallineUnitary ℓ S k` is smooth (`C^∞`) in the entrywise supremum norm. -/
theorem contDiff_crystallineUnitary (ℓ : n → ℝ) (S : Matrix n n ℂ) :
    open scoped Matrix.Norms.Elementwise in
    ContDiff ℝ ∞ (crystallineUnitary ℓ S) := by
  open scoped Matrix.Norms.Elementwise in
  exact (contDiff_crystallineDiag ℓ).matrix_mul contDiff_const

/-- Each matrix entry `k ↦ crystallineUnitary ℓ S k i j` is smooth (`C^∞`). -/
theorem contDiff_crystallineUnitary_apply (ℓ : n → ℝ) (S : Matrix n n ℂ) (i j : n) :
    ContDiff ℝ ∞ (fun k : ℝ ↦ crystallineUnitary ℓ S k i j) := by
  open scoped Matrix.Norms.Elementwise in
  have h := contDiff_crystallineUnitary ℓ S
  change ContDiff ℝ ∞ (fun k : ℝ ↦ (crystallineUnitary ℓ S k : n → n → ℂ)) at h
  exact (contDiff_pi.mp (contDiff_pi.mp h i)) j

private lemma hasDerivAt_crystallineDiag (ℓ : n → ℝ) (k : ℝ) :
    HasDerivAt (crystallineDiag ℓ)
      (Complex.I • (Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) * crystallineDiag ℓ k)) k := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [crystallineDiag_apply, ite_true, Matrix.smul_apply,
      crystallineDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (ℓ i : ℂ))
        (Complex.I * (ℓ i : ℂ)) k := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 k := Complex.ofRealCLM.hasDerivAt
      simpa [mul_assoc] using (h1.const_mul Complex.I).mul_const (ℓ i : ℂ)
    have hexp := hlin.cexp
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hexp
  · simp only [crystallineDiag_apply, hij, ite_false, Matrix.smul_apply,
      crystallineDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij, smul_zero]
    exact hasDerivAt_const k (0 : ℂ)

/-- The unitary generator of `crystallineUnitary ℓ S` is the constant diagonal matrix
`diag(ℓ_1, ..., ℓ_n)` whenever `S` is unitary. -/
theorem unitaryGenerator_crystallineUnitary (ℓ : n → ℝ) {S : Matrix n n ℂ}
    (hS : S ∈ Matrix.unitaryGroup n ℂ) (k : ℝ) :
    unitaryGenerator (crystallineUnitary ℓ S) k = Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) := by
  have hd : HasDerivAt (crystallineUnitary ℓ S)
      (Complex.I • (Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) * crystallineDiag ℓ k) * S) k := by
    have hmul := hasDerivAt_matrix_mul (hasDerivAt_crystallineDiag ℓ k)
      (by open scoped Matrix.Norms.Elementwise in exact hasDerivAt_const k S)
    have hfn : (fun x ↦ crystallineDiag ℓ x * S) = crystallineUnitary ℓ S := rfl
    rw [hfn, mul_zero, add_zero] at hmul
    exact hmul
  have hderiv : deriv (crystallineUnitary ℓ S) k =
      Complex.I • (Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) * crystallineDiag ℓ k) * S := by
    open scoped Matrix.Norms.Elementwise in
    exact hd.deriv
  rw [unitaryGenerator_eq_mul_conjTranspose (crystallineUnitary_mem_unitaryGroup ℓ hS k),
    hderiv, crystallineUnitary_def, Matrix.conjTranspose_mul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul]
  have h1 : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
  rw [h1, one_smul]
  have hS1 : S * Sᴴ = 1 := Unitary.mul_star_self_of_mem hS
  have hD1 : crystallineDiag ℓ k * (crystallineDiag ℓ k)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (crystallineDiag_mem_unitaryGroup ℓ k)
  calc
    Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) * crystallineDiag ℓ k * S *
        (Sᴴ * (crystallineDiag ℓ k)ᴴ)
      = Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) *
          (crystallineDiag ℓ k * (S * Sᴴ) * (crystallineDiag ℓ k)ᴴ) := by
            simp only [mul_assoc]
    _ = Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) *
          (crystallineDiag ℓ k * (crystallineDiag ℓ k)ᴴ) := by rw [hS1, mul_one]
    _ = Matrix.diagonal (fun r ↦ (ℓ r : ℂ)) := by rw [hD1, mul_one]

/-- The Newton remainder
`R(n, N, k) = (∑_{i=0}^{|n|} c_i(k)) (∑_{j=-N}^{N} tr(U(k)^j))`
where `c_i(k)` are the coefficients of the characteristic polynomial of `U(k)`. -/
def newtonRemainder (U : ℝ → Matrix n n ℂ) (N : ℕ) (k : ℝ) : ℂ :=
  (∑ i ∈ Finset.range (Fintype.card n + 1), (U k).charpoly.coeff i) *
    (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ j).trace)

theorem newtonRemainder_def (U : ℝ → Matrix n n ℂ) (N : ℕ) (k : ℝ) :
    newtonRemainder U N k =
      (∑ i ∈ Finset.range (Fintype.card n + 1), (U k).charpoly.coeff i) *
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ j).trace) := by rfl

end CrystallineAndNewton

end Papers.arxiv_2505_14947

end

end
