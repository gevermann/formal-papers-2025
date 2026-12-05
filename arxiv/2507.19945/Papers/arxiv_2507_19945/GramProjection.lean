module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Kernel-Regularized Gramian Projection and Bi-Fidelity Reconstruction

This module formalizes, under standard Lean axioms, the Gramian linear system and bi-fidelity
reconstruction operator of Crouseilles, Hao, and Liu (`arXiv:2507.19945v1`, Section 3.1 and
Appendix A):

1. The Gramian matrix `gramMatrix`, its kernel orthogonal projection `gramKerProjMatrix`, and the
   kernel-regularized Gramian `regGramMatrix = gramMatrix - gramKerProjMatrix`, proving
   unconditional invertibility for every ensemble and subset `γ`, the exact orthogonal projection
   identity `lfProjection = starProjection` even for linearly dependent bases, and spectral `ℓ²`
   bounds on the projection coefficients.
2. The bi-fidelity reconstruction operator `bfReconstruct` (along with its uncertain-parameter
   stochastic collocation specialization `uqBfApprox`), nodal exactness under linear independence,
   and the exact three-term error decomposition.

## Main declarations

* `Papers.arxiv_2507_19945.gramMatrix`, `Papers.arxiv_2507_19945.gramKerSubmodule`,
  `Papers.arxiv_2507_19945.gramKerProjMatrix`, `Papers.arxiv_2507_19945.regGramMatrix`:
  Gramian, kernel subspace, orthogonal kernel projection matrix, and regularized Gramian.
* `Papers.arxiv_2507_19945.isUnit_regGramMatrix`: unconditional invertibility of the regularized
  Gramian `G - Π` for every ensemble and node subset.
* `Papers.arxiv_2507_19945.projCoeffs`, `Papers.arxiv_2507_19945.lfProjection`,
  `Papers.arxiv_2507_19945.lfProjection_eq_starProjection`: regularized projection coefficients
  and exact identity between `lfProjection` and orthogonal projection onto the selected span.
* `Papers.arxiv_2507_19945.minPosGramEigenvalue`,
  `Papers.arxiv_2507_19945.sum_projCoeffs_sq_le`: smallest strictly positive Gramian eigenvalue on
  `(ker G)ᗮ` and spectral `ℓ²` bound on projection coefficients.
* `Papers.arxiv_2507_19945.bfReconstruct`, `Papers.arxiv_2507_19945.uqBfApprox`,
  `Papers.arxiv_2507_19945.sub_bfReconstruct_eq`,
  `Papers.arxiv_2507_19945.bfReconstruct_eq_of_mem`: bi-fidelity reconstruction, parametric UQ
  specialization, exact three-term error decomposition, and nodal interpolation exactness.

## Source correspondence

* `3_Bifidelity.tex`: Algorithm 3.1, regularized Gramian linear system Eq.
  (3.1), and Remark 3.1.
* `4_Analysis.tex`: three-term decomposition Eq. (4.1) and spectral
  coefficient bounds Eqs. (4.5)–(4.6).
* `7_Appendix.tex`: Appendix A, stochastic collocation bi-fidelity
  reconstruction for uncertain differential equations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19945

open Matrix
open scoped InnerProductSpace

/-! ### Section 1: Gramian, Kernel Projection, and Regularized Linear System -/

section GramSystem

variable {ι : Type*} {N_x : ℕ}

/-- The Gramian matrix of a low-fidelity spatial ensemble `fL` restricted to a finite node subset
`γ`, with entries `G_{k,m} = ⟪fL k, fL m⟫_ℝ`. -/
noncomputable def gramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    Matrix γ γ ℝ :=
  Matrix.of fun k m ↦ inner ℝ (fL k) (fL m)

lemma gramMatrix_def (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    gramMatrix fL γ = Matrix.of fun (k m : γ) ↦ inner ℝ (fL k) (fL m) := rfl

lemma gramMatrix_eq_gram (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    gramMatrix fL γ = Matrix.gram ℝ (fun k : γ ↦ fL k) := rfl

@[simp, grind =]
lemma gramMatrix_apply (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (k m : γ) :
    gramMatrix fL γ k m = inner ℝ (fL k) (fL m) := rfl

/-- The Gramian matrix `gramMatrix fL γ` is Hermitian over `ℝ`. -/
theorem isHermitian_gramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (gramMatrix fL γ).IsHermitian :=
  Matrix.isHermitian_gram ℝ (fun k : γ ↦ fL k)

/-- The Gramian matrix `gramMatrix fL γ` is symmetric. -/
theorem isSymm_gramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (gramMatrix fL γ).IsSymm :=
  Matrix.ext fun k m ↦ real_inner_comm (fL k) (fL m)

/-- The Gramian matrix `gramMatrix fL γ` is positive semidefinite. -/
theorem posSemidef_gramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (gramMatrix fL γ).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun k : γ ↦ fL k)

/-- Bilinear identity `u ⬝ᵥ (G *ᵥ v) = ⟪∑ k, u k • fL k, ∑ m, v m • fL m⟫_ℝ`. -/
theorem dotProduct_gramMatrix_mulVec (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u v : γ → ℝ) :
    u ⬝ᵥ (gramMatrix fL γ *ᵥ v) = inner ℝ (∑ k : γ, u k • fL k) (∑ m : γ, v m • fL m) := by
  simpa [gramMatrix_eq_gram] using Matrix.star_dotProduct_gram_mulVec (fun k : γ ↦ fL k) u v

/-- Positive definiteness of `gramMatrix fL γ` is equivalent to linear independence of the selected
ensemble vectors `(fL k)_{k ∈ γ}`. -/
theorem posDef_gramMatrix_iff_linearIndependent (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) :
    (gramMatrix fL γ).PosDef ↔ LinearIndependent ℝ (fun k : γ ↦ fL k) :=
  Matrix.posDef_gram_iff_linearIndependent

/-- The kernel submodule in `EuclideanSpace ℝ γ` of the Euclidean linear operator induced by
`gramMatrix fL γ`. -/
noncomputable def gramKerSubmodule (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    Submodule ℝ (EuclideanSpace ℝ γ) :=
  let _ : DecidableEq γ := Classical.decEq γ
  LinearMap.ker (Matrix.toEuclideanLin (gramMatrix fL γ))

theorem gramKerSubmodule_eq_ker_toEuclideanLin (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) [DecidableEq γ] :
    gramKerSubmodule fL γ = LinearMap.ker (Matrix.toEuclideanLin (gramMatrix fL γ)) := by
  ext u
  simp [gramKerSubmodule, Matrix.toLpLin_apply]

theorem mem_gramKerSubmodule_iff_mulVec_eq_zero (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) (u : EuclideanSpace ℝ γ) :
    u ∈ gramKerSubmodule fL γ ↔ gramMatrix fL γ *ᵥ u.ofLp = 0 := by
  simp [gramKerSubmodule, Matrix.toLpLin_apply]

/-- A coefficient vector `u` lies in the kernel of `gramMatrix fL γ` if and only if the linear
combination `∑ k : γ, u k • fL k` vanishes in `EuclideanSpace ℝ (Fin N_x)`. -/
@[simp, grind =]
theorem mem_gramKerSubmodule_iff (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u : EuclideanSpace ℝ γ) :
    u ∈ gramKerSubmodule fL γ ↔ ∑ k : γ, u k • fL k = 0 := by
  rw [mem_gramKerSubmodule_iff_mulVec_eq_zero]
  constructor
  · intro hu
    have h0 : u.ofLp ⬝ᵥ (gramMatrix fL γ *ᵥ u.ofLp) = 0 := by simp [hu]
    rw [dotProduct_gramMatrix_mulVec, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hsum
    ext m
    change (∑ k : γ, inner ℝ (fL m) (fL k) * u k) = 0
    have hinner : inner ℝ (fL m) (∑ k : γ, u k • fL k) = 0 := by rw [hsum, inner_zero_right]
    simpa [inner_sum, inner_smul_right, mul_comm] using hinner

/-- Matrix in standard coordinates of the orthogonal projection
`(gramKerSubmodule fL γ).starProjection` onto the kernel of `gramMatrix fL γ`. -/
noncomputable def gramKerProjMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    Matrix γ γ ℝ :=
  let _ : DecidableEq γ := Classical.decEq γ
  Matrix.toEuclideanLin.symm (gramKerSubmodule fL γ).starProjection.toLinearMap

theorem toLp_gramKerProjMatrix_mulVec (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u : EuclideanSpace ℝ γ) :
    WithLp.toLp 2 (gramKerProjMatrix fL γ *ᵥ u.ofLp) =
      (gramKerSubmodule fL γ).starProjection u := by
  let _ : DecidableEq γ := Classical.decEq γ
  have h : Matrix.toEuclideanLin
      (Matrix.toEuclideanLin.symm
        (gramKerSubmodule fL γ).starProjection.toLinearMap) u =
      (gramKerSubmodule fL γ).starProjection u := by
    rw [LinearEquiv.apply_symm_apply]; rfl
  exact h

theorem gramKerProjMatrix_eq_symm_toEuclideanLin (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) [DecidableEq γ] :
    gramKerProjMatrix fL γ =
      Matrix.toEuclideanLin.symm (gramKerSubmodule fL γ).starProjection.toLinearMap := by
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := γ) (n := γ)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.ext (toLp_gramKerProjMatrix_mulVec fL γ)

theorem toEuclideanLin_gramKerProjMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) [DecidableEq γ] :
    Matrix.toEuclideanLin (gramKerProjMatrix fL γ) =
      (gramKerSubmodule fL γ).starProjection.toLinearMap := by
  rw [gramKerProjMatrix_eq_symm_toEuclideanLin, LinearEquiv.apply_symm_apply]

/-- The kernel orthogonal projection matrix `gramKerProjMatrix fL γ` is Hermitian. -/
theorem isHermitian_gramKerProjMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (gramKerProjMatrix fL γ).IsHermitian := by
  let _ : DecidableEq γ := Classical.decEq γ
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_gramKerProjMatrix]
  exact (gramKerSubmodule fL γ).starProjection_isSymmetric

/-- The kernel orthogonal projection matrix `gramKerProjMatrix fL γ` is symmetric. -/
theorem isSymm_gramKerProjMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (gramKerProjMatrix fL γ).IsSymm := by
  ext k m
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (isHermitian_gramKerProjMatrix fL γ).eq k) m

/-- The kernel orthogonal projection matrix `gramKerProjMatrix fL γ` is idempotent. -/
@[simp]
theorem gramKerProjMatrix_mul_self (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    gramKerProjMatrix fL γ * gramKerProjMatrix fL γ = gramKerProjMatrix fL γ := by
  let _ : DecidableEq γ := Classical.decEq γ
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := γ) (n := γ)).injective
  refine LinearMap.ext fun u ↦ ?_
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_gramKerProjMatrix]
  exact DFunLike.congr_fun (gramKerSubmodule fL γ).isIdempotentElem_starProjection.eq u

/-- `gramMatrix fL γ` annihilates `gramKerProjMatrix fL γ` on the right (`G * Π = 0`). -/
@[simp]
theorem gramMatrix_mul_gramKerProjMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    gramMatrix fL γ * gramKerProjMatrix fL γ = 0 := by
  let _ : DecidableEq γ := Classical.decEq γ
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := γ) (n := γ)).injective
  refine LinearMap.ext fun u ↦ ?_
  have hmem := (mem_gramKerSubmodule_iff_mulVec_eq_zero fL γ _).mp
    (Submodule.starProjection_apply_mem (gramKerSubmodule fL γ) u)
  have hproj : gramKerProjMatrix fL γ *ᵥ u.ofLp =
      ((gramKerSubmodule fL γ).starProjection u).ofLp :=
    congrArg WithLp.ofLp (toLp_gramKerProjMatrix_mulVec fL γ u)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
    map_zero, LinearMap.zero_apply]
  change WithLp.toLp 2 (gramMatrix fL γ *ᵥ (gramKerProjMatrix fL γ *ᵥ u.ofLp)) = 0
  rw [hproj, hmem, WithLp.toLp_zero]

/-- `gramKerProjMatrix fL γ` annihilates `gramMatrix fL γ` on the left (`Π * G = 0`). -/
@[simp]
theorem gramKerProjMatrix_mul_gramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    gramKerProjMatrix fL γ * gramMatrix fL γ = 0 := by
  rw [← (isSymm_gramKerProjMatrix fL γ).eq, ← (isSymm_gramMatrix fL γ).eq, ← Matrix.transpose_mul,
    gramMatrix_mul_gramKerProjMatrix, Matrix.transpose_zero]

/-- The kernel-regularized Gramian matrix `G̃ = G - Π`. -/
noncomputable def regGramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    Matrix γ γ ℝ :=
  gramMatrix fL γ - gramKerProjMatrix fL γ

lemma regGramMatrix_def (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    regGramMatrix fL γ = gramMatrix fL γ - gramKerProjMatrix fL γ := rfl

@[simp, grind =]
lemma regGramMatrix_apply (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (k m : γ) :
    regGramMatrix fL γ k m = gramMatrix fL γ k m - gramKerProjMatrix fL γ k m := rfl

/-- The regularized Gramian matrix `regGramMatrix fL γ` is symmetric. -/
theorem isSymm_regGramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (regGramMatrix fL γ).IsSymm :=
  (isSymm_gramMatrix fL γ).sub (isSymm_gramKerProjMatrix fL γ)

/-- The regularized Gramian matrix `regGramMatrix fL γ` is Hermitian. -/
theorem isHermitian_regGramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    (regGramMatrix fL γ).IsHermitian :=
  (isHermitian_gramMatrix fL γ).sub (isHermitian_gramKerProjMatrix fL γ)

/-- Unconditional injectivity of `regGramMatrix fL γ`: if `(G - Π) *ᵥ u = 0`, then `u = 0`. -/
theorem eq_zero_of_regGramMatrix_mulVec_eq_zero (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) {u : γ → ℝ} (hu : regGramMatrix fL γ *ᵥ u = 0) : u = 0 := by
  rw [regGramMatrix_def, Matrix.sub_mulVec, sub_eq_zero] at hu
  have hpi : gramKerProjMatrix fL γ *ᵥ u = 0 := by
    calc
      gramKerProjMatrix fL γ *ᵥ u
        = (gramKerProjMatrix fL γ * gramKerProjMatrix fL γ) *ᵥ u := by
            rw [gramKerProjMatrix_mul_self]
      _ = gramKerProjMatrix fL γ *ᵥ (gramKerProjMatrix fL γ *ᵥ u) := by
            rw [Matrix.mulVec_mulVec]
      _ = gramKerProjMatrix fL γ *ᵥ (gramMatrix fL γ *ᵥ u) := by rw [← hu]
      _ = (gramKerProjMatrix fL γ * gramMatrix fL γ) *ᵥ u := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by simp
  let uE : EuclideanSpace ℝ γ := WithLp.toLp 2 u
  have hself : (gramKerSubmodule fL γ).starProjection uE = uE :=
    Submodule.starProjection_eq_self_iff.mpr
      ((mem_gramKerSubmodule_iff_mulVec_eq_zero fL γ uE).mpr (hu.trans hpi))
  have hproj := toLp_gramKerProjMatrix_mulVec fL γ uE
  rw [hself] at hproj
  simpa [uE, hpi] using congrArg WithLp.ofLp hproj.symm

/-- The regularized Gramian `regGramMatrix fL γ = G - Π` is unconditionally invertible for every
ensemble `fL` and every node subset `γ`. -/
theorem isUnit_regGramMatrix (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    [DecidableEq γ] :
    IsUnit (regGramMatrix fL γ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hdiff : regGramMatrix fL γ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_regGramMatrix_mulVec_eq_zero fL γ hdiff)

/-- On the kernel `gramKerSubmodule fL γ`, `regGramMatrix fL γ` acts as `-1`. -/
theorem regGramMatrix_mulVec_eq_neg_of_mem_ker (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    {u : EuclideanSpace ℝ γ} (hu : u ∈ gramKerSubmodule fL γ) :
    regGramMatrix fL γ *ᵥ u.ofLp = -u.ofLp := by
  have hg := (mem_gramKerSubmodule_iff_mulVec_eq_zero fL γ u).mp hu
  have hpi : gramKerProjMatrix fL γ *ᵥ u.ofLp = u.ofLp :=
    congrArg WithLp.ofLp
      ((toLp_gramKerProjMatrix_mulVec fL γ u).trans (Submodule.starProjection_eq_self_iff.mpr hu))
  rw [regGramMatrix_def, Matrix.sub_mulVec, hg, hpi, zero_sub]

/-- Whenever `gramKerSubmodule fL γ` contains a nonzero vector `u`, `regGramMatrix fL γ` has `-1`
as an eigenvalue with eigenvector `u`. -/
theorem exists_neg_eigenvector_regGramMatrix_of_mem_ker (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) (hker : ∃ u : EuclideanSpace ℝ γ, u ≠ 0 ∧ u ∈ gramKerSubmodule fL γ) :
    ∃ u : γ → ℝ, u ≠ 0 ∧ regGramMatrix fL γ *ᵥ u = -u := by
  rcases hker with ⟨u, hu0, hu⟩
  exact ⟨u.ofLp, fun h ↦ hu0 (WithLp.ofLp_injective 2 h),
    regGramMatrix_mulVec_eq_neg_of_mem_ker fL γ hu⟩

/-- Selected vectors `(fL k)_{k ∈ γ}` are linearly independent if and only if the kernel projection
matrix `gramKerProjMatrix fL γ` vanishes. -/
theorem linearIndependent_iff_gramKerProjMatrix_eq_zero
    (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    LinearIndependent ℝ (fun k : γ ↦ fL k) ↔ gramKerProjMatrix fL γ = 0 := by
  let _ : DecidableEq γ := Classical.decEq γ
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli
    have hbot : gramKerSubmodule fL γ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      ext k
      exact hli u.ofLp ((mem_gramKerSubmodule_iff fL γ u).mp hu) k
    apply (@Matrix.toEuclideanLin ℝ _ _ _ _ _).injective
    refine LinearMap.ext fun u ↦ ?_
    rw [toEuclideanLin_gramKerProjMatrix, hbot]
    simp
  · intro hzero g hg k
    let u : EuclideanSpace ℝ γ := WithLp.toLp 2 g
    have hself : (gramKerSubmodule fL γ).starProjection u = u :=
      Submodule.starProjection_eq_self_iff.mpr ((mem_gramKerSubmodule_iff fL γ u).mpr hg)
    have hproj := toLp_gramKerProjMatrix_mulVec fL γ u
    rw [hzero, Matrix.zero_mulVec, hself] at hproj
    exact congrFun (congrArg WithLp.ofLp hproj.symm) k

/-- When `(fL k)_{k ∈ γ}` is linearly independent, `regGramMatrix fL γ` equals `gramMatrix fL γ`
and is strictly positive definite. -/
theorem posDef_regGramMatrix_of_linearIndependent (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) (hli : LinearIndependent ℝ (fun k : γ ↦ fL k)) :
    (regGramMatrix fL γ).PosDef := by
  rw [regGramMatrix_def, (linearIndependent_iff_gramKerProjMatrix_eq_zero fL γ).mp hli, sub_zero]
  exact (posDef_gramMatrix_iff_linearIndependent fL γ).mpr hli

/-- `regGramMatrix fL γ` is positive definite if and only if `(fL k)_{k ∈ γ}` is linearly
independent. -/
theorem posDef_regGramMatrix_iff_linearIndependent (fL : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) :
    (regGramMatrix fL γ).PosDef ↔ LinearIndependent ℝ (fun k : γ ↦ fL k) := by
  refine ⟨fun hpd ↦ ?_, posDef_regGramMatrix_of_linearIndependent fL γ⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hgne : g ≠ 0 := fun hg0 ↦ hne fun k ↦ congrFun hg0 k
  let u : EuclideanSpace ℝ γ := WithLp.toLp 2 g
  have hneg := regGramMatrix_mulVec_eq_neg_of_mem_ker fL γ
    ((mem_gramKerSubmodule_iff fL γ u).mpr hg)
  have hpos := hpd.re_dotProduct_pos hgne
  change 0 < star g ⬝ᵥ (regGramMatrix fL γ *ᵥ g) at hpos
  rw [hneg, dotProduct_neg, star_trivial] at hpos
  have hnonneg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (g k)
  linarith

/-- Right-hand side vector `f_k(v_ℓ) = ⟪fL k, fL ℓ⟫_ℝ` of the Galerkin projection system. -/
noncomputable def gramRhs (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    γ → ℝ :=
  fun k ↦ inner ℝ (fL k) (fL ℓ)

lemma gramRhs_def (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    gramRhs fL γ ℓ = fun (k : γ) ↦ inner ℝ (fL k) (fL ℓ) := rfl

@[simp, grind =]
lemma gramRhs_apply (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) (k : γ) :
    gramRhs fL γ ℓ k = inner ℝ (fL k) (fL ℓ) := rfl

/-- The Galerkin right-hand side `gramRhs fL γ ℓ` is orthogonal to `gramKerSubmodule fL γ`, so
`gramKerProjMatrix fL γ *ᵥ gramRhs fL γ ℓ = 0`. -/
@[simp]
theorem gramKerProjMatrix_mulVec_gramRhs (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) :
    gramKerProjMatrix fL γ *ᵥ gramRhs fL γ ℓ = 0 := by
  let b : EuclideanSpace ℝ γ := WithLp.toLp 2 (gramRhs fL γ ℓ)
  have horth : b ∈ (gramKerSubmodule fL γ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [mem_gramKerSubmodule_iff] at hu
    change ∑ k : γ, gramRhs fL γ ℓ k * u k = 0
    have hinner : inner ℝ (∑ k : γ, u k • fL k) (fL ℓ) = 0 := by rw [hu, inner_zero_left]
    simpa [sum_inner, inner_smul_left, gramRhs_apply, mul_comm] using hinner
  have hzero : (gramKerSubmodule fL γ).starProjection b = 0 :=
    (gramKerSubmodule fL γ).eq_starProjection_of_mem_orthogonal (zero_mem _) (by simpa using horth)
  simpa [b, hzero] using congrArg WithLp.ofLp (toLp_gramKerProjMatrix_mulVec fL γ b)

/-- Low-fidelity projection coefficients `c^L(v_ℓ) = (G - Π)⁻¹ f(v_ℓ)`. -/
noncomputable def projCoeffs (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    γ → ℝ :=
  let _ : DecidableEq γ := Classical.decEq γ
  (regGramMatrix fL γ)⁻¹ *ᵥ gramRhs fL γ ℓ

/-- `projCoeffs fL γ ℓ` solves the regularized Gramian linear system `G̃ *ᵥ c = f`. -/
@[simp]
theorem regGramMatrix_mulVec_projCoeffs (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) :
    regGramMatrix fL γ *ᵥ projCoeffs fL γ ℓ = gramRhs fL γ ℓ := by
  let _ : DecidableEq γ := Classical.decEq γ
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_regGramMatrix fL γ)
  simp [projCoeffs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]

/-- Uniqueness of the solution to `regGramMatrix fL γ *ᵥ c = gramRhs fL γ ℓ`. -/
theorem eq_projCoeffs_of_regGramMatrix_mulVec (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) {c : γ → ℝ} (hc : regGramMatrix fL γ *ᵥ c = gramRhs fL γ ℓ) :
    c = projCoeffs fL γ ℓ := by
  refine sub_eq_zero.mp (eq_zero_of_regGramMatrix_mulVec_eq_zero fL γ ?_)
  rw [Matrix.mulVec_sub, hc, regGramMatrix_mulVec_projCoeffs, sub_self]

theorem projCoeffs_eq_inv_mulVec (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    [DecidableEq γ] (ℓ : ι) :
    projCoeffs fL γ ℓ = (regGramMatrix fL γ)⁻¹ *ᵥ gramRhs fL γ ℓ := by
  symm
  apply eq_projCoeffs_of_regGramMatrix_mulVec
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_regGramMatrix fL γ)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- The projection coefficients have zero component in the kernel of `gramMatrix fL γ`. -/
@[simp]
theorem gramKerProjMatrix_mulVec_projCoeffs (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) :
    gramKerProjMatrix fL γ *ᵥ projCoeffs fL γ ℓ = 0 := by
  have h := congrArg (gramKerProjMatrix fL γ *ᵥ ·) (regGramMatrix_mulVec_projCoeffs fL γ ℓ)
  rw [regGramMatrix_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    gramKerProjMatrix_mul_gramMatrix, Matrix.zero_mulVec, Matrix.mulVec_mulVec,
    gramKerProjMatrix_mul_self, zero_sub, gramKerProjMatrix_mulVec_gramRhs] at h
  exact neg_eq_zero.mp h

/-- `projCoeffs fL γ ℓ` solves the unregularized normal equations `G *ᵥ c = f` even when `G` is
singular. -/
@[simp]
theorem gramMatrix_mulVec_projCoeffs (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) :
    gramMatrix fL γ *ᵥ projCoeffs fL γ ℓ = gramRhs fL γ ℓ := by
  have h := regGramMatrix_mulVec_projCoeffs fL γ ℓ
  rwa [regGramMatrix_def, Matrix.sub_mulVec, gramKerProjMatrix_mulVec_projCoeffs, sub_zero] at h

/-- Low-fidelity reconstructed vector `P_γ[fL ℓ] = ∑ k : γ, projCoeffs fL γ ℓ k • fL k`. -/
noncomputable def lfProjection (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    EuclideanSpace ℝ (Fin N_x) :=
  ∑ k : γ, projCoeffs fL γ ℓ k • fL k

lemma lfProjection_def (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    lfProjection fL γ ℓ = ∑ k : γ, projCoeffs fL γ ℓ k • fL k := rfl

@[simp, grind =]
lemma lfProjection_apply (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι)
    (i : Fin N_x) :
    lfProjection fL γ ℓ i = ∑ k : γ, projCoeffs fL γ ℓ k * fL k i := by
  simp [lfProjection]

/-- `lfProjection fL γ ℓ` is identically equal to the exact orthogonal projection of `fL ℓ` onto
the subspace spanned by `fL '' γ`, unconditionally (even when `(fL k)_{k ∈ γ}` is linearly
dependent). -/
theorem lfProjection_eq_starProjection (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) :
    lfProjection fL γ ℓ =
      (Submodule.span ℝ (fL '' (γ : Set ι))).starProjection (fL ℓ) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
  · intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨m, hm, rfl⟩
    rw [inner_sub_left]
    have hrow := congrFun (gramMatrix_mulVec_projCoeffs fL γ ℓ) ⟨m, hm⟩
    change (∑ k : γ, inner ℝ (fL m) (fL k) * projCoeffs fL γ ℓ k) = inner ℝ (fL m) (fL ℓ) at hrow
    have hsum : inner ℝ (lfProjection fL γ ℓ) (fL m) = inner ℝ (fL ℓ) (fL m) := by
      calc
        inner ℝ (lfProjection fL γ ℓ) (fL m)
          = ∑ k : γ, inner ℝ (fL m) (fL k) * projCoeffs fL γ ℓ k := by
              simp only [lfProjection, sum_inner, inner_smul_left, RCLike.conj_to_real]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (fL m), mul_comm]
        _ = inner ℝ (fL ℓ) (fL m) := hrow.trans (real_inner_comm _ _)
    linarith

/-- For every selected node `k ∈ γ`, `lfProjection fL γ k = fL k` unconditionally. -/
theorem lfProjection_eq_self_of_mem (fL : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι} {k : ι}
    (hk : k ∈ γ) :
    lfProjection fL γ k = fL k := by
  rw [lfProjection_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- Squared `ℓ²` norm identity `‖lfProjection fL γ ℓ‖ ^ 2 = c ⬝ᵥ (G̃ *ᵥ c)`. -/
theorem norm_lfProjection_sq_eq (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    ‖lfProjection fL γ ℓ‖ ^ 2 =
      projCoeffs fL γ ℓ ⬝ᵥ (regGramMatrix fL γ *ᵥ projCoeffs fL γ ℓ) := by
  rw [regGramMatrix_def, Matrix.sub_mulVec, gramKerProjMatrix_mulVec_projCoeffs, sub_zero,
    dotProduct_gramMatrix_mulVec, ← lfProjection_def, real_inner_self_eq_norm_sq]

/-- Orthogonal projection contractive bound `‖lfProjection fL γ ℓ‖ ≤ ‖fL ℓ‖`. -/
theorem norm_lfProjection_le (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    ‖lfProjection fL γ ℓ‖ ≤ ‖fL ℓ‖ := by
  rw [lfProjection_eq_starProjection]
  exact Submodule.norm_starProjection_apply_le _ (fL ℓ)

/-- Squared orthogonal projection contractive bound `‖lfProjection fL γ ℓ‖ ^ 2 ≤ ‖fL ℓ‖ ^ 2`. -/
theorem norm_lfProjection_sq_le (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    ‖lfProjection fL γ ℓ‖ ^ 2 ≤ ‖fL ℓ‖ ^ 2 :=
  sq_le_sq' (by linarith [norm_nonneg (lfProjection fL γ ℓ), norm_nonneg (fL ℓ)])
    (norm_lfProjection_le fL γ ℓ)

/-- Smallest strictly positive eigenvalue of `gramMatrix fL γ` on `(gramKerSubmodule fL γ)ᗮ`
(defaulting to `1` in the degenerate case `gramMatrix fL γ = 0`, where `projCoeffs = 0`). -/
noncomputable def minPosGramEigenvalue (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) : ℝ :=
  let _ : DecidableEq γ := Classical.decEq γ
  let hG := isHermitian_gramMatrix fL γ
  let S := Finset.univ.filter (fun j : γ ↦ 0 < hG.eigenvalues j)
  if hS : S.Nonempty then S.inf' hS hG.eigenvalues else 1

/-- `minPosGramEigenvalue fL γ` is always strictly positive. -/
theorem minPosGramEigenvalue_pos (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    0 < minPosGramEigenvalue fL γ := by
  classical
  simp only [minPosGramEigenvalue]
  split_ifs with hS
  · exact (Finset.lt_inf'_iff hS).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
  · exact zero_lt_one

/-- Spectral lower bound `λ₀ * ∑ k, (projCoeffs k) ^ 2 ≤ ‖lfProjection fL γ ℓ‖ ^ 2` on the
orthogonal complement of `ker G`. -/
theorem minPosGramEigenvalue_mul_sum_projCoeffs_sq_le
    (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    minPosGramEigenvalue fL γ * (∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2) ≤
      ‖lfProjection fL γ ℓ‖ ^ 2 := by
  let d : DecidableEq γ := Classical.decEq γ
  let hG := isHermitian_gramMatrix fL γ
  let b := hG.eigenvectorBasis
  let c : EuclideanSpace ℝ γ := WithLp.toLp 2 (projCoeffs fL γ ℓ)
  have hc_orth : c ∈ (gramKerSubmodule fL γ)ᗮ := by
    have hmem := (gramKerSubmodule fL γ).sub_starProjection_mem_orthogonal c
    have h0 : (gramKerSubmodule fL γ).starProjection c = 0 := by
      rw [← toLp_gramKerProjMatrix_mulVec]
      simp [c, gramKerProjMatrix_mulVec_projCoeffs]
    simpa [h0] using hmem
  have hnorm_c : ∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2 = ∑ j : γ, (inner ℝ (b j) c) ^ 2 := by
    calc
      ∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2 = ‖c‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [c]
      _ = ∑ j : γ, (inner ℝ (b j) c) ^ 2 := (b.sum_sq_inner_right c).symm
  have hquad_c : ‖lfProjection fL γ ℓ‖ ^ 2 =
      ∑ j : γ, hG.eigenvalues j * (inner ℝ (b j) c) ^ 2 := by
    rw [norm_lfProjection_sq_eq, regGramMatrix_def, Matrix.sub_mulVec,
      gramKerProjMatrix_mulVec_projCoeffs, sub_zero]
    let gc : EuclideanSpace ℝ γ := WithLp.toLp 2 (gramMatrix fL γ *ᵥ c.ofLp)
    have hgc : projCoeffs fL γ ℓ ⬝ᵥ (gramMatrix fL γ *ᵥ projCoeffs fL γ ℓ) = inner ℝ c gc := by
      simp [c, gc, PiLp.inner_apply, dotProduct, mul_comm]
    rw [hgc, ← b.sum_inner_mul_inner c gc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig := hG.mulVec_eigenvectorBasis j
    have hsymm : inner ℝ (b j) gc = hG.eigenvalues j * inner ℝ (b j) c := by
      calc
        inner ℝ (b j) gc = (b j).ofLp ⬝ᵥ (gramMatrix fL γ *ᵥ c.ofLp) := by
          simp [gc, PiLp.inner_apply, dotProduct, mul_comm]
        _ = (gramMatrix fL γ *ᵥ (b j).ofLp) ⬝ᵥ c.ofLp := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_gramMatrix fL γ).eq,
            dotProduct_comm]
        _ = (hG.eigenvalues j • (b j).ofLp) ⬝ᵥ c.ofLp := by rw [heig]
        _ = hG.eigenvalues j * inner ℝ (b j) c := by
          rw [smul_dotProduct, PiLp.inner_apply, smul_eq_mul, dotProduct_comm]
          rfl
    rw [← real_inner_comm c (b j), hsymm, sq]
    ring
  rw [hnorm_c, hquad_c, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le ((posSemidef_gramMatrix fL γ).eigenvalues_nonneg j) with hzero | hpos
  · have hbj_ker : b j ∈ gramKerSubmodule fL γ := by
      rw [mem_gramKerSubmodule_iff_mulVec_eq_zero, hG.mulVec_eigenvectorBasis j, ← hzero,
        zero_smul]
    simp [Submodule.inner_right_of_mem_orthogonal hbj_ker hc_orth]
  · have hle : minPosGramEigenvalue fL γ ≤ hG.eigenvalues j := by
      simp only [minPosGramEigenvalue]
      split_ifs with hS
      · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      · exact False.elim (hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Spectral `ℓ²` bound on projection coefficients:
`∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2 ≤ (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ ^ 2`. -/
theorem sum_projCoeffs_sq_le (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    ∑ k : γ, (projCoeffs fL γ ℓ k) ^ 2 ≤
      (minPosGramEigenvalue fL γ)⁻¹ * ‖fL ℓ‖ ^ 2 := by
  rw [inv_mul_eq_div, le_div_iff₀' (minPosGramEigenvalue_pos fL γ)]
  exact (minPosGramEigenvalue_mul_sum_projCoeffs_sq_le fL γ ℓ).trans
    (norm_lfProjection_sq_le fL γ ℓ)

end GramSystem

/-! ### Section 2: Bi-Fidelity Reconstruction and Parametric UQ Specialization -/

section BifidelityReconstruction

variable {ι : Type*} {N_x : ℕ}

/-- Bi-fidelity reconstruction `fB(v_ℓ) = ∑ k : γ, projCoeffs fL γ ℓ k • fH k`, combining
low-fidelity projection coefficients with high-fidelity evaluations on the selected nodes `γ`. -/
noncomputable def bfReconstruct (fL fH : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    EuclideanSpace ℝ (Fin N_x) :=
  ∑ k : γ, projCoeffs fL γ ℓ k • fH k

lemma bfReconstruct_def (fL fH : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    bfReconstruct fL fH γ ℓ = ∑ k : γ, projCoeffs fL γ ℓ k • fH k := rfl

@[simp, grind =]
lemma bfReconstruct_apply (fL fH : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι)
    (i : Fin N_x) :
    bfReconstruct fL fH γ ℓ i = ∑ k : γ, projCoeffs fL γ ℓ k * fH k i := by
  simp [bfReconstruct]

/-- Self-consistency: reconstructing the low-fidelity ensemble itself yields `lfProjection`. -/
@[simp]
theorem bfReconstruct_self (fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    bfReconstruct fL fL γ ℓ = lfProjection fL γ ℓ := rfl

/-- Exact vectorwise three-term bi-fidelity error decomposition:
`fH ℓ - fB ℓ = (fH ℓ - fL ℓ) + ∑ k : γ, c_k(ℓ) • (fL k - fH k) + (fL ℓ - lfProjection fL γ ℓ)`. -/
theorem sub_bfReconstruct_eq (fL fH : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (ℓ : ι) :
    fH ℓ - bfReconstruct fL fH γ ℓ =
      (fH ℓ - fL ℓ) + (∑ k : γ, projCoeffs fL γ ℓ k • (fL k - fH k)) +
        (fL ℓ - lfProjection fL γ ℓ) := by
  simp only [bfReconstruct_def, lfProjection_def, smul_sub, Finset.sum_sub_distrib]; abel

/-- Exact coordinatewise three-term bi-fidelity error decomposition at spatial grid index `i`. -/
theorem sub_bfReconstruct_apply_eq (fL fH : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (ℓ : ι) (i : Fin N_x) :
    fH ℓ i - bfReconstruct fL fH γ ℓ i =
      (fH ℓ i - fL ℓ i) + (∑ k : γ, projCoeffs fL γ ℓ k * (fL k i - fH k i)) +
        (fL ℓ i - lfProjection fL γ ℓ i) := by
  simpa [mul_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin N_x) ↦ v i)
    (sub_bfReconstruct_eq fL fH γ ℓ)

/-- Under linear independence of `(fL m)_{m ∈ γ}`, the projection coefficients at any selected
node `k ∈ γ` form the Kronecker delta vector at `k`. -/
theorem projCoeffs_eq_single_of_mem [DecidableEq ι] (fL : ι → EuclideanSpace ℝ (Fin N_x))
    {γ : Finset ι} {k : ι} (hk : k ∈ γ) (hli : LinearIndependent ℝ (fun m : γ ↦ fL m)) :
    projCoeffs fL γ k = Pi.single ⟨k, hk⟩ 1 := by
  symm
  apply eq_projCoeffs_of_regGramMatrix_mulVec
  rw [regGramMatrix_def, (linearIndependent_iff_gramKerProjMatrix_eq_zero fL γ).mp hli, sub_zero]
  ext m; simp [gramMatrix_apply, gramRhs_apply]

/-- Nodal interpolation exactness: when `(fL m)_{m ∈ γ}` is linearly independent, `bfReconstruct`
reproduces the exact high-fidelity state `fH k` at every selected node `k ∈ γ`. -/
theorem bfReconstruct_eq_of_mem (fL fH : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι} {k : ι}
    (hk : k ∈ γ) (hli : LinearIndependent ℝ (fun m : γ ↦ fL m)) :
    bfReconstruct fL fH γ k = fH k := by
  classical
  rw [bfReconstruct_def, projCoeffs_eq_single_of_mem fL hk hli]
  simp [Pi.single_apply]

/-- Parametric uncertainty-quantification bi-fidelity stochastic collocation surrogate over an
arbitrary uncertain parameter space `Param`: evaluates `uB(z) = ∑ k : zNodes, c_k^L(z) • uH k` at
query parameter `z : Param`. -/
noncomputable def uqBfApprox {Param : Type*} (uL uH : Param → EuclideanSpace ℝ (Fin N_x))
    (zNodes : Finset Param) (z : Param) : EuclideanSpace ℝ (Fin N_x) :=
  bfReconstruct uL uH zNodes z

lemma uqBfApprox_def {Param : Type*} (uL uH : Param → EuclideanSpace ℝ (Fin N_x))
    (zNodes : Finset Param) (z : Param) :
    uqBfApprox uL uH zNodes z = bfReconstruct uL uH zNodes z := rfl

@[simp, grind =]
lemma uqBfApprox_apply {Param : Type*} (uL uH : Param → EuclideanSpace ℝ (Fin N_x))
    (zNodes : Finset Param) (z : Param) (i : Fin N_x) :
    uqBfApprox uL uH zNodes z i = ∑ k : zNodes, projCoeffs uL zNodes z k * uH k i :=
  bfReconstruct_apply uL uH zNodes z i

/-- Galerkin orthogonality of the low-fidelity stochastic collocation projection `uqBfApprox uL uL`
against every selected parameter node `k ∈ zNodes`. -/
theorem uqBfApprox_galerkin_orthogonality {Param : Type*}
    (uL : Param → EuclideanSpace ℝ (Fin N_x)) (zNodes : Finset Param) (z : Param) (k : zNodes) :
    inner ℝ (uL z - uqBfApprox uL uL zNodes z) (uL k) = 0 := by
  rw [uqBfApprox_def, bfReconstruct_self, lfProjection_eq_starProjection]
  exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)

/-- Nodal exactness of `uqBfApprox` at every collocation point `z ∈ zNodes` when
`(uL m)_{m ∈ zNodes}` is linearly independent. -/
theorem uqBfApprox_eq_of_mem {Param : Type*} (uL uH : Param → EuclideanSpace ℝ (Fin N_x))
    {zNodes : Finset Param} {z : Param} (hz : z ∈ zNodes)
    (hli : LinearIndependent ℝ (fun m : zNodes ↦ uL m)) :
    uqBfApprox uL uH zNodes z = uH z :=
  bfReconstruct_eq_of_mem uL uH hz hli

end BifidelityReconstruction

end Papers.arxiv_2507_19945
