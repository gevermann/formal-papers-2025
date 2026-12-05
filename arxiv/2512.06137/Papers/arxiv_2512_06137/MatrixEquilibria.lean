module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.MatrixGradientFlow
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Orthogonal Equivariance, SVD Decoupling, and Equilibrium Orbit on `𝔐_d`

Orthogonal `O_d × O_d`-equivariance of `dlnMetricOpCLM`, `frobeniusGrad`, and `matrixFlowRHS`,
arbitrary positive diagonal reduction (`matrixFlowRHS_diagonal_eq`, `matrixFlowRHS_svd_eq`),
SVD decoupling `\dot U = \dot V = 0` along simple singular values (`svd_decoupling_of_hasDerivAt`),
equilibrium and global minimizer orbit characterization `𝒪_⋆ = {σ_⋆ Q : Q ∈ O_d}` (Corollary 1.5,
`\label{cor:matrix-orbit}`), and the `(2, 2, 1)` anisotropic matrix counterexample
(`arXiv:2512.06137v1`).

## Main declarations

* `Papers.«arxiv-2512.06137».dlnMetricOpCLM_orthogonal_mul`,
  `Papers.«arxiv-2512.06137».frobeniusGrad_freeEnergyMatrix_orthogonal_mul`,
  `Papers.«arxiv-2512.06137».matrixFlowRHS_orthogonal_mul`: `O_d × O_d`-equivariance on `𝔐_d`.
* `Papers.«arxiv-2512.06137».freeEnergyMatrix_diagonal_eq`,
  `Papers.«arxiv-2512.06137».frobeniusGrad_freeEnergyMatrix_diagonal`,
  `Papers.«arxiv-2512.06137».matrixFlowRHS_diagonal_eq`,
  `Papers.«arxiv-2512.06137».matrixFlowRHS_svd_eq`: diagonal and SVD reductions of `matrixFlowRHS`.
* `Papers.«arxiv-2512.06137».hasDerivAt_matrixFlowRHS_of_svd_const`,
  `Papers.«arxiv-2512.06137».svd_decoupling_of_hasDerivAt`: forward constant-frame SVD evolution
  and converse `\dot U = \dot V = 0` / `\dot Q = 0` decoupling for simple singular values.
* `Papers.«arxiv-2512.06137».matrixEquilibriumOrbit`,
  `Papers.«arxiv-2512.06137».singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit`,
  `Papers.«arxiv-2512.06137».equilibrium_and_minimizer_freeEnergyMatrix`,
  `Papers.«arxiv-2512.06137».mgradient_freeEnergyMatrix_eq_zero_iff`,
  `Papers.«arxiv-2512.06137».anisotropic_equilibrium_and_minimizer_matrix_schatten_one_two_two`:
  Corollary 1.5 and the `(2, 2, 1)` sharpness counterexample.

## Source correspondence

* Section 1 (`chen_kotwal_menon-v2.tex`, lines 311–335):
  - Lines 313–318 (SVD decoupling `\dot U = \dot V = 0`, `Q = U V^T` constant):
    `matrixFlowRHS_svd_eq`, `hasDerivAt_matrixFlowRHS_of_svd_const`,
    `svd_decoupling_of_hasDerivAt`.
  - Eq. `\label{eq:orbit-def}` & Corollary 1.5 (`\label{cor:matrix-orbit}`, lines 322–328):
    `matrixEquilibriumOrbit`, `equilibrium_and_minimizer_freeEnergyMatrix`,
    `mgradient_freeEnergyMatrix_eq_zero_iff`.

## Formalization notes

* In Corollary 1.5 (`\label{cor:matrix-orbit}`, lines 326–328), as in Theorem 1.2, uniqueness of
  the equilibrium orbit requires convexity and `C¹` regularity of `g` and `f`, a positive witness
  `∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`, and `(N, d) ≠ (2, 2)` or strict convexity of `f` with
  `g' > 0`. At `(N, d, p) = (2, 2, 1)`, diagonal `diag(3 / (8 β), 1 / (8 β))` is an invertible
  equilibrium and global minimizer outside `matrixEquilibriumOrbit 2 σ_⋆`
  (`anisotropic_equilibrium_and_minimizer_matrix_schatten_one_two_two`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff Topology

section SpectralConjugation

private lemma posSemidefRpow_orthogonal_conj {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (r : ℝ) :
    Matrix.posSemidefRpow r (U * A * Uᵀ) = U * Matrix.posSemidefRpow r A * Uᵀ := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ r
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hAt : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have hUAUherm : (U * A * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAt, Matrix.mul_assoc]
  have hinter : (U * A * Uᵀ) * U = U * A := by
    simp only [Matrix.mul_assoc, hUgram, Matrix.mul_one]
  have hmul := Matrix.IsHermitian.cfc_mul_eq_mul_cfc hUAUherm hA hinter f
  rw [Matrix.posSemidefRpow_def, Matrix.posSemidefRpow_def]
  calc
    cfc f (U * A * Uᵀ) = cfc f (U * A * Uᵀ) * (U * Uᵀ) := by rw [hUorth, Matrix.mul_one]
    _ = (cfc f (U * A * Uᵀ) * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * cfc f A * Uᵀ := by rw [hmul]

private lemma posSemidefRpow_diagonal_sq {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (r : ℝ) :
    Matrix.posSemidefRpow r (Matrix.diagonal (fun i ↦ σ i ^ 2)) =
      Matrix.diagonal (fun i ↦ σ i ^ (2 * r)) := by
  simpa using posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _) hσ r

end SpectralConjugation

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Orthogonal Equivariance and Diagonal Chamber Reduction -/

section EquivarianceAndDiagonal

private lemma orthogonalGroup_det_isUnit {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : IsUnit U.det := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact isUnit_iff_exists_inv.mpr ⟨U.det, h⟩

private lemma transpose_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU

private lemma orthogonal_perm_diagonal_eq {d : ℕ} (σ : Fin d → ℝ) (π : Equiv.Perm (Fin d)) :
    (π⁻¹).permMatrix ℝ * Matrix.diagonal (σ ∘ π) * ((π⁻¹).permMatrix ℝ)ᵀ =
      Matrix.diagonal σ := by
  rw [Matrix.transpose_permMatrix, inv_inv]
  have hvec : ∀ j : Fin d,
      ((π⁻¹).permMatrix ℝ * Matrix.diagonal (σ ∘ π) * π.permMatrix ℝ) *ᵥ
        Pi.single j (1 : ℝ) = Matrix.diagonal σ *ᵥ Pi.single j (1 : ℝ) := fun j ↦ by
    funext i
    simp only [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal,
      Function.comp_def, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  ext i j
  have hi := congrFun (hvec j) i
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hi

/-- Orthogonal equivariance of `dlnMetricOpCLM`:
`𝒜_{N, U X V}(U P V) = U 𝒜_{N, X}(P) V` for `U, V ∈ O_d`. -/
theorem dlnMetricOpCLM_orthogonal_mul {N d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricOpCLM N d (U * X * V) (U * P * V) = U * dlnMetricOpCLM N d X P * V := by
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hVgram : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  have hVorth : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := transpose_mem_orthogonalGroup hV
  have hXXt_eq : (U * X * V) * (U * X * V)ᵀ = U * (X * Xᵀ) * Uᵀ := by
    calc (U * X * V) * (U * X * V)ᵀ
        = U * (X * (V * Vᵀ) * Xᵀ) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * (X * Xᵀ) * Uᵀ := by rw [hVorth, Matrix.mul_one]
  have hXtX_eq : (U * X * V)ᵀ * (U * X * V) = Vᵀ * (Xᵀ * X) * (Vᵀ)ᵀ := by
    calc (U * X * V)ᵀ * (U * X * V)
        = Vᵀ * (Xᵀ * (Uᵀ * U) * X) * (Vᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * (Xᵀ * X) * (Vᵀ)ᵀ := by rw [hUgram, Matrix.mul_one]
  have hXXt_herm : (X * Xᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  have hXtX_herm : (Xᵀ * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  rw [dlnMetricOpCLM_apply, dlnMetricOpCLM_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hXXt_eq, hXtX_eq, posSemidefRpow_orthogonal_conj hU hXXt_herm,
    posSemidefRpow_orthogonal_conj hVt hXtX_herm, Matrix.transpose_transpose]
  calc
    (U * Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ) * Uᵀ) *
        (U * P * V) * (Vᵀ * Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X) * V)
        = U * Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ) *
            ((Uᵀ * U) * P * (V * Vᵀ)) *
            Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X) * V := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ) * P *
          Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X)) * V := by
        rw [hUgram, hVorth, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Orthogonal equivariance of `frobeniusGrad (freeEnergyMatrix E N d β)` on `𝔐_d`. -/
theorem frobeniusGrad_freeEnergyMatrix_orthogonal_mul {E : SpectralEnergy} {N d : ℕ}
    (hN : 1 ≤ N) (β : ℝ) (hg_diff : Differentiable ℝ E.g)
    (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0)) {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    frobeniusGrad (freeEnergyMatrix E N d β) (U * X * V) =
      U * frobeniusGrad (freeEnergyMatrix E N d β) X * V := by
  have hUXV : IsUnit (U * X * V).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact ((orthogonalGroup_det_isUnit hU).mul hX).mul (orthogonalGroup_det_isUnit hV)
  exact frobeniusGrad_orthogonal_mul (freeEnergyMatrix E N d β) hU hV
    (fun Y ↦ freeEnergyMatrix_orthogonal_mul E N d β hU hV Y)
    (differentiableAt_freeEnergyMatrix_of_c1 hN β hg_diff hf_c1 hUXV)

/-- Orthogonal equivariance of `matrixFlowRHS E N d β` on `𝔐_d`. -/
theorem matrixFlowRHS_orthogonal_mul {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    matrixFlowRHS E N d β (U * X * V) = U * matrixFlowRHS E N d β X * V := by
  rw [matrixFlowRHS_def, matrixFlowRHS_def,
    frobeniusGrad_freeEnergyMatrix_orthogonal_mul hN β hg_diff hf_c1 hU hV hX,
    ← dlnMetricOpCLM_apply, ← dlnMetricOpCLM_apply, dlnMetricOpCLM_orthogonal_mul hU hV,
    Matrix.mul_neg, Matrix.neg_mul]

/-- Diagonal evaluation `freeEnergyMatrix E N d β (diagonal σ) = freeEnergyChamber E N d β σ`
for every (not necessarily ordered) strictly positive `σ : Fin d → ℝ`. -/
theorem freeEnergyMatrix_diagonal_eq (E : SpectralEnergy) (N : ℕ) {d : ℕ} (β : ℝ)
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    freeEnergyMatrix E N d β (Matrix.diagonal σ) = freeEnergyChamber E N d β σ := by
  let π := Tuple.sortDesc σ
  have hU : (π⁻¹).permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Matrix.permMatrix_mem_orthogonalGroup ℝ π⁻¹
  have hUt : ((π⁻¹).permMatrix ℝ)ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    transpose_mem_orthogonalGroup hU
  have hanti : Antitone (σ ∘ π) := Tuple.antitone_sortDesc σ
  have hnonneg : ∀ i, 0 ≤ (σ ∘ π) i := fun i ↦ (hpos (π i)).le
  calc
    freeEnergyMatrix E N d β (Matrix.diagonal σ)
        = freeEnergyMatrix E N d β
            ((π⁻¹).permMatrix ℝ * Matrix.diagonal (σ ∘ π) * ((π⁻¹).permMatrix ℝ)ᵀ) := by
          rw [orthogonal_perm_diagonal_eq]
    _ = freeEnergyMatrix E N d β (Matrix.diagonal (σ ∘ π)) :=
          freeEnergyMatrix_orthogonal_mul E N d β hU hUt (Matrix.diagonal (σ ∘ π))
    _ = freeEnergyChamber E N d β (singularValues (Matrix.diagonal (σ ∘ π))) :=
          freeEnergyMatrix_eq_freeEnergyChamber E N d β _
    _ = freeEnergyChamber E N d β (σ ∘ π) := by
          rw [singularValues_diagonal hanti hnonneg]
    _ = freeEnergyChamber E N d β σ := freeEnergyChamber_comp_perm β π σ

private lemma isUnit_det_diagonal_of_pos {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    IsUnit (Matrix.diagonal σ).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_pos (fun i _ ↦ hpos i)).ne'

/-- Diagonal Frobenius gradient: for any positive `σ : Fin d → ℝ`,
`frobeniusGrad (freeEnergyMatrix E N d β) (diagonal σ)` is diagonal with entries
`∂_{σ_i} F_β(σ)`. -/
theorem frobeniusGrad_freeEnergyMatrix_diagonal {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    frobeniusGrad (freeEnergyMatrix E N d β) (Matrix.diagonal σ) =
      Matrix.diagonal (fun i ↦ fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1)) := by
  have hX : IsUnit (Matrix.diagonal σ).det := isUnit_det_diagonal_of_pos hpos
  let G := frobeniusGrad (freeEnergyMatrix E N d β) (Matrix.diagonal σ)
  have hoff : ∀ i j : Fin d, i ≠ j → G i j = 0 := fun i j hij ↦ by
    let R : Matrix (Fin d) (Fin d) ℝ := TauCeti.orthogonalDiagonalReflection ℝ i
    have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      (TauCeti.orthogonalDiagonalReflection ℝ i).2
    have hRdiag : R * Matrix.diagonal σ * R = Matrix.diagonal σ := by
      ext a b
      simp only [R, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul_diagonal]
      by_cases hab : a = b
      · subst hab; by_cases ha : a = i <;> simp [ha]
      · simp [hab]
    have heq := frobeniusGrad_freeEnergyMatrix_orthogonal_mul hN β hg_diff hf_c1 hR hR hX
    rw [hRdiag] at heq
    have hent := congrFun (congrFun heq i) j
    have hentry : (R * G * R) i j = -G i j := by
      simp only [R, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Function.update_self, Function.update_of_ne hij.symm, Pi.one_apply,
        neg_mul, mul_one, one_mul]
    linarith
  have hdiag : ∀ i : Fin d, G i i = fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) := by
    intro i
    let diagLM : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := Matrix.diagonal
        map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
        map_smul' := fun c x ↦ by simp [Matrix.diagonal_smul] }
    let diagL : (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := diagLM.toContinuousLinearMap
    let e : Fin d → ℝ := Pi.single i 1
    let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ diagL (σ + t • e)
    have hline : HasDerivAt (fun t : ℝ ↦ σ + t • e) e 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const e
      simpa using h.const_add σ
    have hγ : HasDerivAt γ (Matrix.single i i (1 : ℝ)) 0 := by
      have hcomp := diagL.hasFDerivAt.comp_hasDerivAt 0 hline
      refine hcomp.congr_deriv ?_
      ext a b
      simp only [diagL, diagLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.diagonal_apply, Matrix.single_apply, e, Pi.single_apply]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · subst hai; simp
        · simp [hai, Ne.symm hai]
      · simp [hab, show ¬ (i = a ∧ i = b) from fun h ↦ hab (h.1.symm.trans h.2)]
    have hγ0 : γ 0 = Matrix.diagonal σ := by simp [γ, diagL, diagLM]
    have hF_diff := differentiableAt_freeEnergyMatrix_of_c1 hN β hg_diff hf_c1 hX
    have hLHS : HasDerivAt (fun t : ℝ ↦ freeEnergyMatrix E N d β (γ t)) (G i i) 0 := by
      have hF0 : HasFDerivAt (freeEnergyMatrix E N d β)
          (fderiv ℝ (freeEnergyMatrix E N d β) (Matrix.diagonal σ)) (γ 0) :=
        hγ0.symm ▸ hF_diff.hasFDerivAt
      have hc := hF0.comp_hasDerivAt 0 hγ
      simpa only [Function.comp_def, G, frobeniusGrad_apply] using hc
    have hC_diff : DifferentiableAt ℝ (freeEnergyChamber E N d β) σ := by
      have hf_at : ∀ k, DifferentiableAt ℝ E.f (σ k) := fun k ↦
        ((hf_c1.contDiffAt (isOpen_Ioi.mem_nhds (hpos k))).differentiableAt (by norm_num))
      exact (hasFDerivAt_freeEnergyChamber hN β hpos (hg_diff _) hf_at).differentiableAt
    have hRHS : HasDerivAt (fun t : ℝ ↦ freeEnergyChamber E N d β (σ + t • e))
        (fderiv ℝ (freeEnergyChamber E N d β) σ e) 0 := by
      have hC0 : HasFDerivAt (freeEnergyChamber E N d β)
          (fderiv ℝ (freeEnergyChamber E N d β) σ) (σ + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hC_diff.hasFDerivAt
      exact (hC0.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hev : (fun t : ℝ ↦ freeEnergyMatrix E N d β (γ t)) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ freeEnergyChamber E N d β (σ + t • e)) := by
      have hopen : IsOpen {t : ℝ | ∀ k : Fin d, 0 < (σ + t • e) k} := by
        rw [show {t : ℝ | ∀ k : Fin d, 0 < (σ + t • e) k} =
            ⋂ k : Fin d, {t : ℝ | 0 < σ k + t * e k} by ext t; simp]
        exact isOpen_iInter_of_finite fun k ↦
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hpos)] with t ht
      exact freeEnergyMatrix_diagonal_eq E N β ht
    exact hLHS.unique (hRHS.congr_of_eventuallyEq hev)
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact hdiag i
  · simp only [hij, ↓reduceIte]; exact hoff i j hij

/-- Diagonal reduction of `matrixFlowRHS`: for any positive `σ : Fin d → ℝ`,
`matrixFlowRHS E N d β (diagonal σ) = diagonal (chamberFlowVec E N d β σ)`. -/
theorem matrixFlowRHS_diagonal_eq {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    matrixFlowRHS E N d β (Matrix.diagonal σ) = Matrix.diagonal (chamberFlowVec E N d β σ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiag_mul :
      Matrix.diagonal σ * (Matrix.diagonal σ)ᵀ = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  have hdiag_mul' :
      (Matrix.diagonal σ)ᵀ * Matrix.diagonal σ = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  rw [matrixFlowRHS_def, frobeniusGrad_freeEnergyMatrix_diagonal hN β hg_diff hf_c1 hpos,
    hdiag_mul, hdiag_mul']
  have hterm : ∀ p ∈ Finset.range N,
      Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))
          (Matrix.diagonal (fun i ↦ σ i ^ 2)) *
        Matrix.diagonal (fun i ↦ fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1)) *
        Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Matrix.diagonal (fun i ↦ σ i ^ 2)) =
      Matrix.diagonal (fun i ↦ (σ i) ^ (2 - (2 : ℝ) / N) *
        fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1)) := by
    intro p hp
    have hplt : p < N := Finset.mem_range.mp hp
    rw [posSemidefRpow_diagonal_sq hpos, posSemidefRpow_diagonal_sq hpos,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have hsum_exp : 2 * (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) + 2 * ((p : ℝ) / (N : ℝ)) =
        2 - (2 : ℝ) / N := by
      have hle : p ≤ N - 1 := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub hN, Nat.cast_one]
      field_simp [hN0]; ring
    calc
      σ i ^ (2 * (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))) *
          fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) *
          σ i ^ (2 * ((p : ℝ) / (N : ℝ)))
          = (σ i ^ (2 * (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))) *
              σ i ^ (2 * ((p : ℝ) / (N : ℝ)))) *
            fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) := by ring
      _ = σ i ^ (2 - (2 : ℝ) / N) *
            fderiv ℝ (freeEnergyChamber E N d β) σ (Pi.single i 1) := by
          rw [← Real.rpow_add (hpos i), hsum_exp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
  ext i j
  rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
    nsmul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, chamberFlowVec_apply, chamberFlowRHS_apply]; ring
  · simp [hij]

/-- SVD reduction of `matrixFlowRHS`: for `U, V ∈ O_d` and positive `σ : Fin d → ℝ`,
`matrixFlowRHS E N d β (U * diagonal σ * Vᵀ) = U * diagonal (chamberFlowVec E N d β σ) * Vᵀ`. -/
theorem matrixFlowRHS_svd_eq {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    matrixFlowRHS E N d β (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (chamberFlowVec E N d β σ) * Vᵀ := by
  rw [matrixFlowRHS_orthogonal_mul hN β hg_diff hf_c1 hU (transpose_mem_orthogonalGroup hV)
    (isUnit_det_diagonal_of_pos hpos), matrixFlowRHS_diagonal_eq hN β hg_diff hf_c1 hpos]

end EquivarianceAndDiagonal

/-! ### 2. SVD Decoupling (`\dot U = \dot V = 0`, Section 1.3 lines 313–318) -/

section SVDDecoupling

private lemma hasDerivAt_matrix_entry {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (i j : Fin d) :
    HasDerivAt (fun τ ↦ M τ i j) (M' i j) t := by
  have h := (matrixEntryCLM d i j).hasFDerivAt.comp_hasDerivAt t hM
  rw [matrixEntryCLM_apply] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    (matrixEntryCLM_apply d i j (M τ)).symm)

private lemma matrix_eq_sum_single_basis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma hasDerivAt_of_matrix_entry {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hM : ∀ i j : Fin d, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t) :
    HasDerivAt M M' t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin d, ∑ j : Fin d, M τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin d, ∑ j : Fin d, M' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hM i j).smul_const _
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    matrix_eq_sum_single_basis (M τ))).congr_deriv (matrix_eq_sum_single_basis M').symm

private lemma orthogonal_deriv_skew {d : ℕ} {U : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {U' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hU_orth : ∀ τ, U τ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hU_deriv : HasDerivAt U U' t) :
    ((U t)ᵀ * U')ᵀ + (U t)ᵀ * U' = 0 := by
  ext i j
  have hconst : (fun τ ↦ ∑ k : Fin d, U τ k i * U τ k j) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    funext τ
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hU_orth τ)) i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
  have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin d, U τ k i * U τ k j)
      (∑ k : Fin d, (U' k i * U t k j + U t k i * U' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_entry hU_deriv k i).mul (hasDerivAt_matrix_entry hU_deriv k j)
  have hzero := (hasDerivAt_const t ((1 : Matrix (Fin d) (Fin d) ℝ) i j)).unique
    (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hconst.symm)))
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.zero_apply]
  calc
    (∑ k : Fin d, U t k j * U' k i) + ∑ k : Fin d, U t k i * U' k j
        = ∑ k : Fin d, (U' k i * U t k j + U t k i * U' k j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := hzero.symm

private lemma hasDerivAt_svd_product {d : ℕ}
    {U V : ℝ → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ → Fin d → ℝ}
    {U' V' : Matrix (Fin d) (Fin d) ℝ} {σ' : Fin d → ℝ} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ ↦ U τ * Matrix.diagonal (σ τ) * (V τ)ᵀ)
      (U' * Matrix.diagonal (σ t) * (V t)ᵀ + U t * Matrix.diagonal σ' * (V t)ᵀ +
        U t * Matrix.diagonal (σ t) * V'ᵀ) t := by
  have hσk : ∀ k : Fin d, HasDerivAt (fun τ ↦ σ τ k) (σ' k) t := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
      t hσ
  refine hasDerivAt_of_matrix_entry fun i j ↦ ?_
  have hfun : (fun τ ↦ (U τ * Matrix.diagonal (σ τ) * (V τ)ᵀ) i j) =
      fun τ ↦ ∑ k : Fin d, (U τ i k * σ τ k) * V τ j k := by
    funext τ
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin d, (U τ i k * σ τ k) * V τ j k)
      (∑ k : Fin d, ((U' i k * σ t k + U t i k * σ' k) * V t j k +
        (U t i k * σ t k) * V' j k)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_matrix_entry hU i k).mul (hσk k)).mul (hasDerivAt_matrix_entry hV j k)
  refine hsum.congr_deriv ?_
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.transpose_apply]
  ring

/-- Forward SVD evolution: with constant `U, V ∈ O_d`, if `σ` solves the chamber gradient flow
`σ' = chamberFlowVec E N d β (σ t)` at `t` with positive `σ t`, then
`t ↦ U * diagonal (σ t) * Vᵀ` solves the matrix DLN gradient flow at `t`. -/
theorem hasDerivAt_matrixFlowRHS_of_svd_const {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {σ : ℝ → Fin d → ℝ} {t : ℝ}
    (hpos : ∀ i, 0 < σ t i)
    (hflow : HasDerivAt σ (chamberFlowVec E N d β (σ t)) t) :
    HasDerivAt (fun τ ↦ U * Matrix.diagonal (σ τ) * Vᵀ)
      (matrixFlowRHS E N d β (U * Matrix.diagonal (σ t) * Vᵀ)) t := by
  have hprod := hasDerivAt_svd_product (hasDerivAt_const t U) (hasDerivAt_const t V) hflow
  rw [Matrix.zero_mul, Matrix.zero_mul, zero_add, Matrix.transpose_zero, Matrix.mul_zero,
    add_zero, ← matrixFlowRHS_svd_eq hN β hg_diff hf_c1 hU hV hpos] at hprod
  exact hprod

/-- SVD decoupling (Section 1.3, lines 313–318): if `U(τ), V(τ) ∈ O_d`, `σ(t)` has simple
strictly positive singular values, and `X(τ) = U(τ) diag(σ(τ)) V(τ)ᵀ` solves the matrix DLN
gradient flow at `t`, then `\dot U(t) = 0`, `\dot V(t) = 0`, `(U Vᵀ)'(t) = 0`, and
`\dot σ(t) = chamberFlowVec E N d β (σ t)`. -/
theorem svd_decoupling_of_hasDerivAt {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : ℝ → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ → Fin d → ℝ}
    {U' V' : Matrix (Fin d) (Fin d) ℝ} {σ' : Fin d → ℝ} {t : ℝ}
    (hU_orth : ∀ τ, U τ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV_orth : ∀ τ, V τ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpos : ∀ i, 0 < σ t i) (hdist : ∀ i j, i ≠ j → σ t i ≠ σ t j)
    (hU_deriv : HasDerivAt U U' t) (hV_deriv : HasDerivAt V V' t) (hσ_deriv : HasDerivAt σ σ' t)
    (hflow : HasDerivAt (fun τ ↦ U τ * Matrix.diagonal (σ τ) * (V τ)ᵀ)
      (matrixFlowRHS E N d β (U t * Matrix.diagonal (σ t) * (V t)ᵀ)) t) :
    U' = 0 ∧ V' = 0 ∧ U' * (V t)ᵀ + U t * V'ᵀ = 0 ∧
      σ' = chamberFlowVec E N d β (σ t) := by
  have hprod := hasDerivAt_svd_product hU_deriv hV_deriv hσ_deriv
  have heq_deriv := hprod.unique hflow
  rw [matrixFlowRHS_svd_eq hN β hg_diff hf_c1 (hU_orth t) (hV_orth t) hpos] at heq_deriv
  have hUt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hU_orth t)
  have hUto := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hU_orth t)
  have hVt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hV_orth t)
  have hVto := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hV_orth t)
  let A : Matrix (Fin d) (Fin d) ℝ := (U t)ᵀ * U'
  let B : Matrix (Fin d) (Fin d) ℝ := (V t)ᵀ * V'
  have hA_skew : Aᵀ + A = 0 := orthogonal_deriv_skew hU_orth hU_deriv
  have hB_skew : Bᵀ + B = 0 := orthogonal_deriv_skew hV_orth hV_deriv
  have hA_entry : ∀ i j, A j i = -A i j := fun i j ↦ by
    have h := congrFun (congrFun hA_skew i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have hB_entry : ∀ i j, B j i = -B i j := fun i j ↦ by
    have h := congrFun (congrFun hB_skew i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have hA_diag : ∀ i, A i i = 0 := fun i ↦ by linarith [hA_entry i i]
  have hB_diag : ∀ i, B i i = 0 := fun i ↦ by linarith [hB_entry i i]
  have hBt_eq : V'ᵀ * V t = Bᵀ := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hconj : A * Matrix.diagonal (σ t) + Matrix.diagonal σ' +
      Matrix.diagonal (σ t) * Bᵀ = Matrix.diagonal (chamberFlowVec E N d β (σ t)) := by
    have hmul := congrArg (fun M ↦ (U t)ᵀ * M * V t) heq_deriv
    have h1 : (U t)ᵀ * (U' * Matrix.diagonal (σ t) * (V t)ᵀ) * V t =
        A * Matrix.diagonal (σ t) := by
      calc (U t)ᵀ * (U' * Matrix.diagonal (σ t) * (V t)ᵀ) * V t
          = ((U t)ᵀ * U') * Matrix.diagonal (σ t) * ((V t)ᵀ * V t) := by
            simp only [Matrix.mul_assoc]
        _ = A * Matrix.diagonal (σ t) := by rw [hVt, Matrix.mul_one]
    have h2 : (U t)ᵀ * (U t * Matrix.diagonal σ' * (V t)ᵀ) * V t = Matrix.diagonal σ' := by
      calc (U t)ᵀ * (U t * Matrix.diagonal σ' * (V t)ᵀ) * V t
          = ((U t)ᵀ * U t) * Matrix.diagonal σ' * ((V t)ᵀ * V t) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ' := by rw [hUt, hVt, Matrix.one_mul, Matrix.mul_one]
    have h3 : (U t)ᵀ * (U t * Matrix.diagonal (σ t) * V'ᵀ) * V t =
        Matrix.diagonal (σ t) * Bᵀ := by
      calc (U t)ᵀ * (U t * Matrix.diagonal (σ t) * V'ᵀ) * V t
          = ((U t)ᵀ * U t) * Matrix.diagonal (σ t) * (V'ᵀ * V t) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (σ t) * Bᵀ := by rw [hUt, Matrix.one_mul, hBt_eq]
    have h4 : (U t)ᵀ * (U t * Matrix.diagonal (chamberFlowVec E N d β (σ t)) * (V t)ᵀ) * V t =
        Matrix.diagonal (chamberFlowVec E N d β (σ t)) := by
      calc (U t)ᵀ * (U t * Matrix.diagonal (chamberFlowVec E N d β (σ t)) * (V t)ᵀ) * V t
          = ((U t)ᵀ * U t) * Matrix.diagonal (chamberFlowVec E N d β (σ t)) *
              ((V t)ᵀ * V t) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (chamberFlowVec E N d β (σ t)) := by
            rw [hUt, hVt, Matrix.one_mul, Matrix.mul_one]
    calc
      A * Matrix.diagonal (σ t) + Matrix.diagonal σ' + Matrix.diagonal (σ t) * Bᵀ
          = (U t)ᵀ * (U' * Matrix.diagonal (σ t) * (V t)ᵀ + U t * Matrix.diagonal σ' * (V t)ᵀ +
              U t * Matrix.diagonal (σ t) * V'ᵀ) * V t := by
            simp only [Matrix.mul_add, Matrix.add_mul, h1, h2, h3]
      _ = (U t)ᵀ * (U t * Matrix.diagonal (chamberFlowVec E N d β (σ t)) * (V t)ᵀ) * V t := hmul
      _ = Matrix.diagonal (chamberFlowVec E N d β (σ t)) := h4
  have hA_zero : A = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hA_diag i
    · have h1 := congrFun (congrFun hconj i) j
      have h2 := congrFun (congrFun hconj j) i
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply, hij, Ne.symm hij, ↓reduceIte, Matrix.transpose_apply,
        add_zero] at h1 h2
      rw [hB_entry i j] at h1
      rw [hA_entry i j] at h2
      have hlin : (σ t j ^ 2 - σ t i ^ 2) * A i j = 0 := by
        linear_combination σ t j * h1 + σ t i * h2
      have hdiff : σ t j ^ 2 - σ t i ^ 2 ≠ 0 := by
        rw [show σ t j ^ 2 - σ t i ^ 2 = (σ t j - σ t i) * (σ t j + σ t i) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr (hdist i j hij).symm)
          (add_pos (hpos j) (hpos i)).ne'
      exact (mul_eq_zero.mp hlin).resolve_left hdiff
  have hB_zero : B = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hB_diag i
    · have h1 := congrFun (congrFun hconj i) j
      simp only [Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, hij, ↓reduceIte, Matrix.transpose_apply, hA_zero,
        zero_mul, zero_add, hB_entry i j] at h1
      have hne : -(σ t i) ≠ 0 := neg_ne_zero.mpr (hpos i).ne'
      have hmul0 : -(σ t i) * B i j = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hU'_zero : U' = 0 := by
    calc U' = (U t * (U t)ᵀ) * U' := by rw [hUto, Matrix.one_mul]
      _ = U t * A := by simp only [Matrix.mul_assoc, A]
      _ = 0 := by rw [hA_zero, Matrix.mul_zero]
  have hV'_zero : V' = 0 := by
    calc V' = (V t * (V t)ᵀ) * V' := by rw [hVto, Matrix.one_mul]
      _ = V t * B := by simp only [Matrix.mul_assoc, B]
      _ = 0 := by rw [hB_zero, Matrix.mul_zero]
  refine ⟨hU'_zero, hV'_zero, by simp [hU'_zero, hV'_zero], ?_⟩
  ext i
  have h := congrFun (congrFun hconj i) i
  simpa [hA_zero, hB_zero] using h

end SVDDecoupling

/-! ### 3. Matrix Equilibrium Orbit (Corollary 1.5, `\label{cor:matrix-orbit}`) -/

section MatrixOrbit

/-- Matrix equilibrium orbit `𝒪_⋆ = {s • Q : Q ∈ O_d}` (`\label{eq:orbit-def}`). -/
def matrixEquilibriumOrbit (d : ℕ) (s : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {X | ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, X = s • Q}

@[simp]
theorem mem_matrixEquilibriumOrbit_iff {d : ℕ} {s : ℝ} {X : Matrix (Fin d) (Fin d) ℝ} :
    X ∈ matrixEquilibriumOrbit d s ↔ ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, X = s • Q := by rfl

/-- For `s ≥ 0`, `singularValues X = vecDiag d s` if and only if
`X ∈ matrixEquilibriumOrbit d s`. -/
theorem singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {X : Matrix (Fin d) (Fin d) ℝ} :
    singularValues X = vecDiag d s ↔ X ∈ matrixEquilibriumOrbit d s := by
  constructor
  · intro hσ
    let D := Matrix.canonicalFullSVD X
    have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
    have hSigma : D.sigmaMatrix = s • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte, ↓reduceIte, mul_one]
        exact (singularValues_eq_of_isFullSVD hD i).trans (by rw [hσ, vecDiag_apply])
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    have hQ : D.U * D.Vᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      Submonoid.mul_mem _ hD.1 (transpose_mem_orthogonalGroup hD.2.1)
    refine mem_matrixEquilibriumOrbit_iff.mpr ⟨D.U * D.Vᵀ, hQ, ?_⟩
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
  · intro hX
    rcases mem_matrixEquilibriumOrbit_iff.mp hX with ⟨Q, hQ, rfl⟩
    have hdiag : s • Q = (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (vecDiag d s) * Q := by
      rw [Matrix.one_mul]
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, vecDiag_apply]
    rw [hdiag, singularValues_orthogonal_mul (Submonoid.one_mem _) hQ,
      vecDiag_def, singularValues_diagonal antitone_const (fun _ ↦ hs)]

private lemma matrixEquilibriumOrbit_subset_invertibleMatricesOpen {d : ℕ} {s : ℝ} (hs : 0 < s) :
    matrixEquilibriumOrbit d s ⊆ (invertibleMatricesOpen d : Set _) := by
  intro X hX
  rcases mem_matrixEquilibriumOrbit_iff.mp hX with ⟨Q, hQ, rfl⟩
  rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_smul, Fintype.card_fin]
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs.ne'))
    (orthogonalGroup_det_isUnit hQ)

/-- Corollary 1.5 (`\label{cor:matrix-orbit}`): under the sharp hypotheses of Theorem 1.2
(`2 ≤ N`, `2 ≤ d`, `0 < β`, convex `C¹` `g`, `C¹` `f`, positive witness, and either
`(N, d) ≠ (2, 2)` or strict convexity of `f` with `g' > 0`), the equilibrium and global minimizer
set of `freeEnergyMatrix E N d β` on `invertibleMatricesOpen d` equals
`matrixEquilibriumOrbit d (balanceSigma E N d β)`. -/
theorem equilibrium_and_minimizer_freeEnergyMatrix {E : SpectralEnergy} {N d : ℕ}
    (hN : 2 ≤ N) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hg_cont : Continuous (deriv E.g))
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁)
    (hstrict : (N, d) ≠ (2, 2) ∨
      (StrictConvexOn ℝ (Set.Ioi 0) E.f ∧ ∀ x : ℝ, 0 < deriv E.g x)) :
    let σStar := balanceSigma E N d β
    matrixEquilibriumOrbit d σStar ⊆ (invertibleMatricesOpen d : Set _) ∧
      (∀ X ∈ (invertibleMatricesOpen d : Set _),
        matrixFlowRHS E N d β X = 0 ↔ X ∈ matrixEquilibriumOrbit d σStar) ∧
      (∀ X ∈ matrixEquilibriumOrbit d σStar,
        IsMinOn (freeEnergyMatrix E N d β) (invertibleMatricesOpen d : Set _) X) ∧
      {X ∈ (invertibleMatricesOpen d : Set _) |
          IsMinOn (freeEnergyMatrix E N d β) (invertibleMatricesOpen d : Set _) X} =
        matrixEquilibriumOrbit d σStar := by
  dsimp only
  set σStar := balanceSigma E N d β
  have hthm := equilibrium_and_minimizer_freeEnergyChamber hN hd hβ hg_conv hg_diff hg_cont
    hf_diff hf_cont hpos_witness hstrict
  rcases hthm with ⟨hvec_mem, hchar, hmin_vec, hmin_set⟩
  have hσStar_pos : 0 < σStar := by
    simpa [σStar] using (mem_svChamber_iff.mp hvec_mem).2 ⟨0, by omega⟩
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) :=
    contDiffOn_one_of_differentiableOn_deriv hf_diff hf_cont
  have horb_sub : matrixEquilibriumOrbit d σStar ⊆ (invertibleMatricesOpen d : Set _) :=
    matrixEquilibriumOrbit_subset_invertibleMatricesOpen hσStar_pos
  have hequil : ∀ X ∈ (invertibleMatricesOpen d : Set _),
      matrixFlowRHS E N d β X = 0 ↔ X ∈ matrixEquilibriumOrbit d σStar := by
    intro X hX
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    let Xgl := Matrix.nonsingInvUnit X hX'
    let D := Matrix.canonicalFullSVD X
    have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
    have hσ_mem : singularValues X ∈ svChamber d := singularValues_mem_svChamber Xgl
    have hσ_pos : ∀ i, 0 < singularValues X i := (mem_svChamber_iff.mp hσ_mem).2
    have hX_svd : X = D.U * Matrix.diagonal (singularValues X) * D.Vᵀ := by
      have hSig : D.sigmaMatrix = Matrix.diagonal (singularValues X) := by
        ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
        · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
      conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSig]
    have hflow_eq : matrixFlowRHS E N d β X =
        D.U * Matrix.diagonal (chamberFlowVec E N d β (singularValues X)) * D.Vᵀ := by
      conv_lhs => rw [hX_svd]
      exact matrixFlowRHS_svd_eq (by omega) β hg_diff hf_c1 hD.1 hD.2.1 hσ_pos
    have hUt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
    have hVt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
    rw [← singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hσStar_pos.le,
      ← hchar (singularValues X) hσ_mem]
    constructor
    · intro h0 i
      have hdiag0 : Matrix.diagonal (chamberFlowVec E N d β (singularValues X)) = 0 := by
        calc
          Matrix.diagonal (chamberFlowVec E N d β (singularValues X))
              = (D.Uᵀ * D.U) * Matrix.diagonal (chamberFlowVec E N d β (singularValues X)) *
                  (D.Vᵀ * D.V) := by
                rw [hUt, hVt, Matrix.one_mul, Matrix.mul_one]
          _ = D.Uᵀ * (D.U * Matrix.diagonal (chamberFlowVec E N d β (singularValues X)) * D.Vᵀ) *
                D.V := by simp only [Matrix.mul_assoc]
          _ = D.Uᵀ * matrixFlowRHS E N d β X * D.V := by rw [← hflow_eq]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hent := congrFun (congrFun hdiag0 i) i
      simpa only [Matrix.diagonal_apply, ↓reduceIte, chamberFlowVec_apply,
        Matrix.zero_apply] using hent
    · intro h0
      have hdiag0 : Matrix.diagonal (chamberFlowVec E N d β (singularValues X)) = 0 := by
        ext i j; rw [Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs with hij
        · subst hij; exact (chamberFlowVec_apply E N d β (singularValues X) i).trans (h0 i)
        · rfl
      rw [hflow_eq, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hmin : ∀ X ∈ matrixEquilibriumOrbit d σStar,
      IsMinOn (freeEnergyMatrix E N d β) (invertibleMatricesOpen d : Set _) X := by
    intro X hX Y hY
    have hσX := (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hσStar_pos.le).mpr hX
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    change freeEnergyMatrix E N d β X ≤ freeEnergyMatrix E N d β Y
    rw [freeEnergyMatrix_eq_freeEnergyChamber, freeEnergyMatrix_eq_freeEnergyChamber, hσX]
    exact hmin_vec hσY
  refine ⟨horb_sub, hequil, hmin, ?_⟩
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hX, hX_min⟩
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    have hσ_mem : singularValues X ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit X hX')
    have hσ_min : IsMinOn (freeEnergyChamber E N d β) (svChamber d) (singularValues X) := by
      intro τ hτ
      have hτ_pos : ∀ i, 0 < τ i := (mem_svChamber_iff.mp hτ).2
      have hτ_anti : Antitone τ := (mem_svChamber_iff.mp hτ).1
      have hdiag_mem : Matrix.diagonal τ ∈ (invertibleMatricesOpen d : Set _) :=
        mem_invertibleMatricesOpen_iff.mpr (isUnit_det_diagonal_of_pos hτ_pos)
      have hle := hX_min hdiag_mem
      change freeEnergyMatrix E N d β X ≤ freeEnergyMatrix E N d β (Matrix.diagonal τ) at hle
      rwa [freeEnergyMatrix_eq_freeEnergyChamber, freeEnergyMatrix_eq_freeEnergyChamber,
        singularValues_diagonal hτ_anti (fun i ↦ (hτ_pos i).le)] at hle
    have hσ_in : singularValues X ∈
        {σ ∈ svChamber d | IsMinOn (freeEnergyChamber E N d β) (svChamber d) σ} :=
      ⟨hσ_mem, hσ_min⟩
    rw [hmin_set, Set.mem_singleton_iff] at hσ_in
    exact (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hσStar_pos.le).mp hσ_in
  · intro hX
    exact ⟨horb_sub hX, hmin X hX⟩

/-- Riemannian gradient characterization on `InvertibleMatricesManifold N d hN`: under Corollary 1.5
hypotheses, `grad_{g^N} F_β(X) = 0 ↔ X ∈ matrixEquilibriumOrbit d (balanceSigma E N d β)`. -/
theorem mgradient_freeEnergyMatrix_eq_zero_iff {E : SpectralEnergy} {N d : ℕ}
    (hN : 2 ≤ N) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hg_cont : Continuous (deriv E.g))
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁)
    (hstrict : (N, d) ≠ (2, 2) ∨
      (StrictConvexOn ℝ (Set.Ioi 0) E.f ∧ ∀ x : ℝ, 0 < deriv E.g x))
    (X : InvertibleMatricesManifold N d (by omega : 1 ≤ N)) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (freeEnergyMatrix E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X = 0 ↔
      X.ofWithMetric.1 ∈ matrixEquilibriumOrbit d (balanceSigma E N d β) := by
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) :=
    contDiffOn_one_of_differentiableOn_deriv hf_diff hf_cont
  have hF_diff : DifferentiableAt ℝ (freeEnergyMatrix E N d β) X.ofWithMetric.1 :=
    differentiableAt_freeEnergyMatrix_of_c1 (by omega) β hg_diff hf_c1
      (mem_invertibleMatricesOpen_iff.mp X.ofWithMetric.2)
  have hcast := neg_mgradient_freeEnergyMatrix_eq (by omega) β X hF_diff
  have hequil := (equilibrium_and_minimizer_freeEnergyMatrix hN hd hβ hg_conv hg_diff hg_cont
    hf_diff hf_cont hpos_witness hstrict).2.1 X.ofWithMetric.1 X.ofWithMetric.2
  rw [← hequil, ← hcast, map_neg, neg_eq_zero,
    (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X).map_eq_zero_iff]

/-- Matrix sharpness counterexample for `(N, d, p) = (2, 2, 1)` in Corollary 1.5:
`X_anis = diagonal ![3 / (8 * β), 1 / (8 * β)]` lies in `invertibleMatricesOpen 2`, lies outside
`matrixEquilibriumOrbit 2 (schattenEquilibriumSigma 2 2 1 β)`, satisfies
`matrixFlowRHS (schattenEnergy 1 le_rfl) 2 2 β X_anis = 0`, and globally minimizes
`freeEnergyMatrix (schattenEnergy 1 le_rfl) 2 2 β` on `invertibleMatricesOpen 2`. -/
theorem anisotropic_equilibrium_and_minimizer_matrix_schatten_one_two_two
    {β : ℝ} (hβ : 0 < β) :
    let E := schattenEnergy 1 le_rfl
    let X_anis : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / (8 * β), 1 / (8 * β)]
    X_anis ∈ (invertibleMatricesOpen 2 : Set _) ∧
      X_anis ∉ matrixEquilibriumOrbit 2 (schattenEquilibriumSigma 2 2 1 β) ∧
      matrixFlowRHS E 2 2 β X_anis = 0 ∧
      IsMinOn (freeEnergyMatrix E 2 2 β) (invertibleMatricesOpen 2 : Set _) X_anis := by
  dsimp only
  set E := schattenEnergy 1 le_rfl
  let σ_anis : Fin 2 → ℝ := ![3 / (8 * β), 1 / (8 * β)]
  let X_anis : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal σ_anis
  have hcham := anisotropic_equilibrium_and_minimizer_schatten_one_two_two hβ
  rcases hcham with ⟨hopen_mem, hne, hfoc, hmin⟩
  have hmem_sv : σ_anis ∈ svChamber 2 := svChamberOpen_subset_svChamber 2 hopen_mem
  have hanti : Antitone σ_anis := (mem_svChamber_iff.mp hmem_sv).1
  have hpos : ∀ i, 0 < σ_anis i := (mem_svChamber_iff.mp hmem_sv).2
  have hX_mem : X_anis ∈ (invertibleMatricesOpen 2 : Set _) :=
    mem_invertibleMatricesOpen_iff.mpr (isUnit_det_diagonal_of_pos hpos)
  have hσ_eq : singularValues X_anis = σ_anis :=
    singularValues_diagonal hanti (fun i ↦ (hpos i).le)
  have hnot_orb : X_anis ∉ matrixEquilibriumOrbit 2 (schattenEquilibriumSigma 2 2 1 β) := by
    intro horb
    have hσ_star_pos : 0 ≤ schattenEquilibriumSigma 2 2 1 β :=
      (schattenEquilibriumSigma_pos (by decide) (by decide) 1 hβ).le
    have hdiag_eq := (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit
      hσ_star_pos).mpr horb
    rw [hσ_eq] at hdiag_eq
    have h01 : σ_anis 0 = σ_anis 1 := by
      rw [hdiag_eq, vecDiag_apply, vecDiag_apply]
    exact hne h01
  have hf_eq : E.f = id := by ext x; simp [E, schattenEnergy_f]
  have hg_diff : Differentiable ℝ E.g := by rw [schattenEnergy_g]; exact differentiable_id
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := by
    rw [hf_eq]; exact contDiff_id.contDiffOn
  have hflow0 : matrixFlowRHS E 2 2 β X_anis = 0 := by
    rw [matrixFlowRHS_diagonal_eq (by decide) β hg_diff hf_c1 hpos]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · subst hij; exact (chamberFlowVec_apply E 2 2 β σ_anis i).trans (hfoc i)
    · rfl
  have hmin_mat : IsMinOn (freeEnergyMatrix E 2 2 β) (invertibleMatricesOpen 2 : Set _) X_anis := by
    intro Y hY
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber 2 :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    change freeEnergyMatrix E 2 2 β X_anis ≤ freeEnergyMatrix E 2 2 β Y
    rw [freeEnergyMatrix_eq_freeEnergyChamber, freeEnergyMatrix_eq_freeEnergyChamber, hσ_eq]
    exact hmin hσY
  exact ⟨hX_mem, hnot_orb, hflow0, hmin_mat⟩

end MatrixOrbit

end Papers.arxiv_2512_06137
