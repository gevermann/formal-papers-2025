module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Papers.arxiv_2504_09600.ConformalRigidity.InteriorRegularity
import TauCeti.Analysis.Calculus.Conformal.Liouville
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.ConformalLinearMap
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Piola Identity, Determinant Stress Calculus, and Conformal Uniqueness

This module establishes the divergence-free Piola cofactor identity, the Fréchet derivative of the
determinant in the Frobenius inner product together with the Piola stress shift under determinant
perturbations, and global conformal uniqueness for mixed boundary-value problems in dimension
$N \ge 2$.

## Main declarations

- `Papers.«arxiv-2504.09600».matrixDiv_cofactorMatrix_deformationGradOn_eq_zero`: classical Piola
identity
  $\mathrm{div}\,\mathrm{Cof}(\nabla y) = 0$ on $\mathrm{int}\,\Omega$ for
  $y \in C^2(\mathrm{int}\,\Omega, \mathbb{R}^N)$.
- `Papers.«arxiv-2504.09600».hasFDerivAt_det_frobInner_cofactorMatrix`: Fréchet derivative of $\det$
on
  $\mathbb{R}^{N \times N}$ equipped with the Frobenius inner product, represented by
  $\mathrm{Cof}(F)$.
- `Papers.«arxiv-2504.09600».piolaStress_sub_smul_det`: Piola stress shift formula
  $S_{W - c \det}(F) = S_W(F) - c\,\mathrm{Cof}(F)$ for functions differentiable at $F$.
- `Papers.«arxiv-2504.09600».eq_smul_id_of_conformal_on_region`: conformal boundary-extension and
global
  uniqueness $y(x) = c x$ on $\Omega$ for $N \ge 2$ when $y$ is orientation-preserving conformal
  on $\mathrm{int}\,\Omega$ and agrees to first order with $c x$ on $\mathcal{D}$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 5 (`\label{s5}`), `\label{bcsp}`, `\label{l9}`:
  `Papers.«arxiv-2504.09600».matrixDiv_cofactorMatrix_deformationGradOn_eq_zero`,
  `Papers.«arxiv-2504.09600».hasFDerivAt_det_frobInner_cofactorMatrix`,
  `Papers.«arxiv-2504.09600».piolaStress_sub_smul_det`,
  `Papers.«arxiv-2504.09600».eq_smul_id_of_conformal_on_region`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped Matrix Matrix.Norms.Frobenius ContDiff ENNReal RealInnerProductSpace Gradient

/-! ### Classical Piola Identity on $\mathrm{int}\,\Omega$ -/

private lemma deformationMatrix_entry_eq_fderiv {N : ℕ}
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    Matrix.deformationMatrix y w i j =
      (fderiv ℝ y w (EuclideanSpace.single j 1)).ofLp i := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp i)
    (Matrix.deformationMatrix_mulVec y w (EuclideanSpace.single j 1))
  change (Matrix.deformationMatrix y w *ᵥ Pi.single j (1 : ℝ)) i = _ at h
  simpa using h

/-- Classical Piola identity on $\mathrm{int}\,\Omega$: for every deformation
$y \in C^2(\mathrm{int}\,\Omega, \mathbb{R}^N)$, the row-wise divergence of the cofactor matrix
$\mathrm{Cof}(\nabla y)$ vanishes identically on $\mathrm{int}\,\Omega$. -/
theorem matrixDiv_cofactorMatrix_deformationGradOn_eq_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hy : ContDiffOn ℝ 2 y (interior Ω)) :
    ∀ x ∈ interior Ω,
      matrixDiv (fun w ↦ cofactorMatrix (deformationGradOn Ω y w)) x = 0 := by
  intro x hx
  let A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun w ↦ (Matrix.deformationMatrix y w)ᵀ
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun j ↦ EuclideanSpace.single j 1
  let proj : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun l ↦ EuclideanSpace.proj l
  have hA_eq : ∀ w k l, A w k l = proj l (fderiv ℝ y w (e k)) := fun w k l ↦ by
    change Matrix.deformationMatrix y w l k = _
    rw [deformationMatrix_entry_eq_fderiv]
    rfl
  have hyx : ContDiffAt ℝ 2 y x := hy.contDiffAt (isOpen_interior.mem_nhds hx)
  have hA_fderiv : ∀ k l, HasFDerivAt (fun w ↦ A w k l)
      ((proj l).comp ((fderiv ℝ (fderiv ℝ y) x).flip (e k))) x := by
    intro k l
    simp_rw [hA_eq _ k l]
    exact (proj l).hasFDerivAt.comp x (hyx.hasFDerivAt_fderiv_apply le_rfl (e k))
  have hA_diff : ∀ k l, DifferentiableAt ℝ (fun w ↦ A w k l) x :=
    fun k l ↦ (hA_fderiv k l).differentiableAt
  have hsymm := hyx.isSymmSndFDerivAt (n := 2) (by simp)
  have hcomm : ∀ j k l, fderiv ℝ (fun w ↦ A w k l) x (e j) =
      fderiv ℝ (fun w ↦ A w j l) x (e k) := by
    intro j k l
    rw [(hA_fderiv k l).fderiv, (hA_fderiv j l).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [hsymm (e j) (e k)]
  ext i
  rw [matrixDiv_apply, PiLp.zero_apply]
  have hsum := Matrix.sum_fderiv_adjugate_eq_zero_of_comm A e x hA_diff hcomm i
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun w ↦ cofactorMatrix (deformationGradOn Ω y w) i j) =ᶠ[𝓝 x]
      (fun w ↦ (A w).adjugate i j) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with w hw
    rw [deformationGradOn_eq_deformationMatrix_of_mem_interior hw, cofactorMatrix_def,
      ← Matrix.adjugate_transpose]
  rw [hev.fderiv_eq]

/-! ### Determinant Derivative under the Frobenius Inner Product and Piola Stress Shift -/

private noncomputable def frobInnerCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun H ↦ Matrix.frobInner A H
       map_add' := fun H₁ H₂ ↦ Matrix.frobInner_add_right A H₁ H₂
       map_smul' := fun r H ↦ by simp } : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ)

private lemma hasFDerivAt_det_frobInnerCLM {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt Matrix.det (frobInnerCLM (cofactorMatrix F)) F := by
  let M := (Matrix.detRowAlternating : (Fin N → ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ).toMultilinearMap
  have hM_cont : Continuous M := by
    change Continuous (fun A : Fin N → Fin N → ℝ ↦ (Matrix.of A).det)
    simp only [Matrix.det_apply, Matrix.of_apply]
    fun_prop
  let CM := ContinuousMultilinearMap.mk M hM_cont
  let rowsCLM : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → Fin N → ℝ) :=
    { toFun := fun A i j ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id }
  have hcomp : HasFDerivAt (fun A : Matrix (Fin N) (Fin N) ℝ ↦ CM (rowsCLM A))
      ((CM.linearDeriv (fun i ↦ F i)).comp rowsCLM) F :=
    (CM.hasFDerivAt (fun i ↦ F i)).comp F rowsCLM.hasFDerivAt
  have hfun : (fun A : Matrix (Fin N) (Fin N) ℝ ↦ CM (rowsCLM A)) = Matrix.det := rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext H
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i : Fin N, (F.updateRow i (H i)).det) = Matrix.frobInner (cofactorMatrix F) H
  rw [Matrix.sum_det_updateRow_eq_trace_adjugate_mul, Matrix.frobInner_eq_sum, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, cofactorMatrix_apply]
  exact Finset.sum_comm

private lemma isLittleO_det_frobInner {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    (fun A : Matrix (Fin N) (Fin N) ℝ ↦
      A.det - F.det - Matrix.frobInner (cofactorMatrix F) (A - F)) =o[𝓝 F]
      fun A ↦ A - F :=
  hasFDerivAt_iff_isLittleO.mp (hasFDerivAt_det_frobInnerCLM F)

section FrobeniusToDual

/-- Finite real square matrices are complete for the Frobenius uniformity. -/
local instance instFrobeniusCompleteSpaceMatrixFinReal {N : ℕ} :
    @CompleteSpace (Matrix (Fin N) (Fin N) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin N → Fin N → ℝ))

/-- Local module structure induced by the Frobenius inner product on $\mathbb{R}^{N \times N}$. -/
noncomputable local instance (priority := 2000) instFrobeniusModuleMatrixFinReal {N : ℕ} :
    Module ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule

/-- Local normed-space structure induced by the Frobenius inner product on
$\mathbb{R}^{N \times N}$. -/
noncomputable local instance (priority := 2000) instFrobeniusNormedSpaceMatrixFinReal {N : ℕ} :
    NormedSpace ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  Matrix.frobeniusInnerProductSpace.toNormedSpace

/-- Under the Frobenius inner product on $\mathbb{R}^{N \times N}$, the Fréchet derivative of the
determinant at any matrix $F$ is represented by the cofactor matrix $\mathrm{Cof}(F)$. -/
theorem hasFDerivAt_det_frobInner_cofactorMatrix {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt Matrix.det
      (InnerProductSpace.toDual ℝ (Matrix (Fin N) (Fin N) ℝ) (cofactorMatrix F)) F := by
  have heq : ∀ H : Matrix (Fin N) (Fin N) ℝ,
      Matrix.frobInner (cofactorMatrix F) H =
        (InnerProductSpace.toDual ℝ (Matrix (Fin N) (Fin N) ℝ) (cofactorMatrix F)) H := by
    intro H
    rw [InnerProductSpace.toDual_apply_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Matrix.frobInner_eq_sum (cofactorMatrix F) H
  have h1 := Asymptotics.isLittleO_iff.mp (isLittleO_det_frobInner F)
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  filter_upwards [h1 hε] with A hA
  rw [← heq (A - F)]
  exact hA

end FrobeniusToDual

/-- Subtracting a scalar multiple $c \det F$ from a function $W : \mathbb{R}^{N \times N} \to
\mathbb{R}$ differentiable at $F$ shifts its Piola stress by $-c\,\mathrm{Cof}(F)$. -/
theorem piolaStress_sub_smul_det {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F : Matrix (Fin N) (Fin N) ℝ} (c : ℝ) (hW : DifferentiableAt ℝ W F) :
    piolaStress (fun A ↦ W A - c * A.det) F = piolaStress W F - c • cofactorMatrix F := by
  have hdet := (hasFDerivAt_det_frobInnerCLM F).const_mul c
  have hsub : HasFDerivAt (fun A ↦ W A - c * A.det)
      (fderiv ℝ W F - c • frobInnerCLM (cofactorMatrix F)) F :=
    hW.hasFDerivAt.sub hdet
  ext i j
  rw [piolaStress_apply, hsub.fderiv, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply,
    piolaStress_apply, smul_eq_mul]
  change fderiv ℝ W F (Matrix.single i j 1) -
      c * Matrix.frobInner (cofactorMatrix F) (Matrix.single i j 1) = _
  rw [Matrix.frobInner_eq_sum]
  simp [Matrix.single, ite_and]

/-! ### Planar Conformal Boundary Extension and Identity Theorem ($N = 2$) -/

private lemma orthPos_two_entries {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R ∈ orthPos 2) :
    R 1 1 = R 0 0 ∧ R 0 1 = -R 1 0 := by
  obtain ⟨horth, hdet⟩ := mem_orthPos_iff.mp hR
  have h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  rw [Matrix.det_fin_two] at hdet
  constructor <;> nlinarith [sq_nonneg (R 1 1 - R 0 0), sq_nonneg (R 0 1 + R 1 0)]

private lemma cauchyRiemann_of_mem_conformalSet_sub_smul_one
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hconf : Matrix.toEuclideanLin.symm L.toLinearMap + c • 1 ∈ conformalSet 2) :
    let e := Complex.orthonormalBasisOneI.repr
    (e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)) Complex.I =
      Complex.I • (e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)) 1 := by
  intro e
  obtain ⟨δ, _, R, hR, hM⟩ := mem_conformalSet_iff.mp hconf
  obtain ⟨h11, h01⟩ := orthPos_two_entries hR
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.toEuclideanLin.symm L.toLinearMap
  have hM_eq : M = δ • R - c • 1 := eq_sub_of_add_eq hM
  have hM11 : M 1 1 = M 0 0 := by
    rw [hM_eq]
    simp [h11]
  have hM01 : M 0 1 = -M 1 0 := by
    rw [hM_eq]
    simp [h01]
  have hL_apply : ∀ v : EuclideanSpace ℝ (Fin 2), L v = M.toEuclideanLin v := fun v ↦
    (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap) v).symm
  have he1 : e 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [e, Complex.orthonormalBasisOneI_repr_apply]
  have heI : e Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [e, Complex.orthonormalBasisOneI_repr_apply]
  change e.symm (L (e Complex.I)) = Complex.I • e.symm (L (e 1))
  rw [he1, heI, hL_apply, hL_apply]
  have hcol0 : M.toEuclideanLin (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![M 0 0, M 1 0] := by
    ext i
    change (M *ᵥ Pi.single 0 (1 : ℝ)) i = _
    fin_cases i <;> simp
  have hcol1 : M.toEuclideanLin (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 ![M 0 1, M 1 1] := by
    ext i
    change (M *ᵥ Pi.single 1 (1 : ℝ)) i = _
    fin_cases i <;> simp
  rw [hcol0, hcol1, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hM11, hM01, smul_eq_mul]
  apply Complex.ext <;> simp [mul_add]

private lemma hasFDerivAt_zero_boundary_extension {N : ℕ}
    {R : MixedBoundaryRegion N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z₀ x₀ : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hR : R.IsAdmissibleMixedRegion)
    (hg_cont : ContinuousOn g R.region)
    (hg_diff_int : DifferentiableOn ℝ g (interior R.region))
    (hgrad_cont : ContinuousOn (deformationGradOn R.region g) R.region)
    (hball_dir : ball z₀ ε ∩ frontier R.region ⊆ R.dirichletPart)
    (hg_zero_outside : ∀ x, x ∉ R.region → g x = 0)
    (hg_zero_dir : ∀ x ∈ R.dirichletPart, g x = 0)
    (hgrad_zero_dir : ∀ x ∈ R.dirichletPart, deformationGradOn R.region g x = 0)
    (hx₀_ball : x₀ ∈ ball z₀ ε) (hx₀_fr : x₀ ∈ frontier R.region) :
    HasFDerivAt g (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) x₀ := by
  have hx₀D : x₀ ∈ R.dirichletPart := hball_dir ⟨hx₀_ball, hx₀_fr⟩
  have hx₀_reg : x₀ ∈ R.region := hR.dirichletPart_subset_region hx₀D
  have hgx₀ : g x₀ = 0 := hg_zero_dir x₀ hx₀D
  have hgrad_x₀ : deformationGradOn R.region g x₀ = 0 := hgrad_zero_dir x₀ hx₀D
  have hop_cont : ContinuousWithinAt
      (fun w ↦ ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (deformationGradOn R.region g w)‖)
      R.region x₀ :=
    (Matrix.continuous_toEuclideanCLM.norm.comp_continuousOn hgrad_cont) x₀ hx₀_reg
  have hop_x₀ :
      ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (deformationGradOn R.region g x₀)‖ = 0 := by
    rw [hgrad_x₀, map_zero, norm_zero]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hev_op : ∀ᶠ w in 𝓝[R.region] x₀,
      ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (deformationGradOn R.region g w)‖ < η :=
    hop_cont (hop_x₀ ▸ Iio_mem_nhds hη)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp hev_op
  have hball_nhds : ball z₀ ε ∈ 𝓝 x₀ := isOpen_ball.mem_nhds hx₀_ball
  filter_upwards [inter_mem hball_nhds (ball_mem_nhds x₀ hr₁_pos)] with x ⟨hx_ball, hx_r₁⟩
  rw [hgx₀, sub_zero, zero_apply, sub_zero]
  by_cases hx_int : x ∈ interior R.region
  · let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ x₀ + t • (x - x₀)
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ1 : γ 1 = x := by simp [γ]
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ ε := fun t ht ↦ by
      have hconv : γ t = (1 - t) • x₀ + t • x := by
        simp only [γ, sub_smul, one_smul, smul_sub]; abel
      rw [hconv]
      exact (convex_ball z₀ ε) hx₀_ball hx_ball (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ_r₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x₀ r₁ := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm]
      have hsub : γ t - x₀ = t • (x - x₀) := add_sub_cancel_left x₀ _
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      have hlt : ‖x - x₀‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using hx_r₁
      nlinarith [norm_nonneg (x - x₀), ht.2]
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ interior R.region}
    have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, by rw [hγ0]; exact hx₀_fr.2⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hγ_cont)
    let tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htstar_lt_one : tstar < 1 :=
      lt_of_le_of_ne htstar_mem.1.2 fun h1 ↦ htstar_mem.2 (h1 ▸ hγ1 ▸ hx_int)
    have hIoo_int : ∀ t ∈ Ioo tstar 1, γ t ∈ interior R.region := fun t ht ↦ by
      by_contra hnot
      have htS : t ∈ S := ⟨⟨htstar_mem.1.1.trans ht.1.le, ht.2.le⟩, hnot⟩
      exact not_le_of_gt ht.1 (le_csSup hS_bdd htS)
    have hIcc_reg : ∀ t ∈ Icc tstar 1, γ t ∈ R.region := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · rw [hγ1]; exact interior_subset hx_int
      · rcases eq_or_lt_of_le ht.1 with rfl | hgtt
        · have hcl : γ tstar ∈ closure (interior R.region) := by
            rw [Metric.mem_closure_iff]
            intro δ hδ
            set b_ub := min 1 (tstar + δ / (2 * (‖x - x₀‖ + 1)))
            have hmid_gt : tstar < b_ub :=
              lt_min htstar_lt_one (lt_add_of_pos_right _ (by positivity))
            let tm := (tstar + b_ub) / 2
            have htm_gt : tstar < tm := by dsimp only [tm]; linarith
            have htm_lt1 : tm < 1 := by
              have hb1 : b_ub ≤ 1 := min_le_left _ _
              dsimp only [tm]; linarith
            have htm_Ioo : tm ∈ Ioo tstar 1 := ⟨htm_gt, htm_lt1⟩
            refine ⟨γ tm, hIoo_int tm htm_Ioo, ?_⟩
            rw [dist_eq_norm]
            have hdiff : γ tstar - γ tm = (tstar - tm) • (x - x₀) := by
              simp only [γ]; rw [sub_smul]; abel
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr htm_Ioo.1), neg_sub]
            have htm_sub : tm - tstar ≤ δ / (2 * (‖x - x₀‖ + 1)) := by
              have hle : b_ub ≤ tstar + δ / (2 * (‖x - x₀‖ + 1)) := min_le_right _ _
              dsimp only [tm]; linarith
            have hpos : 0 < ‖x - x₀‖ + 1 := by positivity
            calc (tm - tstar) * ‖x - x₀‖
                ≤ (δ / (2 * (‖x - x₀‖ + 1))) * (‖x - x₀‖ + 1) :=
                  mul_le_mul htm_sub (by linarith) (norm_nonneg _) (by positivity)
              _ = δ / 2 := by field_simp
              _ < δ := half_lt_self hδ
          rwa [hR.closure_interior_eq] at hcl
        · exact interior_subset (hIoo_int t ⟨hgtt, hlt1⟩)
    have hγ_tstar_fr : γ tstar ∈ frontier R.region :=
      ⟨subset_closure (hIcc_reg tstar ⟨le_rfl, htstar_lt_one.le⟩), htstar_mem.2⟩
    have hγ_tstar_dir : γ tstar ∈ R.dirichletPart :=
      hball_dir ⟨hγ_ball tstar htstar_mem.1, hγ_tstar_fr⟩
    have hg_tstar : g (γ tstar) = 0 := hg_zero_dir _ hγ_tstar_dir
    have hcomp_cont : ContinuousOn (g ∘ γ) (Icc tstar 1) :=
      hg_cont.comp hγ_cont.continuousOn hIcc_reg
    have hderiv_Ioo : ∀ t ∈ Ioo tstar 1,
        HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (x - x₀)) t := fun t ht ↦ by
      have hg_at : DifferentiableAt ℝ g (γ t) :=
        (hg_diff_int (γ t) (hIoo_int t ht)).differentiableAt
          (isOpen_interior.mem_nhds (hIoo_int t ht))
      have hγ_at : HasDerivAt γ (x - x₀) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • (x - x₀)) ((1 : ℝ) • (x - x₀)) t :=
          (hasDerivAt_id t).smul_const (x - x₀)
        rw [one_smul] at h1
        exact h1.const_add x₀
      exact hg_at.hasFDerivAt.comp_hasDerivAt t hγ_at
    have hbound_Ioo : ∀ t ∈ Ioo tstar 1,
        ‖fderiv ℝ g (γ t) (x - x₀)‖ ≤ η * ‖x - x₀‖ := fun t ht ↦ by
      have hgt_int := hIoo_int t ht
      have hgt_Icc : γ t ∈ ball x₀ r₁ ∩ R.region :=
        ⟨hγ_r₁ t ⟨htstar_mem.1.1.trans ht.1.le, ht.2.le⟩, interior_subset hgt_int⟩
      have hop_lt : ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
          (deformationGradOn R.region g (γ t))‖ < η := hr₁ hgt_Icc
      have heq_fd : fderiv ℝ g (γ t) (x - x₀) =
          (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
            (deformationGradOn R.region g (γ t))) (x - x₀) := by
        change fderiv ℝ g (γ t) (x - x₀) =
          (deformationGradOn R.region g (γ t)).toEuclideanLin (x - x₀)
        rw [deformationGradOn_toEuclideanLin_apply,
          fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hgt_int)]
      rw [heq_fd]
      exact ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
        (deformationGradOn R.region g (γ t))).le_opNorm (x - x₀)).trans
        (mul_le_mul_of_nonneg_right hop_lt.le (norm_nonneg _))
    have hmvt_s : ∀ s ∈ Ioo tstar 1,
        ‖g x - g (γ s)‖ ≤ (η * ‖x - x₀‖) * (1 - s) := fun s hs ↦ by
      have hsub_Icc : Icc s 1 ⊆ Icc tstar 1 := Icc_subset_Icc_left hs.1.le
      have hsub_Ico : Ico s 1 ⊆ Ioo tstar 1 := fun t ht ↦ ⟨hs.1.trans_le ht.1, ht.2⟩
      have hm := norm_image_sub_le_of_norm_deriv_right_le_segment
        (hcomp_cont.mono hsub_Icc)
        (fun t ht ↦ (hderiv_Ioo t (hsub_Ico ht)).hasDerivWithinAt)
        (fun t ht ↦ hbound_Ioo t (hsub_Ico ht))
        1 ⟨hs.2.le, le_rfl⟩
      simpa [Function.comp_apply, hγ1] using hm
    have hlhs : Tendsto (fun s ↦ ‖g x - g (γ s)‖) (𝓝[Ioo tstar 1] tstar)
        (𝓝 ‖g x - g (γ tstar)‖) := by
      have hc : ContinuousWithinAt (fun s ↦ ‖g x - g (γ s)‖) (Icc tstar 1) tstar :=
        ((continuousOn_const.sub hcomp_cont) tstar ⟨le_rfl, htstar_lt_one.le⟩).norm
      exact hc.mono Ioo_subset_Icc_self
    have hrhs : Tendsto (fun s ↦ (η * ‖x - x₀‖) * (1 - s)) (𝓝[Ioo tstar 1] tstar)
        (𝓝 ((η * ‖x - x₀‖) * (1 - tstar))) := by
      have hc : Continuous (fun s : ℝ ↦ (η * ‖x - x₀‖) * (1 - s)) := by fun_prop
      exact (hc.tendsto tstar).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[Ioo tstar 1] tstar).NeBot := left_nhdsWithin_Ioo_neBot htstar_lt_one
    have hlim := le_of_tendsto_of_tendsto hlhs hrhs
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hmvt_s))
    rw [hg_tstar, sub_zero] at hlim
    have h1_sub : 1 - tstar ≤ 1 := by linarith [htstar_mem.1.1]
    exact hlim.trans (mul_le_of_le_one_right (by positivity) h1_sub)
  · by_cases hx_reg : x ∈ R.region
    · have hx_dir : x ∈ R.dirichletPart := hball_dir ⟨hx_ball, subset_closure hx_reg, hx_int⟩
      rw [hg_zero_dir x hx_dir, norm_zero]
      positivity
    · rw [hg_zero_outside x hx_reg, norm_zero]
      positivity

private lemma eq_smul_id_of_conformal_fin_two
    {R : MixedBoundaryRegion 2}
    {y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hR : R.IsAdmissibleMixedRegion) (hc : 0 < c)
    (hy1 : ContDiffOn ℝ 1 y R.region)
    (hconf : ∀ x ∈ interior R.region, deformationGradOn R.region y x ∈ conformalSet 2)
    (hbc : ∀ x ∈ R.dirichletPart, y x = c • x)
    (hgradD : ∀ x ∈ R.dirichletPart, deformationGradOn R.region y x = c • 1) :
    ∀ x ∈ R.region, y x = c • x := by
  classical
  obtain ⟨z₀, hz₀D, hz₀_not_cl⟩ := hR.dirichletPart_sdiff_closure_nonempty
  obtain ⟨ε, hε_pos, hball_compl⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z₀ hz₀_not_cl
  have hball_dir : ball z₀ ε ∩ frontier R.region ⊆ R.dirichletPart := by
    rintro x ⟨hx_ball, hx_fr⟩
    have hx_union : x ∈ R.dirichletPart ∪ R.tractionPart :=
      hR.dirichletPart_union_tractionPart ▸ hx_fr
    exact hx_union.resolve_right fun hxT ↦ hball_compl hx_ball (subset_closure hxT)
  let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ y x - c • x
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x ∈ R.region then g₀ x else 0
  have hg_eqOn : EqOn g g₀ R.region := fun x hx ↦ ite_eq_left hx
  have hsmul_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) :=
    contDiff_id.const_smul c
  have hg₀_contdiff : ContDiffOn ℝ 1 g₀ R.region :=
    hy1.sub hsmul_cd.contDiffOn
  have hg_cont : ContinuousOn g R.region := hg₀_contdiff.continuousOn.congr hg_eqOn
  have hg_diff_int : DifferentiableOn ℝ g (interior R.region) :=
    ((hg₀_contdiff.mono interior_subset).differentiableOn one_ne_zero).congr
      (hg_eqOn.mono interior_subset)
  have hgrad_g_eq : ∀ x ∈ R.region,
      deformationGradOn R.region g x = deformationGradOn R.region y x - c • 1 := fun x hx ↦ by
    have hcongr : fderivWithin ℝ g R.region x = fderivWithin ℝ g₀ R.region x :=
      fderivWithin_congr hg_eqOn (hg_eqOn hx)
    have hdg₀ : deformationGradOn R.region g₀ x = deformationGradOn R.region y x - c • 1 := by
      rw [deformationGradOn_sub (hR.uniqueDiffOn_region x hx)
        ((hy1.differentiableOn one_ne_zero) x hx)
        (hsmul_cd.differentiable one_ne_zero x).differentiableWithinAt,
        deformationGradOn_smul_id c (hR.uniqueDiffOn_region x hx)]
    rw [deformationGradOn_def, hcongr, ← deformationGradOn_def, hdg₀]
  have hgrad_cont : ContinuousOn (deformationGradOn R.region g) R.region :=
    (continuousOn_deformationGradOn hR.uniqueDiffOn_region hg₀_contdiff).congr fun x hx ↦ by
      rw [hgrad_g_eq x hx, deformationGradOn_sub (hR.uniqueDiffOn_region x hx)
        ((hy1.differentiableOn one_ne_zero) x hx)
        (hsmul_cd.differentiable one_ne_zero x).differentiableWithinAt,
        deformationGradOn_smul_id c (hR.uniqueDiffOn_region x hx)]
  have hg_zero_outside : ∀ x, x ∉ R.region → g x = 0 := fun x hx ↦ ite_eq_right hx
  have hg_zero_dir : ∀ x ∈ R.dirichletPart, g x = 0 := fun x hx ↦ by
    rw [hg_eqOn (hR.dirichletPart_subset_region hx)]
    exact sub_eq_zero.mpr (hbc x hx)
  have hgrad_zero_dir : ∀ x ∈ R.dirichletPart, deformationGradOn R.region g x = 0 := fun x hx ↦ by
    rw [hgrad_g_eq x (hR.dirichletPart_subset_region hx), hgradD x hx, sub_self]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := interior R.region ∪ ball z₀ ε
  have hU_open : IsOpen U := isOpen_interior.union isOpen_ball
  have hz₀_fr : z₀ ∈ frontier R.region := hR.dirichletPart_subset_frontier hz₀D
  have hz₀_cl_int : z₀ ∈ closure (interior R.region) :=
    hR.closure_interior_eq.symm ▸ hR.dirichletPart_subset_region hz₀D
  obtain ⟨p₀, hp₀_int, hp₀_dist⟩ :=
    Metric.mem_closure_iff.mp hz₀_cl_int ε hε_pos
  have hp₀_ball' : p₀ ∈ ball z₀ ε := by rwa [mem_ball, dist_comm]
  have hU_preconn : IsPreconnected U :=
    hR.isConnected_interior.isPreconnected.union p₀ hp₀_int hp₀_ball'
      (convex_ball z₀ ε).isPreconnected
  have hg_diff_at : ∀ x ∈ U, DifferentiableAt ℝ g x ∧
      Matrix.toEuclideanLin.symm (fderiv ℝ g x).toLinearMap + c • 1 ∈ conformalSet 2 := by
    intro x hxU
    by_cases hx_int : x ∈ interior R.region
    · have hdx : DifferentiableAt ℝ g x :=
        (hg_diff_int x hx_int).differentiableAt (isOpen_interior.mem_nhds hx_int)
      refine ⟨hdx, ?_⟩
      have hfd_eq : Matrix.toEuclideanLin.symm (fderiv ℝ g x).toLinearMap =
          deformationGradOn R.region g x := by
        rw [deformationGradOn_def, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx_int)]
      rw [hfd_eq, hgrad_g_eq x (interior_subset hx_int), sub_add_cancel]
      exact hconf x hx_int
    · have hx_ball : x ∈ ball z₀ ε := hxU.resolve_left hx_int
      have hfd0 :
          HasFDerivAt g (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := by
        by_cases hx_reg : x ∈ R.region
        · exact hasFDerivAt_zero_boundary_extension hR hg_cont hg_diff_int hgrad_cont
            hball_dir hg_zero_outside hg_zero_dir hgrad_zero_dir hx_ball
            ⟨subset_closure hx_reg, hx_int⟩
        · have hopen_out : IsOpen (R.region)ᶜ := hR.isClosed_region.isOpen_compl
          exact (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x).congr_of_eventuallyEq
            (eventually_of_mem (hopen_out.mem_nhds hx_reg) fun w hw ↦ ite_eq_right hw)
      refine ⟨hfd0.differentiableAt, ?_⟩
      rw [hfd0.fderiv]
      simp only [ContinuousLinearMap.toLinearMap_zero, map_zero, zero_add]
      exact mem_conformalSet_iff.mpr ⟨c, hc, 1, one_mem_orthPos 2, rfl⟩
  let e := Complex.orthonormalBasisOneI.repr
  let G : ℂ → ℂ := fun z ↦ e.symm (g (e z))
  let Uc : Set ℂ := e ⁻¹' U
  have hUc_open : IsOpen Uc := hU_open.preimage e.continuous
  have hUc_preconn : IsPreconnected Uc := by
    have himg : Uc = e.symm '' U := by
      ext z
      refine ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change e (e.symm x) ∈ U
      rwa [e.apply_symm_apply]
    rw [himg]
    exact hU_preconn.image _ e.symm.continuous.continuousOn
  have hG_holo : DifferentiableOn ℂ G Uc := by
    intro z hz
    obtain ⟨hgd, hgc⟩ := hg_diff_at (e z) hz
    have hGd_real : DifferentiableAt ℝ G z :=
      e.symm.toContinuousLinearMap.differentiableAt.comp z
        (hgd.comp z e.toContinuousLinearMap.differentiableAt)
    have hfderiv_G : fderiv ℝ G z =
        e.symm.toContinuousLinearMap.comp ((fderiv ℝ g (e z)).comp e.toContinuousLinearMap) := by
      have h1 := e.symm.toContinuousLinearMap.hasFDerivAt.comp z
        (hgd.hasFDerivAt.comp z e.toContinuousLinearMap.hasFDerivAt)
      exact h1.fderiv
    have hCR : fderiv ℝ G z Complex.I = Complex.I • fderiv ℝ G z 1 := by
      rw [hfderiv_G]
      exact cauchyRiemann_of_mem_conformalSet_sub_smul_one hgc
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hGd_real, hCR⟩).differentiableWithinAt
  have hG_ana : AnalyticOnNhd ℂ G Uc := hG_holo.analyticOnNhd hUc_open
  -- Find a point in `ball z₀ ε \ R.region`!
  have hex_out : ∃ q₀ ∈ ball z₀ ε, q₀ ∉ R.region := by
    by_contra! hsub
    exact hz₀_fr.2 (mem_interior.mpr ⟨ball z₀ ε, hsub, isOpen_ball, mem_ball_self hε_pos⟩)
  obtain ⟨q₀, hq₀_ball, hq₀_out⟩ := hex_out
  let w₀ : ℂ := e.symm q₀
  have hw₀_Uc : w₀ ∈ Uc := by
    change e (e.symm q₀) ∈ U
    rw [e.apply_symm_apply]
    exact Or.inr hq₀_ball
  have hG_ev0 : G =ᶠ[𝓝 w₀] 0 := by
    have hopen_out : IsOpen (e ⁻¹' (R.region)ᶜ) :=
      hR.isClosed_region.isOpen_compl.preimage e.continuous
    have hw₀_out : w₀ ∈ e ⁻¹' (R.region)ᶜ := by
      change e (e.symm q₀) ∉ R.region
      rwa [e.apply_symm_apply]
    filter_upwards [hopen_out.mem_nhds hw₀_out] with z hz
    simp only [G, Pi.zero_apply]
    rw [hg_zero_outside (e z) hz, map_zero]
  have hG_zero_Uc : EqOn G 0 Uc :=
    hG_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc_preconn hw₀_Uc hG_ev0
  have hg_zero_int : ∀ x ∈ interior R.region, g x = 0 := fun x hx ↦ by
    have hxU : e.symm x ∈ Uc := by
      change e (e.symm x) ∈ U
      rw [e.apply_symm_apply]
      exact Or.inl hx
    have hGz : G (e.symm x) = 0 := hG_zero_Uc hxU
    simpa [G] using congrArg e hGz
  have hg_zero_reg : EqOn g 0 R.region :=
    EqOn.of_subset_closure hg_zero_int hg_cont continuousOn_const interior_subset
      hR.closure_interior_eq.ge
  intro x hx
  have h0 : g₀ x = 0 := (hg_eqOn hx).symm.trans (hg_zero_reg hx)
  exact sub_eq_zero.mp h0

/-! ### Higher-Dimensional Conformal Global Uniqueness ($N \ge 3$) -/

private lemma eq_smul_id_of_conformal_higher_dim {N : ℕ} (hN : 3 ≤ N)
    {R : MixedBoundaryRegion N}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {c : ℝ}
    (hR : R.IsAdmissibleMixedRegion) (_hc : 0 < c)
    (hy1 : ContDiffOn ℝ 1 y R.region)
    (hy2 : ContDiffOn ℝ 2 y (interior R.region))
    (hconf : ∀ x ∈ interior R.region, deformationGradOn R.region y x ∈ conformalSet N)
    (hbc : ∀ x ∈ R.dirichletPart, y x = c • x)
    (hgradD : ∀ x ∈ R.dirichletPart, deformationGradOn R.region y x = c • 1) :
    ∀ x ∈ R.region, y x = c • x := by
  let E := EuclideanSpace ℝ (Fin N)
  have h1N : 1 ≤ N := by omega
  have hfin : 3 ≤ Module.finrank ℝ E := by simpa [E, finrank_euclideanSpace_fin] using hN
  let U : Opens E := ⟨interior R.region, isOpen_interior⟩
  have hy3 : ContDiffOn ℝ 3 y U := contDiffOn_three_of_conformal hN hy2 fun x hx ↦ by
    simpa [deformationGradOn_eq_deformationMatrix_of_mem_interior hx] using hconf x hx
  have hconfAt : ∀ x ∈ (U : Set E), ConformalAt y x := fun x hx ↦ by
    obtain ⟨δ, hδ, Q, hQ, hF⟩ := mem_conformalSet_iff.mp (hconf x hx)
    rw [deformationGradOn_eq_deformationMatrix_of_mem_interior hx] at hF
    have hfd : fderiv ℝ y x = (δ • Q).toEuclideanLin.toContinuousLinearMap := by
      ext v
      have hM : (Matrix.deformationMatrix y x).toEuclideanLin v = fderiv ℝ y x v :=
        Matrix.deformationMatrix_mulVec y x v
      rw [← hM, hF]
      rfl
    have hdyx : DifferentiableAt ℝ y x :=
      (hy2.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by norm_num)
    refine ⟨fderiv ℝ y x, hdyx.hasFDerivAt, ?_⟩
    rw [hfd]
    have hρQ : ∀ u v : E, δ⁻¹ ^ 2 * ⟪(δ • Q).toEuclideanLin u, (δ • Q).toEuclideanLin v⟫_ℝ =
        ⟪u, v⟫_ℝ := fun u v ↦ by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, orthPos_mulVec_inner hQ, inv_pow]
      have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
      field_simp
    exact TauCeti.isConformalMap_of_sq_mul_inner hρQ (inv_ne_zero hδ.ne')
  obtain ⟨r, A, a, hr, hLiou⟩ :=
    TauCeti.exists_eq_smul_linearIsometry_add_or_inversion_of_conformalAt hfin rfl hy3 U.isOpen
      hR.isConnected_interior hconfAt
  obtain ⟨z₀, hz₀D, hz₀_not_cl⟩ := hR.dirichletPart_sdiff_closure_nonempty
  obtain ⟨ε, hε_pos, hball_compl⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z₀ hz₀_not_cl
  have hz₀_reg : z₀ ∈ R.region := hR.dirichletPart_subset_region hz₀D
  have hgrad_cont : ContinuousOn (deformationGradOn R.region y) R.region :=
    continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1
  rcases hLiou with hsim | ⟨b, hb_not_int, hinv⟩
  · have heq_reg : EqOn y (fun x ↦ r • A x + a) R.region := by
      have hcont_aff : Continuous (fun x ↦ r • A x + a) :=
        ((continuous_const (y := r)).smul A.continuous).add continuous_const
      exact EqOn.of_subset_closure hsim hy1.continuousOn hcont_aff.continuousOn
        interior_subset hR.closure_interior_eq.ge
    have hfd_sim : ∀ x ∈ interior R.region,
        deformationGradOn R.region y x =
          Matrix.toEuclideanLin.symm (r • A.toContinuousLinearMap).toLinearMap :=
      fun x hx ↦ by
        have hev : y =ᶠ[𝓝 x] (fun w ↦ r • A w + a) :=
          eventually_of_mem (isOpen_interior.mem_nhds hx) hsim
        have hfd : fderiv ℝ y x = r • A.toContinuousLinearMap := by
          rw [hev.fderiv_eq]
          exact (((A.toContinuousLinearMap.hasFDerivAt (x := x)).const_smul r).add_const a).fderiv
        rw [deformationGradOn_eq_deformationMatrix_of_mem_interior hx, Matrix.deformationMatrix_def,
          hfd]
    have hgrad_const_reg : EqOn (deformationGradOn R.region y)
        (fun _ ↦ Matrix.toEuclideanLin.symm (r • A.toContinuousLinearMap).toLinearMap) R.region :=
      EqOn.of_subset_closure hfd_sim hgrad_cont continuousOn_const interior_subset
        hR.closure_interior_eq.ge
    have hgrad_z₀ : Matrix.toEuclideanLin.symm (r • A.toContinuousLinearMap).toLinearMap = c • 1 :=
      (hgrad_const_reg hz₀_reg).symm.trans (hgradD z₀ hz₀D)
    have hlin_eq : r • A.toContinuousLinearMap = c • ContinuousLinearMap.id ℝ E := by
      have h1 := congrArg Matrix.toEuclideanLin hgrad_z₀
      rw [Matrix.toEuclideanLin.apply_symm_apply] at h1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv := LinearMap.congr_fun h1 v
      simpa using hv
    have ha0 : a = 0 := by
      have hz₀_val : y z₀ = r • A z₀ + a := heq_reg hz₀_reg
      rw [hbc z₀ hz₀D] at hz₀_val
      have hAz₀ : r • A z₀ = c • z₀ := by
        simpa using congrArg (fun L : E →L[ℝ] E ↦ L z₀) hlin_eq
      rw [hAz₀] at hz₀_val
      have hsub := congrArg (· - c • z₀) hz₀_val
      simpa using hsub.symm
    intro x hx
    have hx_val : y x = r • A x + a := heq_reg hx
    have hAx : r • A x = c • x := by
      simpa using congrArg (fun L : E →L[ℝ] E ↦ L x) hlin_eq
    rw [hx_val, hAx, ha0, add_zero]
  · have hb_not_reg : b ∉ R.region := by
      intro hb_reg
      have hb_cl : b ∈ closure (interior R.region) := hR.closure_interior_eq.symm ▸ hb_reg
      obtain ⟨C_bd, hC_bd⟩ := hR.isCompact_region.exists_bound_of_continuousOn hy1.continuousOn
      have hδ_pos : (0 : ℝ) < r / (max C_bd 0 + ‖a‖ + r * ‖b‖ + 1) := by positivity
      obtain ⟨p, hp_int, hp_dist⟩ := Metric.mem_closure_iff.mp hb_cl _ hδ_pos
      have hp_ne : p ≠ b := fun h ↦ hb_not_int (h ▸ hp_int)
      have h_eq := hinv p hp_int
      have h_dist_inv : dist (EuclideanGeometry.inversion b 1 p) b = (dist p b)⁻¹ := by
        rw [EuclideanGeometry.dist_inversion_center, one_pow, one_div]
      have h_norm_inv : (dist p b)⁻¹ - ‖b‖ ≤ ‖EuclideanGeometry.inversion b 1 p‖ := by
        calc (dist p b)⁻¹ - ‖b‖
            = ‖EuclideanGeometry.inversion b 1 p - b‖ - ‖-b‖ := by
              rw [← dist_eq_norm, h_dist_inv, norm_neg]
          _ ≤ ‖(EuclideanGeometry.inversion b 1 p - b) - (-b)‖ := norm_sub_norm_le _ _
          _ = ‖EuclideanGeometry.inversion b 1 p‖ := by simp
      have hy_bd : ‖y p‖ ≤ max C_bd 0 := (hC_bd p (interior_subset hp_int)).trans (le_max_left _ _)
      have h_norm_y : r * ((dist p b)⁻¹ - ‖b‖) - ‖a‖ ≤ ‖y p‖ := by
        rw [h_eq]
        calc r * ((dist p b)⁻¹ - ‖b‖) - ‖a‖
            ≤ r * ‖EuclideanGeometry.inversion b 1 p‖ - ‖a‖ := by gcongr
          _ = ‖r • A (EuclideanGeometry.inversion b 1 p)‖ - ‖-a‖ := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.le, A.norm_map]
          _ ≤ ‖r • A (EuclideanGeometry.inversion b 1 p) + a‖ := by
              simpa [sub_eq_add_neg] using
                norm_sub_norm_le (r • A (EuclideanGeometry.inversion b 1 p)) (-a)
      rw [dist_comm] at hp_dist
      have hinv_gt : (max C_bd 0 + ‖a‖ + r * ‖b‖ + 1) / r < (dist p b)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) (dist_pos.mpr hp_ne)]
        simpa [div_eq_mul_inv] using hp_dist
      have h1 : max C_bd 0 + ‖a‖ + r * ‖b‖ + 1 < r * (dist p b)⁻¹ := by
        calc max C_bd 0 + ‖a‖ + r * ‖b‖ + 1
            = r * ((max C_bd 0 + ‖a‖ + r * ‖b‖ + 1) / r) := by field_simp
          _ < r * (dist p b)⁻¹ := mul_lt_mul_of_pos_left hinv_gt hr
      linarith
    have hD_inv_eq : ∀ z ∈ R.dirichletPart,
        r • (A.toContinuousLinearMap.comp (fderiv ℝ (EuclideanGeometry.inversion b 1) z)) =
          c • ContinuousLinearMap.id ℝ E := by
      intro z hzD
      have hz_reg : z ∈ R.region := hR.dirichletPart_subset_region hzD
      have hz_ne : z ≠ b := fun h ↦ hb_not_reg (h ▸ hz_reg)
      let F_inv : E → E := fun x ↦ r • A (EuclideanGeometry.inversion b 1 x) + a
      have hF_cd : ∀ x ≠ b, ContDiffAt ℝ 1 F_inv x := fun x hx ↦
        ((A.toContinuousLinearMap.contDiff.contDiffAt.comp x
          (EuclideanGeometry.contDiffAt_inversion (n := 1) hx)).const_smul r).add
          contDiffAt_const
      have hF_grad :
          ContinuousOn (fun x ↦ Matrix.toEuclideanLin.symm (fderiv ℝ F_inv x).toLinearMap)
            ({b}ᶜ : Set E) := fun x hx ↦ by
        let symmCLM : (E →L[ℝ] E) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
              map_add' := fun L₁ L₂ ↦ by ext i j; simp
              map_smul' := fun r L ↦ by ext i j; simp }
        have hcont := symmCLM.continuous.continuousAt.comp
          ((hF_cd x hx).continuousAt_fderiv one_ne_zero)
        exact hcont.continuousWithinAt
      have heq_grad_int : EqOn (deformationGradOn R.region y)
          (fun x ↦ Matrix.toEuclideanLin.symm (fderiv ℝ F_inv x).toLinearMap)
          (interior R.region) := fun x hx ↦ by
        have hev : y =ᶠ[𝓝 x] F_inv := eventually_of_mem (isOpen_interior.mem_nhds hx) hinv
        rw [deformationGradOn_eq_deformationMatrix_of_mem_interior hx, Matrix.deformationMatrix_def,
          hev.fderiv_eq]
      have hsub_compl : R.region ⊆ ({b}ᶜ : Set E) := fun x hx hxb ↦ hb_not_reg (hxb ▸ hx)
      have heq_grad_reg : EqOn (deformationGradOn R.region y)
          (fun x ↦ Matrix.toEuclideanLin.symm (fderiv ℝ F_inv x).toLinearMap) R.region :=
        EqOn.of_subset_closure heq_grad_int hgrad_cont (hF_grad.mono hsub_compl) interior_subset
          hR.closure_interior_eq.ge
      have hmat_eq : Matrix.toEuclideanLin.symm (fderiv ℝ F_inv z).toLinearMap = c • 1 :=
        (heq_grad_reg hz_reg).symm.trans (hgradD z hzD)
      have hlin : fderiv ℝ F_inv z = c • ContinuousLinearMap.id ℝ E := by
        have h1 := congrArg Matrix.toEuclideanLin hmat_eq
        rw [Matrix.toEuclideanLin.apply_symm_apply] at h1
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simpa using LinearMap.congr_fun h1 v
      have hF_fd : fderiv ℝ F_inv z =
          r • (A.toContinuousLinearMap.comp (fderiv ℝ (EuclideanGeometry.inversion b 1) z)) := by
        have hinv_d : DifferentiableAt ℝ (EuclideanGeometry.inversion b 1) z :=
          (EuclideanGeometry.contDiffAt_inversion (n := 1) hz_ne).differentiableAt one_ne_zero
        have h1 := ((A.toContinuousLinearMap.hasFDerivAt.comp z hinv_d.hasFDerivAt).const_smul
          r).add_const a
        exact h1.fderiv
      rwa [← hF_fd]
    -- Show `ball z₀ ε ∩ frontier R.region` contains two points `z₁, z₂` with `z₁ - b` and `z₂ - b`
    -- not collinear (so their unit directions `u₁, u₂` satisfy `u₁ ≠ u₂` and `u₁ ≠ -u₂`)!
    have hz₀_fr : z₀ ∈ frontier R.region := hR.dirichletPart_subset_frontier hz₀D
    have hz₀_cl_int : z₀ ∈ closure (interior R.region) :=
      hR.closure_interior_eq.symm ▸ hz₀_reg
    have hz₀_cl_compl : z₀ ∈ closure (R.region)ᶜ := hz₀_fr.2 |> fun hnot ↦ by
      by_contra hnot_cl
      obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z₀ hnot_cl
      exact hnot (mem_interior.mpr ⟨ball z₀ r₀, fun w hw ↦ by
        by_contra hnot_reg
        exact hr₀_sub hw (subset_closure hnot_reg), isOpen_ball, mem_ball_self hr₀⟩)
    obtain ⟨p₀, hp₀_int, hp₀_dist⟩ :=
      Metric.mem_closure_iff.mp hz₀_cl_int (ε / 2) (by positivity)
    obtain ⟨q₀, hq₀_compl, hq₀_dist⟩ :=
      Metric.mem_closure_iff.mp hz₀_cl_compl (ε / 2) (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.isOpen_iff.mp isOpen_interior p₀ hp₀_int
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ :=
      Metric.isOpen_iff.mp hR.isClosed_region.isOpen_compl q₀ hq₀_compl
    let δ : ℝ := min (min δ₁ δ₂) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
    have h_seg_fr : ∀ w : E, ‖w‖ < δ →
        ∃ z ∈ ball z₀ ε ∩ frontier R.region, ∃ t ∈ Icc (0 : ℝ) 1,
          z = (1 - t) • (p₀ + w) + t • (q₀ + w) := by
      intro w hw
      have hpw_int : p₀ + w ∈ interior R.region := by
        refine hδ₁_sub ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hqw_compl : q₀ + w ∉ R.region := by
        refine hδ₂_sub ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      let γ : ℝ → E := fun t ↦ (1 - t) • (p₀ + w) + t • (q₀ + w)
      have hγ_cont : Continuous γ := by fun_prop
      have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ ε := fun t ht ↦ by
        have hpw_ball : p₀ + w ∈ ball z₀ ε := by
          have hd0 : ‖p₀ - z₀‖ < ε / 2 := by rwa [dist_comm, dist_eq_norm] at hp₀_dist
          rw [mem_ball, dist_eq_norm]
          calc ‖p₀ + w - z₀‖ = ‖(p₀ - z₀) + w‖ := by congr 1; abel
            _ ≤ ‖p₀ - z₀‖ + ‖w‖ := norm_add_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add hd0 (hw.trans_le (min_le_right _ _))
            _ = ε := add_halves ε
        have hqw_ball : q₀ + w ∈ ball z₀ ε := by
          have hd0 : ‖q₀ - z₀‖ < ε / 2 := by rwa [dist_comm, dist_eq_norm] at hq₀_dist
          rw [mem_ball, dist_eq_norm]
          calc ‖q₀ + w - z₀‖ = ‖(q₀ - z₀) + w‖ := by congr 1; abel
            _ ≤ ‖q₀ - z₀‖ + ‖w‖ := norm_add_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add hd0 (hw.trans_le (min_le_right _ _))
            _ = ε := add_halves ε
        exact (convex_ball z₀ ε) hpw_ball hqw_ball (sub_nonneg.mpr ht.2) ht.1
          (sub_add_cancel 1 t)
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ interior R.region}
      have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one,
        fun h ↦ hqw_compl (interior_subset (by simpa [γ] using h))⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hγ_cont)
      let tstar : ℝ := sInf S
      have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦
        htstar_mem.2 (by rw [← h0]; simpa [γ] using hpw_int)
      have h_cl_int : γ tstar ∈ closure (interior R.region) := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let t₁ := max 0 (tstar - η / (2 * (‖q₀ - p₀‖ + 1)))
        have ht₁_lt : t₁ < tstar := max_lt htstar_pos (sub_lt_self _ (by positivity))
        have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht₁_lt.le.trans htstar_mem.1.2⟩
        have ht₁_int : γ t₁ ∈ interior R.region := by
          by_contra hnot
          have hmemS : t₁ ∈ S := ⟨ht₁_Icc, hnot⟩
          exact not_lt_of_ge (csInf_le hS_bdd hmemS) ht₁_lt
        refine ⟨γ t₁, ht₁_int, ?_⟩
        rw [dist_eq_norm]
        have hdiff : γ tstar - γ t₁ = (tstar - t₁) • (q₀ - p₀) := by
          dsimp only [γ]; rw [sub_smul, sub_smul]; module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁_lt.le)]
        have hsub : tstar - t₁ ≤ η / (2 * (‖q₀ - p₀‖ + 1)) := by
          have := le_max_right 0 (tstar - η / (2 * (‖q₀ - p₀‖ + 1)))
          linarith
        calc (tstar - t₁) * ‖q₀ - p₀‖
            ≤ (η / (2 * (‖q₀ - p₀‖ + 1))) * (‖q₀ - p₀‖ + 1) :=
              mul_le_mul hsub (by linarith) (norm_nonneg _) (by positivity)
          _ = η / 2 := by field_simp
          _ < η := half_lt_self hη
      have h_fr : γ tstar ∈ frontier R.region :=
        ⟨closure_mono interior_subset h_cl_int, htstar_mem.2⟩
      exact ⟨γ tstar, ⟨hγ_ball tstar htstar_mem.1, h_fr⟩, tstar, htstar_mem.1, rfl⟩
    have hball_dir : ball z₀ ε ∩ frontier R.region ⊆ R.dirichletPart := by
      rintro x ⟨hx_ball, hx_fr⟩
      have hx_union : x ∈ R.dirichletPart ∪ R.tractionPart :=
        hR.dirichletPart_union_tractionPart ▸ hx_fr
      exact hx_union.resolve_right fun hxT ↦ hball_compl hx_ball (subset_closure hxT)
    have h_orth_ex : ∃ e₀ : E, ‖e₀‖ = δ / 2 ∧ ⟪e₀, q₀ - p₀⟫_ℝ = 0 ∧ ⟪e₀, p₀ - b⟫_ℝ = 0 := by
      let K : Submodule ℝ E := Submodule.span ℝ {q₀ - p₀, p₀ - b}
      have hK_fin : Module.finrank ℝ K ≤ 2 :=
        (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
      have hK_bot : Kᗮ ≠ ⊥ := by
        intro hbot
        have htop : K = ⊤ := by
          rw [← Submodule.orthogonal_orthogonal K, hbot, Submodule.bot_orthogonal_eq_top]
        have h3 : 3 ≤ Module.finrank ℝ K := by
          rw [htop, finrank_top]
          exact hfin
        omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_bot
      refine ⟨(δ / (2 * ‖v‖)) • v, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hv_pos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
        field_simp
      · rw [real_inner_smul_left, real_inner_comm (q₀ - p₀) v,
          hv_mem (q₀ - p₀) (Submodule.subset_span (by simp)), mul_zero]
      · rw [real_inner_smul_left, real_inner_comm (p₀ - b) v,
          hv_mem (p₀ - b) (Submodule.subset_span (by simp)), mul_zero]
    obtain ⟨e₀, he₀_norm, he₀_qp, he₀_pb⟩ := h_orth_ex
    obtain ⟨z₁, hz₁_bf, t₁, ht₁, hz₁_eq⟩ := h_seg_fr 0 (by simpa using hδ_pos)
    obtain ⟨z₂, hz₂_bf, t₂, ht₂, hz₂_eq⟩ := h_seg_fr e₀ (by rw [he₀_norm]; linarith)
    have hz₁D : z₁ ∈ R.dirichletPart := hball_dir hz₁_bf
    have hz₂D : z₂ ∈ R.dirichletPart := hball_dir hz₂_bf
    have hz₁_ne : z₁ ≠ b := fun h ↦ hb_not_reg (h ▸ hR.dirichletPart_subset_region hz₁D)
    have hz₂_ne : z₂ ≠ b := fun h ↦ hb_not_reg (h ▸ hR.dirichletPart_subset_region hz₂D)
    have h_not_para : ∀ s : ℝ, z₂ - b ≠ s • (z₁ - b) := by
      intro s hs
      have hz₁_sub : z₁ - b = (p₀ - b) + t₁ • (q₀ - p₀) := by
        rw [hz₁_eq]; simp only [add_zero, sub_smul, one_smul]; module
      have hz₂_sub : z₂ - b = (p₀ - b) + t₂ • (q₀ - p₀) + e₀ := by
        rw [hz₂_eq]; simp only [sub_smul, one_smul]; module
      have h_eq : (p₀ - b) + t₂ • (q₀ - p₀) + e₀ = s • ((p₀ - b) + t₁ • (q₀ - p₀)) := by
        rw [← hz₁_sub, ← hz₂_sub, hs]
      have h_inner := congrArg (fun v ↦ ⟪e₀, v⟫_ℝ) h_eq
      simp only [inner_add_right, inner_smul_right, he₀_pb, he₀_qp, mul_zero, add_zero,
        zero_add, real_inner_self_eq_norm_sq, he₀_norm] at h_inner
      nlinarith [hδ_pos]
    let R₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (z₁ - b))ᗮ.reflection
    let R₂ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (z₂ - b))ᗮ.reflection
    have hA_R : ∀ {z : E} (hzD : z ∈ R.dirichletPart) (hz_ne : z ≠ b),
        let Rz : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (z - b))ᗮ.reflection
        ∀ v : E, A (Rz v) = (c * dist z b ^ 2 / r) • v := by
      intro z hzD hz_ne Rz v
      have hz_eq := congrArg (fun L : E →L[ℝ] E ↦ L v) (hD_inv_eq z hzD)
      rw [smul_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        EuclideanGeometry.fderiv_inversion] at hz_eq
      simp only [smul_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometry.coe_toContinuousLinearMap] at hz_eq
      rw [map_smul, smul_smul] at hz_eq
      have hd_ne : dist z b ≠ 0 := dist_ne_zero.mpr hz_ne
      have hr_ne : r ≠ 0 := hr.ne'
      have hscale : (dist z b ^ 2 / r) * (r * (1 / dist z b) ^ 2) = 1 := by field_simp
      calc A (Rz v)
          = (1 : ℝ) • A (Rz v) := (one_smul ℝ _).symm
        _ = ((dist z b ^ 2 / r) * (r * (1 / dist z b) ^ 2)) • A (Rz v) := by rw [hscale]
        _ = (dist z b ^ 2 / r) • ((r * (1 / dist z b) ^ 2) • A (Rz v)) := mul_smul _ _ _
        _ = (dist z b ^ 2 / r) • (c • v) := by rw [hz_eq]
        _ = (c * dist z b ^ 2 / r) • v := by rw [smul_smul]; congr 1; ring
    let μ₁ : ℝ := c * dist z₁ b ^ 2 / r
    let μ₂ : ℝ := c * dist z₂ b ^ 2 / r
    have hA_R₁ : ∀ v : E, A (R₁ v) = μ₁ • v := fun v ↦ hA_R hz₁D hz₁_ne v
    have hA_R₂ : ∀ v : E, A (R₂ v) = μ₂ • v := fun v ↦ hA_R hz₂D hz₂_ne v
    have h_orth_w : ∃ w : E, w ≠ 0 ∧ ⟪w, z₁ - b⟫_ℝ = 0 ∧ ⟪w, z₂ - b⟫_ℝ = 0 := by
      let K : Submodule ℝ E := Submodule.span ℝ {z₁ - b, z₂ - b}
      have hK_fin : Module.finrank ℝ K ≤ 2 :=
        (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
      have hK_bot : Kᗮ ≠ ⊥ := by
        intro hbot
        have htop : K = ⊤ := by
          rw [← Submodule.orthogonal_orthogonal K, hbot, Submodule.bot_orthogonal_eq_top]
        have h3 : 3 ≤ Module.finrank ℝ K := by
          rw [htop, finrank_top]
          exact hfin
        omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_bot
      refine ⟨w, hw_ne, ?_, ?_⟩
      · rw [real_inner_comm (z₁ - b) w]; exact hw_mem (z₁ - b) (Submodule.subset_span (by simp))
      · rw [real_inner_comm (z₂ - b) w]; exact hw_mem (z₂ - b) (Submodule.subset_span (by simp))
    obtain ⟨w, hw_ne, hw1, hw2⟩ := h_orth_w
    have hw_orth1 : w ∈ (ℝ ∙ (z₁ - b))ᗮ :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hw1
    have hw_orth2 : w ∈ (ℝ ∙ (z₂ - b))ᗮ :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hw2
    have hR1_w : R₁ w = w := Submodule.reflection_mem_subspace_eq_self hw_orth1
    have hR2_w : R₂ w = w := Submodule.reflection_mem_subspace_eq_self hw_orth2
    have h_mu_eq : μ₁ = μ₂ := by
      have h_eq : μ₁ • w = μ₂ • w := by
        rw [← hA_R₁ w, ← hA_R₂ w, hR1_w, hR2_w]
      exact smul_left_injective ℝ hw_ne h_eq
    have h_R1_eq_R2 : ∀ v : E, R₁ v = R₂ v := fun v ↦
      A.injective (by rw [hA_R₁ v, hA_R₂ v, h_mu_eq])
    have h_z1_neg : R₁ (z₁ - b) = -(z₁ - b) :=
      Submodule.reflection_orthogonalComplement_singleton_eq_neg (z₁ - b)
    have h_R2_z1 : R₂ (z₁ - b) = -(z₁ - b) := by rw [← h_R1_eq_R2, h_z1_neg]
    have h_neg_mem : z₁ - b ∈ ℝ ∙ (z₂ - b) := by
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ (z₂ - b))]
      intro x hx
      have h_iso : ⟪x, z₁ - b⟫_ℝ = ⟪R₂ x, R₂ (z₁ - b)⟫_ℝ := (R₂.inner_map_map x (z₁ - b)).symm
      rw [Submodule.reflection_mem_subspace_eq_self hx, h_R2_z1, inner_neg_right] at h_iso
      linarith
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h_neg_mem
    have hs_ne : s ≠ 0 := fun hs0 ↦ sub_ne_zero.mpr hz₁_ne (by simpa [hs0] using hs.symm)
    exact (h_not_para s⁻¹ (by rw [← hs, smul_smul, inv_mul_cancel₀ hs_ne, one_smul])).elim

/-- **Global conformal rigidity on an admissible mixed region** (Step 3 of Proposition 5.2 in
Rosakis, 2025). If $R$ is an admissible mixed boundary region in $\mathbb{R}^N$ ($N \in \{2, 3\}$,
or more generally $N \ge 2$), $y \in C^1(\Omega, \mathbb{R}^N) \cap C^2(\mathrm{int}\,\Omega,
\mathbb{R}^N)$ satisfies $\nabla y \in \mathcal{C}$ on $\mathrm{int}\,\Omega$, and on the
Dirichlet part $\mathcal{D}$ both $y(x) = c x$ and $\nabla y(x) = c I$ ($c > 0$), then
$y(x) = c x$ on all of $\Omega$. -/
theorem eq_smul_id_of_conformal_on_region {N : ℕ} (hN : 2 ≤ N)
    {R : MixedBoundaryRegion N}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {c : ℝ}
    (hR : R.IsAdmissibleMixedRegion) (hc : 0 < c)
    (hy1 : ContDiffOn ℝ 1 y R.region)
    (hy2 : ContDiffOn ℝ 2 y (interior R.region))
    (hconf : ∀ x ∈ interior R.region, deformationGradOn R.region y x ∈ conformalSet N)
    (hbc : ∀ x ∈ R.dirichletPart, y x = c • x)
    (hgradD : ∀ x ∈ R.dirichletPart, deformationGradOn R.region y x = c • 1) :
    ∀ x ∈ R.region, y x = c • x := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · exact eq_smul_id_of_conformal_fin_two hR hc hy1 hconf hbc hgradD
  · exact eq_smul_id_of_conformal_higher_dim hN3 hR hc hy1 hy2 hconf hbc hgradD

end Papers.arxiv_2504_09600
