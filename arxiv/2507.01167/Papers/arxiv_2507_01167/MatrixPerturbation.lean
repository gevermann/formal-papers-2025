/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_01167.Defs
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Pairwise
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Perturbation Bounds, Orthogonal Projectors, and TSVD Regularization

Deterministic spectral perturbation theory, orthogonal column-space projector algebra and
continuity, and truncated singular value decomposition (TSVD) Gram pseudoinverse bounds used in
the uniform asymptotic analysis of the subset Continuous Updating Estimator Anderson–Rubin test
(`arXiv:2507.01167v1`, under standard Lean axioms).

## Main declarations

* `weyl_eigenvalue_perturbation`, `tendsto_eigenvalues₀_of_tendsto`: Weyl's operator-norm
  perturbation inequality and continuity of ordered eigenvalues for real Hermitian matrices.
* `hermitian_spectralProj_mul_norm_le_div`, `hermitian_spectralProj_mul_norm_le`: Davis–Kahan
  spectral projection composition bounds for separated real spectral sets.
* `colSpaceProj_isHermitian`, `colSpaceProj_idempotent`, `orthAnnihilator_isHermitian`,
  `orthAnnihilator_idempotent`, `colSpaceProj_add_orthAnnihilator`,
  `colSpaceProj_mul_orthAnnihilator`, `orthAnnihilator_mul_colSpaceProj`: Hermitian idempotence
  and orthogonal complementarity of `colSpaceProj` and `orthAnnihilator`.
* `colSpaceProj_smul_of_ne_zero`, `colSpaceProj_mul_isUnit_right`,
  `continuousAt_colSpaceProj_of_rank_eq`: scale invariance, right-invertible basis invariance, and
  full-column-rank continuity of `colSpaceProj` and `orthAnnihilator`.
* `tsvdGram_isHermitian`, `tsvdGram_eq_zero_of_opNorm_lt`, `l2_opNorm_tsvdGram_pinv_le`,
  `tsvdGram_eq_mul_cfc_ite`, `tsvdGram_pinv_sub_norm_le`: spectral-cutoff properties and explicit
  Lipschitz perturbation bound for the TSVD-regularized Gram pseudoinverse.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix A.2, `thm:Weyl` and `eq:Weyl-Perturb` (L1384–1390): `weyl_eigenvalue_perturbation`,
    `tendsto_eigenvalues₀_of_tendsto`.
  * Appendix A.2, `thm:Eigenvector` and `eq:eig_ortho` (L1398–1410):
    `hermitian_spectralProj_mul_norm_le_div`, `hermitian_spectralProj_mul_norm_le`.
  * Appendix B.1, `eq:Gamma_dot` (L826–834), `L1451–1500`, and `eq:genInvApp` (L1493):
    `tsvdGram_isHermitian`, `tsvdGram_eq_zero_of_opNorm_le`, `tsvdGram_eq_zero_of_opNorm_lt`,
    `l2_opNorm_tsvdGram_pinv_le`, `tsvdGram_eq_mul_cfc_ite`, `tsvdGram_pinv_sub_norm_le`,
    `tsvdGram_pinv_sub_norm_le_six_div`.
  * Appendix B.5, `L2003–2011`: `colSpaceProj_smul_of_ne_zero`, `colSpaceProj_mul_isUnit_right`,
    `continuousAt_colSpaceProj_of_rank_eq`, `continuousAt_orthAnnihilator_of_rank_eq`.

-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2507_01167

/-! ### 1. Weyl's Eigenvalue Perturbation Inequality (`thm:Weyl`, `eq:Weyl-Perturb`) -/

section WeylPerturbation

variable {d_γ : ℕ}

/-- Weyl's perturbation inequality for decreasingly ordered eigenvalues of real Hermitian
matrices: each corresponding eigenvalue pair differs in absolute value by at most the Euclidean
operator norm of the matrix difference. -/
theorem weyl_eigenvalue_perturbation {A B : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin (Fintype.card (Fin d_γ))) :
    |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB j

/-- Convergence of real Hermitian matrices in Euclidean operator norm implies convergence of each
decreasingly ordered eigenvalue. -/
theorem tendsto_eigenvalues₀_of_tendsto {ι : Type*} {l : Filter ι}
    {A_seq : ι → Matrix (Fin d_γ) (Fin d_γ) ℝ} {A : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hAn : ∀ n, (A_seq n).IsHermitian) (hA : A.IsHermitian)
    (hconv : Tendsto (fun n ↦ ‖A_seq n - A‖) l (𝓝 0))
    (j : Fin (Fintype.card (Fin d_γ))) :
    Tendsto (fun n ↦ (hAn n).eigenvalues₀ j) l (𝓝 (hA.eigenvalues₀ j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hconv
  simpa only [Real.norm_eq_abs] using weyl_eigenvalue_perturbation (hAn n) hA j

end WeylPerturbation

/-! ### 2. Davis–Kahan Spectral Projection Perturbation (`thm:Eigenvector`, `eq:eig_ortho`) -/

section DavisKahan

variable {d_γ : ℕ}

private lemma spectralProj_comp_norm_le_of_ordered_gap
    {M₁ M₂ : Matrix (Fin d_γ) (Fin d_γ) ℝ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    {L₁ L₂ : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ L₁, ∀ y ∈ L₂, x + δ ≤ y) :
    ‖(Module.End.pointSpectralSubspace (toEuclideanLin M₁) L₁).starProjection ∘L
        (Module.End.pointSpectralSubspace (toEuclideanLin M₂) L₂).starProjection‖ ≤
      ‖M₁ - M₂‖ / δ := by
  let T₁ := toEuclideanCLM (𝕜 := ℝ) M₁
  let T₂ := toEuclideanCLM (𝕜 := ℝ) M₂
  let U₁ := Module.End.pointSpectralSubspace (toEuclideanLin M₁) L₁
  let U₂ := Module.End.pointSpectralSubspace (toEuclideanLin M₂) L₂
  by_cases hL₁ : L₁.Nonempty
  · by_cases hL₂ : L₂.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hL₂
      have hbdd₁ : BddAbove L₁ := ⟨y₀ - δ, fun x hx ↦ by linarith [hsep x hx y₀ hy₀]⟩
      let c := sSup L₁
      have hsub₁ : L₁ ⊆ Set.Iic c := fun x hx ↦ le_csSup hbdd₁ hx
      have hsub₂ : L₂ ⊆ Set.Ici (c + δ) := by
        intro y hy
        rw [Set.mem_Ici]
        have hle : c ≤ y - δ := csSup_le hL₁ fun x hx ↦ by linarith [hsep x hx y hy]
        linarith
      have hsym₁ : (T₁ : EuclideanSpace ℝ (Fin d_γ) →ₗ[ℝ] _).IsSymmetric := by
        dsimp only [T₁]
        rw [coe_toEuclideanCLM_eq_toEuclideanLin]
        exact isSymmetric_toEuclideanLin_iff.mpr hM₁
      have hsym₂ : (T₂ : EuclideanSpace ℝ (Fin d_γ) →ₗ[ℝ] _).IsSymmetric := by
        dsimp only [T₂]
        rw [coe_toEuclideanCLM_eq_toEuclideanLin]
        exact isSymmetric_toEuclideanLin_iff.mpr hM₂
      have hinv₁ : ∀ x ∈ U₁, T₁ x ∈ U₁ := fun x hx ↦
        (Module.End.map_pointSpectralSubspace_le (A := toEuclideanLin M₁) (Ω := L₁))
          (Submodule.mem_map_of_mem hx)
      have hinv₂ : ∀ x ∈ U₂, T₂ x ∈ U₂ := fun x hx ↦
        (Module.End.map_pointSpectralSubspace_le (A := toEuclideanLin M₂) (Ω := L₂))
          (Submodule.mem_map_of_mem hx)
      have hq₁ : ∀ x ∈ U₁, RCLike.re ⟪T₁ x, x⟫_ℝ ≤ c * ‖x‖ ^ 2 := fun x hx ↦ by
        have hspec₁ := (Module.End.pointSpectrumIn_pointSpectralSubspace
          (toEuclideanLin M₁) L₁).mono le_rfl hsub₁
        have h := hsym₁.re_inner_apply_self_le_of_pointSpectrumIn hinv₁ hspec₁ hx
        simpa only [T₁, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_apply] using h
      have hq₂ : ∀ x ∈ U₂, (c + δ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪T₂ x, x⟫_ℝ := fun x hx ↦ by
        have hspec₂ := (Module.End.pointSpectrumIn_pointSpectralSubspace
          (toEuclideanLin M₂) L₂).mono le_rfl hsub₂
        have h := hsym₂.le_re_inner_apply_self_of_pointSpectrumIn hinv₂ hspec₂ hx
        simpa only [T₂, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_apply] using h
      have hdk := U₂.norm_starProjection_comp_starProjection_le_norm_sub_div U₁
        hsym₁ hinv₂ hinv₁ hδ hq₂ hq₁
      simpa only [T₁, T₂, ← map_sub, l2_opNorm_toEuclideanCLM] using hdk
    · rw [Set.not_nonempty_iff_eq_empty.mp hL₂]
      simp only [Module.End.pointSpectralSubspace_empty, Submodule.starProjection_bot,
        comp_zero, norm_zero]
      exact div_nonneg (norm_nonneg _) hδ.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hL₁]
    simp only [Module.End.pointSpectralSubspace_empty, Submodule.starProjection_bot,
      zero_comp, norm_zero]
    exact div_nonneg (norm_nonneg _) hδ.le

/-- Directed Davis–Kahan bound with constant `1 / δ` for orthogonal projections onto separated
real spectral sets of real Hermitian matrices. -/
theorem hermitian_spectralProj_mul_norm_le_div
    {A_n A : Matrix (Fin d_γ) (Fin d_γ) ℝ} (hA_n : A_n.IsHermitian) (hA : A.IsHermitian)
    {L₁ L₂ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : (∀ x ∈ L₁, ∀ y ∈ L₂, y + δ ≤ x) ∨ (∀ x ∈ L₁, ∀ y ∈ L₂, x + δ ≤ y)) :
    ‖(Module.End.pointSpectralSubspace (toEuclideanLin A_n) L₁).starProjection ∘L
        (Module.End.pointSpectralSubspace (toEuclideanLin A) L₂).starProjection‖ ≤
      ‖A_n - A‖ / δ := by
  let P₁ := (Module.End.pointSpectralSubspace (toEuclideanLin A_n) L₁).starProjection
  let P₂ := (Module.End.pointSpectralSubspace (toEuclideanLin A) L₂).starProjection
  rcases hsep with hhi | hlo
  · have hadj : (P₁ ∘L P₂).adjoint = P₂ ∘L P₁ := by
      rw [ContinuousLinearMap.adjoint_comp,
        IsSelfAdjoint.adjoint_eq (isSelfAdjoint_starProjection _),
        IsSelfAdjoint.adjoint_eq (isSelfAdjoint_starProjection _)]
    have hnorm : ‖P₁ ∘L P₂‖ = ‖P₂ ∘L P₁‖ := by
      rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
    rw [hnorm, norm_sub_rev]
    exact spectralProj_comp_norm_le_of_ordered_gap hA hA_n hδ fun y hy x hx ↦ hhi x hx y hy
  · exact spectralProj_comp_norm_le_of_ordered_gap hA_n hA hδ hlo

/-- Davis–Kahan spectral projection bound (`thm:Eigenvector`, `eq:eig_ortho`, Bhatia 1996 Thm
VII.3.2) with factor `π / (2 * δ)` for arbitrary subsets `L₁, L₂ ⊆ ℝ` separated by
`δ ≤ |x - y|` (`dist(L₁, L₂) ≥ δ > 0`), without any interval-ordering assumption. -/
theorem hermitian_spectralProj_mul_norm_le
    {A_n A : Matrix (Fin d_γ) (Fin d_γ) ℝ} (hA_n : A_n.IsHermitian) (hA : A.IsHermitian)
    {L₁ L₂ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ L₁, ∀ y ∈ L₂, δ ≤ |x - y|) :
    ‖(Module.End.pointSpectralSubspace (toEuclideanLin A_n) L₁).starProjection ∘L
        (Module.End.pointSpectralSubspace (toEuclideanLin A) L₂).starProjection‖ ≤
      (Real.pi / (2 * δ)) * ‖A_n - A‖ := by
  let E := EuclideanSpace ℝ (Fin d_γ)
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ E E
  let T_n := toEuclideanCLM (𝕜 := ℝ) A_n
  let T := toEuclideanCLM (𝕜 := ℝ) A
  let U : Submodule ℝ E := Module.End.pointSpectralSubspace (toEuclideanLin A) L₂
  let W : Submodule ℝ E := Module.End.pointSpectralSubspace (toEuclideanLin A_n) L₁
  let V : Submodule ℝ E := Wᗮ
  have hsym_n : (T_n : E →ₗ[ℝ] E).IsSymmetric := by
    dsimp only [T_n]
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr hA_n
  have hsym : (T : E →ₗ[ℝ] E).IsSymmetric := by
    dsimp only [T]
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr hA
  have hU : ∀ x ∈ U, T x ∈ U := fun x hx ↦
    (Module.End.map_pointSpectralSubspace_le (A := toEuclideanLin A) (Ω := L₂))
      (Submodule.mem_map_of_mem hx)
  have hV : ∀ x ∈ V, T_n x ∈ V := by
    have hW : ∀ x ∈ W, T_n x ∈ W := fun x hx ↦
      (Module.End.map_pointSpectralSubspace_le (A := toEuclideanLin A_n) (Ω := L₁))
        (Submodule.mem_map_of_mem hx)
    exact fun x hx ↦ hsym_n.orthogonalComplement_mem_invtSubmodule (p := W) hW hx
  have hV_perp : Vᗮ = W := by
    dsimp only [V]
    exact Submodule.orthogonal_orthogonal W
  have hpoint : Module.End.PointSpectraSeparated
      (T : E →ₗ[ℝ] E) U (T_n : E →ₗ[ℝ] E) Vᗮ δ := by
    rw [hV_perp]
    dsimp only [T, T_n, U, W]
    rw [coe_toEuclideanCLM_eq_toEuclideanLin, coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Module.End.pointSpectraSeparated_pointSpectralSubspace
      (toEuclideanLin A) (toEuclideanLin A_n) fun y hy x hx ↦ abs_sub_comm x y ▸ hsep x hx y hy
  open TauCeti.UnitarilyInvariantSeminorm in
  have hdk :=
    mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub
      N hsym hsym_n hU hV hpoint
  have hN_lhs : N (Vᗮ.starProjection ∘L U.starProjection) =
      ‖Vᗮ.starProjection ∘L U.starProjection‖ := by
    dsimp only [N]
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
    simp only [LinearMap.toContinuousLinearMap_coe]
  have hN_rhs : N (T_n - T) = ‖A_n - A‖ := by
    dsimp only [N, T_n, T]
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
    simp only [← ContinuousLinearMap.toLinearMap_sub, LinearMap.toContinuousLinearMap_coe]
    rw [← map_sub (toEuclideanCLM (𝕜 := ℝ)) A_n A, l2_opNorm_toEuclideanCLM]
  have hproj_apply : ∀ x : E, Vᗮ.starProjection x = W.starProjection x := fun x ↦ by
    let y : E := Vᗮ.starProjection x
    have hmem : y ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ x
    rw [hV_perp] at hmem
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := W) hmem fun w hw ↦ ?_).symm
    rw [← hV_perp] at hw
    exact (Submodule.mem_orthogonal' Vᗮ (x - y)).mp (Submodule.sub_starProjection_mem_orthogonal x)
      w hw
  have hV_eq : Vᗮ.starProjection ∘L U.starProjection = W.starProjection ∘L U.starProjection :=
    ContinuousLinearMap.ext fun x ↦ hproj_apply (U.starProjection x)
  have hdk' : δ * ‖W.starProjection ∘L U.starProjection‖ ≤ (Real.pi / 2) * ‖A_n - A‖ := by
    have hdk0 : δ * ‖Vᗮ.starProjection ∘L U.starProjection‖ ≤ (Real.pi / 2) * ‖A_n - A‖ := by
      simpa only [← hN_lhs, ← hN_rhs] using hdk
    simpa only [hV_eq] using hdk0
  calc ‖W.starProjection ∘L U.starProjection‖
      ≤ ((Real.pi / 2) * ‖A_n - A‖) / δ := (le_div_iff₀' hδ).mpr hdk'
    _ = (Real.pi / (2 * δ)) * ‖A_n - A‖ := by ring

end DavisKahan

/-! ### 3. Orthogonal Projector Algebra, Invariance, and Continuity -/

section OrthogonalProjectors

variable {d d_γ : ℕ}

private lemma isHermitian_transpose_mul_self_real (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    (Aᵀ * A).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A

private lemma mul_gram_hermitianRangeProj_eq (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    A * (Aᵀ * A).hermitianRangeProj = A := by
  have hG := isHermitian_transpose_mul_self_real A
  suffices hzero : (A * (1 - (Aᵀ * A).hermitianRangeProj)).toEuclideanLin = 0 by
    have hm : A * (1 - (Aᵀ * A).hermitianRangeProj) = 0 :=
      toEuclideanLin.injective (by simpa using hzero)
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hm
    exact hm.symm
  ext x i
  rw [LinearMap.zero_apply]
  let y := (1 - (Aᵀ * A).hermitianRangeProj).toEuclideanLin x
  have hlin : (A * (1 - (Aᵀ * A).hermitianRangeProj)).toEuclideanLin x = A.toEuclideanLin y := by
    simp [y, toLpLin_mul_same]
  have hGy : (Aᵀ * A).toEuclideanLin y = 0 := by
    have hm : (Aᵀ * A) * (1 - (Aᵀ * A).hermitianRangeProj) = 0 := by
      rw [mul_sub, mul_one, mul_hermitianRangeProj_eq hG, sub_self]
    have hcomp : (Aᵀ * A).toEuclideanLin y =
        ((Aᵀ * A) * (1 - (Aᵀ * A).hermitianRangeProj)).toEuclideanLin x := by
      simp [y, toLpLin_mul_same]
    rw [hcomp, hm, map_zero, LinearMap.zero_apply]
  have hnorm : ‖A.toEuclideanLin y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hinn := inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) A (1 : Matrix (Fin d) (Fin d) ℝ) y
    rw [toLpLin_one, LinearMap.id_apply, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_one, hGy, inner_zero_right] at hinn
    exact hinn
  have hAy : A.toEuclideanLin y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [hlin, hAy]

/-- Right-absorption of `A` by its column-space projector: `colSpaceProj A * A = A`. -/
@[simp]
theorem colSpaceProj_mul_self (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    colSpaceProj A * A = A := by
  calc colSpaceProj A * A
      = A * ((Aᵀ * A).hermitianPseudoInverse * (Aᵀ * A)) := by
          simp only [colSpaceProj_def, Matrix.mul_assoc]
    _ = A * (Aᵀ * A).hermitianRangeProj := by
          rw [hermitianRangeProj_def, ((Aᵀ * A).commute_hermitianPseudoInverse).eq]
    _ = A := mul_gram_hermitianRangeProj_eq A

/-- The column-space projector `colSpaceProj A` is symmetric / Hermitian. -/
theorem colSpaceProj_isHermitian (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    (colSpaceProj A).IsHermitian := by
  rw [colSpaceProj_def, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, transpose_transpose,
    ← conjTranspose_eq_transpose_of_trivial ((Aᵀ * A).hermitianPseudoInverse),
    (isHermitian_hermitianPseudoInverse (Aᵀ * A)).eq, Matrix.mul_assoc]

/-- Left-absorption of `Aᵀ` by `colSpaceProj A`: `Aᵀ * colSpaceProj A = Aᵀ`. -/
@[simp]
theorem transpose_mul_colSpaceProj (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    Aᵀ * colSpaceProj A = Aᵀ := by
  have h := congrArg Matrix.transpose (colSpaceProj_mul_self A)
  rwa [transpose_mul, ← conjTranspose_eq_transpose_of_trivial (colSpaceProj A),
    (colSpaceProj_isHermitian A).eq] at h

/-- The column-space projector `colSpaceProj A` is idempotent. -/
@[simp]
theorem colSpaceProj_idempotent (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    colSpaceProj A * colSpaceProj A = colSpaceProj A := by
  calc colSpaceProj A * colSpaceProj A
      = (colSpaceProj A * A) * (Aᵀ * A).hermitianPseudoInverse * Aᵀ := by
          simp only [colSpaceProj_def, Matrix.mul_assoc]
    _ = colSpaceProj A := by rw [colSpaceProj_mul_self, colSpaceProj_def]

/-- The orthogonal complement projector `orthAnnihilator A = 1 - colSpaceProj A` is Hermitian. -/
theorem orthAnnihilator_isHermitian (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    (orthAnnihilator A).IsHermitian := by
  rw [orthAnnihilator_def]
  exact isHermitian_one.sub (colSpaceProj_isHermitian A)

/-- Complementary decomposition `colSpaceProj A + orthAnnihilator A = 1`. -/
@[simp]
theorem colSpaceProj_add_orthAnnihilator (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    colSpaceProj A + orthAnnihilator A = 1 := by
  rw [orthAnnihilator_def, add_sub_cancel]

/-- Orthogonality of `colSpaceProj A` and `orthAnnihilator A` on the right. -/
@[simp]
theorem colSpaceProj_mul_orthAnnihilator (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    colSpaceProj A * orthAnnihilator A = 0 := by
  rw [orthAnnihilator_def, mul_sub, mul_one, colSpaceProj_idempotent, sub_self]

/-- Orthogonality of `orthAnnihilator A` and `colSpaceProj A` on the left. -/
@[simp]
theorem orthAnnihilator_mul_colSpaceProj (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    orthAnnihilator A * colSpaceProj A = 0 := by
  rw [orthAnnihilator_def, sub_mul, one_mul, colSpaceProj_idempotent, sub_self]

/-- The orthogonal complement projector `orthAnnihilator A` is idempotent. -/
@[simp]
theorem orthAnnihilator_idempotent (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    orthAnnihilator A * orthAnnihilator A = orthAnnihilator A := by
  rw [orthAnnihilator_def, mul_sub, mul_one, ← orthAnnihilator_def,
    orthAnnihilator_mul_colSpaceProj, sub_zero]

/-- `orthAnnihilator A` annihilates the columns of `A`: `orthAnnihilator A * A = 0`. -/
@[simp]
theorem orthAnnihilator_mul_self (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    orthAnnihilator A * A = 0 := by
  rw [orthAnnihilator_def, Matrix.sub_mul, Matrix.one_mul, colSpaceProj_mul_self, sub_self]

/-- `Aᵀ * orthAnnihilator A = 0`. -/
@[simp]
theorem transpose_mul_orthAnnihilator (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    Aᵀ * orthAnnihilator A = 0 := by
  rw [orthAnnihilator_def, Matrix.mul_sub, Matrix.mul_one, transpose_mul_colSpaceProj, sub_self]

private lemma hermitianRangeProj_of_isHermitian_idempotent {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (hidem : P * P = P) :
    P.hermitianRangeProj = P := by
  have hpinv : P = P.hermitianPseudoInverse :=
    eq_hermitianPseudoInverse_of_penrose hP (by rw [hidem, hidem]) (by rw [hidem, hidem])
      (by rwa [hidem]) (by rwa [hidem])
  rw [hermitianRangeProj_def, ← hpinv, hidem]

private lemma range_toEuclideanLin_colSpaceProj (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    LinearMap.range (colSpaceProj A).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨((Aᵀ * A).hermitianPseudoInverse * Aᵀ).toEuclideanLin x, ?_⟩
    simp [colSpaceProj_def, Matrix.mul_assoc, toLpLin_mul_same]
  · rintro _ ⟨x, rfl⟩
    refine ⟨A.toEuclideanLin x, ?_⟩
    have h := congrArg (fun M ↦ M.toEuclideanLin x) (colSpaceProj_mul_self A)
    rwa [toLpLin_mul_same] at h

/-- Two matrices over `ℝ` have equal column-space projectors if and only if they have the same
Euclidean column space. -/
theorem colSpaceProj_eq_iff_range_eq {A B : Matrix (Fin d) (Fin d_γ) ℝ} :
    colSpaceProj A = colSpaceProj B ↔
      LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  rw [← hermitianRangeProj_of_isHermitian_idempotent (colSpaceProj_isHermitian A)
      (colSpaceProj_idempotent A),
    ← hermitianRangeProj_of_isHermitian_idempotent (colSpaceProj_isHermitian B)
      (colSpaceProj_idempotent B),
    (colSpaceProj_isHermitian A).hermitianRangeProj_eq_iff_range_eq (colSpaceProj_isHermitian B),
    range_toEuclideanLin_colSpaceProj, range_toEuclideanLin_colSpaceProj]

/-- Nonzero scalar multiplication preserves the column-space projector `colSpaceProj`. -/
theorem colSpaceProj_smul_of_ne_zero {A : Matrix (Fin d) (Fin d_γ) ℝ} {c : ℝ} (hc : c ≠ 0) :
    colSpaceProj (c • A) = colSpaceProj A := by
  rw [colSpaceProj_eq_iff_range_eq]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨c • x, by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨c⁻¹ • x, by simp [smul_smul, inv_mul_cancel₀ hc]⟩

/-- Nonzero scalar multiplication preserves the orthogonal complement projector
`orthAnnihilator`. -/
theorem orthAnnihilator_smul_of_ne_zero {A : Matrix (Fin d) (Fin d_γ) ℝ} {c : ℝ} (hc : c ≠ 0) :
    orthAnnihilator (c • A) = orthAnnihilator A := by
  rw [orthAnnihilator_def, orthAnnihilator_def, colSpaceProj_smul_of_ne_zero hc]

/-- Right multiplication by an invertible square matrix preserves the column-space projector
`colSpaceProj`. -/
theorem colSpaceProj_mul_isUnit_right (A : Matrix (Fin d) (Fin d_γ) ℝ)
    {R : Matrix (Fin d_γ) (Fin d_γ) ℝ} (hR : IsUnit R) :
    colSpaceProj (A * R) = colSpaceProj A := by
  rw [colSpaceProj_eq_iff_range_eq]
  obtain ⟨u, rfl⟩ := hR
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨(u : Matrix (Fin d_γ) (Fin d_γ) ℝ).toEuclideanLin x, by simp [toLpLin_mul_same]⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨((↑u⁻¹ : Matrix (Fin d_γ) (Fin d_γ) ℝ)).toEuclideanLin x, ?_⟩
    have hmul : (A * (u : Matrix (Fin d_γ) (Fin d_γ) ℝ)) *
        (↑u⁻¹ : Matrix (Fin d_γ) (Fin d_γ) ℝ) = A := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have h := congrArg (fun M ↦ M.toEuclideanLin x) hmul
    rwa [toLpLin_mul_same] at h

/-- Right multiplication by an invertible square matrix preserves `orthAnnihilator`. -/
theorem orthAnnihilator_mul_isUnit_right (A : Matrix (Fin d) (Fin d_γ) ℝ)
    {R : Matrix (Fin d_γ) (Fin d_γ) ℝ} (hR : IsUnit R) :
    orthAnnihilator (A * R) = orthAnnihilator A := by
  rw [orthAnnihilator_def, orthAnnihilator_def, colSpaceProj_mul_isUnit_right A hR]

private lemma posDef_transpose_mul_self_of_mulVec_injective {A : Matrix (Fin d) (Fin d_γ) ℝ}
    (hA : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_transpose_mul_self_real A, fun x hx ↦ ?_⟩
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hA (h0.trans (mulVec_zero A).symm))
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hAx

/-- When `A` has full column rank (`Function.Injective A.mulVec`), its column-space projector
equals the classical projection formula `A * (Aᵀ * A)⁻¹ * Aᵀ`. -/
theorem colSpaceProj_eq_of_mulVec_injective {A : Matrix (Fin d) (Fin d_γ) ℝ}
    (hA : Function.Injective A.mulVec) :
    colSpaceProj A = A * (Aᵀ * A)⁻¹ * Aᵀ := by
  rw [colSpaceProj_def, hermitianPseudoInverse_of_posDef
    (posDef_transpose_mul_self_of_mulVec_injective hA)]

/-- Continuity of the column-space projector `colSpaceProj` at any matrix `A` with full column
rank (`Function.Injective A.mulVec`). -/
theorem continuousAt_colSpaceProj_of_rank_eq {A : Matrix (Fin d) (Fin d_γ) ℝ}
    (hA : Function.Injective A.mulVec) :
    ContinuousAt colSpaceProj A := by
  rcases isEmpty_or_nonempty (Fin d_γ) with hemp | hne
  · have hconst : colSpaceProj = fun (_ : Matrix (Fin d) (Fin d_γ) ℝ) ↦
        (0 : Matrix (Fin d) (Fin d) ℝ) := by
      ext B i j
      simp [colSpaceProj_def, Matrix.mul_apply]
    rw [hconst]
    exact continuousAt_const
  · let G : Matrix (Fin d) (Fin d_γ) ℝ → Matrix (Fin d_γ) (Fin d_γ) ℝ := fun B ↦ Bᵀ * B
    have hG_cont : Continuous G := continuous_id.matrix_transpose.matrix_mul continuous_id
    have hGA : (G A).PosDef := posDef_transpose_mul_self_of_mulVec_injective hA
    let lam := hGA.isHermitian.minEigenvalue
    have hlam : 0 < lam := hGA.minEigenvalue_pos
    have hdist_cont : Continuous (fun B ↦ ‖G A - G B‖) := (continuous_const.sub hG_cont).norm
    have hdist_tendsto : Tendsto (fun B ↦ ‖G A - G B‖) (𝓝 A) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hdist_cont.continuousAt (x := A)).tendsto
    have hev : ∀ᶠ B in 𝓝 A, ‖G A - G B‖ ≤ (1 / 2 : ℝ) * lam :=
      hdist_tendsto.eventually (ge_mem_nhds (by positivity))
    have hpinv_tendsto : Tendsto (fun B ↦ (G B).hermitianPseudoInverse) (𝓝 A)
        (𝓝 (G A).hermitianPseudoInverse) := by
      rw [hermitianPseudoInverse_of_posDef hGA]
      have hinv_tendsto : Tendsto (fun B ↦ (G B)⁻¹) (𝓝 A) (𝓝 (G A)⁻¹) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hev.mono fun B hB ↦ hGA.l2_opNorm_inv_sub_inv_le
            (isHermitian_transpose_mul_self_real B) (by norm_num) hB)
          (by simpa only [zero_div] using
            hdist_tendsto.div_const ((1 - (1 / 2 : ℝ)) * lam ^ 2))
      exact hinv_tendsto.congr' (hev.mono fun B hB ↦ (hermitianPseudoInverse_of_posDef
        (hGA.posDef_of_l2_opNorm_sub_le (isHermitian_transpose_mul_self_real B)
          (by norm_num) hB)).symm)
    let sandwich : Matrix (Fin d) (Fin d_γ) ℝ × Matrix (Fin d_γ) (Fin d_γ) ℝ →
        Matrix (Fin d) (Fin d) ℝ := fun p ↦ p.1 * p.2 * p.1ᵀ
    have hsand_cont : Continuous sandwich :=
      (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose
    change Tendsto (fun B ↦ sandwich (B, (G B).hermitianPseudoInverse)) (𝓝 A)
      (𝓝 (sandwich (A, (G A).hermitianPseudoInverse)))
    exact hsand_cont.continuousAt.tendsto.comp (continuousAt_id.tendsto.prodMk_nhds hpinv_tendsto)

/-- Continuity of the orthogonal complement projector `orthAnnihilator` at any matrix `A` with
full column rank (`Function.Injective A.mulVec`). -/
theorem continuousAt_orthAnnihilator_of_rank_eq {A : Matrix (Fin d) (Fin d_γ) ℝ}
    (hA : Function.Injective A.mulVec) :
    ContinuousAt orthAnnihilator A := by
  change ContinuousAt (fun B ↦ 1 - colSpaceProj B) A
  exact continuousAt_const.sub (continuousAt_colSpaceProj_of_rank_eq hA)

end OrthogonalProjectors

/-! ### 4. TSVD Gram Regularization and Pseudoinverse Perturbation Bounds (`eq:genInvApp`) -/

section TSVDGramBounds

variable {d_γ : ℕ}

private lemma l2_opNorm_cfc_le_of_eigenvalues_le {H : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hH : H.IsHermitian) {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ i : Fin d_γ, |f (hH.eigenvalues i)| ≤ K) :
    ‖cfc f H‖ ≤ K := by
  rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hK).2 fun j ↦ ?_
  simpa only [Function.comp_apply, RCLike.norm_ofReal] using hf j

/-- The eigenvalue-thresholded TSVD Gram matrix `tsvdGram Γhat ε` is always Hermitian. -/
theorem tsvdGram_isHermitian (Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ) (ε : ℝ) :
    (tsvdGram Γhat ε).IsHermitian := by
  rw [tsvdGram_def]
  exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- When the threshold `ε` is nonnegative, `tsvdGram Γhat ε` is positive semidefinite. -/
theorem tsvdGram_posSemidef (Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) : (tsvdGram Γhat ε).PosSemidef := by
  rw [tsvdGram_def, ← nonneg_iff_posSemidef]
  refine cfc_nonneg fun x _ ↦ ?_
  split_ifs with hx
  · linarith
  · exact le_rfl

/-- If `Γhat` is Hermitian with Euclidean operator norm at most `ε`, every eigenvalue lies at or
below the strict cutoff `ε`, so `tsvdGram Γhat ε = 0`. -/
theorem tsvdGram_eq_zero_of_opNorm_le {Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓhat : Γhat.IsHermitian) {ε : ℝ} (hnorm : ‖Γhat‖ ≤ ε) :
    tsvdGram Γhat ε = 0 := by
  rw [tsvdGram_def]
  have hcongr : cfc (fun x : ℝ ↦ if ε < x then x else 0) Γhat = cfc (0 : ℝ → ℝ) Γhat := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hΓhat.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    have hle : hΓhat.eigenvalues j ≤ ε :=
      (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.le.trans <|
        (norm_le_pi_norm hΓhat.eigenvalues j).trans <|
          hΓhat.l2_opNorm_eq_norm_eigenvalues.symm.le.trans hnorm
    simp [not_lt.mpr hle]
  rw [hcongr, cfc_zero ℝ Γhat]

/-- If `Γhat` is Hermitian with Euclidean operator norm strictly below `ε`,
`tsvdGram Γhat ε = 0`. -/
theorem tsvdGram_eq_zero_of_opNorm_lt {Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓhat : Γhat.IsHermitian) {ε : ℝ} (hnorm : ‖Γhat‖ < ε) :
    tsvdGram Γhat ε = 0 :=
  tsvdGram_eq_zero_of_opNorm_le hΓhat hnorm.le

/-- Factorization of `tsvdGram Γhat ε` for Hermitian `Γhat` as the product of `Γhat` with its
spectral indicator projector above `ε`. -/
theorem tsvdGram_eq_mul_cfc_ite {Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓhat : Γhat.IsHermitian) (ε : ℝ) :
    tsvdGram Γhat ε = Γhat * cfc (fun x : ℝ ↦ if ε < x then (1 : ℝ) else 0) Γhat := by
  rw [tsvdGram_def, hΓhat.mul_cfc]
  exact cfc_congr fun x _ ↦ by split_ifs <;> simp

/-- Functional-calculus representation of `(tsvdGram Γhat ε).hermitianPseudoInverse` for
nonnegative threshold `ε`. -/
theorem tsvdGram_hermitianPseudoInverse_eq (Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (tsvdGram Γhat ε).hermitianPseudoInverse =
      cfc (fun x : ℝ ↦ if ε < x then x⁻¹ else 0) Γhat := by
  let D := cfc (fun x : ℝ ↦ if ε < x then x⁻¹ else 0) Γhat
  have hBD : tsvdGram Γhat ε * D = cfc (fun x : ℝ ↦ if ε < x then (1 : ℝ) else 0) Γhat := by
    dsimp only [D]
    rw [tsvdGram_def, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    split_ifs with hx
    · exact mul_inv_cancel₀ (by linarith)
    · simp
  have hDB : D * tsvdGram Γhat ε = cfc (fun x : ℝ ↦ if ε < x then (1 : ℝ) else 0) Γhat := by
    dsimp only [D]
    rw [tsvdGram_def, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    split_ifs with hx
    · exact inv_mul_cancel₀ (by linarith)
    · simp
  symm
  refine eq_hermitianPseudoInverse_of_penrose (tsvdGram_isHermitian Γhat ε) ?_ ?_ ?_ ?_
  · rw [hBD, tsvdGram_def, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by split_ifs <;> simp
  · rw [hDB, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by split_ifs <;> simp
  · rw [hBD]; exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  · rw [hDB]; exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- Operator-norm bound `‖(tsvdGram Γhat ε).hermitianPseudoInverse‖ ≤ ε⁻¹` for Hermitian `Γhat`
and positive cutoff `ε > 0`. -/
theorem l2_opNorm_tsvdGram_pinv_le {Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓhat : Γhat.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ‖(tsvdGram Γhat ε).hermitianPseudoInverse‖ ≤ ε⁻¹ := by
  rw [tsvdGram_hermitianPseudoInverse_eq Γhat hε.le]
  refine l2_opNorm_cfc_le_of_eigenvalues_le hΓhat (inv_nonneg.mpr hε.le) fun i ↦ ?_
  split_ifs with hi
  · rw [abs_of_pos (inv_pos.mpr (hε.trans hi))]
    exact inv_anti₀ hε hi.le
  · rw [abs_zero]
    exact inv_nonneg.mpr hε.le

private lemma inner_hermitian_idempotent_compl {R : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hR : R.IsHermitian) (hidem : R * R = R) (x y : EuclideanSpace ℝ (Fin d_γ)) :
    ⟪R.toEuclideanLin x, (1 - R).toEuclideanLin y⟫_ℝ = 0 := by
  have hzero : Rᴴ * (1 - R) = 0 := by
    rw [hR.eq, mul_sub, mul_one, hidem, sub_self]
  have hadj := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℝ) R) x
    ((1 - R).toEuclideanLin y)
  rw [adjoint_toEuclideanCLM, toEuclideanCLM_apply, toEuclideanCLM_apply,
    ← LinearMap.comp_apply, ← toLpLin_mul_same, hzero, map_zero, LinearMap.zero_apply,
    inner_zero_right] at hadj
  exact hadj.symm

private lemma norm_sq_proj_add_compl {R : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hR : R.IsHermitian) (hidem : R * R = R) (u : EuclideanSpace ℝ (Fin d_γ)) :
    ‖R.toEuclideanLin u‖ ^ 2 + ‖(1 - R).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsum : R.toEuclideanLin u + (1 - R).toEuclideanLin u = u := by
    simp [sub_eq_add_neg]
  have hsq := norm_add_sq_real (R.toEuclideanLin u) ((1 - R).toEuclideanLin u)
  rw [hsum, inner_hermitian_idempotent_compl hR hidem u u, mul_zero, add_zero] at hsq
  exact hsq.symm

private lemma l2_opNorm_hermitian_idempotent_le_one {R : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hR : R.IsHermitian) (hidem : R * R = R) : ‖R‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, toEuclideanCLM_apply]
  have hle : ‖R.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [norm_sq_proj_add_compl hR hidem u, sq_nonneg ‖(1 - R).toEuclideanLin u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

private lemma l2_opNorm_proj_block_three_mul_le {P Q X Y Z : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q)
    {c : ℝ} (hc : 0 ≤ c) (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ 2 * c) (hZ : ‖Z‖ ≤ 2 * c) :
    ‖Q * (X * P + Y * (1 - P)) + (1 - Q) * (Z * P)‖ ≤ 3 * c := by
  have hQ1 : ‖Q‖ ≤ 1 := l2_opNorm_hermitian_idempotent_le_one hQ_herm hQ_idem
  have h1Q1 : ‖1 - Q‖ ≤ 1 := l2_opNorm_hermitian_idempotent_le_one
    (isHermitian_one.sub hQ_herm)
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hQ_idem, sub_self, sub_zero])
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [toEuclideanCLM_apply]
  set u₁ := P.toEuclideanLin u
  set u₂ := (1 - P).toEuclideanLin u
  have hu_sq : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = ‖u‖ ^ 2 := norm_sq_proj_add_compl hP_herm hP_idem u
  set v := X.toEuclideanLin u₁ + Y.toEuclideanLin u₂
  set z := Z.toEuclideanLin u₁
  have happ : (Q * (X * P + Y * (1 - P)) + (1 - Q) * (Z * P)).toEuclideanLin u =
      Q.toEuclideanLin v + (1 - Q).toEuclideanLin z := by
    simp [u₁, u₂, v, z, toLpLin_mul_same]
  rw [happ]
  have hpythQ : ‖Q.toEuclideanLin v + (1 - Q).toEuclideanLin z‖ ^ 2 =
      ‖Q.toEuclideanLin v‖ ^ 2 + ‖(1 - Q).toEuclideanLin z‖ ^ 2 := by
    have hsq := norm_add_sq_real (Q.toEuclideanLin v) ((1 - Q).toEuclideanLin z)
    rwa [inner_hermitian_idempotent_compl hQ_herm hQ_idem v z, mul_zero, add_zero] at hsq
  have hQv_le : ‖Q.toEuclideanLin v‖ ≤ c * ‖u₁‖ + 2 * c * ‖u₂‖ := by
    calc ‖Q.toEuclideanLin v‖
        ≤ ‖Q‖ * ‖v‖ := Q.l2_opNorm_mulVec v
      _ ≤ 1 * (‖X.toEuclideanLin u₁‖ + ‖Y.toEuclideanLin u₂‖) :=
          mul_le_mul hQ1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ ‖X‖ * ‖u₁‖ + ‖Y‖ * ‖u₂‖ := by
          rw [one_mul]; exact add_le_add (X.l2_opNorm_mulVec u₁) (Y.l2_opNorm_mulVec u₂)
      _ ≤ c * ‖u₁‖ + (2 * c) * ‖u₂‖ := by gcongr
      _ = c * ‖u₁‖ + 2 * c * ‖u₂‖ := by ring
  have hQz_le : ‖(1 - Q).toEuclideanLin z‖ ≤ 2 * c * ‖u₁‖ := by
    calc ‖(1 - Q).toEuclideanLin z‖
        ≤ ‖1 - Q‖ * ‖z‖ := (1 - Q).l2_opNorm_mulVec z
      _ ≤ 1 * (‖Z‖ * ‖u₁‖) :=
          mul_le_mul h1Q1 (Z.l2_opNorm_mulVec u₁) (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((2 * c) * ‖u₁‖) := by gcongr
      _ = 2 * c * ‖u₁‖ := by ring
  have hsq_bound : ‖Q.toEuclideanLin v + (1 - Q).toEuclideanLin z‖ ^ 2 ≤ (3 * c * ‖u‖) ^ 2 := by
    rw [hpythQ]
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hQv_le
    have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hQz_le
    calc ‖Q.toEuclideanLin v‖ ^ 2 + ‖(1 - Q).toEuclideanLin z‖ ^ 2
        ≤ (c * ‖u₁‖ + 2 * c * ‖u₂‖) ^ 2 + (2 * c * ‖u₁‖) ^ 2 := add_le_add h1 h2
      _ = (3 * c) ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) -
            c ^ 2 * ((2 * ‖u₁‖ - ‖u₂‖) ^ 2 + 4 * ‖u₂‖ ^ 2) := by ring
      _ ≤ (3 * c) ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
          nlinarith [sq_nonneg c, sq_nonneg (2 * ‖u₁‖ - ‖u₂‖), sq_nonneg ‖u₂‖]
      _ = (3 * c * ‖u‖) ^ 2 := by rw [hu_sq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound

private lemma tsvdGram_eigenvalue_dichotomy {Γ Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓ : Γ.IsHermitian) (hΓhat : Γhat.IsHermitian) {Δ_r ε : ℝ}
    (hΔ : 2 * ε ≤ Δ_r) (hspec : spectrum ℝ Γ ⊆ {0} ∪ Set.Ici Δ_r) (hpert : ‖Γ - Γhat‖ < ε) :
    (∀ i : Fin d_γ, ε < hΓhat.eigenvalues i → Δ_r - ‖Γ - Γhat‖ ≤ hΓhat.eigenvalues i) ∧
      (∀ i : Fin d_γ, ¬ ε < hΓhat.eigenvalues i → |hΓhat.eigenvalues i| ≤ ‖Γ - Γhat‖) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d_γ)))
  have heigΓ : ∀ k : Fin (Fintype.card (Fin d_γ)),
      hΓ.eigenvalues₀ k = 0 ∨ Δ_r ≤ hΓ.eigenvalues₀ k := fun k ↦ by
    have hmem : hΓ.eigenvalues (e k) ∈ spectrum ℝ Γ := hΓ.eigenvalues_mem_spectrum_real (e k)
    rw [hΓ.eigenvalues_apply_equivOfCardEq k] at hmem
    simpa only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici] using hspec hmem
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hk_eq : hΓhat.eigenvalues i = hΓhat.eigenvalues₀ (e.symm i) := by
      rw [← hΓhat.eigenvalues_apply_equivOfCardEq (e.symm i), Equiv.apply_symm_apply]
    have hweyl := abs_le.mp (weyl_eigenvalue_perturbation hΓ hΓhat (e.symm i))
    rcases heigΓ (e.symm i) with hk0 | hkΔ
    · exfalso; rw [hk0, zero_sub, neg_le] at hweyl; linarith [hk_eq, hweyl.1]
    · linarith [hk_eq, hweyl.2]
  · have hk_eq : hΓhat.eigenvalues i = hΓhat.eigenvalues₀ (e.symm i) := by
      rw [← hΓhat.eigenvalues_apply_equivOfCardEq (e.symm i), Equiv.apply_symm_apply]
    have hweyl := weyl_eigenvalue_perturbation hΓ hΓhat (e.symm i)
    rcases heigΓ (e.symm i) with hk0 | hkΔ
    · rwa [hk0, zero_sub, abs_neg, ← hk_eq] at hweyl
    · exfalso; linarith [(abs_le.mp hweyl).2, hk_eq]

/-- Explicit Lipschitz perturbation bound for the TSVD-regularized Gram pseudoinverse: when `Γ`
and `Γhat` are Hermitian, `spectrum ℝ Γ ⊆ {0} ∪ [Δ_r, ∞)` with `0 < ε` and `2 * ε ≤ Δ_r`, and
`‖Γ - Γhat‖ < ε`, the pseudoinverse error satisfies
`‖Γ⁺ - (tsvdGram Γhat ε)⁺‖ ≤ (3 / (Δ_r ^ 2 * (1 - ‖Γ - Γhat‖ / Δ_r))) * ‖Γ - Γhat‖`. -/
theorem tsvdGram_pinv_sub_norm_le {Γ Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓ : Γ.IsHermitian) (hΓhat : Γhat.IsHermitian) {Δ_r ε : ℝ}
    (hε : 0 < ε) (hΔ : 2 * ε ≤ Δ_r) (hspec : spectrum ℝ Γ ⊆ {0} ∪ Set.Ici Δ_r)
    (hpert : ‖Γ - Γhat‖ < ε) :
    ‖Γ.hermitianPseudoInverse - (tsvdGram Γhat ε).hermitianPseudoInverse‖ ≤
      (3 / (Δ_r ^ 2 * (1 - ‖Γ - Γhat‖ / Δ_r))) * ‖Γ - Γhat‖ := by
  have hΔ_pos : 0 < Δ_r := by linarith
  set δ := ‖Γ - Γhat‖
  have hδ_nonneg : 0 ≤ δ := norm_nonneg _
  set η := δ / Δ_r
  have hone_sub_gt : 1 / 2 < 1 - η := by
    have hη_lt : η < 1 / 2 := (div_lt_iff₀ hΔ_pos).mpr (by linarith)
    linarith
  have hone_sub_pos : 0 < 1 - η := by linarith
  have hgap_pos : 0 < Δ_r * (1 - η) := mul_pos hΔ_pos hone_sub_pos
  have hgap_eq : Δ_r * (1 - η) = Δ_r - δ := by dsimp [η]; field_simp [hΔ_pos.ne']
  obtain ⟨heig_above, heig_below⟩ := tsvdGram_eigenvalue_dichotomy hΓ hΓhat hΔ hspec hpert
  let Aplus := Γ.hermitianPseudoInverse
  let B := tsvdGram Γhat ε
  let Bplus := B.hermitianPseudoInverse
  let P := Γ.hermitianRangeProj
  let Q := cfc (fun x : ℝ ↦ if ε < x then (1 : ℝ) else 0) Γhat
  have hQ_herm : Q.IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    rw [← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by split_ifs <;> simp
  have h1Q_idem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hQ_idem, sub_self, sub_zero]
  have hQB_eq : Q * Γhat = B := by
    dsimp only [Q, B]; rw [tsvdGram_def, hΓhat.cfc_mul]
    exact cfc_congr fun x _ ↦ by split_ifs <;> simp
  have hBplus_cfc : Bplus = cfc (fun x : ℝ ↦ if ε < x then x⁻¹ else 0) Γhat :=
    tsvdGram_hermitianPseudoInverse_eq Γhat hε.le
  have hQBplus : Q * Bplus = Bplus := by
    dsimp only [Q]
    rw [hBplus_cfc, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by split_ifs <;> simp
  have hBplusQ : Bplus * Q = Bplus := by
    dsimp only [Q]
    rw [hBplus_cfc, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by split_ifs <;> simp
  have hBplusB : Bplus * B = Q := by
    dsimp only [B, Q]
    rw [hBplus_cfc, tsvdGram_def, ← cfc_mul _ _ Γhat (Γhat.finite_real_spectrum.continuousOn _)
      (Γhat.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    split_ifs with hx
    · exact inv_mul_cancel₀ (by linarith)
    · simp
  have hBplus_Γhat : Bplus * Γhat = Q := by rw [← hBplusQ, Matrix.mul_assoc, hQB_eq, hBplusB]
  have hAplusP : Aplus * P = Aplus := by
    dsimp only [Aplus, P]
    rw [hermitianRangeProj_def, ← Matrix.mul_assoc, hermitianPseudoInverse_mul_self_mul]
  have hPAplus : P * Aplus = Aplus := by
    dsimp only [Aplus, P]
    rw [hermitianRangeProj_def, (commute_hermitianPseudoInverse Γ).eq,
      hermitianPseudoInverse_mul_self_mul]
  have hΓ_compl : Γ * (1 - P) = 0 := by
    dsimp only [P]; rw [mul_sub, mul_one, mul_hermitianRangeProj_eq hΓ, sub_self]
  have hnorm_Aplus : ‖Aplus‖ ≤ Δ_r⁻¹ := by
    dsimp only [Aplus]; rw [hermitianPseudoInverse_def]
    refine l2_opNorm_cfc_le_of_eigenvalues_le hΓ (inv_nonneg.mpr hΔ_pos.le) fun i ↦ ?_
    rcases hspec (hΓ.eigenvalues_mem_spectrum_real i) with h0 | hge
    · simp only [Set.mem_singleton_iff.mp h0, GroupWithZero.inv_zero, abs_zero]
      exact inv_nonneg.mpr hΔ_pos.le
    · have hge' : Δ_r ≤ hΓ.eigenvalues i := hge
      rw [abs_of_pos (inv_pos.mpr (hΔ_pos.trans_le hge'))]; exact inv_anti₀ hΔ_pos hge'
  have hnorm_Bplus : ‖Bplus‖ ≤ (Δ_r * (1 - η))⁻¹ := by
    rw [hBplus_cfc]
    refine l2_opNorm_cfc_le_of_eigenvalues_le hΓhat (inv_nonneg.mpr hgap_pos.le) fun i ↦ ?_
    split_ifs with hi
    · have hge : Δ_r * (1 - η) ≤ hΓhat.eigenvalues i := hgap_eq ▸ heig_above i hi
      rw [abs_of_pos (inv_pos.mpr (hgap_pos.trans_le hge))]; exact inv_anti₀ hgap_pos hge
    · rw [abs_zero]; exact inv_nonneg.mpr hgap_pos.le
  have hnorm_complQ : ‖1 - Q‖ ≤ 1 :=
    l2_opNorm_hermitian_idempotent_le_one (isHermitian_one.sub hQ_herm) h1Q_idem
  have hnorm_complQ_Γhat : ‖(1 - Q) * Γhat‖ ≤ δ := by
    have h1Q : 1 - Q = cfc (fun x : ℝ ↦ if ε < x then (0 : ℝ) else 1) Γhat := by
      have hone : (1 : Matrix (Fin d_γ) (Fin d_γ) ℝ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) Γhat :=
        (cfc_const_one ℝ Γhat hΓhat.isSelfAdjoint).symm
      dsimp only [Q]; conv_lhs => arg 1; rw [hone]
      rw [← cfc_sub _ _ Γhat continuousOn_const (Γhat.finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun x _ ↦ by split_ifs <;> simp
    have hcfc_rem : (1 - Q) * Γhat = cfc (fun x : ℝ ↦ if ε < x then 0 else x) Γhat := by
      rw [h1Q, hΓhat.cfc_mul]; exact cfc_congr fun x _ ↦ by split_ifs <;> simp
    rw [hcfc_rem]
    refine l2_opNorm_cfc_le_of_eigenvalues_le hΓhat hδ_nonneg fun i ↦ ?_
    split_ifs with hi
    · rw [abs_zero]; exact hδ_nonneg
    · exact heig_below i hi
  let X := -(Bplus * (Γ - Γhat) * Aplus)
  let Y := (Bplus * Bplus) * (Γ - Γhat)
  let Z := (1 - Q) * Aplus
  have hdecomp : Aplus - Bplus = Q * (X * P + Y * (1 - P)) + (1 - Q) * (Z * P) := by
    have hQX : Q * (X * P) = Q * Aplus - Bplus * P := by
      calc Q * (-(Bplus * (Γ - Γhat) * Aplus) * P)
          = -((Q * Bplus) * (Γ - Γhat) * (Aplus * P)) := by noncomm_ring
        _ = -(Bplus * (Γ * Aplus) - (Bplus * Γhat) * Aplus) := by
            rw [hQBplus, hAplusP]; noncomm_ring
        _ = Q * Aplus - Bplus * P := by
            dsimp only [Aplus, P]; rw [← hermitianRangeProj_def, hBplus_Γhat]; abel
    have hQY : Q * (Y * (1 - P)) = -(Bplus * (1 - P)) := by
      calc Q * (((Bplus * Bplus) * (Γ - Γhat)) * (1 - P))
          = ((Q * Bplus) * Bplus) * (Γ * (1 - P)) -
              ((Q * Bplus) * (Bplus * Γhat)) * (1 - P) := by noncomm_ring
        _ = -(Bplus * (1 - P)) := by
            rw [hQBplus, hΓ_compl, hBplus_Γhat, hBplusQ]; noncomm_ring
    have hQZ : (1 - Q) * (Z * P) = (1 - Q) * Aplus := by
      calc (1 - Q) * (((1 - Q) * Aplus) * P)
          = ((1 - Q) * (1 - Q)) * (Aplus * P) := by simp only [Matrix.mul_assoc]
        _ = (1 - Q) * Aplus := by rw [h1Q_idem, hAplusP]
    rw [mul_add, hQX, hQY, hQZ]; noncomm_ring
  set c := δ / (Δ_r ^ 2 * (1 - η))
  have hc_nonneg : 0 ≤ c := div_nonneg hδ_nonneg (by positivity)
  have hnorm_X : ‖X‖ ≤ c := by
    rw [norm_neg]
    calc ‖Bplus * (Γ - Γhat) * Aplus‖
        ≤ (‖Bplus‖ * δ) * ‖Aplus‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((Δ_r * (1 - η))⁻¹ * δ) * Δ_r⁻¹ := by gcongr
      _ = c := by dsimp [c]; field_simp [hΔ_pos.ne', hone_sub_pos.ne']
  have hnorm_Y : ‖Y‖ ≤ 2 * c := by
    have hinv_le_two : (1 - η)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hone_sub_pos two_pos]; linarith
    calc ‖(Bplus * Bplus) * (Γ - Γhat)‖
        ≤ (‖Bplus‖ * ‖Bplus‖) * δ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hδ_nonneg)
      _ ≤ ((Δ_r * (1 - η))⁻¹ * (Δ_r * (1 - η))⁻¹) * δ := by gcongr
      _ = c * (1 - η)⁻¹ := by dsimp [c]; field_simp [hΔ_pos.ne', hone_sub_pos.ne']
      _ ≤ 2 * c := by linarith [mul_le_mul_of_nonneg_left hinv_le_two hc_nonneg]
  have hnorm_Z : ‖Z‖ ≤ 2 * c := by
    have hone_sub_le : 1 - η ≤ 1 := by linarith [div_nonneg hδ_nonneg hΔ_pos.le]
    have hδ_div_le : δ / Δ_r ^ 2 ≤ c := by
      dsimp [c]
      rw [div_le_div_iff₀ (sq_pos_of_pos hΔ_pos) (mul_pos (sq_pos_of_pos hΔ_pos) hone_sub_pos)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg Δ_r) hone_sub_le)
        hδ_nonneg
    have hZ_eq : Z = ((1 - Q) * (Γ - Γhat) + (1 - Q) * Γhat) * (Aplus * Aplus) := by
      have hΓ_Aplus2 : Γ * (Aplus * Aplus) = Aplus := by
        rw [← Matrix.mul_assoc, ← hermitianRangeProj_def, hPAplus]
      rw [← mul_add, sub_add_cancel, Matrix.mul_assoc, hΓ_Aplus2]
    rw [hZ_eq]
    calc ‖((1 - Q) * (Γ - Γhat) + (1 - Q) * Γhat) * (Aplus * Aplus)‖
        ≤ ‖(1 - Q) * (Γ - Γhat) + (1 - Q) * Γhat‖ * ‖Aplus * Aplus‖ := norm_mul_le _ _
      _ ≤ (‖1 - Q‖ * δ + ‖(1 - Q) * Γhat‖) * (‖Aplus‖ * ‖Aplus‖) := by
          refine mul_le_mul ?_ (norm_mul_le _ _) (norm_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ (1 * δ + δ) * (Δ_r⁻¹ * Δ_r⁻¹) := by gcongr
      _ = 2 * (δ / Δ_r ^ 2) := by field_simp [hΔ_pos.ne']; ring
      _ ≤ 2 * c := by linarith
  have htarget_eq : (3 / (Δ_r ^ 2 * (1 - η))) * δ = 3 * c := by dsimp [c]; ring
  rw [htarget_eq, hdecomp]
  exact l2_opNorm_proj_block_three_mul_le (isHermitian_hermitianRangeProj Γ)
    (hermitianRangeProj_mul_self Γ) hQ_herm hQ_idem hc_nonneg hnorm_X hnorm_Y hnorm_Z

/-- Perturbation-independent linear Lipschitz bound `≤ (6 / Δ_r ^ 2) * ‖Γ - Γhat‖` for the
TSVD-regularized Gram pseudoinverse under `2 * ε ≤ Δ_r` and `‖Γ - Γhat‖ < ε`. -/
theorem tsvdGram_pinv_sub_norm_le_six_div {Γ Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΓ : Γ.IsHermitian) (hΓhat : Γhat.IsHermitian) {Δ_r ε : ℝ}
    (hε : 0 < ε) (hΔ : 2 * ε ≤ Δ_r) (hspec : spectrum ℝ Γ ⊆ {0} ∪ Set.Ici Δ_r)
    (hpert : ‖Γ - Γhat‖ < ε) :
    ‖Γ.hermitianPseudoInverse - (tsvdGram Γhat ε).hermitianPseudoInverse‖ ≤
      (6 / Δ_r ^ 2) * ‖Γ - Γhat‖ := by
  have hΔ_pos : 0 < Δ_r := by linarith
  have hone_sub_gt : 1 / 2 < 1 - ‖Γ - Γhat‖ / Δ_r := by
    have hη_lt : ‖Γ - Γhat‖ / Δ_r < 1 / 2 := (div_lt_iff₀ hΔ_pos).mpr (by linarith)
    linarith
  have hc_le : 3 / (Δ_r ^ 2 * (1 - ‖Γ - Γhat‖ / Δ_r)) ≤ 6 / Δ_r ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hΔ_pos) (by linarith)) (sq_pos_of_pos hΔ_pos)]
    nlinarith [sq_pos_of_pos hΔ_pos]
  exact (tsvdGram_pinv_sub_norm_le hΓ hΓhat hε hΔ hspec hpert).trans
    (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _))

end TSVDGramBounds

end Papers.arxiv_2507_01167
