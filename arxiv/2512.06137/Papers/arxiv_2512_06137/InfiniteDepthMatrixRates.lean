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

public import Papers.arxiv_2512_06137.DualAndMeanField
public import Papers.arxiv_2512_06137.InfiniteDepthMatrix

import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Infinite-Depth Matrix Local Rates and Dual Entropy Maximization

Infinite-depth counterparts (Remark 1.4 of `arXiv:2512.06137v1`) of the Frobenius-orthogonal matrix
local-rate splitting (`cor:matrix-local-rates` with rates `0`, `ρ_1^∞`, `ρ_⊥^∞`) and constrained
dual entropy maximization (`eq:dual-problem`–`eq:dual-solution`, unconditionally unique for all
`2 ≤ d` and `1 ≤ p` without any `(2, 2, 1)` exception).

## Main declarations

* `Papers.«arxiv-2512.06137».fderiv_matrixFlowInfRHS_orbitTangent`,
  `Papers.«arxiv-2512.06137».fderiv_matrixFlowInfRHS_scaling`,
  `Papers.«arxiv-2512.06137».fderiv_matrixFlowInfRHS_tracelessSymmTwist`,
  `Papers.«arxiv-2512.06137».matrix_local_rates_splitting_inf`: infinite-depth matrix local
  convergence rates (`cor:matrix-local-rates` counterpart).
* `Papers.«arxiv-2512.06137».dualLagrangeInfMultiplier`,
  `Papers.«arxiv-2512.06137».dual_maximize_dlnEntropyInfChamber`,
  `Papers.«arxiv-2512.06137».dual_maximize_dlnEntropyInfMatrix`: unconditional constrained dual
  maximization and uniqueness for `S_∞`.

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Corollary 1.6 (`\label{cor:matrix-local-rates}`): `fderiv_matrixFlowInfRHS_orbitTangent`,
    `fderiv_matrixFlowInfRHS_scaling`, `fderiv_matrixFlowInfRHS_tracelessSymmTwist`,
    `matrix_local_rates_splitting_inf`.
  - Section 1.4 (Eqs. `\label{eq:dual-problem}`–`\label{eq:dual-solution}`):
    `dualLagrangeInfMultiplier`, `dual_maximize_dlnEntropyInfChamber`,
    `dual_maximize_dlnEntropyInfMatrix`.

## Formalization notes

None in this module (the Remark 1.4 counterexample to `thm:concavity-gap2` is proved in
`InfiniteDepthGeometry.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Function Manifold Matrix MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

private lemma orthogonalGroup_det_isUnit_infR {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : IsUnit U.det := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact isUnit_iff_exists_inv.mpr ⟨U.det, h⟩

private lemma transpose_mem_orthogonalGroup_infR {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU

private lemma isUnit_det_diagonal_of_pos_infR {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    IsUnit (Matrix.diagonal σ).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_pos (fun i _ ↦ hpos i)).ne'

private lemma matrixEquilibriumOrbit_subset_invertibleMatricesOpen_infR {d : ℕ} {s : ℝ}
    (hs : 0 < s) : matrixEquilibriumOrbit d s ⊆ (invertibleMatricesOpen d : Set _) := by
  intro X hX; rcases mem_matrixEquilibriumOrbit_iff.mp hX with ⟨Q, hQ, rfl⟩
  rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_smul, Fintype.card_fin]
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs.ne'))
    (orthogonalGroup_det_isUnit_infR hQ)

/-! ### 1. Infinite-Depth Matrix Local Rates (`cor:matrix-local-rates`) -/

section InfMatrixLocalRates

private lemma matrixFlowInfRHS_eq_zero_on_orbit {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceInfSolution E d β s)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matrixFlowInfRHS E d β (s • Q) = 0 := by
  have hf_diffAt : ∀ k : Fin d, DifferentiableAt ℝ E.f (vecDiag d s k) := fun k ↦
    (hf_c1.contDiffAt (isOpen_Ioi.mem_nhds (by simpa using hs))).differentiableAt (by norm_num)
  have hcham0 : chamberFlowInfVec E d β (vecDiag d s) = 0 := by
    ext i
    rw [Pi.zero_apply, chamberFlowInfVec_apply, chamberFlowInfRHS_eq_zero_iff_partial_eq_zero β
      (fun _ ↦ by simpa using hs) i,
      partial_freeEnergyInfChamber_eq β (fun _ ↦ by simpa using hs) (hg_diff _) hf_diffAt i]
    simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hd,
      Nat.cast_one, rInf_self]
    rw [(isBalanceInfSolution_iff E d β s).mp hsol]
    field_simp [hβ.ne', hs.ne']; ring
  have hsvd : s • Q = (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (vecDiag d s) * Q := by
    rw [Matrix.one_mul]; ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, vecDiag_apply]
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := transpose_mem_orthogonalGroup_infR hQ
  have hflow := matrixFlowInfRHS_svd_eq β hg_diff hf_c1 (Submonoid.one_mem _) hQt
    (fun _ ↦ by simpa using hs : ∀ i, 0 < vecDiag d s i)
  rw [Matrix.transpose_transpose, ← hsvd, hcham0] at hflow
  simpa using hflow

private lemma isUnit_det_smul_orthogonal_inf {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsUnit (s • Q).det := by
  rw [Matrix.det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs)).mul (orthogonalGroup_det_isUnit_infR hQ)

private lemma exp_smul_skew_mem_orthogonalGroup_inf {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  have h1 := Matrix.exp_transpose (t • A)
  have h2 := Matrix.exp_add_of_commute (-(t • A)) (t • A) (Commute.neg_left (Commute.refl _))
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [Matrix.transpose_smul, hA, smul_neg] at h1
  rw [neg_add_cancel, NormedSpace.exp_zero, h1] at h2
  exact h2.symm

private lemma matrix_eq_sum_single_infR {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma hasDerivAt_of_entry_infR {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hM : ∀ i j : Fin d, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t) :
    HasDerivAt M M' t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin d, ∑ j : Fin d, M τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin d, ∑ j : Fin d, M' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hM i j).smul_const _
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    matrix_eq_sum_single_infR (M τ))).congr_deriv (matrix_eq_sum_single_infR M').symm

private lemma hasDerivAt_exp_smul_zero_inf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 :=
  hasDerivAt_of_entry_infR fun i j ↦ Matrix.hasDerivAt_exp_smul_apply_zero A i j

private def leftMulCLM_inf {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ({ toFun := fun M ↦ X * M
     map_add' := fun A B ↦ Matrix.mul_add X A B
     map_smul' := fun c A ↦ Matrix.mul_smul X c A } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ).toContinuousLinearMap

private lemma leftMulCLM_inf_apply {d : ℕ} (X M : Matrix (Fin d) (Fin d) ℝ) :
    leftMulCLM_inf X M = X * M := by rfl

private lemma differentiableAt_matrixFlowInfRHS_smul_orth {E : SpectralEnergy} {d : ℕ}
    {β s : ℝ} (hs : 0 < s) (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    DifferentiableAt ℝ (matrixFlowInfRHS E d β) (s • Q) :=
  differentiableAt_matrixFlowInfRHS_of_c2 β hg_c2 hf_c2
    (isUnit_det_smul_orthogonal_inf hs.ne' hQ)

/-- **Corollary 1.6 infinite-depth counterpart** (part 1): at any isotropic equilibrium
`X_⋆ = s • Q`, `fderiv ℝ (matrixFlowInfRHS E d β) X_⋆` vanishes on `T_{X_⋆} 𝒪_⋆`. -/
theorem fderiv_matrixFlowInfRHS_orbitTangent {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceInfSolution E d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ orbitTangentSubspace d (s • Q)) :
    fderiv ℝ (matrixFlowInfRHS E d β) (s • Q) M = 0 := by
  rcases (mem_orbitTangentSubspace_iff d (s • Q) M).mp hM with ⟨A, hA, rfl⟩
  have hF_diff := differentiableAt_matrixFlowInfRHS_smul_orth (E := E) (β := β) hs hg_c2 hf_c2 hQ
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (s • Q) * NormedSpace.exp (t • A)
  have hγ : HasDerivAt γ ((s • Q) * A) 0 := by
    have h := (leftMulCLM_inf (s • Q)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_zero_inf A)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      (leftMulCLM_inf_apply _ _).symm)).congr_deriv (leftMulCLM_inf_apply _ _)
  have hγ0 : γ 0 = s • Q := by simp [γ]
  have hcomp : HasDerivAt (fun t ↦ matrixFlowInfRHS E d β (γ t))
      (fderiv ℝ (matrixFlowInfRHS E d β) (s • Q) ((s • Q) * A)) 0 := by
    have hf0 : HasFDerivAt (matrixFlowInfRHS E d β)
        (fderiv ℝ (matrixFlowInfRHS E d β) (s • Q)) (γ 0) := hγ0.symm ▸ hF_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hconst : (fun t ↦ matrixFlowInfRHS E d β (γ t)) = fun _ ↦ 0 := by
    funext t
    have hQt : Q * NormedSpace.exp (t • A) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      Submonoid.mul_mem _ hQ (exp_smul_skew_mem_orthogonalGroup_inf hA t)
    have hγt : γ t = s • (Q * NormedSpace.exp (t • A)) := by simp only [γ, Matrix.smul_mul]
    rw [hγt]; exact matrixFlowInfRHS_eq_zero_on_orbit hd hβ hs hsol
      (hg_c2.differentiable (by norm_num)) (hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hQt
  rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const (0 : ℝ) 0)

/-- **Corollary 1.6 infinite-depth counterpart** (part 2): at any isotropic equilibrium
`X_⋆ = s • Q`, `fderiv ℝ (matrixFlowInfRHS E d β) X_⋆` acts as `rhoOneInf E d β s` on
`span {X_⋆}`. -/
theorem fderiv_matrixFlowInfRHS_scaling {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceInfSolution E d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ scalingSubspace d (s • Q)) :
    fderiv ℝ (matrixFlowInfRHS E d β) (s • Q) M = rhoOneInf E d β s • M := by
  rcases (mem_scalingSubspace_iff d (s • Q) M).mp hM with ⟨c, rfl⟩
  rw [map_smul, smul_comm]; congr 1
  have hF_diff := differentiableAt_matrixFlowInfRHS_smul_orth (E := E) (β := β) hs hg_c2 hf_c2 hQ
  let σ : ℝ → Fin d → ℝ := fun t ↦ vecDiag d ((1 + t) * s)
  let diagTwistLM : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun v ↦ Matrix.diagonal v * Q
      map_add' := fun u v ↦ by
        rw [show Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v from
          (Matrix.diagonal_add u v).symm, Matrix.add_mul]
      map_smul' := fun r u ↦ by
        rw [show Matrix.diagonal (r • u) = r • Matrix.diagonal u by simp [Matrix.diagonal_smul],
          Matrix.smul_mul]; rfl }
  let diagTwistCLM : (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    diagTwistLM.toContinuousLinearMap
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ diagTwistCLM (σ t)
  have hσ_deriv : HasDerivAt σ (s • vecDiag d 1) 0 := by
    have hfun : σ = fun t ↦ vecDiag d s + t • (s • vecDiag d 1) := by
      funext t; ext i; simp [σ, vecDiag_apply]; ring
    rw [hfun]
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (s • vecDiag d 1)
    simpa using h.const_add (vecDiag d s)
  have hγ : HasDerivAt γ (s • Q) 0 := by
    have hcomp := diagTwistCLM.hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i j
    simp only [diagTwistCLM, diagTwistLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      vecDiag_apply, mul_one]
  have hγ0 : γ 0 = s • Q := by
    ext i j; simp [γ, diagTwistCLM, diagTwistLM, σ, Matrix.diagonal_mul, vecDiag_apply]
  have hLHS : HasDerivAt (fun t ↦ matrixFlowInfRHS E d β (γ t))
      (fderiv ℝ (matrixFlowInfRHS E d β) (s • Q) (s • Q)) 0 := by
    have hf0 : HasFDerivAt (matrixFlowInfRHS E d β)
        (fderiv ℝ (matrixFlowInfRHS E d β) (s • Q)) (γ 0) := hγ0.symm ▸ hF_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcham_fderiv := hasFDerivAt_chamberFlowInfVec_vecDiag hd hβ hs hsol hg_c2 hf_c2
  have hσ0 : σ 0 = vecDiag d s := by ext i; simp [σ]
  have hcham_deriv : HasDerivAt (fun t ↦ chamberFlowInfVec E d β (σ t))
      (rhoOneInf E d β s • (s • vecDiag d 1)) 0 := by
    have hc0 := hσ0.symm ▸ hcham_fderiv
    have hcomp := hc0.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    rw [hσ0, linearizedChamberFlowInf_mulVec_ones hd β s hs hg_c2 hf_c2, smul_comm]
  have hRHS : HasDerivAt (fun t ↦ diagTwistCLM (chamberFlowInfVec E d β (σ t)))
      (rhoOneInf E d β s • (s • Q)) 0 := by
    have hcomp := diagTwistCLM.hasFDerivAt.comp_hasDerivAt 0 hcham_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i j
    simp only [diagTwistCLM, diagTwistLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Pi.smul_apply,
      vecDiag_apply, mul_one]; ring
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := transpose_mem_orthogonalGroup_infR hQ
  have hev : (fun t ↦ matrixFlowInfRHS E d β (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ diagTwistCLM (chamberFlowInfVec E d β (σ t))) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ))] with t ht
    have ht_pos : ∀ i : Fin d, 0 < σ t i := fun _ ↦ by
      simp only [σ, vecDiag_apply]; exact mul_pos (by linarith [Set.mem_Ioi.mp ht]) hs
    have hγt : γ t = (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (σ t) * Qᵀᵀ := by
      simp [γ, diagTwistCLM, diagTwistLM]
    rw [hγt, matrixFlowInfRHS_svd_eq β (hg_c2.differentiable (by norm_num))
      (hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) (Submonoid.one_mem _) hQt ht_pos,
      Matrix.one_mul, Matrix.transpose_transpose]; rfl
  exact hLHS.unique (hRHS.congr_of_eventuallyEq hev)

/-- **Corollary 1.6 infinite-depth counterpart** (part 3): at any isotropic equilibrium
`X_⋆ = s • Q`, `fderiv ℝ (matrixFlowInfRHS E d β) X_⋆` acts as `rhoPerpInf E d β s` on
`{Q S : Sᵀ = S, tr S = 0}`. -/
theorem fderiv_matrixFlowInfRHS_tracelessSymmTwist {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceInfSolution E d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ tracelessSymmTwistSubspace d Q) :
    fderiv ℝ (matrixFlowInfRHS E d β) (s • Q) M = rhoPerpInf E d β s • M := by
  rcases (mem_tracelessSymmTwistSubspace_iff d Q M).mp hM with ⟨S, hSt, hStr, rfl⟩
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSt]
  let U : Matrix (Fin d) (Fin d) ℝ := hS_herm.eigenvectorUnitary
  let lam : Fin d → ℝ := hS_herm.eigenvalues
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff).mp hS_herm.eigenvectorUnitary.2
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU_orth
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have h := hS_herm.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hlam_sum : ∑ i : Fin d, lam i = 0 := by
    simpa [lam] using (hS_herm.trace_eq_sum_eigenvalues.symm.trans hStr)
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hF_diff := differentiableAt_matrixFlowInfRHS_smul_orth (E := E) (β := β) hs hg_c2 hf_c2 hQ
  let twistLM : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun v ↦ (Q * U) * Matrix.diagonal v * Uᵀ
      map_add' := fun u v ↦ by
        rw [show Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v from
          (Matrix.diagonal_add u v).symm, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r u ↦ by
        rw [show Matrix.diagonal (r • u) = r • Matrix.diagonal u by simp [Matrix.diagonal_smul],
          Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let twistCLM : (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := twistLM.toContinuousLinearMap
  let σ : ℝ → Fin d → ℝ := fun t ↦ vecDiag d s + t • lam
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ twistCLM (σ t)
  have hσ_deriv : HasDerivAt σ lam 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ vecDiag d s + t • lam) (0 + (1 : ℝ) • lam) 0 :=
      (hasDerivAt_const (0 : ℝ) (vecDiag d s)).add ((hasDerivAt_id (0 : ℝ)).smul_const lam)
    simpa [σ] using h
  have hγ : HasDerivAt γ (Q * S) 0 := by
    have hcomp := twistCLM.hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (Q * U) * Matrix.diagonal lam * Uᵀ = Q * S
    rw [hspec]; simp only [Matrix.mul_assoc]
  have hγ0 : γ 0 = s • Q := by
    have hdiag_s : Matrix.diagonal (vecDiag d s) = s • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, vecDiag_apply]
    change (Q * U) * Matrix.diagonal (σ 0) * Uᵀ = s • Q
    simp only [σ, zero_smul, add_zero, hdiag_s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, hUorth]
  have hLHS : HasDerivAt (fun t ↦ matrixFlowInfRHS E d β (γ t))
      (fderiv ℝ (matrixFlowInfRHS E d β) (s • Q) (Q * S)) 0 := by
    have hf0 : HasFDerivAt (matrixFlowInfRHS E d β)
        (fderiv ℝ (matrixFlowInfRHS E d β) (s • Q)) (γ 0) := hγ0.symm ▸ hF_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcham_fderiv := hasFDerivAt_chamberFlowInfVec_vecDiag hd hβ hs hsol hg_c2 hf_c2
  have hσ0 : σ 0 = vecDiag d s := by simp [σ]
  have hcham_deriv : HasDerivAt (fun t ↦ chamberFlowInfVec E d β (σ t))
      (rhoPerpInf E d β s • lam) 0 := by
    have hc0 := hσ0.symm ▸ hcham_fderiv
    have hcomp := hc0.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rw [hσ0]
    exact linearizedChamberFlowInf_mulVec_of_sum_eq_zero hd β s hs hg_c2 hf_c2 hlam_sum
  have hRHS : HasDerivAt (fun t ↦ twistCLM (chamberFlowInfVec E d β (σ t)))
      (rhoPerpInf E d β s • (Q * S)) 0 := by
    have hcomp := twistCLM.hasFDerivAt.comp_hasDerivAt 0 hcham_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (Q * U) * Matrix.diagonal (rhoPerpInf E d β s • lam) * Uᵀ = rhoPerpInf E d β s • (Q * S)
    rw [show Matrix.diagonal (rhoPerpInf E d β s • lam) =
        rhoPerpInf E d β s • Matrix.diagonal lam by simp [Matrix.diagonal_smul],
      Matrix.mul_smul, Matrix.smul_mul, hspec]
    simp only [Matrix.mul_assoc]
  have hQU_orth : Q * U ∈ Matrix.orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hQ hU_orth
  have hev : (fun t ↦ matrixFlowInfRHS E d β (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ twistCLM (chamberFlowInfVec E d β (σ t))) := by
    have hopen : IsOpen {t : ℝ | ∀ i : Fin d, 0 < σ t i} := by
      rw [show {t : ℝ | ∀ i : Fin d, 0 < σ t i} =
          ⋂ i : Fin d, {t : ℝ | 0 < s + t * lam i} by ext t; simp [σ, vecDiag_apply]]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
    filter_upwards [hopen.mem_nhds (by simpa [σ] using fun _ ↦ hs)] with t ht
    have hγt : γ t = (Q * U) * Matrix.diagonal (σ t) * Uᵀ := rfl
    rw [hγt, matrixFlowInfRHS_svd_eq β hg_diff hf_c1 hQU_orth hU_orth ht]; rfl
  exact hLHS.unique (hRHS.congr_of_eventuallyEq hev)

/-- **Corollary 1.6 infinite-depth counterpart** (`\label{cor:matrix-local-rates}`, Remark 1.4):
complete Frobenius-orthogonal direct-sum diagonalization, dimensions, and eigenvalues `0`,
`rhoOneInf E d β s`, `rhoPerpInf E d β s` of `fderiv ℝ (matrixFlowInfRHS E d β) (s • Q)`. -/
theorem matrix_local_rates_splitting_inf {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceInfSolution E d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    let X_star := s • Q
    let W₁ := orbitTangentSubspace d X_star
    let W₂ := scalingSubspace d X_star
    let W₃ := tracelessSymmTwistSubspace d Q
    (W₁ ⊔ W₂ ⊔ W₃ = ⊤) ∧ Disjoint W₁ W₂ ∧ Disjoint (W₁ ⊔ W₂) W₃ ∧
      (∀ M₁ ∈ W₁, ∀ M₂ ∈ W₂, ⟪M₁, M₂⟫_ℝ = 0) ∧
      (∀ M₁ ∈ W₁, ∀ M₃ ∈ W₃, ⟪M₁, M₃⟫_ℝ = 0) ∧
      (∀ M₂ ∈ W₂, ∀ M₃ ∈ W₃, ⟪M₂, M₃⟫_ℝ = 0) ∧
      Module.finrank ℝ W₁ = d * (d - 1) / 2 ∧
      Module.finrank ℝ W₂ = 1 ∧
      Module.finrank ℝ W₃ = d * (d + 1) / 2 - 1 ∧
      (∀ M₁ ∈ W₁, fderiv ℝ (matrixFlowInfRHS E d β) X_star M₁ = 0) ∧
      (∀ M₂ ∈ W₂, fderiv ℝ (matrixFlowInfRHS E d β) X_star M₂ = rhoOneInf E d β s • M₂) ∧
      (∀ M₃ ∈ W₃, fderiv ℝ (matrixFlowInfRHS E d β) X_star M₃ = rhoPerpInf E d β s • M₃) := by
  refine ⟨sup_matrix_splitting_eq_top hd hs.ne' hQ, disjoint_orbitTangent_scaling hQ,
    disjoint_sup_orbitTangent_scaling_tracelessSymmTwist hQ,
    fun M₁ h₁ M₂ h₂ ↦ orbitTangent_inner_scaling_eq_zero hQ h₁ h₂,
    fun M₁ h₁ M₃ h₃ ↦ orbitTangent_inner_tracelessSymmTwist_eq_zero hQ h₁ h₃,
    fun M₂ h₂ M₃ h₃ ↦ scaling_inner_tracelessSymmTwist_eq_zero hQ h₂ h₃,
    finrank_orbitTangentSubspace hs.ne' hQ, finrank_scalingSubspace hd hs.ne' hQ,
    finrank_tracelessSymmTwistSubspace hd hs.ne' hQ,
    fun M₁ h₁ ↦ fderiv_matrixFlowInfRHS_orbitTangent hd hβ hs hsol hg_c2 hf_c2 hQ h₁,
    fun M₂ h₂ ↦ fderiv_matrixFlowInfRHS_scaling hd hβ hs hsol hg_c2 hf_c2 hQ h₂,
    fun M₃ h₃ ↦ fderiv_matrixFlowInfRHS_tracelessSymmTwist hd hβ hs hsol hg_c2 hf_c2 hQ h₃⟩

end InfMatrixLocalRates

/-! ### 2. Infinite-Depth Constrained Dual Entropy Maximization (Unconditionally Unique) -/

section InfDualProblem

/-- Infinite-depth dual Lagrange multiplier `λ_⋆^∞ = (1 / p) * C(d, 2)`. -/
def dualLagrangeInfMultiplier (d : ℕ) (p : ℝ) : ℝ :=
  (1 / p) * ((Nat.choose d 2 : ℕ) : ℝ)

theorem dualLagrangeInfMultiplier_def (d : ℕ) (p : ℝ) :
    dualLagrangeInfMultiplier d p = (1 / p) * ((Nat.choose d 2 : ℕ) : ℝ) := by rfl

private lemma choose_two_cast_inf (d : ℕ) :
    ((Nat.choose d 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  rcases d with _ | k
  · simp
  · have hev : Even ((k + 1) * k) := by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (k + 1)
    rcases hev with ⟨m, hm⟩
    have hdiv : (k + 1) * (k + 1 - 1) / 2 = m := by rw [Nat.add_sub_cancel]; omega
    rw [hdiv]
    have hm_real : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) := by
      have hnat : (k + 1) * k = 2 * m := hm.trans (two_mul m).symm
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast ⊢; linarith
    linarith

theorem dualLagrangeInfMultiplier_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    0 < dualLagrangeInfMultiplier d p := by
  rw [dualLagrangeInfMultiplier_def, choose_two_cast_inf]
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (div_pos one_pos hp) (div_pos (mul_pos (by linarith) (by linarith)) two_pos)

theorem dualLagrangeInfMultiplier_eq_balance {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    dualLagrangeInfMultiplier d p = ((d : ℝ) - 1) / (2 * dualEquilibriumSigma d p ^ p) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : dualEquilibriumSigma d p ^ p = p / (d : ℝ) := by
    rw [dualEquilibriumSigma_def, ← Real.rpow_mul (div_pos hp hd_pos).le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [dualLagrangeInfMultiplier_def, choose_two_cast_inf, hpow]
  field_simp [hp.ne', hd_pos.ne']

theorem dual_lagrange_inf_condition {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    ((d : ℝ) - 1) / (2 * dualEquilibriumSigma d p) =
      dualLagrangeInfMultiplier d p * dualEquilibriumSigma d p ^ (p - 1) := by
  have hs_pos := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp
  rw [dualLagrangeInfMultiplier_eq_balance hd hp]
  have hpow : dualEquilibriumSigma d p ^ p =
      dualEquilibriumSigma d p ^ (p - 1) * dualEquilibriumSigma d p := by
    rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
  rw [hpow]
  have hp_ne : dualEquilibriumSigma d p ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  field_simp [hs_pos.ne', hp_ne]

theorem dualEquilibriumSigma_eq_schattenEquilibriumInfScale {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) :
    dualEquilibriumSigma d p =
      schattenEquilibriumInfScale d p (dualLagrangeInfMultiplier d p) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam_pos := dualLagrangeInfMultiplier_pos hd hp
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [schattenEquilibriumInfScale_def, dualEquilibriumSigma_def]
  congr 1
  rw [dualLagrangeInfMultiplier_def, choose_two_cast_inf]
  field_simp [hp.ne', hlam_pos.ne', hd1]

private lemma contDiffOn_schattenEnergy_f_inf {p : ℝ} (hp : 1 ≤ p) :
    ContDiffOn ℝ 1 (schattenEnergy p hp).f (Set.Ioi 0) := by
  have hrpow : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) := by
    have hexp : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.exp (Real.log x * p)) (Set.Ioi 0) :=
      Real.contDiff_exp.comp_contDiffOn
        ((Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).mul contDiffOn_const)
    exact hexp.congr fun x hx ↦ Real.rpow_def_of_pos hx p
  exact ((contDiffOn_const (c := (1 / p : ℝ))).mul hrpow).congr fun x _ ↦
    schattenEnergy_f p hp x

private lemma fderiv_schattenEnergy_evalChamber_vecDiag_inf {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 < s) :
    fderiv ℝ (schattenEnergy p hp).evalChamber (vecDiag d s) =
      ∑ i : Fin d, (s ^ (p - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i := by
  have hp_pos : 0 < p := by linarith
  have hg_diff : DifferentiableAt ℝ (schattenEnergy p hp).g
      (∑ i : Fin d, (schattenEnergy p hp).f (vecDiag d s i)) := by
    rw [schattenEnergy_g]; exact differentiableAt_id
  have hf_diff : ∀ i : Fin d, DifferentiableAt ℝ (schattenEnergy p hp).f (vecDiag d s i) :=
    fun _ ↦ ((contDiffOn_schattenEnergy_f_inf hp).contDiffAt
      (isOpen_Ioi.mem_nhds (by simpa using hs))).differentiableAt (by norm_num)
  rw [(hasFDerivAt_evalChamber
    (E := schattenEnergy p hp) (σ := vecDiag d s) hg_diff hf_diff).fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hdg : deriv (schattenEnergy p hp).g
      (∑ j : Fin d, (schattenEnergy p hp).f (vecDiag d s j)) = 1 := by
    rw [schattenEnergy_g, deriv_id]
  have hdf : deriv (schattenEnergy p hp).f s = s ^ (p - 1) := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).const_mul (1 / p)
    have h1 : HasDerivAt (schattenEnergy p hp).f (s ^ (p - 1)) s := by
      refine (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
      field_simp [hp_pos.ne']
    exact h1.deriv
  simp [vecDiag_apply, hdf]

/-- Fréchet Lagrange multiplier condition for `dlnEntropyInfChamber d` (`2 ≤ d`, `1 ≤ p`). -/
theorem fderiv_dlnEntropyInfChamber_vecDiag_dual {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    fderiv ℝ (dlnEntropyInfChamber d) (vecDiag d (dualEquilibriumSigma d p)) =
      dualLagrangeInfMultiplier d p •
        fderiv ℝ (schattenEnergy p hp).evalChamber (vecDiag d (dualEquilibriumSigma d p)) := by
  have hp_pos : 0 < p := by linarith
  set σStar := dualEquilibriumSigma d p
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hS := (hasFDerivAt_dlnEntropyInfChamber (d := d)
    (fun _ ↦ by simpa using hs_pos : ∀ i : Fin d, 0 < vecDiag d σStar i)).fderiv
  rw [hS, fderiv_schattenEnergy_evalChamber_vecDiag_inf hp hs_pos, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; congr 1
  simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one, rInf_self]
  have hcond := dual_lagrange_inf_condition hd hp_pos
  have hrewrite : ((d : ℝ) - 1) * (2 * σStar)⁻¹ = ((d : ℝ) - 1) / (2 * σStar) := by ring
  rw [hrewrite, hcond]

private lemma vecDiag_isMinOn_schatten_freeEnergyInf {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    IsMinOn (freeEnergyInfChamber (schattenEnergy p hp) d β) (svChamber d)
      (vecDiag d (schattenEquilibriumInfScale d p β)) := by
  set E := schattenEnergy p hp
  set σStar := schattenEquilibriumInfScale d p β
  have hs_pos : 0 < σStar := schattenEquilibriumInfScale_pos hd p hβ
  have hp_pos : 0 < p := by linarith
  have hmem : vecDiag d σStar ∈ svChamber d := vecDiag_mem_svChamber hs_pos
  have hg_conv : ConvexOn ℝ Set.univ E.g := by rw [schattenEnergy_g]; exact convexOn_id convex_univ
  have hg_diff : Differentiable ℝ E.g := by rw [schattenEnergy_g]; exact differentiable_id
  have hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0) :=
    (contDiffOn_schattenEnergy_f_inf hp).differentiableOn (by norm_num)
  have hf_hasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt E.f (x ^ (p - 1)) x := fun x hx ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul (1 / p)
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
    field_simp [hp_pos.ne']
  have hsol := schattenEquilibriumInfScale_isBalanceInfSolution hd hp hβ
  have hfoc_vec : ∀ i : Fin d, chamberFlowInfRHS E d β (vecDiag d σStar) i = 0 := fun i ↦ by
    have hvec_pos : ∀ j : Fin d, 0 < vecDiag d σStar j := fun _ ↦ by
      rw [vecDiag_apply]; exact hs_pos
    rw [chamberFlowInfRHS_eq_zero_iff_partial_eq_zero β hvec_pos i,
      partial_freeEnergyInfChamber_eq β hvec_pos (hg_diff _)
        (fun j ↦ (hf_hasDeriv _ (hvec_pos j)).differentiableAt)]
    simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, rInf_self]
    rw [(isBalanceInfSolution_iff E d β σStar).mp hsol]
    field_simp [hβ.ne', hs_pos.ne']; ring
  have hf0 : fderiv ℝ (freeEnergyInfChamber E d β) (vecDiag d σStar) = 0 :=
    (chamberFlowInfRHS_eq_zero_iff_fderiv_eq_zero β hmem).mp hfoc_vec
  have hconv : ConvexOn ℝ (svChamber d) (freeEnergyInfChamber E d β) :=
    convexOn_freeEnergyInfChamber d hβ hg_conv
  have hpos : ∀ i, 0 < vecDiag d σStar i := (mem_svChamber_iff.mp hmem).2
  have hf_at : DifferentiableAt ℝ (freeEnergyInfChamber E d β) (vecDiag d σStar) :=
    (hasFDerivAt_freeEnergyInfChamber β hpos (hg_diff _) fun k ↦
      (hf_diff _ (hpos k)).differentiableAt (isOpen_Ioi.mem_nhds (hpos k))).differentiableAt
  have hF_fderiv : HasFDerivAt (freeEnergyInfChamber E d β) 0 (vecDiag d σStar) :=
    hf0 ▸ hf_at.hasFDerivAt
  intro τ hτ
  change freeEnergyInfChamber E d β (vecDiag d σStar) ≤ freeEnergyInfChamber E d β τ
  let γ : ℝ → Fin d → ℝ := fun t ↦ vecDiag d σStar + t • (τ - vecDiag d σStar)
  have hγ : HasDerivAt γ (τ - vecDiag d σStar) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ vecDiag d σStar + t • (τ - vecDiag d σStar))
        ((0 : Fin d → ℝ) + (1 : ℝ) • (τ - vecDiag d σStar)) 0 :=
      (hasDerivAt_const (0 : ℝ) (vecDiag d σStar)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (τ - vecDiag d σStar))
    exact h0.congr_deriv (by simp)
  have hγ0 : γ 0 = vecDiag d σStar := by simp [γ]
  have hcomp : HasDerivAt (fun t : ℝ ↦ freeEnergyInfChamber E d β (γ t)) 0 0 := by
    simpa [Function.comp_def] using (hγ0 ▸ hF_fderiv).comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦
      t⁻¹ * (freeEnergyInfChamber E d β (γ t) - freeEnergyInfChamber E d β (vecDiag d σStar)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [γ, smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (freeEnergyInfChamber E d β (γ t) - freeEnergyInfChamber E d β (vecDiag d σStar)) ≤
        freeEnergyInfChamber E d β τ - freeEnergyInfChamber E d β (vecDiag d σStar) := by
    refine Filter.eventually_of_mem hIoo_mem fun t ht ↦ ?_
    have hγ_eq : γ t = (1 - t) • vecDiag d σStar + t • τ := by ext i; simp [γ]; ring
    have hle := hconv.2 hmem hτ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    rw [← hγ_eq, smul_eq_mul, smul_eq_mul] at hle
    have hsub : freeEnergyInfChamber E d β (γ t) - freeEnergyInfChamber E d β (vecDiag d σStar) ≤
        t * (freeEnergyInfChamber E d β τ - freeEnergyInfChamber E d β (vecDiag d σStar)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  linarith [le_of_tendsto htend hle_ev]

/-- Fréchet Lagrange multiplier equation on the matrix orbit for `dlnEntropyInfMatrix d`. -/
theorem fderiv_dlnEntropyInfMatrix_dualOrbit {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ matrixEquilibriumOrbit d (dualEquilibriumSigma d p)) :
    fderiv ℝ (dlnEntropyInfMatrix d) X =
      dualLagrangeInfMultiplier d p • fderiv ℝ (schattenEnergy p hp).evalMatrix X := by
  have hp_pos : 0 < p := by linarith
  set E := schattenEnergy p hp
  set lam := dualLagrangeInfMultiplier d p
  set σStar := dualEquilibriumSigma d p
  have hlam_pos : 0 < lam := dualLagrangeInfMultiplier_pos hd hp_pos
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hX_mem : X ∈ (invertibleMatricesOpen d : Set _) :=
    matrixEquilibriumOrbit_subset_invertibleMatricesOpen_infR hs_pos hX
  have hX_unit : IsUnit X.det := mem_invertibleMatricesOpen_iff.mp hX_mem
  have hσX : singularValues X = vecDiag d σStar :=
    (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mpr hX
  have hmin_mat : IsMinOn (freeEnergyInfMatrix E d lam) (invertibleMatricesOpen d : Set _) X := by
    intro Y hY
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    change freeEnergyInfMatrix E d lam X ≤ freeEnergyInfMatrix E d lam Y
    rw [freeEnergyInfMatrix_eq_freeEnergyInfChamber, freeEnergyInfMatrix_eq_freeEnergyInfChamber,
      hσX, show σStar = schattenEquilibriumInfScale d p lam from
        dualEquilibriumSigma_eq_schattenEquilibriumInfScale hd hp_pos]
    exact vecDiag_isMinOn_schatten_freeEnergyInf hd hp hlam_pos hσY
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := contDiffOn_schattenEnergy_f_inf hp
  have hg_diff : Differentiable ℝ E.g := by rw [schattenEnergy_g]; exact differentiable_id
  have hE_diff : DifferentiableAt ℝ E.evalMatrix X :=
    differentiableAt_evalMatrix_of_c1 hg_diff hf_c1 hX_unit
  have hS_diff : DifferentiableAt ℝ (dlnEntropyInfMatrix d) X :=
    ((contDiffOn_dlnEntropyInfMatrix d).contDiffAt
      ((invertibleMatricesOpen d).isOpen.mem_nhds hX_mem)).differentiableAt (by simp)
  have hF_fderiv : fderiv ℝ (freeEnergyInfMatrix E d lam) X = 0 :=
    (hmin_mat.isLocalMin ((invertibleMatricesOpen d).isOpen.mem_nhds hX_mem)).fderiv_eq_zero
  have hsub : fderiv ℝ (freeEnergyInfMatrix E d lam) X =
      fderiv ℝ E.evalMatrix X - lam⁻¹ • fderiv ℝ (dlnEntropyInfMatrix d) X := by
    have h := hE_diff.hasFDerivAt.fun_sub (hS_diff.hasFDerivAt.const_smul lam⁻¹)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only; rw [freeEnergyInfMatrix_def]; simp only [Pi.smul_apply, smul_eq_mul])).fderiv
  rw [hsub, sub_eq_zero] at hF_fderiv
  rw [hF_fderiv, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]

/-- Constrained dual maximization of `S_∞` on `svChamber d`: unconditionally unique for ALL
`2 ≤ d` and `1 ≤ p` (without any `(2, 2, 1)` exception). -/
theorem dual_maximize_dlnEntropyInfChamber {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    let σStar := dualEquilibriumSigma d p
    let C := {σ ∈ svChamber d | (schattenEnergy p hp).evalChamber σ = 1}
    let C_le := {σ ∈ svChamber d | (schattenEnergy p hp).evalChamber σ ≤ 1}
    vecDiag d σStar ∈ C ∧
      IsMaxOn (dlnEntropyInfChamber d) C_le (vecDiag d σStar) ∧
      IsMaxOn (dlnEntropyInfChamber d) C (vecDiag d σStar) ∧
      {σ ∈ C | IsMaxOn (dlnEntropyInfChamber d) C σ} = {vecDiag d σStar} := by
  dsimp only
  set E := schattenEnergy p hp
  set σStar := dualEquilibriumSigma d p
  set lam := dualLagrangeInfMultiplier d p
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hlam_pos : 0 < lam := dualLagrangeInfMultiplier_pos hd hp_pos
  have hmem : vecDiag d σStar ∈ svChamber d := vecDiag_mem_svChamber hs_pos
  have heq1 : E.evalChamber (vecDiag d σStar) = 1 :=
    schattenEnergy_dualEquilibriumSigma (by omega) hp
  have hmin : IsMinOn (freeEnergyInfChamber E d lam) (svChamber d) (vecDiag d σStar) := by
    rw [show σStar = schattenEquilibriumInfScale d p lam from
      dualEquilibriumSigma_eq_schattenEquilibriumInfScale hd hp_pos]
    exact vecDiag_isMinOn_schatten_freeEnergyInf hd hp hlam_pos
  have hmax_le : IsMaxOn (dlnEntropyInfChamber d)
      {σ ∈ svChamber d | E.evalChamber σ ≤ 1} (vecDiag d σStar) := by
    rintro σ ⟨hσ_mem, hσ_le⟩
    change dlnEntropyInfChamber d σ ≤ dlnEntropyInfChamber d (vecDiag d σStar)
    have hF := hmin hσ_mem
    change freeEnergyInfChamber E d lam (vecDiag d σStar) ≤ freeEnergyInfChamber E d lam σ at hF
    rw [freeEnergyInfChamber_def, freeEnergyInfChamber_def, heq1] at hF
    have hmul : lam⁻¹ * dlnEntropyInfChamber d σ ≤
        lam⁻¹ * dlnEntropyInfChamber d (vecDiag d σStar) := by linarith
    exact le_of_mul_le_mul_left hmul (inv_pos.mpr hlam_pos)
  have hmax_eq : IsMaxOn (dlnEntropyInfChamber d)
      {σ ∈ svChamber d | E.evalChamber σ = 1} (vecDiag d σStar) :=
    fun σ ⟨hσ_mem, hσ_eq⟩ ↦ hmax_le ⟨hσ_mem, hσ_eq.le⟩
  have hg_conv : ConvexOn ℝ Set.univ E.g := by rw [schattenEnergy_g]; exact convexOn_id convex_univ
  have hF_sconv : StrictConvexOn ℝ (svChamber d) (freeEnergyInfChamber E d lam) :=
    strictConvexOn_freeEnergyInfChamber hd hlam_pos hg_conv
  refine ⟨⟨hmem, heq1⟩, hmax_le, hmax_eq, ?_⟩
  ext σ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨⟨hσ_mem, hσ_eq⟩, hσ_max⟩
    have hσ_min : IsMinOn (freeEnergyInfChamber E d lam) (svChamber d) σ := by
      intro τ hτ
      have hF := hmin hτ
      have hS := hσ_max ⟨hmem, heq1⟩
      have hS_le := hmax_eq ⟨hσ_mem, hσ_eq⟩
      have hS_eq : dlnEntropyInfChamber d σ = dlnEntropyInfChamber d (vecDiag d σStar) :=
        le_antisymm hS_le hS
      change freeEnergyInfChamber E d lam σ ≤ freeEnergyInfChamber E d lam τ
      have hF_eq : freeEnergyInfChamber E d lam σ =
          freeEnergyInfChamber E d lam (vecDiag d σStar) := by
        rw [freeEnergyInfChamber_def, freeEnergyInfChamber_def, hσ_eq, heq1, hS_eq]
      exact hF_eq ▸ hF
    exact hF_sconv.eq_of_isMinOn hσ_min hmin hσ_mem hmem
  · rintro rfl; exact ⟨⟨hmem, heq1⟩, hmax_eq⟩

/-- Constrained dual maximization of `S_∞` on `GL_d(ℝ)`: unconditionally unique up to `O_d` for
ALL `2 ≤ d` and `1 ≤ p` (without any `(2, 2, 1)` exception). -/
theorem dual_maximize_dlnEntropyInfMatrix {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    let σStar := dualEquilibriumSigma d p
    let C := {X ∈ (invertibleMatricesOpen d : Set _) | (schattenEnergy p hp).evalMatrix X = 1}
    let C_le := {X ∈ (invertibleMatricesOpen d : Set _) | (schattenEnergy p hp).evalMatrix X ≤ 1}
    matrixEquilibriumOrbit d σStar ⊆ C ∧
      (∀ X ∈ matrixEquilibriumOrbit d σStar, IsMaxOn (dlnEntropyInfMatrix d) C_le X) ∧
      (∀ X ∈ matrixEquilibriumOrbit d σStar, IsMaxOn (dlnEntropyInfMatrix d) C X) ∧
      {X ∈ C | IsMaxOn (dlnEntropyInfMatrix d) C X} = matrixEquilibriumOrbit d σStar := by
  dsimp only
  set E := schattenEnergy p hp
  set σStar := dualEquilibriumSigma d p
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hcham := dual_maximize_dlnEntropyInfChamber hd hp
  rcases hcham with ⟨_, hmax_le, hmax_eq, huniq⟩
  have horb_sub : matrixEquilibriumOrbit d σStar ⊆
      {X ∈ (invertibleMatricesOpen d : Set _) | E.evalMatrix X = 1} := fun X hX ↦
    ⟨matrixEquilibriumOrbit_subset_invertibleMatricesOpen_infR hs_pos hX,
      schattenEnergy_evalMatrix_dualOrbit (by omega) hp hX⟩
  have horb_max_le : ∀ X ∈ matrixEquilibriumOrbit d σStar,
      IsMaxOn (dlnEntropyInfMatrix d)
        {Y ∈ (invertibleMatricesOpen d : Set _) | E.evalMatrix Y ≤ 1} X := by
    intro X hX Y ⟨hY, hY_le⟩
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    have hσY_le : E.evalChamber (singularValues Y) ≤ 1 := by
      simpa only [SpectralEnergy.evalMatrix_def] using hY_le
    have hσX := (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mpr hX
    change dlnEntropyInfMatrix d Y ≤ dlnEntropyInfMatrix d X
    rw [dlnEntropyInfMatrix_def, dlnEntropyInfMatrix_def, hσX]
    exact hmax_le ⟨hσY, hσY_le⟩
  have horb_max_eq : ∀ X ∈ matrixEquilibriumOrbit d σStar,
      IsMaxOn (dlnEntropyInfMatrix d)
        {Y ∈ (invertibleMatricesOpen d : Set _) | E.evalMatrix Y = 1} X :=
    fun X hX Y ⟨hY, hY_eq⟩ ↦ horb_max_le X hX ⟨hY, hY_eq.le⟩
  refine ⟨horb_sub, horb_max_le, horb_max_eq, ?_⟩
  ext X; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨⟨hX, hX_eq⟩, hX_max⟩
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    have hσ_mem : singularValues X ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit X hX')
    have hσ_eq : E.evalChamber (singularValues X) = 1 := by
      simpa only [SpectralEnergy.evalMatrix_def] using hX_eq
    have hσ_max : IsMaxOn (dlnEntropyInfChamber d)
        {σ ∈ svChamber d | E.evalChamber σ = 1} (singularValues X) := by
      intro τ ⟨hτ_mem, hτ_eq⟩
      have hτ_pos : ∀ i, 0 < τ i := (mem_svChamber_iff.mp hτ_mem).2
      have hτ_anti : Antitone τ := (mem_svChamber_iff.mp hτ_mem).1
      have hdiag_mem : Matrix.diagonal τ ∈ (invertibleMatricesOpen d : Set _) :=
        mem_invertibleMatricesOpen_iff.mpr (isUnit_det_diagonal_of_pos_infR hτ_pos)
      have hdiag_eq : E.evalMatrix (Matrix.diagonal τ) = 1 := by
        rw [SpectralEnergy.evalMatrix_def, singularValues_diagonal hτ_anti fun i ↦ (hτ_pos i).le]
        exact hτ_eq
      have hle := hX_max ⟨hdiag_mem, hdiag_eq⟩
      change dlnEntropyInfMatrix d (Matrix.diagonal τ) ≤ dlnEntropyInfMatrix d X at hle
      rwa [dlnEntropyInfMatrix_def, dlnEntropyInfMatrix_def,
        singularValues_diagonal hτ_anti fun i ↦ (hτ_pos i).le] at hle
    have hσ_in : singularValues X ∈
        {σ ∈ {σ ∈ svChamber d | E.evalChamber σ = 1} |
          IsMaxOn (dlnEntropyInfChamber d) {σ ∈ svChamber d | E.evalChamber σ = 1} σ} :=
      ⟨⟨hσ_mem, hσ_eq⟩, hσ_max⟩
    rw [huniq, Set.mem_singleton_iff] at hσ_in
    exact (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mp hσ_in
  · intro hX; exact ⟨horb_sub hX, horb_max_eq X hX⟩

end InfDualProblem

end Papers.arxiv_2512_06137
