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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2505_14947.Defs

import PaperLib.Analysis.Matrix.SimpleEigenvalue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Eigenvalue Speed and Abel–Poisson Matrix Identities

This module proves Lemma 2.3 (the Hellmann–Feynman eigenvalue-speed identity for simple zeros of
`spectralDet` on a smooth unitary matrix family), together with the integer-indexed Abel–Poisson
summation lemmas, the finite-dimensional unitary spectral trace identity, the unitary resolvent
identity, and dominated convergence / Abel limit results used in the trace formula of
Tianhong Zhao, *A finite dimensional trace formula* (`arXiv:2505.14947v1`).

## Main declarations

* `Papers.«arxiv-2505.14947».contDiffAt_op_of_entrywise`,
  `Papers.«arxiv-2505.14947».differentiableAt_op_of_entrywise`,
  `Papers.«arxiv-2505.14947».deriv_op_eq_deriv_pi`,
  `Papers.«arxiv-2505.14947».deriv_entrywise_eq_deriv_pi`: equivalence between the entrywise
  supremum norm and the `L^∞` matrix operator norm for smoothness and derivatives.
* `Papers.«arxiv-2505.14947».finrank_fixedSubspace_eq_one_of_simple`: dimension `1` of the
  `1`-eigenspace at a simple zero of `spectralDet`.
* `Papers.«arxiv-2505.14947».exists_contDiffAt_unitary_simple_eigenpair_at_one`: local `C^∞`
  simple `1`-eigenpair branch for a unitary curve.
* `Papers.«arxiv-2505.14947».lemma_2_3_eigenvalue_speed`: Hellmann–Feynman derivative formula
  `deriv μ k₀ = ⟪v k₀, (deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ = eigenvalueSpeed U k₀ ≠ 0`.
* `Papers.«arxiv-2505.14947».trace_abelPoisson_zpow_mul_eq_spectral`: finite-dimensional
  Abel–Poisson spectral trace identity for unitary matrices at `|t| < 1`.
* `Papers.«arxiv-2505.14947».abelPoisson_resolvent_eq`: unitary resolvent identity
  `∑' m : ℤ, t^{|m|} U^m = (1 - t^2) (1 - t U)⁻¹ (1 - t Uᴴ)⁻¹`.
* `Papers.«arxiv-2505.14947».tsum_abelPoisson_integral_eq_integral_tsum`: dominated convergence
  interchange between `∑' m : ℤ` and `∫ k : ℝ`.
* `Papers.«arxiv-2505.14947».tendsto_abelPoisson_tsum_of_summable`: Abel limit as `t → 1⁻`.

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  - Section 2, Lemma 2.3 (lines 173–183): `exists_contDiffAt_unitary_simple_eigenpair_at_one`,
    `lemma_2_3_eigenvalue_speed`.
  - Section 2, Proof of Theorem 2.2 & Theorem 2.4 (lines 151–164, 193–200):
    `trace_abelPoisson_zpow_mul_eq_spectral`, `abelPoisson_resolvent_eq`,
    `tsum_abelPoisson_integral_eq_integral_tsum`, `tendsto_abelPoisson_tsum_of_summable`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2505_14947

/-! ### Norm Equivalence Bridge and Eigenvalue Speed (Lemma 2.3) -/

section NormBridgeAndSpeed

private def matrixPiToOpCLM {n : Type*} [Fintype n] :
    (n → n → ℂ) →L[ℝ] (open scoped Matrix.Norms.Operator in Matrix n n ℂ) := by
  open scoped Matrix.Norms.Operator in
  exact LinearMap.mkContinuous
    ({ toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : (n → n → ℂ) →ₗ[ℝ] Matrix n n ℂ)
    (Fintype.card n : ℝ) fun M ↦ by
    rw [Matrix.linfty_opNorm_def]
    have hrow : ∀ i : n, ∑ j : n, ‖M i j‖₊ ≤ (Fintype.card n : NNReal) * ‖M‖₊ := fun i ↦
      (Finset.sum_le_sum fun j _ ↦
        (nnNorm_le_pi_nnNorm (M i) j).trans (nnNorm_le_pi_nnNorm M i)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact_mod_cast Finset.sup_le fun i _ ↦ hrow i

private def matrixOpToPiCLM {n : Type*} [Fintype n] :
    (open scoped Matrix.Norms.Operator in Matrix n n ℂ) →L[ℝ] (n → n → ℂ) := by
  open scoped Matrix.Norms.Operator in
  exact LinearMap.mkContinuous
    ({ toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix n n ℂ →ₗ[ℝ] (n → n → ℂ)) 1 fun M ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
    intro i; rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
    intro j; exact Matrix.norm_apply_le_linfty_opNorm M i j

/-- Smoothness (`ContDiffAt ℝ ∞`) in the entrywise supremum norm implies smoothness in the
`L^∞` matrix operator norm. -/
theorem contDiffAt_op_of_entrywise {n : Type*} [Fintype n] {U : ℝ → Matrix n n ℂ}
    {k₀ : ℝ} (hU : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ ∞ U k₀) :
    open scoped Matrix.Norms.Operator in ContDiffAt ℝ ∞ U k₀ := by
  have hpi : ContDiffAt ℝ ∞ (fun k i j ↦ U k i j) k₀ := by
    open scoped Matrix.Norms.Elementwise in exact hU
  open scoped Matrix.Norms.Operator in
  exact (matrixPiToOpCLM (n := n)).contDiff.contDiffAt.comp k₀ hpi

/-- Differentiability in the entrywise supremum norm implies differentiability in the
`L^∞` matrix operator norm. -/
theorem differentiableAt_op_of_entrywise {n : Type*} [Finite n] {U : ℝ → Matrix n n ℂ}
    {k₀ : ℝ} (hU : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀) :
    open scoped Matrix.Norms.Operator in DifferentiableAt ℝ U k₀ := by
  cases nonempty_fintype n
  have hpi : DifferentiableAt ℝ (fun k i j ↦ U k i j) k₀ := by
    open scoped Matrix.Norms.Elementwise in exact hU
  open scoped Matrix.Norms.Operator in
  exact (matrixPiToOpCLM (n := n)).differentiableAt.comp k₀ hpi

/-- The derivative of `U : ℝ → Matrix n n ℂ` with respect to the `L^∞` operator norm agrees
entrywise with the derivative of `k ↦ (U k : n → n → ℂ)`. -/
theorem deriv_op_eq_deriv_pi {n : Type*} [Finite n] (U : ℝ → Matrix n n ℂ) (k₀ : ℝ) :
    (open scoped Matrix.Norms.Operator in _root_.deriv U k₀) =
      (_root_.deriv (fun k ↦ (U k : n → n → ℂ)) k₀ : Matrix n n ℂ) := by
  cases nonempty_fintype n
  by_cases hU : DifferentiableAt ℝ (fun k i j ↦ U k i j) k₀
  · open scoped Matrix.Norms.Operator in
    exact ((matrixPiToOpCLM (n := n)).hasFDerivAt.comp_hasDerivAt k₀ hU.hasDerivAt).deriv
  · have hnot : open scoped Matrix.Norms.Operator in ¬ DifferentiableAt ℝ U k₀ := fun hop ↦ by
      open scoped Matrix.Norms.Operator in
      exact hU ((matrixOpToPiCLM (n := n)).differentiableAt.comp k₀ hop)
    have h1 : (open scoped Matrix.Norms.Operator in _root_.deriv U k₀) = 0 := by
      open scoped Matrix.Norms.Operator in exact deriv_zero_of_not_differentiableAt hnot
    have h2 : _root_.deriv (fun k ↦ (U k : n → n → ℂ)) k₀ = 0 :=
      deriv_zero_of_not_differentiableAt hU
    exact h1.trans (congrArg (fun M : n → n → ℂ ↦ (M : Matrix n n ℂ)) h2).symm

/-- The derivative of `U : ℝ → Matrix n n ℂ` with respect to the entrywise supremum norm agrees
with the derivative of `k ↦ (U k : n → n → ℂ)`. -/
theorem deriv_entrywise_eq_deriv_pi {n : Type*} (U : ℝ → Matrix n n ℂ) (k₀ : ℝ) :
    (open scoped Matrix.Norms.Elementwise in _root_.deriv U k₀) =
      (_root_.deriv (fun k ↦ (U k : n → n → ℂ)) k₀ : Matrix n n ℂ) := rfl

/-- `spectralDet U k` rewritten in the scalar-shift form `(U k - (1 : ℂ) • 1).det`. -/
theorem spectralDet_eq_det_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : ℝ → Matrix n n ℂ) :
    spectralDet U = fun k ↦ (U k - (1 : ℂ) • (1 : Matrix n n ℂ)).det := by
  funext k
  simp

/-- A `C^∞` matrix curve in the entrywise norm is continuous on a neighborhood of `k₀`. -/
theorem entrywise_contDiffAt_to_continuousAt {n : Type*} [Fintype n] {U : ℝ → Matrix n n ℂ}
    {k₀ : ℝ} (hU : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ ∞ U k₀) :
    ∀ᶠ k in 𝓝 k₀, ContinuousAt U k := by
  open scoped Matrix.Norms.Elementwise in
  exact ((hU.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ from by simp)).eventually (by simp)).mono
    fun _ hk ↦ hk.continuousAt

section FixedSubspaceSpeed

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanLin_eq_of_mem_unitaryGroup {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) (v : EuclideanSpace ℂ n) :
    ‖M.toEuclideanLin v‖ = ‖v‖ := by
  have hisom := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := M)).mp hM v v
  rw [Matrix.toEuclideanCLM_apply, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at hisom
  have hsqR : ‖M.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hisom
  nlinarith [norm_nonneg (M.toEuclideanLin v), norm_nonneg v]

/-- Trace of the rank-one outer product `v vᴴ` against `B` equals `⟪v, B v⟫`. -/
theorem trace_vecMulVec_mul_eq_inner (v : EuclideanSpace ℂ n) (B : Matrix n n ℂ) :
    (Matrix.vecMulVec v.ofLp (star v.ofLp) * B).trace = ⟪v, B.toEuclideanLin v⟫_ℂ := by
  have happly : ∀ i : n, (B.toEuclideanLin v).ofLp i = ∑ j : n, B i j * v.ofLp j := fun i ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, happly, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- At a simple zero `k₀` of `spectralDet U` for a normal (in particular unitary) differentiable
matrix family `U`, the invariant subspace `fixedSubspace (U k₀)` has dimension `1`. -/
theorem finrank_fixedSubspace_eq_one_of_simple {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hnorm : IsStarNormal (U k₀))
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hdet0 : spectralDet U k₀ = 0) (hderiv0 : deriv (spectralDet U) k₀ ≠ 0) :
    Module.finrank ℂ (fixedSubspace (U k₀)) = 1 := by
  have hU_diff_op : open scoped Matrix.Norms.Operator in DifferentiableAt ℝ U k₀ :=
    differentiableAt_op_of_entrywise hUdiff
  have hdet_sub : (U k₀ - (1 : ℂ) • (1 : Matrix n n ℂ)).det = 0 := by
    simpa [spectralDet_def] using hdet0
  have hderiv_sub : deriv (fun k ↦ (U k - (1 : ℂ) • (1 : Matrix n n ℂ)).det) k₀ ≠ 0 := by
    simpa [spectralDet_eq_det_sub_smul_one] using hderiv0
  rw [fixedSubspace_def]
  have h1 := open scoped Matrix.Norms.Operator in
    Matrix.finrank_ker_eq_one_of_deriv_det_sub_smul_ne_zero hU_diff_op hnorm hdet_sub hderiv_sub
  rw [show (1 : ℂ) • (1 : Matrix n n ℂ) = 1 from one_smul ℂ _] at h1
  exact h1

/-- Existence of smooth local simple `1`-eigenpair branches and the Hellmann–Feynman
eigenvalue-speed identity for a unitary matrix curve at a simple zero of `spectralDet`. -/
theorem exists_contDiffAt_unitary_simple_eigenpair_at_one
    {U : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hUsmooth : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ ∞ U k₀)
    (hdet0 : spectralDet U k₀ = 0)
    (hderiv0 : deriv (spectralDet U) k₀ ≠ 0) :
    ∃ (μ : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ n),
      μ k₀ = 1 ∧ ContDiffAt ℝ ∞ μ k₀ ∧ ContDiffAt ℝ ∞ v k₀ ∧
      (∀ᶠ k in 𝓝 k₀,
        ‖v k‖ = 1 ∧ (U k).toEuclideanLin (v k) = μ k • v k ∧ ‖μ k‖ = 1 ∧
        μ k = ⟪v k, (U k).toEuclideanLin (v k)⟫_ℂ ∧
        μ k = (Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) * U k).trace) ∧
      deriv μ k₀ = ⟪v k₀, (open scoped Matrix.Norms.Elementwise in deriv U k₀).toEuclideanLin
        (v k₀)⟫_ℂ ∧
      deriv μ k₀ = eigenvalueSpeed U k₀ ∧
      eigenvalueSpeed U k₀ ≠ 0 ∧
      (∃ r > 0, ∀ᶠ k in 𝓝 k₀, ∀ z ∈ Metric.ball (1 : ℂ) r,
        (U k).charpoly.IsRoot z → z = μ k) := by
  have hnorm : IsStarNormal (U k₀) := isStarNormal_of_mem_unitary (hU k₀)
  have hU_op : open scoped Matrix.Norms.Operator in ContDiffAt ℝ ∞ U k₀ :=
    contDiffAt_op_of_entrywise hUsmooth
  have hU_diff_op : open scoped Matrix.Norms.Operator in DifferentiableAt ℝ U k₀ := by
    open scoped Matrix.Norms.Operator in exact hU_op.differentiableAt (by simp)
  have hU_diff_e : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀ := by
    open scoped Matrix.Norms.Elementwise in exact hUsmooth.differentiableAt (by simp)
  have hdet_sub : (U k₀ - (1 : ℂ) • (1 : Matrix n n ℂ)).det = 0 := by
    simpa [spectralDet_def] using hdet0
  have hderiv_sub : deriv (fun k ↦ (U k - (1 : ℂ) • (1 : Matrix n n ℂ)).det) k₀ ≠ 0 := by
    simpa [spectralDet_eq_det_sub_smul_one] using hderiv0
  obtain ⟨hroot, hsimple_poly⟩ := open scoped Matrix.Norms.Operator in
    Matrix.isSimpleRoot_charpoly_of_deriv_det_sub_smul_ne_zero hU_diff_op hnorm hdet_sub hderiv_sub
  have hfin_ker : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple hnorm hU_diff_e hdet0 hderiv0
  obtain ⟨μ, v, hμ₀, hμ_smooth, hv_smooth, heig, r, hr_pos, huniq⟩ :=
    open scoped Matrix.Norms.Operator in
    Matrix.exists_contDiffAt_simple_eigenpair hU_op hroot hsimple_poly
  have heig_all : ∀ᶠ k in 𝓝 k₀,
      ‖v k‖ = 1 ∧ (U k).toEuclideanLin (v k) = μ k • v k ∧ ‖μ k‖ = 1 ∧
      μ k = ⟪v k, (U k).toEuclideanLin (v k)⟫_ℂ ∧
      μ k = (Matrix.vecMulVec (v k).ofLp (star (v k).ofLp) * U k).trace := by
    filter_upwards [heig] with k ⟨hvn, hUv⟩
    have hμn : ‖μ k‖ = 1 := by
      have hnorm_eq := norm_toEuclideanLin_eq_of_mem_unitaryGroup (hU k) (v k)
      rwa [hUv, norm_smul, hvn, mul_one] at hnorm_eq
    have hinner : μ k = ⟪v k, (U k).toEuclideanLin (v k)⟫_ℂ := by
      rw [hUv, inner_smul_right, inner_self_eq_norm_sq_to_K, hvn]; norm_num
    exact ⟨hvn, hUv, hμn, hinner, by rw [trace_vecMulVec_mul_eq_inner, hinner]⟩
  have hveig_self : (U k₀).toEuclideanLin (v k₀) = v k₀ := by
    have hself := heig.self_of_nhds.2; rwa [hμ₀, one_smul] at hself
  have hvn₀ : ‖v k₀‖ = 1 := heig.self_of_nhds.1
  have hhf : deriv μ k₀ =
      ⟪v k₀, (open scoped Matrix.Norms.Elementwise in deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ := by
    have hhf_op := open scoped Matrix.Norms.Operator in
      Matrix.deriv_eigenvalue_of_isStarNormal hU_diff_op (hμ_smooth.differentiableAt (by simp))
        (hv_smooth.differentiableAt (by simp)) hnorm hvn₀ (heig.mono fun _ h ↦ h.2)
    rwa [deriv_op_eq_deriv_pi, ← deriv_entrywise_eq_deriv_pi] at hhf_op
  have hspeed_eq : eigenvalueSpeed U k₀ =
      ⟪v k₀, (open scoped Matrix.Norms.Elementwise in deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ :=
    eigenvalueSpeed_eq_inner_of_finrank_eq_one hfin_ker hveig_self hvn₀
  have hne : eigenvalueSpeed U k₀ ≠ 0 := by
    rw [hspeed_eq, deriv_entrywise_eq_deriv_pi, ← deriv_op_eq_deriv_pi U k₀]
    exact open scoped Matrix.Norms.Operator in
      Matrix.inner_deriv_ne_zero_of_deriv_det_sub_smul_ne_zero hU_diff_op hnorm hdet_sub
        hderiv_sub (by simpa only [one_smul] using hveig_self) hvn₀
  exact ⟨μ, v, hμ₀, hμ_smooth, hv_smooth, heig_all, hhf, hhf.trans hspeed_eq.symm, hne,
    r, hr_pos, huniq⟩

/-- Along any differentiable eigenpair branch `(μ, v)` passing through `μ k₀ = 1` and `‖v k₀‖ = 1`
at a simple zero `k₀` of `spectralDet U`, the eigenvalue derivative satisfies
`deriv μ k₀ = ⟪v k₀, (deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ = eigenvalueSpeed U k₀ ≠ 0`. -/
theorem lemma_2_3_eigenvalue_speed
    {U : ℝ → Matrix n n ℂ} {μ : ℝ → ℂ} {v : ℝ → EuclideanSpace ℂ n} {k₀ : ℝ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hsimple : HasSimpleUnitZeros U)
    (hdet0 : spectralDet U k₀ = 0)
    (hμdiff : DifferentiableAt ℝ μ k₀)
    (hvdiff : DifferentiableAt ℝ v k₀)
    (hμ₀ : μ k₀ = 1)
    (hvn₀ : ‖v k₀‖ = 1)
    (heig : ∀ᶠ k in 𝓝 k₀, (U k).toEuclideanLin (v k) = μ k • v k) :
    deriv μ k₀ =
        ⟪v k₀, (open scoped Matrix.Norms.Elementwise in deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ ∧
      deriv μ k₀ = eigenvalueSpeed U k₀ ∧ eigenvalueSpeed U k₀ ≠ 0 := by
  have hnorm : IsStarNormal (U k₀) := isStarNormal_of_mem_unitary (hU k₀)
  have hU_diff_op : open scoped Matrix.Norms.Operator in DifferentiableAt ℝ U k₀ :=
    differentiableAt_op_of_entrywise hUdiff
  have hdet_sub : (U k₀ - (1 : ℂ) • (1 : Matrix n n ℂ)).det = 0 := by
    simpa [spectralDet_def] using hdet0
  have hderiv0 : deriv (spectralDet U) k₀ ≠ 0 := (hasSimpleUnitZeros_iff U).mp hsimple k₀ hdet0
  have hderiv_sub : deriv (fun k ↦ (U k - (1 : ℂ) • (1 : Matrix n n ℂ)).det) k₀ ≠ 0 := by
    simpa [spectralDet_eq_det_sub_smul_one] using hderiv0
  have hfin_ker : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple hnorm hUdiff hdet0 hderiv0
  have hveig_self : (U k₀).toEuclideanLin (v k₀) = v k₀ := by
    have hself := heig.self_of_nhds; rwa [hμ₀, one_smul] at hself
  have hhf : deriv μ k₀ =
      ⟪v k₀, (open scoped Matrix.Norms.Elementwise in deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ := by
    have hhf_op := open scoped Matrix.Norms.Operator in
      Matrix.deriv_eigenvalue_of_isStarNormal hU_diff_op hμdiff hvdiff hnorm hvn₀ heig
    rwa [deriv_op_eq_deriv_pi, ← deriv_entrywise_eq_deriv_pi] at hhf_op
  have hspeed_eq : eigenvalueSpeed U k₀ =
      ⟪v k₀, (open scoped Matrix.Norms.Elementwise in deriv U k₀).toEuclideanLin (v k₀)⟫_ℂ :=
    eigenvalueSpeed_eq_inner_of_finrank_eq_one hfin_ker hveig_self hvn₀
  have hne : eigenvalueSpeed U k₀ ≠ 0 := by
    rw [hspeed_eq, deriv_entrywise_eq_deriv_pi, ← deriv_op_eq_deriv_pi U k₀]
    exact open scoped Matrix.Norms.Operator in
      Matrix.inner_deriv_ne_zero_of_deriv_det_sub_smul_ne_zero hU_diff_op hnorm hdet_sub
        hderiv_sub (by simpa only [one_smul] using hveig_self) hvn₀
  exact ⟨hhf, hhf.trans hspeed_eq.symm, hne⟩

end FixedSubspaceSpeed

end NormBridgeAndSpeed

/-! ### Abel–Poisson Kernel, Matrix Trace Identity, and Resolvent -/

section AbelPoissonIdentity

/-- A `ℤ`-indexed series sums to `s₁ + s₂` when its nonnegative and negative halves sum to `s₁`
and `s₂`. -/
theorem hasSum_int_of_nat_negSucc {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f : ℤ → E} {s₁ s₂ : E}
    (h₁ : HasSum (fun n : ℕ ↦ f (n : ℤ)) s₁)
    (h₂ : HasSum (fun n : ℕ ↦ f (Int.negSucc n)) s₂) :
    HasSum f (s₁ + s₂) := by
  classical
  let f₁ : ℤ → E := fun m ↦ if 0 ≤ m then f m else 0
  let f₂ : ℤ → E := fun m ↦ if m < 0 then f m else 0
  have hf₁ : HasSum f₁ s₁ := by
    rw [← Function.Injective.hasSum_iff (Nat.cast_injective (R := ℤ)) fun m hm ↦ by
      simp only [f₁, ite_eq_right_iff]
      intro h0
      exact (hm ⟨m.toNat, Int.toNat_of_nonneg h0⟩).elim]
    refine h₁.congr_fun fun n ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h
  have hf₂ : HasSum f₂ s₂ := by
    rw [← Function.Injective.hasSum_iff (fun _ _ h ↦ Int.negSucc.inj h) fun m hm ↦ by
      simp only [f₂, ite_eq_right_iff]
      intro h0
      exact (hm ⟨(-m).toNat - 1, by omega⟩).elim]
    refine h₂.congr_fun fun n ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.negSucc_lt_zero n) h
  refine (hf₁.add hf₂).congr_fun fun m ↦ ?_
  by_cases hm : 0 ≤ m <;> simp [f₁, f₂, hm, not_lt.mpr, lt_of_not_ge]

/-- A `ℤ`-indexed series is summable iff its nonnegative and negative halves are summable. -/
theorem summable_int_iff_nat_negSucc {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] {f : ℤ → E} :
    Summable f ↔ Summable (fun n : ℕ ↦ f (n : ℤ)) ∧ Summable (fun n : ℕ ↦ f (Int.negSucc n)) :=
  ⟨fun hf ↦ ⟨hf.comp_injective (Nat.cast_injective (R := ℤ)),
      hf.comp_injective (show Function.Injective Int.negSucc from fun _ _ h ↦ Int.negSucc.inj h)⟩,
   fun ⟨h₁, h₂⟩ ↦ (hasSum_int_of_nat_negSucc h₁.hasSum h₂.hasSum).summable⟩

/-- Splitting `∑' m : ℤ, f m` into the sum over `ℕ` and `Int.negSucc`. -/
theorem tsum_int_eq_tsum_nat_add_negSucc {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {f : ℤ → E} (hf : Summable f) :
    ∑' m : ℤ, f m = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) :=
  let ⟨h₁, h₂⟩ := summable_int_iff_nat_negSucc.mp hf
  (hasSum_int_of_nat_negSucc h₁.hasSum h₂.hasSum).tsum_eq

/-- Scalar circle Abel–Poisson identity: for `|t| < 1` and `‖z‖ = 1`,
`∑' m : ℤ, t^{|m|} z^m = (1 - t^2) / ‖t - z‖^2`. -/
theorem hasSum_scalar_abelPoisson {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun m : ℤ ↦ (t ^ m.natAbs : ℂ) * z ^ m)
      ((((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hinv_eq_star : z⁻¹ = star z := (mul_eq_one_iff_inv_eq₀ hz0).mp <| by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hnorm_inv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have htz_norm : ‖(t : ℂ) * z‖ < 1 := by rwa [norm_mul, Complex.norm_real, hz, mul_one]
  have htzinv_norm : ‖(t : ℂ) * z⁻¹‖ < 1 := by rwa [norm_mul, Complex.norm_real, hnorm_inv, mul_one]
  have hpos : HasSum (fun n : ℕ ↦ (t ^ (n : ℤ).natAbs : ℂ) * z ^ (n : ℤ))
      (1 - (t : ℂ) * z)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one htz_norm).congr_fun fun n ↦ by simp [mul_pow]
  have hneg : HasSum (fun n : ℕ ↦ (t ^ (Int.negSucc n).natAbs : ℂ) * z ^ (Int.negSucc n))
      (((t : ℂ) * z⁻¹) * (1 - (t : ℂ) * z⁻¹)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one htzinv_norm).mul_left ((t : ℂ) * z⁻¹)).congr_fun fun n ↦ by
      simp only [Int.natAbs_negSucc, zpow_negSucc, mul_pow, inv_pow]; rw [pow_succ']; ring
  let d₁ : ℂ := 1 - (t : ℂ) * z
  let d₂ : ℂ := 1 - (t : ℂ) * z⁻¹
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_real, hz, mul_one, Real.norm_eq_abs] at this; linarith
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_real, hnorm_inv, mul_one, Real.norm_eq_abs] at this
    linarith
  have hprod : d₁ * d₂ = ((‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ((t : ℂ) - z) * star ((t : ℂ) - z) = ((‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [← hsq, star_sub, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← hinv_eq_star]
    dsimp [d₁, d₂]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    calc (1 - (t : ℂ) * z) * (1 - (t : ℂ) * z⁻¹)
        = 1 - (t : ℂ) * z - (t : ℂ) * z⁻¹ + (t : ℂ) ^ 2 * (z * z⁻¹) := by ring
      _ = z * z⁻¹ - (t : ℂ) * z - (t : ℂ) * z⁻¹ + (t : ℂ) ^ 2 := by rw [hzz, mul_one]
      _ = ((t : ℂ) - z) * ((t : ℂ) - z⁻¹) := by
        calc z * z⁻¹ - (t : ℂ) * z - (t : ℂ) * z⁻¹ + (t : ℂ) ^ 2
            = (t : ℂ) ^ 2 - (t : ℂ) * z⁻¹ - (t : ℂ) * z + z * z⁻¹ := by ring
          _ = ((t : ℂ) - z) * ((t : ℂ) - z⁻¹) := by ring
  have hnum : d₂ + ((t : ℂ) * z⁻¹) * d₁ = ((1 - t ^ 2 : ℝ) : ℂ) := by
    dsimp [d₁, d₂]
    calc (1 - (t : ℂ) * z⁻¹) + ((t : ℂ) * z⁻¹) * (1 - (t : ℂ) * z)
        = 1 - (t : ℂ) ^ 2 * (z⁻¹ * z) := by ring
      _ = ((1 - t ^ 2 : ℝ) : ℂ) := by rw [inv_mul_cancel₀ hz0, mul_one]; push_cast; ring
  have halg : d₁⁻¹ + ((t : ℂ) * z⁻¹) * d₂⁻¹ =
      (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← hnum, ← hprod]; field_simp [hd₁, hd₂]
  exact halg ▸ hasSum_int_of_nat_negSucc hpos hneg

/-- Summability of `m ↦ |t|^|m|` over `ℤ` for `|t| < 1`. -/
theorem summable_abs_pow_natAbs {t : ℝ} (ht : |t| < 1) :
    Summable (fun m : ℤ ↦ |t| ^ m.natAbs) := by
  rw [summable_int_iff_nat_negSucc]
  exact ⟨by simpa using summable_geometric_of_lt_one (abs_nonneg t) ht,
    by simpa [Int.natAbs_negSucc, pow_succ'] using
      (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left |t|⟩

section MatrixPoissonAndResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Pointwise trace bound for `U^m * A` when `U` is unitary and `A` has entrywise bound `M`. -/
theorem norm_trace_zpow_mul_le_at {U A : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j : n, ‖A i j‖ ≤ M) (m : ℤ) :
    ‖(U ^ m * A).trace‖ ≤ (Fintype.card n : ℝ) ^ 2 * M :=
  norm_trace_zpow_mul_le (U := fun _ ↦ U) (A := fun _ ↦ A) (fun _ ↦ hU) hM (fun _ ↦ hA) 0 m

private lemma norm_diag_eq_one_of_unitary_conj {U V : Matrix n n ℂ} {d : n → ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (hUVd : U = V * Matrix.diagonal d * star V) (i : n) :
    ‖d i‖ = 1 := by
  have hV_left : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hstarU : star U = V * Matrix.diagonal (star d) * star V := by
    rw [hUVd, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hcalc : star U * U = V * Matrix.diagonal (fun j ↦ star (d j) * d j) * star V := by
    rw [hstarU, hUVd]
    calc V * Matrix.diagonal (star d) * star V * (V * Matrix.diagonal d * star V)
        = V * (Matrix.diagonal (star d) * ((star V * V) * Matrix.diagonal d)) * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j ↦ star (d j) * d j) * star V := by
        rw [hV_left, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; rfl
  rw [Matrix.mem_unitaryGroup_iff'.mp hU] at hcalc
  have hdiag : Matrix.diagonal (fun j ↦ star (d j) * d j) = 1 := by
    calc Matrix.diagonal (fun j ↦ star (d j) * d j)
        = star V * (V * Matrix.diagonal (fun j ↦ star (d j) * d j) * star V) * V := by
          simp only [Matrix.mul_assoc, hV_left, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hV_left, Matrix.one_mul]
      _ = 1 := by rw [← hcalc, Matrix.mul_one, hV_left]
  have hi := congrFun (congrFun hdiag i) i
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
  have hnsq : (‖d i‖ ^ 2 : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simpa [Complex.star_def] using hi
  have hsqR : ‖d i‖ ^ 2 = 1 := by exact_mod_cast hnsq
  nlinarith [norm_nonneg (d i)]

private lemma zpow_unitary_conj_diagonal {U V : Matrix n n ℂ} {d : n → ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (hUVd : U = V * Matrix.diagonal d * star V) (m : ℤ) :
    U ^ m = V * Matrix.diagonal (fun i ↦ d i ^ m) * star V := by
  have hV_left : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_right : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hpow : ∀ k : ℕ, ∀ (M : Matrix n n ℂ) (e : n → ℂ),
      M = V * Matrix.diagonal e * star V →
      M ^ k = V * Matrix.diagonal (fun i ↦ e i ^ k) * star V := fun k M e hMe ↦ by
    induction k with
    | zero => simp [pow_zero, hV_right]
    | succ k ih =>
      rw [pow_succ, ih, hMe]
      calc V * Matrix.diagonal (fun i ↦ e i ^ k) * star V * (V * Matrix.diagonal e * star V)
          = V * (Matrix.diagonal (fun i ↦ e i ^ k) * ((star V * V) * Matrix.diagonal e)) *
              star V := by simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i ↦ e i ^ (k + 1)) * star V := by
          rw [hV_left, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]
  cases m with
  | ofNat k => simpa using hpow k U d hUVd
  | negSucc k =>
    have hd_ne : ∀ i : n, d i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp <| by
      rw [norm_diag_eq_one_of_unitary_conj hU hV hUVd i]; norm_num
    have hinv_eq : U⁻¹ = V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * star V := by
      apply Matrix.inv_eq_right_inv
      rw [hUVd]
      calc V * Matrix.diagonal d * star V * (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * star V)
          = V * (Matrix.diagonal d * ((star V * V) * Matrix.diagonal (fun i ↦ (d i)⁻¹))) *
              star V := by simp only [Matrix.mul_assoc]
        _ = V * 1 * star V := by
          rw [hV_left, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [hd_ne]
            · simp [hij]
          rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hV_right]
    rw [zpow_negSucc, ← Matrix.inv_pow']
    simpa [zpow_negSucc] using hpow (k + 1) U⁻¹ (fun i ↦ (d i)⁻¹) hinv_eq

private lemma star_mul_mul_diag_eq_inner (V A : Matrix n n ℂ) (i : n) :
    (star V * A * V) i i =
      ⟪V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)),
        A.toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ := by
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, EuclideanSpace.inner_single_left, map_one,
    one_mul, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.star_eq_conjTranspose, PiLp.single_apply]

/-- Unitary matrix Abel–Poisson spectral trace identity: for `U = V * diag(d) * Vᴴ ∈ U(n)`,
`A ∈ M_n(ℂ)`, and `|t| < 1`, `(1 / (2 * π)) * ∑' m : ℤ, t^{|m|} tr(U^m A)` equals the weighted
sum of the circle Poisson kernel at eigenvalues `d i` against `⟪v_i, A v_i⟫`. -/
theorem trace_abelPoisson_zpow_mul_eq_spectral
    {U V : Matrix n n ℂ} {d : n → ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (hUVd : U = V * Matrix.diagonal d * star V) (A : Matrix n n ℂ) {t : ℝ} (ht : |t| < 1) :
    (1 / (2 * Real.pi : ℂ)) * (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U ^ m * A).trace) =
      (1 / (2 * Real.pi : ℂ)) * ∑ i : n,
        (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - d i‖ ^ 2 : ℝ) : ℂ) *
          ⟪V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)),
            A.toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ := by
  congr 1
  have htrace : ∀ m : ℤ, (U ^ m * A).trace = ∑ i : n, d i ^ m * (star V * A * V) i i := fun m ↦ by
    rw [zpow_unitary_conj_diagonal hU hV hUVd m]
    have hcyc : (V * Matrix.diagonal (fun i ↦ d i ^ m) * star V * A).trace =
        (Matrix.diagonal (fun i ↦ d i ^ m) * (star V * A * V)).trace := by
      calc (V * Matrix.diagonal (fun i ↦ d i ^ m) * star V * A).trace
          = (V * (Matrix.diagonal (fun i ↦ d i ^ m) * (star V * A))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i ↦ d i ^ m) * (star V * A) * V).trace :=
          Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_i : ∀ i : n,
      HasSum (fun m : ℤ ↦ (t ^ m.natAbs : ℂ) * d i ^ m * (star V * A * V) i i)
        ((((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - d i‖ ^ 2 : ℝ) : ℂ) *
          ⟪V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)),
            A.toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) :=
    fun i ↦ by
      rw [← star_mul_mul_diag_eq_inner]
      exact (hasSum_scalar_abelPoisson ht (norm_diag_eq_one_of_unitary_conj hU hV hUVd i)).mul_right
        _
  have hsum := hasSum_sum (s := (Finset.univ : Finset n)) fun i _ ↦ hsum_i i
  refine (hsum.congr_fun fun m ↦ ?_).tsum_eq
  rw [htrace m, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma summable_zpow_smul_of_unitary {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {t : ℝ} (ht : |t| < 1) :
    open scoped Matrix.Norms.Elementwise in
    Summable (fun m : ℕ ↦ ((t : ℂ) • U) ^ m) := by
  open scoped Matrix.Norms.Elementwise in
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun m ↦ ?_
  open scoped Matrix.Norms.Elementwise in
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  open scoped Matrix.Norms.Elementwise in
  refine mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) m) ?_
  open scoped Matrix.Norms.Elementwise in
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  simpa only [zpow_natCast] using entry_norm_bound_of_unitary (zpow_mem_unitaryGroup hU m) i j

private lemma matrix_tsum_pow_eq_one_sub_inv {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {t : ℝ} (ht : |t| < 1) :
    (open scoped Matrix.Norms.Elementwise in (∑' m : ℕ, ((t : ℂ) • U) ^ m)) =
        (1 - (t : ℂ) • U)⁻¹ ∧
      (1 - (t : ℂ) • U).det ≠ 0 := by
  open scoped Matrix.Norms.Elementwise in
  have h1 : (1 - (t : ℂ) • U) * (∑' m : ℕ, ((t : ℂ) • U) ^ m) = 1 :=
    (summable_zpow_smul_of_unitary hU ht).one_sub_mul_tsum_pow
  have hdet : (1 - (t : ℂ) • U).det ≠ 0 := fun h0 ↦ by
    have hmul := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hmul; exact zero_ne_one hmul
  exact ⟨(Matrix.inv_eq_right_inv h1).symm, hdet⟩

/-- Resolvent identity for the Abel–Poisson regularization of a unitary matrix: for
`U ∈ Matrix.unitaryGroup n ℂ` and `|t| < 1`,
`∑' m : ℤ, (t ^ m.natAbs : ℂ) • U ^ m = ((1 - t ^ 2 : ℝ) : ℂ) • ((1 - t U)⁻¹ * (1 - t Uᴴ)⁻¹)`. -/
theorem abelPoisson_resolvent_eq {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {t : ℝ} (ht : |t| < 1) :
    ∑' m : ℤ, (t ^ m.natAbs : ℂ) • U ^ m =
      ((1 - t ^ 2 : ℝ) : ℂ) • ((1 - (t : ℂ) • U)⁻¹ * (1 - (t : ℂ) • Uᴴ)⁻¹) := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Uᴴ)ᴴ * Uᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  obtain ⟨hpos_tsum, hdet_pos⟩ := matrix_tsum_pow_eq_one_sub_inv hU ht
  obtain ⟨hneg_base, hdet_neg⟩ := matrix_tsum_pow_eq_one_sub_inv hUstar ht
  have hpos_sum : HasSum (fun m : ℕ ↦ (t ^ (m : ℤ).natAbs : ℂ) • U ^ (m : ℤ))
      (1 - (t : ℂ) • U)⁻¹ := by
    have hs := (summable_zpow_smul_of_unitary hU ht).hasSum
    rw [hpos_tsum] at hs
    refine hs.congr_fun fun m ↦ ?_
    simp [smul_pow, ← Complex.ofReal_pow]
  have hneg_sum : HasSum (fun m : ℕ ↦ (t ^ (Int.negSucc m).natAbs : ℂ) • U ^ (Int.negSucc m))
      (((t : ℂ) • Uᴴ) * (1 - (t : ℂ) • Uᴴ)⁻¹) := by
    have hs := ((summable_zpow_smul_of_unitary hUstar ht).hasSum).mul_left ((t : ℂ) • Uᴴ)
    rw [hneg_base] at hs
    refine hs.congr_fun fun m ↦ ?_
    have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hU)
    rw [Int.natAbs_negSucc, zpow_negSucc, ← Matrix.inv_pow', hinv, smul_pow, pow_succ']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (t : ℂ)]
    rw [← Complex.ofReal_pow, pow_succ']
  rw [(hasSum_int_of_nat_negSucc hpos_sum hneg_sum).tsum_eq]
  have hhmul_l : (1 - (t : ℂ) • U) * (1 - (t : ℂ) • U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_pos)
  have hlinv_r : (1 - (t : ℂ) • U)⁻¹ * (1 - (t : ℂ) • U) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_pos)
  have hrinv_l : (1 - (t : ℂ) • Uᴴ) * (1 - (t : ℂ) • Uᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_neg)
  have hcomm_inv_Ustar : Commute (1 - (t : ℂ) • U)⁻¹ ((t : ℂ) • Uᴴ) := by
    have hc1 : Commute (1 - (t : ℂ) • U) ((t : ℂ) • Uᴴ) := by
      have hUU : U * Uᴴ = Uᴴ * U :=
        (Unitary.mul_star_self_of_mem hU).trans (Unitary.star_mul_self_of_mem hU).symm
      simp only [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hUU]
    calc (1 - (t : ℂ) • U)⁻¹ * ((t : ℂ) • Uᴴ)
        = (1 - (t : ℂ) • U)⁻¹ * (((t : ℂ) • Uᴴ) * ((1 - (t : ℂ) • U) * (1 - (t : ℂ) • U)⁻¹)) := by
          rw [hhmul_l, mul_one]
      _ = (1 - (t : ℂ) • U)⁻¹ *
            ((((t : ℂ) • Uᴴ) * (1 - (t : ℂ) • U)) * (1 - (t : ℂ) • U)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (1 - (t : ℂ) • U)⁻¹ *
            (((1 - (t : ℂ) • U) * ((t : ℂ) • Uᴴ)) * (1 - (t : ℂ) • U)⁻¹) := by rw [← hc1.eq]
      _ = ((t : ℂ) • Uᴴ) * (1 - (t : ℂ) • U)⁻¹ := by
        rw [← Matrix.mul_assoc (1 - (t : ℂ) • U)⁻¹,
          ← Matrix.mul_assoc (1 - (t : ℂ) • U)⁻¹, hlinv_r, one_mul]
  have hid : (1 - (t : ℂ) • Uᴴ) + ((t : ℂ) • Uᴴ) * (1 - (t : ℂ) • U) =
      ((1 - t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    simp only [mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU]
    ext i j; by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  calc (1 - (t : ℂ) • U)⁻¹ + (t : ℂ) • Uᴴ * (1 - (t : ℂ) • Uᴴ)⁻¹
      = (1 - (t : ℂ) • U)⁻¹ * (1 - (t : ℂ) • Uᴴ) * (1 - (t : ℂ) • Uᴴ)⁻¹ +
          (t : ℂ) • Uᴴ * ((1 - (t : ℂ) • U)⁻¹ * (1 - (t : ℂ) • U)) * (1 - (t : ℂ) • Uᴴ)⁻¹ := by
        rw [Matrix.mul_assoc, hrinv_l, mul_one, hlinv_r, mul_one]
    _ = (1 - (t : ℂ) • U)⁻¹ * ((1 - (t : ℂ) • Uᴴ) + ((t : ℂ) • Uᴴ) * (1 - (t : ℂ) • U)) *
          (1 - (t : ℂ) • Uᴴ)⁻¹ := by
        have hstep : (t : ℂ) • Uᴴ * ((1 - (t : ℂ) • U)⁻¹ * (1 - (t : ℂ) • U)) =
            (1 - (t : ℂ) • U)⁻¹ * ((t : ℂ) • Uᴴ * (1 - (t : ℂ) • U)) := by
          rw [← Matrix.mul_assoc, hcomm_inv_Ustar.symm.eq, Matrix.mul_assoc]
        rw [hstep, mul_add, add_mul, Matrix.mul_assoc]
    _ = ((1 - t ^ 2 : ℝ) : ℂ) • ((1 - (t : ℂ) • U)⁻¹ * (1 - (t : ℂ) • Uᴴ)⁻¹) := by
      rw [hid, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Continuity of `x ↦ U x ^ m` for a continuous unitary matrix family over any topological
space `X`. -/
theorem continuous_zpow_unitary {X : Type*} [TopologicalSpace X] {U : X → Matrix n n ℂ}
    (hUc : Continuous U) (hU : ∀ x : X, U x ∈ Matrix.unitaryGroup n ℂ) (m : ℤ) :
    Continuous (fun x : X ↦ U x ^ m) := by
  have hpow : ∀ r : ℕ, Continuous (fun x : X ↦ U x ^ r) := fun r ↦ by
    induction r with
    | zero => simpa only [pow_zero] using continuous_const
    | succ r ih => simpa only [pow_succ] using ih.matrix_mul hUc
  cases m with
  | ofNat r => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow r
  | negSucc r =>
    have heq : (fun x : X ↦ U x ^ Int.negSucc r) = fun x ↦ (U x)ᴴ ^ (r + 1) := funext fun x ↦ by
      rw [zpow_negSucc, ← Matrix.inv_pow',
        Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem (hU x)), Matrix.star_eq_conjTranspose]
    have hpow_star : ∀ s : ℕ, Continuous (fun x : X ↦ (U x)ᴴ ^ s) := fun s ↦ by
      induction s with
      | zero => simpa only [pow_zero] using continuous_const
      | succ s ih => simpa only [pow_succ] using ih.matrix_mul hUc.matrix_conjTranspose
    rw [heq]
    exact hpow_star (r + 1)

/-- Dominated convergence interchange between `∑' m : ℤ` and `∫ k : ℝ` when `A` is uniformly
bounded on the support of `g`. -/
theorem tsum_abelPoisson_integral_eq_integral_tsum_of_support
    {U A : ℝ → Matrix n n ℂ}
    (hUc : Continuous U) (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) (hAc : Continuous A)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_int : Integrable (fun k : ℝ ↦ ‖g k‖))
    {M : ℝ} (hM : 0 ≤ M) (hAb : ∀ k : ℝ, g k ≠ 0 → ∀ i j : n, ‖A k i j‖ ≤ M)
    {t : ℝ} (ht : |t| < 1) :
    ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k =
      ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k := by
  let F : ℤ → ℝ → ℂ := fun m k ↦ (t ^ m.natAbs : ℂ) * ((U k ^ m * A k).trace * g k)
  have hF_cont : ∀ m : ℤ, Continuous (F m) := fun m ↦
    continuous_const.mul
      ((((continuous_zpow_unitary hUc hU m).matrix_mul hAc).matrix_trace).mul hg_cont)
  have hF_bound : ∀ m : ℤ, ∀ k : ℝ,
      ‖F m k‖ ≤ |t| ^ m.natAbs * ((Fintype.card n : ℝ) ^ 2 * M * ‖g k‖) := fun m k ↦ by
    by_cases hgk : g k = 0
    · simp [F, hgk]
    · have htr := norm_trace_zpow_mul_le_at (hU k) hM (hAb k hgk) m
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real]
      calc |t| ^ m.natAbs * (‖(U k ^ m * A k).trace‖ * ‖g k‖)
          ≤ |t| ^ m.natAbs * (((Fintype.card n : ℝ) ^ 2 * M) * ‖g k‖) := by gcongr
        _ = _ := by ring
  have hF_int : ∀ m : ℤ, Integrable (F m) := fun m ↦
    ((hg_int.const_mul ((Fintype.card n : ℝ) ^ 2 * M)).const_mul (|t| ^ m.natAbs)).mono
      (hF_cont m).aestronglyMeasurable
      (.of_forall fun k ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hF_bound m k)
  have hF_sum : Summable (fun m : ℤ ↦ ∫ k : ℝ, ‖F m k‖) := by
    refine Summable.of_nonneg_of_le (f := fun m : ℤ ↦
        |t| ^ m.natAbs * ((Fintype.card n : ℝ) ^ 2 * M * ∫ k : ℝ, ‖g k‖))
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((summable_abs_pow_natAbs ht).mul_right _)
    calc ∫ k : ℝ, ‖F m k‖
        ≤ ∫ k : ℝ, |t| ^ m.natAbs * ((Fintype.card n : ℝ) ^ 2 * M * ‖g k‖) :=
          integral_mono (hF_int m).norm
            ((hg_int.const_mul ((Fintype.card n : ℝ) ^ 2 * M)).const_mul _) (hF_bound m)
      _ = |t| ^ m.natAbs * ((Fintype.card n : ℝ) ^ 2 * M * ∫ k : ℝ, ‖g k‖) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hLHS : (∑' m : ℤ, ∫ k : ℝ, F m k) =
      ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k :=
    tsum_congr fun m ↦ by simp [F, MeasureTheory.integral_const_mul]
  have hRHS : (∫ k : ℝ, ∑' m : ℤ, F m k) =
      ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k := by
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    by_cases hgk : g k = 0
    · simp [F, hgk]
    · have hsum_k : Summable (fun m : ℤ ↦ (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) :=
        Summable.of_norm_bounded ((summable_abs_pow_natAbs ht).mul_right
          ((Fintype.card n : ℝ) ^ 2 * M)) fun m ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (norm_trace_zpow_mul_le_at (hU k) hM (hAb k hgk) m)
            (by positivity)
      simpa [F, mul_assoc] using hsum_k.tsum_mul_right (g k)
  rw [← hLHS, hint_tsum, hRHS]

/-- Dominated convergence interchange between `∑' m : ℤ` and `∫ k : ℝ` for any integrable
bounded-matrix family (in particular, `A` uniformly bounded and `g : 𝓢(ℝ, ℂ)`). -/
theorem tsum_abelPoisson_integral_eq_integral_tsum
    {U A : ℝ → Matrix n n ℂ}
    (hUc : Continuous U) (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) (hAc : Continuous A)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_int : Integrable (fun k : ℝ ↦ ‖g k‖))
    {M : ℝ} (hM : 0 ≤ M) (hAb : ∀ k : ℝ, ∀ i j : n, ‖A k i j‖ ≤ M)
    {t : ℝ} (ht : |t| < 1) :
    ∑' m : ℤ, (t ^ m.natAbs : ℂ) * ∫ k : ℝ, (U k ^ m * A k).trace * g k =
      ∫ k : ℝ, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k :=
  tsum_abelPoisson_integral_eq_integral_tsum_of_support hUc hU hAc hg_cont hg_int hM
    (fun k _ ↦ hAb k) ht

/-- Abel's limit theorem for `ℤ`-indexed series: if `c : ℤ → ℂ` is summable, then
`∑' m : ℤ, (t ^ m.natAbs : ℂ) * c m → ∑' m : ℤ, c m` as `t → 1⁻`. -/
theorem tendsto_abelPoisson_tsum_of_summable {c : ℤ → ℂ} (hc : Summable c) :
    Tendsto (fun t : ℝ ↦ ∑' m : ℤ, (t ^ m.natAbs : ℂ) * c m) (𝓝[<] 1) (𝓝 (∑' m : ℤ, c m)) := by
  refine tendsto_tsum_of_dominated_convergence hc.norm (fun m ↦ ?_) ?_
  · have hpow : Continuous (fun t : ℝ ↦ ((t ^ m.natAbs : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_pow m.natAbs)
    have htend := (hpow.continuousAt.tendsto (x := (1 : ℝ))).mul (tendsto_const_nhds (x := c m))
    simpa only [one_pow, Complex.ofReal_one, one_mul, Complex.ofReal_pow] using
      htend.mono_left nhdsWithin_le_nhds
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with t ht m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |t| ^ m.natAbs * ‖c m‖ ≤ (1 : ℝ) ^ m.natAbs * ‖c m‖ := by
          gcongr; exact abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      _ = ‖c m‖ := by simp

end MatrixPoissonAndResolvent

end AbelPoissonIdentity

end Papers.arxiv_2505_14947

end

end
