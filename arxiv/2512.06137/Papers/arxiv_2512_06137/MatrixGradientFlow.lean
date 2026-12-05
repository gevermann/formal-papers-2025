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

public import Papers.arxiv_2512_06137.ChamberGradientFlow
public import Papers.arxiv_2512_06137.EquilibriaAndRates

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Matrix-Valued DLN Gradient Flow and Global Smoothness Across Repeated Singular Values

Matrix-valued DLN gradient flow `-grad_{g^N} F_β(X)` on `(𝔐_d, g^N)` (`\label{eq:main-grad}`,
`\label{eq:dln-gf}`), Frobenius gradient calculus and orthogonal equivariance, global `C^∞`
smoothness of `dlnEntropyMatrix N d` across repeated singular values on `invertibleMatricesOpen d`,
and `C¹`/`C²` spectral regularity of `E.evalMatrix`, `freeEnergyMatrix`, and `matrixFlowRHS`
(`arXiv:2512.06137v1`).

## Main declarations

* `Papers.«arxiv-2512.06137».frobeniusGrad`,
  `Papers.«arxiv-2512.06137».inner_frobeniusGrad_eq_fderiv`,
  `Papers.«arxiv-2512.06137».frobeniusGrad_orthogonal_mul`: Euclidean/Frobenius gradient on
  `Matrix (Fin d) (Fin d) ℝ` and its `O_d × O_d` equivariance.
* `Papers.«arxiv-2512.06137».matrixFlowRHS`,
  `Papers.«arxiv-2512.06137».neg_mgradient_freeEnergyMatrix_eq`: explicit DLN matrix gradient
  flow right-hand side matching `-grad_{g^N} F_β(X)` on `InvertibleMatricesManifold N d hN`.
* `Papers.«arxiv-2512.06137».contDiffOn_dlnEntropyMatrix`,
  `Papers.«arxiv-2512.06137».differentiableAt_evalMatrix_of_c1`,
  `Papers.«arxiv-2512.06137».differentiableAt_fderiv_evalMatrix_of_c2`,
  `Papers.«arxiv-2512.06137».differentiableAt_freeEnergyMatrix_of_c1`,
  `Papers.«arxiv-2512.06137».differentiableAt_fderiv_freeEnergyMatrix_of_c2`,
  `Papers.«arxiv-2512.06137».differentiableAt_matrixFlowRHS_of_c2`: regularity across repeated
  singular values on `invertibleMatricesOpen d`.

## Source correspondence

* Section 1 (`chen_kotwal_menon-v2.tex`, lines 140–160):
  - Eqs. `\label{eq:free_energy_matrix}`, `\label{eq:main-grad}`, `\label{eq:dln-gf}`:
    `matrixFlowRHS`, `neg_mgradient_freeEnergyMatrix_eq`.
  - Smoothness on `𝔐_d` across repeated singular values: `contDiffOn_dlnEntropyMatrix`,
    `differentiableAt_evalMatrix_of_c1`, `differentiableAt_fderiv_evalMatrix_of_c2`,
    `differentiableAt_freeEnergyMatrix_of_c1`, `differentiableAt_fderiv_freeEnergyMatrix_of_c2`,
    `differentiableAt_matrixFlowRHS_of_c2`.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff Topology

/-! ### 1. Spectral Energy Smoothness on Invertible Matrices -/

section SpectralEnergyBridge

private lemma contDiffOn_sqrt_rpow_comp {f : ℝ → ℝ} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ k f (Set.Ioi 0)) :
    ContDiffOn ℝ k (fun t : ℝ ↦ f (Real.sqrt t)) (Set.Ioi 0) := by
  have hsqrt : ContDiffOn ℝ k (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) (Set.Ioi 0) :=
    ((Real.contDiff_exp (n := k)).comp_contDiffOn
      ((Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht).mul contDiffOn_const)).congr
      fun _ ht ↦ Real.rpow_def_of_pos ht _
  exact (hf.comp hsqrt fun t ht ↦ Real.rpow_pos_of_pos ht _).congr fun t ht ↦ by
    simp [Real.sqrt_eq_rpow]

private lemma traceSpectralFun_transpose_mul_self_eq {d : ℕ} (f : ℝ → ℝ)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det)
    (hsym : IsSelfAdjoint (Xᵀ * X)) :
    Matrix.traceSpectralFun (fun t : ℝ ↦ f (Real.sqrt t)) ⟨Xᵀ * X, hsym⟩ =
      ∑ i : Fin d, f (singularValues X i) := by
  set D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  set σ := singularValues X
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX)
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hVorth : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hD.2.1
  have hSigma : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
  have hXeval : X = D.U * Matrix.diagonal σ * D.Vᵀ := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma]
  have hXtX : Xᵀ * X = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
    calc
      Xᵀ * X = D.V * (Matrix.diagonal σ * (D.Uᵀ * D.U) * Matrix.diagonal σ) * D.Vᵀ := by
            rw [hXeval]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
            rw [hUgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [sq]
  let φ : ℝ → ℝ := fun t ↦ f (Real.sqrt t)
  set A := Matrix.diagonal (fun i ↦ σ i ^ 2)
  have hAherm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hXherm : (Xᵀ * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  have hinter : (Xᵀ * X) * D.V = D.V * A := by
    rw [hXtX]; simp only [Matrix.mul_assoc, hVgram, Matrix.mul_one]
  have hcfc : cfc φ (Xᵀ * X) = D.V * cfc φ A * D.Vᵀ := by
    have hmul := Matrix.IsHermitian.cfc_mul_eq_mul_cfc hXherm hAherm hinter φ
    calc
      cfc φ (Xᵀ * X) = cfc φ (Xᵀ * X) * (D.V * D.Vᵀ) := by rw [hVorth, Matrix.mul_one]
      _ = (cfc φ (Xᵀ * X) * D.V) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * cfc φ A * D.Vᵀ := by rw [hmul]
  have hcfc_diag : cfc φ A = Matrix.diagonal (fun i ↦ φ (σ i ^ 2)) := by
    ext i k
    have heig : Matrix.toEuclideanLin A (EuclideanSpace.single k 1) =
        ((σ k ^ 2 : ℝ) : ℝ) • EuclideanSpace.single k 1 := by
      ext j
      simp only [A, Matrix.toEuclideanLin, WithLp.ofLp_smul, EuclideanSpace.single,
        Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k <;> simp [hjk]
    have h1 := Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hAherm φ heig
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h1
    change (cfc φ A *ᵥ Pi.single k (1 : ℝ)) i = φ (σ k ^ 2) * (Pi.single k (1 : ℝ) : Fin d → ℝ) i
      at hcol
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
    by_cases hik : i = k
    · subst hik; simpa [Matrix.diagonal_apply, Pi.single_apply] using hcol
    · simpa [Matrix.diagonal_apply, Pi.single_apply, hik, Ne.symm hik] using hcol
  rw [Matrix.traceSpectralFun_def, hcfc, hcfc_diag]
  calc
    (D.V * Matrix.diagonal (fun i ↦ φ (σ i ^ 2)) * D.Vᵀ).trace
        = (Matrix.diagonal (fun i ↦ φ (σ i ^ 2)) * D.Vᵀ * D.V).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (Matrix.diagonal (fun i ↦ φ (σ i ^ 2))).trace := by
          rw [Matrix.mul_assoc, hVgram, Matrix.mul_one]
    _ = ∑ i : Fin d, φ (σ i ^ 2) := Matrix.trace_diagonal _
    _ = ∑ i : Fin d, f (σ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [φ]; rw [Real.sqrt_sq (hσ_pos i).le]

private lemma posDef_transpose_mul_self_bridge {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) : (Xᵀ * X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial],
    fun v hv ↦ ?_⟩
  have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul X hX, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, (X *ᵥ v) i ≠ 0 := Function.ne_iff.mp hXv
  have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin d, ((X *ᵥ v) i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  simp only [star_trivial]; rw [hdot]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

private lemma matrix_eq_sum_single_frob {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

end SpectralEnergyBridge

open scoped InnerProductSpace Matrix.Norms.Frobenius

section FrobeniusEnergyBridge

private lemma contDiff_matrixEntry (d : ℕ) (r c : Fin d) :
    ContDiff ℝ ∞ (fun x : Matrix (Fin d) (Fin d) ℝ ↦ x r c) := by
  have heq : (fun x : Matrix (Fin d) (Fin d) ℝ ↦ x r c) = matrixEntryCLM d r c :=
    funext fun x ↦ (matrixEntryCLM_apply d r c x).symm
  rw [heq]
  exact (matrixEntryCLM d r c).contDiff

private def gramSymmMatrix (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  selfAdjointPartL ℝ (Matrix (Fin d) (Fin d) ℝ) (Xᵀ * X)

private lemma coe_gramSymmMatrix (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    (gramSymmMatrix d X : Matrix (Fin d) (Fin d) ℝ) = Xᵀ * X := by
  ext i j
  change ((⅟(2 : ℝ) • ((Xᵀ * X) + star (Xᵀ * X)) : Matrix (Fin d) (Fin d) ℝ) i j) = _
  rw [invOf_eq_inv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    smul_eq_mul]
  ring

private lemma contDiff_gramSymmMatrix (d : ℕ) : ContDiff ℝ ∞ (gramSymmMatrix d) := by
  have hmat : ContDiff ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ Xᵀ * X) := by
    have hpoly : (fun X : Matrix (Fin d) (Fin d) ℝ ↦ Xᵀ * X) =
        fun X ↦ ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, X k i * X k j) • Matrix.single i j (1 : ℝ) := by
      funext X
      conv_lhs => rw [matrix_eq_sum_single_frob (Xᵀ * X)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hpoly]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    exact (ContDiff.sum fun k _ ↦
      (contDiff_matrixEntry d k i).mul (contDiff_matrixEntry d k j)).smul contDiff_const
  exact (selfAdjointPartL ℝ (Matrix (Fin d) (Fin d) ℝ)).contDiff.comp hmat

private lemma spectrum_gramSymmMatrix_subset_Ioi {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    spectrum ℝ (gramSymmMatrix d X : Matrix (Fin d) (Fin d) ℝ) ⊆ Set.Ioi 0 := by
  have hpd : (gramSymmMatrix d X : Matrix (Fin d) (Fin d) ℝ).PosDef := by
    rw [coe_gramSymmMatrix]
    exact posDef_transpose_mul_self_bridge hX
  intro μ hμ
  rw [hpd.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
  rcases hμ with ⟨i, rfl⟩
  exact hpd.eigenvalues_pos i

private def evalMatrixSmooth (E : SpectralEnergy) (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  E.g (Matrix.traceSpectralFun (fun t : ℝ ↦ E.f (Real.sqrt t)) (gramSymmMatrix d X))

private lemma evalMatrixSmooth_eq_evalMatrix {E : SpectralEnergy} {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    evalMatrixSmooth E d X = E.evalMatrix X := by
  rw [evalMatrixSmooth, E.evalMatrix_def, E.evalChamber_apply]
  congr 1
  have hsym : IsSelfAdjoint (Xᵀ * X) := by
    rw [← coe_gramSymmMatrix d X]; exact (gramSymmMatrix d X).2
  have hsub : gramSymmMatrix d X = ⟨Xᵀ * X, hsym⟩ := Subtype.ext (coe_gramSymmMatrix d X)
  rw [hsub]
  exact traceSpectralFun_transpose_mul_self_eq E.f hX hsym

/-- `C¹` regularity expressed with `DifferentiableOn` + `ContinuousOn (deriv)` on `(0, ∞)`
implies `ContDiffOn ℝ 1 f (Set.Ioi 0)`. -/
theorem contDiffOn_one_of_differentiableOn_deriv {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv f) (Set.Ioi 0)) :
    ContDiffOn ℝ 1 f (Set.Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨hf_diff, hf_cont.congr fun x hx ↦ ?_⟩
  exact derivWithin_of_isOpen isOpen_Ioi hx

/-- `C¹` spectral regularity gives Fréchet differentiability of `E.evalMatrix` at every
invertible matrix `X`. -/
theorem differentiableAt_evalMatrix_of_c1 {E : SpectralEnergy} {d : ℕ}
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (E.evalMatrix : Matrix (Fin d) (Fin d) ℝ → ℝ) X := by
  let φ : ℝ → ℝ := fun t ↦ E.f (Real.sqrt t)
  have hφ : ContDiffOn ℝ 1 φ (Set.Ioi 0) := contDiffOn_sqrt_rpow_comp hf_c1
  have htr : DifferentiableAt ℝ (Matrix.traceSpectralFun φ) (gramSymmMatrix d X) :=
    (Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hφ
      (spectrum_gramSymmMatrix_subset_Ioi hX)).differentiableAt
  have hG : DifferentiableAt ℝ (gramSymmMatrix d) X :=
    (contDiff_gramSymmMatrix d).differentiable (by simp) X
  have hdiff : DifferentiableAt ℝ (evalMatrixSmooth E d) X :=
    (hg_diff _).comp X (htr.comp X hG)
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [(invertibleMatricesOpen d).isOpen.mem_nhds
    (mem_invertibleMatricesOpen_iff.mpr hX)] with Y hY
  exact (evalMatrixSmooth_eq_evalMatrix (mem_invertibleMatricesOpen_iff.mp hY)).symm

/-- `C²` spectral regularity gives Fréchet differentiability of `fderiv ℝ E.evalMatrix` at every
invertible matrix `X`. -/
theorem differentiableAt_fderiv_evalMatrix_of_c2 {E : SpectralEnergy} {d : ℕ}
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (fderiv ℝ (E.evalMatrix : Matrix (Fin d) (Fin d) ℝ → ℝ)) X := by
  let φ : ℝ → ℝ := fun t ↦ E.f (Real.sqrt t)
  have hφ2 : ContDiffOn ℝ 2 φ (Set.Ioi 0) := contDiffOn_sqrt_rpow_comp hf_c2
  have hφ1 : ContDiffOn ℝ 1 φ (Set.Ioi 0) := hφ2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  let U_sa : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
    {A | (A : Matrix (Fin d) (Fin d) ℝ).PosDef}
  have hU_open : IsOpen U_sa := Matrix.isOpen_setOfPred_posDef_selfAdjoint
  have hspec_mem : ∀ A ∈ U_sa, spectrum ℝ (A : Matrix (Fin d) (Fin d) ℝ) ⊆ Set.Ioi 0 :=
    fun A hA μ hμ ↦ by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
      rcases hμ with ⟨i, rfl⟩
      exact hA.eigenvalues_pos i
  have hGX_mem : gramSymmMatrix d X ∈ U_sa := by
    change (gramSymmMatrix d X : Matrix (Fin d) (Fin d) ℝ).PosDef
    rw [coe_gramSymmMatrix]; exact posDef_transpose_mul_self_bridge hX
  have hV_open : IsOpen (gramSymmMatrix d ⁻¹' U_sa) :=
    hU_open.preimage (contDiff_gramSymmMatrix d).continuous
  have hX_mem : X ∈ gramSymmMatrix d ⁻¹' U_sa := hGX_mem
  have htr_grad : HasFDerivAt (Matrix.traceSpectralGradCLM φ)
      (Matrix.traceSpectralHessianCLM φ (gramSymmMatrix d X)) (gramSymmMatrix d X) :=
    Matrix.hasFDerivAt_traceSpectralGradCLM_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hφ2
      (hspec_mem _ hGX_mem)
  have htr_fderiv_ev : ∀ᶠ A in 𝓝 (gramSymmMatrix d X),
      fderiv ℝ (Matrix.traceSpectralFun φ) A = Matrix.traceSpectralGradCLM φ A := by
    filter_upwards [hU_open.mem_nhds hGX_mem] with A hA
    exact HasFDerivAt.fderiv (Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn
      isOpen_Ioi (convex_Ioi 0) hφ1 (hspec_mem A hA))
  have htr_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Matrix.traceSpectralFun φ))
      (gramSymmMatrix d X) :=
    (htr_grad.congr_of_eventuallyEq htr_fderiv_ev).differentiableAt
  have htr_comp_diff : DifferentiableAt ℝ
      (fun W ↦ fderiv ℝ (Matrix.traceSpectralFun φ) (gramSymmMatrix d W)) X :=
    htr_fderiv_diff.comp X ((contDiff_gramSymmMatrix d).differentiable (by simp) X)
  have hG_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ (gramSymmMatrix d)) X :=
    ((contDiff_gramSymmMatrix d).fderiv_right (m := 1) (by simp)).differentiable (by simp) X
  have hcomp_fderiv_diff : DifferentiableAt ℝ
      (fun W ↦ (fderiv ℝ (Matrix.traceSpectralFun φ) (gramSymmMatrix d W)).comp
        (fderiv ℝ (gramSymmMatrix d) W)) X :=
    htr_comp_diff.clm_comp hG_fderiv_diff
  let compF : Matrix (Fin d) (Fin d) ℝ → ℝ := fun W ↦
    Matrix.traceSpectralFun φ (gramSymmMatrix d W)
  have hcomp_diff_on : ∀ W ∈ gramSymmMatrix d ⁻¹' U_sa, DifferentiableAt ℝ compF W := fun W hW ↦
    ((Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hφ1
      (hspec_mem _ hW)).differentiableAt).comp W
      ((contDiff_gramSymmMatrix d).differentiable (by simp) W)
  have hfderiv_comp_ev : ∀ᶠ W in 𝓝 X,
      fderiv ℝ compF W = (fderiv ℝ (Matrix.traceSpectralFun φ) (gramSymmMatrix d W)).comp
        (fderiv ℝ (gramSymmMatrix d) W) := by
    filter_upwards [hV_open.mem_nhds hX_mem] with W hW
    exact fderiv_comp W
      ((Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hφ1
        (hspec_mem _ hW)).differentiableAt)
      ((contDiff_gramSymmMatrix d).differentiable (by simp) W)
  have hcomp_fderiv_diff' : DifferentiableAt ℝ (fderiv ℝ compF) X :=
    hcomp_fderiv_diff.congr_of_eventuallyEq hfderiv_comp_ev
  have hg_deriv_diff : Differentiable ℝ (deriv E.g) := by
    have hc1 : ContDiff ℝ 1 (deriv E.g) := by
      have : deriv E.g = fun x ↦ fderiv ℝ E.g x 1 := by ext x; rfl
      rw [this]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hg_c2.fderiv_right (m := 1) (by norm_num))
    exact hc1.differentiable (by simp)
  have htotal_ev : ∀ᶠ W in 𝓝 X,
      fderiv ℝ (evalMatrixSmooth E d) W = deriv E.g (compF W) • fderiv ℝ compF W := by
    filter_upwards [hV_open.mem_nhds hX_mem] with W hW
    have hg1 := (hg_c2.differentiable (by norm_num) (compF W)).hasDerivAt
    have hcomp_W := (hcomp_diff_on W hW).hasFDerivAt
    exact (hg1.comp_hasFDerivAt W hcomp_W).fderiv
  have hsmul_diff : DifferentiableAt ℝ
      (fun W ↦ deriv E.g (compF W) • fderiv ℝ compF W) X :=
    ((hg_deriv_diff _).comp X (hcomp_diff_on X hX_mem)).smul hcomp_fderiv_diff'
  have hsmooth_diff : DifferentiableAt ℝ (fderiv ℝ (evalMatrixSmooth E d)) X :=
    hsmul_diff.congr_of_eventuallyEq htotal_ev
  refine hsmooth_diff.congr_of_eventuallyEq ?_
  filter_upwards [(invertibleMatricesOpen d).isOpen.mem_nhds
    (mem_invertibleMatricesOpen_iff.mpr hX)] with Y hY
  have heq : ∀ᶠ Z in 𝓝 Y, E.evalMatrix Z = evalMatrixSmooth E d Z := by
    filter_upwards [(invertibleMatricesOpen d).isOpen.mem_nhds hY] with Z hZ
    exact (evalMatrixSmooth_eq_evalMatrix (mem_invertibleMatricesOpen_iff.mp hZ)).symm
  exact Filter.EventuallyEq.fderiv_eq heq

end FrobeniusEnergyBridge

/-! ### 2. Frobenius Gradient and DLN Matrix Flow (`\label{eq:main-grad}`, `\label{eq:dln-gf}`) -/

section MatrixGradientFlow

/-- Frobenius gradient matrix `d f(X) = ∑_{i, j} (D f(X)[E_{ij}]) E_{ij}` representing the
Euclidean/Frobenius Riesz vector of `fderiv ℝ f X`. -/
def frobeniusGrad {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ f X (Matrix.single i j (1 : ℝ)) • Matrix.single i j (1 : ℝ)

/-- Definitional expansion of `frobeniusGrad`. -/
theorem frobeniusGrad_def {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusGrad f X = ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ f X (Matrix.single i j (1 : ℝ)) • Matrix.single i j (1 : ℝ) := by rfl

/-- Entrywise evaluation `(frobeniusGrad f X) i j = fderiv ℝ f X (Matrix.single i j 1)`. -/
@[simp]
theorem frobeniusGrad_apply {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    frobeniusGrad f X i j = fderiv ℝ f X (Matrix.single i j (1 : ℝ)) := by
  rw [frobeniusGrad_def, Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro c _ hc; simp [hc]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Frobenius inner product pairing `⟪frobeniusGrad f X, Z⟫_ℝ = fderiv ℝ f X Z`. -/
theorem inner_frobeniusGrad_eq_fderiv {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (X Z : Matrix (Fin d) (Fin d) ℝ) :
    ⟪frobeniusGrad f X, Z⟫_ℝ = fderiv ℝ f X Z := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  conv_rhs => rw [matrix_eq_sum_single_frob Z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, frobeniusGrad_apply, mul_comm]

/-- Trace pairing `((frobeniusGrad f X)ᵀ * Z).trace = fderiv ℝ f X Z`. -/
theorem trace_transpose_frobeniusGrad_mul {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (X Z : Matrix (Fin d) (Fin d) ℝ) :
    ((frobeniusGrad f X)ᵀ * Z).trace = fderiv ℝ f X Z := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_frobeniusGrad_eq_fderiv]

/-- Vanishing of `frobeniusGrad f X` is equivalent to `fderiv ℝ f X = 0`. -/
theorem frobeniusGrad_eq_zero_iff {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusGrad f X = 0 ↔ fderiv ℝ f X = 0 := by
  constructor
  · intro h0; ext Z; rw [← inner_frobeniusGrad_eq_fderiv, h0, inner_zero_left, zero_apply]
  · intro h0; ext i j; rw [frobeniusGrad_apply, h0, zero_apply, Matrix.zero_apply]

private def orthogonalSandwichCLE {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (matrixEntryCLM d i j).smulRight (U * Matrix.single i j (1 : ℝ) * V)

@[simp]
private lemma orthogonalSandwichCLE_apply {d : ℕ} (U V Z : Matrix (Fin d) (Fin d) ℝ) :
    orthogonalSandwichCLE U V Z = U * Z * V := by
  simp only [orthogonalSandwichCLE, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, matrixEntryCLM_apply]
  conv_rhs => rw [matrix_eq_sum_single_frob Z]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Orthogonal equivariance of `frobeniusGrad`: if `∀ Y, f (U * Y * V) = f Y` (`U, V ∈ O_d`)
and `f` is differentiable at `U * X * V`, then
`frobeniusGrad f (U * X * V) = U * frobeniusGrad f X * V`. -/
theorem frobeniusGrad_orthogonal_mul {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hinv : ∀ Y, f (U * Y * V) = f Y)
    {X : Matrix (Fin d) (Fin d) ℝ} (hf : DifferentiableAt ℝ f (U * X * V)) :
    frobeniusGrad f (U * X * V) = U * frobeniusGrad f X * V := by
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hVorth : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV
  have hderiv : fderiv ℝ f X = (fderiv ℝ f (U * X * V)).comp (orthogonalSandwichCLE U V) := by
    have hcomp : HasFDerivAt (fun Y ↦ f (orthogonalSandwichCLE U V Y))
        ((fderiv ℝ f (orthogonalSandwichCLE U V X)).comp (orthogonalSandwichCLE U V)) X := by
      have hf' : HasFDerivAt f (fderiv ℝ f (orthogonalSandwichCLE U V X))
          (orthogonalSandwichCLE U V X) := by
        rw [orthogonalSandwichCLE_apply]; exact hf.hasFDerivAt
      exact hf'.comp X (orthogonalSandwichCLE U V).hasFDerivAt
    have hfun : (fun Y ↦ f (orthogonalSandwichCLE U V Y)) = f := by
      funext Y; rw [orthogonalSandwichCLE_apply, hinv Y]
    rw [hfun, orthogonalSandwichCLE_apply] at hcomp
    exact hcomp.fderiv
  have hpair : ∀ Z : Matrix (Fin d) (Fin d) ℝ,
      ⟪frobeniusGrad f (U * X * V), U * Z * V⟫_ℝ = ⟪U * frobeniusGrad f X * V, U * Z * V⟫_ℝ := by
    intro Z
    have hcomp_app : fderiv ℝ f (U * X * V) (U * Z * V) =
        ((fderiv ℝ f (U * X * V)).comp (orthogonalSandwichCLE U V)) Z := by
      rw [ContinuousLinearMap.comp_apply, orthogonalSandwichCLE_apply]
    rw [inner_frobeniusGrad_eq_fderiv, hcomp_app, ← hderiv, ← inner_frobeniusGrad_eq_fderiv,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    calc
      ((frobeniusGrad f X)ᵀ * Z).trace
          = ((frobeniusGrad f X)ᵀ * (1 * Z * 1)).trace := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((frobeniusGrad f X)ᵀ * ((Uᵀ * U) * Z * (V * Vᵀ))).trace := by
            rw [hUgram, hVorth]
      _ = (((frobeniusGrad f X)ᵀ * Uᵀ * U * Z * V) * Vᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Vᵀ * ((frobeniusGrad f X)ᵀ * Uᵀ * U * Z * V)).trace :=
            Matrix.trace_mul_comm _ Vᵀ
      _ = (Vᵀ * ((frobeniusGrad f X)ᵀ * (Uᵀ * (U * (Z * V))))).trace := by
            simp only [Matrix.mul_assoc]
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hVgram : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  have hfull : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      ⟪frobeniusGrad f (U * X * V) - U * frobeniusGrad f X * V, W⟫_ℝ = 0 := fun W ↦ by
    have hW : W = U * (Uᵀ * W * Vᵀ) * V := by
      calc W = (U * Uᵀ) * W * (Vᵀ * V) := by rw [hUorth, hVgram, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᵀ * W * Vᵀ) * V := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hW]
    rw [inner_sub_left, hpair (Uᵀ * W * Vᵀ), sub_self]
  exact sub_eq_zero.mp <| inner_self_eq_zero.mp (hfull _)

/-- Continuous-linear-map realization of `𝒜_{N,X}` on `Matrix (Fin d) (Fin d) ℝ`. -/
def dlnMetricOpCLM (N d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ p ∈ Finset.range N,
    orthogonalSandwichCLE
      (Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ))
      (Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X))

/-- Expansion of `dlnMetricOpCLM N d X P`. -/
theorem dlnMetricOpCLM_apply (N d : ℕ) (X P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricOpCLM N d X P =
      ∑ p ∈ Finset.range N,
        Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ) * P *
          Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X) := by
  simp only [dlnMetricOpCLM, FunLike.coe_sum, Finset.sum_apply, orthogonalSandwichCLE_apply]

/-- Agreement of `dlnMetricOpCLM N d X` with `dlnMetricOp N d (Matrix.nonsingInvUnit X hX)` for
invertible `X`. -/
theorem dlnMetricOpCLM_apply_of_isUnit_det {N d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) (P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricOpCLM N d X P = dlnMetricOp N d (Matrix.nonsingInvUnit X hX) P := by
  rw [dlnMetricOp_apply, dlnMetricOpCLM_apply]; rfl

private lemma contDiffOn_orthogonalSandwichCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {A B : E → Matrix (Fin d) (Fin d) ℝ} {U : Set E}
    (hA : ContDiffOn ℝ k A U) (hB : ContDiffOn ℝ k B U) :
    ContDiffOn ℝ k (fun x ↦ orthogonalSandwichCLE (A x) (B x)) U := by
  have hrew : (fun x ↦ orthogonalSandwichCLE (A x) (B x)) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        ((A x * Matrix.single i j (1 : ℝ) * B x) a b) •
          ((matrixEntryCLM d i j).smulRight (Matrix.single a b (1 : ℝ))) := by
    funext x; ext Z a b
    simp only [orthogonalSandwichCLE_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, matrixEntryCLM_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [matrix_eq_sum_single_frob Z]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro c _ hc; simp [hc]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro r _ hr; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [hrew]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  have hM : ContDiffOn ℝ k (fun x ↦ A x * Matrix.single i j (1 : ℝ) * B x) U := by
    rw [contDiffOn_matrix_iff] at hA hB ⊢
    intro r c; simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun m _ ↦
      (ContDiffOn.sum fun l _ ↦ (hA r l).mul contDiffOn_const).mul (hB m c)
  exact (contDiffOn_matrix_iff.mp hM a b).smul contDiffOn_const

/-- Global `C^∞` smoothness of `dlnMetricOpCLM N d` on `invertibleMatricesOpen d`. -/
theorem contDiffOn_dlnMetricOpCLM (N d : ℕ) :
    ContDiffOn ℝ ∞ (dlnMetricOpCLM N d) (invertibleMatricesOpen d : Set _) := by
  have hXXt : ∀ i j : Fin d,
      ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (X * Xᵀ) i j)
        (invertibleMatricesOpen d : Set _) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ ↦
      (contDiff_matrixEntry d i m).contDiffOn.mul (contDiff_matrixEntry d j m).contDiffOn
  have hXtX : ∀ i j : Fin d,
      ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (Xᵀ * X) i j)
        (invertibleMatricesOpen d : Set _) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ ↦
      (contDiff_matrixEntry d m i).contDiffOn.mul (contDiff_matrixEntry d m j).contDiffOn
  refine ContDiffOn.sum fun p _ ↦ contDiffOn_orthogonalSandwichCLE ?_ ?_
  · exact contDiffOn_matrix_iff.mpr fun i j ↦
      Matrix.contDiffOn_posSemidefRpow_apply_of_posDef _ hXXt
        (fun X hX ↦ by
          have hXt : IsUnit (Xᵀ).det := by
            rw [Matrix.det_transpose]; exact mem_invertibleMatricesOpen_iff.mp hX
          simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_self_bridge hXt) i j
  · exact contDiffOn_matrix_iff.mpr fun i j ↦
      Matrix.contDiffOn_posSemidefRpow_apply_of_posDef _ hXtX
        (fun _ hX ↦ posDef_transpose_mul_self_bridge (mem_invertibleMatricesOpen_iff.mp hX)) i j

/-- Matrix-valued DLN gradient flow vector field
`-∑_{p=1}^N (X Xᵀ)^{(N-p)/N} dF_β(X) (Xᵀ X)^{(p-1)/N}` on `Matrix (Fin d) (Fin d) ℝ`
(`\label{eq:dln-gf}`). -/
def matrixFlowRHS (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(dlnMetricOpCLM N d X (frobeniusGrad (freeEnergyMatrix E N d β) X))

/-- Definitional expansion of `matrixFlowRHS`. -/
theorem matrixFlowRHS_def (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    matrixFlowRHS E N d β X =
      -(∑ p ∈ Finset.range N,
        Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ) *
          frobeniusGrad (freeEnergyMatrix E N d β) X *
        Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X)) := by
  rw [matrixFlowRHS, dlnMetricOpCLM_apply]

/-- Riemannian gradient on `InvertibleMatricesManifold N d hN` in ambient matrix coordinates:
`grad_{g^N} f(X) = 𝒜_{N,X}(d f(X))`. -/
theorem mgradient_invertibleMatricesManifold_eq {N d : ℕ} (hN : 1 ≤ N)
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (X : InvertibleMatricesManifold N d hN)
    (hf : DifferentiableAt ℝ f X.ofWithMetric.1) :
    tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X) =
      dlnMetricOp N d (Matrix.nonsingInvUnit X.ofWithMetric.1
        (mem_invertibleMatricesOpen_iff.mp X.ofWithMetric.2))
        (frobeniusGrad f X.ofWithMetric.1) := by
  let X₀ := X.ofWithMetric.1
  let hX₀ : IsUnit X₀.det := mem_invertibleMatricesOpen_iff.mp X.ofWithMetric.2
  let Xgl := Matrix.nonsingInvUnit X₀ hX₀
  let G := dlnMetricOp N d Xgl (frobeniusGrad f X₀)
  have hsub : MDifferentiableAt 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) X.ofWithMetric :=
    (contMDiff_subtype_val (n := ∞) (U := invertibleMatricesOpen d)
      X.ofWithMetric).mdifferentiableAt (by simp)
  have hw : (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X).symm G =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X := by
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro v
    rw [inner_invertibleMatricesManifold hN X _ v, ContinuousLinearEquiv.apply_symm_apply,
      dlnMetric_symm, dlnMetric_def, dlnMetricInvOp_dlnMetricOp hN,
      ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      trace_transpose_frobeniusGrad_mul]
    change fderiv ℝ f X₀ (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v) =
      mvfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        ((f ∘ (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ)) ∘
          TauCeti.WithMetric.ofWithMetric) X v
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hsub,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [← hw, ContinuousLinearEquiv.apply_symm_apply]

/-- Eqs. `\label{eq:main-grad}` and `\label{eq:dln-gf}`:
`-grad_{g^N} F_β(X) = matrixFlowRHS E N d β X` on `InvertibleMatricesManifold N d hN`. -/
theorem neg_mgradient_freeEnergyMatrix_eq {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (X : InvertibleMatricesManifold N d hN)
    (hF : DifferentiableAt ℝ (freeEnergyMatrix E N d β) X.ofWithMetric.1) :
    tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
      (-TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (freeEnergyMatrix E N d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X) =
      matrixFlowRHS E N d β X.ofWithMetric.1 := by
  rw [map_neg, mgradient_invertibleMatricesManifold_eq hN X hF, matrixFlowRHS,
    dlnMetricOpCLM_apply_of_isUnit_det (mem_invertibleMatricesOpen_iff.mp X.ofWithMetric.2)]

/-! ### 3. Global `C^∞` Smoothness of `dlnEntropyMatrix` and `C¹`/`C²` Free Energy Regularity -/

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma det_dlnMetricOpCLM_eq {N d : ℕ} (hN : 1 ≤ N)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    LinearMap.det (dlnMetricOpCLM N d X).toLinearMap =
      (N : ℝ) ^ d * ((Xᵀ * X).det) ^ (1 - 1 / (N : ℝ)) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
          phiN N (singularValues X i ^ ((1 : ℝ) / N))
            (singularValues X j ^ ((1 : ℝ) / N))) ^ 2 := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  let σ := singularValues X
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX)
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hVorth : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hD.2.1
  let e : Module.Basis (Fin d × Fin d) ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    Module.Basis.ofEquivFun
      { toFun := fun M p ↦ (D.Uᵀ * M * D.V) p.1 p.2
        invFun := fun c ↦ ∑ k : Fin d, ∑ l : Fin d, c (k, l) • svdBasisElem D k l
        map_add' := fun A B ↦ by ext ⟨k, l⟩; simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r A ↦ by ext ⟨k, l⟩; simp
        left_inv := fun M ↦ (eq_sum_svdBasisElem hD.1 hD.2.1 M).symm
        right_inv := fun c ↦ by
          ext ⟨k, l⟩
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            svdBasisElem_eq_mul_single]
          have hterm : ∀ a b : Fin d,
              (D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V) =
                Matrix.single a b (1 : ℝ) := fun a b ↦ by
            calc D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V
                = (D.Uᵀ * D.U) * Matrix.single a b (1 : ℝ) * (D.Vᵀ * D.V) := by
                  simp only [Matrix.mul_assoc]
            _ = Matrix.single a b (1 : ℝ) := by
                  rw [hUgram, hVgram, Matrix.one_mul, Matrix.mul_one]
          simp only [hterm, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single l]
            · simp
            · intro b _ hb; simp [hb]
            · intro hl; exact False.elim (hl (Finset.mem_univ l))
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
          · intro hk; exact False.elim (hk (Finset.mem_univ k)) }
  have he_apply : ∀ k l, e (k, l) = svdBasisElem D k l := fun k l ↦ by
    apply e.repr.injective
    ext ⟨a, b⟩
    rw [e.repr_self, Finsupp.single_apply]
    change (if (k, l) = (a, b) then (1 : ℝ) else 0) =
      (D.Uᵀ * svdBasisElem D k l * D.V) a b
    have hmid : D.Uᵀ * svdBasisElem D k l * D.V = Matrix.single k l (1 : ℝ) := by
      rw [svdBasisElem_eq_mul_single]
      calc D.Uᵀ * (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * Matrix.single k l (1 : ℝ) * (D.Vᵀ * D.V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.single k l (1 : ℝ) := by rw [hUgram, hVgram, Matrix.one_mul, Matrix.mul_one]
    rw [hmid, Matrix.single_apply]
    by_cases ha : k = a <;> by_cases hb : l = b <;> simp [ha, hb, Prod.ext_iff]
  let w : Fin d × Fin d → ℝ := fun p ↦
    phiN N (σ p.1 ^ ((1 : ℝ) / N)) (σ p.2 ^ ((1 : ℝ) / N))
  have hmat : LinearMap.toMatrix e e (dlnMetricOpCLM N d X).toLinearMap = Matrix.diagonal w := by
    ext p q
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change e.repr (dlnMetricOpCLM N d X (e q)) p = if p = q then w p else 0
    rw [he_apply q.1 q.2, dlnMetricOpCLM_apply_of_isUnit_det hX]
    have hsvd := dlnMetricOp_svd_basis (N := N) (X := Matrix.nonsingInvUnit X hX) hD q.1 q.2
    change dlnMetricOp N d (Matrix.nonsingInvUnit X hX) (svdBasisElem D q.1 q.2) =
      w q • svdBasisElem D q.1 q.2 at hsvd
    rw [hsvd, map_smul, Finsupp.smul_apply, smul_eq_mul, ← he_apply q.1 q.2, e.repr_self,
      Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp [w]
    · simp [Ne.symm hpq, hpq]
  have hdet : LinearMap.det (dlnMetricOpCLM N d X).toLinearMap = ∏ p : Fin d × Fin d, w p := by
    rw [← LinearMap.det_toMatrix e, hmat, Matrix.det_diagonal]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hXtX_det : (Xᵀ * X).det = ∏ i : Fin d, σ i ^ 2 := by
    have hSigma : D.sigmaMatrix = Matrix.diagonal σ := by
      ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
    have hXeval : X = D.U * Matrix.diagonal σ * D.Vᵀ := by
      rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma]
    have hXtX : Xᵀ * X = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
      calc Xᵀ * X = D.V * (Matrix.diagonal σ * (D.Uᵀ * D.U) * Matrix.diagonal σ) * D.Vᵀ := by
            rw [hXeval]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
            rw [hUgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hVdet : D.V.det * (D.Vᵀ).det = 1 := by
      rw [← Matrix.det_mul, hVorth, Matrix.det_one]
    rw [hXtX, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm _ (D.Vᵀ).det, ← mul_assoc,
      hVdet, one_mul, Matrix.det_diagonal]
  have hdiag_prod : (∏ i : Fin d, w (i, i)) = (N : ℝ) ^ d * ((Xᵀ * X).det) ^ (1 - 1 / (N : ℝ)) := by
    have hterm : ∀ i : Fin d, w (i, i) = (N : ℝ) * (σ i ^ 2) ^ (1 - 1 / (N : ℝ)) := fun i ↦ by
      dsimp only [w]
      rw [phiN_diag hN, ← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos i).le,
        ← Real.rpow_natCast (σ i) 2, ← Real.rpow_mul (hσ_pos i).le]
      congr 2
      have h2N : 2 ≤ 2 * N := by omega
      rw [Nat.cast_sub h2N]; push_cast; field_simp [hN0]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [hXtX_det, prod_rpow_nonneg Finset.univ (fun i ↦ σ i ^ 2)
      (fun i _ ↦ (sq_pos_of_pos (hσ_pos i)).le)]
  have hoff_prod :
      (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, w (i, j)) =
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j)) ^ 2 := by
    have hsplit : ∀ i : Fin d, Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := fun i ↦ by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hdisj : ∀ i : Fin d, Disjoint (Finset.Ioi i) (Finset.Iio i) := fun i ↦
      Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
    have hcomm : (∏ i : Fin d, ∏ j ∈ Finset.Iio i, w (i, j)) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j) := by
      have h1 : ∀ i : Fin d, (∏ j ∈ Finset.Iio i, w (i, j)) =
          ∏ j : Fin d, if j < i then w (i, j) else 1 := fun i ↦ by
        rw [← Finset.prod_filter]; congr 1; ext j; simp
      have h2 : ∀ i : Fin d, (∏ j ∈ Finset.Ioi i, w (i, j)) =
          ∏ j : Fin d, if i < j then w (i, j) else 1 := fun i ↦ by
        rw [← Finset.prod_filter]; congr 1; ext j; simp
      simp_rw [h1, h2]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [w, phiN_symm]
    calc (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, w (i, j))
        = (∏ i : Fin d, (∏ j ∈ Finset.Ioi i, w (i, j)) * (∏ j ∈ Finset.Iio i, w (i, j))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← hsplit i, Finset.prod_union (hdisj i)]
      _ = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j)) *
            (∏ i : Fin d, ∏ j ∈ Finset.Iio i, w (i, j)) := Finset.prod_mul_distrib
      _ = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j)) ^ 2 := by rw [hcomm, sq]
  rw [hdet, Fintype.prod_prod_type]
  have hrow : ∀ i : Fin d, (∏ j : Fin d, w (i, j)) =
      w (i, i) * ∏ j ∈ Finset.univ.erase i, w (i, j) := fun i ↦
    (Finset.mul_prod_erase Finset.univ (fun j ↦ w (i, j)) (Finset.mem_univ i)).symm
  simp_rw [hrow, Finset.prod_mul_distrib, hdiag_prod, hoff_prod]; rfl

/-- Global `C^∞` smoothness of `dlnEntropyMatrix N d` across repeated singular values on
`invertibleMatricesOpen d` (`1 ≤ N`). -/
theorem contDiffOn_dlnEntropyMatrix {N d : ℕ} (hN : 1 ≤ N) :
    ContDiffOn ℝ ∞ (dlnEntropyMatrix N d) (invertibleMatricesOpen d : Set _) := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d
  let g : Matrix (Fin d) (Fin d) ℝ → ℝ := fun X ↦
    c + (1 / 4 : ℝ) * (Real.log (LinearMap.det (dlnMetricOpCLM N d X).toLinearMap) -
      (d : ℝ) * Real.log N - (1 - 1 / (N : ℝ)) * Real.log ((Xᵀ * X).det))
  have hdet_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, X ∈ invertibleMatricesOpen d →
      0 < LinearMap.det (dlnMetricOpCLM N d X).toLinearMap := fun X hX ↦ by
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    rw [det_dlnMetricOpCLM_eq hN hX']
    have hσ_pos := singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX')
    have hXtX_pos : 0 < (Xᵀ * X).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
      exact sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp hX')
    refine mul_pos (mul_pos (pow_pos hNpos d) (Real.rpow_pos_of_pos hXtX_pos _)) (sq_pos_of_pos ?_)
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos i) _) (Real.rpow_pos_of_pos (hσ_pos j) _)
  have hXtX_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, X ∈ invertibleMatricesOpen d →
      0 < (Xᵀ * X).det := fun X hX ↦ by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp (mem_invertibleMatricesOpen_iff.mp hX))
  have hS_eq : ∀ X ∈ (invertibleMatricesOpen d : Set _), dlnEntropyMatrix N d X = g X := by
    intro X hX
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    have hσ_pos : ∀ i : Fin d, 0 < singularValues X i :=
      fun i ↦ singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX') i
    have hdet1 : (N : ℝ) ^ d ≠ 0 := (pow_pos hNpos d).ne'
    have hdet2 : ((Xᵀ * X).det) ^ (1 - 1 / (N : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (hXtX_pos X hX) _).ne'
    have hprod_pos : 0 < ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        phiN N (singularValues X i ^ ((1 : ℝ) / N)) (singularValues X j ^ ((1 : ℝ) / N)) :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
        phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos i) _) (Real.rpow_pos_of_pos (hσ_pos j) _)
    have hlog_det : Real.log (LinearMap.det (dlnMetricOpCLM N d X).toLinearMap) =
        (d : ℝ) * Real.log N + (1 - 1 / (N : ℝ)) * Real.log ((Xᵀ * X).det) +
        2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log (phiN N (singularValues X i ^ ((1 : ℝ) / N))
            (singularValues X j ^ ((1 : ℝ) / N))) := by
      rw [det_dlnMetricOpCLM_eq hN hX', Real.log_mul (mul_ne_zero hdet1 hdet2)
          (sq_pos_of_pos hprod_pos).ne',
        Real.log_mul hdet1 hdet2, Real.log_pow, Real.log_pow,
        Real.log_rpow (hXtX_pos X hX),
        Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦
          phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos i) _)
            (Real.rpow_pos_of_pos (hσ_pos j) _)).ne']
      simp_rw [Real.log_prod fun j _ ↦
        (phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos _) _)
          (Real.rpow_pos_of_pos (hσ_pos j) _)).ne']
      push_cast; ring
    rw [dlnEntropyMatrix_def, dlnEntropyChamber_def]
    dsimp only [g, c]
    rw [hlog_det]; ring
  have h1 : ContDiffOn ℝ ∞ (fun X ↦ Real.log (LinearMap.det (dlnMetricOpCLM N d X).toLinearMap))
      (invertibleMatricesOpen d : Set _) :=
    (Real.contDiffOn_log.comp ((ContinuousLinearMap.contDiff_det (𝕜 := ℝ)).comp_contDiffOn
      (contDiffOn_dlnMetricOpCLM N d))) fun X hX ↦ (hdet_pos X hX).ne'
  have hXtX_smooth : ContDiff ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (Xᵀ * X).det) := by
    refine ContDiff.matrix_det fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun m _ ↦
      (contDiff_matrixEntry d m i).mul (contDiff_matrixEntry d m j)
  have h2 : ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ Real.log ((Xᵀ * X).det))
      (invertibleMatricesOpen d : Set _) :=
    (Real.contDiffOn_log.comp hXtX_smooth.contDiffOn) fun X hX ↦ (hXtX_pos X hX).ne'
  have hg : ContDiffOn ℝ ∞ g (invertibleMatricesOpen d : Set _) :=
    contDiffOn_const.add (contDiffOn_const.mul ((h1.sub contDiffOn_const).sub
      (contDiffOn_const.mul h2)))
  exact hg.congr hS_eq

/-- Fréchet differentiability of `freeEnergyMatrix E N d β` on `invertibleMatricesOpen d` under `C¹`
spectral regularity. -/
theorem differentiableAt_freeEnergyMatrix_of_c1 {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (freeEnergyMatrix E N d β) X := by
  have hE := differentiableAt_evalMatrix_of_c1 hg_diff hf_c1 hX
  have hS := ((contDiffOn_dlnEntropyMatrix hN).contDiffAt
    ((invertibleMatricesOpen d).isOpen.mem_nhds
      (mem_invertibleMatricesOpen_iff.mpr hX))).differentiableAt (by simp)
  exact (hE.fun_sub (hS.const_smul β⁻¹)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only; rw [freeEnergyMatrix_def]; simp only [Pi.smul_apply, smul_eq_mul])

/-- Second Fréchet differentiability of `freeEnergyMatrix E N d β` at every invertible matrix `X`
under `C²` spectral regularity. -/
theorem differentiableAt_fderiv_freeEnergyMatrix_of_c2 {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (fderiv ℝ (freeEnergyMatrix E N d β)) X := by
  have hg_diff := hg_c2.differentiable (by norm_num)
  have hf_c1 := hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hE := differentiableAt_fderiv_evalMatrix_of_c2 hg_c2 hf_c2 hX
  have hS_c2 : ContDiffOn ℝ 2 (dlnEntropyMatrix N d) (invertibleMatricesOpen d : Set _) :=
    (contDiffOn_dlnEntropyMatrix hN).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hS : DifferentiableAt ℝ (fderiv ℝ (dlnEntropyMatrix N d)) X := by
    have hS1 := (hS_c2.contDiffAt ((invertibleMatricesOpen d).isOpen.mem_nhds
      (mem_invertibleMatricesOpen_iff.mpr hX))).fderiv_right (m := 1) (by norm_num)
    exact hS1.differentiableAt (by simp)
  have hev : ∀ᶠ Y in 𝓝 X,
      fderiv ℝ (freeEnergyMatrix E N d β) Y =
        fderiv ℝ E.evalMatrix Y - β⁻¹ • fderiv ℝ (dlnEntropyMatrix N d) Y := by
    filter_upwards [(invertibleMatricesOpen d).isOpen.mem_nhds
      (mem_invertibleMatricesOpen_iff.mpr hX)] with Y hY
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hEY := differentiableAt_evalMatrix_of_c1 hg_diff hf_c1 hY'
    have hSY := ((contDiffOn_dlnEntropyMatrix hN).contDiffAt
      ((invertibleMatricesOpen d).isOpen.mem_nhds hY)).differentiableAt (by simp)
    have hsub := hEY.hasFDerivAt.fun_sub (hSY.hasFDerivAt.const_smul β⁻¹)
    exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ by
      dsimp only; rw [freeEnergyMatrix_def]; simp only [Pi.smul_apply, smul_eq_mul])).fderiv
  exact (hE.sub (hS.const_smul β⁻¹)).congr_of_eventuallyEq hev

/-- Fréchet differentiability of `frobeniusGrad (freeEnergyMatrix E N d β)` at every invertible
matrix `X` under `C²` spectral regularity. -/
theorem differentiableAt_frobeniusGrad_freeEnergyMatrix_of_c2 {E : SpectralEnergy} {N d : ℕ}
    (hN : 1 ≤ N) (β : ℝ) (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (frobeniusGrad (freeEnergyMatrix E N d β)) X := by
  have hF2 := differentiableAt_fderiv_freeEnergyMatrix_of_c2 hN β hg_c2 hf_c2 hX
  rw [show frobeniusGrad (freeEnergyMatrix E N d β) = fun Y ↦ ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (freeEnergyMatrix E N d β) Y (Matrix.single i j (1 : ℝ)) •
        Matrix.single i j (1 : ℝ) from rfl]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (((ContinuousLinearMap.apply ℝ ℝ (Matrix.single i j (1 : ℝ))).differentiableAt.comp X
    hF2).smul_const (Matrix.single i j (1 : ℝ)))

/-- Fréchet differentiability of `matrixFlowRHS E N d β` at every invertible matrix `X` under `C²`
spectral regularity. -/
theorem differentiableAt_matrixFlowRHS_of_c2 {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (matrixFlowRHS E N d β) X := by
  have hA : DifferentiableAt ℝ (dlnMetricOpCLM N d) X :=
    ((contDiffOn_dlnMetricOpCLM N d).contDiffAt
      ((invertibleMatricesOpen d).isOpen.mem_nhds
        (mem_invertibleMatricesOpen_iff.mpr hX))).differentiableAt (by simp)
  have hG := differentiableAt_frobeniusGrad_freeEnergyMatrix_of_c2 hN β hg_c2 hf_c2 hX
  exact (hA.clm_apply hG).neg

end MatrixGradientFlow

end Papers.arxiv_2512_06137
