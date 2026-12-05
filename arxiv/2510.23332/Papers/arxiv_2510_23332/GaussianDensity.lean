module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao,
   "Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and
   Log-Concavity", arXiv:2510.23332, https://arxiv.org/abs/2510.23332. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23332.PosDefScalarAndExample1
public import PaperLib.Probability.Distributions.RubenQuadraticForm
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Quadratic-Form Density and Ruben Expansion for Distributional LQR

This module formalizes Section 3.2 (`Sec/main-results.tex:190-286`) of `arXiv:2510.23332v1`:

1. **Gaussian noise stacking (`sigmaBlockDiag`)**: block-diagonal covariance
   $\Sigma_Z = I_N \otimes \Sigma$, positive definiteness, square-root factorization
   $\Sigma_Z^{1/2} = I_N \otimes \Sigma^{1/2}$, and identification of the law of stacked i.i.d.
   zero-mean Gaussian disturbances `stackVec w` as `multivariateGaussian 0 (sigmaBlockDiag N Σ)`.
2. **Proposition 3.3 (`The:density`)**: orthogonal whitening of $S(Z)$ via
   $\Gamma = \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2} = U \Lambda U^\top$, proving the exact pointwise
   representation $S(z) = c_0 + \sum_i \lambda_i (Y_i(z) + \eta_i)^2$ with i.i.d.
   $Y_i \sim \mathcal{N}(0, 1)$, the literal Eq. (197) statement with $d = 0$, and a Case 1
   erratum disproof (`the_density_proof_formula_disproof`) exposing the missing factor of $2$,
   invalid factorization, and wrong $\eta$ sign in `Sec/main-results.tex:208-239`.
3. **Corollary 3.1 (`CorollaryRubenPDF`)**: repaired shifted Ruben gamma-mixture law, `HasPDF`,
   and almost-everywhere `pdf` identification for $G_N^K(x)$, together with Case 1 erratum
   disproofs (`corollary31_bk_formula_disproof`, `corollary31_ak_divergent_disproof`,
   `corollary31_unshifted_density_disproof`) for the literal $b_k$, $(2k)^{k-1}$ in $a_k$, and
   unshifted density claims in `Sec/main-results.tex:243-268`.
4. **Example 3.2 (`Example2`)**: verification of $\Sigma \succ 0$, $H_{20} \succ 0$, and Ruben PDF
   existence/formula on the 3-state data-center cooling system with $N = 20$ and
   $x = [3, 3, 3]^\top$ (`Sec/main-results.tex:269-286`; the figure `Sec/gaussianpdf.pdf` is not
   included in the arXiv source tarball and depicts an empirical numerical plot).

## Main declarations

* `Papers.arxiv_2510_23332.sigmaBlockDiag`,
  `Papers.arxiv_2510_23332.cfcSqrt_sigmaBlockDiag`,
  `Papers.arxiv_2510_23332.hasLaw_stackVec_multivariateGaussian`.
* `Papers.arxiv_2510_23332.gammaQuadMat`, `Papers.arxiv_2510_23332.densityEigenvalues`,
  `Papers.arxiv_2510_23332.gaussianQuadCoord`, `Papers.arxiv_2510_23332.gaussianQuadShift`,
  `Papers.arxiv_2510_23332.gaussianQuadConstShift`,
  `Papers.arxiv_2510_23332.quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq`,
  `Papers.arxiv_2510_23332.hasLaw_truncatedReturn_eq_const_add_sum_sq`,
  `Papers.arxiv_2510_23332.the_density_proof_formula_disproof`.
* `Papers.arxiv_2510_23332.exists_rubenBeta_valid`,
  `Papers.arxiv_2510_23332.hasLaw_truncatedReturn_rubenPDF`,
  `Papers.arxiv_2510_23332.hasPDF_truncatedReturn_rubenPDF`,
  `Papers.arxiv_2510_23332.pdf_eq_rubenPDF_truncatedReturn`,
  `Papers.arxiv_2510_23332.paperLiteralRubenB`,
  `Papers.arxiv_2510_23332.paperLiteralRubenA`,
  `Papers.arxiv_2510_23332.corollary31_bk_formula_disproof`,
  `Papers.arxiv_2510_23332.corollary31_ak_divergent_disproof`,
  `Papers.arxiv_2510_23332.corollary31_unshifted_density_disproof`.
* `Papers.arxiv_2510_23332.exam2Sigma`, `Papers.arxiv_2510_23332.exam2X`,
  `Papers.arxiv_2510_23332.exam2Sigma_posDef`,
  `Papers.arxiv_2510_23332.exam2_blockH_posDef`,
  `Papers.arxiv_2510_23332.exam2_truncatedReturn_hasPDF`,
  `Papers.arxiv_2510_23332.exam2_pdf_eq_rubenPDF`.

## Source correspondence

* `Sec/main-results.tex:193-240` (`The:density`): `gammaQuadMat`, `densityEigenvalues`,
  `gaussianQuadCoord`, `gaussianQuadShift`, `gaussianQuadConstShift`,
  `quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq`,
  `quadReturnForm_eq_paper_eq197_of_d_zero`, `hasLaw_truncatedReturn_eq_const_add_sum_sq`,
  `the_density_proof_formula_disproof`.
* `Sec/main-results.tex:243-268` (Corollary 3.1): `exists_rubenBeta_valid`,
  `hasLaw_truncatedReturn_rubenPDF`, `hasPDF_truncatedReturn_rubenPDF`,
  `pdf_eq_rubenPDF_truncatedReturn`, `corollary31_bk_formula_disproof`,
  `corollary31_ak_divergent_disproof`, `corollary31_unshifted_density_disproof`.
* `Sec/main-results.tex:269-286` (Example 3.2): `exam2Sigma`, `exam2X`, `exam2Sigma_posDef`,
  `exam2_blockH_posDef`, `exam2_truncatedReturn_hasPDF`, `exam2_pdf_eq_rubenPDF`.

## Formalization Notes

* `Sec/main-results.tex:208,216,239` (proof of `The:density`): drops the factor of `2` on
  $L_N^\top Z$, sets $Z + d = \Sigma_Z^{1/2}(\Sigma_Z^{-1/2} Z + d)$, and defines
  $\eta = -\Lambda^{-1} U^\top \Gamma d$ with $d = \frac{1}{2} H_N^{-1} L_N$ (`1`-step witness
  `the_density_proof_formula_disproof`). Repaired with $\eta_i = (U^\top \Sigma_Z^{1/2} L_N)_i /
  \lambda_i$ and $c_0 = x^\top P x - \eta^\top \Lambda \eta$.
* `Sec/main-results.tex:246,259,262` (Corollary 3.1): defines $b_k = k\beta \sum_i \eta_i
  \lambda_i^{c_i} + \sum_i c_i^k$, $a_k = (2k)^{k-1}\sum_{l=0}^{k-1} b_{k-l} a_l$ (divergent
  for all $g > 0$), and omits the constant shift $c_0 = x^\top P x - \eta^\top \Lambda \eta$
  from $f_G(g)$ (`corollary31_bk_formula_disproof`, `corollary31_ak_divergent_disproof`,
  `corollary31_unshifted_density_disproof`). Repaired via `ProbabilityTheory.rubenPDF` evaluated
  at $g - c_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23332

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped NNReal InnerProductSpace

section GaussianStacking

/-- Block-diagonal covariance matrix $\Sigma_Z = I_N \otimes S$ on `Σ _ : Fin N, n` having
`N` identical diagonal blocks `S : Matrix n n ℝ`. -/
def sigmaBlockDiag {n : Type*} (N : ℕ) (S : Matrix n n ℝ) :
    Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ :=
  Matrix.ofSigmaBlocks fun i j ↦ if i = j then S else 0

/-- Definitional formula for `sigmaBlockDiag`. -/
theorem sigmaBlockDiag_def {n : Type*} (N : ℕ) (S : Matrix n n ℝ) :
    sigmaBlockDiag N S = Matrix.ofSigmaBlocks fun i j ↦ if i = j then S else 0 := by
  unfold sigmaBlockDiag; rfl

/-- Entrywise evaluation of `sigmaBlockDiag`. -/
@[simp]
theorem sigmaBlockDiag_apply {n : Type*} (N : ℕ) (S : Matrix n n ℝ) (a b : Σ _ : Fin N, n) :
    sigmaBlockDiag N S a b = if a.1 = b.1 then S a.2 b.2 else 0 := by
  unfold sigmaBlockDiag
  rw [Matrix.ofSigmaBlocks_apply]
  split_ifs <;> simp

/-- Reindexing `sigmaBlockDiag N S` along `(Equiv.sigmaEquivProd (Fin N) n).symm` recovers the
Kronecker product `(1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S`. -/
theorem sigmaBlockDiag_submatrix_prod {n : Type*} (N : ℕ) (S : Matrix n n ℝ) :
    (sigmaBlockDiag N S).submatrix (Equiv.sigmaEquivProd (Fin N) n).symm
        (Equiv.sigmaEquivProd (Fin N) n).symm =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.submatrix_apply, Equiv.sigmaEquivProd_symm_apply, sigmaBlockDiag_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs with h
  · simp
  · simp

/-- Symmetry of `sigmaBlockDiag N S` when `S` is symmetric. -/
theorem isSymm_sigmaBlockDiag {n : Type*} (N : ℕ) {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (sigmaBlockDiag N S).IsSymm := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.transpose_apply, sigmaBlockDiag_apply]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun hS.eq u) v
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Positive semidefiniteness of `sigmaBlockDiag N S` when `S` is positive semidefinite. -/
theorem posSemidef_sigmaBlockDiag {n : Type*} [Finite n] (N : ℕ) {S : Matrix n n ℝ}
    (hS : S.PosSemidef) : (sigmaBlockDiag N S).PosSemidef := by
  have hk : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S).PosSemidef :=
    (Matrix.PosSemidef.one).kronecker hS
  have hsub := hk.submatrix (Equiv.sigmaEquivProd (Fin N) n)
  have heq : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S).submatrix
      (Equiv.sigmaEquivProd (Fin N) n) (Equiv.sigmaEquivProd (Fin N) n) =
      sigmaBlockDiag N S := by
    rw [← sigmaBlockDiag_submatrix_prod N S]
    ext ⟨i, u⟩ ⟨j, v⟩
    simp
  rwa [heq] at hsub

/-- Positive definiteness of `sigmaBlockDiag N S` when `S` is positive definite. -/
theorem posDef_sigmaBlockDiag {n : Type*} (N : ℕ) {S : Matrix n n ℝ}
    (hS : S.PosDef) : (sigmaBlockDiag N S).PosDef := by
  have hk : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S).PosDef :=
    Matrix.PosDef.one_kronecker hS
  have hsub := hk.submatrix (Equiv.sigmaEquivProd (Fin N) n).injective
  have heq : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ S).submatrix
      (Equiv.sigmaEquivProd (Fin N) n) (Equiv.sigmaEquivProd (Fin N) n) =
      sigmaBlockDiag N S := by
    rw [← sigmaBlockDiag_submatrix_prod N S]
    ext ⟨i, u⟩ ⟨j, v⟩
    simp
  rwa [heq] at hsub

/-- Blockwise multiplication law for `sigmaBlockDiag`. -/
theorem sigmaBlockDiag_mul {n : Type*} [Fintype n] (N : ℕ) (S₁ S₂ : Matrix n n ℝ) :
    sigmaBlockDiag N S₁ * sigmaBlockDiag N S₂ = sigmaBlockDiag N (S₁ * S₂) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, sigmaBlockDiag_apply]
  rw [Finset.sum_eq_single i
    (fun k _ hki ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hki.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
  · simp [hij]

/-- Principal square root distributes over `sigmaBlockDiag` for positive semidefinite `S`:
$\Sigma_Z^{1/2} = I_N \otimes S^{1/2}$. -/
theorem cfcSqrt_sigmaBlockDiag {n : Type*} [Fintype n] (N : ℕ)
    {S : Matrix n n ℝ} (hS : S.PosSemidef)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint]
    [NonUnitalContinuousFunctionalCalculus ℝ
      (Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ) IsSelfAdjoint] :
    CFC.sqrt (sigmaBlockDiag N S) = sigmaBlockDiag N (CFC.sqrt S) := by
  have hSigma : (sigmaBlockDiag N S).PosSemidef := posSemidef_sigmaBlockDiag N hS
  have hsqS : (CFC.sqrt S).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hsqSigma : (sigmaBlockDiag N (CFC.sqrt S)).PosSemidef := posSemidef_sigmaBlockDiag N hsqS
  rw [CFC.sqrt_eq_iff (sigmaBlockDiag N S) (sigmaBlockDiag N (CFC.sqrt S))
    hSigma.nonneg hsqSigma.nonneg, sigmaBlockDiag_mul, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- Stacking `N` mutually independent zero-mean Gaussian random vectors with covariance `S` gives
a multivariate Gaussian vector with mean `0` and block-diagonal covariance `sigmaBlockDiag N S`. -/
theorem hasLaw_stackVec_multivariateGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {w : Fin N → Ω → n → ℝ} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (stackVec (fun k ↦ w k ω)))
      (multivariateGaussian 0 (sigmaBlockDiag N S)) Pr := by
  have hprob : IsProbabilityMeasure Pr := hindep.isProbabilityMeasure
  have hw_ae : ∀ k : Fin N, AEMeasurable (w k) Pr := fun k ↦
    (WithLp.measurable_ofLp 2 (n → ℝ)).comp_aemeasurable (hlaw k).aemeasurable
  have hstack_ae : AEMeasurable (fun ω ↦ WithLp.toLp 2 (stackVec (fun k ↦ w k ω))) Pr :=
    ((WithLp.measurable_toLp 2 ((Σ _ : Fin N, n) → ℝ)).comp measurable_stackVec).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hw_ae)
  refine ⟨hstack_ae, ?_⟩
  have hWk_indep : iIndepFun (fun k ω ↦ WithLp.toLp 2 (w k ω)) Pr :=
    hindep.comp (fun _ ↦ WithLp.toLp 2) (fun _ ↦ WithLp.measurable_toLp 2 (n → ℝ))
  refine Measure.ext_of_charFun ?_
  ext t
  let tk : Fin N → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (fun u ↦ t ⟨k, u⟩)
  let Wk : Fin N → Ω → EuclideanSpace ℝ n := fun k ω ↦ WithLp.toLp 2 (w k ω)
  have hinner (ω : Ω) :
      ⟪WithLp.toLp 2 (stackVec (fun k ↦ w k ω)), t⟫_ℝ = ∑ k : Fin N, ⟪Wk k ω, tk k⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sigma,
      stackVec_apply, Wk, tk]
  have hexp_prod (ω : Ω) :
      Complex.exp ((⟪WithLp.toLp 2 (stackVec (fun k ↦ w k ω)), t⟫_ℝ : ℂ) * Complex.I) =
        ∏ k : Fin N, Complex.exp ((⟪Wk k ω, tk k⟫_ℝ : ℂ) * Complex.I) := by
    rw [hinner ω, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  have hlhs :
      charFun (Pr.map fun ω ↦ WithLp.toLp 2 (stackVec (fun k ↦ w k ω))) t =
        ∏ k : Fin N, ∫ ω, Complex.exp ((⟪Wk k ω, tk k⟫_ℝ : ℂ) * Complex.I) ∂Pr := by
    rw [charFun_apply, integral_map hstack_ae (by fun_prop)]
    simp_rw [hexp_prod]
    exact hWk_indep.integral_fun_prod_comp
      (f := fun k (y : EuclideanSpace ℝ n) ↦ Complex.exp ((⟪y, tk k⟫_ℝ : ℂ) * Complex.I))
      (fun k ↦ (hlaw k).aemeasurable)
      (fun k ↦ Continuous.aestronglyMeasurable (by fun_prop))
  have hfactor (k : Fin N) :
      ∫ ω, Complex.exp ((⟪Wk k ω, tk k⟫_ℝ : ℂ) * Complex.I) ∂Pr =
        Complex.exp (-(((tk k).ofLp ⬝ᵥ S *ᵥ (tk k).ofLp : ℝ) : ℂ) / 2) := by
    have hmap := integral_map (hlaw k).aemeasurable
      (Continuous.aestronglyMeasurable (f := fun y : EuclideanSpace ℝ n ↦
        Complex.exp ((⟪y, tk k⟫_ℝ : ℂ) * Complex.I)) (by fun_prop))
    rw [← hmap, (hlaw k).map_eq, ← charFun_apply, charFun_multivariateGaussian hS (tk k)]
    simp [neg_div]
  have hquad_eq :
      t.ofLp ⬝ᵥ (sigmaBlockDiag N S *ᵥ t.ofLp) =
        ∑ k : Fin N, (tk k).ofLp ⬝ᵥ (S *ᵥ (tk k).ofLp) := by
    simp only [dotProduct, mulVec, Fintype.sum_sigma, sigmaBlockDiag_apply, tk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single k
      (fun j _ hjk ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hjk.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte]
  rw [hlhs]
  simp_rw [hfactor]
  rw [← Complex.exp_sum, charFun_multivariateGaussian (posSemidef_sigmaBlockDiag N hS) t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum, hquad_eq, neg_div]

end GaussianStacking

section PropositionDensity

private lemma mulVec_dotProduct_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (u v : ι → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm (M *ᵥ u) v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

/-- Congruentially scaled quadratic-form matrix
$\Gamma = \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2}$ from `Sec/main-results.tex:221`. -/
def gammaQuadMat {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) : Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ :=
  CFC.sqrt (sigmaBlockDiag N S) * blockH A B K P γ N * CFC.sqrt (sigmaBlockDiag N S)

/-- Definitional formula for `gammaQuadMat`. -/
theorem gammaQuadMat_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) :
    gammaQuadMat A B K P γ N S =
      CFC.sqrt (sigmaBlockDiag N S) * blockH A B K P γ N * CFC.sqrt (sigmaBlockDiag N S) := by
  unfold gammaQuadMat; rfl

/-- Symmetry/Hermiticity of `gammaQuadMat` whenever `P` is symmetric. -/
theorem isHermitian_gammaQuadMat {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (γ : ℝ) (N : ℕ) (S : Matrix n n ℝ) : (gammaQuadMat A B K P γ N S).IsHermitian := by
  rw [gammaQuadMat_def]
  exact Matrix.isHermitian_sqrt_mul_mul_sqrt (sigmaBlockDiag N S) (isHermitian_blockH A B K hP γ N)

/-- Positive definiteness of $\Gamma = \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2}$ whenever
$H_N \succ 0$ and $\Sigma \succ 0$. -/
theorem posDef_gammaQuadMat {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef) :
    (gammaQuadMat A B K P γ N S).PosDef := by
  have hSZ : (sigmaBlockDiag N S).PosDef := posDef_sigmaBlockDiag N hS
  have hunit : IsUnit (CFC.sqrt (sigmaBlockDiag N S)) :=
    hSZ.isStrictlyPositive.isUnit_cfcSqrt (sigmaBlockDiag N S)
  have hsymm : (CFC.sqrt (sigmaBlockDiag N S))ᵀ = CFC.sqrt (sigmaBlockDiag N S) :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.isSymm
  rw [gammaQuadMat_def]
  have hcong := hunit.posDef_star_left_conjugate_iff (x := blockH A B K P γ N)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hsymm] at hcong
  exact hcong.mpr hH

/-- Positive eigenvalues $\lambda_i > 0$ of $\Gamma = \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2}$. -/
def densityEigenvalues {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef) :
    (Σ _ : Fin N, n) → ℝ :=
  (posDef_gammaQuadMat A B K P γ N S hH hS).isHermitian.eigenvalues

/-- Definitional formula for `densityEigenvalues`. -/
theorem densityEigenvalues_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef) :
    densityEigenvalues A B K P γ N S hH hS =
      (posDef_gammaQuadMat A B K P γ N S hH hS).isHermitian.eigenvalues := by
  unfold densityEigenvalues; rfl

/-- Positivity of every eigenvalue $\lambda_i > 0$ of $\Gamma$. -/
theorem densityEigenvalues_pos {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    (i : Σ _ : Fin N, n) : 0 < densityEigenvalues A B K P γ N S hH hS i := by
  rw [densityEigenvalues_def]
  exact (posDef_gammaQuadMat A B K P γ N S hH hS).eigenvalues_pos i

/-- Orthogonal whitening map $Y(z) = U^\top \Sigma_Z^{-1/2} z$, where $U$ orthogonally
diagonalizes $\Gamma = \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2} = U \Lambda U^\top$. -/
def gaussianQuadCoord {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    (z : (Σ _ : Fin N, n) → ℝ) : (Σ _ : Fin N, n) → ℝ :=
  ((posDef_gammaQuadMat A B K P γ N S hH hS).isHermitian.eigenvectorUnitary :
    Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ)ᵀ *ᵥ
    ((CFC.sqrt (sigmaBlockDiag N S))⁻¹ *ᵥ z)

/-- Definitional formula for `gaussianQuadCoord`. -/
theorem gaussianQuadCoord_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    (z : (Σ _ : Fin N, n) → ℝ) :
    gaussianQuadCoord A B K P γ N S hH hS z =
      ((posDef_gammaQuadMat A B K P γ N S hH hS).isHermitian.eigenvectorUnitary :
        Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ)ᵀ *ᵥ
        ((CFC.sqrt (sigmaBlockDiag N S))⁻¹ *ᵥ z) := by
  unfold gaussianQuadCoord; rfl

/-- Repaired noncentrality shift vector
$\eta_i = (U^\top \Sigma_Z^{1/2} L_N)_i / \lambda_i$ (with `+` sign, correcting the proof's `-`
sign and factor of $1/2$ at `Sec/main-results.tex:208-239`). -/
def gaussianQuadShift {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ) (hH : (blockH A B K P γ N).PosDef)
    (hS : S.PosDef) : (Σ _ : Fin N, n) → ℝ :=
  fun i ↦
    (((posDef_gammaQuadMat A B K P γ N S hH hS).isHermitian.eigenvectorUnitary :
        Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ)ᵀ *ᵥ
        (CFC.sqrt (sigmaBlockDiag N S) *ᵥ linearCoeff A B K P γ N x)) i /
      densityEigenvalues A B K P γ N S hH hS i

/-- Definitional formula for `gaussianQuadShift`. -/
theorem gaussianQuadShift_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ) (hH : (blockH A B K P γ N).PosDef)
    (hS : S.PosDef) :
    gaussianQuadShift A B K P γ N S x hH hS = fun i ↦
      (((posDef_gammaQuadMat A B K P γ N S hH hS).isHermitian.eigenvectorUnitary :
          Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ)ᵀ *ᵥ
          (CFC.sqrt (sigmaBlockDiag N S) *ᵥ linearCoeff A B K P γ N x)) i /
        densityEigenvalues A B K P γ N S hH hS i := by
  unfold gaussianQuadShift; rfl

/-- Exact constant quadratic shift $c_0 = x^\top P x - \sum_i \lambda_i \eta_i^2$. -/
def gaussianQuadConstShift {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ) (hH : (blockH A B K P γ N).PosDef)
    (hS : S.PosDef) : ℝ :=
  constCoeff P x -
    ∑ i : Σ _ : Fin N, n,
      densityEigenvalues A B K P γ N S hH hS i *
        gaussianQuadShift A B K P γ N S x hH hS i ^ 2

/-- Definitional formula for `gaussianQuadConstShift`. -/
theorem gaussianQuadConstShift_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ) (hH : (blockH A B K P γ N).PosDef)
    (hS : S.PosDef) :
    gaussianQuadConstShift A B K P γ N S x hH hS =
      constCoeff P x -
        ∑ i : Σ _ : Fin N, n,
          densityEigenvalues A B K P γ N S hH hS i *
            gaussianQuadShift A B K P γ N S x hH hS i ^ 2 := by
  unfold gaussianQuadConstShift; rfl

/-- **Proposition 3.3 (`The:density`, pointwise quadratic identity)**: for any
$z \in \mathbb{R}^{Nn}$,
$S(z) = c_0 + \sum_i \lambda_i (Y_i(z) + \eta_i)^2$. -/
theorem quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    (z : (Σ _ : Fin N, n) → ℝ) :
    quadReturnForm A B K P γ N x z =
      gaussianQuadConstShift A B K P γ N S x hH hS +
        ∑ i : Σ _ : Fin N, n,
          densityEigenvalues A B K P γ N S hH hS i *
            (gaussianQuadCoord A B K P γ N S hH hS z i +
              gaussianQuadShift A B K P γ N S x hH hS i) ^ 2 := by
  let SZ := sigmaBlockDiag N S
  let R := CFC.sqrt SZ
  let hΓ := posDef_gammaQuadMat A B K P γ N S hH hS
  let U : Matrix (Σ _ : Fin N, n) (Σ _ : Fin N, n) ℝ :=
    (hΓ.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
  let lam := densityEigenvalues A B K P γ N S hH hS
  let Y := gaussianQuadCoord A B K P γ N S hH hS z
  let eta := gaussianQuadShift A B K P γ N S x hH hS
  have hSZ : SZ.PosDef := posDef_sigmaBlockDiag N hS
  have hdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSZ.isStrictlyPositive.isUnit_cfcSqrt SZ)
  have hR_symm : Rᵀ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg SZ)).isHermitian.isSymm
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hU_mul : U * Uᵀ = 1 := by
    have hmem := hΓ.isHermitian.eigenvectorUnitary.2
    have hmul := Unitary.mul_star_self_of_mem hmem
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmul
  have hU_conj : Uᵀ * gammaQuadMat A B K P γ N S * U = Matrix.diagonal lam := by
    have hcs := hΓ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hcs
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, lam, densityEigenvalues_def, U] using
      hcs
  have hz_eq : z = R *ᵥ (U *ᵥ Y) := by
    have hUY : U *ᵥ Y = R⁻¹ *ᵥ z := by
      dsimp [Y]
      rw [gaussianQuadCoord_def, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [hUY, Matrix.mulVec_mulVec, hR_mul_inv, Matrix.one_mulVec]
  have hquad : z ⬝ᵥ (blockH A B K P γ N *ᵥ z) = ∑ i, lam i * Y i ^ 2 := by
    calc z ⬝ᵥ (blockH A B K P γ N *ᵥ z)
        = (R *ᵥ (U *ᵥ Y)) ⬝ᵥ (blockH A B K P γ N *ᵥ (R *ᵥ (U *ᵥ Y))) := by rw [← hz_eq]
      _ = (U *ᵥ Y) ⬝ᵥ (Rᵀ *ᵥ (blockH A B K P γ N *ᵥ (R *ᵥ (U *ᵥ Y)))) :=
          mulVec_dotProduct_eq R (U *ᵥ Y) _
      _ = (U *ᵥ Y) ⬝ᵥ (gammaQuadMat A B K P γ N S *ᵥ (U *ᵥ Y)) := by
          rw [hR_symm, gammaQuadMat_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = Y ⬝ᵥ (Uᵀ *ᵥ (gammaQuadMat A B K P γ N S *ᵥ (U *ᵥ Y))) :=
          mulVec_dotProduct_eq U Y _
      _ = Y ⬝ᵥ ((Uᵀ * gammaQuadMat A B K P γ N S * U) *ᵥ Y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Y ⬝ᵥ (Matrix.diagonal lam *ᵥ Y) := by rw [hU_conj]
      _ = ∑ i, lam i * Y i ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hlin : 2 * (linearCoeff A B K P γ N x ⬝ᵥ z) = ∑ i, 2 * lam i * eta i * Y i := by
    have hlz : linearCoeff A B K P γ N x ⬝ᵥ z = (Uᵀ *ᵥ (R *ᵥ linearCoeff A B K P γ N x)) ⬝ᵥ Y := by
      calc linearCoeff A B K P γ N x ⬝ᵥ z
          = (R *ᵥ (U *ᵥ Y)) ⬝ᵥ linearCoeff A B K P γ N x := by rw [← hz_eq, dotProduct_comm]
        _ = (U *ᵥ Y) ⬝ᵥ (Rᵀ *ᵥ linearCoeff A B K P γ N x) := mulVec_dotProduct_eq R _ _
        _ = Y ⬝ᵥ (Uᵀ *ᵥ (R *ᵥ linearCoeff A B K P γ N x)) := by
            rw [hR_symm]; exact mulVec_dotProduct_eq U _ _
        _ = (Uᵀ *ᵥ (R *ᵥ linearCoeff A B K P γ N x)) ⬝ᵥ Y := dotProduct_comm _ _
    rw [hlz, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam_ne : lam i ≠ 0 := (densityEigenvalues_pos A B K P γ N S hH hS i).ne'
    have heta_mul : lam i * eta i = (Uᵀ *ᵥ (R *ᵥ linearCoeff A B K P γ N x)) i := by
      dsimp [eta]
      rw [gaussianQuadShift_def]
      exact mul_div_cancel₀ _ hlam_ne
    rw [← heta_mul]
    ring
  rw [quadReturnForm_def, gaussianQuadConstShift_def, hquad, hlin]
  have hsq_sum :
      ∑ i : Σ _ : Fin N, n, lam i * (Y i + eta i) ^ 2 =
        (∑ i, lam i * Y i ^ 2) + (∑ i, 2 * lam i * eta i * Y i) + (∑ i, lam i * eta i ^ 2) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change (∑ i, lam i * Y i ^ 2) + (∑ i, 2 * lam i * eta i * Y i) + constCoeff P x =
    (constCoeff P x - ∑ i, lam i * eta i ^ 2) + ∑ i, lam i * (Y i + eta i) ^ 2
  rw [hsq_sum]
  ring

/-- **Proposition 3.3 (`The:density`, literal Eq. (197) existence statement)**: taking
$d = 0$, there exist $\lambda_i > 0$, $\eta$, and $d$ depending on $H_N, L_N, c$ satisfying the
literal Eq. (197) algebraic identity in `Sec/main-results.tex:197`. -/
theorem quadReturnForm_eq_paper_eq197_of_d_zero
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ)
    (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef) :
    ∃ (lam : (Σ _ : Fin N, n) → ℝ) (eta d : (Σ _ : Fin N, n) → ℝ),
      (∀ i, 0 < lam i) ∧
      ∀ z : (Σ _ : Fin N, n) → ℝ,
        quadReturnForm A B K P γ N x z =
          (∑ i, lam i * (gaussianQuadCoord A B K P γ N S hH hS z i + eta i) ^ 2) +
            x ⬝ᵥ (P *ᵥ x) - (∑ i, lam i * eta i ^ 2) +
            d ⬝ᵥ ((gammaQuadMat A B K P γ N S - blockH A B K P γ N) *ᵥ d) := by
  refine ⟨densityEigenvalues A B K P γ N S hH hS,
    gaussianQuadShift A B K P γ N S x hH hS, 0,
    densityEigenvalues_pos A B K P γ N S hH hS, fun z ↦ ?_⟩
  rw [quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq A B K P γ N S x hH hS z,
    gaussianQuadConstShift_def, constCoeff_def]
  simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
  ring

/-- The whitened vector $Y(Z) = U^\top \Sigma_Z^{-1/2} Z$ has law `Measure.pi (fun _ ↦ N(0, 1))`. -/
theorem gaussianQuadCoord_hasLaw_pi {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    {N : ℕ} {S : Matrix n n ℝ} (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) :
    HasLaw (fun ω ↦ gaussianQuadCoord A B K P γ N S hH hS (stackVec fun k ↦ w k ω))
      (Measure.pi fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1) Pr := by
  let SZ := sigmaBlockDiag N S
  let hSZ : SZ.PosDef := posDef_sigmaBlockDiag N hS
  let hΓ := posDef_gammaQuadMat A B K P γ N S hH hS
  let T₁ : EuclideanSpace ℝ (Σ _ : Fin N, n) →L[ℝ] EuclideanSpace ℝ (Σ _ : Fin N, n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SZ)⁻¹
  let T₂ : EuclideanSpace ℝ (Σ _ : Fin N, n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Σ _ : Fin N, n) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv hΓ.isHermitian.eigenvectorUnitary⁻¹
  have hZ : HasLaw (fun ω ↦ WithLp.toLp 2 (stackVec fun k ↦ w k ω))
      (multivariateGaussian 0 SZ) Pr :=
    hasLaw_stackVec_multivariateGaussian hS.posSemidef hindep hlaw
  have hT₁_law : HasLaw T₁ (stdGaussian (EuclideanSpace ℝ (Σ _ : Fin N, n)))
      (multivariateGaussian 0 SZ) := by
    refine ⟨T₁.continuous.measurable.aemeasurable, ?_⟩
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt SZ,
      Measure.map_map T₁.continuous.measurable
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SZ)).continuous.measurable]
    have hcomp : T₁ ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SZ) = id := by
      ext x i
      have hdet : IsUnit (CFC.sqrt SZ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hSZ.isStrictlyPositive.isUnit_cfcSqrt SZ)
      have hinv : (CFC.sqrt SZ)⁻¹ * CFC.sqrt SZ = 1 := Matrix.nonsing_inv_mul _ hdet
      change ((toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SZ)⁻¹ *
        toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SZ)) x) i = x i
      rw [← map_mul, hinv, map_one, one_apply_eq_self]
    rw [hcomp, Measure.map_id]
  have hT₂_law : HasLaw T₂ (stdGaussian (EuclideanSpace ℝ (Σ _ : Fin N, n)))
      (stdGaussian (EuclideanSpace ℝ (Σ _ : Fin N, n))) :=
    ⟨T₂.continuous.measurable.aemeasurable, stdGaussian_map T₂⟩
  have hofLp_law : HasLaw WithLp.ofLp (Measure.pi fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Σ _ : Fin N, n))) := by
    refine ⟨(WithLp.measurable_ofLp 2 ((Σ _ : Fin N, n) → ℝ)).aemeasurable, ?_⟩
    rw [← map_pi_eq_stdGaussian,
      Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    have hcomp : (WithLp.ofLp : EuclideanSpace ℝ (Σ _ : Fin N, n) → _) ∘ WithLp.toLp 2 = id :=
      rfl
    rw [hcomp, Measure.map_id]
  have hcomp_law :
      HasLaw (fun ω ↦ WithLp.ofLp (T₂ (T₁ (WithLp.toLp 2 (stackVec fun k ↦ w k ω)))))
        (Measure.pi fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1) Pr :=
    hofLp_law.comp (hT₂_law.comp (hT₁_law.comp hZ))
  refine hcomp_law.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Matrix.toEuclideanCLM_toLp, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    WithLp.ofLp_toLp,
    show hΓ.isHermitian.eigenvectorUnitary⁻¹ = star hΓ.isHermitian.eigenvectorUnitary from rfl,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (gaussianQuadCoord_def A B K P γ N S hH hS _).symm

/-- Each whitened coordinate $Y_i(Z)$ has standard univariate normal law `gaussianReal 0 1`. -/
theorem gaussianQuadCoord_hasLaw_gaussianReal
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    {N : ℕ} {S : Matrix n n ℝ} (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr)
    (i : Σ _ : Fin N, n) :
    HasLaw (fun ω ↦ gaussianQuadCoord A B K P γ N S hH hS (stackVec fun k ↦ w k ω) i)
      (gaussianReal 0 1) Pr :=
  (measurePreserving_eval (fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1) i).fun_comp_hasLaw
    (gaussianQuadCoord_hasLaw_pi hH hS hindep hlaw)

/-- The whitened coordinates $(Y_i(Z))_{i \in \mathrm{Fin}\,N \times n}$ are mutually
independent under `Pr`. -/
theorem gaussianQuadCoord_iIndepFun
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    {N : ℕ} {S : Matrix n n ℝ} (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) :
    iIndepFun (fun i ω ↦ gaussianQuadCoord A B K P γ N S hH hS (stackVec fun k ↦ w k ω) i)
      Pr := by
  have hprob : IsProbabilityMeasure Pr := hindep.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi
    (gaussianQuadCoord_hasLaw_gaussianReal hH hS hindep hlaw)).mpr
    (gaussianQuadCoord_hasLaw_pi hH hS hindep hlaw)

/-- **Proposition 3.3 (`The:density`, distributional form)**: under symmetric $P$, $H_N \succ 0$,
and i.i.d. Gaussian noise $w_k \sim \mathcal{N}(0, \Sigma)$ with $\Sigma \succ 0$, the truncated
random return $G_N^K(x)$ has the law of
$c_0 + \sum_i \lambda_i (Y_i + \eta_i)^2$ for i.i.d. $Y_i \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_truncatedReturn_eq_const_add_sum_sq
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (γ : ℝ) (N : ℕ) (S : Matrix n n ℝ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) :
    HasLaw (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
      ((Measure.pi fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1).map fun y ↦
        gaussianQuadConstShift A B K P γ N S x hH hS +
          ∑ i, densityEigenvalues A B K P γ N S hH hS i *
            (y i + gaussianQuadShift A B K P γ N S x hH hS i) ^ 2)
      Pr := by
  let f : ((Σ _ : Fin N, n) → ℝ) → ℝ := fun y ↦
    gaussianQuadConstShift A B K P γ N S x hH hS +
      ∑ i, densityEigenvalues A B K P γ N S hH hS i *
        (y i + gaussianQuadShift A B K P γ N S x hH hS i) ^ 2
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hY_law := gaussianQuadCoord_hasLaw_pi hH hS hindep hlaw
  have hf_law : HasLaw f
      ((Measure.pi fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1).map f)
      (Measure.pi fun _ : Σ _ : Fin N, n ↦ gaussianReal 0 1) :=
    ⟨hf_meas.aemeasurable, rfl⟩
  refine (hf_law.comp hY_law).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [f]
  rw [truncatedReturn_eq_quadReturnForm A B K hP γ N x,
    quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq A B K P γ N S x hH hS]

private lemma eigval_of_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hc : M = c • (1 : Matrix ι ι ℝ)) (i : ι) : hM.eigenvalues i = c := by
  have hv : c • (hM.eigenvectorBasis i).ofLp =
      hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp := by
    calc c • (hM.eigenvectorBasis i).ofLp
        = (c • (1 : Matrix ι ι ℝ)) *ᵥ (hM.eigenvectorBasis i).ofLp := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = M *ᵥ (hM.eigenvectorBasis i).ofLp := by rw [← hc]
      _ = hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp := hM.mulVec_eigenvectorBasis i
  have hne : (hM.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hn := hM.eigenvectorBasis.norm_eq_one i
    rw [show hM.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  exact (smul_left_injective ℝ hne hv).symm

private lemma fin1_pi_gaussian_indep_and_law (S : Matrix (Fin 1) (Fin 1) ℝ) :
    let Pr : Measure (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ ↦ multivariateGaussian 0 S
    let w : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → Fin 1 → ℝ := fun k ω ↦ (ω k).ofLp
    IsProbabilityMeasure Pr ∧ iIndepFun w Pr ∧
      (∀ k : Fin 1, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) := by
  intro Pr w
  have hlaw : ∀ k : Fin 1,
      HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr := fun k ↦ by
    simpa [w] using (measurePreserving_eval (fun _ : Fin 1 ↦ multivariateGaussian 0 S) k).hasLaw
  have hindep : iIndepFun w Pr := by
    have hi : iIndepFun (fun k (ω : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ ω k) Pr :=
      (iIndepFun_iff_hasLaw_pi_pi fun k ↦
        (measurePreserving_eval (fun _ : Fin 1 ↦ multivariateGaussian 0 S) k).hasLaw).mpr HasLaw.id
    exact hi.comp (fun _ ↦ WithLp.ofLp) (fun _ ↦ WithLp.measurable_ofLp 2 (Fin 1 → ℝ))
  exact ⟨inferInstance, hindep, hlaw⟩

private lemma gaussianReal_Ioo_pos {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal μ v (Set.Ioo a b) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hvol0 : volume (Set.Ioo a b) = 0 := (gaussianReal_absolutelyContinuous' μ hv) hzero
  have hvol_pos : 0 < volume (Set.Ioo a b) :=
    isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩
  exact hvol_pos.ne' hvol0

/-- **Case 1 Erratum Disproof (`Sec/main-results.tex:208,216,239`, proof of `The:density`)**:
witness on $n = 1, p = 1, N = 1, A = [[1/2]], B = 0, K = 0, Q = [[1]], R = [[1]], \gamma = 1/2,
P = [[8/7]], x = [1], \Sigma = [[4]]$ satisfying all standing and local hypotheses, showing:
(a) the factor-of-2 drop in `Sec/main-results.tex:208` fails at $z = [1]$,
(b) the bogus factorization `Sec/main-results.tex:216` fails at $z = 0$, and
(c) evaluating Eq. (197) with the proof's $d = \frac{1}{2} H_N^{-1} L_N$ and
$\eta_{\mathrm{proof}} = -\Lambda^{-1} U^\top \Gamma d$ yields a measure giving probability `0`
to `Set.Iio (54 / 49)` whereas `Pr.map (truncatedReturn ...)` gives strictly positive measure. -/
theorem the_density_proof_formula_disproof :
    ∃ (A B K Q R P S : Matrix (Fin 1) (Fin 1) ℝ) (γ : ℝ) (x : Fin 1 → ℝ)
      (Ω : Type) (_mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (w : Fin 1 → Ω → Fin 1 → ℝ),
      Q.PosDef ∧ R.PosDef ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ‖closedLoopMat A B K‖ < 1 ∧ IsLyapunovSol A B K Q R γ P ∧ P.PosDef ∧
      AssumptionPhi (spectralBoundBar Q R K P γ) γ 1 ∧
      ∃ (hH : (blockH A B K P γ 1).PosDef) (hS : S.PosDef),
        IsProbabilityMeasure Pr ∧ iIndepFun w Pr ∧
        (∀ k : Fin 1, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) ∧
        let H := blockH A B K P γ 1
        let L := linearCoeff A B K P γ 1 x
        let c := constCoeff P x
        let SZ := sigmaBlockDiag 1 S
        let d : (Σ _ : Fin 1, Fin 1) → ℝ := (1 / 2 : ℝ) • (H⁻¹ *ᵥ L)
        let hΓ := posDef_gammaQuadMat A B K P γ 1 S hH hS
        let U : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ :=
          (hΓ.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
        let lam := hΓ.isHermitian.eigenvalues
        let etaProof : (Σ _ : Fin 1, Fin 1) → ℝ :=
          fun i ↦ -(Uᵀ *ᵥ (gammaQuadMat A B K P γ 1 S *ᵥ d)) i / lam i
        let eq197Proof : ((Σ _ : Fin 1, Fin 1) → ℝ) → ℝ := fun y ↦
          (∑ i, lam i * (y i + etaProof i) ^ 2) + x ⬝ᵥ (P *ᵥ x) -
            (∑ i, lam i * etaProof i ^ 2) +
            d ⬝ᵥ ((gammaQuadMat A B K P γ 1 S - H) *ᵥ d)
        (quadReturnForm A B K P γ 1 x (fun _ ↦ 1) ≠
          ((fun _ ↦ 1) + d) ⬝ᵥ (H *ᵥ ((fun _ ↦ 1) + d)) + (c - d ⬝ᵥ (H *ᵥ d))) ∧
        ((0 + d) ≠ CFC.sqrt SZ *ᵥ ((CFC.sqrt SZ)⁻¹ *ᵥ (0 : (Σ _ : Fin 1, Fin 1) → ℝ) + d)) ∧
        Pr.map (fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) ≠
          (Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦ gaussianReal 0 1).map eq197Proof := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := !![(8 / 7 : ℝ)]
  let S : Matrix (Fin 1) (Fin 1) ℝ := !![(4 : ℝ)]
  let γ : ℝ := 1 / 2
  let x : Fin 1 → ℝ := ![1]
  let Ω := Fin 1 → EuclideanSpace ℝ (Fin 1)
  let Pr : Measure Ω := Measure.pi fun _ ↦ multivariateGaussian 0 S
  let w : Fin 1 → Ω → Fin 1 → ℝ := fun k ω ↦ (ω k).ofLp
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := by
    have hP_eq : P = (8 / 7 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [P]
    rw [hP_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hS : S.PosDef := by
    have hS_eq : S = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [S]
    rw [hS_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hAK_eq : closedLoopMat A B K = !![(1 / 2 : ℝ)] := by
    rw [closedLoopMat_def]; ext i j; fin_cases i; fin_cases j; simp [A, B, K]
  have hAK_smul : closedLoopMat A B K = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hAK_eq]; ext i j; fin_cases i; fin_cases j; simp
  have hone : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
    (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).posSemidef.l2_opNorm_eq_maxEigenvalue.trans
      Matrix.IsHermitian.maxEigenvalue_one
  have hAK_norm : ‖closedLoopMat A B K‖ < 1 := by
    rw [hAK_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hone, mul_one]
    norm_num
  have hsol : IsLyapunovSol A B K Q R γ P := by
    rw [isLyapunovSol_iff, closedLoopCost_def, hAK_eq]
    ext i j; fin_cases i; fin_cases j
    simp [P, Q, R, K, γ, Matrix.mul_apply]
    norm_num
  have hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ 1 := by
    have hbar : spectralBoundBar Q R K P γ = 1 / 2 := by
      rw [← l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar A B K Q R
        hQ.isHermitian.isSymm hR.isHermitian.isSymm hP hsol (by norm_num),
        scaledClosedLoopMat_def]
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
        (hP.isStrictlyPositive.isUnit_cfcSqrt P)
      have hcomm : CFC.sqrt P * closedLoopMat A B K * (CFC.sqrt P)⁻¹ = closedLoopMat A B K := by
        rw [hAK_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.mul_nonsing_inv _ hdet]
      rw [hcomm, hAK_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hone, mul_one]
    rw [assumptionPhi_iff]
    intro i; fin_cases i
    rw [hbar, phiTerm_def]
    simp only [zero_add, Nat.sub_self, Finset.Icc_self, Finset.sum_singleton,
      pow_one, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, add_zero]
    norm_num
  have hH : (blockH A B K P γ 1).PosDef :=
    blockH_posDef_of_isLyapunovSol A B K Q R 1 hQ hR.posSemidef hP hsol (by norm_num)
  obtain ⟨hPr, hindep, hlaw⟩ := fin1_pi_gaussian_indep_and_law S
  refine ⟨A, B, K, Q, R, P, S, γ, x, Ω, inferInstance, Pr, w,
    hQ, hR, ⟨by norm_num, by norm_num⟩, hAK_norm, hsol, hP, hphi, hH, hS, hPr, hindep, hlaw, ?_⟩
  dsimp only
  have hH_eq : blockH A B K P γ 1 = (4 / 7 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases u; fin_cases j; fin_cases v
    simp [blockH_apply, blockHBlock_diag, γ, P]; norm_num
  have hH_inv : (blockH A B K P γ 1)⁻¹ = (7 / 4 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hH_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hL_eq : linearCoeff A B K P γ 1 x = fun _ ↦ (2 / 7 : ℝ) := by
    ext ⟨i, u⟩; fin_cases i; fin_cases u
    simp only [linearCoeff_apply, zero_add, pow_one, hAK_eq]
    simp [P, x, γ, Matrix.mulVec, dotProduct]; norm_num
  have hc_eq : constCoeff P x = 8 / 7 := by
    simp [constCoeff_def, P, x, dotProduct, Matrix.mulVec]
  have hd_eq : ((1 / 2 : ℝ) • ((blockH A B K P γ 1)⁻¹ *ᵥ linearCoeff A B K P γ 1 x)) =
      fun _ ↦ (1 / 4 : ℝ) := by
    ext ⟨i, u⟩; fin_cases i; fin_cases u
    rw [hH_inv, hL_eq]; simp [Matrix.smul_mulVec, Matrix.one_mulVec]; norm_num
  have hsqrtS : CFC.sqrt S = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h2 : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    rw [CFC.sqrt_eq_iff S _ hS.posSemidef.nonneg h2.nonneg,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j; fin_cases i; fin_cases j; simp [S]; norm_num
  have hsqrtSZ : CFC.sqrt (sigmaBlockDiag 1 S) =
      (2 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    rw [cfcSqrt_sigmaBlockDiag 1 hS.posSemidef, hsqrtS]
    ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases u; fin_cases j; fin_cases v
    simp [sigmaBlockDiag_apply]
  have hsqrtSZ_inv : (CFC.sqrt (sigmaBlockDiag 1 S))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hsqrtSZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hΓ_eq : gammaQuadMat A B K P γ 1 S =
      (16 / 7 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    rw [gammaQuadMat_def, hsqrtSZ, hH_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [quadReturnForm_def, hd_eq, hH_eq, hL_eq, hc_eq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_sigma,
      Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  · rw [hd_eq, hsqrtSZ_inv, hsqrtSZ]
    intro heq
    have h0 := congrFun heq ⟨0, 0⟩
    simp [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  · intro hmeas_eq
    have h0_lt : 0 < (Pr.map fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω))
        (Set.Iio (54 / 49)) := by
      have hmeas_tr : Measurable (fun ω : Ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) := by
        refine (measurable_truncatedReturn A B K P γ 1 x).comp ?_
        rw [measurable_pi_iff]
        exact fun k ↦ (WithLp.measurable_ofLp 2 (Fin 1 → ℝ)).comp (measurable_pi_apply k)
      rw [Measure.map_apply hmeas_tr measurableSet_Iio]
      have hsub : {ω : Ω | w 0 ω 0 ∈ Set.Ioo (-3 / 4 : ℝ) (-1 / 4)} ⊆
          (fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) ⁻¹' Set.Iio (54 / 49) := by
        intro ω hω
        have htr_val :
            truncatedReturn A B K P γ 1 x (fun k ↦ w k ω) =
              1 + (4 / 7 : ℝ) * (w 0 ω 0 + 1 / 2) ^ 2 := by
          rw [truncatedReturn_eq_quadReturnForm A B K hP.isHermitian.isSymm γ 1 x,
            quadReturnForm_def, hH_eq, hL_eq, hc_eq]
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_sigma,
            Fin.sum_univ_one, stackVec_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have ha : -3 / 4 < w 0 ω 0 := hω.1
        have hb : w 0 ω 0 < -1 / 4 := hω.2
        have hsq : (w 0 ω 0 + 1 / 2) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith
        simp only [Set.mem_preimage, Set.mem_Iio, htr_val]
        nlinarith
      have hgauss_pos : 0 < Pr {ω : Ω | w 0 ω 0 ∈ Set.Ioo (-3 / 4 : ℝ) (-1 / 4)} := by
        have h0_law : HasLaw (fun ω : Ω ↦ w 0 ω 0) (gaussianReal 0 4) Pr := by
          have hm1 : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
              (multivariateGaussian 0 S) (gaussianReal ((0 : EuclideanSpace ℝ (Fin 1)) 0)
                (S 0 0).toNNReal) :=
            measurePreserving_eval_multivariateGaussian hS.posSemidef
          have hS00 : (S 0 0).toNNReal = 4 := by ext; simp [S]
          rw [PiLp.zero_apply, hS00] at hm1
          exact hm1.fun_comp_hasLaw (hlaw 0)
        rw [show {ω : Ω | w 0 ω 0 ∈ Set.Ioo (-3 / 4 : ℝ) (-1 / 4)} =
            (fun ω : Ω ↦ w 0 ω 0) ⁻¹' Set.Ioo (-3 / 4 : ℝ) (-1 / 4) from rfl,
          ← Measure.map_apply (by fun_prop) measurableSet_Ioo, h0_law.map_eq]
        exact gaussianReal_Ioo_pos (by norm_num) (by norm_num : (-3 / 4 : ℝ) < -1 / 4)
      exact hgauss_pos.trans_le (measure_mono hsub)
    let hΓ := posDef_gammaQuadMat A B K P γ 1 S hH hS
    let U : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ :=
      (hΓ.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
    let lam := hΓ.isHermitian.eigenvalues
    let d : (Σ _ : Fin 1, Fin 1) → ℝ :=
      (1 / 2 : ℝ) • ((blockH A B K P γ 1)⁻¹ *ᵥ linearCoeff A B K P γ 1 x)
    let etaProof : (Σ _ : Fin 1, Fin 1) → ℝ :=
      fun i ↦ -(Uᵀ *ᵥ (gammaQuadMat A B K P γ 1 S *ᵥ d)) i / lam i
    let eq197Proof : ((Σ _ : Fin 1, Fin 1) → ℝ) → ℝ := fun y ↦
      (∑ i, lam i * (y i + etaProof i) ^ 2) + x ⬝ᵥ (P *ᵥ x) -
        (∑ i, lam i * etaProof i ^ 2) +
        d ⬝ᵥ ((gammaQuadMat A B K P γ 1 S - blockH A B K P γ 1) *ᵥ d)
    change Pr.map (fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) =
      (Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦ gaussianReal 0 1).map eq197Proof at hmeas_eq
    have hlam_eq := eigval_of_smul_one hΓ.isHermitian hΓ_eq
    have hU_mul : U * Uᵀ = 1 := by
      have hmul := Unitary.mul_star_self_of_mem hΓ.isHermitian.eigenvectorUnitary.2
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hmul
    have hu_sq : U ⟨0, 0⟩ ⟨0, 0⟩ ^ 2 = 1 := by
      have h00 := congrFun (congrFun hU_mul ⟨0, 0⟩) ⟨0, 0⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Fintype.sum_sigma, Fin.sum_univ_one] at h00
      linarith [sq (U ⟨0, 0⟩ ⟨0, 0⟩)]
    have hrhs_zero :
        (Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦ gaussianReal 0 1).map eq197Proof
          (Set.Iio (54 / 49)) = 0 := by
      have hmeas_eq197 : Measurable eq197Proof := by dsimp [eq197Proof, etaProof]; fun_prop
      rw [Measure.map_apply hmeas_eq197 measurableSet_Iio]
      have hempty : ∀ y, ¬ (eq197Proof y < 54 / 49) := by
        intro y
        have hsum_nn : 0 ≤ ∑ i, lam i * (y i + etaProof i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΓ.eigenvalues_pos i).le (sq_nonneg _)
        have hcross : d ⬝ᵥ ((gammaQuadMat A B K P γ 1 S - blockH A B K P γ 1) *ᵥ d) =
            3 / 28 := by
          dsimp [d]
          rw [hd_eq, hΓ_eq, hH_eq, ← sub_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
          simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_one]
          norm_num
        have heta_term : (∑ i, lam i * etaProof i ^ 2) = 1 / 7 := by
          dsimp [etaProof, d, lam]
          rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one,
            hlam_eq ⟨0, 0⟩, hd_eq, hΓ_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
          have hU_mulVec : (Uᵀ *ᵥ ((16 / 7 : ℝ) • fun _ : Σ _ : Fin 1, Fin 1 ↦ (1 / 4 : ℝ)))
              ⟨0, 0⟩ = U ⟨0, 0⟩ ⟨0, 0⟩ * (4 / 7) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sigma,
              Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hU_mulVec]
          calc (16 / 7 : ℝ) * (-(U ⟨0, 0⟩ ⟨0, 0⟩ * (4 / 7)) / (16 / 7)) ^ 2
              = (1 / 7) * U ⟨0, 0⟩ ⟨0, 0⟩ ^ 2 := by ring
            _ = 1 / 7 := by rw [hu_sq, mul_one]
        have hconst : x ⬝ᵥ (P *ᵥ x) - (∑ i, lam i * etaProof i ^ 2) +
            d ⬝ᵥ ((gammaQuadMat A B K P γ 1 S - blockH A B K P γ 1) *ᵥ d) = 31 / 28 := by
          have hc_p : x ⬝ᵥ (P *ᵥ x) = 8 / 7 := by rw [← constCoeff_def]; exact hc_eq
          rw [hc_p, heta_term, hcross]; norm_num
        change ¬ ((∑ i, lam i * (y i + etaProof i) ^ 2) + x ⬝ᵥ (P *ᵥ x) -
          (∑ i, lam i * etaProof i ^ 2) +
          d ⬝ᵥ ((gammaQuadMat A B K P γ 1 S - blockH A B K P γ 1) *ᵥ d) < 54 / 49)
        linarith
      have hpre : eq197Proof ⁻¹' Set.Iio (54 / 49) = ∅ := by
        ext y
        simpa only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false] using
          hempty y
      rw [hpre, measure_empty]
    have hval := congrArg (fun μ : Measure ℝ ↦ μ (Set.Iio (54 / 49))) hmeas_eq
    rw [hrhs_zero] at hval
    exact h0_lt.ne' hval

end PropositionDensity

section CorollaryRubenPDF

/-- Existence of a valid Ruben expansion scale parameter $\beta > 0$ satisfying
$|1 - \beta / \lambda_i| < 1$ for all $i \in \iota$ whenever `[Nonempty ι]` and $\lambda_i > 0$. -/
theorem exists_rubenBeta_valid {ι : Type*} [Finite ι] [Nonempty ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    ∃ β : ℝ, 0 < β ∧ ∀ i, |ProbabilityTheory.rubenC β lam i| < 1 := by
  let _ := Fintype.ofFinite ι
  let β : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  have hβ_pos : 0 < β := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  refine ⟨β, hβ_pos, fun i ↦ ?_⟩
  have hle : β ≤ lam i := Finset.inf'_le lam (Finset.mem_univ i)
  have hpos : 0 < β / lam i := div_pos hβ_pos (hlam i)
  have hdiv_le : β / lam i ≤ 1 := (div_le_one (hlam i)).mpr hle
  rw [ProbabilityTheory.rubenC_def, abs_lt]
  constructor <;> linarith

/-- **Repaired Corollary 3.1 (shifted Ruben gamma-mixture law)**: for $N > 0$, `[Nonempty n]`,
symmetric $P$, $H_N \succ 0$, $\Sigma \succ 0$, i.i.d. $w_k \sim \mathcal{N}(0, \Sigma)$, and any
$\beta > 0$ with $|1 - \beta / \lambda_i| < 1$, the truncated random return $G_N^K(x)$ has law
`volume.withDensity (fun g ↦ rubenPDF β lam eta (g - c₀))`. -/
theorem hasLaw_truncatedReturn_rubenPDF
    {n p : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (γ : ℝ) {N : ℕ} (hN : 0 < N) (S : Matrix n n ℝ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr)
    {β : ℝ} (hβ : 0 < β)
    (hc : ∀ i, |ProbabilityTheory.rubenC β (densityEigenvalues A B K P γ N S hH hS) i| < 1) :
    HasLaw (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
      (volume.withDensity fun g ↦ ProbabilityTheory.rubenPDF β
        (densityEigenvalues A B K P γ N S hH hS)
        (gaussianQuadShift A B K P γ N S x hH hS)
        (g - gaussianQuadConstShift A B K P γ N S x hH hS))
      Pr := by
  have : Nonempty (Σ _ : Fin N, n) := ⟨⟨⟨0, hN⟩, Classical.arbitrary n⟩⟩
  have hrub := ProbabilityTheory.hasLaw_const_add_sum_mul_add_sq_gaussian
    (gaussianQuadShift A B K P γ N S x hH hS)
    (gaussianQuadConstShift A B K P γ N S x hH hS)
    hβ (densityEigenvalues_pos A B K P γ N S hH hS) hc
    (gaussianQuadCoord_iIndepFun hH hS hindep hlaw)
    (gaussianQuadCoord_hasLaw_gaussianReal hH hS hindep hlaw)
  refine hrub.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [truncatedReturn_eq_quadReturnForm A B K hP γ N x,
    quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq A B K P γ N S x hH hS]

/-- **Repaired Corollary 3.1 (`HasPDF`)**: under the hypotheses of Proposition 3.3 with $N > 0$
and `[Nonempty n]`, $G_N^K(x)$ admits a Lebesgue probability density function. -/
theorem hasPDF_truncatedReturn_rubenPDF
    {n p : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (γ : ℝ) {N : ℕ} (hN : 0 < N) (S : Matrix n n ℝ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) :
    HasPDF (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω)) Pr volume := by
  have : Nonempty (Σ _ : Fin N, n) := ⟨⟨⟨0, hN⟩, Classical.arbitrary n⟩⟩
  obtain ⟨β, hβ, hc⟩ := exists_rubenBeta_valid (densityEigenvalues_pos A B K P γ N S hH hS)
  have hlaw_rub := hasLaw_truncatedReturn_rubenPDF A B K hP γ hN S x hH hS hindep hlaw hβ hc
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    ((ProbabilityTheory.measurable_rubenPDF β _ _).comp
      (measurable_id.sub measurable_const)).aemeasurable
    hlaw_rub

/-- **Repaired Corollary 3.1 (`pdf` identification)**: for any $\beta > 0$ satisfying
$|1 - \beta / \lambda_i| < 1$, the Lebesgue density of $G_N^K(x)$ agrees almost everywhere with
`fun g ↦ rubenPDF β lam eta (g - c₀)`. -/
theorem pdf_eq_rubenPDF_truncatedReturn
    {n p : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (γ : ℝ) {N : ℕ} (hN : 0 < N) (S : Matrix n n ℝ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosDef) (hS : S.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {w : Fin N → Ω → n → ℝ}
    (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin N, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr)
    {β : ℝ} (hβ : 0 < β)
    (hc : ∀ i, |ProbabilityTheory.rubenC β (densityEigenvalues A B K P γ N S hH hS) i| < 1) :
    pdf (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω)) Pr volume =ᵐ[volume]
      fun g ↦ ProbabilityTheory.rubenPDF β
        (densityEigenvalues A B K P γ N S hH hS)
        (gaussianQuadShift A B K P γ N S x hH hS)
        (g - gaussianQuadConstShift A B K P γ N S x hH hS) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    ((ProbabilityTheory.measurable_rubenPDF β _ _).comp
      (measurable_id.sub measurable_const)).aemeasurable
    (hasLaw_truncatedReturn_rubenPDF A B K hP γ hN S x hH hS hindep hlaw hβ hc)

/-- Literal $b_k$ recurrence printed in `Sec/main-results.tex:262`:
$b_k = k \beta \sum_i \eta_i \lambda_i^{c_i} + \sum_i c_i^k$ ($k \ge 1$). -/
def paperLiteralRubenB {ι : Type*} [Fintype ι] (β : ℝ) (lam η : ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    (k + 1 : ℝ) * β * ∑ i, η i * lam i ^ ProbabilityTheory.rubenC β lam i +
      ∑ i, ProbabilityTheory.rubenC β lam i ^ (k + 1)

/-- Literal $a_k$ recurrence printed in `Sec/main-results.tex:259`:
$a_0$ as in Ruben (1962), and $a_k = (2k)^{k-1} \sum_{l=0}^{k-1} b_{k-l} a_l$ for $k \ge 1$. -/
def paperLiteralRubenA {ι : Type*} [Fintype ι] (β : ℝ) (lam η : ι → ℝ) : ℕ → ℝ
  | 0 => ProbabilityTheory.rubenA0 β lam η
  | k + 1 =>
    (2 * (k + 1 : ℝ)) ^ k *
      ∑ l : Fin (k + 1), paperLiteralRubenB β lam η (k + 1 - l.1) * paperLiteralRubenA β lam η l.1

/-- **Case 1 Erratum Disproof (`Sec/main-results.tex:262`)**: the paper's literal $b_k$ formula
differs from Ruben's true recurrence `ProbabilityTheory.rubenB` even on `Fin 1` with valid
positive parameters $\beta = 1/2, \lambda = ![1], \eta = ![1]$ at $k = 2$ ($5/4 \ne 3/4$). -/
theorem corollary31_bk_formula_disproof :
    ∃ (β : ℝ) (lam η : Fin 1 → ℝ) (k : ℕ),
      0 < β ∧ (∀ i, 0 < lam i) ∧ (∀ i, |ProbabilityTheory.rubenC β lam i| < 1) ∧
      paperLiteralRubenB β lam η k ≠ ProbabilityTheory.rubenB β lam η k := by
  let β : ℝ := 1 / 2
  let lam : Fin 1 → ℝ := ![1]
  let η : Fin 1 → ℝ := ![1]
  refine ⟨β, lam, η, 2, by norm_num, fun i ↦ by fin_cases i; norm_num [lam], fun i ↦ ?_, ?_⟩
  · fin_cases i
    rw [ProbabilityTheory.rubenC_def]
    norm_num [β, lam]
  · have hlit : paperLiteralRubenB β lam η 2 = 5 / 4 := by
      simp [paperLiteralRubenB, ProbabilityTheory.rubenC_def, β, lam, η]
      norm_num
    have htrue : ProbabilityTheory.rubenB β lam η 2 = 3 / 4 := by
      rw [ProbabilityTheory.rubenB_succ]
      simp_rw [ProbabilityTheory.rubenC_def]
      simp [β, lam, η]
      norm_num
    rw [hlit, htrue]
    norm_num

/-- **Case 1 Erratum Disproof (`Sec/main-results.tex:259`)**: the series formed from the paper's
literal $(2k)^{k-1}$ recurrence `paperLiteralRubenA` diverges at $g = 1$ even for central
`Fin 1` parameters $\lambda = ![1], \eta = ![0], \beta = 1/2$. -/
theorem corollary31_ak_divergent_disproof :
    ∃ (β : ℝ) (lam η : Fin 1 → ℝ) (g : ℝ),
      0 < β ∧ (∀ i, 0 < lam i) ∧ (∀ i, |ProbabilityTheory.rubenC β lam i| < 1) ∧ 0 < g ∧
      ¬ Summable fun k : ℕ ↦
        paperLiteralRubenA β lam η k *
          ProbabilityTheory.gammaPDFReal ((Fintype.card (Fin 1) : ℝ) / 2 + k) (1 / (2 * β)) g := by
  let β : ℝ := 1 / 2
  let lam : Fin 1 → ℝ := ![1]
  let η : Fin 1 → ℝ := ![0]
  let g : ℝ := 1
  refine ⟨β, lam, η, g, by norm_num, fun i ↦ by fin_cases i; norm_num [lam], fun i ↦ ?_,
    by norm_num, ?_⟩
  · fin_cases i
    rw [ProbabilityTheory.rubenC_def]
    norm_num [β, lam]
  have hb_eq (m : ℕ) : paperLiteralRubenB β lam η (m + 1) = (1 / 2 : ℝ) ^ (m + 1) := by
    have h : paperLiteralRubenB β lam η (m + 1) = (1 - (1 / 2 : ℝ) / 1) ^ (m + 1) := by
      simp [paperLiteralRubenB, ProbabilityTheory.rubenC_def, β, lam, η]
    rw [h]
    norm_num [inv_pow]
  have ha_pos : ∀ k : ℕ, 0 < paperLiteralRubenA β lam η k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        rw [paperLiteralRubenA]
        exact ProbabilityTheory.rubenA0_pos _ fun i ↦ by fin_cases i; norm_num [β, lam]
      | succ m =>
        rw [paperLiteralRubenA]
        refine mul_pos (pow_pos (by positivity) m)
          (Finset.sum_pos (fun l _ ↦ ?_) ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩)
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m + 1 - l.1 ≠ 0)
        rw [hd, hb_eq]
        exact mul_pos (by positivity) (ih l.1 l.2)
  have ha_step (m : ℕ) (hm : 1 ≤ m) :
      ((1 / 2 : ℝ) + m) * paperLiteralRubenA β lam η m ≤ paperLiteralRubenA β lam η (m + 1) := by
    rw [paperLiteralRubenA]
    have hterm_le :
        paperLiteralRubenB β lam η 1 * paperLiteralRubenA β lam η m ≤
          ∑ l : Fin (m + 1),
            paperLiteralRubenB β lam η (m + 1 - l.1) * paperLiteralRubenA β lam η l.1 := by
      rw [Fin.sum_univ_castSucc]
      have hnonneg :
          0 ≤ ∑ l : Fin m,
            paperLiteralRubenB β lam η (m + 1 - l.castSucc.1) *
              paperLiteralRubenA β lam η l.castSucc.1 := by
        refine Finset.sum_nonneg fun l _ ↦ ?_
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by
          have := l.2
          simp only [Fin.val_castSucc]
          omega : m + 1 - l.castSucc.1 ≠ 0)
        rw [hd, hb_eq]
        exact mul_nonneg (by positivity) (ha_pos l.castSucc.1).le
      simp only [Fin.val_last, Nat.add_sub_self_left]
      linarith
    have hb1 : paperLiteralRubenB β lam η 1 = 1 / 2 := by simpa using hb_eq 0
    have hpow_ge : 2 * ((m : ℝ) + 1) ≤ (2 * (m + 1 : ℝ)) ^ m := by
      have hbase : (1 : ℝ) ≤ 2 * (m + 1 : ℝ) := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      simpa using le_self_pow₀ hbase (by omega : m ≠ 0)
    have hcoeff : (1 / 2 : ℝ) + m ≤ (2 * (m + 1 : ℝ)) ^ m * (1 / 2 : ℝ) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hmul : ((1 / 2 : ℝ) + m) * paperLiteralRubenA β lam η m ≤
        ((2 * (m + 1 : ℝ)) ^ m * (1 / 2 : ℝ)) * paperLiteralRubenA β lam η m :=
      mul_le_mul_of_nonneg_right hcoeff (ha_pos m).le
    have hmul2 :
        (2 * (m + 1 : ℝ)) ^ m * (paperLiteralRubenB β lam η 1 * paperLiteralRubenA β lam η m) ≤
          (2 * (m + 1 : ℝ)) ^ m * ∑ l : Fin (m + 1),
            paperLiteralRubenB β lam η (m + 1 - l.1) * paperLiteralRubenA β lam η l.1 :=
      mul_le_mul_of_nonneg_left hterm_le (pow_nonneg (by positivity) m)
    rw [hb1] at hmul2
    linarith
  let T : ℕ → ℝ := fun k ↦
    paperLiteralRubenA β lam η k *
      ProbabilityTheory.gammaPDFReal ((Fintype.card (Fin 1) : ℝ) / 2 + k) (1 / (2 * β)) g
  have hT_eq (k : ℕ) :
      T k = paperLiteralRubenA β lam η k * (Real.exp (-1) / Real.Gamma (1 / 2 + k)) := by
    dsimp [T]
    have hr : 1 / (2 * β) = 1 := by dsimp [β]; norm_num
    have hcard : (Fintype.card (Fin 1) : ℝ) / 2 = 1 / 2 := by simp
    rw [hr, hcard, ProbabilityTheory.gammaPDFReal, ite_eq_left (by norm_num : (0 : ℝ) ≤ g)]
    dsimp [g]
    simp only [Real.one_rpow, mul_one]
    ring
  have hT_pos (k : ℕ) : 0 < T k := by
    rw [hT_eq]
    have hk : (0 : ℝ) < 1 / 2 + k := by positivity
    exact mul_pos (ha_pos k) (div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos hk))
  have hT_mono : ∀ m : ℕ, 1 ≤ m → T m ≤ T (m + 1) := by
    intro m hm
    rw [hT_eq m, hT_eq (m + 1)]
    have hm_pos : (0 : ℝ) < 1 / 2 + m := by positivity
    have hGam : Real.Gamma (1 / 2 + ((m + 1 : ℕ) : ℝ)) =
        (1 / 2 + m) * Real.Gamma (1 / 2 + m) := by
      rw [show (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (1 / 2 + m) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hm_pos.ne'
    have hGam_pos : 0 < Real.Gamma (1 / 2 + m) := Real.Gamma_pos_of_pos hm_pos
    rw [hGam]
    calc paperLiteralRubenA β lam η m * (Real.exp (-1) / Real.Gamma (1 / 2 + m))
        = ((1 / 2 + m) * paperLiteralRubenA β lam η m) *
            (Real.exp (-1) / ((1 / 2 + m) * Real.Gamma (1 / 2 + m))) := by
          field_simp [hm_pos.ne', hGam_pos.ne']
      _ ≤ paperLiteralRubenA β lam η (m + 1) *
            (Real.exp (-1) / ((1 / 2 + m) * Real.Gamma (1 / 2 + m))) :=
          mul_le_mul_of_nonneg_right (ha_step m hm) (by positivity)
  have hT_ge (k : ℕ) (hk : 1 ≤ k) : T 1 ≤ T k := by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk with heq | hgt
      · cases heq; exact le_rfl
      · exact (ih (by omega)).trans (hT_mono m (by omega))
  intro hsum
  have hlim := hsum.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (hT_pos 1)))
  have hlt := hK (max K 1) (le_max_left K 1)
  have hge := hT_ge (max K 1) (le_max_right K 1)
  exact hlt.not_ge hge

/-- **Case 1 Erratum Disproof (`Sec/main-results.tex:246`, unshifted density)**: on the
1-dimensional LQR instance $A = B = K = 0, Q = R = P = \Sigma = 1, \gamma = 1/2, x = 1, N = 1$
with $\beta = 1/4$, the true constant shift is $c_0 = 1 > 0$ so $G_1^K(x) \ge 1$ everywhere,
giving `Pr.map (truncatedReturn ...) (Set.Ioo 0 1) = 0`, whereas the paper's unshifted
`volume.withDensity (rubenPDF (1/4) lam eta)` assigns strictly positive measure to
`Set.Ioo 0 1`. -/
theorem corollary31_unshifted_density_disproof :
    ∃ (A B K Q R P S : Matrix (Fin 1) (Fin 1) ℝ) (γ : ℝ) (x : Fin 1 → ℝ) (β : ℝ)
      (Ω : Type) (_mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (w : Fin 1 → Ω → Fin 1 → ℝ),
      Q.PosDef ∧ R.PosDef ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ‖closedLoopMat A B K‖ < 1 ∧ IsLyapunovSol A B K Q R γ P ∧ P.PosDef ∧
      AssumptionPhi (spectralBoundBar Q R K P γ) γ 1 ∧
      ∃ (hH : (blockH A B K P γ 1).PosDef) (hS : S.PosDef),
        0 < β ∧ (∀ i, |ProbabilityTheory.rubenC β (densityEigenvalues A B K P γ 1 S hH hS) i| < 1) ∧
        0 < gaussianQuadConstShift A B K P γ 1 S x hH hS ∧
        IsProbabilityMeasure Pr ∧ iIndepFun w Pr ∧
        (∀ k : Fin 1, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω)) (multivariateGaussian 0 S) Pr) ∧
        Pr.map (fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) (Set.Ioo 0 1) = 0 ∧
        0 < (volume.withDensity (ProbabilityTheory.rubenPDF β
          (densityEigenvalues A B K P γ 1 S hH hS)
          (gaussianQuadShift A B K P γ 1 S x hH hS))) (Set.Ioo 0 1) ∧
        Pr.map (fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) ≠
          volume.withDensity (ProbabilityTheory.rubenPDF β
            (densityEigenvalues A B K P γ 1 S hH hS)
            (gaussianQuadShift A B K P γ 1 S x hH hS)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let γ : ℝ := 1 / 2
  let x : Fin 1 → ℝ := ![1]
  let β : ℝ := 1 / 4
  let Ω := Fin 1 → EuclideanSpace ℝ (Fin 1)
  let Pr : Measure Ω := Measure.pi fun _ ↦ multivariateGaussian 0 S
  let w : Fin 1 → Ω → Fin 1 → ℝ := fun k ω ↦ (ω k).ofLp
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := Matrix.PosDef.one
  have hS : S.PosDef := Matrix.PosDef.one
  have hAK_eq : closedLoopMat A B K = 0 := by
    rw [closedLoopMat_def]; ext i j; simp [A, B, K]
  have hAK_norm : ‖closedLoopMat A B K‖ < 1 := by rw [hAK_eq, norm_zero]; exact zero_lt_one
  have hsol : IsLyapunovSol A B K Q R γ P := by
    rw [isLyapunovSol_iff, closedLoopCost_def, hAK_eq]
    simp [K, P, Q]
  have hphi : AssumptionPhi (spectralBoundBar Q R K P γ) γ 1 := by
    have hAhat_zero : scaledClosedLoopMat A B K P = 0 := by
      rw [scaledClosedLoopMat_def, hAK_eq, Matrix.mul_zero, Matrix.zero_mul]
    have hbar : spectralBoundBar Q R K P γ = 0 := by
      rw [← l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar A B K Q R
        hQ.isHermitian.isSymm hR.isHermitian.isSymm hP hsol (by norm_num),
        hAhat_zero, norm_zero]
    rw [assumptionPhi_iff]
    intro i; fin_cases i
    rw [hbar, phiTerm_def]
    simp only [zero_add, Nat.sub_self, Finset.Icc_self,
      Finset.sum_singleton, pow_one, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
      Finset.sum_empty, add_zero]
    exact zero_lt_one
  have hH : (blockH A B K P γ 1).PosDef :=
    blockH_posDef_of_isLyapunovSol A B K Q R 1 hQ hR.posSemidef hP hsol (by norm_num)
  have hH_eq : blockH A B K P γ 1 = (1 / 2 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases u; fin_cases j; fin_cases v
    simp [blockH_apply, blockHBlock_diag, γ, P]
  have hSZ_eq : sigmaBlockDiag 1 S = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases u; fin_cases j; fin_cases v
    simp [sigmaBlockDiag_apply, S]
  have hΓ_eq : gammaQuadMat A B K P γ 1 S =
      (1 / 2 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ) := by
    rw [gammaQuadMat_def, hSZ_eq, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, hH_eq]
  have hlam_eq (i : Σ _ : Fin 1, Fin 1) : densityEigenvalues A B K P γ 1 S hH hS i = 1 / 2 := by
    rw [densityEigenvalues_def]
    exact eigval_of_smul_one _ hΓ_eq i
  have hc : ∀ i, |ProbabilityTheory.rubenC β (densityEigenvalues A B K P γ 1 S hH hS) i| < 1 := by
    intro i
    rw [ProbabilityTheory.rubenC_def, hlam_eq i]
    dsimp [β]
    norm_num
  have hL_eq : linearCoeff A B K P γ 1 x = 0 := by
    ext ⟨i, u⟩; simp [linearCoeff_apply, hAK_eq]
  have heta_eq : gaussianQuadShift A B K P γ 1 S x hH hS = 0 := by
    ext i
    rw [gaussianQuadShift_def, hL_eq, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp
  have hc₀_eq : gaussianQuadConstShift A B K P γ 1 S x hH hS = 1 := by
    rw [gaussianQuadConstShift_def, heta_eq, constCoeff_def]
    simp [P, x, dotProduct, Matrix.mulVec]
  obtain ⟨hPr, hindep, hlaw⟩ := fin1_pi_gaussian_indep_and_law S
  have htr_meas_zero :
      Pr.map (fun ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) (Set.Ioo 0 1) = 0 := by
    have hmeas_tr : Measurable (fun ω : Ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) := by
      refine (measurable_truncatedReturn A B K P γ 1 x).comp ?_
      rw [measurable_pi_iff]
      intro k
      exact (WithLp.measurable_ofLp 2 (Fin 1 → ℝ)).comp (measurable_pi_apply k)
    rw [Measure.map_apply hmeas_tr measurableSet_Ioo]
    have hempty : (fun ω : Ω ↦ truncatedReturn A B K P γ 1 x (fun k ↦ w k ω)) ⁻¹'
        Set.Ioo 0 1 = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro _
      rw [truncatedReturn_eq_quadReturnForm A B K hP.isHermitian.isSymm γ 1 x,
        quadReturnForm_def, hH_eq, hL_eq, zero_dotProduct, mul_zero, add_zero, constCoeff_def]
      have hxx : x ⬝ᵥ (P *ᵥ x) = 1 := by simp [P, x, dotProduct, Matrix.mulVec]
      have hquad_nn : 0 ≤ stackVec (fun k ↦ w k ω) ⬝ᵥ
          (((1 / 2 : ℝ) • (1 : Matrix (Σ _ : Fin 1, Fin 1) _ ℝ)) *ᵥ
            stackVec (fun k ↦ w k ω)) := by
        simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_sigma]
        nlinarith [sq_nonneg (w 0 ω 0)]
      linarith
    rw [hempty, measure_empty]
  have hrub_pos : 0 < (volume.withDensity (ProbabilityTheory.rubenPDF β
      (densityEigenvalues A B K P γ 1 S hH hS)
      (gaussianQuadShift A B K P γ 1 S x hH hS))) (Set.Ioo 0 1) := by
    have hpi_eq := ProbabilityTheory.map_sum_mul_add_sq_pi_gaussianReal
      (gaussianQuadShift A B K P γ 1 S x hH hS) (by norm_num : (0 : ℝ) < β)
      (densityEigenvalues_pos A B K P γ 1 S hH hS) hc
    rw [← hpi_eq]
    have hmeas_sum : Measurable (fun y : (Σ _ : Fin 1, Fin 1) → ℝ ↦
        ∑ i, densityEigenvalues A B K P γ 1 S hH hS i *
          (y i + gaussianQuadShift A B K P γ 1 S x hH hS i) ^ 2) := by
      fun_prop
    rw [Measure.map_apply hmeas_sum measurableSet_Ioo]
    have hsub : {y : (Σ _ : Fin 1, Fin 1) → ℝ | y ⟨0, 0⟩ ∈ Set.Ioo (1 / 2 : ℝ) 1} ⊆
        (fun y : (Σ _ : Fin 1, Fin 1) → ℝ ↦
          ∑ i, densityEigenvalues A B K P γ 1 S hH hS i *
            (y i + gaussianQuadShift A B K P γ 1 S x hH hS i) ^ 2) ⁻¹' Set.Ioo 0 1 := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_Ioo, Fintype.sum_sigma, Fin.sum_univ_one,
        hlam_eq ⟨0, 0⟩, heta_eq, Pi.zero_apply, add_zero]
      have h1 : 1 / 2 < y ⟨0, 0⟩ := hy.1
      have h2 : y ⟨0, 0⟩ < 1 := hy.2
      constructor <;> nlinarith
    have hpi_pos : 0 < (Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦ gaussianReal 0 1)
        {y : (Σ _ : Fin 1, Fin 1) → ℝ | y ⟨0, 0⟩ ∈ Set.Ioo (1 / 2 : ℝ) 1} := by
      have hmp := measurePreserving_eval
        (fun _ : Σ _ : Fin 1, Fin 1 ↦ gaussianReal 0 1) ⟨0, 0⟩
      rw [show {y : (Σ _ : Fin 1, Fin 1) → ℝ | y ⟨0, 0⟩ ∈ Set.Ioo (1 / 2 : ℝ) 1} =
          Function.eval ⟨0, 0⟩ ⁻¹' Set.Ioo (1 / 2 : ℝ) 1 from rfl,
        ← Measure.map_apply (measurable_pi_apply (⟨0, 0⟩ : Σ _ : Fin 1, Fin 1)) measurableSet_Ioo,
        hmp.map_eq]
      exact gaussianReal_Ioo_pos (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    exact hpi_pos.trans_le (measure_mono hsub)
  refine ⟨A, B, K, Q, R, P, S, γ, x, β, Ω, inferInstance, Pr, w,
    hQ, hR, ⟨by norm_num, by norm_num⟩, hAK_norm, hsol, hP, hphi, hH, hS,
    by norm_num, hc, hc₀_eq ▸ zero_lt_one, hPr, hindep, hlaw, htr_meas_zero, hrub_pos, ?_⟩
  intro heq
  rw [heq] at htr_meas_zero
  exact hrub_pos.ne' htr_meas_zero

end CorollaryRubenPDF

section Example2

/-- Disturbance covariance matrix $\Sigma$ of Example 3.2 (`Sec/main-results.tex:273-277`). -/
def exam2Sigma : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1 / 2, 3 / 10;
     1 / 2, 2, 2 / 5;
     3 / 10, 2 / 5, 2]

/-- Definitional formula for `exam2Sigma`. -/
theorem exam2Sigma_def :
    exam2Sigma = !![1, 1 / 2, 3 / 10;
                    1 / 2, 2, 2 / 5;
                    3 / 10, 2 / 5, 2] := by
  unfold exam2Sigma; rfl

/-- Initial state $x = [3, 3, 3]^\top$ of Example 3.2 (`Sec/main-results.tex:279`). -/
def exam2X : Fin 3 → ℝ := ![3, 3, 3]

/-- Definitional formula for `exam2X`. -/
theorem exam2X_def : exam2X = ![3, 3, 3] := by
  unfold exam2X; rfl

/-- Positive definiteness of the Example 3.2 disturbance covariance matrix `exam2Sigma`. -/
theorem exam2Sigma_posDef : exam2Sigma.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · refine Matrix.isHermitian_iff_isSymm.mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [exam2Sigma_def]
  · have hquad : v ⬝ᵥ (exam2Sigma *ᵥ v) =
        (v 0 + 1 / 2 * v 1 + 3 / 10 * v 2) ^ 2 +
          7 / 4 * (v 1 + 1 / 7 * v 2) ^ 2 +
          328 / 175 * v 2 ^ 2 := by
      simp [dotProduct, mulVec, exam2Sigma_def, Fin.sum_univ_three]
      ring
    rw [star_trivial, hquad]
    by_cases hv2 : v 2 ≠ 0
    · have h1 : 0 ≤ (v 0 + 1 / 2 * v 1 + 3 / 10 * v 2) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 7 / 4 * (v 1 + 1 / 7 * v 2) ^ 2 := by positivity
      have h3 : 0 < 328 / 175 * v 2 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hv2)
      linarith
    · push Not at hv2
      by_cases hv1 : v 1 ≠ 0
      · have h1 : 0 ≤ (v 0 + 1 / 2 * v 1 + 3 / 10 * v 2) ^ 2 := sq_nonneg _
        have h2 : 0 < 7 / 4 * (v 1 + 1 / 7 * v 2) ^ 2 := by
          rw [hv2, mul_zero, add_zero]
          exact mul_pos (by norm_num) (sq_pos_of_ne_zero hv1)
        have h3 : 0 ≤ 328 / 175 * v 2 ^ 2 := by positivity
        linarith
      · push Not at hv1
        have hv0 : v 0 ≠ 0 := by
          intro hv0
          apply hv
          ext i; fin_cases i <;> assumption
        rw [hv1, hv2]
        have hpos : 0 < (v 0 + 1 / 2 * 0 + 3 / 10 * 0) ^ 2 := by
          simpa only [mul_zero, add_zero] using sq_pos_of_ne_zero hv0
        linarith

/-- Positive definiteness of $H_{20}$ for Example 3.2 (inherited from Example 3.1). -/
theorem exam2_blockH_posDef :
    (blockH exam1A exam1B exam1K exam1P exam1Gamma 20).PosDef :=
  (exam1_spectralBoundBar_lt_and_assumptionPhi 20).2.2

/-- Existence of a valid Ruben expansion scale parameter $\beta > 0$ for Example 3.2. -/
theorem exam2_exists_rubenBeta_valid :
    ∃ β : ℝ, 0 < β ∧
      ∀ i, |ProbabilityTheory.rubenC β (densityEigenvalues exam1A exam1B exam1K exam1P
        exam1Gamma 20 exam2Sigma exam2_blockH_posDef exam2Sigma_posDef) i| < 1 :=
  exists_rubenBeta_valid (densityEigenvalues_pos exam1A exam1B exam1K exam1P
    exam1Gamma 20 exam2Sigma exam2_blockH_posDef exam2Sigma_posDef)

/-- For Example 3.2 (`N = 20`, `x = exam2X`, i.i.d. `w_k ~ N(0, exam2Sigma)`), the truncated
random return $G_{20}^K(x)$ admits a Lebesgue probability density function (`HasPDF`).
(Note: `Sec/gaussianpdf.pdf` is omitted from the arXiv tarball and depicts an empirical plot.) -/
theorem exam2_truncatedReturn_hasPDF {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {w : Fin 20 → Ω → Fin 3 → ℝ} (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin 20, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω))
      (multivariateGaussian 0 exam2Sigma) Pr) :
    HasPDF (fun ω ↦ truncatedReturn exam1A exam1B exam1K exam1P exam1Gamma 20 exam2X
      (fun k ↦ w k ω)) Pr volume :=
  hasPDF_truncatedReturn_rubenPDF exam1A exam1B exam1K exam1P_posDef.isHermitian.isSymm
    exam1Gamma (by norm_num) exam2Sigma exam2X exam2_blockH_posDef exam2Sigma_posDef
    hindep hlaw

/-- For Example 3.2 and any valid $\beta > 0$ with $|1 - \beta / \lambda_i| < 1$, the Lebesgue
PDF of $G_{20}^K(x)$ agrees almost everywhere with the shifted Ruben gamma-mixture density
`fun g ↦ rubenPDF β lam eta (g - c₀)`. -/
theorem exam2_pdf_eq_rubenPDF {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {w : Fin 20 → Ω → Fin 3 → ℝ} (hindep : iIndepFun w Pr)
    (hlaw : ∀ k : Fin 20, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω))
      (multivariateGaussian 0 exam2Sigma) Pr)
    {β : ℝ} (hβ : 0 < β)
    (hc : ∀ i, |ProbabilityTheory.rubenC β (densityEigenvalues exam1A exam1B exam1K exam1P
      exam1Gamma 20 exam2Sigma exam2_blockH_posDef exam2Sigma_posDef) i| < 1) :
    pdf (fun ω ↦ truncatedReturn exam1A exam1B exam1K exam1P exam1Gamma 20 exam2X
      (fun k ↦ w k ω)) Pr volume =ᵐ[volume]
      fun g ↦ ProbabilityTheory.rubenPDF β
        (densityEigenvalues exam1A exam1B exam1K exam1P exam1Gamma 20 exam2Sigma
          exam2_blockH_posDef exam2Sigma_posDef)
        (gaussianQuadShift exam1A exam1B exam1K exam1P exam1Gamma 20 exam2Sigma exam2X
          exam2_blockH_posDef exam2Sigma_posDef)
        (g - gaussianQuadConstShift exam1A exam1B exam1K exam1P exam1Gamma 20 exam2Sigma
          exam2X exam2_blockH_posDef exam2Sigma_posDef) :=
  pdf_eq_rubenPDF_truncatedReturn exam1A exam1B exam1K exam1P_posDef.isHermitian.isSymm
    exam1Gamma (by norm_num) exam2Sigma exam2X exam2_blockH_posDef exam2Sigma_posDef
    hindep hlaw hβ hc

end Example2

end Papers.arxiv_2510_23332
