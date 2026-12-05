module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "USF Spectral
   Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding",
   arXiv:2505.03098 (v1), https://arxiv.org/abs/2505.03098. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2505_03098.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# USF Gaussian Log-Likelihood, Fisher Information Matrix, and Cofactor Asymptotics

This module formalizes the first part of Proof Box 4 of `arXiv:2505.03098v1`:

1. **Gaussian Log-Likelihood, Score Operator, and Fisher Information Matrix (`\eqref{eq:IM}`)**:
   - Differenced Gaussian log-likelihood `\log \EuScript{L}(\underline{\theta})`
     (`diffGaussianLogLikelihood`),
   - Exact partial derivatives `\partial_{\underline{\theta}} \log \EuScript{L}(\underline{\theta})
     = \frac{1}{2\sigma^2} \mathbf{Z}^\top \mathbf{v}` (`hasDerivAt_diffGaussianLogLikelihood_a₁`,
     `hasDerivAt_diffGaussianLogLikelihood_ω₁`, `hasDerivAt_diffGaussianLogLikelihood_φ₁`),
   - Fisher Information Matrix `\mathbf{I}(\underline{\theta}) = \frac{1}{2\sigma^2} \mathbf{R}(N)`
     (`usfFisherMatrix`), constructed directly from the whitened IID Gaussian score operator
     `usfScoreOp` on `ProbabilityTheory.multivariateGaussian (usfWhitenedMean ...) 1`
     (`fisherMatrix_usfScoreOp`), together with the model-level multivariate Loewner Cramér-Rao
     inequality (`usf_cramerRao_loewner_bound_of_model`).
2. **Adjugate, Determinant, and Eventual Positive-Definiteness Asymptotics (`\eqref{eq:Bound}`)**:
   - Diagonal cofactor asymptotics
     `[\mathrm{adj}(\mathbf{R})]_{1,1} = \gamma^{-2} a_1^4 T^2 N^4 / 12 + o(N^4)`,
     `[\mathrm{adj}(\mathbf{R})]_{2,2} = \gamma^{-2} a_1^2 N^2 + o(N^2)`,
     `[\mathrm{adj}(\mathbf{R})]_{3,3} = \gamma^{-2} a_1^2 T^2 N^4 / 3 + o(N^4)`,
   - Determinant asymptotic `\det(\mathbf{R}) = \gamma^{-3} a_1^4 T^2 N^5 / 12 + o(N^5)`,
   - Eventual positive definiteness of `\mathbf{R}(N)` and `\mathbf{I}(\underline{\theta})`,
     and invariance of the normalized cofactor/determinant limits under shifting `N` to `N - 1`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03098

open scoped BigOperators Matrix
open Filter Asymptotics MeasureTheory

/-! ## Section 1: Log-Likelihood, Score Operator, Fisher Information Matrix, and Loewner CRB -/

/-- The differenced Gaussian log-likelihood function (lines 590–591 of `arXiv:2505.03098v1`):
`\log \EuScript{L}(\underline{\theta}) = -N \log(2\sqrt{\pi}\sigma) - \frac{1}{4\sigma^2}
\sum_{n=1}^N (\overline{y}_w[n] - \overline{g}[n])^2`. -/
noncomputable def diffGaussianLogLikelihood (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) (yw_bar : ℕ → ℝ) : ℝ :=
  -(N : ℝ) * Real.log (2 * Real.sqrt Real.pi * σ) -
    (1 / (4 * σ ^ 2)) * ∑ n ∈ Finset.Icc 1 N, (yw_bar n - diffSinusoid a₁ ω₁ φ₁ T n) ^ 2

private lemma hasDerivAt_diffGaussianLogLikelihood_of_term
    {g : ℝ → ℕ → ℝ} {dg : ℕ → ℝ} {x₀ σ : ℝ} {N : ℕ} {yw_bar : ℕ → ℝ}
    (hg : ∀ n : ℕ, HasDerivAt (fun x ↦ g x n) (dg n) x₀) :
    HasDerivAt
      (fun x ↦ -(N : ℝ) * Real.log (2 * Real.sqrt Real.pi * σ) -
        (1 / (4 * σ ^ 2)) * ∑ n ∈ Finset.Icc 1 N, (yw_bar n - g x n) ^ 2)
      ((1 / (2 * σ ^ 2)) * ∑ n ∈ Finset.Icc 1 N, dg n * (yw_bar n - g x₀ n)) x₀ := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt (fun x ↦ (yw_bar n - g x n) ^ 2)
        (-2 * (dg n * (yw_bar n - g x₀ n))) x₀ := by
    intro n _
    have hd := (hg n).const_sub (yw_bar n)
    have hsq := hd.pow 2
    convert hsq using 1
    ring
  have hsum : HasDerivAt
      (fun x ↦ ∑ n ∈ Finset.Icc 1 N, (yw_bar n - g x n) ^ 2)
      (∑ n ∈ Finset.Icc 1 N, (-2 * (dg n * (yw_bar n - g x₀ n)))) x₀ := by
    simpa [Finset.sum_fn] using HasDerivAt.sum hterm
  have hfull := (hsum.const_mul (1 / (4 * σ ^ 2))).const_sub
    (-(N : ℝ) * Real.log (2 * Real.sqrt Real.pi * σ))
  convert hfull using 1
  rw [← Finset.mul_sum]
  ring

/-- Score derivative with respect to amplitude `a₁` (lines 594–595 of `arXiv:2505.03098v1`):
`\partial_{a_1} \log \EuScript{L}(\underline{\theta}) = \frac{1}{2\sigma^2} \sum_{n=1}^N
[\mathbf{z}_1]_n (\overline{y}_w[n] - \overline{g}[n])`. -/
theorem hasDerivAt_diffGaussianLogLikelihood_a₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) (yw_bar : ℕ → ℝ) :
    HasDerivAt (fun a ↦ diffGaussianLogLikelihood a ω₁ φ₁ T σ N yw_bar)
      ((1 / (2 * σ ^ 2)) *
        ∑ n ∈ Finset.Icc 1 N, jacobianCol1 ω₁ φ₁ T n * (yw_bar n - diffSinusoid a₁ ω₁ φ₁ T n))
      a₁ :=
  hasDerivAt_diffGaussianLogLikelihood_of_term (hasDerivAt_diffSinusoid_a₁ a₁ ω₁ φ₁ T)

/-- Score derivative with respect to frequency `ω₁` (lines 594–595 of `arXiv:2505.03098v1`):
`\partial_{\omega_1} \log \EuScript{L}(\underline{\theta}) = \frac{1}{2\sigma^2} \sum_{n=1}^N
[\mathbf{z}_2]_n (\overline{y}_w[n] - \overline{g}[n])`. -/
theorem hasDerivAt_diffGaussianLogLikelihood_ω₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) (yw_bar : ℕ → ℝ) :
    HasDerivAt (fun ω ↦ diffGaussianLogLikelihood a₁ ω φ₁ T σ N yw_bar)
      ((1 / (2 * σ ^ 2)) *
        ∑ n ∈ Finset.Icc 1 N, jacobianCol2 a₁ ω₁ φ₁ T n * (yw_bar n - diffSinusoid a₁ ω₁ φ₁ T n))
      ω₁ :=
  hasDerivAt_diffGaussianLogLikelihood_of_term (hasDerivAt_diffSinusoid_ω₁ a₁ ω₁ φ₁ T)

/-- Score derivative with respect to phase `φ₁` (lines 594–595 of `arXiv:2505.03098v1`):
`\partial_{\varphi_1} \log \EuScript{L}(\underline{\theta}) = \frac{1}{2\sigma^2} \sum_{n=1}^N
[\mathbf{z}_3]_n (\overline{y}_w[n] - \overline{g}[n])`. -/
theorem hasDerivAt_diffGaussianLogLikelihood_φ₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) (yw_bar : ℕ → ℝ) :
    HasDerivAt (fun φ ↦ diffGaussianLogLikelihood a₁ ω₁ φ T σ N yw_bar)
      ((1 / (2 * σ ^ 2)) *
        ∑ n ∈ Finset.Icc 1 N, jacobianCol3 a₁ ω₁ φ₁ T n * (yw_bar n - diffSinusoid a₁ ω₁ φ₁ T n))
      φ₁ :=
  hasDerivAt_diffGaussianLogLikelihood_of_term (hasDerivAt_diffSinusoid_φ₁ a₁ ω₁ φ₁ T)

/-- The `3 × 3` USF Fisher Information Matrix
`\mathbf{I}(\underline{\theta}) = \frac{1}{2\sigma^2} \mathbf{R}(N)`
from Equations `\eqref{eq:IM}` and lines 599–625 of `arXiv:2505.03098v1`. -/
noncomputable def usfFisherMatrix (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (2 * σ ^ 2)) • gramMatrixR a₁ ω₁ φ₁ T N

/-- Definitional formula `\mathbf{I}(\underline{\theta}) = \frac{1}{2\sigma^2} \mathbf{R}(N)`
for `usfFisherMatrix`. -/
theorem usfFisherMatrix_def (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    usfFisherMatrix a₁ ω₁ φ₁ T σ N = (1 / (2 * σ ^ 2)) • gramMatrixR a₁ ω₁ φ₁ T N :=
  rfl

/-- The USF Fisher Information Matrix `\mathbf{I}(\underline{\theta})` is symmetric. -/
theorem usfFisherMatrix_isSymm (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    (usfFisherMatrix a₁ ω₁ φ₁ T σ N).IsSymm :=
  (gramMatrixR_isSymm a₁ ω₁ φ₁ T N).smul (1 / (2 * σ ^ 2))

/-- The USF Fisher Information Matrix `\mathbf{I}(\underline{\theta})` is positive semidefinite. -/
theorem usfFisherMatrix_posSemidef (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    (usfFisherMatrix a₁ ω₁ φ₁ T σ N).PosSemidef :=
  (gramMatrixR_posSemidef a₁ ω₁ φ₁ T N).smul (by positivity)

/-- The USF Fisher Information Matrix `\mathbf{I}(\underline{\theta})` is positive definite
whenever `\sigma \ne 0` and `\det(\mathbf{R}(N)) \ne 0`. -/
theorem usfFisherMatrix_posDef_of_det_ne_zero (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ)
    (hσ : σ ≠ 0) (hdet : (gramMatrixR a₁ ω₁ φ₁ T N).det ≠ 0) :
    (usfFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef :=
  (gramMatrixR_posDef_of_det_ne_zero a₁ ω₁ φ₁ T N hdet).smul (by positivity)

/-- Score covariance identity (lines 599–603 of `arXiv:2505.03098v1`): when the differenced noise
covariance is `\mathbb{E}[v[n] v[m]] = 2\sigma^2 \delta_{n,m}`, the expected outer product of the
score vector `\frac{1}{2\sigma^2} \mathbf{Z}^\top \mathbf{v}` reduces to
`\mathbf{I}(\underline{\theta}) = \frac{1}{2\sigma^2} \mathbf{R}(N)`. -/
theorem expected_score_outer_eq_usfFisherMatrix (a₁ ω₁ φ₁ T σ : ℝ) (hσ : σ ≠ 0) (N : ℕ)
    (i j : Fin 3) :
    (1 / (4 * σ ^ 4)) *
        (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          jacobianEntry a₁ ω₁ φ₁ T n i *
            (if n = m then 2 * σ ^ 2 else 0) *
            jacobianEntry a₁ ω₁ φ₁ T m j) =
      usfFisherMatrix a₁ ω₁ φ₁ T σ N i j := by
  have hsum :
      (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        jacobianEntry a₁ ω₁ φ₁ T n i *
          (if n = m then 2 * σ ^ 2 else 0) *
          jacobianEntry a₁ ω₁ φ₁ T m j) =
      (2 * σ ^ 2) * ∑ n ∈ Finset.Icc 1 N,
        jacobianEntry a₁ ω₁ φ₁ T n i * jacobianEntry a₁ ω₁ φ₁ T n j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      ring
    · intro m _ hmn
      simp [hmn.symm]
    · intro hnot
      exact (hnot hn).elim
  rw [hsum, usfFisherMatrix_def, Matrix.smul_apply, smul_eq_mul, gramMatrixR_apply]
  field_simp [hσ]
  ring

/-- Whitened mean vector `\mu(\underline{\theta}) = (\overline{g}[1], \dots, \overline{g}[N]) /
(\sqrt{2}\sigma) \in \mathbb{R}^N` for the IID differenced Gaussian observation model
`\overline{y}_w[n] \sim \mathcal{N}(\overline{g}[n], 2\sigma^2)`. -/
noncomputable def usfWhitenedMean (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm
    (fun k ↦ diffSinusoid a₁ ω₁ φ₁ T (k.1 + 1) / (Real.sqrt 2 * σ))

/-- Parameter-space score operator on the whitened IID Gaussian statistical model
`\mathcal{N}(\mu(\underline{\theta}), I_N)` obtained by composing the coordinate Gaussian location
score operator with the whitened Jacobian `(1 / (\sqrt{2}\sigma)) \mathbf{Z}`. -/
noncomputable def usfScoreOp (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    (Fin 3 → ℝ) →L[ℝ]
      Lp ℝ 2 (ProbabilityTheory.multivariateGaussian (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1) :=
  (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp (usfWhitenedMean a₁ ω₁ φ₁ T σ N)).comp
    (Matrix.mulVecLin ((1 / (Real.sqrt 2 * σ)) •
      jacobianMatrix a₁ ω₁ φ₁ T N)).toContinuousLinearMap

/-- The Fisher Information Matrix of the whitened IID Gaussian score operator `usfScoreOp` equals
`usfFisherMatrix = \frac{1}{2\sigma^2} \mathbf{R}(N)`. -/
theorem fisherMatrix_usfScoreOp (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    InformationTheory.fisherMatrix (usfScoreOp a₁ ω₁ φ₁ T σ N) =
      usfFisherMatrix a₁ ω₁ φ₁ T σ N := by
  rw [usfScoreOp, InformationTheory.fisherMatrix_comp_mulVecLin,
    PaperLib.ProbabilityTheory.fisherMatrix_gaussianLocationCoordScoreOp, Matrix.mul_one,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← gramMatrixR_eq_transpose_mul, usfFisherMatrix_def]
  congr 1
  rw [one_div_mul_one_div, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Matrix Loewner-order Cramér-Rao inequality directly on the whitened IID Gaussian statistical
model `\mathcal{N}(\mu(\underline{\theta}), I_N)` with score operator `usfScoreOp`, requiring only
`\sigma \ne 0` and `\det(\mathbf{R}(N)) \ne 0` (which holds eventually for large `N` by
`eventually_gramMatrixR_posDef`). -/
theorem usf_cramerRao_loewner_bound_of_model (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ)
    (hσ : σ ≠ 0) (hdet : (gramMatrixR a₁ ω₁ φ₁ T N).det ≠ 0)
    {T_est : EuclideanSpace ℝ (Fin N) → (Fin 3 → ℝ)}
    (hT : ∀ i : Fin 3,
      MemLp (fun x ↦ T_est x i) 2
        (ProbabilityTheory.multivariateGaussian (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1))
    (hcov : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v =
        ∫ x, (w ⬝ᵥ (T_est x - fun i ↦
            ∫ y, T_est y i ∂(ProbabilityTheory.multivariateGaussian
              (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1))) *
          (usfScoreOp a₁ ω₁ φ₁ T σ N v) x
          ∂(ProbabilityTheory.multivariateGaussian (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1))
    (w : Fin 3 → ℝ) :
    w ⬝ᵥ ((usfFisherMatrix a₁ ω₁ φ₁ T σ N)⁻¹ *ᵥ w) ≤
      ∫ x, (w ⬝ᵥ (T_est x - fun i ↦
          ∫ y, T_est y i ∂(ProbabilityTheory.multivariateGaussian
            (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1))) ^ 2
        ∂(ProbabilityTheory.multivariateGaussian (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1) := by
  have hFIM : InformationTheory.fisherMatrix (usfScoreOp a₁ ω₁ φ₁ T σ N) =
      usfFisherMatrix a₁ ω₁ φ₁ T σ N := fisherMatrix_usfScoreOp a₁ ω₁ φ₁ T σ N
  have hS : (InformationTheory.fisherMatrix (usfScoreOp a₁ ω₁ φ₁ T σ N)).PosDef :=
    hFIM ▸ usfFisherMatrix_posDef_of_det_ne_zero a₁ ω₁ φ₁ T σ N hσ hdet
  have hcov1 : ∀ v u : Fin 3 → ℝ,
      u ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
        ∫ x, (u ⬝ᵥ (T_est x - fun i ↦
            ∫ y, T_est y i ∂(ProbabilityTheory.multivariateGaussian
              (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1))) *
          (usfScoreOp a₁ ω₁ φ₁ T σ N v) x
          ∂(ProbabilityTheory.multivariateGaussian (usfWhitenedMean a₁ ω₁ φ₁ T σ N) 1) := by
    intro v u
    rw [Matrix.one_mulVec]
    exact hcov v u
  have hbound := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT hcov1 w
  simpa [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hFIM] using hbound

/-! ## Section 2: Adjugate and Determinant Asymptotics of `\mathbf{R}(N)` (`\eqref{eq:Bound}`) -/

/-- Congruence helper for `Filter.Tendsto` along `Filter.atTop` when two sequences agree for all
`N` with `(N : ℝ) ≠ 0`. -/
theorem tendsto_congr_of_cast_ne_zero {f g : ℕ → ℝ} {c d : ℝ}
    (hlim : Filter.Tendsto f Filter.atTop (nhds c)) (hcd : c = d)
    (heq : ∀ N : ℕ, (N : ℝ) ≠ 0 → f N = g N) :
    Filter.Tendsto g Filter.atTop (nhds d) := by
  rw [hcd] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact this.ne'
  exact heq N hN0

/-- Equivalence between `f N - c * N^k = o(N^k)` and `f N / N^k → c` as `N → ∞`. -/
theorem sub_pow_isLittleO_iff_tendsto_div {f : ℕ → ℝ} (c : ℝ) (k : ℕ) :
    (fun N : ℕ ↦ f N - c * (N : ℝ) ^ k) =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ k) ↔
      Filter.Tendsto (fun N : ℕ ↦ f N / (N : ℝ) ^ k) Filter.atTop (nhds c) := by
  constructor
  · intro ho
    refine tendsto_congr_of_cast_ne_zero (ho.tendsto_div_nhds_zero.add_const c) (zero_add c)
      fun N hN0 ↦ ?_
    have hpow_ne : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k hN0
    rw [sub_div, mul_div_cancel_right₀ c hpow_ne, sub_add_cancel]
  · intro ht
    have h0 : Filter.Tendsto (fun N : ℕ ↦ f N / (N : ℝ) ^ k - c) Filter.atTop (nhds 0) := by
      simpa using ht.sub_const c
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine tendsto_congr_of_cast_ne_zero h0 rfl fun N hN0 ↦ ?_
      have hpow_ne : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k hN0
      rw [sub_div, mul_div_cancel_right₀ c hpow_ne]
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN hpow
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact absurd hpow (pow_ne_zero k hN_pos.ne')

private lemma tendsto_div_of_isLittleO_pow {f : ℕ → ℝ} (k : ℕ)
    (ho : f =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ k)) :
    Filter.Tendsto (fun N : ℕ ↦ f N / (N : ℝ) ^ k) Filter.atTop (nhds 0) := by
  rw [← sub_pow_isLittleO_iff_tendsto_div 0 k]
  simpa using ho

private lemma tendsto_gramMatrixR_0_0_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 0 / (N : ℝ))
      Filter.atTop (nhds (usfGamma ω₁ T)⁻¹) := by
  have h := (sub_pow_isLittleO_iff_tendsto_div (usfGamma ω₁ T)⁻¹ 1).mp
    (by simpa using gramMatrixR_entry_0_0_asymptotic a₁ ω₁ φ₁ T hω)
  simpa using h

private lemma tendsto_gramMatrixR_0_2_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 2 / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have h := tendsto_div_of_isLittleO_pow 1
    (by simpa using gramMatrixR_entry_0_2_asymptotic a₁ ω₁ φ₁ T hω)
  simpa using h

private lemma tendsto_gramMatrixR_2_0_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 2 0 / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hsymm : (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 2 0 / (N : ℝ)) =
      (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 2 / (N : ℝ)) := by
    ext N
    rw [(gramMatrixR_isSymm a₁ ω₁ φ₁ T N).apply 2 0]
  rw [hsymm]
  exact tendsto_gramMatrixR_0_2_div a₁ ω₁ φ₁ T hω

private lemma tendsto_gramMatrixR_2_2_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 2 2 / (N : ℝ))
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2)) := by
  have h := (sub_pow_isLittleO_iff_tendsto_div ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2) 1).mp
    (by simpa using gramMatrixR_entry_2_2_asymptotic a₁ ω₁ φ₁ T hω)
  simpa using h

private lemma tendsto_gramMatrixR_0_1_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) :=
  tendsto_div_of_isLittleO_pow 2
    (gramMatrixR_entry_0_1_isBigO_id_and_isLittleO_sq a₁ ω₁ φ₁ T hω).2

private lemma tendsto_gramMatrixR_1_0_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 1 0 / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hsymm : (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 1 0 / (N : ℝ) ^ 2) =
      (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 1 / (N : ℝ) ^ 2) := by
    ext N
    rw [(gramMatrixR_isSymm a₁ ω₁ φ₁ T N).apply 1 0]
  rw [hsymm]
  exact tendsto_gramMatrixR_0_1_div_sq a₁ ω₁ φ₁ T hω

private lemma tendsto_gramMatrixR_1_2_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 1 2 / (N : ℝ) ^ 2)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T / 2)) := by
  refine (sub_pow_isLittleO_iff_tendsto_div ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T / 2) 2).mp ?_
  convert gramMatrixR_entry_1_2_asymptotic a₁ ω₁ φ₁ T hω using 2 with N
  ring

private lemma tendsto_gramMatrixR_2_1_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 2 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T / 2)) := by
  have hsymm : (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 2 1 / (N : ℝ) ^ 2) =
      (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 1 2 / (N : ℝ) ^ 2) := by
    ext N
    rw [(gramMatrixR_isSymm a₁ ω₁ φ₁ T N).apply 2 1]
  rw [hsymm]
  exact tendsto_gramMatrixR_1_2_div_sq a₁ ω₁ φ₁ T hω

private lemma tendsto_gramMatrixR_1_1_div_cube (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 1 1 / (N : ℝ) ^ 3)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 / 3)) := by
  refine (sub_pow_isLittleO_iff_tendsto_div ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 / 3) 3).mp ?_
  convert gramMatrixR_entry_1_1_asymptotic a₁ ω₁ φ₁ T hω using 2 with N
  ring

/-- Normalized limit of the `(0, 0)` cofactor of `\mathbf{R}(N)`:
`[\mathrm{adj}(\mathbf{R}(N))]_{1,1} / N^4 \to \gamma^{-2} a_1^4 T^2 / 12`
(first component of `\eqref{eq:Bound}`, line 654). -/
theorem tendsto_adjugate_gramMatrixR_0_0_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 0 0 / (N : ℝ) ^ 4)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 4 * T ^ 2 / 12)) := by
  have hlim := ((tendsto_gramMatrixR_1_1_div_cube a₁ ω₁ φ₁ T hω).mul
    (tendsto_gramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)).sub
    ((tendsto_gramMatrixR_1_2_div_sq a₁ ω₁ φ₁ T hω).mul
      (tendsto_gramMatrixR_2_1_div_sq a₁ ω₁ φ₁ T hω))
  refine tendsto_congr_of_cast_ne_zero hlim (by ring) fun N hN0 ↦ ?_
  have hadj : (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 0 0 =
      gramMatrixR a₁ ω₁ φ₁ T N 1 1 * gramMatrixR a₁ ω₁ φ₁ T N 2 2 -
        gramMatrixR a₁ ω₁ φ₁ T N 1 2 * gramMatrixR a₁ ω₁ φ₁ T N 2 1 := by
    rw [Matrix.adjugate_fin_three]
    rfl
  rw [hadj]
  field_simp [hN0]

/-- First component of Equation `\eqref{eq:Bound}` (line 654 of `arXiv:2505.03098v1`):
`[\mathrm{adj}(\mathbf{R}(N))]_{1,1} = \gamma^{-2} a_1^4 T^2 N^4 / 12 + o(N^4)`. -/
theorem adjugate_gramMatrixR_0_0_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 0 0 -
          (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 4 * T ^ 2 * (N : ℝ) ^ 4 / 12) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 4) := by
  have h := (sub_pow_isLittleO_iff_tendsto_div
    ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 4 * T ^ 2 / 12) 4).mpr
    (tendsto_adjugate_gramMatrixR_0_0_div a₁ ω₁ φ₁ T hω)
  convert h using 2 with N
  ring

/-- Normalized limit of the `(1, 1)` cofactor of `\mathbf{R}(N)`:
`[\mathrm{adj}(\mathbf{R}(N))]_{2,2} / N^2 \to \gamma^{-2} a_1^2`
(second component of `\eqref{eq:Bound}`, line 655). -/
theorem tendsto_adjugate_gramMatrixR_1_1_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 1 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2)) := by
  have hlim := ((tendsto_gramMatrixR_0_0_div a₁ ω₁ φ₁ T hω).mul
    (tendsto_gramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)).sub
    ((tendsto_gramMatrixR_0_2_div a₁ ω₁ φ₁ T hω).mul
      (tendsto_gramMatrixR_2_0_div a₁ ω₁ φ₁ T hω))
  refine tendsto_congr_of_cast_ne_zero hlim (by ring) fun N hN0 ↦ ?_
  have hadj : (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 1 1 =
      gramMatrixR a₁ ω₁ φ₁ T N 0 0 * gramMatrixR a₁ ω₁ φ₁ T N 2 2 -
        gramMatrixR a₁ ω₁ φ₁ T N 0 2 * gramMatrixR a₁ ω₁ φ₁ T N 2 0 := by
    rw [Matrix.adjugate_fin_three]
    rfl
  rw [hadj]
  field_simp [hN0]

/-- Second component of Equation `\eqref{eq:Bound}` (line 655 of `arXiv:2505.03098v1`):
`[\mathrm{adj}(\mathbf{R}(N))]_{2,2} = \gamma^{-2} a_1^2 N^2 + o(N^2)`. -/
theorem adjugate_gramMatrixR_1_1_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 1 1 -
          (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * (N : ℝ) ^ 2) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 2) :=
  (sub_pow_isLittleO_iff_tendsto_div
    ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2) 2).mpr
    (tendsto_adjugate_gramMatrixR_1_1_div a₁ ω₁ φ₁ T hω)

/-- Normalized limit of the `(2, 2)` cofactor of `\mathbf{R}(N)`:
`[\mathrm{adj}(\mathbf{R}(N))]_{3,3} / N^4 \to \gamma^{-2} a_1^2 T^2 / 3`
(third component of `\eqref{eq:Bound}`, line 656). -/
theorem tendsto_adjugate_gramMatrixR_2_2_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 / (N : ℝ) ^ 4)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 / 3)) := by
  have hlim := ((tendsto_gramMatrixR_0_0_div a₁ ω₁ φ₁ T hω).mul
    (tendsto_gramMatrixR_1_1_div_cube a₁ ω₁ φ₁ T hω)).sub
    ((tendsto_gramMatrixR_0_1_div_sq a₁ ω₁ φ₁ T hω).mul
      (tendsto_gramMatrixR_1_0_div_sq a₁ ω₁ φ₁ T hω))
  refine tendsto_congr_of_cast_ne_zero hlim (by ring) fun N hN0 ↦ ?_
  have hadj : (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 =
      gramMatrixR a₁ ω₁ φ₁ T N 0 0 * gramMatrixR a₁ ω₁ φ₁ T N 1 1 -
        gramMatrixR a₁ ω₁ φ₁ T N 0 1 * gramMatrixR a₁ ω₁ φ₁ T N 1 0 := by
    rw [Matrix.adjugate_fin_three]
    rfl
  rw [hadj]
  field_simp [hN0]

/-- Third component of Equation `\eqref{eq:Bound}` (line 656 of `arXiv:2505.03098v1`):
`[\mathrm{adj}(\mathbf{R}(N))]_{3,3} = \gamma^{-2} a_1^2 T^2 N^4 / 3 + o(N^4)`. -/
theorem adjugate_gramMatrixR_2_2_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 -
          (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 4 / 3) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 4) := by
  have h := (sub_pow_isLittleO_iff_tendsto_div
    ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 / 3) 4).mpr
    (tendsto_adjugate_gramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)
  convert h using 2 with N
  ring

/-- Normalized limit of `\det(\mathbf{R}(N))`:
`\det(\mathbf{R}(N)) / N^5 \to \gamma^{-3} a_1^4 T^2 / 12` (line 659 of `arXiv:2505.03098v1`). -/
theorem tendsto_det_gramMatrixR_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T N).det / (N : ℝ) ^ 5)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12)) := by
  have h00 := tendsto_gramMatrixR_0_0_div a₁ ω₁ φ₁ T hω
  have h01 := tendsto_gramMatrixR_0_1_div_sq a₁ ω₁ φ₁ T hω
  have h02 := tendsto_gramMatrixR_0_2_div a₁ ω₁ φ₁ T hω
  have h10 := tendsto_gramMatrixR_1_0_div_sq a₁ ω₁ φ₁ T hω
  have h11 := tendsto_gramMatrixR_1_1_div_cube a₁ ω₁ φ₁ T hω
  have h12 := tendsto_gramMatrixR_1_2_div_sq a₁ ω₁ φ₁ T hω
  have h20 := tendsto_gramMatrixR_2_0_div a₁ ω₁ φ₁ T hω
  have h21 := tendsto_gramMatrixR_2_1_div_sq a₁ ω₁ φ₁ T hω
  have h22 := tendsto_gramMatrixR_2_2_div a₁ ω₁ φ₁ T hω
  have hlim := (((((h00.mul h11).mul h22).sub ((h00.mul h12).mul h21)).sub
    ((h01.mul h10).mul h22)).add ((h01.mul h12).mul h20)).add
    (((h02.mul h10).mul h21).sub ((h02.mul h11).mul h20))
  refine tendsto_congr_of_cast_ne_zero hlim (by ring) fun N hN0 ↦ ?_
  rw [Matrix.det_fin_three]
  field_simp [hN0]
  ring

/-- Determinant asymptotic `\det(\mathbf{R}(N)) = \gamma^{-3} a_1^4 T^2 N^5 / 12 + o(N^5)`
from line 659 of `arXiv:2505.03098v1`. -/
theorem det_gramMatrixR_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        (gramMatrixR a₁ ω₁ φ₁ T N).det -
          (usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 * (N : ℝ) ^ 5 / 12) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 5) := by
  have h := (sub_pow_isLittleO_iff_tendsto_div
    ((usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12) 5).mpr
    (tendsto_det_gramMatrixR_div a₁ ω₁ φ₁ T hω)
  convert h using 2 with N
  ring

private lemma usfGamma_inv_pos_of_sin_ne_zero {ω₁ T : ℝ} (hω : Real.sin (ω₁ * T) ≠ 0) :
    0 < (usfGamma ω₁ T)⁻¹ := by
  rw [usfGamma_def, inv_inv]
  refine sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one (ω₁ * T)) fun hcos ↦ hω ?_)
  have hsq := Real.sin_sq_add_cos_sq (ω₁ * T)
  rw [hcos, one_pow] at hsq
  exact sq_eq_zero_iff.mp (by linarith)

/-- Eventually for sufficiently large `N`, `\det(\mathbf{R}(N)) > 0` and hence the Gram matrix
`\mathbf{R}(N)` is positive definite whenever `a_1 \ne 0`, `T \ne 0`, and `\sin(\omega_1 T) \ne 0`.
-/
theorem eventually_gramMatrixR_posDef (a₁ ω₁ φ₁ T : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    ∀ᶠ N : ℕ in Filter.atTop, (gramMatrixR a₁ ω₁ φ₁ T N).PosDef := by
  have hγinv : 0 < (usfGamma ω₁ T)⁻¹ := usfGamma_inv_pos_of_sin_ne_zero hω
  have hc : 0 < (usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12 := by
    have ha4 : 0 < a₁ ^ 4 := by
      have : a₁ ^ 4 = (a₁ ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero (pow_ne_zero 2 ha₁)
    have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
    positivity
  have hev := (tendsto_det_gramMatrixR_div a₁ ω₁ φ₁ T hω).eventually (Ioi_mem_nhds hc)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hdet_div hN1
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 5 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    exact pow_pos this 5
  have hdet_pos : 0 < (gramMatrixR a₁ ω₁ φ₁ T N).det := by
    have := mul_pos hdet_div hNpos
    rwa [div_mul_cancel₀ _ hNpos.ne'] at this
  exact gramMatrixR_posDef_of_det_ne_zero a₁ ω₁ φ₁ T N hdet_pos.ne'

/-- Eventually for sufficiently large `N`, the USF Fisher Information Matrix
`\mathbf{I}(\underline{\theta}) = \frac{1}{2\sigma^2} \mathbf{R}(N)` is positive definite
whenever `a_1 \ne 0`, `T \ne 0`, `\sigma \ne 0`, and `\sin(\omega_1 T) \ne 0`. -/
theorem eventually_usfFisherMatrix_posDef (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    ∀ᶠ N : ℕ in Filter.atTop, (usfFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef :=
  (eventually_gramMatrixR_posDef a₁ ω₁ φ₁ T ha₁ hT hω).mono fun _ hPos ↦
    hPos.smul (by positivity)

/-- Shifting the sample count from `N` to `N - 1` preserves the normalized `N^k` limit:
if `f(N) / N^k \to c`, then `f(N - 1) / N^k \to c`. -/
theorem tendsto_sub_one_div {f : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (h : Filter.Tendsto (fun N : ℕ ↦ f N / (N : ℝ) ^ k) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun N : ℕ ↦ f (N - 1) / (N : ℝ) ^ k) Filter.atTop (nhds c) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ f (N - 1) / ((N - 1 : ℕ) : ℝ) ^ k)
      Filter.atTop (nhds c) :=
    h.comp (Filter.tendsto_sub_atTop_nat 1)
  have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact this.ne'
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp [hN0]
  have hpow : Filter.Tendsto (fun N : ℕ ↦ (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ k)
      Filter.atTop (nhds 1) := by
    simpa [one_pow] using hratio.pow k
  have hprod : Filter.Tendsto
      (fun N : ℕ ↦ (f (N - 1) / ((N - 1 : ℕ) : ℝ) ^ k) * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ k)
      Filter.atTop (nhds c) := by
    simpa [mul_one] using h1.mul hpow
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < N - 1 := by omega
    exact_mod_cast this.ne'
  rw [div_pow]
  field_simp [pow_ne_zero k hNm1]

/-- Normalized limit of `[\mathrm{adj}(\mathbf{R}(N - 1))]_{1,1} / N^4` for the `N - 1`
differenced samples. -/
theorem tendsto_adjugate_gramMatrixR_0_0_sub_one_div (a₁ ω₁ φ₁ T : ℝ)
    (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T (N - 1)).adjugate 0 0 / (N : ℝ) ^ 4)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 4 * T ^ 2 / 12)) :=
  tendsto_sub_one_div (tendsto_adjugate_gramMatrixR_0_0_div a₁ ω₁ φ₁ T hω)

/-- Normalized limit of `[\mathrm{adj}(\mathbf{R}(N - 1))]_{2,2} / N^2` for the `N - 1`
differenced samples. -/
theorem tendsto_adjugate_gramMatrixR_1_1_sub_one_div (a₁ ω₁ φ₁ T : ℝ)
    (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T (N - 1)).adjugate 1 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2)) :=
  tendsto_sub_one_div (tendsto_adjugate_gramMatrixR_1_1_div a₁ ω₁ φ₁ T hω)

/-- Normalized limit of `[\mathrm{adj}(\mathbf{R}(N - 1))]_{3,3} / N^4` for the `N - 1`
differenced samples. -/
theorem tendsto_adjugate_gramMatrixR_2_2_sub_one_div (a₁ ω₁ φ₁ T : ℝ)
    (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T (N - 1)).adjugate 2 2 / (N : ℝ) ^ 4)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 / 3)) :=
  tendsto_sub_one_div (tendsto_adjugate_gramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)

/-- Normalized limit of `\det(\mathbf{R}(N - 1)) / N^5` for the `N - 1` differenced samples. -/
theorem tendsto_det_gramMatrixR_sub_one_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T (N - 1)).det / (N : ℝ) ^ 5)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12)) :=
  tendsto_sub_one_div (tendsto_det_gramMatrixR_div a₁ ω₁ φ₁ T hω)

/-! ## Section 3: Sharp Remainder Order of `[\mathrm{adj}(\mathbf{R})]_{3,3}` -/

private lemma two_sin_mul_cos_of_erratum (α x : ℝ) :
    2 * Real.sin α * Real.cos x = Real.sin (x + α) - Real.sin (x - α) := by
  have h1 := Real.sin_add x α
  have h2 := Real.sin_sub x α
  linarith

private lemma two_sin_mul_sum_cos_phase (N : ℕ) (ω₁ φ₁ T : ℝ) :
    2 * Real.sin (ω₁ * T) *
        (∑ n ∈ Finset.Icc 1 N,
          Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) =
      Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁) -
        Real.sin (2 * (ω₁ * T) + 2 * φ₁) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    have hstep := two_sin_mul_cos_of_erratum (ω₁ * T)
      (((N : ℝ) + 1) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))
    have ha : ((N : ℝ) + 1) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) + ω₁ * T =
        (2 * ((N : ℝ) + 1) + 2) * (ω₁ * T) + 2 * φ₁ := by ring
    have hb : ((N : ℝ) + 1) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) - ω₁ * T =
        (2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁ := by ring
    rw [ha, hb] at hstep
    linarith

private lemma two_sin_mul_sum_sq_cos_phase (N : ℕ) (ω₁ φ₁ T : ℝ) :
    2 * Real.sin (ω₁ * T) *
        (∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) =
      (N : ℝ) ^ 2 * Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁) -
        ∑ n ∈ Finset.Icc 1 N,
          (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    have hstep := two_sin_mul_cos_of_erratum (ω₁ * T)
      (((N : ℝ) + 1) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))
    have ha : ((N : ℝ) + 1) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) + ω₁ * T =
        (2 * ((N : ℝ) + 1) + 2) * (ω₁ * T) + 2 * φ₁ := by ring
    have hb : ((N : ℝ) + 1) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) - ω₁ * T =
        2 * ((N : ℝ) + 1) * (ω₁ * T) + 2 * φ₁ := by ring
    have hc : (2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁ =
        2 * ((N : ℝ) + 1) * (ω₁ * T) + 2 * φ₁ := by ring
    rw [ha, hb] at hstep
    rw [hc]
    linear_combination ((N : ℝ) + 1) ^ 2 * hstep

private lemma abs_sum_odd_sin_le (N : ℕ) (ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N,
        (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁)| ≤
      (2 / |Real.sin (ω₁ * T)|) * (N : ℝ) + 1 / |Real.sin (ω₁ * T)| := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hsplit :
      ∑ n ∈ Finset.Icc 1 N,
        (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁) =
      2 * (∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)) -
        ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have harg : 2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁ = (n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁ := by ring
    rw [harg]
    ring
  rw [hsplit]
  have hb1 := abs_sum_mul_sin_le_linear N (2 * (ω₁ * T)) (2 * φ₁) hhalf
  have hb0 := abs_sum_sin_le N (2 * (ω₁ * T)) (2 * φ₁) hhalf
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hb1 hb0
  have htri := abs_sub
    (2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁))
    (∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁))
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [abs_mul, h2_abs] at htri
  calc |2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁) -
          ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)|
      ≤ 2 * |∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)| +
          |∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)| := htri
    _ ≤ 2 * ((1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) + 1 / |Real.sin (ω₁ * T)| := by linarith
    _ = (2 / |Real.sin (ω₁ * T)|) * (N : ℝ) + 1 / |Real.sin (ω₁ * T)| := by ring

private lemma abs_cubic_oscillation_le (N : ℕ) (ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    |(N : ℝ) ^ 3 / 3 *
        (∑ n ∈ Finset.Icc 1 N,
          Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) -
      (N : ℝ) *
        (∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))| ≤
      (1 / (2 * |Real.sin (ω₁ * T)|)) * (N : ℝ) ^ 3 +
        (1 / |Real.sin (ω₁ * T)| ^ 2) * (N : ℝ) ^ 2 +
        (1 / (2 * |Real.sin (ω₁ * T)| ^ 2)) * (N : ℝ) := by
  have hs : 0 < |Real.sin (ω₁ * T)| := abs_pos.mpr hω
  have h2s : 0 < 2 * |Real.sin (ω₁ * T)| := mul_pos two_pos hs
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have hid :
      2 * Real.sin (ω₁ * T) *
        ((N : ℝ) ^ 3 / 3 *
            (∑ n ∈ Finset.Icc 1 N,
              Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) -
          (N : ℝ) *
            (∑ n ∈ Finset.Icc 1 N,
              (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))) =
      -(2 / 3 : ℝ) * (N : ℝ) ^ 3 *
          Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁) -
        (1 / 3 : ℝ) * (N : ℝ) ^ 3 * Real.sin (2 * (ω₁ * T) + 2 * φ₁) +
        (N : ℝ) * ∑ n ∈ Finset.Icc 1 N,
          (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁) := by
    have h0 := two_sin_mul_sum_cos_phase N ω₁ φ₁ T
    have h2 := two_sin_mul_sum_sq_cos_phase N ω₁ φ₁ T
    linear_combination ((N : ℝ) ^ 3 / 3) * h0 - (N : ℝ) * h2
  have hN3_nn : 0 ≤ (N : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg N) 3
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hb_odd := abs_sum_odd_sin_le N ω₁ φ₁ T hω
  have hbound :
      2 * |Real.sin (ω₁ * T)| *
        |(N : ℝ) ^ 3 / 3 *
            (∑ n ∈ Finset.Icc 1 N,
              Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) -
          (N : ℝ) *
            (∑ n ∈ Finset.Icc 1 N,
              (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))| ≤
      (N : ℝ) ^ 3 + (2 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2 +
        (1 / |Real.sin (ω₁ * T)|) * (N : ℝ) := by
    calc 2 * |Real.sin (ω₁ * T)| *
          |(N : ℝ) ^ 3 / 3 *
              (∑ n ∈ Finset.Icc 1 N,
                Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) -
            (N : ℝ) *
              (∑ n ∈ Finset.Icc 1 N,
                (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))|
        = |2 * Real.sin (ω₁ * T) *
            ((N : ℝ) ^ 3 / 3 *
                (∑ n ∈ Finset.Icc 1 N,
                  Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) -
              (N : ℝ) *
                (∑ n ∈ Finset.Icc 1 N,
                  (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))))| := by
          rw [abs_mul (2 * Real.sin (ω₁ * T)), abs_mul 2, h2_abs]
      _ = |-(2 / 3 : ℝ) * (N : ℝ) ^ 3 *
              Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁) -
            (1 / 3 : ℝ) * (N : ℝ) ^ 3 * Real.sin (2 * (ω₁ * T) + 2 * φ₁) +
            (N : ℝ) * ∑ n ∈ Finset.Icc 1 N,
              (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁)| := by
          rw [hid]
      _ ≤ |-(2 / 3 : ℝ) * (N : ℝ) ^ 3 *
              Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁)| +
            |(1 / 3 : ℝ) * (N : ℝ) ^ 3 * Real.sin (2 * (ω₁ * T) + 2 * φ₁)| +
            |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N,
              (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁)| := by
          have t1 := abs_add_le
            (-(2 / 3 : ℝ) * (N : ℝ) ^ 3 *
                Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁) -
              (1 / 3 : ℝ) * (N : ℝ) ^ 3 * Real.sin (2 * (ω₁ * T) + 2 * φ₁))
            ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N,
              (2 * (n : ℝ) - 1) * Real.sin (2 * (n : ℝ) * (ω₁ * T) + 2 * φ₁))
          have t2 := abs_sub
            (-(2 / 3 : ℝ) * (N : ℝ) ^ 3 *
              Real.sin ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁))
            ((1 / 3 : ℝ) * (N : ℝ) ^ 3 * Real.sin (2 * (ω₁ * T) + 2 * φ₁))
          linarith
      _ ≤ (2 / 3 : ℝ) * (N : ℝ) ^ 3 + (1 / 3 : ℝ) * (N : ℝ) ^ 3 +
            (N : ℝ) * ((2 / |Real.sin (ω₁ * T)|) * (N : ℝ) + 1 / |Real.sin (ω₁ * T)|) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hN3_nn]
            simpa using mul_le_mul_of_nonneg_left
              (Real.abs_sin_le_one ((2 * (N : ℝ) + 2) * (ω₁ * T) + 2 * φ₁))
              (by positivity : 0 ≤ (2 / 3 : ℝ) * (N : ℝ) ^ 3)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hN3_nn]
            simpa using mul_le_mul_of_nonneg_left
              (Real.abs_sin_le_one (2 * (ω₁ * T) + 2 * φ₁))
              (by positivity : 0 ≤ (1 / 3 : ℝ) * (N : ℝ) ^ 3)
          · rw [abs_mul, abs_of_nonneg hN_nn]
            exact mul_le_mul_of_nonneg_left hb_odd hN_nn
      _ = (N : ℝ) ^ 3 + (2 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2 +
            (1 / |Real.sin (ω₁ * T)|) * (N : ℝ) := by ring
  rw [← mul_le_mul_iff_right₀ h2s]
  calc 2 * |Real.sin (ω₁ * T)| *
        |(N : ℝ) ^ 3 / 3 *
            (∑ n ∈ Finset.Icc 1 N,
              Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) -
          (N : ℝ) *
            (∑ n ∈ Finset.Icc 1 N,
              (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))|
      ≤ (N : ℝ) ^ 3 + (2 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2 +
          (1 / |Real.sin (ω₁ * T)|) * (N : ℝ) := hbound
    _ = 2 * |Real.sin (ω₁ * T)| *
          ((1 / (2 * |Real.sin (ω₁ * T)|)) * (N : ℝ) ^ 3 +
            (1 / |Real.sin (ω₁ * T)| ^ 2) * (N : ℝ) ^ 2 +
            (1 / (2 * |Real.sin (ω₁ * T)| ^ 2)) * (N : ℝ)) := by
        field_simp [hs.ne']

private lemma gramMatrixR_0_0_eq_add_sum (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    gramMatrixR a₁ ω₁ φ₁ T N 0 0 =
      (usfGamma ω₁ T)⁻¹ * (N : ℝ) +
        (usfGamma ω₁ T)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
  simp only [gramMatrixR_apply, jacobianEntry_zero, jacobianCol1_apply, usfGamma_def, inv_inv,
    ← sq]
  have hterm : ∀ n : ℕ,
      (Real.sin (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.sin (ω₁ * T * (n : ℝ) + φ₁)) ^ 2 =
        (1 - Real.cos (ω₁ * T)) +
          (1 - Real.cos (ω₁ * T)) *
            Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
    intro n
    have h1 : ω₁ * T * ((n : ℝ) + 1) + φ₁ = (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
    have h2 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) =
        ((ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T) + (ω₁ * T * (n : ℝ) + φ₁) := by ring
    rw [h1, h2]
    generalize (ω₁ * T * (n : ℝ) + φ₁) = θ
    generalize (ω₁ * T) = α
    rw [Real.cos_add (θ + α) θ, Real.sin_add θ α, Real.cos_add θ α]
    linear_combination (1 - Real.cos α) * Real.sin_sq_add_cos_sq θ +
      Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq α
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

private lemma gramMatrixR_1_1_eq_add_rem (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    gramMatrixR a₁ ω₁ φ₁ T N 1 1 =
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
        ((N : ℝ) ^ 3 / 3 + (N : ℝ) ^ 2 -
          ∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
      ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (2 * (N : ℝ) / 3) +
        a₁ ^ 2 * T ^ 2 *
          (∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))) -
        a₁ ^ 2 * T ^ 2 *
          (∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
        ∑ n ∈ Finset.Icc 1 N, (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2) := by
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
      push_cast; ring
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
    clear hsum1
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
      push_cast; ring
  simp only [gramMatrixR_apply, jacobianEntry_one, ← sq]
  have hterm : ∀ n : ℕ,
      jacobianCol2 a₁ ω₁ φ₁ T n ^ 2 =
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (n : ℝ) ^ 2 -
          (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
            ((n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (n : ℝ) +
          a₁ ^ 2 * T ^ 2 *
            ((n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))) -
          a₁ ^ 2 * T ^ 2 *
            ((n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2 := by
    intro n
    rw [jacobianCol2_apply, usfGamma_def, inv_inv]
    have h1 : ω₁ * T * ((n : ℝ) + 1) + φ₁ = (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
    have h2 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) =
        ((ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T) + (ω₁ * T * (n : ℝ) + φ₁) := by ring
    have h3 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)) =
        ((ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T) + ((ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T) := by ring
    rw [h1, h2, h3]
    generalize (ω₁ * T * (n : ℝ) + φ₁) = θ
    generalize (ω₁ * T) = α
    rw [Real.cos_add (θ + α) (θ + α), Real.cos_add (θ + α) θ,
      Real.sin_add θ α, Real.cos_add θ α]
    linear_combination
      ((n : ℝ) ^ 2 * T ^ 2 * a₁ ^ 2 * (1 - Real.cos α) +
        (n : ℝ) * T ^ 2 * a₁ ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2 - Real.cos α)) *
        Real.sin_sq_add_cos_sq θ +
      ((n : ℝ) ^ 2 * T ^ 2 * a₁ ^ 2 * Real.sin θ ^ 2 +
        (n : ℝ) * T ^ 2 * a₁ ^ 2) * Real.sin_sq_add_cos_sq α
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum1, hsum2]
  ring

private lemma adjugate_gramMatrixR_2_2_sub_lower_bound (a₁ ω₁ φ₁ T : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hsin : (1 / 2 : ℝ) < |Real.sin (ω₁ * T)|) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 *
          (1 - 1 / (2 * |Real.sin (ω₁ * T)|)) * (N : ℝ) ^ 3 - K * (N : ℝ) ^ 2 ≤
        (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 -
          (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 4 / 3 := by
  have hs : 0 < |Real.sin (ω₁ * T)| := by linarith
  have hω : Real.sin (ω₁ * T) ≠ 0 := abs_pos.mp hs
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hγinv : 0 < (usfGamma ω₁ T)⁻¹ := usfGamma_inv_pos_of_sin_ne_zero hω
  have hA : 0 < a₁ ^ 2 * T ^ 2 := mul_pos (sq_pos_of_ne_zero ha₁) (sq_pos_of_ne_zero hT)
  obtain ⟨C, hC⟩ := (gramMatrixR_entry_0_1_isBigO_id_and_isLittleO_sq a₁ ω₁ φ₁ T hω).1.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let C₀₁ : ℝ := max (max C 0) (∑ n ∈ Finset.range N₀, |gramMatrixR a₁ ω₁ φ₁ T n 0 1|)
  have hC₀₁_nn : 0 ≤ C₀₁ := le_trans (le_max_right C 0) (le_max_left _ _)
  have hR01_bound : ∀ N : ℕ, |gramMatrixR a₁ ω₁ φ₁ T N 0 1| ≤ C₀₁ * (N : ℝ) := by
    intro N
    by_cases hN : N₀ ≤ N
    · have h1 := hN₀ N hN
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left C 0) (le_max_left _ _)) (Nat.cast_nonneg N))
    · push Not at hN
      rcases N.eq_zero_or_pos with rfl | hNpos
      · simp [gramMatrixR_apply]
      · have hle : |gramMatrixR a₁ ω₁ φ₁ T N 0 1| ≤ C₀₁ :=
          (Finset.single_le_sum (f := fun n ↦ |gramMatrixR a₁ ω₁ φ₁ T n 0 1|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hN)).trans (le_max_right _ _)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        nlinarith
  let CE : ℝ := (usfGamma ω₁ T)⁻¹ * (a₁ ^ 2 * T ^ 2) * (2 / 3) +
    2 * (a₁ ^ 2 * T ^ 2) / |Real.sin (ω₁ * T)| + a₁ ^ 2 * T ^ 2
  refine ⟨(usfGamma ω₁ T)⁻¹ ^ 2 * (a₁ ^ 2 * T ^ 2) *
      (1 / |Real.sin (ω₁ * T)| ^ 2 + 1 / (2 * |Real.sin (ω₁ * T)| ^ 2) +
        1 / |Real.sin (ω₁ * T)| + 2 / |Real.sin (ω₁ * T)| ^ 2) +
      (usfGamma ω₁ T)⁻¹ * (1 + 1 / |Real.sin (ω₁ * T)|) * CE + C₀₁ ^ 2, fun N hN1 ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  set S₀ : ℝ := ∑ n ∈ Finset.Icc 1 N,
    Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))
  set S₂ : ℝ := ∑ n ∈ Finset.Icc 1 N,
    (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))
  set E₁ : ℝ := gramMatrixR a₁ ω₁ φ₁ T N 1 1 -
    (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * ((N : ℝ) ^ 3 / 3 + (N : ℝ) ^ 2 - S₂)
  have hS₀ : |S₀| ≤ 1 / |Real.sin (ω₁ * T)| := by
    simpa [S₀, mul_div_cancel_left₀ _ two_ne_zero] using
      abs_sum_cos_le N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
  have hS₂ : |S₂| ≤ (2 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2 := by
    simpa [S₂, mul_div_cancel_left₀ _ two_ne_zero] using
      abs_sum_sq_mul_cos_le_sq N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
  have hE₁ : |E₁| ≤ CE * (N : ℝ) := by
    have hE₁_eq : E₁ =
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (2 * (N : ℝ) / 3) +
          a₁ ^ 2 * T ^ 2 *
            (∑ n ∈ Finset.Icc 1 N,
              (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))) -
          a₁ ^ 2 * T ^ 2 *
            (∑ n ∈ Finset.Icc 1 N,
              (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          ∑ n ∈ Finset.Icc 1 N, (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2 := by
      dsimp [E₁, S₂]
      rw [gramMatrixR_1_1_eq_add_rem]
      ring
    rw [hE₁_eq]
    have hb_lin1 := abs_sum_mul_cos_le_linear N (2 * (ω₁ * T)) (2 * φ₁ + 2 * (ω₁ * T)) hhalf
    have hb_lin2 := abs_sum_mul_cos_le_linear N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hb_lin1 hb_lin2
    have hsq3 : |∑ n ∈ Finset.Icc 1 N,
        (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2| ≤ a₁ ^ 2 * T ^ 2 * (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 N, |(a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2|
          ≤ ∑ _n ∈ Finset.Icc 1 N, a₁ ^ 2 * T ^ 2 := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_sq, mul_pow, mul_pow]
            have hc1 := Real.abs_cos_le_one (ω₁ * T * ((n : ℝ) + 1) + φ₁)
            have hc2 : Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) ^ 2 ≤ 1 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg (Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁))]
            nlinarith [mul_nonneg (sq_nonneg a₁) (sq_nonneg T)]
        _ = a₁ ^ 2 * T ^ 2 * (N : ℝ) := by simp; ring
    have hp1 : |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (2 * (N : ℝ) / 3)| =
        (usfGamma ω₁ T)⁻¹ * (a₁ ^ 2 * T ^ 2) * (2 / 3) * (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      ring
    have hp2 : |a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))| ≤
        (a₁ ^ 2 * T ^ 2) * ((1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hA.le]
      exact mul_le_mul_of_nonneg_left hb_lin1 hA.le
    have hp3 : |a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))| ≤
        (a₁ ^ 2 * T ^ 2) * ((1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hA.le]
      exact mul_le_mul_of_nonneg_left hb_lin2 hA.le
    have t1 := abs_add_le
      ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (2 * (N : ℝ) / 3) +
        a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T))) -
        a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))
      (∑ n ∈ Finset.Icc 1 N, (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2)
    have t2 := abs_sub
      ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (2 * (N : ℝ) / 3) +
        a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T))))
      (a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))
    have t3 := abs_add_le
      ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (2 * (N : ℝ) / 3))
      (a₁ ^ 2 * T ^ 2 * ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T))))
    have hCE_mul : CE * (N : ℝ) =
        (usfGamma ω₁ T)⁻¹ * (a₁ ^ 2 * T ^ 2) * (2 / 3) * (N : ℝ) +
          (a₁ ^ 2 * T ^ 2) * ((1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) +
          (a₁ ^ 2 * T ^ 2) * ((1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) +
          a₁ ^ 2 * T ^ 2 * (N : ℝ) := by
      dsimp [CE]; ring
    linarith
  have hR00 : |gramMatrixR a₁ ω₁ φ₁ T N 0 0| ≤
      (usfGamma ω₁ T)⁻¹ * (1 + 1 / |Real.sin (ω₁ * T)|) * (N : ℝ) := by
    rw [gramMatrixR_0_0_eq_add_sum]
    change |(usfGamma ω₁ T)⁻¹ * (N : ℝ) + (usfGamma ω₁ T)⁻¹ * S₀| ≤ _
    have t := abs_add_le ((usfGamma ω₁ T)⁻¹ * (N : ℝ)) ((usfGamma ω₁ T)⁻¹ * S₀)
    have h1 : |(usfGamma ω₁ T)⁻¹ * (N : ℝ)| = (usfGamma ω₁ T)⁻¹ * (N : ℝ) :=
      abs_of_nonneg (by positivity)
    have h2 : |(usfGamma ω₁ T)⁻¹ * S₀| ≤ (usfGamma ω₁ T)⁻¹ * (1 / |Real.sin (ω₁ * T)|) := by
      rw [abs_mul, abs_of_nonneg hγinv.le]
      exact mul_le_mul_of_nonneg_left hS₀ hγinv.le
    have h2N : (usfGamma ω₁ T)⁻¹ * (1 / |Real.sin (ω₁ * T)|) ≤
        (usfGamma ω₁ T)⁻¹ * (1 / |Real.sin (ω₁ * T)|) * (N : ℝ) :=
      le_mul_of_one_le_right (by positivity) hN_ge1
    have hR00_rhs : (usfGamma ω₁ T)⁻¹ * (1 + 1 / |Real.sin (ω₁ * T)|) * (N : ℝ) =
        (usfGamma ω₁ T)⁻¹ * (N : ℝ) +
          (usfGamma ω₁ T)⁻¹ * (1 / |Real.sin (ω₁ * T)|) * (N : ℝ) := by ring
    linarith
  have hosc := abs_cubic_oscillation_le N ω₁ φ₁ T hω
  have hosc_sq : |(N : ℝ) ^ 3 / 3 * S₀ - (N : ℝ) * S₂| ≤
      (1 / (2 * |Real.sin (ω₁ * T)|)) * (N : ℝ) ^ 3 +
        (1 / |Real.sin (ω₁ * T)| ^ 2 + 1 / (2 * |Real.sin (ω₁ * T)| ^ 2)) * (N : ℝ) ^ 2 := by
    have hpos1 : 0 ≤ 1 / (2 * |Real.sin (ω₁ * T)| ^ 2) := by positivity
    nlinarith
  have hprod_S : |S₀ * (N : ℝ) ^ 2 - S₀ * S₂| ≤
      (1 / |Real.sin (ω₁ * T)| + 2 / |Real.sin (ω₁ * T)| ^ 2) * (N : ℝ) ^ 2 := by
    have h1 : |S₀ * (N : ℝ) ^ 2| ≤ (1 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
      exact mul_le_mul_of_nonneg_right hS₀ (sq_nonneg (N : ℝ))
    have h2 : |S₀ * S₂| ≤ (2 / |Real.sin (ω₁ * T)| ^ 2) * (N : ℝ) ^ 2 := by
      rw [abs_mul]
      calc |S₀| * |S₂| ≤ (1 / |Real.sin (ω₁ * T)|) * ((2 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2) :=
            mul_le_mul hS₀ hS₂ (abs_nonneg _) (by positivity)
        _ = (2 / |Real.sin (ω₁ * T)| ^ 2) * (N : ℝ) ^ 2 := by ring
    have t := abs_sub (S₀ * (N : ℝ) ^ 2) (S₀ * S₂)
    linarith
  have hRE : |gramMatrixR a₁ ω₁ φ₁ T N 0 0 * E₁| ≤
      (usfGamma ω₁ T)⁻¹ * (1 + 1 / |Real.sin (ω₁ * T)|) * CE * (N : ℝ) ^ 2 := by
    rw [abs_mul]
    calc |gramMatrixR a₁ ω₁ φ₁ T N 0 0| * |E₁|
        ≤ ((usfGamma ω₁ T)⁻¹ * (1 + 1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) * (CE * (N : ℝ)) :=
          mul_le_mul hR00 hE₁ (abs_nonneg _) (by positivity)
      _ = (usfGamma ω₁ T)⁻¹ * (1 + 1 / |Real.sin (ω₁ * T)|) * CE * (N : ℝ) ^ 2 := by ring
  have hR01_sq : gramMatrixR a₁ ω₁ φ₁ T N 0 1 * gramMatrixR a₁ ω₁ φ₁ T N 1 0 ≤
      C₀₁ ^ 2 * (N : ℝ) ^ 2 := by
    rw [(gramMatrixR_isSymm a₁ ω₁ φ₁ T N).apply 0 1, ← sq, ← sq_abs]
    calc |gramMatrixR a₁ ω₁ φ₁ T N 0 1| ^ 2
        ≤ (C₀₁ * (N : ℝ)) ^ 2 := by gcongr; exact hR01_bound N
      _ = C₀₁ ^ 2 * (N : ℝ) ^ 2 := by ring
  have hadj_eq :
      (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 -
          (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 4 / 3 =
        (usfGamma ω₁ T)⁻¹ ^ 2 * (a₁ ^ 2 * T ^ 2) * (N : ℝ) ^ 3 +
          (usfGamma ω₁ T)⁻¹ ^ 2 * (a₁ ^ 2 * T ^ 2) * ((N : ℝ) ^ 3 / 3 * S₀ - (N : ℝ) * S₂) +
          (usfGamma ω₁ T)⁻¹ ^ 2 * (a₁ ^ 2 * T ^ 2) * (S₀ * (N : ℝ) ^ 2 - S₀ * S₂) +
          gramMatrixR a₁ ω₁ φ₁ T N 0 0 * E₁ -
          gramMatrixR a₁ ω₁ φ₁ T N 0 1 * gramMatrixR a₁ ω₁ φ₁ T N 1 0 := by
    have hadj : (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 =
        gramMatrixR a₁ ω₁ φ₁ T N 0 0 * gramMatrixR a₁ ω₁ φ₁ T N 1 1 -
          gramMatrixR a₁ ω₁ φ₁ T N 0 1 * gramMatrixR a₁ ω₁ φ₁ T N 1 0 := by
      rw [Matrix.adjugate_fin_three]; rfl
    have hR00_eq : gramMatrixR a₁ ω₁ φ₁ T N 0 0 = (usfGamma ω₁ T)⁻¹ * ((N : ℝ) + S₀) := by
      dsimp [S₀]; rw [gramMatrixR_0_0_eq_add_sum]; ring
    have hR11_eq : gramMatrixR a₁ ω₁ φ₁ T N 1 1 =
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * ((N : ℝ) ^ 3 / 3 + (N : ℝ) ^ 2 - S₂) + E₁ := by
      dsimp [E₁]; ring
    rw [hadj, hR00_eq, hR11_eq]
    ring
  rw [hadj_eq]
  have hγA : 0 ≤ (usfGamma ω₁ T)⁻¹ ^ 2 * (a₁ ^ 2 * T ^ 2) := by positivity
  have hb_osc := neg_le_of_abs_le hosc_sq
  have hb_prod := neg_le_of_abs_le hprod_S
  have hb_RE := neg_le_of_abs_le hRE
  have hmul_osc := mul_le_mul_of_nonneg_left hb_osc hγA
  have hmul_prod := mul_le_mul_of_nonneg_left hb_prod hγA
  linarith

/-- Disproof of the `o(N^3)` remainder claim in the third component of `\eqref{eq:Bound}`
(line 656 of `arXiv:2505.03098v1`): whenever `a_1 \ne 0`, `T \ne 0`, and
`|\sin(\omega_1 T)| > 1/2`, the difference
`[\mathrm{adj}(\mathbf{R}(N))]_{3,3} - \gamma^{-2} a_1^2 T^2 N^4 / 3` is not `o(N^3)`. -/
theorem adjugate_gramMatrixR_2_2_not_isLittleO_cube_of_sin_gt_half (a₁ ω₁ φ₁ T : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hsin : (1 / 2 : ℝ) < |Real.sin (ω₁ * T)|) :
    ¬ ((fun N : ℕ ↦
          (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 -
            (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 4 / 3) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 3)) := by
  intro ho
  have hs : 0 < |Real.sin (ω₁ * T)| := by linarith
  have hω : Real.sin (ω₁ * T) ≠ 0 := abs_pos.mp hs
  have hγinv : 0 < (usfGamma ω₁ T)⁻¹ := usfGamma_inv_pos_of_sin_ne_zero hω
  have hsin_fac : 0 < 1 - 1 / (2 * |Real.sin (ω₁ * T)|) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  let c : ℝ := (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 *
    (1 - 1 / (2 * |Real.sin (ω₁ * T)|))
  have hc : 0 < c := by
    dsimp [c]
    have ha2 : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha₁
    have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
    positivity
  obtain ⟨K, hK⟩ := adjugate_gramMatrixR_2_2_sub_lower_bound a₁ ω₁ φ₁ T ha₁ hT hsin
  have hlim := tendsto_div_of_isLittleO_pow 3 ho
  have hev_lt := hlim.eventually (Iio_mem_nhds (half_pos hc))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * |K| / c)
  obtain ⟨N, hN_lt, hN_ge⟩ := (hev_lt.and (Filter.eventually_ge_atTop (max N₀ 1))).exists
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hKN : K * (N : ℝ) ^ 2 ≤ (c / 2) * (N : ℝ) ^ 3 := by
    have h1 : 2 * |K| / c ≤ (N : ℝ) :=
      hN₀.trans (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN_ge))
    rw [div_le_iff₀ hc] at h1
    have hK_le : K ≤ (c / 2) * (N : ℝ) := by
      have habs := le_abs_self K
      linarith
    calc K * (N : ℝ) ^ 2 ≤ ((c / 2) * (N : ℝ)) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hK_le (sq_nonneg (N : ℝ))
      _ = (c / 2) * (N : ℝ) ^ 3 := by ring
  have hlow_num : (c / 2) * (N : ℝ) ^ 3 ≤
      (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 -
        (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 4 / 3 := by
    have hlb := hK N hN1
    dsimp [c] at hKN ⊢
    linarith
  have hlow_div : c / 2 ≤
      ((gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 -
        (usfGamma ω₁ T)⁻¹ ^ 2 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 4 / 3) / (N : ℝ) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hN_pos 3)]
    exact hlow_num
  linarith

/-- Concrete specialization of `adjugate_gramMatrixR_2_2_not_isLittleO_cube_of_sin_gt_half`
at the Section IV simulation parameters `a_1 = 1`, `\omega_1 = 0.63`, `\varphi_1 = 0`,
`T = 1` of `arXiv:2505.03098v1`, refuting the `o(N^3)` remainder in the third component
of `\eqref{eq:Bound}` (line 656). -/
theorem adjugate_gramMatrixR_2_2_not_isLittleO_cube :
    ¬ ((fun N : ℕ ↦
          (gramMatrixR 1 (63 / 100) 0 1 N).adjugate 2 2 -
            (usfGamma (63 / 100) 1)⁻¹ ^ 2 * 1 ^ 2 * 1 ^ 2 * (N : ℝ) ^ 4 / 3) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 3)) := by
  refine adjugate_gramMatrixR_2_2_not_isLittleO_cube_of_sin_gt_half 1 (63 / 100) 0 1
    one_ne_zero one_ne_zero ?_
  have hgt : (1 / 2 : ℝ) < Real.sin ((63 / 100 : ℝ) * 1) := by
    have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < (63 / 100 : ℝ) * 1)
    linarith
  exact lt_of_lt_of_le hgt (le_abs_self _)

end Papers.arxiv_2505_03098

end
