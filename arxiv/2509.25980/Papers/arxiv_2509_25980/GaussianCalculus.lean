module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25980.SingleGaussianBohm
public import Papers.arxiv_2509_25980.RiccatiODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gaussian Continuity Equation and Quadratic Quantum Hamilton–Jacobi Calculus

Formalization under standard Lean axioms of the Gaussian density time-derivative calculus,
continuity equation characterization, and quadratic Quantum Hamilton–Jacobi polynomial matching
from Bordyuh, Clevert, and Bertolini, *Exact Solutions to the Quantum Schrödinger Bridge Problem*
(`arXiv:2509.25980v1`, Appendix B, lines 724–837):

1. **Gaussian Continuity Equation and Time Derivative of `multivariateGaussianPDFReal`**:
   Jacobi determinant derivative `hasDerivAt_matrix_det`, determinant prefactor derivative
   `hasDerivAt_det_rpow_neg_half`, time derivative `hasDerivAt_multivariateGaussianPDFReal_time`
   of a time-dependent nondegenerate multivariate Gaussian density, affine Gaussian drift velocity
   `gaussianBridgeVelocity`, spatial divergence formula `eucDiv_multivariateGaussianPDFReal_smul`,
   the Gaussian continuity equation `gaussian_continuity_equation`, and the full `↔` affine
   velocity characterization `gaussian_continuity_equation_affine_iff`.
2. **Quadratic Phase Potential and Quantum Hamilton–Jacobi Polynomial Matching**:
   Quadratic phase ansatz `gaussianPhasePotential`, spatial gradient
   `eucGrad_gaussianPhasePotential`, velocity identification
   `eucGrad_gaussianPhasePotential_eq_gaussianBridgeVelocity`, squared gradient norm expansion
   `norm_sq_eucGrad_gaussianPhasePotential`, time derivative
   `hasDerivAt_gaussianPhasePotential_time`, symmetric quadratic-form uniqueness
   `eq_of_isSymm_of_inner_toEuclideanLin_eq`, and the necessary and sufficient polynomial matching
   equivalence `satisfiesQuantumHJ_gaussianPhasePotential_iff` reducing the Quantum Hamilton–Jacobi
   PDE to the 0th-, 1st-, and 2nd-order (Quantum Riccati) ODE system.

## Main declarations

* `Papers.arxiv_2509_25980.hasDerivAt_matrix_det`,
  `Papers.arxiv_2509_25980.hasDerivAt_det_rpow_neg_half`,
  `Papers.arxiv_2509_25980.gaussianDensityTimeDeriv`,
  `Papers.arxiv_2509_25980.hasDerivAt_multivariateGaussianPDFReal_time`,
  `Papers.arxiv_2509_25980.gaussianBridgeVelocity`,
  `Papers.arxiv_2509_25980.eucDiv_multivariateGaussianPDFReal_smul`,
  `Papers.arxiv_2509_25980.gaussian_continuity_equation`,
  `Papers.arxiv_2509_25980.gaussian_continuity_equation_affine_iff`.
* `Papers.arxiv_2509_25980.eq_of_isSymm_of_inner_toEuclideanLin_eq`,
  `Papers.arxiv_2509_25980.gaussianPhasePotential`,
  `Papers.arxiv_2509_25980.gaussianPhaseTimeDeriv`,
  `Papers.arxiv_2509_25980.eucGrad_gaussianPhasePotential`,
  `Papers.arxiv_2509_25980.eucGrad_gaussianPhasePotential_eq_gaussianBridgeVelocity`,
  `Papers.arxiv_2509_25980.norm_sq_eucGrad_gaussianPhasePotential`,
  `Papers.arxiv_2509_25980.hasDerivAt_gaussianPhasePotential_time`,
  `Papers.arxiv_2509_25980.satisfiesQuantumHJ_gaussianPhasePotential_iff`.

## Source correspondence

* `main_text_arxiv.tex`, Appendix B (`\label{app:proof_thorem}`,
  lines 724–837):
  * Lines 724–784: `hasDerivAt_matrix_det`, `hasDerivAt_det_rpow_neg_half`,
    `gaussianDensityTimeDeriv`, `hasDerivAt_multivariateGaussianPDFReal_time`,
    `gaussianBridgeVelocity`, `eucDiv_multivariateGaussianPDFReal_smul`,
    `gaussian_continuity_equation`, `gaussian_continuity_equation_affine_iff`.
  * Lines 785–837: `gaussianPhasePotential`,
    `eucGrad_gaussianPhasePotential`, `eucGrad_gaussianPhasePotential_eq_gaussianBridgeVelocity`,
    `norm_sq_eucGrad_gaussianPhasePotential`, `gaussianPhaseTimeDeriv`,
    `hasDerivAt_gaussianPhasePotential_time`, `satisfiesQuantumHJ_gaussianPhasePotential_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.Operator

namespace Papers.arxiv_2509_25980

variable {d : ℕ}

/-! ### 1. Gaussian Continuity Equation and Time Derivative of `multivariateGaussianPDFReal` -/

private lemma inner_toEuclideanLin_symm' {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  have hct : A.conjTranspose = A := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Aᵀ.toEuclideanLin u⟫ = ⟪u, A.toEuclideanLin u⟫ := by
  have hct : A.conjTranspose = Aᵀ := Matrix.conjTranspose_eq_transpose_of_trivial A
  rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_comm]

private lemma toEuclideanLin_mul_apply' (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_eq_zero_of_skew {Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hΨ : Ψᵀ = -Ψ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Ψ.toEuclideanLin u⟫ = 0 := by
  have hct : Ψ.conjTranspose = -Ψ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hΨ]
  have h1 : ⟪u, Ψ.toEuclideanLin u⟫ = -⟪u, Ψ.toEuclideanLin u⟫ := by
    calc
      ⟪u, Ψ.toEuclideanLin u⟫ = ⟪(LinearMap.adjoint Ψ.toEuclideanLin) u, u⟫ :=
        (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(-Ψ).toEuclideanLin u, u⟫ := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]
      _ = -⟪u, Ψ.toEuclideanLin u⟫ := by
        rw [map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm]
  linarith

private lemma isSymm_inv_of_posDef' {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian.inv

private lemma hasDerivAt_coord_euclidean
    {v : ℝ → EuclideanSpace ℝ (Fin d)} {v' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hv : HasDerivAt v v' t) (i : Fin d) :
    HasDerivAt (fun s ↦ v s i) (v' i) t := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v t)
  rw [EuclideanSpace.coe_proj] at hproj
  exact hproj.comp_hasDerivAt t hv

private lemma hasDerivAt_toEuclideanLin_apply
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {A' : Matrix (Fin d) (Fin d) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} {v' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (A s).toEuclideanLin (v s))
      (A'.toEuclideanLin (v t) + (A t).toEuclideanLin v') t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have hi (i : Fin d) : HasDerivAt (fun s : ℝ ↦ ((A s).toEuclideanLin (v s)) i)
      ((A'.toEuclideanLin (v t) + (A t).toEuclideanLin v') i) t := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin d, A s i j * v s j)
        (∑ j : Fin d, (A' i j * v t j + A t i j * v' j)) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hAij : HasDerivAt (fun s ↦ A s i j) (A' i j) t :=
        hasFDerivAtFilter_pi'.1 (hasFDerivAtFilter_pi'.1 hA i) j
      exact hAij.fun_mul (hasDerivAt_coord_euclidean hv j)
    refine hsum.congr_deriv ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have hpi : HasDerivAt (fun s : ℝ ↦ fun i : Fin d ↦ ((A s).toEuclideanLin (v s)) i)
      (fun i : Fin d ↦ (A'.toEuclideanLin (v t) + (A t).toEuclideanLin v') i) t := by
    refine hasFDerivAtFilter_pi'.2 fun i ↦ ?_
    exact (hi i).hasFDerivAtFilter
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-- Two real symmetric matrices inducing identical quadratic forms on
`EuclideanSpace ℝ (Fin d)` are equal. -/
theorem eq_of_isSymm_of_inner_toEuclideanLin_eq
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, A.toEuclideanLin u⟫ = ⟪u, B.toEuclideanLin u⟫) : A = B := by
  have hlin : A.toEuclideanLin = B.toEuclideanLin := by
    ext v i
    have hv : A.toEuclideanLin v = B.toEuclideanLin v := by
      apply ext_inner_left ℝ; intro u
      have huv := h (u + v); have hAu := h u; have hAv := h v
      have hexpA : ⟪u + v, A.toEuclideanLin (u + v)⟫ =
          ⟪u, A.toEuclideanLin u⟫ + ⟪v, A.toEuclideanLin v⟫ + 2 * ⟪u, A.toEuclideanLin v⟫ := by
        rw [LinearMap.map_add, inner_add_left, inner_add_right, inner_add_right,
          inner_toEuclideanLin_symm' hA v u, real_inner_comm (A.toEuclideanLin v) u]; ring
      have hexpB : ⟪u + v, B.toEuclideanLin (u + v)⟫ =
          ⟪u, B.toEuclideanLin u⟫ + ⟪v, B.toEuclideanLin v⟫ + 2 * ⟪u, B.toEuclideanLin v⟫ := by
        rw [LinearMap.map_add, inner_add_left, inner_add_right, inner_add_right,
          inner_toEuclideanLin_symm' hB v u, real_inner_comm (B.toEuclideanLin v) u]; ring
      linarith
    exact congrFun (congrArg (⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ))) hv) i
  exact Matrix.toEuclideanLin.injective hlin

/-- Jacobi's formula for the time derivative of the determinant of a differentiable matrix curve at
an invertible matrix: $\frac{\mathrm{d}}{\mathrm{d}t}\det \Sigma(t) =
(\det \Sigma(t))\,\mathrm{Tr}(\Sigma(t)^{-1}\dot{\Sigma}(t))$. -/
theorem hasDerivAt_matrix_det {Sig : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {dotSig : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hSig : HasDerivAt Sig dotSig t) (hUnit : IsUnit (Sig t).det) :
    HasDerivAt (fun s ↦ (Sig s).det) ((Sig t).det * ((Sig t)⁻¹ * dotSig).trace) t :=
  ((Matrix.differentiable_det (Sig t)).hasFDerivAt.comp_hasDerivAt t hSig).congr_deriv
    (Matrix.fderiv_det_apply hUnit dotSig)

/-- Time derivative of the Gaussian determinant prefactor $(\det \Sigma(t))^{-1/2}$:
$\frac{\mathrm{d}}{\mathrm{d}t} (\det \Sigma(t))^{-1/2} =
-\frac{1}{2} (\det \Sigma(t))^{-1/2} \mathrm{Tr}(\Sigma(t)^{-1}\dot{\Sigma}(t))$. -/
theorem hasDerivAt_det_rpow_neg_half {Sig : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {dotSig : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hSig : HasDerivAt Sig dotSig t) (hdet : 0 < (Sig t).det) :
    HasDerivAt (fun s ↦ (Sig s).det ^ (-(1 : ℝ) / 2))
      (-(1 / 2 : ℝ) * (Sig t).det ^ (-(1 : ℝ) / 2) * ((Sig t)⁻¹ * dotSig).trace) t := by
  have hD := hasDerivAt_matrix_det hSig (isUnit_iff_ne_zero.2 hdet.ne')
  refine (hD.rpow_const (Or.inl hdet.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hdet.ne' (-(1 : ℝ) / 2)]
  calc
    (Sig t).det * ((Sig t)⁻¹ * dotSig).trace * (-(1 : ℝ) / 2) *
        ((Sig t).det ^ (-(1 : ℝ) / 2) * ((Sig t).det)⁻¹)
      = (-(1 / 2 : ℝ) * (Sig t).det ^ (-(1 : ℝ) / 2) * ((Sig t)⁻¹ * dotSig).trace) *
          ((Sig t).det * ((Sig t).det)⁻¹) := by ring
    _ = -(1 / 2 : ℝ) * (Sig t).det ^ (-(1 : ℝ) / 2) * ((Sig t)⁻¹ * dotSig).trace := by
      rw [mul_inv_cancel₀ hdet.ne', mul_one]

/-- Time derivative expression $\partial_t p_t(x)$ of a nondegenerate multivariate Gaussian density
with mean $\mu(t)$ (derivative $\dot{\mu}(t)$) and covariance $\Sigma(t)$ (derivative
$\dot{\Sigma}(t)$). -/
def gaussianDensityTimeDeriv (μ dotMu : EuclideanSpace ℝ (Fin d))
    (Sig dotSig : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μ Sig x *
    (-(1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace + ⟪x - μ, Sig⁻¹.toEuclideanLin dotMu⟫ +
      (1 / 2 : ℝ) * ⟪x - μ, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin (x - μ)⟫)

/-- Definitional unfolding of `gaussianDensityTimeDeriv`. -/
theorem gaussianDensityTimeDeriv_def (μ dotMu : EuclideanSpace ℝ (Fin d))
    (Sig dotSig : Matrix (Fin d) (Fin d) ℝ) :
    gaussianDensityTimeDeriv μ dotMu Sig dotSig =
      fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal μ Sig x *
        (-(1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace + ⟪x - μ, Sig⁻¹.toEuclideanLin dotMu⟫ +
          (1 / 2 : ℝ) * ⟪x - μ, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin (x - μ)⟫) := by rfl

/-- Pointwise evaluation of `gaussianDensityTimeDeriv`. -/
@[simp, grind =]
theorem gaussianDensityTimeDeriv_apply (μ dotMu : EuclideanSpace ℝ (Fin d))
    (Sig dotSig : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensityTimeDeriv μ dotMu Sig dotSig x =
      TauCeti.Probability.multivariateGaussianPDFReal μ Sig x *
        (-(1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace + ⟪x - μ, Sig⁻¹.toEuclideanLin dotMu⟫ +
          (1 / 2 : ℝ) * ⟪x - μ, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin (x - μ)⟫) := by rfl

/-- Time derivative of a nondegenerate multivariate Gaussian density
$t \mapsto \mathcal{N}(x; \mu(t), \Sigma(t))$ along differentiable curves $\mu$ and $\Sigma$:
$\partial_t p_t(x) = p_t(x)\left[-\frac{1}{2}\mathrm{Tr}(\Sigma(t)^{-1}\dot{\Sigma}(t)) +
\langle x - \mu(t), \Sigma(t)^{-1}\dot{\mu}(t)\rangle +
\frac{1}{2}\langle x - \mu(t), \Sigma(t)^{-1}\dot{\Sigma}(t)\Sigma(t)^{-1}(x - \mu(t))\rangle
\right]$. -/
theorem hasDerivAt_multivariateGaussianPDFReal_time
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} {dotMu : EuclideanSpace ℝ (Fin d)}
    {Sig : ℝ → Matrix (Fin d) (Fin d) ℝ} {dotSig : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hμ : HasDerivAt μ dotMu t) (hSig : HasDerivAt Sig dotSig t)
    (hPos : (Sig t).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (Sig s) x)
      (gaussianDensityTimeDeriv (μ t) dotMu (Sig t) dotSig x) t := by
  have hfun : (fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (Sig s) x) =
      fun s ↦ ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Sig s).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-⟪x - μ s, (Sig s)⁻¹.toEuclideanLin (x - μ s)⟫ / 2) :=
    funext fun s ↦ congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (μ s) (Sig s)) x
  rw [hfun]
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2)
  have hpref : HasDerivAt (fun s ↦ c * (Sig s).det ^ (-(1 : ℝ) / 2))
      (c * (-(1 / 2 : ℝ) * (Sig t).det ^ (-(1 : ℝ) / 2) * ((Sig t)⁻¹ * dotSig).trace)) t :=
    (hasDerivAt_det_rpow_neg_half hSig hPos.det_pos).const_mul c
  have hsub : HasDerivAt (fun s ↦ x - μ s) (-dotMu) t :=
    ((hasDerivAt_const t x).sub hμ).congr_deriv (zero_sub dotMu)
  have hinv := hasDerivAt_matrix_inv hSig hPos.det_pos.ne'
  have hquad := hsub.inner ℝ (hasDerivAt_toEuclideanLin_apply hinv hsub)
  have hexp_arg : HasDerivAt (fun s ↦ -⟪x - μ s, (Sig s)⁻¹.toEuclideanLin (x - μ s)⟫ / 2)
      (⟪x - μ t, (Sig t)⁻¹.toEuclideanLin dotMu⟫ +
        (1 / 2 : ℝ) * ⟪x - μ t, ((Sig t)⁻¹ * dotSig * (Sig t)⁻¹).toEuclideanLin (x - μ t)⟫) t := by
    refine (hquad.neg.div_const (2 : ℝ)).congr_deriv ?_
    have h1 : ⟪-dotMu, (Sig t)⁻¹.toEuclideanLin (x - μ t)⟫ =
        -⟪x - μ t, (Sig t)⁻¹.toEuclideanLin dotMu⟫ := by
      rw [inner_neg_left, inner_toEuclideanLin_symm' (isSymm_inv_of_posDef' hPos), real_inner_comm]
    rw [h1, map_neg, inner_add_right, inner_neg_right, Matrix.neg_mul, Matrix.neg_mul,
      map_neg, LinearMap.neg_apply, inner_neg_right]; ring
  refine (hpref.fun_mul hexp_arg.exp).congr_deriv ?_
  rw [gaussianDensityTimeDeriv_apply,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (μ t) (Sig t)) x]
  dsimp only [c]; ring

/-- Affine Gaussian drift velocity field
$\mathbf{v}(x) = \dot{\mu} + \frac{1}{2}(\dot{\Sigma}\Sigma^{-1} + \Sigma\Psi)(x - \mu)$. -/
def gaussianBridgeVelocity (dotMu μ : EuclideanSpace ℝ (Fin d))
    (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  dotMu + (velocityLinearMatrix dotSig Sig Ψ).toEuclideanLin (x - μ)

/-- Definitional unfolding of `gaussianBridgeVelocity`. -/
theorem gaussianBridgeVelocity_def (dotMu μ : EuclideanSpace ℝ (Fin d))
    (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBridgeVelocity dotMu μ dotSig Sig Ψ =
      fun x ↦ dotMu + (velocityLinearMatrix dotSig Sig Ψ).toEuclideanLin (x - μ) := by rfl

/-- Pointwise evaluation of `gaussianBridgeVelocity`. -/
@[simp, grind =]
theorem gaussianBridgeVelocity_apply (dotMu μ : EuclideanSpace ℝ (Fin d))
    (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianBridgeVelocity dotMu μ dotSig Sig Ψ x =
      dotMu + (velocityLinearMatrix dotSig Sig Ψ).toEuclideanLin (x - μ) := by rfl

/-- `gaussianBridgeVelocity` is smooth of any order. -/
theorem contDiff_gaussianBridgeVelocity (dotMu μ : EuclideanSpace ℝ (Fin d))
    (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianBridgeVelocity dotMu μ dotSig Sig Ψ) := by
  have heq : gaussianBridgeVelocity dotMu μ dotSig Sig Ψ =
      fun x ↦ dotMu +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (velocityLinearMatrix dotSig Sig Ψ) (x - μ) := by
    ext x i; simp [gaussianBridgeVelocity_apply, Matrix.toEuclideanCLM_apply]
  rw [heq]
  exact contDiff_const.add
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (velocityLinearMatrix dotSig Sig Ψ)).contDiff.comp
      (contDiff_id.sub contDiff_const))

/-- Divergence of `gaussianBridgeVelocity` equals the trace of `velocityLinearMatrix`, which for
symmetric `Sig` and skew-symmetric `Ψ` is $\frac{1}{2}\mathrm{Tr}(\Sigma^{-1}\dot{\Sigma})$. -/
theorem eucDiv_gaussianBridgeVelocity (dotMu μ : EuclideanSpace ℝ (Fin d))
    {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.IsSymm) (hΨ : Ψᵀ = -Ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (gaussianBridgeVelocity dotMu μ dotSig Sig Ψ) x =
      (1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace := by
  have hadd : ∀ i : Fin d,
      eucPartial i (fun y ↦ (gaussianBridgeVelocity dotMu μ dotSig Sig Ψ y) i) x =
        eucPartial i
          (fun y ↦ ((velocityLinearMatrix dotSig Sig Ψ).toEuclideanLin (y - μ)) i) x :=
    fun i ↦ by
      simp only [gaussianBridgeVelocity_apply, PiLp.add_apply, eucPartial_apply, fderiv_const_add]
  have hdiv : eucDiv (gaussianBridgeVelocity dotMu μ dotSig Sig Ψ) x =
      eucDiv (fun y ↦ (velocityLinearMatrix dotSig Sig Ψ).toEuclideanLin (y - μ)) x := by
    simp only [eucDiv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hadd i
  rw [hdiv, eucDiv_toEuclideanLin_sub, trace_velocityLinearMatrix hSig hΨ]

/-- Spatial divergence formula for $p(x)\,\mathbf{v}(x)$ when $p = \mathcal{N}(\mu, \Sigma)$ is a
nondegenerate multivariate Gaussian density:
$\nabla \cdot (p(x)\,\mathbf{v}(x)) =
p(x)\left(\nabla \cdot \mathbf{v}(x) - \langle x - \mu, \Sigma^{-1}\mathbf{v}(x)\rangle\right)$. -/
theorem eucDiv_multivariateGaussianPDFReal_smul (μ : EuclideanSpace ℝ (Fin d))
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) :
    eucDiv (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal μ Sig y • v y) x =
      TauCeti.Probability.multivariateGaussianPDFReal μ Sig x *
        (eucDiv v x - ⟪x - μ, Sig⁻¹.toEuclideanLin (v x)⟫) := by
  have hp_diff : DifferentiableAt ℝ (TauCeti.Probability.multivariateGaussianPDFReal μ Sig) x :=
    differentiableAt_multivariateGaussianPDFReal μ Sig x
  have hv_coord : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦ by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt (x := v x)
    rw [EuclideanSpace.coe_proj] at hproj
    exact hproj.comp x hv
  rw [eucDiv_smul hp_diff hv_coord, eucGrad_multivariateGaussianPDFReal μ hSig x,
    inner_smul_left, RCLike.conj_to_real,
    ← inner_toEuclideanLin_symm' (isSymm_inv_of_posDef' hSig) (x - μ) (v x)]
  ring

/-- Inner product expansion for `gaussianBridgeVelocity` against $\Sigma^{-1}(x - \mu)$ when
$\Sigma$ is positive definite and $\Psi^\top = -\Psi$. -/
theorem inner_inv_gaussianBridgeVelocity (dotMu μ : EuclideanSpace ℝ (Fin d))
    {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (hΨ : Ψᵀ = -Ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x - μ, Sig⁻¹.toEuclideanLin (gaussianBridgeVelocity dotMu μ dotSig Sig Ψ x)⟫ =
      ⟪x - μ, Sig⁻¹.toEuclideanLin dotMu⟫ +
        (1 / 2 : ℝ) * ⟪x - μ, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin (x - μ)⟫ := by
  have hUnit : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSig.det_pos.ne'
  have hmul : Sig⁻¹ * velocityLinearMatrix dotSig Sig Ψ =
      (1 / 2 : ℝ) • (Sig⁻¹ * dotSig * Sig⁻¹ + Ψ) := by
    rw [velocityLinearMatrix_def, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc Sig⁻¹ dotSig,
      ← Matrix.mul_assoc Sig⁻¹ Sig Ψ, Matrix.nonsing_inv_mul Sig hUnit, Matrix.one_mul]
  rw [gaussianBridgeVelocity_apply, LinearMap.map_add, inner_add_right,
    toEuclideanLin_mul_apply', hmul, LinearEquiv.map_smul, LinearMap.smul_apply,
    inner_smul_right, LinearEquiv.map_add, LinearMap.add_apply, inner_add_right,
    inner_toEuclideanLin_eq_zero_of_skew hΨ (x - μ), add_zero]

/-- **Gaussian Continuity Equation**: for a positive-definite covariance $\Sigma$ and any
skew-symmetric rotational matrix $\Psi$ ($\Psi^\top = -\Psi$), the affine drift velocity field
`gaussianBridgeVelocity dotMu μ dotSig Sig Ψ` satisfies the continuity equation
$\partial_t p_t(x) + \nabla \cdot (p_t(x)\,\mathbf{v}(x, t)) = 0$ for all $x \in \mathbb{R}^d$. -/
theorem gaussian_continuity_equation (dotMu μ : EuclideanSpace ℝ (Fin d))
    {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (hΨ : Ψᵀ = -Ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensityTimeDeriv μ dotMu Sig dotSig x +
      eucDiv (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal μ Sig y •
        gaussianBridgeVelocity dotMu μ dotSig Sig Ψ y) x = 0 := by
  have hSigSymm : Sig.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSig.isHermitian
  have hv_diff : DifferentiableAt ℝ (gaussianBridgeVelocity dotMu μ dotSig Sig Ψ) x :=
    ((contDiff_gaussianBridgeVelocity dotMu μ dotSig Sig Ψ (n := 1)).contDiffAt (x := x))
      |>.differentiableAt one_ne_zero
  rw [eucDiv_multivariateGaussianPDFReal_smul μ hSig hv_diff,
    eucDiv_gaussianBridgeVelocity dotMu μ hSigSymm hΨ x,
    inner_inv_gaussianBridgeVelocity dotMu μ hSig hΨ x,
    gaussianDensityTimeDeriv_apply]
  ring

/-- **Affine Velocity Characterization of the Gaussian Continuity Equation**:
for positive-definite $\Sigma$ and symmetric $\dot{\Sigma}$, an affine velocity field
$\mathbf{v}(x) = b + A(x - \mu)$ satisfies the Gaussian continuity equation
$\partial_t p_t(x) + \nabla \cdot (p_t(x)\,\mathbf{v}(x)) = 0$ for all $x \in \mathbb{R}^d$ if and
only if $b = \dot{\mu}$ and $A = \frac{1}{2}(\dot{\Sigma}\Sigma^{-1} + \Sigma\Psi)$ for some
skew-symmetric matrix $\Psi$ ($\Psi^\top = -\Psi$). -/
theorem gaussian_continuity_equation_affine_iff (dotMu μ b : EuclideanSpace ℝ (Fin d))
    {dotSig Sig : Matrix (Fin d) (Fin d) ℝ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hSig : Sig.PosDef) (hdotSig : dotSig.IsSymm) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      gaussianDensityTimeDeriv μ dotMu Sig dotSig x +
        eucDiv (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal μ Sig y •
          (b + A.toEuclideanLin (y - μ))) x = 0) ↔
      b = dotMu ∧ ∃ Ψ : Matrix (Fin d) (Fin d) ℝ,
        Ψᵀ = -Ψ ∧ A = velocityLinearMatrix dotSig Sig Ψ := by
  constructor
  · intro hall
    have hUnit : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSig.det_pos.ne'
    let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ b + A.toEuclideanLin (y - μ)
    have hv_diff (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ v x := by
      have heq : v = fun y ↦ b + Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - μ) := by
        ext y i; simp [v, Matrix.toEuclideanCLM_apply]
      have hcd : ContDiff ℝ (1 : WithTop ℕ∞) v := by
        rw [heq]
        exact contDiff_const.add
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff.comp (contDiff_id.sub contDiff_const))
      exact (hcd.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hv_div (x : EuclideanSpace ℝ (Fin d)) : eucDiv v x = A.trace := by
      have hadd (i : Fin d) :
          eucPartial i (fun y ↦ v y i) x =
            eucPartial i (fun y ↦ (A.toEuclideanLin (y - μ)) i) x := by
        simp only [v, PiLp.add_apply, eucPartial_apply, fderiv_const_add]
      have hdiv : eucDiv v x = eucDiv (fun y ↦ A.toEuclideanLin (y - μ)) x := by
        simp only [eucDiv_apply]
        exact Finset.sum_congr rfl fun i _ ↦ hadd i
      rw [hdiv, eucDiv_toEuclideanLin_sub]
    let S : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (Sig⁻¹ * dotSig * Sig⁻¹)
    let B : Matrix (Fin d) (Fin d) ℝ := Sig⁻¹ * A
    have hpoly (u : EuclideanSpace ℝ (Fin d)) :
        (A.trace - (1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace) +
          ⟪u, Sig⁻¹.toEuclideanLin (dotMu - b)⟫ +
          (⟪u, S.toEuclideanLin u⟫ - ⟪u, B.toEuclideanLin u⟫) = 0 := by
      have hx := hall (μ + u)
      have hp_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal μ Sig (μ + u) :=
        TauCeti.Probability.multivariateGaussianPDFReal_pos hSig.det_pos μ (μ + u)
      rw [eucDiv_multivariateGaussianPDFReal_smul μ hSig (hv_diff (μ + u)),
        hv_div (μ + u), gaussianDensityTimeDeriv_apply] at hx
      have hfac :
          (-(1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace +
            ⟪μ + u - μ, Sig⁻¹.toEuclideanLin dotMu⟫ +
            (1 / 2 : ℝ) * ⟪μ + u - μ, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin (μ + u - μ)⟫) +
          (A.trace - ⟪μ + u - μ, Sig⁻¹.toEuclideanLin (v (μ + u))⟫) = 0 := by
        have hmul0 : TauCeti.Probability.multivariateGaussianPDFReal μ Sig (μ + u) *
            ((-(1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace +
              ⟪μ + u - μ, Sig⁻¹.toEuclideanLin dotMu⟫ +
              (1 / 2 : ℝ) * ⟪μ + u - μ, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin (μ + u - μ)⟫) +
            (A.trace - ⟪μ + u - μ, Sig⁻¹.toEuclideanLin (v (μ + u))⟫)) = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hp_pos.ne'
      simp only [v, add_sub_cancel_left] at hfac
      rw [LinearMap.map_add, inner_add_right, toEuclideanLin_mul_apply'] at hfac
      have hsub : ⟪u, Sig⁻¹.toEuclideanLin (dotMu - b)⟫ =
          ⟪u, Sig⁻¹.toEuclideanLin dotMu⟫ - ⟪u, Sig⁻¹.toEuclideanLin b⟫ := by
        rw [LinearMap.map_sub, inner_sub_right]
      have hS : ⟪u, S.toEuclideanLin u⟫ =
          (1 / 2 : ℝ) * ⟪u, (Sig⁻¹ * dotSig * Sig⁻¹).toEuclideanLin u⟫ := by
        simp only [S, LinearEquiv.map_smul, LinearMap.smul_apply, inner_smul_right]
      linarith
    have h0 : A.trace - (1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace = 0 := by simpa using hpoly 0
    have hw_zero : Sig⁻¹.toEuclideanLin (dotMu - b) = 0 := by
      have hpos := hpoly (Sig⁻¹.toEuclideanLin (dotMu - b))
      have hneg := hpoly (-Sig⁻¹.toEuclideanLin (dotMu - b))
      simp only [LinearMap.map_neg, inner_neg_left, inner_neg_right, neg_neg] at hneg
      exact inner_self_eq_zero.mp
        (by linarith : ⟪Sig⁻¹.toEuclideanLin (dotMu - b), Sig⁻¹.toEuclideanLin (dotMu - b)⟫ = 0)
    have hb : b = dotMu := by
      have h1 : dotMu - b = 0 := by
        have h2 := congrArg Sig.toEuclideanLin hw_zero
        rw [toEuclideanLin_mul_apply', Matrix.mul_nonsing_inv Sig hUnit, map_zero] at h2
        ext i
        simpa [Matrix.toLpLin_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h2
      exact (sub_eq_zero.mp h1).symm
    have hquad (u : EuclideanSpace ℝ (Fin d)) :
        ⟪u, ((1 / 2 : ℝ) • (B + Bᵀ)).toEuclideanLin u⟫ = ⟪u, S.toEuclideanLin u⟫ := by
      have hu := hpoly u
      rw [h0, hw_zero, inner_zero_right, zero_add, zero_add] at hu
      rw [LinearEquiv.map_smul, LinearMap.smul_apply, inner_smul_right,
        LinearEquiv.map_add, LinearMap.add_apply, inner_add_right,
        inner_toEuclideanLin_transpose B u]
      linarith
    have hSymmB : ((1 / 2 : ℝ) • (B + Bᵀ)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_transpose, add_comm]
    have hSymmS : S.IsSymm := by
      have hSiginvSymm : Sig⁻¹.IsSymm := isSymm_inv_of_posDef' hSig
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hSiginvSymm.eq, hdotSig.eq, ← Matrix.mul_assoc]
    have hsymm_eq : (1 / 2 : ℝ) • (B + Bᵀ) = S :=
      eq_of_isSymm_of_inner_toEuclideanLin_eq hSymmB hSymmS hquad
    refine ⟨hb, B - Bᵀ, ?_, ?_⟩
    · rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    · have hB_eq : S + (1 / 2 : ℝ) • (B - Bᵀ) = B := by
        rw [← hsymm_eq]; ext i j; simp; ring
      have hSigS : Sig * S = (1 / 2 : ℝ) • (dotSig * Sig⁻¹) := by
        change Sig * ((1 / 2 : ℝ) • (Sig⁻¹ * dotSig * Sig⁻¹)) = (1 / 2 : ℝ) • (dotSig * Sig⁻¹)
        rw [Matrix.mul_smul, ← Matrix.mul_assoc Sig (Sig⁻¹ * dotSig) Sig⁻¹,
          ← Matrix.mul_assoc Sig Sig⁻¹ dotSig, Matrix.mul_nonsing_inv Sig hUnit, Matrix.one_mul]
      calc
        A = (Sig * Sig⁻¹) * A := by rw [Matrix.mul_nonsing_inv Sig hUnit, Matrix.one_mul]
        _ = Sig * B := by rw [Matrix.mul_assoc]
        _ = Sig * (S + (1 / 2 : ℝ) • (B - Bᵀ)) := by rw [hB_eq]
        _ = (1 / 2 : ℝ) • (dotSig * Sig⁻¹) + (1 / 2 : ℝ) • (Sig * (B - Bᵀ)) := by
          rw [Matrix.mul_add, hSigS, Matrix.mul_smul]
        _ = velocityLinearMatrix dotSig Sig (B - Bᵀ) := by
          rw [velocityLinearMatrix_def, smul_add]
  · rintro ⟨rfl, Ψ, hΨ, rfl⟩ x
    exact gaussian_continuity_equation b μ hSig hΨ x

/-! ### 2. Quadratic Phase Potential $S(x, t)$ and Quantum Hamilton–Jacobi Equation -/

/-- Quadratic Hamilton–Jacobi phase ansatz
$S(x) = \frac{1}{4}\langle x - \mu, C(x - \mu)\rangle + \langle \dot{\mu}, x - \mu\rangle + f$. -/
def gaussianPhasePotential (μ dotMu : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (f : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 4 : ℝ) * ⟪x - μ, C.toEuclideanLin (x - μ)⟫ + ⟪dotMu, x - μ⟫ + f

/-- Definitional unfolding of `gaussianPhasePotential`. -/
theorem gaussianPhasePotential_def (μ dotMu : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (f : ℝ) :
    gaussianPhasePotential μ dotMu C f =
      fun x ↦ (1 / 4 : ℝ) * ⟪x - μ, C.toEuclideanLin (x - μ)⟫ + ⟪dotMu, x - μ⟫ + f := by rfl

/-- Pointwise evaluation of `gaussianPhasePotential`. -/
@[simp, grind =]
theorem gaussianPhasePotential_apply (μ dotMu : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (f : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPhasePotential μ dotMu C f x =
      (1 / 4 : ℝ) * ⟪x - μ, C.toEuclideanLin (x - μ)⟫ + ⟪dotMu, x - μ⟫ + f := by rfl

/-- `gaussianPhasePotential` is smooth of any order. -/
theorem contDiff_gaussianPhasePotential (μ dotMu : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (f : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianPhasePotential μ dotMu C f) := by
  have heq : gaussianPhasePotential μ dotMu C f =
      fun x ↦ (1 / 4 : ℝ) *
        ⟪x - μ, Matrix.toEuclideanCLM (𝕜 := ℝ) C (x - μ)⟫ + ⟪dotMu, x - μ⟫ + f := by
    ext x; simp [gaussianPhasePotential_apply, Matrix.toEuclideanCLM_apply]
  rw [heq]
  have hsub : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ) :=
    contDiff_id.sub contDiff_const
  have hquad : ContDiff ℝ n
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - μ, Matrix.toEuclideanCLM (𝕜 := ℝ) C (x - μ)⟫) :=
    hsub.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).contDiff.comp hsub)
  have hlin : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪dotMu, x - μ⟫) :=
    contDiff_const.inner ℝ hsub
  exact ((contDiff_const.mul hquad).add hlin).add contDiff_const

/-- Spatial gradient of the quadratic phase ansatz `gaussianPhasePotential` when $C$ is symmetric:
$\nabla S(x) = \dot{\mu} + \frac{1}{2} C(x - \mu)$. -/
theorem eucGrad_gaussianPhasePotential (μ dotMu : EuclideanSpace ℝ (Fin d))
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm) (f : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (gaussianPhasePotential μ dotMu C f) x =
      dotMu + (1 / 2 : ℝ) • C.toEuclideanLin (x - μ) := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := (hasFDerivAt_id x).sub_const μ
  have hCLM : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ C.toEuclideanLin (y - μ))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).hasFDerivAt (x := x - μ)
    have heq : ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) C) = fun y ↦ C.toEuclideanLin y :=
      funext fun y ↦ Matrix.toEuclideanCLM_apply C y
    rw [heq] at h
    exact h.comp x hsub
  have hquad := (hsub.inner ℝ hCLM).const_mul (1 / 4 : ℝ)
  have hlin := (hasFDerivAt_const dotMu x).inner ℝ hsub
  have htot : HasFDerivAt (gaussianPhasePotential μ dotMu C f) _ x :=
    (hquad.add hlin).add (hasFDerivAt_const f x)
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, htot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply, smul_eq_mul, add_zero,
    inner_zero_left]
  rw [inner_toEuclideanLin_symm' hC (x - μ) v, real_inner_comm (C.toEuclideanLin (x - μ)) v,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- When $C = \dot{\Sigma}\Sigma^{-1} - \Sigma\Psi$ (`phaseQuadraticMatrix dotSig Sig Ψ`) is
symmetric, the gradient of `gaussianPhasePotential` coincides with the Gaussian continuity drift
velocity `gaussianBridgeVelocity dotMu μ dotSig Sig (-Ψ)`. -/
theorem eucGrad_gaussianPhasePotential_eq_gaussianBridgeVelocity
    (μ dotMu : EuclideanSpace ℝ (Fin d)) {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hC : (phaseQuadraticMatrix dotSig Sig Ψ).IsSymm) (f : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (gaussianPhasePotential μ dotMu (phaseQuadraticMatrix dotSig Sig Ψ) f) x =
      gaussianBridgeVelocity dotMu μ dotSig Sig (-Ψ) x := by
  rw [eucGrad_gaussianPhasePotential μ dotMu hC f x, gaussianBridgeVelocity_apply,
    ← LinearMap.smul_apply, ← LinearEquiv.map_smul]
  congr 2
  rw [phaseQuadraticMatrix_def, velocityLinearMatrix_def, Matrix.mul_neg, sub_eq_add_neg]

/-- Squared gradient norm expansion for `gaussianPhasePotential` when $C$ is symmetric:
$\|\nabla S(x)\|^2 = \frac{1}{4}\langle x - \mu, C^2(x - \mu)\rangle +
\langle x - \mu, C\dot{\mu}\rangle + \|\dot{\mu}\|^2$. -/
theorem norm_sq_eucGrad_gaussianPhasePotential (μ dotMu : EuclideanSpace ℝ (Fin d))
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm) (f : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖eucGrad (gaussianPhasePotential μ dotMu C f) x‖ ^ 2 =
      (1 / 4 : ℝ) * ⟪x - μ, (C ^ 2).toEuclideanLin (x - μ)⟫ +
        ⟪x - μ, C.toEuclideanLin dotMu⟫ + ‖dotMu‖ ^ 2 := by
  rw [eucGrad_gaussianPhasePotential μ dotMu hC f x, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    real_inner_comm dotMu (C.toEuclideanLin (x - μ)),
    real_inner_comm (C.toEuclideanLin (x - μ)) dotMu,
    ← inner_toEuclideanLin_symm' hC (x - μ) dotMu,
    ← inner_toEuclideanLin_symm' hC (x - μ) (C.toEuclideanLin (x - μ)),
    toEuclideanLin_mul_apply', ← sq]
  ring

/-- Time derivative expression $\partial_t S(x, t)$ of the quadratic phase ansatz
`gaussianPhasePotential`. -/
def gaussianPhaseTimeDeriv (μ dotMu ddotMu : EuclideanSpace ℝ (Fin d))
    (C dotC : Matrix (Fin d) (Fin d) ℝ) (dotf : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 4 : ℝ) * ⟪x - μ, dotC.toEuclideanLin (x - μ)⟫ -
    (1 / 2 : ℝ) * ⟪x - μ, C.toEuclideanLin dotMu⟫ +
    ⟪ddotMu, x - μ⟫ - ‖dotMu‖ ^ 2 + dotf

/-- Definitional unfolding of `gaussianPhaseTimeDeriv`. -/
theorem gaussianPhaseTimeDeriv_def (μ dotMu ddotMu : EuclideanSpace ℝ (Fin d))
    (C dotC : Matrix (Fin d) (Fin d) ℝ) (dotf : ℝ) :
    gaussianPhaseTimeDeriv μ dotMu ddotMu C dotC dotf =
      fun x ↦ (1 / 4 : ℝ) * ⟪x - μ, dotC.toEuclideanLin (x - μ)⟫ -
        (1 / 2 : ℝ) * ⟪x - μ, C.toEuclideanLin dotMu⟫ +
        ⟪ddotMu, x - μ⟫ - ‖dotMu‖ ^ 2 + dotf := by rfl

/-- Pointwise evaluation of `gaussianPhaseTimeDeriv`. -/
@[simp, grind =]
theorem gaussianPhaseTimeDeriv_apply (μ dotMu ddotMu : EuclideanSpace ℝ (Fin d))
    (C dotC : Matrix (Fin d) (Fin d) ℝ) (dotf : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPhaseTimeDeriv μ dotMu ddotMu C dotC dotf x =
      (1 / 4 : ℝ) * ⟪x - μ, dotC.toEuclideanLin (x - μ)⟫ -
        (1 / 2 : ℝ) * ⟪x - μ, C.toEuclideanLin dotMu⟫ +
        ⟪ddotMu, x - μ⟫ - ‖dotMu‖ ^ 2 + dotf := by rfl

/-- Time derivative of $t \mapsto S(x, t) =
\mathrm{gaussianPhasePotential}\;\mu(t)\;\dot{\mu}(t)\;C(t)\;f(t)\;x$ along differentiable curves
$\mu$, $\dot{\mu}$, $C$, and $f$ when $C(t)$ is symmetric:
$\partial_t S(x, t) = \frac{1}{4}\langle x - \mu(t), \dot{C}(t)(x - \mu(t))\rangle -
\frac{1}{2}\langle x - \mu(t), C(t)\dot{\mu}(t)\rangle + \langle \ddot{\mu}(t), x - \mu(t)\rangle -
\|\dot{\mu}(t)\|^2 + \dot{f}(t)$. -/
theorem hasDerivAt_gaussianPhasePotential_time
    {μ dotMu : ℝ → EuclideanSpace ℝ (Fin d)} {ddotMu : EuclideanSpace ℝ (Fin d)}
    {C : ℝ → Matrix (Fin d) (Fin d) ℝ} {dotC : Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → ℝ} {dotf t : ℝ}
    (hμ : HasDerivAt μ (dotMu t) t) (hdotMu : HasDerivAt dotMu ddotMu t)
    (hC : HasDerivAt C dotC t) (hf : HasDerivAt f dotf t)
    (hCSymm : (C t).IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s ↦ gaussianPhasePotential (μ s) (dotMu s) (C s) (f s) x)
      (gaussianPhaseTimeDeriv (μ t) (dotMu t) ddotMu (C t) dotC dotf x) t := by
  have hfun : (fun s ↦ gaussianPhasePotential (μ s) (dotMu s) (C s) (f s) x) =
      fun s ↦ (1 / 4 : ℝ) * ⟪x - μ s, (C s).toEuclideanLin (x - μ s)⟫ +
        ⟪dotMu s, x - μ s⟫ + f s :=
    funext fun s ↦ gaussianPhasePotential_apply (μ s) (dotMu s) (C s) (f s) x
  rw [hfun]
  have hsub : HasDerivAt (fun s ↦ x - μ s) (-dotMu t) t :=
    ((hasDerivAt_const t x).sub hμ).congr_deriv (zero_sub (dotMu t))
  have hClin := hasDerivAt_toEuclideanLin_apply hC hsub
  have hquad := (hsub.inner ℝ hClin).const_mul (1 / 4 : ℝ)
  have hlin := hdotMu.inner ℝ hsub
  refine ((hquad.add hlin).add hf).congr_deriv ?_
  have h1 : ⟪-dotMu t, (C t).toEuclideanLin (x - μ t)⟫ =
      -⟪x - μ t, (C t).toEuclideanLin (dotMu t)⟫ := by
    rw [inner_neg_left, inner_toEuclideanLin_symm' hCSymm, real_inner_comm]
  rw [gaussianPhaseTimeDeriv_apply, h1, map_neg, inner_add_right, inner_neg_right,
    inner_neg_right, real_inner_self_eq_norm_sq]
  ring

/-- **Quantum Hamilton–Jacobi Polynomial Matching Equivalence**:
for symmetric $C$, symmetric $\dot{C}$, and positive-definite $\Sigma$, the quadratic phase
potential `gaussianPhasePotential μ dotMu C f` with time derivative
`gaussianPhaseTimeDeriv μ dotMu ddotMu C dotC dotf` satisfies the Quantum Hamilton–Jacobi Equation
$\partial_t S(x) + \frac{1}{2}\|\nabla S(x)\|^2 = -Q(x)$ for all $x \in \mathbb{R}^d$ if and only
if the 0th-, 1st-, and 2nd-order coefficient equations hold simultaneously:
- 0th-order: $\dot{f} - \frac{1}{2}\|\dot{\mu}\|^2 = -\beta^2 \mathrm{Tr}(\Sigma^{-1})$,
- 1st-order: $\ddot{\mu} = 0$,
- 2nd-order (Quantum Riccati Equation): $\dot{C} + \frac{1}{2} C^2 = 2\beta^2 (\Sigma^{-1})^2$. -/
theorem satisfiesQuantumHJ_gaussianPhasePotential_iff (β : ℝ)
    (μ dotMu ddotMu : EuclideanSpace ℝ (Fin d)) {C dotC Sig : Matrix (Fin d) (Fin d) ℝ}
    (f dotf : ℝ) (hC : C.IsSymm) (hdotC : dotC.IsSymm) (hSig : Sig.PosDef) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      SatisfiesQuantumHJ β (TauCeti.Probability.multivariateGaussianPDFReal μ Sig)
        (gaussianPhaseTimeDeriv μ dotMu ddotMu C dotC dotf)
        (gaussianPhasePotential μ dotMu C f) x) ↔
      (dotf - (1 / 2 : ℝ) * ‖dotMu‖ ^ 2 = -β ^ 2 * Sig⁻¹.trace ∧ ddotMu = 0 ∧
        dotC + (1 / 2 : ℝ) • (C ^ 2) = (2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2)) := by
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      SatisfiesQuantumHJ β (TauCeti.Probability.multivariateGaussianPDFReal μ Sig)
        (gaussianPhaseTimeDeriv μ dotMu ddotMu C dotC dotf)
        (gaussianPhasePotential μ dotMu C f) x ↔
      (1 / 4 : ℝ) * ⟪x - μ, (dotC + (1 / 2 : ℝ) • (C ^ 2)).toEuclideanLin (x - μ)⟫ +
        ⟪ddotMu, x - μ⟫ + (dotf - (1 / 2 : ℝ) * ‖dotMu‖ ^ 2) =
      -β ^ 2 * Sig⁻¹.trace +
        (1 / 4 : ℝ) * ⟪x - μ, ((2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2)).toEuclideanLin (x - μ)⟫ := by
    rw [satisfiesQuantumHJ_iff, gaussianPhaseTimeDeriv_apply,
      norm_sq_eucGrad_gaussianPhasePotential μ dotMu hC f x,
      bohmPotential_multivariateGaussianPDFReal β μ hSig x, gaussianBohmPotential_apply,
      LinearEquiv.map_add, LinearMap.add_apply, inner_add_right,
      LinearEquiv.map_smul, LinearMap.smul_apply, inner_smul_right,
      LinearEquiv.map_smul, LinearMap.smul_apply, inner_smul_right]
    constructor <;> intro h <;> linarith
  constructor
  · intro hall
    have hpoly (u : EuclideanSpace ℝ (Fin d)) :
        (1 / 4 : ℝ) * ⟪u, (dotC + (1 / 2 : ℝ) • (C ^ 2)).toEuclideanLin u⟫ +
          ⟪ddotMu, u⟫ + (dotf - (1 / 2 : ℝ) * ‖dotMu‖ ^ 2) =
        -β ^ 2 * Sig⁻¹.trace +
          (1 / 4 : ℝ) * ⟪u, ((2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2)).toEuclideanLin u⟫ := by
      simpa [add_sub_cancel_left] using (hpoint (μ + u)).mp (hall (μ + u))
    have h0 : dotf - (1 / 2 : ℝ) * ‖dotMu‖ ^ 2 = -β ^ 2 * Sig⁻¹.trace := by simpa using hpoly 0
    have h1 : ddotMu = 0 := by
      have hpos := hpoly ddotMu; have hneg := hpoly (-ddotMu)
      simp only [LinearMap.map_neg, inner_neg_left, inner_neg_right, neg_neg] at hneg
      exact inner_self_eq_zero.mp (by linarith : ⟪ddotMu, ddotMu⟫ = 0)
    have h2 : dotC + (1 / 2 : ℝ) • (C ^ 2) = (2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2) := by
      have hC2Symm : (C ^ 2).IsSymm := by rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hC.eq]
      have hSiginv2Symm : (Sig⁻¹ ^ 2).IsSymm := by
        rw [Matrix.IsSymm, sq, Matrix.transpose_mul, (isSymm_inv_of_posDef' hSig).eq]
      apply eq_of_isSymm_of_inner_toEuclideanLin_eq
        (hdotC.add (hC2Symm.smul (1 / 2 : ℝ))) (hSiginv2Symm.smul (2 * β ^ 2 : ℝ))
      intro u; have hu := hpoly u; rw [h0, h1, inner_zero_left] at hu; linarith
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ x; rw [hpoint x, h0, h1, h2, inner_zero_left]; ring

end Papers.arxiv_2509_25980
