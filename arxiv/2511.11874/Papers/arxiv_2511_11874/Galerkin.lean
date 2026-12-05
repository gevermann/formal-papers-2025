module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.GalerkinCells

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Effective Galerkin Properties and Macroscopic Pressure PDE

This module formalizes under standard Lean axioms the effective Galerkin tensors, variational
identities, and macroscopic pressure PDE derivation of `arXiv:2511.11874`:

1. **Effective Galerkin tensors and couplings**: `galerkinBeta`, `galerkinAlphaTensor`,
   `galerkinAlphaCross`, `galerkinAlphaBarCross`, `galerkinGammaBar`, `galerkinGammaBarVec`,
   `galerkinGammaTilde`, `galerkinGammaTildeVec`, `galerkinGamma`, `galerkinGammaVec`, and
   `galerkinMacroForce`.
2. **RVE variational identities and positivity**: frozen macroscopic RVE integral identities
   (`galerkin_rve_variational_1_eq`, `galerkin_rve_variational_2_eq`), symmetry and positive
   semidefiniteness of quadratic forms (`galerkinBeta_quadratic_nonneg`,
   `galerkinAlphaTensor_quadratic_nonneg`), buoyancy-cell cancellation, and cross-term skew
   cancellation (`galerkin_cross_term_skew_cancellation`).
3. **Strong macroscopic pressure PDE**: `galerkinMacroPressureOp`,
   `IsGalerkinMacroPressureSolOn`, and `galerkin_weak_to_strong_macro_eq`.

## Main declarations

* `Papers.arxiv_2511_11874.galerkinBeta`, `Papers.arxiv_2511_11874.galerkinAlphaTensor`,
  `Papers.arxiv_2511_11874.galerkinAlphaCross`, `Papers.arxiv_2511_11874.galerkinAlphaBarCross`,
  `Papers.arxiv_2511_11874.galerkinGammaBar`, `Papers.arxiv_2511_11874.galerkinGammaBarVec`,
  `Papers.arxiv_2511_11874.galerkinGammaTilde`, `Papers.arxiv_2511_11874.galerkinGammaTildeVec`,
  `Papers.arxiv_2511_11874.galerkinGamma`, `Papers.arxiv_2511_11874.galerkinGammaVec`,
  `Papers.arxiv_2511_11874.galerkinMacroForce`.
* `Papers.arxiv_2511_11874.galerkin_rve_variational_1_eq`,
  `Papers.arxiv_2511_11874.galerkin_rve_variational_2_eq`,
  `Papers.arxiv_2511_11874.galerkinBeta_quadratic_nonneg`,
  `Papers.arxiv_2511_11874.galerkinAlphaTensor_quadratic_nonneg`,
  `Papers.arxiv_2511_11874.galerkin_cross_term_skew_cancellation`.
* `Papers.arxiv_2511_11874.galerkinMacroPressureOp`,
  `Papers.arxiv_2511_11874.IsGalerkinMacroPressureSolOn`,
  `Papers.arxiv_2511_11874.galerkin_weak_to_strong_macro_eq`.

## Source correspondence

* `paper6.tex`, lines 324–329 and 378–434:
  all effective coefficients, RVE identities, quadratic positivity, cancellation theorems, and
  weak-to-strong macroscopic pressure derivation.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

section MacroscopicPressure

variable {d N_p N_c : ℕ}

/-- Normalized zero-th-order pressure coupling coefficient
$\beta_{ij} = |R_\omega|^{-1} \int_{R_\omega} \lambda(c, x) \langle \nabla \phi_i^p,
\nabla \phi_j^p \rangle$. -/
def galerkinBeta (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) : ℝ :=
  (volume.real R_ω)⁻¹ * ∫ x in R_ω, lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ

/-- Evaluation formula for `galerkinBeta`. -/
@[simp, grind =]
theorem galerkinBeta_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) :
    galerkinBeta R_ω lam c φP i j =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinBeta_apply`. -/
alias galerkinBeta_def := galerkinBeta_apply

/-- Normalized effective diffusivity tensor $\alpha_{ij}^{nm} = |R_\omega|^{-1} \int_{R_\omega}
\lambda(c, x) \langle \nabla \phi_i^{p,m}, \nabla \phi_j^{p,n} \rangle$. -/
def galerkinAlphaTensor (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (n m : Fin d) : ℝ :=
  (volume.real R_ω)⁻¹ *
    ∫ x in R_ω, lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ

/-- Evaluation formula for `galerkinAlphaTensor`. -/
@[simp, grind =]
theorem galerkinAlphaTensor_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (n m : Fin d) :
    galerkinAlphaTensor R_ω lam c φPGrad i j n m =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinAlphaTensor_apply`. -/
alias galerkinAlphaTensor_def := galerkinAlphaTensor_apply

/-- Normalized gradient-average cross-coupling vector $\alpha_{ij}^m = |R_\omega|^{-1}
\int_{R_\omega} \lambda(c, x) \langle \nabla \phi_i^{p,m}, \nabla \phi_j^p \rangle$. -/
def galerkinAlphaCross (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (m : Fin d) : ℝ :=
  (volume.real R_ω)⁻¹ * ∫ x in R_ω, lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φP j) x⟫_ℝ

/-- Evaluation formula for `galerkinAlphaCross`. -/
@[simp, grind =]
theorem galerkinAlphaCross_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (m : Fin d) :
    galerkinAlphaCross R_ω lam c φP φPGrad i j m =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φP j) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinAlphaCross_apply`. -/
alias galerkinAlphaCross_def := galerkinAlphaCross_apply

/-- Normalized average-gradient cross-coupling vector $\overline{\alpha}_{ij}^n = |R_\omega|^{-1}
\int_{R_\omega} \lambda(c, x) \langle \nabla \phi_i^p, \nabla \phi_j^{p,n} \rangle$. -/
def galerkinAlphaBarCross (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (n : Fin d) : ℝ :=
  (volume.real R_ω)⁻¹ * ∫ x in R_ω, lam (c x) x * ⟪gradient (φP i) x, gradient (φPGrad j n) x⟫_ℝ

/-- Evaluation formula for `galerkinAlphaBarCross`. -/
@[simp, grind =]
theorem galerkinAlphaBarCross_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (n : Fin d) :
    galerkinAlphaBarCross R_ω lam c φP φPGrad i j n =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * ⟪gradient (φP i) x, gradient (φPGrad j n) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinAlphaBarCross_apply`. -/
alias galerkinAlphaBarCross_def := galerkinAlphaBarCross_apply

/-- Normalized scalar concentration-to-pressure diffusion coupling $\overline{\gamma}_{ij} =
|R_\omega|^{-1} \int_{R_\omega} \lambda(c, x) \langle \nabla \phi_i^{pc}, \nabla \phi_j^p \rangle$.
-/
def galerkinGammaBar (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_c) (j : Fin N_p) : ℝ :=
  (volume.real R_ω)⁻¹ * ∫ x in R_ω, lam (c x) x * ⟪gradient (φPC i) x, gradient (φP j) x⟫_ℝ

/-- Evaluation formula for `galerkinGammaBar`. -/
@[simp, grind =]
theorem galerkinGammaBar_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_c) (j : Fin N_p) :
    galerkinGammaBar R_ω lam c φPC φP i j =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * ⟪gradient (φPC i) x, gradient (φP j) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinGammaBar_apply`. -/
alias galerkinGammaBar_def := galerkinGammaBar_apply

/-- Normalized vector concentration-to-pressure diffusion coupling $\overline{\gamma}_{ij}^n =
|R_\omega|^{-1} \int_{R_\omega} \lambda(c, x) \langle \nabla \phi_i^{pc},
\nabla \phi_j^{p,n} \rangle$. -/
def galerkinGammaBarVec (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_c) (j : Fin N_p) (n : Fin d) : ℝ :=
  (volume.real R_ω)⁻¹ * ∫ x in R_ω, lam (c x) x * ⟪gradient (φPC i) x, gradient (φPGrad j n) x⟫_ℝ

/-- Evaluation formula for `galerkinGammaBarVec`. -/
@[simp, grind =]
theorem galerkinGammaBarVec_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_c) (j : Fin N_p) (n : Fin d) :
    galerkinGammaBarVec R_ω lam c φPC φPGrad i j n =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * ⟪gradient (φPC i) x, gradient (φPGrad j n) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinGammaBarVec_apply`. -/
alias galerkinGammaBarVec_def := galerkinGammaBarVec_apply

/-- Normalized scalar buoyancy coupling $\tilde{\gamma}_{ij} = |R_\omega|^{-1} \int_{R_\omega}
\lambda(c, x) \phi_i^c \langle e_1, \nabla \phi_j^p \rangle$. -/
def galerkinGammaTilde [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_c) (j : Fin N_p) : ℝ :=
  (volume.real R_ω)⁻¹ * ∫ x in R_ω, lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φP j) x⟫_ℝ

/-- Evaluation formula for `galerkinGammaTilde`. -/
@[simp, grind =]
theorem galerkinGammaTilde_apply [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_c) (j : Fin N_p) :
    galerkinGammaTilde R_ω lam c φC φP i j =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φP j) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinGammaTilde_apply`. -/
alias galerkinGammaTilde_def := galerkinGammaTilde_apply

/-- Normalized vector buoyancy coupling $\tilde{\gamma}_{ij}^n = |R_\omega|^{-1} \int_{R_\omega}
\lambda(c, x) \phi_i^c \langle e_1, \nabla \phi_j^{p,n} \rangle$. -/
def galerkinGammaTildeVec [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_c) (j : Fin N_p) (n : Fin d) : ℝ :=
  (volume.real R_ω)⁻¹ *
    ∫ x in R_ω, lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ

/-- Evaluation formula for `galerkinGammaTildeVec`. -/
@[simp, grind =]
theorem galerkinGammaTildeVec_apply [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_c) (j : Fin N_p) (n : Fin d) :
    galerkinGammaTildeVec R_ω lam c φC φPGrad i j n =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ := rfl

/-- Definitional alias for `galerkinGammaTildeVec_apply`. -/
alias galerkinGammaTildeVec_def := galerkinGammaTildeVec_apply

/-- Net scalar buoyancy-diffusion coupling $\gamma_{ij} = \overline{\gamma}_{ji} -
\tilde{\gamma}_{ji}$. -/
def galerkinGamma [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_p) (j : Fin N_c) : ℝ :=
  galerkinGammaBar R_ω lam c φPC φP j i - galerkinGammaTilde R_ω lam c φC φP j i

/-- Evaluation formula for `galerkinGamma`. -/
@[simp, grind =]
theorem galerkinGamma_apply [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_p) (j : Fin N_c) :
    galerkinGamma R_ω lam c φPC φC φP i j =
      galerkinGammaBar R_ω lam c φPC φP j i - galerkinGammaTilde R_ω lam c φC φP j i := rfl

/-- Definitional alias for `galerkinGamma_apply`. -/
alias galerkinGamma_def := galerkinGamma_apply

/-- Net vector buoyancy-diffusion coupling $\gamma_{ij}^m = \overline{\gamma}_{ji}^m -
\tilde{\gamma}_{ji}^m$. -/
def galerkinGammaVec [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_p) (j : Fin N_c) (m : Fin d) : ℝ :=
  galerkinGammaBarVec R_ω lam c φPC φPGrad j i m -
    galerkinGammaTildeVec R_ω lam c φC φPGrad j i m

/-- Evaluation formula for `galerkinGammaVec`. -/
@[simp, grind =]
theorem galerkinGammaVec_apply [NeZero d] (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_p) (j : Fin N_c) (m : Fin d) :
    galerkinGammaVec R_ω lam c φPC φC φPGrad i j m =
      galerkinGammaBarVec R_ω lam c φPC φPGrad j i m -
        galerkinGammaTildeVec R_ω lam c φC φPGrad j i m := rfl

/-- Definitional alias for `galerkinGammaVec_apply`. -/
alias galerkinGammaVec_def := galerkinGammaVec_apply

/-- Normalized macroscopic pressure source $f_i^p = |R_\omega|^{-1} \int_{R_\omega} f \phi_i^p$. -/
def galerkinMacroForce (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_p) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φP i x

/-- Evaluation formula for `galerkinMacroForce`. -/
@[simp, grind =]
theorem galerkinMacroForce_apply (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_p) :
    galerkinMacroForce R_ω f φP i = (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φP i x := rfl

/-- Definitional alias for `galerkinMacroForce_apply`. -/
alias galerkinMacroForce_def := galerkinMacroForce_apply

private lemma gradient_finsetSum {ι : Type*} [Fintype ι]
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (a : ι → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    gradient (fun y ↦ ∑ i : ι, a i * g i y) x = ∑ i : ι, a i • gradient (g i) x := by
  have hsum : (fun y ↦ ∑ i : ι, a i * g i y) = ∑ i : ι, a i • g i := by
    ext y; simp [Finset.sum_apply]
  have hsc : ∀ i, fderiv ℝ (a i • g i) x = a i • fderiv ℝ (g i) x := fun i ↦ by
    simpa using congrArg (fun F ↦ F x) (fderiv_const_smul_field (𝕜 := ℝ) (f := g i) (a i))
  rw [hsum, gradient, fderiv_sum fun i _ ↦ (hg i).const_smul _, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hsc i, map_smul]; rfl

private lemma gradient_finsetSum2
    (g : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (K : Fin N_p → Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hg : ∀ i m, DifferentiableAt ℝ (g i m) x) :
    gradient (fun y ↦ ∑ i, ∑ m, K i m * g i m y) x =
      ∑ i, ∑ m, K i m • gradient (g i m) x := by
  have hsum : (fun y ↦ ∑ i, ∑ m, K i m * g i m y) =
      fun y ↦ ∑ i, (1 : ℝ) * (fun z ↦ ∑ m, K i m * g i m z) y := by
    ext y; simp
  rw [hsum, gradient_finsetSum (fun i z ↦ ∑ m, K i m * g i m z) (fun _ ↦ 1)
    (fun i ↦ DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_const _).mul (hg i m))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [one_smul, gradient_finsetSum (g i) (K i) (fun m ↦ hg i m)]

/-- **Frozen-macroscopic first RVE variational integral identity.** When $0 < |R_\omega|$ and
gradients are locally bounded/differentiable on $R_\omega$ (integrable against $\lambda(c, \cdot)$),
substituting constant frozen macroscopic coefficients $(P_i, G_{im}, C_i, Q_j, H_{jn})$ into
$\int_{R_\omega} \lambda(c, x) \langle \nabla (\sum_i P_i \phi_i^p + \sum_{i,m} G_{im}
\phi_i^{p,m} + \sum_i C_i \phi_i^{pc}), \nabla (\sum_j Q_j \phi_j^p + \sum_{j,n} H_{jn}
\phi_j^{p,n}) \rangle$ reproduces the exact six-term effective expansion multiplied by
$|R_\omega|$. -/
theorem galerkin_rve_variational_1_eq
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} (hR_meas : MeasurableSet R_ω)
    (hvol : volume.real R_ω ≠ 0)
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    (P Q : Fin N_p → ℝ) (G H : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ)
    (hφP : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φP i) x)
    (hφPG : ∀ i m, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPGrad i m) x)
    (hφPC : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPC i) x)
    (hintPP : ∀ i j, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ) R_ω)
    (hintGP : ∀ i m j, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φP j) x⟫_ℝ) R_ω)
    (hintCP : ∀ i j, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPC i) x, gradient (φP j) x⟫_ℝ) R_ω)
    (hintPG : ∀ i j n, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φP i) x, gradient (φPGrad j n) x⟫_ℝ) R_ω)
    (hintGG : ∀ i m j n, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ) R_ω)
    (hintCG : ∀ i j n, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPC i) x, gradient (φPGrad j n) x⟫_ℝ) R_ω) :
    (∫ x in R_ω, lam (c x) x *
      ⟪gradient (fun y ↦ ∑ i, P i * φP i y + ∑ i, ∑ m, G i m * φPGrad i m y +
          ∑ i, C i * φPC i y) x,
        gradient (fun y ↦ ∑ j, Q j * φP j y + ∑ j, ∑ n, H j n * φPGrad j n y) x⟫_ℝ) =
      volume.real R_ω *
        ((∑ i, ∑ j, galerkinBeta R_ω lam c φP i j * P i * Q j) +
         (∑ i, ∑ m, ∑ j, galerkinAlphaCross R_ω lam c φP φPGrad i j m * G i m * Q j) +
         (∑ i, ∑ j, galerkinGammaBar R_ω lam c φPC φP i j * C i * Q j) +
         (∑ i, ∑ j, ∑ n, galerkinAlphaBarCross R_ω lam c φP φPGrad i j n * P i * H j n) +
         (∑ i, ∑ m, ∑ j, ∑ n, galerkinAlphaTensor R_ω lam c φPGrad i j n m * G i m * H j n) +
         (∑ i, ∑ j, ∑ n, galerkinGammaBarVec R_ω lam c φPC φPGrad i j n * C i * H j n)) := by
  have hgradL : ∀ x ∈ R_ω,
      gradient (fun y ↦ ∑ i, P i * φP i y + ∑ i, ∑ m, G i m * φPGrad i m y +
          ∑ i, C i * φPC i y) x =
        (∑ i, P i • gradient (φP i) x) +
          (∑ i, ∑ m, G i m • gradient (φPGrad i m) x) +
          ∑ i, C i • gradient (φPC i) x := fun x hx ↦ by
    let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i, P i * φP i y
    let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i, ∑ m, G i m * φPGrad i m y
    let f3 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i, C i * φPC i y
    have hd1 : DifferentiableAt ℝ f1 x :=
      DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_const _).mul (hφP i x hx)
    have hd2 : DifferentiableAt ℝ f2 x :=
      DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun m _ ↦
        (differentiableAt_const _).mul (hφPG i m x hx)
    have hd3 : DifferentiableAt ℝ f3 x :=
      DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_const _).mul (hφPC i x hx)
    change gradient ((f1 + f2) + f3) x = _
    rw [TauCeti.gradient_add (hd1.add hd2) hd3, TauCeti.gradient_add hd1 hd2,
      gradient_finsetSum φP P (fun i ↦ hφP i x hx),
      gradient_finsetSum2 φPGrad G (fun i m ↦ hφPG i m x hx),
      gradient_finsetSum φPC C (fun i ↦ hφPC i x hx)]
  have hgradR : ∀ x ∈ R_ω,
      gradient (fun y ↦ ∑ j, Q j * φP j y + ∑ j, ∑ n, H j n * φPGrad j n y) x =
        (∑ j, Q j • gradient (φP j) x) + ∑ j, ∑ n, H j n • gradient (φPGrad j n) x := fun x hx ↦ by
    let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j, Q j * φP j y
    let g2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j, ∑ n, H j n * φPGrad j n y
    have hd1 : DifferentiableAt ℝ g1 x :=
      DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).mul (hφP j x hx)
    have hd2 : DifferentiableAt ℝ g2 x :=
      DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        (differentiableAt_const _).mul (hφPG j n x hx)
    change gradient (g1 + g2) x = _
    rw [TauCeti.gradient_add hd1 hd2, gradient_finsetSum φP Q (fun j ↦ hφP j x hx),
      gradient_finsetSum2 φPGrad H (fun j n ↦ hφPG j n x hx)]
  let tPP : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ := fun i j x ↦
    P i * Q j * (lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ)
  let tGP : Fin N_p → Fin d → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ := fun i m j x ↦
    G i m * Q j * (lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φP j) x⟫_ℝ)
  let tCP : Fin N_c → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ := fun i j x ↦
    C i * Q j * (lam (c x) x * ⟪gradient (φPC i) x, gradient (φP j) x⟫_ℝ)
  let tPG : Fin N_p → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j n x ↦
    P i * H j n * (lam (c x) x * ⟪gradient (φP i) x, gradient (φPGrad j n) x⟫_ℝ)
  let tGG : Fin N_p → Fin d → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i m j n x ↦
    G i m * H j n * (lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ)
  let tCG : Fin N_c → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j n x ↦
    C i * H j n * (lam (c x) x * ⟪gradient (φPC i) x, gradient (φPGrad j n) x⟫_ℝ)
  let F1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, tPP i j x
  let F2 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ m, ∑ j, tGP i m j x
  let F3 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, tCP i j x
  let F4 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, ∑ n, tPG i j n x
  let F5 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ m, ∑ j, ∑ n, tGG i m j n x
  let F6 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, ∑ n, tCG i j n x
  have htPP : IntegrableOn F1 R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintPP i j).const_mul _
  have htGP : IntegrableOn F2 R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintGP i m j).const_mul _
  have htCP : IntegrableOn F3 R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintCP i j).const_mul _
  have htPG : IntegrableOn F4 R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintPG i j n).const_mul _
  have htGG : IntegrableOn F5 R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintGG i m j n).const_mul _
  have htCG : IntegrableOn F6 R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintCG i j n).const_mul _
  have hcongr : (∫ x in R_ω, lam (c x) x *
      ⟪gradient (fun y ↦ ∑ i, P i * φP i y + ∑ i, ∑ m, G i m * φPGrad i m y +
          ∑ i, C i * φPC i y) x,
        gradient (fun y ↦ ∑ j, Q j * φP j y + ∑ j, ∑ n, H j n * φPGrad j n y) x⟫_ℝ) =
      ∫ x in R_ω, (((((F1 + F2) + F3) + F4) + F5) + F6) x := by
    refine MeasureTheory.setIntegral_congr_fun hR_meas fun x hx ↦ ?_
    rw [hgradL x hx, hgradR x hx, inner_add_right, inner_add_left, inner_add_left,
      inner_add_left, inner_add_left]
    simp_rw [mul_add, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum]
    have e1 : (∑ i, ∑ j, lam (c x) x *
        (P i * (Q j * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ))) = F1 x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [tPP]; ring
    have e2 : (∑ i, ∑ m, ∑ j, lam (c x) x *
        (G i m * (Q j * ⟪gradient (φPGrad i m) x, gradient (φP j) x⟫_ℝ))) = F2 x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun j _ ↦ by dsimp [tGP]; ring
    have e3 : (∑ i, ∑ j, lam (c x) x *
        (C i * (Q j * ⟪gradient (φPC i) x, gradient (φP j) x⟫_ℝ))) = F3 x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [tCP]; ring
    have e4 : (∑ i, ∑ j, ∑ n, lam (c x) x *
        (P i * (H j n * ⟪gradient (φP i) x, gradient (φPGrad j n) x⟫_ℝ))) = F4 x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun n _ ↦ by dsimp [tPG]; ring
    have e5 : (∑ i, ∑ m, ∑ j, ∑ n, lam (c x) x *
        (G i m * (H j n * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ))) = F5 x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ by dsimp [tGG]; ring
    have e6 : (∑ i, ∑ j, ∑ n, lam (c x) x *
        (C i * (H j n * ⟪gradient (φPC i) x, gradient (φPGrad j n) x⟫_ℝ))) = F6 x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun n _ ↦ by dsimp [tCG]; ring
    rw [e1, e2, e3, e4, e5, e6]
    simp only [Pi.add_apply]; ring
  have hsplit6 : (∫ x in R_ω, (((((F1 + F2) + F3) + F4) + F5) + F6) x) =
      (∫ x in R_ω, F1 x) + (∫ x in R_ω, F2 x) + (∫ x in R_ω, F3 x) +
      (∫ x in R_ω, F4 x) + (∫ x in R_ω, F5 x) + ∫ x in R_ω, F6 x := by
    have h12 := htPP.add htGP
    have h123 := h12.add htCP
    have h1234 := h123.add htPG
    have h12345 := h1234.add htGG
    have e6 : (∫ x in R_ω, (((((F1 + F2) + F3) + F4) + F5) + F6) x) =
        (∫ x in R_ω, ((((F1 + F2) + F3) + F4) + F5) x) + ∫ x in R_ω, F6 x :=
      MeasureTheory.integral_add h12345 htCG
    have e5 : (∫ x in R_ω, ((((F1 + F2) + F3) + F4) + F5) x) =
        (∫ x in R_ω, (((F1 + F2) + F3) + F4) x) + ∫ x in R_ω, F5 x :=
      MeasureTheory.integral_add h1234 htGG
    have e4 : (∫ x in R_ω, (((F1 + F2) + F3) + F4) x) =
        (∫ x in R_ω, ((F1 + F2) + F3) x) + ∫ x in R_ω, F4 x :=
      MeasureTheory.integral_add h123 htPG
    have e3 : (∫ x in R_ω, ((F1 + F2) + F3) x) =
        (∫ x in R_ω, (F1 + F2) x) + ∫ x in R_ω, F3 x :=
      MeasureTheory.integral_add h12 htCP
    have e2 : (∫ x in R_ω, (F1 + F2) x) = (∫ x in R_ω, F1 x) + ∫ x in R_ω, F2 x :=
      MeasureTheory.integral_add htPP htGP
    rw [e6, e5, e4, e3, e2]
  rw [hcongr, hsplit6]
  have hS1 : (∫ x in R_ω, F1 x) =
      volume.real R_ω * ∑ i, ∑ j, galerkinBeta R_ω lam c φP i j * P i * Q j := by
    dsimp only [F1]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintPP i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hintPP i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinBeta_def]; field_simp [hvol]
  have hS2 : (∫ x in R_ω, F2 x) =
      volume.real R_ω * ∑ i, ∑ m, ∑ j,
        galerkinAlphaCross R_ω lam c φP φPGrad i j m * G i m * Q j := by
    dsimp only [F2]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintGP i m j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintGP i m j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hintGP i m j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinAlphaCross_def]; field_simp [hvol]
  have hS3 : (∫ x in R_ω, F3 x) =
      volume.real R_ω * ∑ i, ∑ j, galerkinGammaBar R_ω lam c φPC φP i j * C i * Q j := by
    dsimp only [F3]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintCP i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hintCP i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinGammaBar_def]; field_simp [hvol]
  have hS4 : (∫ x in R_ω, F4 x) =
      volume.real R_ω * ∑ i, ∑ j, ∑ n,
        galerkinAlphaBarCross R_ω lam c φP φPGrad i j n * P i * H j n := by
    dsimp only [F4]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintPG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintPG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ (hintPG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinAlphaBarCross_def]; field_simp [hvol]
  have hS5 : (∫ x in R_ω, F5 x) =
      volume.real R_ω * ∑ i, ∑ m, ∑ j, ∑ n,
        galerkinAlphaTensor R_ω lam c φPGrad i j n m * G i m * H j n := by
    dsimp only [F5]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintGG i m j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintGG i m j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintGG i m j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ (hintGG i m j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinAlphaTensor_def]; field_simp [hvol]
  have hS6 : (∫ x in R_ω, F6 x) =
      volume.real R_ω * ∑ i, ∑ j, ∑ n,
        galerkinGammaBarVec R_ω lam c φPC φPGrad i j n * C i * H j n := by
    dsimp only [F6]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintCG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintCG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ (hintCG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinGammaBarVec_def]; field_simp [hvol]
  rw [hS1, hS2, hS3, hS4, hS5, hS6]; ring

/-- **Frozen-macroscopic second RVE variational integral identity (buoyancy term).** When
$0 < |R_\omega|$ and the basis gradients exist on $R_\omega$, the frozen buoyancy integral
$-\int_{R_\omega} \lambda(c, x)(\sum_i C_i \phi_i^c(x)) \langle e_1, \nabla(\sum_j Q_j \phi_j^p +
\sum_{j,n} H_{jn} \phi_j^{p,n}) \rangle$ equals
$-|R_\omega| (\sum_{i,j} \tilde{\gamma}_{ij} C_i Q_j +
\sum_{i,j,n} \tilde{\gamma}_{ij}^n C_i H_{jn})$. -/
theorem galerkin_rve_variational_2_eq [NeZero d]
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} (hR_meas : MeasurableSet R_ω)
    (hvol : volume.real R_ω ≠ 0)
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (Q : Fin N_p → ℝ) (H : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ)
    (hφP : ∀ j, ∀ x ∈ R_ω, DifferentiableAt ℝ (φP j) x)
    (hφPG : ∀ j n, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPGrad j n) x)
    (hintP : ∀ i j, IntegrableOn
      (fun x ↦ lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φP j) x⟫_ℝ) R_ω)
    (hintG : ∀ i j n, IntegrableOn
      (fun x ↦ lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ) R_ω) :
    -(∫ x in R_ω, lam (c x) x * (∑ i, C i * φC i x) *
      ⟪gravityUnitVec d,
        gradient (fun y ↦ ∑ j, Q j * φP j y + ∑ j, ∑ n, H j n * φPGrad j n y) x⟫_ℝ) =
      -(volume.real R_ω *
        ((∑ i, ∑ j, galerkinGammaTilde R_ω lam c φC φP i j * C i * Q j) +
         (∑ i, ∑ j, ∑ n, galerkinGammaTildeVec R_ω lam c φC φPGrad i j n * C i * H j n))) := by
  have hgradR : ∀ x ∈ R_ω,
      gradient (fun y ↦ ∑ j, Q j * φP j y + ∑ j, ∑ n, H j n * φPGrad j n y) x =
        (∑ j, Q j • gradient (φP j) x) + ∑ j, ∑ n, H j n • gradient (φPGrad j n) x := fun x hx ↦ by
    let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j, Q j * φP j y
    let g2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j, ∑ n, H j n * φPGrad j n y
    have hd1 : DifferentiableAt ℝ g1 x :=
      DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).mul (hφP j x hx)
    have hd2 : DifferentiableAt ℝ g2 x :=
      DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        (differentiableAt_const _).mul (hφPG j n x hx)
    change gradient (g1 + g2) x = _
    rw [TauCeti.gradient_add hd1 hd2, gradient_finsetSum φP Q (fun j ↦ hφP j x hx),
      gradient_finsetSum2 φPGrad H (fun j n ↦ hφPG j n x hx)]
  let sP : Fin N_c → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ := fun i j x ↦
    C i * Q j * (lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φP j) x⟫_ℝ)
  let sG : Fin N_c → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j n x ↦
    C i * H j n * (lam (c x) x * φC i x * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ)
  have hsP : IntegrableOn (fun x ↦ ∑ i, ∑ j, sP i j x) R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintP i j).const_mul _
  have hsG : IntegrableOn (fun x ↦ ∑ i, ∑ j, ∑ n, sG i j n x) R_ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintG i j n).const_mul _
  have hcongr : (∫ x in R_ω, lam (c x) x * (∑ i, C i * φC i x) *
      ⟪gravityUnitVec d,
        gradient (fun y ↦ ∑ j, Q j * φP j y + ∑ j, ∑ n, H j n * φPGrad j n y) x⟫_ℝ) =
      ∫ x in R_ω, (∑ i, ∑ j, sP i j x) + ∑ i, ∑ j, ∑ n, sG i j n x := by
    refine MeasureTheory.setIntegral_congr_fun hR_meas fun x hx ↦ ?_
    rw [hgradR x hx, inner_add_right, mul_add]
    simp_rw [inner_sum, real_inner_smul_right, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · calc (∑ j, ∑ n, ∑ i,
            lam (c x) x * (C i * φC i x) * (H j n * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ))
          = ∑ j, ∑ i, ∑ n,
              lam (c x) x * (C i * φC i x) *
                (H j n * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ n,
              lam (c x) x * (C i * φC i x) *
                (H j n * ⟪gravityUnitVec d, gradient (φPGrad j n) x⟫_ℝ) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ n, sG i j n x :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hcongr, MeasureTheory.integral_add hsP hsG]
  congr 1
  have h1 : (∫ x in R_ω, ∑ i, ∑ j, sP i j x) =
      volume.real R_ω * ∑ i, ∑ j, galerkinGammaTilde R_ω lam c φC φP i j * C i * Q j := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hintP i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hintP i j).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinGammaTilde_def]; field_simp [hvol]
  have h2 : (∫ x in R_ω, ∑ i, ∑ j, ∑ n, sG i j n x) =
      volume.real R_ω * ∑ i, ∑ j, ∑ n,
        galerkinGammaTildeVec R_ω lam c φC φPGrad i j n * C i * H j n := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hintG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ (hintG i j n).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinGammaTildeVec_def]; field_simp [hvol]
  rw [h1, h2, mul_add]

/-- Symmetry of the zero-th-order pressure matrix: $\beta_{ij} = \beta_{ji}$. -/
theorem galerkinBeta_symm {R_ω : Set (EuclideanSpace ℝ (Fin d))} (hR_meas : MeasurableSet R_ω)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) :
    galerkinBeta R_ω lam c φP i j = galerkinBeta R_ω lam c φP j i := by
  simp only [galerkinBeta_def]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hR_meas fun x _ ↦ ?_
  rw [real_inner_comm]

/-- Symmetry of the effective diffusivity tensor: $\alpha_{ij}^{nm} = \alpha_{ji}^{mn}$. -/
theorem galerkinAlphaTensor_symm {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_ω)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (n m : Fin d) :
    galerkinAlphaTensor R_ω lam c φPGrad i j n m =
      galerkinAlphaTensor R_ω lam c φPGrad j i m n := by
  simp only [galerkinAlphaTensor_def]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hR_meas fun x _ ↦ ?_
  rw [real_inner_comm]

/-- Transpose relation $\overline{\alpha}_{ij}^n = \alpha_{ji}^n$. -/
theorem galerkinAlphaBarCross_eq_swap {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_ω)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N_p) (n : Fin d) :
    galerkinAlphaBarCross R_ω lam c φP φPGrad i j n =
      galerkinAlphaCross R_ω lam c φP φPGrad j i n := by
  simp only [galerkinAlphaBarCross_def, galerkinAlphaCross_def]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hR_meas fun x _ ↦ ?_
  rw [real_inner_comm]

/-- **Positive semidefiniteness of `galerkinBeta`.** When $\lambda(c(x), x) \ge 0$ on measurable
$R_\omega$, $\sum_{i,j} \beta_{ij} P_i P_j \ge 0$ for every
$P : \mathrm{Fin}\;N_p \to \mathbb{R}$. -/
theorem galerkinBeta_quadratic_nonneg {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_ω)
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : ∀ x ∈ R_ω, 0 ≤ lam (c x) x)
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (P : Fin N_p → ℝ)
    (hint : ∀ i j, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ) R_ω) :
    0 ≤ ∑ i : Fin N_p, ∑ j : Fin N_p, galerkinBeta R_ω lam c φP i j * P i * P j := by
  have hint' : ∀ i j, IntegrableOn
      (fun x ↦ P i * P j * (lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ)) R_ω :=
    fun i j ↦ (hint i j).const_mul _
  have hsum : (∑ i : Fin N_p, ∑ j : Fin N_p, galerkinBeta R_ω lam c φP i j * P i * P j) =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x *
          ⟪∑ i : Fin N_p, P i • gradient (φP i) x,
           ∑ j : Fin N_p, P j • gradient (φP j) x⟫_ℝ := by
    have hcongr : (∫ x in R_ω, lam (c x) x *
        ⟪∑ i : Fin N_p, P i • gradient (φP i) x,
         ∑ j : Fin N_p, P j • gradient (φP j) x⟫_ℝ) =
        ∫ x in R_ω, ∑ i : Fin N_p, ∑ j : Fin N_p,
          P i * P j * (lam (c x) x * ⟪gradient (φP i) x, gradient (φP j) x⟫_ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun hR_meas fun x _ ↦ ?_
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm (gradient (φP j) x) (gradient (φP i) x)]; ring
    rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint' i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint' i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinBeta_def]
    ring
  rw [hsum]
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
  exact MeasureTheory.setIntegral_nonneg hR_meas fun x hx ↦
    mul_nonneg (hlam x hx) real_inner_self_nonneg

/-- **Positive semidefiniteness of `galerkinAlphaTensor`.** When $\lambda(c(x), x) \ge 0$ on
measurable $R_\omega$, $\sum_{i,j,m,n} \alpha_{ij}^{nm} G_{im} G_{jn} \ge 0$ for every
$G : \mathrm{Fin}\;N_p \to \mathrm{Fin}\;d \to \mathbb{R}$. -/
theorem galerkinAlphaTensor_quadratic_nonneg {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_ω)
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : ∀ x ∈ R_ω, 0 ≤ lam (c x) x)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (G : Fin N_p → Fin d → ℝ)
    (hint : ∀ i m j n, IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ) R_ω) :
    0 ≤ ∑ i : Fin N_p, ∑ m : Fin d, ∑ j : Fin N_p, ∑ n : Fin d,
      galerkinAlphaTensor R_ω lam c φPGrad i j n m * G i m * G j n := by
  have hint' : ∀ i m j n, IntegrableOn (fun x ↦ G i m * G j n *
      (lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ)) R_ω :=
    fun i m j n ↦ (hint i m j n).const_mul _
  have hsum : (∑ i : Fin N_p, ∑ m : Fin d, ∑ j : Fin N_p, ∑ n : Fin d,
      galerkinAlphaTensor R_ω lam c φPGrad i j n m * G i m * G j n) =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x *
          ⟪∑ i : Fin N_p, ∑ m : Fin d, G i m • gradient (φPGrad i m) x,
           ∑ j : Fin N_p, ∑ n : Fin d, G j n • gradient (φPGrad j n) x⟫_ℝ := by
    have hcongr : (∫ x in R_ω, lam (c x) x *
        ⟪∑ i : Fin N_p, ∑ m : Fin d, G i m • gradient (φPGrad i m) x,
         ∑ j : Fin N_p, ∑ n : Fin d, G j n • gradient (φPGrad j n) x⟫_ℝ) =
        ∫ x in R_ω, ∑ i : Fin N_p, ∑ m : Fin d, ∑ j : Fin N_p, ∑ n : Fin d,
          G i m * G j n *
            (lam (c x) x * ⟪gradient (φPGrad i m) x, gradient (φPGrad j n) x⟫_ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun hR_meas fun x _ ↦ ?_
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ by
          rw [real_inner_comm (gradient (φPGrad j n) x) (gradient (φPGrad i m) x)]; ring
    rw [hcongr,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint' i m j n,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint' i m j n,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint' i m j n,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ hint' i m j n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, galerkinAlphaTensor_def]
    ring
  rw [hsum]
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
  exact MeasureTheory.setIntegral_nonneg hR_meas fun x hx ↦
    mul_nonneg (hlam x hx) real_inner_self_nonneg

/-- **Buoyancy-cell representation for `galerkinGamma`.**
$\gamma_{ij} = |R_\omega|^{-1} \int_{R_\omega} \lambda(c, x)
\langle \nabla \phi_j^{pc}(x) - \phi_j^c(x) e_1, \nabla \phi_i^p(x) \rangle$. -/
theorem galerkinGamma_eq_buoyancy_flux [NeZero d] {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin N_p} {j : Fin N_c}
    (h1 : IntegrableOn (fun x ↦ lam (c x) x * ⟪gradient (φPC j) x, gradient (φP i) x⟫_ℝ) R_ω)
    (h2 : IntegrableOn
      (fun x ↦ lam (c x) x * φC j x * ⟪gravityUnitVec d, gradient (φP i) x⟫_ℝ) R_ω) :
    galerkinGamma R_ω lam c φPC φC φP i j =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x *
          ⟪gradient (φPC j) x - φC j x • gravityUnitVec d, gradient (φP i) x⟫_ℝ := by
  rw [galerkinGamma_def, galerkinGammaBar_def, galerkinGammaTilde_def, ← mul_sub,
    ← MeasureTheory.integral_sub h1 h2]
  congr 2; ext x; rw [inner_sub_left, real_inner_smul_left]; ring

/-- **Buoyancy-cell representation for `galerkinGammaVec`.**
$\gamma_{ij}^m = |R_\omega|^{-1} \int_{R_\omega} \lambda(c, x)
\langle \nabla \phi_j^{pc}(x) - \phi_j^c(x) e_1, \nabla \phi_i^{p,m}(x) \rangle$. -/
theorem galerkinGammaVec_eq_buoyancy_flux [NeZero d] {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {i : Fin N_p} {j : Fin N_c} {m : Fin d}
    (h1 : IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPC j) x, gradient (φPGrad i m) x⟫_ℝ) R_ω)
    (h2 : IntegrableOn
      (fun x ↦ lam (c x) x * φC j x * ⟪gravityUnitVec d, gradient (φPGrad i m) x⟫_ℝ) R_ω) :
    galerkinGammaVec R_ω lam c φPC φC φPGrad i j m =
      (volume.real R_ω)⁻¹ *
        ∫ x in R_ω, lam (c x) x *
          ⟪gradient (φPC j) x - φC j x • gravityUnitVec d, gradient (φPGrad i m) x⟫_ℝ := by
  rw [galerkinGammaVec_def, galerkinGammaBarVec_def, galerkinGammaTildeVec_def, ← mul_sub,
    ← MeasureTheory.integral_sub h1 h2]
  congr 2; ext x; rw [inner_sub_left, real_inner_smul_left]; ring

/-- Exact vanishing of $\gamma_{ij}$ when the buoyancy cell flux
$\lambda(c, \cdot)(\nabla \phi_j^{pc} - \phi_j^c e_1)$ is orthogonal to $\nabla \phi_i^p$ on
$R_\omega$. -/
theorem galerkinGamma_eq_zero_of_noFlow [NeZero d] {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin N_p} {j : Fin N_c}
    (h1 : IntegrableOn (fun x ↦ lam (c x) x * ⟪gradient (φPC j) x, gradient (φP i) x⟫_ℝ) R_ω)
    (h2 : IntegrableOn
      (fun x ↦ lam (c x) x * φC j x * ⟪gravityUnitVec d, gradient (φP i) x⟫_ℝ) R_ω)
    (hno : ∫ x in R_ω, lam (c x) x *
      ⟪gradient (φPC j) x - φC j x • gravityUnitVec d, gradient (φP i) x⟫_ℝ = 0) :
    galerkinGamma R_ω lam c φPC φC φP i j = 0 := by
  rw [galerkinGamma_eq_buoyancy_flux h1 h2, hno, mul_zero]

/-- Exact vanishing of $\gamma_{ij}^m$ when the buoyancy cell flux
$\lambda(c, \cdot)(\nabla \phi_j^{pc} - \phi_j^c e_1)$ is orthogonal to $\nabla \phi_i^{p,m}$ on
$R_\omega$. -/
theorem galerkinGammaVec_eq_zero_of_noFlow [NeZero d] {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φPC φC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {i : Fin N_p} {j : Fin N_c} {m : Fin d}
    (h1 : IntegrableOn
      (fun x ↦ lam (c x) x * ⟪gradient (φPC j) x, gradient (φPGrad i m) x⟫_ℝ) R_ω)
    (h2 : IntegrableOn
      (fun x ↦ lam (c x) x * φC j x * ⟪gravityUnitVec d, gradient (φPGrad i m) x⟫_ℝ) R_ω)
    (hno : ∫ x in R_ω, lam (c x) x *
      ⟪gradient (φPC j) x - φC j x • gravityUnitVec d, gradient (φPGrad i m) x⟫_ℝ = 0) :
    galerkinGammaVec R_ω lam c φPC φC φPGrad i j m = 0 := by
  rw [galerkinGammaVec_eq_buoyancy_flux h1 h2, hno, mul_zero]

/-- Integration by parts for a scalar test function $q \in \mathcal{D}(\Omega, \mathbb{R})$
against a $C^1$ scalar function $g$ on $\Omega$:
$\int_\Omega \partial_{x_m} g(x)\, q(x) = -\int_\Omega g(x)\, \partial_{x_m} q(x)$. -/
theorem setIntegral_coordPartial_mul_testFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : 𝓓(Ω, ℝ)) (m : Fin d) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.coordPartial g m x * (q : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        g x * TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin d) → ℝ) m x := by
  let e_m : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ m
  have hg_loc : LocallyIntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hgm_loc : LocallyIntegrableOn (TauCeti.PDE.coordPartial g m)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have hfd : ContinuousOn (fun x ↦ fderiv ℝ g x e_m) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (hg.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
    exact hfd.locallyIntegrableOn Ω.isOpen.measurableSet
  have hline : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      HasLineDerivAt ℝ g (TauCeti.PDE.coordPartial g m x) x e_m := fun x hx ↦
    ((hg.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt e_m
  have hweak : TauCeti.HasWeakLineDerivOn volume Ω g (TauCeti.PDE.coordPartial g m) e_m :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hg_loc hgm_loc hline
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul q
  have hline_q : ∀ x, lineDeriv ℝ (q : EuclideanSpace ℝ (Fin d) → ℝ) x e_m =
      TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin d) → ℝ) m x := fun x ↦ by
    rw [((q.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv,
      TauCeti.PDE.coordPartial_def]
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.coordPartial g m x * (q : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ∫ x, (q : EuclideanSpace ℝ (Fin d) → ℝ) x • TauCeti.PDE.coordPartial g m x := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul (w := TauCeti.PDE.coordPartial g m) q]
    refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      g x * TauCeti.PDE.coordPartial (q : EuclideanSpace ℝ (Fin d) → ℝ) m x) =
      ∫ x, lineDeriv ℝ (q : EuclideanSpace ℝ (Fin d) → ℝ) x e_m • g x := by
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (w := g) q e_m]
    refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [hline_q x, smul_eq_mul, mul_comm]
  rw [h1, h2, hibp, neg_neg]

/-- **Cross-term skew cancellation.** For spatially constant $\alpha_{ij}^m$,
$\overline{\alpha}_{ij}^m = \alpha_{ji}^m$, $C^1$ fields $P_i$, and $Q_j \in \mathcal{D}(\Omega,
\mathbb{R})$,
$\int_\Omega \sum_{i,j,m} (\alpha_{ij}^m \partial_{x_m} P_i Q_j +
\overline{\alpha}_{ij}^m P_i \partial_{x_m} Q_j) =
\int_\Omega \sum_{i,j,m} (\alpha_{ij}^m - \alpha_{ji}^m) (\partial_{x_m} P_i) Q_j$,
which vanishes identically when $\alpha_{ij}^m = \alpha_{ji}^m$. -/
theorem galerkin_cross_term_skew_cancellation
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α : Fin N_p → Fin N_p → Fin d → ℝ)
    {P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ i, ContDiffOn ℝ 1 (P i) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Q : Fin N_p → 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i : Fin N_p, ∑ j : Fin N_p, ∑ m : Fin d,
        (α i j m * TauCeti.PDE.coordPartial (P i) m x *
            (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x +
         α j i m * P i x *
            TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) m x)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin N_p, ∑ j : Fin N_p, ∑ m : Fin d,
          (α i j m - α j i m) * TauCeti.PDE.coordPartial (P i) m x *
            (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hint_P : ∀ i j m, IntegrableOn
      (fun x ↦ α i j m * TauCeti.PDE.coordPartial (P i) m x *
        (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m ↦ by
    let e_m : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ m
    have hloc : LocallyIntegrableOn (TauCeti.PDE.coordPartial (P i) m)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      ((hP i).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl |>.clm_apply
        continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
    have hi : IntegrableOn (fun x ↦ (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x •
        TauCeti.PDE.coordPartial (P i) m x) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      ((Q j).integrable_smul hloc).integrableOn
    have hfun : (fun x ↦ α i j m * TauCeti.PDE.coordPartial (P i) m x *
          (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        fun x ↦ α i j m * ((Q j : EuclideanSpace ℝ (Fin d) → ℝ) x •
          TauCeti.PDE.coordPartial (P i) m x) := by
      ext x; rw [smul_eq_mul]; ring
    rw [hfun]
    exact hi.const_mul _
  have hint_Q : ∀ i j m, IntegrableOn
      (fun x ↦ α j i m * P i x *
        TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) m x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m ↦ by
    let e_m : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ m
    have hloc : LocallyIntegrableOn (P i) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      (hP i).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    have hi : IntegrableOn (fun x ↦ lineDeriv ℝ (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x e_m •
        P i x) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc (Q j) e_m).integrableOn
    have hfun : (fun x ↦ α j i m * P i x *
          TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) m x) =
        fun x ↦ α j i m *
          (lineDeriv ℝ (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x e_m • P i x) := by
      ext x
      rw [((Q j).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul,
        TauCeti.PDE.coordPartial_def]
      ring
    rw [hfun]
    exact hi.const_mul _
  have hint_rhs : ∀ i j m, IntegrableOn
      (fun x ↦ (α i j m - α j i m) * TauCeti.PDE.coordPartial (P i) m x *
        (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m ↦ by
    let e_m : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ m
    have hloc : LocallyIntegrableOn (TauCeti.PDE.coordPartial (P i) m)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      ((hP i).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl |>.clm_apply
        continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
    have hi : IntegrableOn (fun x ↦ (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x •
        TauCeti.PDE.coordPartial (P i) m x) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      ((Q j).integrable_smul hloc).integrableOn
    have hfun : (fun x ↦ (α i j m - α j i m) * TauCeti.PDE.coordPartial (P i) m x *
          (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        fun x ↦ (α i j m - α j i m) * ((Q j : EuclideanSpace ℝ (Fin d) → ℝ) x •
          TauCeti.PDE.coordPartial (P i) m x) := by
      ext x; rw [smul_eq_mul]; ring
    rw [hfun]
    exact hi.const_mul _
  let fP : Fin N_p → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j m x ↦
    α i j m * TauCeti.PDE.coordPartial (P i) m x * (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x
  let fQ : Fin N_p → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j m x ↦
    α j i m * P i x * TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) m x
  let fR : Fin N_p → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j m x ↦
    (α i j m - α j i m) * TauCeti.PDE.coordPartial (P i) m x *
      (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x
  have hit : ∀ i j m, IntegrableOn (fun x ↦ fP i j m x + fQ i j m x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m ↦ (hint_P i j m).add (hint_Q i j m)
  change (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i, ∑ j, ∑ m, (fP i j m x + fQ i j m x)) =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i, ∑ j, ∑ m, fR i j m x
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hit i j m,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_rhs i j m]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hit i j m,
      MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_rhs i j m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hit i j m,
      MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hint_rhs i j m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_add (hint_P i j m) (hint_Q i j m)]
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fP i j m x) =
      α i j m * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.coordPartial (P i) m x * (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext x; dsimp [fP]; ring
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fQ i j m x) =
      α j i m * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        P i x * TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) m x := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext x; dsimp [fQ]; ring
  have h3 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fR i j m x) =
      (α i j m - α j i m) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.coordPartial (P i) m x * (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext x; dsimp [fR]; ring
  rw [h1, h2, h3, setIntegral_coordPartial_mul_testFunction (hP i) (Q j) m]
  ring

/-- Strong macroscopic Galerkin pressure PDE left-hand side operator for component $i$:
$-\sum_{j,m,n} \partial_{x_n}(\alpha_{ij}^{mn} \partial_{x_m} P_j) + \sum_j \beta_{ij} P_j -
\sum_{j,m} \partial_{x_m}(\gamma_{ij}^m C_j) + \sum_j \gamma_{ij} C_j$. -/
def galerkinMacroPressureOp
    (α : Fin N_p → Fin N_p → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (γVec : Fin N_p → Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : Fin N_p → Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_p) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∑ j, ∑ m, ∑ n, TauCeti.PDE.coordPartial
      (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x) +
    (∑ j, β i j x * P j x) -
    (∑ j, ∑ m, TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x) +
    (∑ j, γ i j x * C j x)

/-- Evaluation formula for `galerkinMacroPressureOp`. -/
@[simp, grind =]
theorem galerkinMacroPressureOp_apply
    (α : Fin N_p → Fin N_p → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (γVec : Fin N_p → Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : Fin N_p → Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin N_p) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinMacroPressureOp α β γVec γ P C i x =
      -(∑ j, ∑ m, ∑ n, TauCeti.PDE.coordPartial
          (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x) +
        (∑ j, β i j x * P j x) -
        (∑ j, ∑ m, TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x) +
        (∑ j, γ i j x * C j x) := rfl

/-- Definitional alias for `galerkinMacroPressureOp_apply`. -/
alias galerkinMacroPressureOp_def := galerkinMacroPressureOp_apply

/-- Classical solution predicate on $\Omega$ for the macroscopic Galerkin pressure system:
each $P_j$ is $C^2$ on $\Omega$, each diffusive flux $\alpha_{ij}^{mn} \partial_{x_m} P_j$ and
buoyancy flux $\gamma_{ij}^m C_j$ is $C^1$ on $\Omega$, and
$\mathrm{galerkinMacroPressureOp}\;\alpha\;\beta\;\gamma_{\mathrm{vec}}\;\gamma\;P\;C\;i\;x =
f_i^p(x)$ on $\Omega$. -/
def IsGalerkinMacroPressureSolOn
    (α : Fin N_p → Fin N_p → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (γVec : Fin N_p → Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : Fin N_p → Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (fP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
  (∀ i j m n, ContDiffOn ℝ 1 (fun x ↦ α i j m n x * TauCeti.PDE.coordPartial (P j) m x) Ω) ∧
  (∀ i j m, ContDiffOn ℝ 1 (fun x ↦ γVec i j m x * C j x) Ω) ∧
  ∀ i, ∀ x ∈ Ω, galerkinMacroPressureOp α β γVec γ P C i x = fP i x

/-- Definitional formula for `IsGalerkinMacroPressureSolOn`. -/
theorem isGalerkinMacroPressureSolOn_def
    (α : Fin N_p → Fin N_p → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (γVec : Fin N_p → Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : Fin N_p → Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (fP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsGalerkinMacroPressureSolOn α β γVec γ fP P C Ω =
      ((∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
      (∀ i j m n, ContDiffOn ℝ 1 (fun x ↦ α i j m n x * TauCeti.PDE.coordPartial (P j) m x) Ω) ∧
      (∀ i j m, ContDiffOn ℝ 1 (fun x ↦ γVec i j m x * C j x) Ω) ∧
      ∀ i, ∀ x ∈ Ω, galerkinMacroPressureOp α β γVec γ P C i x = fP i x) := rfl

/-- Unfolding characterization of `IsGalerkinMacroPressureSolOn`. -/
@[simp, grind =]
theorem isGalerkinMacroPressureSolOn_iff
    {α : Fin N_p → Fin N_p → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {γVec : Fin N_p → Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin N_p → Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {fP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsGalerkinMacroPressureSolOn α β γVec γ fP P C Ω ↔
      (∀ j, ContDiffOn ℝ 2 (P j) Ω) ∧
      (∀ i j m n, ContDiffOn ℝ 1 (fun x ↦ α i j m n x * TauCeti.PDE.coordPartial (P j) m x) Ω) ∧
      (∀ i j m, ContDiffOn ℝ 1 (fun x ↦ γVec i j m x * C j x) Ω) ∧
      ∀ i, ∀ x ∈ Ω, galerkinMacroPressureOp α β γVec γ P C i x = fP i x := Iff.rfl

/-- **Weak-to-strong integration-by-parts theorem for the macroscopic Galerkin pressure system.**
Given $C^1$ diffusive fluxes $\alpha_{ij}^{mn} \partial_{x_m} P_j$, $C^1$ buoyancy fluxes
$\gamma_{ij}^m C_j$, locally integrable reaction/buoyancy coefficients $\beta_{ij} P_j$ and
$\gamma_{ij} C_j$ on an open set $\Omega$, symmetry $\alpha_{ji}^{nm} = \alpha_{ij}^{mn}$ and
$\beta_{ji} = \beta_{ij}$, and test functions $Q_i \in \mathcal{D}(\Omega, \mathbb{R})$, the
reduced RVE weak bilinear form equals the pairing $\int_\Omega \sum_i
(\mathrm{galerkinMacroPressureOp}\;\alpha\;\beta\;\gamma_{\mathrm{vec}}\;\gamma\;P\;C\;i)\;Q_i$. -/
theorem galerkin_weak_to_strong_macro_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α : Fin N_p → Fin N_p → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : Fin N_p → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {γBar γTilde : Fin N_c → Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {γBarVec γTildeVec : Fin N_c → Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ}
    (Q : Fin N_p → 𝓓(Ω, ℝ))
    (hα_symm : ∀ i j m n, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      α j i n m x = α i j m n x)
    (hβ_symm : ∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), β j i x = β i j x)
    (hfluxA : ∀ i j m n, ContDiffOn ℝ 1
      (fun x ↦ α i j m n x * TauCeti.PDE.coordPartial (P j) m x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfluxG : ∀ i j m, ContDiffOn ℝ 1
      (fun x ↦ (γBarVec j i m x - γTildeVec j i m x) * C j x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hβ_loc : ∀ i j, LocallyIntegrableOn (fun x ↦ β i j x * P j x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hγ_loc : ∀ i j, LocallyIntegrableOn
      (fun x ↦ (γBar j i x - γTilde j i x) * C j x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((∑ i, ∑ j, β i j x * P i x * (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) +
       (∑ i, ∑ m, ∑ j, ∑ n, α i j n m x * TauCeti.PDE.coordPartial (P i) m x *
          TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x) +
       (∑ i, ∑ j, (γBar i j x - γTilde i j x) * C i x *
          (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) +
       (∑ i, ∑ j, ∑ n, (γBarVec i j n x - γTildeVec i j n x) * C i x *
          TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x))) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin N_p,
          galerkinMacroPressureOp α β
            (fun a b m y ↦ γBarVec b a m y - γTildeVec b a m y)
            (fun a b y ↦ γBar b a y - γTilde b a y) P C i x *
            (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let γVec : Fin N_p → Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b m y ↦ γBarVec b a m y - γTildeVec b a m y
  let γ : Fin N_p → Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b y ↦ γBar b a y - γTilde b a y
  have hint_β : ∀ i j, IntegrableOn
      (fun x ↦ β i j x * P j x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j ↦ by
    rw [show (fun x ↦ β i j x * P j x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      fun x ↦ (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x • (β i j x * P j x) by
      ext x; rw [smul_eq_mul, mul_comm]]
    exact ((Q i).integrable_smul (hβ_loc i j)).integrableOn
  have hint_γ : ∀ i j, IntegrableOn
      (fun x ↦ γ i j x * C j x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j ↦ by
    rw [show (fun x ↦ γ i j x * C j x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      fun x ↦ (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x • (γ i j x * C j x) by
      ext x; rw [smul_eq_mul, mul_comm]]
    exact ((Q i).integrable_smul (hγ_loc i j)).integrableOn
  have hint_A_strong : ∀ i j m n, IntegrableOn
      (fun x ↦ TauCeti.PDE.coordPartial
        (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x *
          (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m n ↦ by
    let e_n : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ n
    have hloc := (((hfluxA i j m n).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      (continuousOn_const (c := e_n))).locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet
    rw [show (fun x ↦ TauCeti.PDE.coordPartial
          (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x *
            (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        fun x ↦ (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x •
          TauCeti.PDE.coordPartial
            (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x by
      ext x; rw [smul_eq_mul, mul_comm]]
    exact ((Q i).integrable_smul hloc).integrableOn
  have hint_A_weak : ∀ i j m n, IntegrableOn
      (fun x ↦ α i j m n x * TauCeti.PDE.coordPartial (P j) m x *
        TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) n x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m n ↦ by
    let e_n : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ n
    have hloc := (hfluxA i j m n).continuousOn.locallyIntegrableOn (μ := volume)
      Ω.isOpen.measurableSet
    rw [show (fun x ↦ α i j m n x * TauCeti.PDE.coordPartial (P j) m x *
          TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) n x) =
        fun x ↦ lineDeriv ℝ (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x e_n •
          (α i j m n x * TauCeti.PDE.coordPartial (P j) m x) by
      ext x
      rw [((Q i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul,
        TauCeti.PDE.coordPartial_def (Q i : EuclideanSpace ℝ (Fin d) → ℝ) n x, mul_comm]]
    exact (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc (Q i) e_n).integrableOn
  have hint_G_strong : ∀ i j m, IntegrableOn
      (fun x ↦ TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x *
        (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m ↦ by
    let e_m : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ m
    have hloc := (((hfluxG i j m).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      (continuousOn_const (c := e_m))).locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet
    rw [show (fun x ↦ TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x *
          (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        fun x ↦ (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x •
          TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x by
      ext x; rw [smul_eq_mul, mul_comm]]
    exact ((Q i).integrable_smul hloc).integrableOn
  have hint_G_weak : ∀ i j m, IntegrableOn
      (fun x ↦ γVec i j m x * C j x *
        TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) m x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i j m ↦ by
    let e_m : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ m
    have hloc := (hfluxG i j m).continuousOn.locallyIntegrableOn (μ := volume)
      Ω.isOpen.measurableSet
    rw [show (fun x ↦ γVec i j m x * C j x *
          TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) m x) =
        fun x ↦ lineDeriv ℝ (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x e_m •
          (γVec i j m x * C j x) by
      ext x
      rw [((Q i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul,
        TauCeti.PDE.coordPartial_def (Q i : EuclideanSpace ℝ (Fin d) → ℝ) m x, mul_comm]]
    exact (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc (Q i) e_m).integrableOn
  have hibp_A : ∀ i j m n, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      α i j m n x * TauCeti.PDE.coordPartial (P j) m x *
        TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) n x) =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.PDE.coordPartial
        (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x *
          (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x := fun i j m n ↦ by
    rw [setIntegral_coordPartial_mul_testFunction (hfluxA i j m n) (Q i) n, neg_neg]
  have hibp_G : ∀ i j m, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      γVec i j m x * C j x * TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) m x) =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x *
          (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x := fun i j m ↦ by
    rw [setIntegral_coordPartial_mul_testFunction (hfluxG i j m) (Q i) m, neg_neg]
  let S_β : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ i, ∑ j, β i j x * P j x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x
  let S_Aw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, ∑ m, ∑ n,
    α i j m n x * TauCeti.PDE.coordPartial (P j) m x *
      TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) n x
  let S_As : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, ∑ m, ∑ n,
    -(TauCeti.PDE.coordPartial (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x *
      (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)
  let S_γ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ i, ∑ j, γ i j x * C j x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x
  let S_Gw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, ∑ m,
    γVec i j m x * C j x * TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) m x
  let S_Gs : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i, ∑ j, ∑ m,
    -(TauCeti.PDE.coordPartial (fun y ↦ γVec i j m y * C j y) m x *
      (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)
  have hlhs_congr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((∑ i, ∑ j, β i j x * P i x * (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) +
         (∑ i, ∑ m, ∑ j, ∑ n, α i j n m x * TauCeti.PDE.coordPartial (P i) m x *
            TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x) +
         (∑ i, ∑ j, (γBar i j x - γTilde i j x) * C i x *
            (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) +
         (∑ i, ∑ j, ∑ n, (γBarVec i j n x - γTildeVec i j n x) * C i x *
            TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x))) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (((S_β + S_Aw) + S_γ) + S_Gw) x := by
    refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have h1 : (∑ i, ∑ j, β i j x * P i x * (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) = S_β x := by
      dsimp only [S_β]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hβ_symm i j x hx]
    have h2 : (∑ i, ∑ m, ∑ j, ∑ n, α i j n m x * TauCeti.PDE.coordPartial (P i) m x *
          TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x) = S_Aw x := by
      dsimp only [S_Aw]
      calc (∑ i, ∑ m, ∑ j, ∑ n, α i j n m x * TauCeti.PDE.coordPartial (P i) m x *
              TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x)
          = ∑ i, ∑ j, ∑ m, ∑ n, α i j n m x * TauCeti.PDE.coordPartial (P i) m x *
              TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ m, ∑ n, α i j n m x * TauCeti.PDE.coordPartial (P i) m x *
              TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ m, ∑ n, α i j m n x * TauCeti.PDE.coordPartial (P j) m x *
              TauCeti.PDE.coordPartial (Q i : EuclideanSpace ℝ (Fin d) → ℝ) n x :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
                rw [hα_symm i j m n x hx]
    have h3 : (∑ i, ∑ j, (γBar i j x - γTilde i j x) * C i x *
          (Q j : EuclideanSpace ℝ (Fin d) → ℝ) x) = S_γ x := Finset.sum_comm
    have h4 : (∑ i, ∑ j, ∑ n, (γBarVec i j n x - γTildeVec i j n x) * C i x *
          TauCeti.PDE.coordPartial (Q j : EuclideanSpace ℝ (Fin d) → ℝ) n x) = S_Gw x :=
      Finset.sum_comm
    rw [h1, h2, h3, h4]; rfl
  have hrhs_congr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin N_p,
          galerkinMacroPressureOp α β γVec γ P C i x *
            (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (((S_β + S_As) + S_γ) + S_Gs) x := by
    refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    dsimp only [S_β, S_As, S_γ, S_Gs, Pi.add_apply]
    simp only [galerkinMacroPressureOp_def, sub_mul, add_mul, neg_mul, Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hint_As' : ∀ i j m n, IntegrableOn (fun x ↦ -(TauCeti.PDE.coordPartial
      (fun y ↦ α i j m n y * TauCeti.PDE.coordPartial (P j) m y) n x *
        (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun i j m n ↦ (hint_A_strong i j m n).neg
  have hint_Gs' : ∀ i j m, IntegrableOn (fun x ↦ -(TauCeti.PDE.coordPartial
      (fun y ↦ γVec i j m y * C j y) m x * (Q i : EuclideanSpace ℝ (Fin d) → ℝ) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun i j m ↦ (hint_G_strong i j m).neg
  have hI_β : IntegrableOn S_β (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_β i j
  have hI_Aw : IntegrableOn S_Aw (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_A_weak i j m n
  have hI_As : IntegrableOn S_As (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_As' i j m n
  have hI_γ : IntegrableOn S_γ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_γ i j
  have hI_Gw : IntegrableOn S_Gw (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_G_weak i j m
  have hI_Gs : IntegrableOn S_Gs (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_Gs' i j m
  have hsplitL : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (((S_β + S_Aw) + S_γ) + S_Gw) x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_β x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Aw x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_γ x) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Gw x := by
    have e4 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (((S_β + S_Aw) + S_γ) + S_Gw) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ((S_β + S_Aw) + S_γ) x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Gw x :=
      MeasureTheory.integral_add ((hI_β.add hI_Aw).add hI_γ) hI_Gw
    have e3 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ((S_β + S_Aw) + S_γ) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (S_β + S_Aw) x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_γ x :=
      MeasureTheory.integral_add (hI_β.add hI_Aw) hI_γ
    have e2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (S_β + S_Aw) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_β x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Aw x :=
      MeasureTheory.integral_add hI_β hI_Aw
    rw [e4, e3, e2]
  have hsplitR : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (((S_β + S_As) + S_γ) + S_Gs) x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_β x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_As x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_γ x) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Gs x := by
    have e4 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (((S_β + S_As) + S_γ) + S_Gs) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ((S_β + S_As) + S_γ) x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Gs x :=
      MeasureTheory.integral_add ((hI_β.add hI_As).add hI_γ) hI_Gs
    have e3 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ((S_β + S_As) + S_γ) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (S_β + S_As) x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_γ x :=
      MeasureTheory.integral_add (hI_β.add hI_As) hI_γ
    have e2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (S_β + S_As) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_β x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_As x :=
      MeasureTheory.integral_add hI_β hI_As
    rw [e4, e3, e2]
  rw [hlhs_congr, hrhs_congr, hsplitL, hsplitR]
  have hA_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Aw x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_As x := by
    dsimp only [S_Aw, S_As]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
              MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_A_weak i j m n,
        MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
              MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_As' i j m n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_A_weak i j m n,
        MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_As' i j m n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_A_weak i j m n,
        MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hint_As' i j m n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ hint_A_weak i j m n,
        MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ hint_As' i j m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_neg, hibp_A i j m n]
  have hG_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Gw x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), S_Gs x := by
    dsimp only [S_Gw, S_Gs]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_G_weak i j m,
        MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
            MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_Gs' i j m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_G_weak i j m,
        MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_Gs' i j m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hint_G_weak i j m,
        MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hint_Gs' i j m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_neg, hibp_G i j m]
  rw [hA_eq, hG_eq]

end MacroscopicPressure

end Papers.arxiv_2511_11874
