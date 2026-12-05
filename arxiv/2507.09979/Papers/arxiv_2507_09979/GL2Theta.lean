module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# $\mathrm{GL}_2$ Matrix Theta Constants, Gaussian Duality, and Completed Zeta Function

This module formalizes the Archimedean $L$-factor and completed $\mathrm{GL}_2$ zeta function,
together with the $2 \times 2$ integer-matrix theta constants, their two-dimensional lattice
factorization, $\mathrm{GL}_2(\mathbb{Z})$-conjugation invariance, and multidimensional Poisson
summation (Gaussian duality) from Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $\mathrm{GL}_2$ Hecke-Baxter operator*, `arXiv:2507.09979v2`.

## Main declarations

* `HeckeBaxter.gl2ArchLFactor`, `HeckeBaxter.gl2CompletedZeta`: the Archimedean Gamma factor
  $L^{\mathrm{GL}_2(\mathbb{R})}(s \mid \gamma)$ and completed global zeta function
  $\xi^{\mathrm{GL}_2}(s \mid \gamma)$, with Euler--Riemann factorization
  `HeckeBaxter.gl2CompletedZeta_eq_mul_riemannZeta`, functional equations
  `HeckeBaxter.gl2CompletedZeta_functional_equation` and
  `HeckeBaxter.gl2CompletedZeta_zero_functional_equation`, and trivial-representation
  specialization `HeckeBaxter.gl2CompletedZeta_trivialRep`.
* `HeckeBaxter.gl2Theta`, `HeckeBaxter.gl2ThetaC`, `HeckeBaxter.gl2ThetaStar`,
  `HeckeBaxter.gl2ThetaSingular`, `HeckeBaxter.gl2ThetaHat`, `HeckeBaxter.lattice2DTheta`,
  `HeckeBaxter.lattice2DThetaC`: the full, complex-parametrized, nonsingular, singular, two-sided,
  and two-dimensional real and complex lattice theta series.
* `HeckeBaxter.summable_lattice2DTheta_term`, `HeckeBaxter.summable_gl2Theta_term`,
  `HeckeBaxter.summable_gl2ThetaHat_term`, `HeckeBaxter.summable_lattice2DThetaC_term`,
  `HeckeBaxter.summable_gl2ThetaC_term`: absolute convergence for positive-definite real arguments
  and complex matrices with positive-definite imaginary part.
* `HeckeBaxter.gl2Theta_eq_sq_lattice2DTheta`, `HeckeBaxter.gl2ThetaC_eq_sq_lattice2DThetaC`,
  `HeckeBaxter.gl2Theta_eq_add`: column factorization
  $\Theta(0 \mid T) = \theta_{\mathbb{Z}^2}(T)^2$ and splitting into nonsingular and singular
  matrices.
* `HeckeBaxter.gl2Theta_conj_gl2Z`, `HeckeBaxter.gl2ThetaStar_conj_gl2Z`,
  `HeckeBaxter.gl2ThetaSingular_conj_gl2Z`: $\mathrm{GL}_2(\mathbb{Z})$-invariance under
  $A \mapsto \Gamma^\top A \Gamma$.
* `HeckeBaxter.lattice2DTheta_inv`, `HeckeBaxter.gl2Theta_inv`, `HeckeBaxter.gl2Theta_nonsing_inv`,
  `HeckeBaxter.gl2Theta_inv_gram`, `HeckeBaxter.gl2ThetaHat_inv`,
  `HeckeBaxter.det_ne_zero_of_im_posDef`, `HeckeBaxter.det_neg_I_smul_ne_zero`,
  `HeckeBaxter.neg_inv_transpose_eq`, `HeckeBaxter.neg_inv_im_posDef`,
  `HeckeBaxter.neg_inv_symmetric_and_im_posDef`, `HeckeBaxter.gl2ThetaC_inv`,
  `HeckeBaxter.gl2ThetaC_nonsing_inv`: exact Poisson-summation duality identities in both the
  positive-definite imaginary locus and the general complex-symmetric Siegel upper half-space.
* `HeckeBaxter.gl2Theta_four_smul_one_ne_sqrt_det`: explicit positive-definite counterexample
  $A = 4 I_2$ showing that the determinant exponent in the matrix theta inversion law is $1$
  rather than $1/2$.

## Source correspondence

* `\label{GammaF}` (eq. 4.21): `HeckeBaxter.gl2ArchLFactor`, `HeckeBaxter.gl2ArchLFactor_eq_Gamma`.
* `\label{GlobalL}` (eq. 4.24): `HeckeBaxter.gl2CompletedZeta`,
  `HeckeBaxter.gl2CompletedZeta_eq_mul_riemannZeta`,
  `HeckeBaxter.riemannZeta_mul_eq_gl2CompletedZeta_div`, and the trivial-representation
  specialization `HeckeBaxter.gl2CompletedZeta_trivialRep` matching `\label{2Riem}` (eq. 4.13).
* `\label{Theta201}` (eq. 4.35) and `\label{Theta2}` (eq. 4.36) / `\label{Theta25}` (eq. 5.3):
  `HeckeBaxter.gl2ThetaC`, `HeckeBaxter.lattice2DThetaC`, `HeckeBaxter.gl2Theta`,
  `HeckeBaxter.gl2ThetaC_I_smul`, `HeckeBaxter.gl2ThetaStar`.
* `\label{ThetaId}` (eq. 4.38) and `\label{ModTr5}` (eq. 5.7): repaired for both real
  $T = \imath A$ (`HeckeBaxter.gl2Theta_inv`, `HeckeBaxter.gl2Theta_nonsing_inv`,
  `HeckeBaxter.gl2Theta_inv_gram`) and general complex symmetric $T$ with $\mathrm{Im}(T) > 0$
  (`HeckeBaxter.gl2ThetaC_inv`, `HeckeBaxter.gl2ThetaC_nonsing_inv`, with domain closure
  `HeckeBaxter.neg_inv_symmetric_and_im_posDef`); discrepancy at exponent $1/2$ witnessed by
  `HeckeBaxter.gl2Theta_four_smul_one_ne_sqrt_det`.
* Two-sided matrix theta constant (eq. 4.42): `HeckeBaxter.gl2ThetaHat`,
  `HeckeBaxter.gl2ThetaHat_eq_gl2Theta_of_one`, `HeckeBaxter.gl2ThetaHat_inv`.
* `\label{GlobalL123}` (eq. 4.43) and `\label{GlobalL1234}` (eq. 5.1):
  `HeckeBaxter.gl2CompletedZeta_functional_equation` and
  `HeckeBaxter.gl2CompletedZeta_zero_functional_equation`.
* $\mathrm{GL}_2(\mathbb{Z})$-symmetry (eq. 5.4), decomposition into $\Theta^*$ and $\Xi$
  (eq. 5.5), and `\label{Xi}` (eq. 5.6): `HeckeBaxter.gl2ThetaStar_conj_gl2Z`,
  `HeckeBaxter.gl2Theta_eq_add`, `HeckeBaxter.gl2ThetaSingular`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open scoped Matrix Kronecker Real FourierTransform SchwartzMap InnerProductSpace MatrixOrder

/-! ### Completed $\mathrm{GL}_2$ zeta function and Archimedean $L$-factor -/

/-- The Archimedean $\mathrm{GL}_2(\mathbb{R})$ $L$-factor
$L^{\mathrm{GL}_2(\mathbb{R})}(s \mid \gamma) =
\Gamma_{\mathbb{R}}(s - \imath \gamma_1)\,\Gamma_{\mathbb{R}}(s - \imath \gamma_2)$, where
$\Gamma_{\mathbb{R}}(z) = \pi^{-z/2} \Gamma(z/2)$. -/
@[expose] def gl2ArchLFactor (s γ₁ γ₂ : ℂ) : ℂ :=
  Complex.Gammaℝ (s - Complex.I * γ₁) * Complex.Gammaℝ (s - Complex.I * γ₂)

/-- Definitional unfolding of `gl2ArchLFactor`. -/
theorem gl2ArchLFactor_def (s γ₁ γ₂ : ℂ) :
    gl2ArchLFactor s γ₁ γ₂ =
      Complex.Gammaℝ (s - Complex.I * γ₁) * Complex.Gammaℝ (s - Complex.I * γ₂) := rfl

/-- Explicit Gamma-and-power-of-$\pi$ expansion of `gl2ArchLFactor`. -/
theorem gl2ArchLFactor_eq_Gamma (s γ₁ γ₂ : ℂ) :
    gl2ArchLFactor s γ₁ γ₂ =
      ((Real.pi : ℂ) ^ (-(s - Complex.I * γ₁) / 2) *
          Complex.Gamma ((s - Complex.I * γ₁) / 2)) *
        ((Real.pi : ℂ) ^ (-(s - Complex.I * γ₂) / 2) *
          Complex.Gamma ((s - Complex.I * γ₂) / 2)) := by
  rw [gl2ArchLFactor_def, Complex.Gammaℝ_def, Complex.Gammaℝ_def]

/-- At $\gamma = (0, 0)$, `gl2ArchLFactor` simplifies to $\Gamma_{\mathbb{R}}(s)^2$. -/
@[simp]
theorem gl2ArchLFactor_zero (s : ℂ) :
    gl2ArchLFactor s 0 0 = Complex.Gammaℝ s ^ 2 := by
  simp [gl2ArchLFactor_def, sq]

/-- Symmetry of `gl2ArchLFactor` under swapping the spectral parameters $(\gamma_1, \gamma_2)$. -/
theorem gl2ArchLFactor_swap (s γ₁ γ₂ : ℂ) :
    gl2ArchLFactor s γ₂ γ₁ = gl2ArchLFactor s γ₁ γ₂ :=
  mul_comm _ _

/-- The completed global $\mathrm{GL}_2$ zeta function
$\xi^{\mathrm{GL}_2}(s \mid \gamma) = \Lambda(s - \imath \gamma_1)\,\Lambda(s - \imath \gamma_2)$,
defined across all $(s, \gamma_1, \gamma_2) \in \mathbb{C}^3$ as the product of two completed
Riemann zeta factors. -/
@[expose] def gl2CompletedZeta (s γ₁ γ₂ : ℂ) : ℂ :=
  completedRiemannZeta (s - Complex.I * γ₁) * completedRiemannZeta (s - Complex.I * γ₂)

/-- Definitional unfolding of `gl2CompletedZeta`. -/
theorem gl2CompletedZeta_def (s γ₁ γ₂ : ℂ) :
    gl2CompletedZeta s γ₁ γ₂ =
      completedRiemannZeta (s - Complex.I * γ₁) * completedRiemannZeta (s - Complex.I * γ₂) := rfl

/-- At $\gamma = (0, 0)$, `gl2CompletedZeta` simplifies to $\Lambda(s)^2$. -/
@[simp]
theorem gl2CompletedZeta_zero (s : ℂ) :
    gl2CompletedZeta s 0 0 = completedRiemannZeta s ^ 2 := by
  simp [gl2CompletedZeta_def, sq]

/-- Symmetry of `gl2CompletedZeta` under swapping $(\gamma_1, \gamma_2)$. -/
theorem gl2CompletedZeta_swap (s γ₁ γ₂ : ℂ) :
    gl2CompletedZeta s γ₂ γ₁ = gl2CompletedZeta s γ₁ γ₂ :=
  mul_comm _ _

/-- Away from $s = \imath \gamma_1$ and $s = \imath \gamma_2$, the uncompleted $\mathrm{GL}_2$
zeta product $\zeta(s - \imath \gamma_1)\,\zeta(s - \imath \gamma_2)$ is the quotient of
`gl2CompletedZeta` by `gl2ArchLFactor`. -/
theorem riemannZeta_mul_eq_gl2CompletedZeta_div {s γ₁ γ₂ : ℂ}
    (h₁ : s - Complex.I * γ₁ ≠ 0) (h₂ : s - Complex.I * γ₂ ≠ 0) :
    riemannZeta (s - Complex.I * γ₁) * riemannZeta (s - Complex.I * γ₂) =
      gl2CompletedZeta s γ₁ γ₂ / gl2ArchLFactor s γ₁ γ₂ := by
  rw [riemannZeta_def_of_ne_zero h₁, riemannZeta_def_of_ne_zero h₂, gl2CompletedZeta_def,
    gl2ArchLFactor_def, div_mul_div_comm]

/-- Away from the poles of the Archimedean Gamma factors (where $\Gamma_{\mathbb{R}}$ vanishes in
its totalized extension), `gl2CompletedZeta` factors as `gl2ArchLFactor` times the product of two
Riemann zeta values. -/
theorem gl2CompletedZeta_eq_mul_riemannZeta {s γ₁ γ₂ : ℂ}
    (h₁ : Complex.Gammaℝ (s - Complex.I * γ₁) ≠ 0)
    (h₂ : Complex.Gammaℝ (s - Complex.I * γ₂) ≠ 0) :
    gl2CompletedZeta s γ₁ γ₂ =
      gl2ArchLFactor s γ₁ γ₂ *
        (riemannZeta (s - Complex.I * γ₁) * riemannZeta (s - Complex.I * γ₂)) := by
  have hz₁ : s - Complex.I * γ₁ ≠ 0 := by
    intro h0
    exact h₁ (by rw [h0, Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩)
  have hz₂ : s - Complex.I * γ₂ ≠ 0 := by
    intro h0
    exact h₂ (by rw [h0, Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩)
  rw [riemannZeta_mul_eq_gl2CompletedZeta_div hz₁ hz₂, gl2ArchLFactor_def,
    mul_div_cancel₀ _ (mul_ne_zero h₁ h₂)]

/-- When both shifted arguments have positive real part, `gl2CompletedZeta` factors as
`gl2ArchLFactor` times $\zeta(s - \imath \gamma_1)\,\zeta(s - \imath \gamma_2)$. -/
theorem gl2CompletedZeta_eq_mul_riemannZeta_of_re_pos {s γ₁ γ₂ : ℂ}
    (h₁ : 0 < (s - Complex.I * γ₁).re) (h₂ : 0 < (s - Complex.I * γ₂).re) :
    gl2CompletedZeta s γ₁ γ₂ =
      gl2ArchLFactor s γ₁ γ₂ *
        (riemannZeta (s - Complex.I * γ₁) * riemannZeta (s - Complex.I * γ₂)) :=
  gl2CompletedZeta_eq_mul_riemannZeta
    (Complex.Gammaℝ_ne_zero_of_re_pos h₁)
    (Complex.Gammaℝ_ne_zero_of_re_pos h₂)

/-- Functional equation
$\xi^{\mathrm{GL}_2}(1 - s \mid -\gamma) = \xi^{\mathrm{GL}_2}(s \mid \gamma)$
for all $s, \gamma_1, \gamma_2 \in \mathbb{C}$. -/
theorem gl2CompletedZeta_functional_equation (s γ₁ γ₂ : ℂ) :
    gl2CompletedZeta (1 - s) (-γ₁) (-γ₂) = gl2CompletedZeta s γ₁ γ₂ := by
  rw [gl2CompletedZeta_def, gl2CompletedZeta_def]
  have h₁ : 1 - s - Complex.I * -γ₁ = 1 - (s - Complex.I * γ₁) := by ring
  have h₂ : 1 - s - Complex.I * -γ₂ = 1 - (s - Complex.I * γ₂) := by ring
  rw [h₁, h₂, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub]

/-- Specialization of the $\mathrm{GL}_2$ functional equation to $\gamma = (0, 0)$:
$\xi^{\mathrm{GL}_2}(1 - s \mid 0) = \xi^{\mathrm{GL}_2}(s \mid 0)$. -/
theorem gl2CompletedZeta_zero_functional_equation (s : ℂ) :
    gl2CompletedZeta (1 - s) 0 0 = gl2CompletedZeta s 0 0 := by
  simpa using gl2CompletedZeta_functional_equation s 0 0

/-- Specialization of `gl2CompletedZeta` to the trivial representation spectral parameter
$(\gamma_1, \gamma_2) = (-\imath/2, \imath/2)$, i.e., $\imath \gamma = (1/2, -1/2)$. -/
@[simp]
theorem gl2CompletedZeta_trivialRep (s : ℂ) :
    gl2CompletedZeta s (-Complex.I / 2) (Complex.I / 2) =
      completedRiemannZeta (s - 1 / 2) * completedRiemannZeta (s + 1 / 2) := by
  rw [gl2CompletedZeta_def]
  have h₁ : s - Complex.I * (-Complex.I / 2) = s - 1 / 2 := by
    rw [show s - Complex.I * (-Complex.I / 2) = s + Complex.I ^ 2 / 2 by ring, Complex.I_sq]
    ring
  have h₂ : s - Complex.I * (Complex.I / 2) = s + 1 / 2 := by
    rw [show s - Complex.I * (Complex.I / 2) = s - Complex.I ^ 2 / 2 by ring, Complex.I_sq]
    ring
  rw [h₁, h₂]

/-- The trivial-representation completed $\mathrm{GL}_2$ zeta function
$\Lambda(s - 1/2)\,\Lambda(s + 1/2)$ is invariant under $s \mapsto 1 - s$. -/
theorem gl2CompletedZeta_trivialRep_functional_equation (s : ℂ) :
    gl2CompletedZeta (1 - s) (-Complex.I / 2) (Complex.I / 2) =
      gl2CompletedZeta s (-Complex.I / 2) (Complex.I / 2) := by
  calc
    gl2CompletedZeta (1 - s) (-Complex.I / 2) (Complex.I / 2)
      = gl2CompletedZeta (1 - s) (-(Complex.I / 2)) (-(-Complex.I / 2)) := by
          congr 1 <;> ring
    _ = gl2CompletedZeta s (Complex.I / 2) (-Complex.I / 2) :=
          gl2CompletedZeta_functional_equation s (Complex.I / 2) (-Complex.I / 2)
    _ = gl2CompletedZeta s (-Complex.I / 2) (Complex.I / 2) :=
          gl2CompletedZeta_swap s _ _

/-! ### Matrix theta constants and two-dimensional lattice theta series -/

/-- The rank-$2$ integer-lattice theta series
$\theta_{\mathbb{Z}^2}(A) = \sum_{u \in \mathbb{Z}^2} \exp(-\pi\, u^\top A u)$ associated with a
real $2 \times 2$ matrix $A$. -/
@[expose] def lattice2DTheta (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑' u : Fin 2 → ℤ,
    Complex.exp (-(Real.pi : ℂ) * ((dotProduct (Int.cast ∘ u) (A.mulVec (Int.cast ∘ u))) : ℝ))

/-- Definitional unfolding of `lattice2DTheta`. -/
theorem lattice2DTheta_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    lattice2DTheta A =
      ∑' u : Fin 2 → ℤ,
        Complex.exp
          (-(Real.pi : ℂ) * ((dotProduct (Int.cast ∘ u) (A.mulVec (Int.cast ∘ u))) : ℝ)) := rfl

/-- The $\mathrm{GL}_2$ matrix theta constant $\Theta(0 \mid \imath A) =
\sum_{\alpha \in \mathrm{Mat}_2(\mathbb{Z})} \exp(-\pi\,\mathrm{Tr}(A \alpha \alpha^\top))$ for a
real $2 \times 2$ matrix $A$. -/
@[expose] def gl2Theta (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑' α : Matrix (Fin 2) (Fin 2) ℤ,
    Complex.exp (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace : ℝ))

/-- Definitional unfolding of `gl2Theta`. -/
theorem gl2Theta_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2Theta A =
      ∑' α : Matrix (Fin 2) (Fin 2) ℤ,
        Complex.exp (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace : ℝ)) := rfl

/-- The complex-parametrized $\mathrm{GL}_2$ matrix theta constant
$\Theta(0 \mid T) = \sum_{\alpha \in \mathrm{Mat}_2(\mathbb{Z})}
\exp(\imath \pi\,\mathrm{Tr}(T \alpha \alpha^\top))$ for $T \in \mathrm{Mat}_2(\mathbb{C})$. -/
@[expose] def gl2ThetaC (T : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑' α : Matrix (Fin 2) (Fin 2) ℤ,
    Complex.exp (Complex.I * Real.pi * (T * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace)

/-- Definitional unfolding of `gl2ThetaC`. -/
theorem gl2ThetaC_def (T : Matrix (Fin 2) (Fin 2) ℂ) :
    gl2ThetaC T =
      ∑' α : Matrix (Fin 2) (Fin 2) ℤ,
        Complex.exp (Complex.I * Real.pi * (T * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace) := rfl

/-- Evaluating `gl2ThetaC` on the imaginary-axis matrix $T = \imath A$ recovers `gl2Theta A`. -/
@[simp]
theorem gl2ThetaC_I_smul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaC (Complex.I • A.map Complex.ofReal) = gl2Theta A := by
  rw [gl2ThetaC_def, gl2Theta_def]
  refine tsum_congr fun α ↦ ?_
  have hcast : (α.map (Int.cast : ℤ → ℂ)) = (α.map (Int.cast : ℤ → ℝ)).map Complex.ofReal := by
    ext i j; simp
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  have htr : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, (X.map Complex.ofReal).trace = (X.trace : ℂ) :=
    fun X ↦ by simp [Matrix.trace, Matrix.diag]
  rw [hcast, ← Matrix.transpose_map, Matrix.smul_mul, Matrix.smul_mul, hmul, hmul,
    Matrix.trace_smul, htr, smul_eq_mul]
  congr 1
  rw [show Complex.I * ↑Real.pi * (Complex.I *
        ↑(A * α.map (Int.cast : ℤ → ℝ) * (α.map (Int.cast : ℤ → ℝ))ᵀ).trace) =
      Complex.I ^ 2 * ↑Real.pi *
        ↑(A * α.map (Int.cast : ℤ → ℝ) * (α.map (Int.cast : ℤ → ℝ))ᵀ).trace by ring,
    Complex.I_sq]
  ring

/-- On the positive-definite imaginary locus $T = \imath A$, the inverted argument $-T^{-1}$ equals
$\imath A^{-1}$, so `gl2ThetaC (-T⁻¹)` equals `gl2Theta A⁻¹`. -/
theorem gl2ThetaC_neg_inv_I_smul {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2ThetaC (-(Complex.I • A.map Complex.ofReal)⁻¹) = gl2Theta A⁻¹ := by
  have hmul :
      (Complex.I • A.map Complex.ofReal) * ((-Complex.I) • A⁻¹.map Complex.ofReal) = 1 := by
    have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    have hmap : A.map Complex.ofReal * A⁻¹.map Complex.ofReal = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hm : A.map Complex.ofReal * A⁻¹.map Complex.ofReal = (A * A⁻¹).map Complex.ofReal := by
        ext i j; simp [Matrix.mul_apply]
      rw [hm, hAA]; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmap]
    have hI : Complex.I * -Complex.I = 1 := by
      rw [show Complex.I * -Complex.I = -Complex.I ^ 2 by ring, Complex.I_sq]
      ring
    rw [hI, one_smul]
  rw [Matrix.inv_eq_right_inv hmul, neg_smul, neg_neg, gl2ThetaC_I_smul]

/-- The truncated $\mathrm{GL}_2$ theta constant $\Theta^*(0 \mid \imath A)$ summed over
nonsingular integer matrices $\mathrm{Mat}_2^*(\mathbb{Z}) = \{\alpha \in \mathrm{Mat}_2(\mathbb{Z})
\mid \det \alpha \neq 0\}$. -/
@[expose] def gl2ThetaStar (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 },
    Complex.exp (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ))

/-- Definitional unfolding of `gl2ThetaStar`. -/
theorem gl2ThetaStar_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaStar A =
      ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 },
        Complex.exp
          (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ)) := rfl

/-- The singular-matrix theta series $\Xi(0 \mid \imath A)$ summed over
$\mathrm{Mat}_2^{(0)}(\mathbb{Z}) = \{\alpha \in \mathrm{Mat}_2(\mathbb{Z}) \mid \det \alpha = 0\}$.
-/
@[expose] def gl2ThetaSingular (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det = 0 },
    Complex.exp (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ))

/-- Definitional unfolding of `gl2ThetaSingular`. -/
theorem gl2ThetaSingular_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaSingular A =
      ∑' α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det = 0 },
        Complex.exp
          (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ)) := rfl

/-- The two-sided matrix theta constant $\hat{\Theta}(0 \mid A, B) =
\sum_{\alpha \in \mathrm{Mat}_2(\mathbb{Z})} \exp(-\pi\,\mathrm{Tr}(A \alpha B \alpha^\top))$
governing the global $\mathrm{GL}_2$ Hecke--Baxter integral kernel. -/
@[expose] def gl2ThetaHat (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑' α : Matrix (Fin 2) (Fin 2) ℤ,
    Complex.exp (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * B * (α.map Int.cast)ᵀ).trace : ℝ))

/-- Definitional unfolding of `gl2ThetaHat`. -/
theorem gl2ThetaHat_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaHat A B =
      ∑' α : Matrix (Fin 2) (Fin 2) ℤ,
        Complex.exp
          (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * B * (α.map Int.cast)ᵀ).trace : ℝ)) := rfl

/-- Specializing the second matrix argument of `gl2ThetaHat` to $1$ recovers `gl2Theta`. -/
@[simp]
theorem gl2ThetaHat_eq_gl2Theta_of_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaHat A 1 = gl2Theta A := by
  simp [gl2ThetaHat_def, gl2Theta_def]

/-- Specializing the first matrix argument of `gl2ThetaHat` to $1$ recovers `gl2Theta`. -/
@[simp]
theorem gl2ThetaHat_one_left (B : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaHat 1 B = gl2Theta B := by
  rw [gl2ThetaHat_def, gl2Theta_def]
  let e : Matrix (Fin 2) (Fin 2) ℤ ≃ Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose }
  rw [← e.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  have htr :
      (1 * (e α).map (Int.cast : ℤ → ℝ) * B * ((e α).map (Int.cast : ℤ → ℝ))ᵀ).trace =
        (B * α.map (Int.cast : ℤ → ℝ) * (α.map (Int.cast : ℤ → ℝ))ᵀ).trace := by
    simp only [e, Equiv.coe_fn_mk, Matrix.one_mul, ← Matrix.transpose_map,
      Matrix.transpose_transpose]
    rw [Matrix.trace_mul_comm (αᵀ.map (Int.cast : ℤ → ℝ) * B), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (α.map (Int.cast : ℤ → ℝ) * αᵀ.map (Int.cast : ℤ → ℝ)) B,
      Matrix.mul_assoc]
  rw [htr]

/-! ### General Euclidean Gaussian Poisson summation for positive-definite matrices -/

private theorem _root_.ContinuousLinearEquiv.fourier_comp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : E ≃L[ℝ] E) {f : E → ℂ} {y : E} :
    𝓕 (f ∘ e) y =
      |LinearMap.det (e.toLinearEquiv.toLinearMap)|⁻¹ •
        𝓕 f (ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] E) y) := by
  have hdet_mul :
      LinearMap.det (e.toLinearEquiv.toLinearMap) *
        LinearMap.det (e.symm.toLinearEquiv.toLinearMap) = 1 := by
    rw [← map_mul]
    convert map_one LinearMap.det
    ext x
    exact e.apply_symm_apply x
  have hdet_ne : LinearMap.det (e.toLinearEquiv.toLinearMap) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hdet_mul
  change (∫ x : E, Real.fourierChar (-⟪x, y⟫_ℝ) • f (e x)) =
    |LinearMap.det (e.toLinearEquiv.toLinearMap)|⁻¹ •
      (∫ u : E, Real.fourierChar (-⟪u, ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] E) y⟫_ℝ) • f u)
  have hinner : ∀ x : E,
      ⟪x, y⟫_ℝ = ⟪e x, ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] E) y⟫_ℝ := fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp
  simp_rw [hinner]
  let g : E → ℂ := fun u ↦
    |LinearMap.det (e.toLinearEquiv.toLinearMap)|⁻¹ •
      (Real.fourierChar (-⟪u, ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] E) y⟫_ℝ) • f u)
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume MeasurableSet.univ (fun x _ ↦ e.hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn g
  rw [Set.image_univ, e.surjective.range_eq, MeasureTheory.setIntegral_univ,
    MeasureTheory.setIntegral_univ] at hcov
  have hcov_lhs :
      (∫ u : E, g u) =
        |LinearMap.det (e.toLinearEquiv.toLinearMap)|⁻¹ •
          (∫ u : E, Real.fourierChar
            (-⟪u, ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] E) y⟫_ℝ) • f u) := by
    simp only [g]
    exact MeasureTheory.integral_smul _ _
  have hcov_rhs :
      (∫ x : E, |(e : E →L[ℝ] E).det| • g (e x)) =
        ∫ x : E, Real.fourierChar
          (-⟪e x, ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] E) y⟫_ℝ) • f (e x) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [smul_smul]
    change (|LinearMap.det (e.toLinearEquiv.toLinearMap)| *
      |LinearMap.det (e.toLinearEquiv.toLinearMap)|⁻¹) • _ = _
    rw [mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), one_smul]
  rw [← hcov_lhs, hcov, hcov_rhs]

section QuadraticPoisson

variable {ι : Type*} [Fintype ι]

/-- Equivalence between integer coordinate vectors `ι → ℤ` and the standard $\mathbb{Z}$-lattice
in `EuclideanSpace ℝ ι`. -/
private def stdEuclideanLatticeEquiv :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.restrictScalars ℤ).equivFun.symm

private theorem stdEuclideanLatticeEquiv_ofLp (u : ι → ℤ) :
    ((stdEuclideanLatticeEquiv u : EuclideanSpace ℝ ι)).ofLp = Int.cast ∘ u := by
  let o := EuclideanSpace.basisFun ι ℝ
  ext i
  have hrepr :
      o.repr (((o.toBasis.restrictScalars ℤ).equivFun.symm u :
        Submodule.span ℤ (Set.range o.toBasis)) : EuclideanSpace ℝ ι) i = (u i : ℝ) := by
    rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  simpa [stdEuclideanLatticeEquiv, o] using hrepr

/-- Schwartz Gaussian $x \mapsto \exp(-\pi\, x^\top M x)$ on `EuclideanSpace ℝ ι` obtained by
pulling back `SchwartzMap.gaussian` along the symmetric square root of `M`. -/
private def posDefGaussianSchwartz [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    𝓢(EuclideanSpace ℝ ι, ℂ) :=
  let B := CFC.sqrt M
  have hBdet : B.det ≠ 0 := by
    have hBdet_eq : B.det = Real.sqrt M.det := by
      simpa [B] using hM.posSemidef.det_sqrt
    rw [hBdet_eq]
    exact (Real.sqrt_pos.mpr hM.det_pos).ne'
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (B.toEuclideanCLE hBdet)
    (SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))

private theorem posDefGaussianSchwartz_apply [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) :
    posDefGaussianSchwartz hM x =
      Complex.exp (-(Real.pi : ℂ) * ((dotProduct x.ofLp (M.mulVec x.ofLp)) : ℝ)) := by
  set B := CFC.sqrt M
  have hBsymm : Bᴴ = B :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
  have hBB : Bᴴ * (1 : Matrix ι ι ℝ) * B = M := by
    rw [Matrix.mul_one, hBsymm]
    exact CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hnorm : ‖B.toEuclideanLin x‖ ^ 2 = dotProduct x.ofLp (M.mulVec x.ofLp) := by
    rw [← real_inner_self_eq_norm_sq]
    have hq := Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix ι ι ℝ) x
    rw [hBB] at hq
    simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using hq
  simp only [posDefGaussianSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, Matrix.toEuclideanCLE_apply, SchwartzMap.gaussian_apply]
  rw [← Complex.ofReal_pow, hnorm]

private theorem summable_exp_neg_pi_quadratic {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Summable fun u : ι → ℤ ↦
      Complex.exp
        (-(Real.pi : ℂ) * ((dotProduct (Int.cast ∘ u) (M.mulVec (Int.cast ∘ u))) : ℝ)) := by
  classical
  let o := EuclideanSpace.basisFun ι ℝ
  have h := ZLattice.summable_poisson_left
    (Submodule.span ℤ (Set.range o.toBasis)) (posDefGaussianSchwartz hM) 0
  rw [← stdEuclideanLatticeEquiv.toEquiv.summable_iff] at h
  refine h.congr fun u ↦ ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, zero_add, posDefGaussianSchwartz_apply,
    stdEuclideanLatticeEquiv_ofLp]

private theorem fourier_posDefGaussianSchwartz [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (y : EuclideanSpace ℝ ι) :
    𝓕 (posDefGaussianSchwartz hM : EuclideanSpace ℝ ι → ℂ) y =
      ((Real.sqrt M.det : ℝ) : ℂ)⁻¹ * posDefGaussianSchwartz hM.inv y := by
  set B := CFC.sqrt M
  have hBdet_eq : B.det = Real.sqrt M.det := by
    simpa [B] using hM.posSemidef.det_sqrt
  have hBdet_pos : 0 < B.det := hBdet_eq ▸ Real.sqrt_pos.mpr hM.det_pos
  have hBdet : B.det ≠ 0 := hBdet_pos.ne'
  set e := B.toEuclideanCLE hBdet
  have hb : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hcoe : (posDefGaussianSchwartz hM : EuclideanSpace ℝ ι → ℂ) =
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) hb : EuclideanSpace ℝ ι → ℂ) ∘ e := rfl
  have hadj :
      ContinuousLinearMap.adjoint (e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) y =
        (CFC.sqrt M⁻¹).toEuclideanLin y := by
    have hsymm_coe :
        (e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ :=
      ContinuousLinearMap.ext fun z ↦ by
        rw [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply,
          Matrix.toEuclideanCLM_apply]
    have hBinv_symm : (B⁻¹)ᴴ = CFC.sqrt M⁻¹ := by
      have hBsymm : Bᴴ = B :=
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
      rw [Matrix.conjTranspose_nonsing_inv, hBsymm]
      exact hM.posSemidef.inv_sqrt
    rw [hsymm_coe, Matrix.adjoint_toEuclideanCLM, hBinv_symm, Matrix.toEuclideanCLM_apply]
  rw [hcoe, e.fourier_comp, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb,
    div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul, hadj]
  have hdet_e : LinearMap.det (e.toLinearEquiv.toLinearMap) = Real.sqrt M.det := by
    simp [e, hBdet_eq]
  rw [hdet_e, abs_of_pos (Real.sqrt_pos.mpr hM.det_pos), Complex.real_smul, Complex.ofReal_inv]
  congr 1
  rw [posDefGaussianSchwartz_apply hM.inv]
  have hnorm :
      ‖(CFC.sqrt M⁻¹).toEuclideanLin y‖ ^ 2 = dotProduct y.ofLp (M⁻¹.mulVec y.ofLp) := by
    have hSsymm : (CFC.sqrt M⁻¹)ᴴ = CFC.sqrt M⁻¹ :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M⁻¹)).isHermitian.eq
    have hSS : (CFC.sqrt M⁻¹)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt M⁻¹ = M⁻¹ := by
      rw [Matrix.mul_one, hSsymm]
      exact CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg
    rw [← real_inner_self_eq_norm_sq]
    have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt M⁻¹) (1 : Matrix ι ι ℝ) y
    rw [hSS] at hq
    simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using hq
  rw [← Complex.ofReal_pow ‖(CFC.sqrt M⁻¹).toEuclideanLin y‖ 2, hnorm]
  congr 1
  field_simp

private theorem tsum_exp_neg_pi_quadratic_inv [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (∑' u : ι → ℤ,
        Complex.exp
          (-(Real.pi : ℂ) * ((dotProduct (Int.cast ∘ u) (M.mulVec (Int.cast ∘ u))) : ℝ))) =
      ((Real.sqrt M.det : ℝ) : ℂ)⁻¹ *
        ∑' u : ι → ℤ,
          Complex.exp
            (-(Real.pi : ℂ) * ((dotProduct (Int.cast ∘ u) (M⁻¹.mulVec (Int.cast ∘ u))) : ℝ)) := by
  let o := EuclideanSpace.basisFun ι ℝ
  have hps := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis
    (posDefGaussianSchwartz hM) o 0
  rw [← o.coe_toBasis] at hps
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, fourier_posDefGaussianSchwartz hM] at hps
  rw [tsum_mul_left] at hps
  rw [← stdEuclideanLatticeEquiv.toEquiv.tsum_eq] at hps
  conv_rhs at hps =>
    enter [2]
    rw [← stdEuclideanLatticeEquiv.toEquiv.tsum_eq]
  simpa only [LinearEquiv.coe_toEquiv, posDefGaussianSchwartz_apply,
    stdEuclideanLatticeEquiv_ofLp] using hps

end QuadraticPoisson

/-! ### Summability, column factorization, splitting, and $\mathrm{GL}_2(\mathbb{Z})$-invariance -/

/-- Absolute convergence of the two-dimensional lattice theta series for positive-definite `A`. -/
theorem summable_lattice2DTheta_term {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    Summable fun u : Fin 2 → ℤ ↦
      Complex.exp
        (-(Real.pi : ℂ) * ((dotProduct (Int.cast ∘ u) (A.mulVec (Int.cast ∘ u))) : ℝ)) :=
  summable_exp_neg_pi_quadratic hA

/-- Equivalence splitting a $2 \times 2$ matrix into its two columns. -/
private def matrixColsEquiv (R : Type*) : Matrix (Fin 2) (Fin 2) R ≃ (Fin 2 → R) × (Fin 2 → R) where
  toFun M := (fun i ↦ M i 0, fun i ↦ M i 1)
  invFun p := Matrix.of fun i j ↦ if j = 0 then p.1 i else p.2 i
  left_inv M := by ext i j; fin_cases j <;> simp
  right_inv p := by ext i <;> simp

private theorem trace_mul_self_transpose_eq_add_cols (A M : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * M * Mᵀ).trace =
      dotProduct (fun i ↦ M i 0) (A.mulVec (fun i ↦ M i 0)) +
        dotProduct (fun i ↦ M i 1) (A.mulVec (fun i ↦ M i 1)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Absolute convergence of the $2 \times 2$ integer-matrix theta series for positive-definite
`A`. -/
theorem summable_gl2Theta_term {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    Summable fun α : Matrix (Fin 2) (Fin 2) ℤ ↦
      Complex.exp (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace : ℝ)) := by
  have hf := (summable_lattice2DTheta_term hA).norm
  have hprod := summable_mul_of_summable_norm hf hf
  rw [← (matrixColsEquiv ℤ).symm.summable_iff]
  refine hprod.congr fun p ↦ ?_
  set α : Matrix (Fin 2) (Fin 2) ℤ := (matrixColsEquiv ℤ).symm p
  have hc0 : (fun i ↦ (α.map (Int.cast : ℤ → ℝ)) i 0) = Int.cast ∘ p.1 := by
    ext i
    simp [α, matrixColsEquiv]
  have hc1 : (fun i ↦ (α.map (Int.cast : ℤ → ℝ)) i 1) = Int.cast ∘ p.2 := by
    ext i
    simp [α, matrixColsEquiv]
  rw [← Complex.exp_add, Function.comp_apply, trace_mul_self_transpose_eq_add_cols, hc0, hc1]
  congr 1
  push_cast
  ring

/-- Absolute convergence of the nonsingular-matrix theta series $\Theta^*(0 \mid \imath A)$ for
positive-definite `A`. -/
theorem summable_gl2ThetaStar_term {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    Summable fun α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } ↦
      Complex.exp
        (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ)) :=
  (summable_gl2Theta_term hA).subtype _

/-- Absolute convergence of the singular-matrix theta series $\Xi(0 \mid \imath A)$ for
positive-definite `A`. -/
theorem summable_gl2ThetaSingular_term {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    Summable fun α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det = 0 } ↦
      Complex.exp
        (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ)) :=
  (summable_gl2Theta_term hA).subtype _

/-- For positive-definite $A$, the $2 \times 2$ matrix theta constant factors as the square of the
two-dimensional lattice theta series: $\Theta(0 \mid \imath A) = \theta_{\mathbb{Z}^2}(A)^2$. -/
theorem gl2Theta_eq_sq_lattice2DTheta {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2Theta A = (lattice2DTheta A) ^ 2 := by
  have hf := (summable_lattice2DTheta_term hA).norm
  rw [sq, lattice2DTheta_def, tsum_mul_tsum_of_summable_norm hf hf, gl2Theta_def,
    ← (matrixColsEquiv ℤ).symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  set α : Matrix (Fin 2) (Fin 2) ℤ := (matrixColsEquiv ℤ).symm p
  have hc0 : (fun i ↦ (α.map (Int.cast : ℤ → ℝ)) i 0) = Int.cast ∘ p.1 := by
    ext i
    simp [α, matrixColsEquiv]
  have hc1 : (fun i ↦ (α.map (Int.cast : ℤ → ℝ)) i 1) = Int.cast ∘ p.2 := by
    ext i
    simp [α, matrixColsEquiv]
  rw [← Complex.exp_add, trace_mul_self_transpose_eq_add_cols, hc0, hc1]
  congr 1
  push_cast
  ring

/-- Splitting of the $\mathrm{GL}_2$ theta constant into nonsingular and singular integer matrices:
$\Theta(0 \mid \imath A) = \Theta^*(0 \mid \imath A) + \Xi(0 \mid \imath A)$ for positive-definite
`A`. -/
theorem gl2Theta_eq_add {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2Theta A = gl2ThetaStar A + gl2ThetaSingular A := by
  classical
  have h := (summable_gl2Theta_term hA).tsum_subtype_add_tsum_subtype_compl
    (s := { α : Matrix (Fin 2) (Fin 2) ℤ | α.det ≠ 0 })
  have hcompl :
      ({ α : Matrix (Fin 2) (Fin 2) ℤ | α.det ≠ 0 }ᶜ : Set (Matrix (Fin 2) (Fin 2) ℤ)) =
        { α : Matrix (Fin 2) (Fin 2) ℤ | α.det = 0 } := by ext α; simp
  rw [hcompl] at h
  rw [gl2Theta_def, gl2ThetaStar_def, gl2ThetaSingular_def]
  exact h.symm

/-- Subtraction form $\Theta^*(0 \mid \imath A) = \Theta(0 \mid \imath A) - \Xi(0 \mid \imath A)$
for positive-definite `A`. -/
theorem gl2ThetaStar_eq_sub {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2ThetaStar A = gl2Theta A - gl2ThetaSingular A :=
  eq_sub_of_add_eq (gl2Theta_eq_add hA).symm

/-- Left-multiplication equivalence on $\mathrm{Mat}_2(\mathbb{Z})$ by an element of
$\mathrm{GL}_2(\mathbb{Z})$. -/
private def gl2ZMulLeftEquiv (γ : GL (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ ≃ Matrix (Fin 2) (Fin 2) ℤ where
  toFun α := (γ : Matrix (Fin 2) (Fin 2) ℤ) * α
  invFun α := (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * α
  left_inv α := by dsimp only; rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  right_inv α := by dsimp only; rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

private theorem trace_conj_gl2Z (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℤ)
    (α : Matrix (Fin 2) (Fin 2) ℤ) :
    let Γ := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)
    ((Γᵀ * A * Γ) * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace =
      (A * (((γ : Matrix (Fin 2) (Fin 2) ℤ) * α).map Int.cast) *
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) * α).map Int.cast)ᵀ).trace := by
  intro Γ
  have hcast :
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) * α).map (Int.cast : ℤ → ℝ)) =
        Γ * α.map (Int.cast : ℤ → ℝ) := by
    simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      (Int.castRingHom ℝ).mapMatrix.map_mul (γ : Matrix (Fin 2) (Fin 2) ℤ) α
  calc
    ((Γᵀ * A * Γ) * α.map Int.cast * (α.map Int.cast)ᵀ).trace
      = (Γᵀ * (A * (Γ * α.map Int.cast) * (α.map Int.cast)ᵀ)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((A * (Γ * α.map Int.cast) * (α.map Int.cast)ᵀ) * Γᵀ).trace :=
          Matrix.trace_mul_comm _ _
    _ = (A * (((γ : Matrix (Fin 2) (Fin 2) ℤ) * α).map Int.cast) *
          (((γ : Matrix (Fin 2) (Fin 2) ℤ) * α).map Int.cast)ᵀ).trace := by
          rw [hcast, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]

/-- $\mathrm{GL}_2(\mathbb{Z})$-conjugation invariance of `gl2Theta`: for every real $2 \times 2$
matrix $A$ and $\gamma \in \mathrm{GL}_2(\mathbb{Z})$, $\Theta(0 \mid \imath \Gamma^\top A \Gamma)
= \Theta(0 \mid \imath A)$. -/
theorem gl2Theta_conj_gl2Z (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℤ) :
    gl2Theta
        (((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))ᵀ * A *
          ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))) =
      gl2Theta A := by
  rw [gl2Theta_def, gl2Theta_def]
  conv_rhs => rw [← (gl2ZMulLeftEquiv γ).tsum_eq]
  refine tsum_congr fun α ↦ ?_
  rw [trace_conj_gl2Z A γ α]
  rfl

/-- $\mathrm{GL}_2(\mathbb{Z})$-conjugation invariance of the truncated series `gl2ThetaStar`. -/
theorem gl2ThetaStar_conj_gl2Z (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℤ) :
    gl2ThetaStar
        (((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))ᵀ * A *
          ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))) =
      gl2ThetaStar A := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero γ
  let e : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } ≃
      { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } :=
    (gl2ZMulLeftEquiv γ).subtypeEquiv fun α ↦ by
      simp [gl2ZMulLeftEquiv, Matrix.det_mul, hdet]
  rw [gl2ThetaStar_def, gl2ThetaStar_def]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  rw [trace_conj_gl2Z A γ α.1]
  rfl

/-- $\mathrm{GL}_2(\mathbb{Z})$-conjugation invariance of the singular series `gl2ThetaSingular`. -/
theorem gl2ThetaSingular_conj_gl2Z (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℤ) :
    gl2ThetaSingular
        (((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))ᵀ * A *
          ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))) =
      gl2ThetaSingular A := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero γ
  let e : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det = 0 } ≃
      { α : Matrix (Fin 2) (Fin 2) ℤ // α.det = 0 } :=
    (gl2ZMulLeftEquiv γ).subtypeEquiv fun α ↦ by
      simp [gl2ZMulLeftEquiv, Matrix.det_mul, hdet]
  rw [gl2ThetaSingular_def, gl2ThetaSingular_def]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  rw [trace_conj_gl2Z A γ α.1]
  rfl

/-! ### Two-sided Kronecker quadratic form and summability of `gl2ThetaHat` -/

private def matrixProdEquiv (R : Type*) : Matrix (Fin 2) (Fin 2) R ≃ (Fin 2 × Fin 2 → R) where
  toFun M p := M p.1 p.2
  invFun u := Matrix.of fun i j ↦ u (i, j)
  left_inv M := by ext i j; rfl
  right_inv u := by ext ⟨i, j⟩; rfl

private theorem trace_two_sided_eq_kronecker_dotProduct (A B M : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * M * B * Mᵀ).trace =
      dotProduct (matrixProdEquiv ℝ M) (((A ⊗ₖ Bᵀ)).mulVec (matrixProdEquiv ℝ M)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Matrix.kroneckerMap_apply, matrixProdEquiv, Equiv.coe_fn_mk,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem posDef_kronecker {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  set S := CFC.sqrt A ⊗ₖ CFC.sqrt B
  have hS : Sᴴ * S = A ⊗ₖ B := by
    have hSA : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
      rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hSB : (CFC.sqrt B)ᴴ * CFC.sqrt B = B := by
      rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hSA, hSB]
  have hunit : IsUnit (A ⊗ₖ B) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hA.det_pos.ne') (pow_ne_zero _ hB.det_pos.ne')
  rw [← hS] at hunit ⊢
  exact (Matrix.posSemidef_conjTranspose_mul_self S).posDef_iff_isUnit.mpr hunit

private theorem inv_kronecker {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
    Matrix.one_kronecker_one]

/-- Absolute convergence of the two-sided matrix theta series $\hat{\Theta}(0 \mid A, B)$ for
positive-definite $A$ and $B$. -/
theorem summable_gl2ThetaHat_term {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Summable fun α : Matrix (Fin 2) (Fin 2) ℤ ↦
      Complex.exp
        (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * B * (α.map Int.cast)ᵀ).trace : ℝ)) := by
  have hK : (A ⊗ₖ Bᵀ).PosDef := posDef_kronecker hA hB.transpose
  have hsum := summable_exp_neg_pi_quadratic hK
  rw [← (matrixProdEquiv ℤ).summable_iff] at hsum
  refine hsum.congr fun α ↦ ?_
  have hcast : (Int.cast : ℤ → ℝ) ∘ matrixProdEquiv ℤ α = matrixProdEquiv ℝ (α.map Int.cast) := by
    ext ⟨i, j⟩
    rfl
  rw [Function.comp_apply, hcast, ← trace_two_sided_eq_kronecker_dotProduct]

/-! ### Exact Gaussian duality laws and counterexample to the $1/2$ exponent -/

/-- Poisson summation (Gaussian inversion) for the rank-$2$ integer-lattice theta series: for
positive-definite $A$, $\theta_{\mathbb{Z}^2}(A) = (\det A)^{-1/2}\,\theta_{\mathbb{Z}^2}(A^{-1})$.
-/
theorem lattice2DTheta_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    lattice2DTheta A = ((Real.sqrt A.det : ℝ) : ℂ)⁻¹ * lattice2DTheta A⁻¹ := by
  simpa only [lattice2DTheta_def] using tsum_exp_neg_pi_quadratic_inv hA

/-- Exact Gaussian duality law for the $\mathrm{GL}_2$ matrix theta constant: for positive-definite
$A \in \mathrm{Mat}_2(\mathbb{R})$, $\Theta(0 \mid \imath A) = (\det A)^{-1}\,
\Theta(0 \mid \imath A^{-1})$ (with determinant exponent $-1$, not $-1/2$). -/
theorem gl2Theta_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2Theta A = (A.det : ℂ)⁻¹ * gl2Theta A⁻¹ := by
  rw [gl2Theta_eq_sq_lattice2DTheta hA, gl2Theta_eq_sq_lattice2DTheta hA.inv, lattice2DTheta_inv hA,
    mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hA.det_pos.le]

/-- Inverted form of the $\mathrm{GL}_2$ matrix theta duality law: for positive-definite $A$,
$\Theta(0 \mid \imath A^{-1}) = (\det A)\,\Theta(0 \mid \imath A)$. -/
theorem gl2Theta_nonsing_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2Theta A⁻¹ = (A.det : ℂ) * gl2Theta A := by
  have hdet : (A.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.det_pos.ne'
  rw [gl2Theta_inv hA, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]

/-- Gram-matrix duality law on $\mathrm{GL}_2(\mathbb{R})$: for $g \in \mathrm{GL}_2(\mathbb{R})$,
$\Theta(0 \mid \imath (g^\top g)^{-1}) = (\det g)^2\,\Theta(0 \mid \imath g^\top g)$. -/
theorem gl2Theta_inv_gram (g : GL (Fin 2) ℝ) :
    gl2Theta ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 : ℂ) *
        gl2Theta ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set G : Matrix (Fin 2) (Fin 2) ℝ := ↑g
  have hpos : (Gᵀ * G).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self G (Matrix.mulVec_injective_of_isUnit g.isUnit)
  rw [gl2Theta_nonsing_inv hpos, Matrix.det_mul, Matrix.det_transpose, ← sq, Complex.ofReal_pow]

/-- Four-dimensional Poisson summation for the two-sided matrix theta constant: for
positive-definite $A, B \in \mathrm{Mat}_2(\mathbb{R})$,
$\hat{\Theta}(0 \mid A, B) = (\det A \cdot \det B)^{-1}\,\hat{\Theta}(0 \mid A^{-1}, B^{-1})$. -/
theorem gl2ThetaHat_inv {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    gl2ThetaHat A B = ((A.det * B.det : ℝ) : ℂ)⁻¹ * gl2ThetaHat A⁻¹ B⁻¹ := by
  have hK : (A ⊗ₖ Bᵀ).PosDef := posDef_kronecker hA hB.transpose
  have hps := tsum_exp_neg_pi_quadratic_inv hK
  have hdetK : Real.sqrt (A ⊗ₖ Bᵀ).det = A.det * B.det := by
    have hab : 0 ≤ A.det * B.det := mul_nonneg hA.det_pos.le hB.det_pos.le
    rw [Matrix.det_kronecker, Matrix.det_transpose, Fintype.card_fin, ← mul_pow, Real.sqrt_sq hab]
  have hinvK : (A ⊗ₖ Bᵀ)⁻¹ = A⁻¹ ⊗ₖ (B⁻¹)ᵀ := by
    rw [inv_kronecker hA hB.transpose, Matrix.transpose_nonsing_inv]
  rw [hdetK, hinvK] at hps
  rw [← (matrixProdEquiv ℤ).tsum_eq] at hps
  conv_rhs at hps =>
    enter [2]
    rw [← (matrixProdEquiv ℤ).tsum_eq]
  rw [gl2ThetaHat_def, gl2ThetaHat_def]
  refine Eq.trans ?_ (Eq.trans hps ?_)
  · refine tsum_congr fun α ↦ ?_
    have hcast :
        (Int.cast : ℤ → ℝ) ∘ matrixProdEquiv ℤ α = matrixProdEquiv ℝ (α.map Int.cast) := by
      ext ⟨i, j⟩
      rfl
    rw [hcast, ← trace_two_sided_eq_kronecker_dotProduct]
  · congr 1
    refine tsum_congr fun α ↦ ?_
    have hcast :
        (Int.cast : ℤ → ℝ) ∘ matrixProdEquiv ℤ α = matrixProdEquiv ℝ (α.map Int.cast) := by
      ext ⟨i, j⟩
      rfl
    rw [hcast, ← trace_two_sided_eq_kronecker_dotProduct]

/-- Every value of `gl2Theta` has zero imaginary part. -/
@[simp]
theorem gl2Theta_im (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (gl2Theta A).im = 0 := by
  rw [gl2Theta_def]
  have hreal :
      (∑' α : Matrix (Fin 2) (Fin 2) ℤ,
          Complex.exp
            (-(Real.pi : ℂ) * ((A * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace : ℝ))) =
        ((∑' α : Matrix (Fin 2) (Fin 2) ℤ,
            Real.exp (-Real.pi * (A * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun α ↦ ?_
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

/-- For positive-definite $A$, the zero matrix contributes $1$ and all other terms are positive, so
`1 ≤ (gl2Theta A).re`. -/
theorem gl2Theta_re_ge_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    1 ≤ (gl2Theta A).re := by
  let f : Matrix (Fin 2) (Fin 2) ℤ → ℝ := fun α ↦
    Real.exp (-Real.pi * (A * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace)
  have hsumC : Summable fun α : Matrix (Fin 2) (Fin 2) ℤ ↦ ((f α : ℝ) : ℂ) :=
    (summable_gl2Theta_term hA).congr fun α ↦ by simp only [f, Complex.ofReal_exp]; push_cast; rfl
  have hsumR : Summable f := Complex.summable_ofReal.mp hsumC
  have heq : gl2Theta A = ((∑' α, f α : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, gl2Theta_def]
    exact tsum_congr fun α ↦ by simp only [f, Complex.ofReal_exp]; push_cast; rfl
  rw [heq, Complex.ofReal_re]
  have hle := hsumR.le_tsum (0 : Matrix (Fin 2) (Fin 2) ℤ) fun α _ ↦ (Real.exp_pos _).le
  simpa [f] using hle

/-- For positive-definite $A$, `gl2Theta A` is nonzero. -/
theorem gl2Theta_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    gl2Theta A ≠ 0 := by
  intro h0
  have hre := gl2Theta_re_ge_one hA
  rw [h0, Complex.zero_re] at hre
  linarith

/-- Concrete positive-definite witness $A = 4 I_2$ ($\det A = 16$, $\sqrt{\det A} = 4$) showing
that the $\mathrm{GL}_2$ matrix theta inversion law carries determinant exponent $1$ rather than
$1/2$: $\Theta(0 \mid \imath A^{-1}) = 16\,\Theta(0 \mid \imath A)$, while both
$\Theta(0 \mid \imath A^{-1}) = \sqrt{\det A}\,\Theta(0 \mid \imath A)$ and
$\Theta(0 \mid \imath A) = (\sqrt{\det A})^{\pm 1}\,\Theta(0 \mid \imath A^{-1})$ fail. -/
theorem gl2Theta_four_smul_one_ne_sqrt_det :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    A.PosDef ∧
      gl2Theta A⁻¹ = 16 * gl2Theta A ∧
      gl2Theta A⁻¹ ≠ ((Real.sqrt A.det : ℝ) : ℂ) * gl2Theta A ∧
      gl2Theta A ≠ ((Real.sqrt A.det : ℝ) : ℂ) * gl2Theta A⁻¹ ∧
      gl2Theta A ≠ ((Real.sqrt A.det : ℝ) : ℂ)⁻¹ * gl2Theta A⁻¹ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  have hA : A.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hdet : A.det = 16 := by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  have hsqrt : Real.sqrt A.det = 4 := by
    rw [hdet, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hinv : gl2Theta A⁻¹ = 16 * gl2Theta A := by simpa [hdet] using gl2Theta_nonsing_inv hA
  have hne0 : gl2Theta A ≠ 0 := gl2Theta_ne_zero hA
  refine ⟨hA, hinv, ?_, ?_, ?_⟩
  · intro hbad; rw [hinv, hsqrt] at hbad; push_cast at hbad; apply hne0
    linear_combination (1 / 12 : ℂ) * hbad
  · intro hbad; rw [hinv, hsqrt] at hbad; push_cast at hbad; apply hne0
    linear_combination -(1 / 63 : ℂ) * hbad
  · intro hbad; rw [hinv, hsqrt] at hbad; push_cast at hbad; apply hne0
    linear_combination -(1 / 3 : ℂ) * hbad

/-! ### General complex-symmetric matrix theta duality -/

section ComplexThetaDuality

open scoped ContDiff Nat

/-- The complex-parametrized rank-$2$ integer-lattice theta series
$\theta_{\mathbb{Z}^2}(T) = \sum_{u \in \mathbb{Z}^2} \exp(\imath \pi\, u^\top T u)$ associated
with a complex $2 \times 2$ matrix $T$. -/
@[expose] def lattice2DThetaC (T : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑' u : Fin 2 → ℤ,
    Complex.exp (Complex.I * Real.pi * dotProduct (Int.cast ∘ u) (T.mulVec (Int.cast ∘ u)))

/-- Definitional unfolding of `lattice2DThetaC`. -/
theorem lattice2DThetaC_def (T : Matrix (Fin 2) (Fin 2) ℂ) :
    lattice2DThetaC T =
      ∑' u : Fin 2 → ℤ,
        Complex.exp
          (Complex.I * Real.pi * dotProduct (Int.cast ∘ u) (T.mulVec (Int.cast ∘ u))) := rfl

private theorem im_dotProduct_ofReal_mulVec (T : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℝ) :
    (dotProduct (Complex.ofReal ∘ v) (T.mulVec (Complex.ofReal ∘ v))).im =
      dotProduct v ((T.map Complex.im).mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.map_apply, Fin.sum_univ_two,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

private theorem im_trace_mul_map_ofReal (T : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (T * M.map Complex.ofReal * (M.map Complex.ofReal)ᵀ).trace.im =
      ((T.map Complex.im) * M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Fin.sum_univ_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Absolute convergence of `lattice2DThetaC` when `T.map Complex.im` is positive definite. -/
theorem summable_lattice2DThetaC_term {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTim : (T.map Complex.im).PosDef) :
    Summable fun u : Fin 2 → ℤ ↦
      Complex.exp
        (Complex.I * Real.pi * dotProduct (Int.cast ∘ u) (T.mulVec (Int.cast ∘ u))) := by
  refine Summable.of_norm ((summable_lattice2DTheta_term hTim).norm.congr fun u ↦ ?_)
  have hcast : (Int.cast : ℤ → ℂ) ∘ u = Complex.ofReal ∘ ((Int.cast : ℤ → ℝ) ∘ u) := by
    ext i; simp
  have hre : ∀ z : ℂ, (Complex.I * Real.pi * z).re = -Real.pi * z.im := fun z ↦ by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, Complex.norm_exp, hcast, hre, im_dotProduct_ofReal_mulVec]
  simp

/-- Absolute convergence of `gl2ThetaC` when `T.map Complex.im` is positive definite. -/
theorem summable_gl2ThetaC_term {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTim : (T.map Complex.im).PosDef) :
    Summable fun α : Matrix (Fin 2) (Fin 2) ℤ ↦
      Complex.exp (Complex.I * Real.pi * (T * (α.map Int.cast) * (α.map Int.cast)ᵀ).trace) := by
  refine Summable.of_norm ((summable_gl2Theta_term hTim).norm.congr fun α ↦ ?_)
  have hcast :
      (α.map (Int.cast : ℤ → ℂ)) = (α.map (Int.cast : ℤ → ℝ)).map Complex.ofReal := by
    ext i j; simp
  have hre : ∀ z : ℂ, (Complex.I * Real.pi * z).re = -Real.pi * z.im := fun z ↦ by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, Complex.norm_exp, hcast, ← Matrix.transpose_map, hre,
    im_trace_mul_map_ofReal]
  simp [Matrix.transpose_map]

private theorem trace_mul_self_transpose_eq_add_cols_complex (T M : Matrix (Fin 2) (Fin 2) ℂ) :
    (T * M * Mᵀ).trace =
      dotProduct (fun i ↦ M i 0) (T.mulVec (fun i ↦ M i 0)) +
        dotProduct (fun i ↦ M i 1) (T.mulVec (fun i ↦ M i 1)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Column factorization of the complex-parametrized matrix theta constant when `T.map Complex.im`
is positive definite: $\Theta(0 \mid T) = \theta_{\mathbb{Z}^2}(T)^2$. -/
theorem gl2ThetaC_eq_sq_lattice2DThetaC {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTim : (T.map Complex.im).PosDef) :
    gl2ThetaC T = (lattice2DThetaC T) ^ 2 := by
  have hf := (summable_lattice2DThetaC_term hTim).norm
  rw [sq, lattice2DThetaC_def, tsum_mul_tsum_of_summable_norm hf hf, gl2ThetaC_def,
    ← (matrixColsEquiv ℤ).symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  set α : Matrix (Fin 2) (Fin 2) ℤ := (matrixColsEquiv ℤ).symm p
  have hc0 : (fun i ↦ (α.map (Int.cast : ℤ → ℂ)) i 0) = Int.cast ∘ p.1 := by
    ext i; simp [α, matrixColsEquiv]
  have hc1 : (fun i ↦ (α.map (Int.cast : ℤ → ℂ)) i 1) = Int.cast ∘ p.2 := by
    ext i; simp [α, matrixColsEquiv]
  rw [← Complex.exp_add, trace_mul_self_transpose_eq_add_cols_complex, hc0, hc1]
  congr 1
  ring

private theorem exists_congruence_diag_of_im_posDef {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      R.det ≠ 0 ∧ R * Rᵀ = T.map Complex.im ∧ R * Matrix.diagonal d * Rᵀ = T.map Complex.re := by
  set Y : Matrix (Fin 2) (Fin 2) ℝ := T.map Complex.im
  set X : Matrix (Fin 2) (Fin 2) ℝ := T.map Complex.re
  have hXsym : Xᵀ = X := by
    rw [show Xᵀ = (T.map Complex.re)ᵀ by rfl, ← Matrix.transpose_map, hTsym]
  set B : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt Y
  have hBT : Bᵀ = B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).isHermitian.eq
  have hBB : B * B = Y := CFC.sqrt_mul_sqrt_self Y hTim.posSemidef.nonneg
  have hBdet : B.det ≠ 0 := by
    have hdet : B.det = Real.sqrt Y.det := by simpa [B] using hTim.posSemidef.det_sqrt
    rw [hdet]; exact (Real.sqrt_pos.mpr hTim.det_pos).ne'
  have hBinvT : (B⁻¹)ᵀ = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hBT]
  set S : Matrix (Fin 2) (Fin 2) ℝ := B⁻¹ * X * B⁻¹
  have hSherm : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; change Sᵀ = S
    simp [S, Matrix.transpose_mul, hBinvT, hXsym, Matrix.mul_assoc]
  set U : Matrix (Fin 2) (Fin 2) ℝ := (hSherm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  set d : Fin 2 → ℝ := hSherm.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hSherm.eigenvectorUnitary
  have hUdet : U.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hUU
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  have hspec : S = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hSherm.spectral_theorem
  refine ⟨B * U, d, by rw [Matrix.det_mul]; exact mul_ne_zero hBdet hUdet, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul,
      hBT, hBB]
  · rw [Matrix.transpose_mul, hBT]
    calc
      B * U * Matrix.diagonal d * (Uᵀ * B) = B * (U * Matrix.diagonal d * Uᵀ) * B := by
        simp only [Matrix.mul_assoc]
      _ = B * (B⁻¹ * X * B⁻¹) * B := by rw [← hspec]
      _ = (B * B⁻¹) * X * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
      _ = X := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBdet),
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBdet), Matrix.one_mul, Matrix.mul_one]

private theorem complex_map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem det_map_ofReal (R : Matrix (Fin 2) (Fin 2) ℝ) :
    (R.map Complex.ofReal).det = (R.det : ℂ) := by
  change (R.map (Complex.ofRealHom : ℝ →+* ℂ)).det = _
  exact (Complex.ofRealHom.map_det R).symm

private theorem complex_diag_identities {T : Matrix (Fin 2) (Fin 2) ℂ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} {d : Fin 2 → ℝ}
    (hRdet : R.det ≠ 0) (hRR : R * Rᵀ = T.map Complex.im)
    (hRdR : R * Matrix.diagonal d * Rᵀ = T.map Complex.re) :
    let Rc : Matrix (Fin 2) (Fin 2) ℂ := R.map Complex.ofReal
    let Rinvc : Matrix (Fin 2) (Fin 2) ℂ := R⁻¹.map Complex.ofReal
    let z : Fin 2 → ℂ := fun j ↦ (1 : ℂ) - Complex.I * (d j : ℂ)
    let w : Fin 2 → ℂ := fun j ↦ (d j : ℂ) + Complex.I
    T = Rc * Matrix.diagonal w * Rcᵀ ∧
      -Complex.I • T = Rc * Matrix.diagonal z * Rcᵀ ∧
      T⁻¹ = Rinvcᵀ * Matrix.diagonal (fun j ↦ (w j)⁻¹) * Rinvc ∧
      -Complex.I • (-T⁻¹) = Rinvcᵀ * Matrix.diagonal (fun j ↦ (z j)⁻¹) * Rinvc ∧
      (-T⁻¹).map Complex.im = (R⁻¹)ᵀ * Matrix.diagonal (fun j ↦ ((d j) ^ 2 + 1)⁻¹) * R⁻¹ := by
  intro Rc Rinvc z w
  have hw_ne : ∀ j, w j ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0; simp [w] at him
  have hw_eq : ∀ j, w j = Complex.I * z j := fun j ↦ by
    simp only [w, z]
    calc
      (d j : ℂ) + Complex.I = Complex.I - Complex.I ^ 2 * (d j : ℂ) := by
          rw [Complex.I_sq]; ring
      _ = Complex.I * ((1 : ℂ) - Complex.I * (d j : ℂ)) := by ring
  have hT_split :
      T = (T.map Complex.re).map Complex.ofReal +
        Complex.I • (T.map Complex.im).map Complex.ofReal := by
    apply Matrix.ext; intro i j; apply Complex.ext <;> simp
  have hdiag_d : (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun j ↦ (d j : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hT_eq : T = Rc * Matrix.diagonal w * Rcᵀ := by
    have h1 :
        (T.map Complex.re).map Complex.ofReal = Rc * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Rcᵀ := by
      rw [← hRdR, complex_map_ofReal_mul, complex_map_ofReal_mul, hdiag_d, Matrix.transpose_map]
    have h2 : (T.map Complex.im).map Complex.ofReal = Rc * Rcᵀ := by
      rw [← hRR, complex_map_ofReal_mul, Matrix.transpose_map]
    have hdw : Matrix.diagonal w = Matrix.diagonal (fun j ↦ (d j : ℂ)) + Complex.I • 1 := by
      ext i j; by_cases h : i = j <;> simp [w, h]
    rw [hT_split, h1, h2, hdw, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
  have hnegIT : -Complex.I • T = Rc * Matrix.diagonal z * Rcᵀ := by
    rw [hT_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, w, z]
      calc
        -Complex.I * ((d i : ℂ) + Complex.I) =
            -(Complex.I * (d i : ℂ)) - Complex.I ^ 2 := by ring
        _ = (1 : ℂ) - Complex.I * (d i : ℂ) := by rw [Complex.I_sq]; ring
    · simp [h]
  have h1_map : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hRcRinvc : Rc * Rinvc = 1 := by
    rw [← complex_map_ofReal_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRdet), h1_map]
  have hRcTRinvcT : Rcᵀ * Rinvcᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← complex_map_ofReal_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRdet), h1_map, Matrix.transpose_one]
  have hTinv : T⁻¹ = Rinvcᵀ * Matrix.diagonal (fun j ↦ (w j)⁻¹) * Rinvc := by
    apply Matrix.inv_eq_right_inv
    rw [hT_eq]
    calc
      Rc * Matrix.diagonal w * Rcᵀ * (Rinvcᵀ * Matrix.diagonal (fun j ↦ (w j)⁻¹) * Rinvc)
        = Rc * (Matrix.diagonal w * (Rcᵀ * Rinvcᵀ) * Matrix.diagonal (fun j ↦ (w j)⁻¹)) *
            Rinvc := by simp only [Matrix.mul_assoc]
      _ = Rc * (Matrix.diagonal w * Matrix.diagonal (fun j ↦ (w j)⁻¹)) * Rinvc := by
            rw [hRcTRinvcT, Matrix.mul_one]
      _ = Rc * 1 * Rinvc := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun j ↦ w j * (w j)⁻¹) = (fun _ ↦ (1 : ℂ)) from
                funext fun j ↦ mul_inv_cancel₀ (hw_ne j),
              Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hRcRinvc]
  have hnegI_negTinv :
      -Complex.I • (-T⁻¹) = Rinvcᵀ * Matrix.diagonal (fun j ↦ (z j)⁻¹) * Rinvc := by
    rw [hTinv, smul_neg, neg_smul, neg_neg, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [hw_eq, mul_inv, ← mul_assoc, Complex.mul_inv_cancel Complex.I_ne_zero, one_mul]
    · simp [h]
  have hnegTinv_im :
      (-T⁻¹).map Complex.im = (R⁻¹)ᵀ * Matrix.diagonal (fun j ↦ ((d j) ^ 2 + 1)⁻¹) * R⁻¹ := by
    have hns : ∀ j, Complex.normSq (w j) = (d j) ^ 2 + 1 := fun j ↦ by
      simp [w, Complex.normSq_apply, sq]
    have him_w : ∀ j, (w j).im = 1 := fun j ↦ by simp [w]
    have hneg_diag :
        -Matrix.diagonal (fun j ↦ (w j)⁻¹) = Matrix.diagonal (fun j ↦ -(w j)⁻¹) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hTinv, ← Matrix.neg_mul, ← Matrix.mul_neg, hneg_diag]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Rinvc,
      Matrix.diagonal_apply, Fin.sum_univ_two, mul_ite, mul_zero, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    fin_cases i <;> fin_cases j <;> simp [hns, him_w] <;> ring
  exact ⟨hT_eq, hnegIT, hTinv, hnegI_negTinv, hnegTinv_im⟩

/-- For complex symmetric $T$ with positive-definite imaginary part, $\det T \neq 0$. -/
theorem det_ne_zero_of_im_posDef {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    T.det ≠ 0 := by
  obtain ⟨R, d, hRdet, hRR, hRdR⟩ := exists_congruence_diag_of_im_posDef hTsym hTim
  obtain ⟨hT_eq, -, -, -, -⟩ := complex_diag_identities hRdet hRR hRdR
  have hw_ne : ∀ j, ((d j : ℂ) + Complex.I) ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0; simp at him
  rw [hT_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_two, det_map_ofReal]
  have hRc_det : (R.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRdet
  exact mul_ne_zero (mul_ne_zero hRc_det (mul_ne_zero (hw_ne 0) (hw_ne 1))) hRc_det

/-- For complex symmetric $T$ with positive-definite imaginary part, $\det(-\imath T) \neq 0$. -/
theorem det_neg_I_smul_ne_zero {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    (-Complex.I • T).det ≠ 0 := by
  rw [Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
    (det_ne_zero_of_im_posDef hTsym hTim)

/-- Symmetry is preserved under $T \mapsto -T^{-1}$. -/
theorem neg_inv_transpose_eq {T : Matrix (Fin 2) (Fin 2) ℂ} (hTsym : Tᵀ = T) :
    (-T⁻¹)ᵀ = -T⁻¹ := by
  rw [Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hTsym]

/-- Positive-definiteness of $\mathrm{Im}(T)$ is preserved under $T \mapsto -T^{-1}$ for complex
symmetric $T$. -/
theorem neg_inv_im_posDef {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    ((-T⁻¹).map Complex.im).PosDef := by
  obtain ⟨R, d, hRdet, hRR, hRdR⟩ := exists_congruence_diag_of_im_posDef hTsym hTim
  obtain ⟨-, -, -, -, hnegTinv_im⟩ := complex_diag_identities hRdet hRR hRdR
  rw [hnegTinv_im]
  have hD : (Matrix.diagonal (fun j : Fin 2 ↦ ((d j) ^ 2 + 1)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (by positivity)
  have hRinv_det : R⁻¹.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet))
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact zero_ne_one h1
  have hRinv_unit : IsUnit R⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hRinv_det
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hRinv_unit).mpr hD

/-- Domain closure of the complex Siegel upper half-space under $T \mapsto -T^{-1}$: for complex
symmetric $T$ with positive-definite imaginary part, $T$ and $-\imath T$ are invertible, $-T^{-1}$
is symmetric, and $\mathrm{Im}(-T^{-1})$ is positive definite. -/
theorem neg_inv_symmetric_and_im_posDef {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    T.det ≠ 0 ∧ (-Complex.I • T).det ≠ 0 ∧ (-T⁻¹)ᵀ = -T⁻¹ ∧ ((-T⁻¹).map Complex.im).PosDef :=
  ⟨det_ne_zero_of_im_posDef hTsym hTim, det_neg_I_smul_ne_zero hTsym hTim,
    neg_inv_transpose_eq hTsym, neg_inv_im_posDef hTsym hTim⟩

private def coordToComplexCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i)

private theorem hasTemperateGrowth_diagQuad (b : Fin 2 → ℂ) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -∑ i : Fin 2, b i * (x i : ℂ) ^ 2) := by
  refine Function.HasTemperateGrowth.neg (Function.HasTemperateGrowth.sum fun i _ ↦ ?_)
  exact (Function.HasTemperateGrowth.const (b i)).mul
    ((coordToComplexCLM i).hasTemperateGrowth.pow 2)

private def diagComplexGaussianSchwartz (b : Fin 2 → ℂ) (hb : ∀ i, 0 < (b i).re) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) where
  toFun x := Complex.exp (-∑ i : Fin 2, b i * (x i : ℂ) ^ 2)
  smooth' := Complex.contDiff_exp.comp (hasTemperateGrowth_diagQuad b).1
  decay' k n := by
    set f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ -∑ i : Fin 2, b i * (x i : ℂ) ^ 2
    have hf : f.HasTemperateGrowth := hasTemperateGrowth_diagQuad b
    set b₀ : ℝ := min (b 0).re (b 1).re
    have hb₀ : 0 < b₀ := lt_min (hb 0) (hb 1)
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
    set m := k + k₁ * n
    refine ⟨n ! * (1 + C₁) ^ n * (m ! / (b₀ / 2) ^ m * Real.exp b₀), fun x ↦ ?_⟩
    have hnorm_le : ‖Complex.exp (f x)‖ ≤ Real.exp (-b₀ * ‖x‖ ^ 2) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (f x).re = -∑ i : Fin 2, (b i).re * x i ^ 2 := by
        simp only [f, Complex.neg_re, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_pow (x i) 2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, neg_mul, neg_le_neg_iff]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 2, x i ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) x
      rw [hnorm_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]) (sq_nonneg _)
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := fun i hi hin ↦ by
      calc
        ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hin x
        _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
        _ ≤ _ := le_self_pow₀
            (one_le_mul_of_one_le_of_one_le (by simp [hC₁]) (one_le_pow₀ (by simp))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le Complex.contDiff_exp hf.1 (mod_cast le_top) x
      (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (f x)).le) hD
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x ↦ Complex.exp (f x)) x‖
        ≤ (1 + ‖x‖) ^ k *
            (n ! * Real.exp (-b₀ * ‖x‖ ^ 2) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n) := by
          gcongr
          · simp
          · exact hcomp.trans (by gcongr)
      _ = n ! * (1 + C₁) ^ n * ((1 + ‖x‖) ^ m * Real.exp (-b₀ * ‖x‖ ^ 2)) := by
          simp only [m, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left
            (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hb₀ m) (by positivity)

private theorem diagComplexGaussianSchwartz_apply (b : Fin 2 → ℂ) (hb : ∀ i, 0 < (b i).re)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diagComplexGaussianSchwartz b hb x = Complex.exp (-∑ i : Fin 2, b i * (x i : ℂ) ^ 2) :=
  rfl

private theorem fourier_diagComplexGaussianSchwartz {z : Fin 2 → ℂ} (hz : ∀ i, 0 < (z i).re)
    (y : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (diagComplexGaussianSchwartz (fun i ↦ (Real.pi : ℂ) * z i)
        (fun i ↦ by simpa [Complex.re_ofReal_mul] using mul_pos Real.pi_pos (hz i)) :
        EuclideanSpace ℝ (Fin 2) → ℂ) y =
      (z 0) ^ (-1 / 2 : ℂ) * (z 1) ^ (-1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ∑ i : Fin 2, (z i)⁻¹ * (y i : ℂ) ^ 2) := by
  have hb : ∀ i, 0 < ((Real.pi : ℂ) * z i).re := fun i ↦ by
    simpa [Complex.re_ofReal_mul] using mul_pos Real.pi_pos (hz i)
  rw [Real.fourier_eq, ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  have heq :
      (fun v : Fin 2 → ℝ ↦
        𝐞 (-⟪WithLp.toLp 2 v, y⟫_ℝ) •
          diagComplexGaussianSchwartz (fun i ↦ (Real.pi : ℂ) * z i) hb (WithLp.toLp 2 v)) =
      fun v : Fin 2 → ℝ ↦
        Complex.exp (-∑ i : Fin 2, ((Real.pi : ℂ) * z i) * (v i : ℂ) ^ 2 +
          ∑ i : Fin 2, (-2 * (Real.pi : ℂ) * Complex.I * (y i : ℂ)) * (v i : ℂ)) := by
    ext v
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, diagComplexGaussianSchwartz_apply,
      ← Complex.exp_add]
    congr 1
    have hinner : ⟪WithLp.toLp 2 v, y⟫_ℝ = ∑ i : Fin 2, v i * y i := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hinner]; push_cast; simp only [Fin.sum_univ_two]; ring
  rw [heq, GaussianFourier.integral_cexp_neg_sum_mul_add hb]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz_ne : ∀ i, z i ≠ 0 := fun i h0 ↦ (hz i).ne' (by simp [h0])
  have hpow :
      ∀ i, ((Real.pi : ℂ) / ((Real.pi : ℂ) * z i)) ^ (1 / 2 : ℂ) = (z i) ^ (-1 / 2 : ℂ) := by
    intro i
    have harg : (z i).arg ≠ Real.pi := fun h ↦
      absurd (Complex.arg_eq_pi_iff.mp h).1 (not_lt.mpr (hz i).le)
    rw [div_mul_eq_div_div, div_self hpi, one_div, Complex.inv_cpow _ _ harg,
      show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
  have hexp :
      ∀ i, (-2 * (Real.pi : ℂ) * Complex.I * (y i : ℂ)) ^ 2 / (4 * ((Real.pi : ℂ) * z i)) =
        -(Real.pi : ℂ) * ((z i)⁻¹ * (y i : ℂ) ^ 2) := fun i ↦ by
    have hzi := hz_ne i; field_simp; rw [Complex.I_sq]; ring
  simp only [Fin.prod_univ_two, hpow, hexp]
  rw [Fin.sum_univ_two, mul_add, Complex.exp_add]; ring

private theorem dotProduct_congruence_diag (M : Matrix (Fin 2) (Fin 2) ℝ)
    (d : Fin 2 → ℂ) (v : Fin 2 → ℝ) :
    dotProduct (Complex.ofReal ∘ v)
        ((M.map Complex.ofReal * Matrix.diagonal d * (M.map Complex.ofReal)ᵀ).mulVec
          (Complex.ofReal ∘ v)) =
      ∑ j : Fin 2, d j * ((Mᵀ.mulVec v j : ℝ) : ℂ) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two]; ring

private theorem dotProduct_smul_neg_I (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℝ) :
    dotProduct (Complex.ofReal ∘ v) ((-Complex.I • M).mulVec (Complex.ofReal ∘ v)) =
      -Complex.I * dotProduct (Complex.ofReal ∘ v) (M.mulVec (Complex.ofReal ∘ v)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring

private theorem lattice2DThetaC_inv_of_diag {T : Matrix (Fin 2) (Fin 2) ℂ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} {d : Fin 2 → ℝ}
    (hRdet : R.det ≠ 0) (hRR : R * Rᵀ = T.map Complex.im)
    (hRdR : R * Matrix.diagonal d * Rᵀ = T.map Complex.re) :
    let z : Fin 2 → ℂ := fun j ↦ (1 : ℂ) - Complex.I * (d j : ℂ)
    lattice2DThetaC T =
      ((|R.det| : ℝ) : ℂ)⁻¹ * (z 0) ^ (-1 / 2 : ℂ) * (z 1) ^ (-1 / 2 : ℂ) *
        lattice2DThetaC (-T⁻¹) := by
  intro z
  obtain ⟨-, hnegIT, -, hnegI_negTinv, -⟩ := complex_diag_identities hRdet hRR hRdR
  have hz : ∀ j, 0 < (z j).re := fun j ↦ by simp [z]
  set g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    diagComplexGaussianSchwartz (fun j ↦ (Real.pi : ℂ) * z j)
      (fun j ↦ by simpa [Complex.re_ofReal_mul] using mul_pos Real.pi_pos (hz j))
  have hRtdet : (Rᵀ).det ≠ 0 := by simpa [Matrix.det_transpose] using hRdet
  set e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (Rᵀ).toEuclideanCLE hRtdet
  set F : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
  have hF_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      F x = Complex.exp (Complex.I * Real.pi * dotProduct (Complex.ofReal ∘ x.ofLp)
        (T.mulVec (Complex.ofReal ∘ x.ofLp))) := fun x ↦ by
    simp only [F, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, e,
      Matrix.toEuclideanCLE_apply, g, diagComplexGaussianSchwartz_apply, Matrix.toLpLin_apply]
    congr 1
    have hdot := dotProduct_congruence_diag R z x.ofLp
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← hdot, ← hnegIT, dotProduct_smul_neg_I]; ring
  have hadj : ∀ y : EuclideanSpace ℝ (Fin 2), ContinuousLinearMap.adjoint
      (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y =
      R⁻¹.toEuclideanLin y := fun y ↦ by
    have hsymm_coe :
        (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Rᵀ)⁻¹ := ContinuousLinearMap.ext fun w ↦ by
      rw [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply,
        Matrix.toEuclideanCLM_apply]
    have hinv_adj : ((Rᵀ)⁻¹)ᴴ = R⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_nonsing_inv,
        Matrix.transpose_transpose]
    rw [hsymm_coe, Matrix.adjoint_toEuclideanCLM, hinv_adj, Matrix.toEuclideanCLM_apply]
  have hF_fourier : ∀ y : EuclideanSpace ℝ (Fin 2), 𝓕 (F : EuclideanSpace ℝ (Fin 2) → ℂ) y =
      ((|R.det| : ℝ) : ℂ)⁻¹ * (z 0) ^ (-1 / 2 : ℂ) * (z 1) ^ (-1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi * dotProduct (Complex.ofReal ∘ y.ofLp)
          ((-T⁻¹).mulVec (Complex.ofReal ∘ y.ofLp))) := fun y ↦ by
    have hcoe : (F : EuclideanSpace ℝ (Fin 2) → ℂ) = (g : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ e := rfl
    have hdet_e : LinearMap.det (e.toLinearEquiv.toLinearMap) = R.det := by
      simp [e, Matrix.det_transpose]
    rw [hcoe, e.fourier_comp, hadj y, hdet_e, fourier_diagComplexGaussianSchwartz hz,
      Complex.real_smul, Complex.ofReal_inv]
    simp only [Matrix.toLpLin_apply, mul_assoc]; congr 3
    have hdot := dotProduct_congruence_diag (R⁻¹)ᵀ (fun j ↦ (z j)⁻¹) y.ofLp
    rw [Matrix.transpose_map] at hdot
    simp only [Matrix.transpose_transpose] at hdot
    rw [← hdot, ← hnegI_negTinv, dotProduct_smul_neg_I]; ring
  let o := EuclideanSpace.basisFun (Fin 2) ℝ
  have hps := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis F o 0
  rw [← o.coe_toBasis] at hps
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    hF_apply, hF_fourier] at hps
  rw [tsum_mul_left, ← (stdEuclideanLatticeEquiv (ι := Fin 2)).toEquiv.tsum_eq] at hps
  conv_rhs at hps => enter [2]; rw [← (stdEuclideanLatticeEquiv (ι := Fin 2)).toEquiv.tsum_eq]
  simp only [LinearEquiv.coe_toEquiv, stdEuclideanLatticeEquiv_ofLp] at hps
  have hcast : ∀ u : Fin 2 → ℤ,
      Complex.ofReal ∘ ((Int.cast : ℤ → ℝ) ∘ u) = (Int.cast : ℤ → ℂ) ∘ u := fun u ↦ by
    ext i; simp
  simp_rw [hcast] at hps; simpa only [lattice2DThetaC_def, mul_assoc] using hps

/-- Exact Poisson-summation duality law for the general complex-symmetric $\mathrm{GL}_2$ matrix
theta constant: for symmetric $T \in \mathrm{Mat}_2(\mathbb{C})$ with positive-definite imaginary
part, $\Theta(0 \mid T) = (\det(-\imath T))^{-1}\,\Theta(0 \mid -T^{-1})$. -/
theorem gl2ThetaC_inv {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    gl2ThetaC T = (-Complex.I • T).det⁻¹ * gl2ThetaC (-T⁻¹) := by
  obtain ⟨R, d, hRdet, hRR, hRdR⟩ := exists_congruence_diag_of_im_posDef hTsym hTim
  obtain ⟨-, hnegIT, -, -, -⟩ := complex_diag_identities hRdet hRR hRdR
  have hNegIm : ((-T⁻¹).map Complex.im).PosDef := neg_inv_im_posDef hTsym hTim
  have h2d := lattice2DThetaC_inv_of_diag hRdet hRR hRdR
  dsimp only at h2d
  set z : Fin 2 → ℂ := fun j ↦ (1 : ℂ) - Complex.I * (d j : ℂ)
  have hz_sq : ∀ j, ((z j) ^ (-1 / 2 : ℂ)) ^ 2 = (z j)⁻¹ := fun j ↦ by
    rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg, inv_pow]; simp
  have hdet_eq : (-Complex.I • T).det = (R.det : ℂ) ^ 2 * z 0 * z 1 := by
    rw [hnegIT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_two, det_map_ofReal]
    ring
  rw [gl2ThetaC_eq_sq_lattice2DThetaC hTim, gl2ThetaC_eq_sq_lattice2DThetaC hNegIm, h2d,
    mul_pow, mul_pow, mul_pow, inv_pow, hz_sq 0, hz_sq 1, ← Complex.ofReal_pow, sq_abs, hdet_eq,
    mul_inv, mul_inv]
  push_cast; ring

/-- Inverted form of the general complex-symmetric $\mathrm{GL}_2$ matrix theta duality law: for
symmetric $T \in \mathrm{Mat}_2(\mathbb{C})$ with positive-definite imaginary part,
$\Theta(0 \mid -T^{-1}) = \det(-\imath T)\,\Theta(0 \mid T)$. -/
theorem gl2ThetaC_nonsing_inv {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hTsym : Tᵀ = T) (hTim : (T.map Complex.im).PosDef) :
    gl2ThetaC (-T⁻¹) = (-Complex.I • T).det * gl2ThetaC T := by
  have hdet : (-Complex.I • T).det ≠ 0 := det_neg_I_smul_ne_zero hTsym hTim
  rw [gl2ThetaC_inv hTsym hTim, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]

end ComplexThetaDuality

end HeckeBaxter
end Papers.arxiv_2507_09979
