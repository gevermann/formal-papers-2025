module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2502_07318.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Directional Derivatives and Taylor Operators for the Dyadic Green's Channel

This module defines the first- and second-order directional Taylor operators
$\mathcal{G}_m(\mathbf{\Delta}_r)$ and $\mathcal{H}_m(\mathbf{\Delta}_r)$ of the
$3 \times 3$ dyadic Green's channel matrix $\mathbf{H}_m(\mathbf{r})$ and establishes its
first three directional derivatives along straight lines in $\mathbb{R}^3$.

## Main declarations

* Gradient and Hessian operators: `channelGradient`, `hessianXi1`, `hessianXi2`, `hessianXi3`,
  `channelHessian`, `channelHessianUnhalved`, `channelRemainder`, `channelGradient_add`,
  `channelGradient_smul`, `channelHessianUnhalved_eq`, `elementChannel_eq_taylor_add_remainder`.
* Directional derivatives along lines: `hasDerivAt_elementChannel_line`,
  `hasDerivAt_channelGradient_line`, `perpProjectorDeriv`, `perpProjectorDeriv_def`,
  `radialProjectorDeriv`, `radialProjectorDeriv_def`, `mulDeriv`, `mulDeriv_def`, `quadDeriv`,
  `quadDeriv_def`, `hessianXi1Deriv`, `hessianXi1Deriv_def`, `hessianXi2Deriv`,
  `hessianXi2Deriv_def`, `hessianXi3Deriv`, `hessianXi3Deriv_def`, `channelThirdDeriv`,
  `channelThirdDeriv_def`, `hasDerivAt_channelSecondDeriv_line`, `entry_hasDerivAt_of_pi`.

## Source correspondence

Formalizes the gradient and Hessian derivative identities in Section II (Proposition 1) and
Appendix A of `main.tex` (`arXiv:2502.07318v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07318

open Matrix
open scoped Matrix ComplexConjugate RealInnerProductSpace

/-! ### Gradient and Hessian Operators for the Elementwise Dyadic Channel -/

/-- First-order directional Taylor increment $\mathcal{G}_m(\mathbf{\Delta}_r)$ of the
$3 \times 3$ dyadic Green's channel matrix at $\mathbf{r}_0$ along $\mathbf{\Delta}_r$. -/
def channelGradient (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (-(1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) *
      ((inner ℝ Δr (r₀ - p) / ‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) • elementChannel ξ lam p r₀ -
    ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      ((Matrix.vecMulVec (WithLp.ofLp (r₀ - p)) (WithLp.ofLp Δr)).map Complex.ofReal *
        elementChannel ξ lam p r₀) -
    ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹ • (elementChannel ξ lam p r₀ *
      (Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp (r₀ - p))).map Complex.ofReal)

theorem channelGradient_def (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    channelGradient ξ lam p r₀ Δr =
      (-(1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) *
          ((inner ℝ Δr (r₀ - p) / ‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) • elementChannel ξ lam p r₀ -
        ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹ •
          ((Matrix.vecMulVec (WithLp.ofLp (r₀ - p)) (WithLp.ofLp Δr)).map Complex.ofReal *
            elementChannel ξ lam p r₀) -
        ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹ • (elementChannel ξ lam p r₀ *
          (Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp (r₀ - p))).map Complex.ofReal) := rfl

@[simp] theorem channelGradient_apply (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : channelGradient ξ lam p r₀ Δr i j =
      (-(1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) *
          ((inner ℝ Δr (r₀ - p) / ‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) * elementChannel ξ lam p r₀ i j -
        ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹ *
          ((Matrix.vecMulVec (WithLp.ofLp (r₀ - p)) (WithLp.ofLp Δr)).map Complex.ofReal *
            elementChannel ξ lam p r₀) i j -
        ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹ * (elementChannel ξ lam p r₀ *
          (Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp (r₀ - p))).map Complex.ofReal) i j := rfl

@[simp] theorem channelGradient_zero_medium (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    channelGradient 0 lam p r₀ Δr = 0 := by simp [channelGradient_def]

@[simp] theorem channelGradient_self (ξ : ℂ) (lam : ℝ) (p Δr : EuclideanSpace ℝ (Fin 3)) :
    channelGradient ξ lam p p Δr = 0 := by simp [channelGradient_def]

@[simp] theorem channelGradient_zero (ξ : ℂ) (lam : ℝ) (p r₀ : EuclideanSpace ℝ (Fin 3)) :
    channelGradient ξ lam p r₀ 0 = 0 := by ext i j; simp [Matrix.mul_apply]

/-- Additivity of `channelGradient` in the displacement vector $\mathbf{\Delta}_r$. -/
theorem channelGradient_add (ξ : ℂ) (lam : ℝ) (p r₀ Δr₁ Δr₂ : EuclideanSpace ℝ (Fin 3)) :
    channelGradient ξ lam p r₀ (Δr₁ + Δr₂) =
      channelGradient ξ lam p r₀ Δr₁ + channelGradient ξ lam p r₀ Δr₂ := by
  ext i j
  simp only [channelGradient_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.vecMulVec_apply, PiLp.add_apply, inner_add_left, add_div]
  push_cast; simp only [Finset.sum_add_distrib, mul_add, add_mul]; ring

/-- Real homogeneity of `channelGradient` in the displacement vector $\mathbf{\Delta}_r$. -/
theorem channelGradient_smul (ξ : ℂ) (lam : ℝ) (p r₀ : EuclideanSpace ℝ (Fin 3))
    (c : ℝ) (Δr : EuclideanSpace ℝ (Fin 3)) :
    channelGradient ξ lam p r₀ (c • Δr) = (c : ℂ) • channelGradient ξ lam p r₀ Δr := by
  ext i j
  simp only [channelGradient_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.map_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, real_inner_smul_left,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Fin.sum_univ_three]
  ring

/-- First real matrix coefficient $\mathbf{\Xi}_{1,0}$ in the second-order Taylor expansion of
the $3 \times 3$ dyadic Green's channel matrix. -/
def hessianXi1 (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-2 : ℝ) • (perpProjector p r₀ * Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *
    perpProjector p r₀) + (2 : ℝ) • (radialProjector p r₀ *
    Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) * perpProjector p r₀) +
  (2 : ℝ) • (perpProjector p r₀ * Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *
    radialProjector p r₀) + (dotProduct (WithLp.ofLp Δr) (radialProjector p r₀ *ᵥ
    WithLp.ofLp Δr)) • perpProjector p r₀ + (2 * dotProduct (WithLp.ofLp Δr)
    (perpProjector p r₀ *ᵥ WithLp.ofLp Δr)) • radialProjector p r₀

theorem hessianXi1_def (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) : hessianXi1 p r₀ Δr =
    (-2 : ℝ) • (perpProjector p r₀ * Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *
      perpProjector p r₀) + (2 : ℝ) • (radialProjector p r₀ *
      Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) * perpProjector p r₀) +
    (2 : ℝ) • (perpProjector p r₀ * Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *
      radialProjector p r₀) + (dotProduct (WithLp.ofLp Δr) (radialProjector p r₀ *ᵥ
      WithLp.ofLp Δr)) • perpProjector p r₀ + (2 * dotProduct (WithLp.ofLp Δr)
      (perpProjector p r₀ *ᵥ WithLp.ofLp Δr)) • radialProjector p r₀ := rfl

@[simp] theorem hessianXi1_zero (p r₀ : EuclideanSpace ℝ (Fin 3)) :
    hessianXi1 p r₀ 0 = 0 := by ext i j; simp [hessianXi1_def]

/-- Second real matrix coefficient $\mathbf{\Xi}_{2,0}$ in the second-order Taylor expansion of
the $3 \times 3$ dyadic Green's channel matrix. -/
def hessianXi2 (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • (radialProjector p r₀ * Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *
    perpProjector p r₀) + (2 : ℝ) • (perpProjector p r₀ *
    Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) * radialProjector p r₀) -
  (dotProduct (WithLp.ofLp Δr) (perpProjector p r₀ *ᵥ WithLp.ofLp Δr)) • perpProjector p r₀

theorem hessianXi2_def (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) : hessianXi2 p r₀ Δr =
    (2 : ℝ) • (radialProjector p r₀ * Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *
      perpProjector p r₀) + (2 : ℝ) • (perpProjector p r₀ *
      Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) * radialProjector p r₀) -
    (dotProduct (WithLp.ofLp Δr) (perpProjector p r₀ *ᵥ WithLp.ofLp Δr)) • perpProjector p r₀ := rfl

@[simp] theorem hessianXi2_zero (p r₀ : EuclideanSpace ℝ (Fin 3)) :
    hessianXi2 p r₀ 0 = 0 := by ext i j; simp [hessianXi2_def]

/-- Third real matrix coefficient $\mathbf{\Xi}_{3,0}$ in the second-order Taylor expansion of
the $3 \times 3$ dyadic Green's channel matrix. -/
def hessianXi3 (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (dotProduct (WithLp.ofLp Δr) (radialProjector p r₀ *ᵥ WithLp.ofLp Δr)) • perpProjector p r₀

theorem hessianXi3_def (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) : hessianXi3 p r₀ Δr =
    (dotProduct (WithLp.ofLp Δr) (radialProjector p r₀ *ᵥ WithLp.ofLp Δr)) •
      perpProjector p r₀ := rfl

@[simp] theorem hessianXi3_apply (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    hessianXi3 p r₀ Δr i j = dotProduct (WithLp.ofLp Δr) (radialProjector p r₀ *ᵥ WithLp.ofLp Δr) *
      perpProjector p r₀ i j := rfl

@[simp] theorem hessianXi3_zero (p r₀ : EuclideanSpace ℝ (Fin 3)) :
    hessianXi3 p r₀ 0 = 0 := by ext i j; simp

/-- Second-order directional Taylor increment $\mathcal{H}_m(\mathbf{\Delta}_r)$ of the
$3 \times 3$ dyadic Green's channel matrix at $\mathbf{r}_0$ along $\mathbf{\Delta}_r$,
including the $\frac{1}{2}$ Taylor factor. -/
def channelHessian (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • ((greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) •
    ((hessianXi1 p r₀ Δr).map Complex.ofReal +
      (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) •
        (hessianXi2 p r₀ Δr).map Complex.ofReal +
      (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) ^ 2 •
        (hessianXi3 p r₀ Δr).map Complex.ofReal))

theorem channelHessian_def (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    channelHessian ξ lam p r₀ Δr =
      (1 / 2 : ℂ) • ((greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) •
        ((hessianXi1 p r₀ Δr).map Complex.ofReal +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) •
            (hessianXi2 p r₀ Δr).map Complex.ofReal +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) ^ 2 •
            (hessianXi3 p r₀ Δr).map Complex.ofReal)) := rfl

@[simp] theorem channelHessian_apply (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : channelHessian ξ lam p r₀ Δr i j =
      (1 / 2 : ℂ) * ((greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) *
        ((hessianXi1 p r₀ Δr i j : ℂ) +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) *
            (hessianXi2 p r₀ Δr i j : ℂ) +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) ^ 2 *
            (hessianXi3 p r₀ Δr i j : ℂ))) := rfl

@[simp] theorem channelHessian_zero_medium (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    channelHessian 0 lam p r₀ Δr = 0 := by simp [channelHessian_def]

@[simp] theorem channelHessian_self (ξ : ℂ) (lam : ℝ) (p Δr : EuclideanSpace ℝ (Fin 3)) :
    channelHessian ξ lam p p Δr = 0 := by simp [channelHessian_def]

@[simp] theorem channelHessian_zero (ξ : ℂ) (lam : ℝ) (p r₀ : EuclideanSpace ℝ (Fin 3)) :
    channelHessian ξ lam p r₀ 0 = 0 := by simp [channelHessian_def]

/-- Unhalved second-order directional expression $(2 \cdot \mathcal{H}_m(\mathbf{\Delta}_r))$,
recording the formula printed without the leading $\frac{1}{2}$ factor. -/
def channelHessianUnhalved (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • channelHessian ξ lam p r₀ Δr

theorem channelHessianUnhalved_def (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    channelHessianUnhalved ξ lam p r₀ Δr = (2 : ℂ) • channelHessian ξ lam p r₀ Δr := rfl

@[simp] theorem channelHessianUnhalved_apply (ξ : ℂ) (lam : ℝ)
    (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    channelHessianUnhalved ξ lam p r₀ Δr i j = (2 : ℂ) * channelHessian ξ lam p r₀ Δr i j := rfl

/-- Direct formula for `channelHessianUnhalved` without the $\frac{1}{2}$ factor. -/
theorem channelHessianUnhalved_eq (ξ : ℂ) (lam : ℝ) (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    channelHessianUnhalved ξ lam p r₀ Δr =
      (greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) •
        ((hessianXi1 p r₀ Δr).map Complex.ofReal +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) •
            (hessianXi2 p r₀ Δr).map Complex.ofReal +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) ^ 2 •
            (hessianXi3 p r₀ Δr).map Complex.ofReal) := by
  rw [channelHessianUnhalved_def, channelHessian_def, smul_smul]; norm_num

/-- Third-order Taylor remainder matrix $\mathcal{R}_m(\bar{\mathbf{r}}, \mathbf{\Delta}_r)$
for the elementwise dyadic Green's channel between $\mathbf{r}_0$ and $\mathbf{r}$. -/
def channelRemainder (ξ : ℂ) (lam : ℝ) (p r₀ r : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  elementChannel ξ lam p r -
    (elementChannel ξ lam p r₀ + channelGradient ξ lam p r₀ (r - r₀) +
      channelHessian ξ lam p r₀ (r - r₀))

theorem channelRemainder_def (ξ : ℂ) (lam : ℝ) (p r₀ r : EuclideanSpace ℝ (Fin 3)) :
    channelRemainder ξ lam p r₀ r = elementChannel ξ lam p r -
      (elementChannel ξ lam p r₀ + channelGradient ξ lam p r₀ (r - r₀) +
        channelHessian ξ lam p r₀ (r - r₀)) := rfl

@[simp] theorem channelRemainder_apply (ξ : ℂ) (lam : ℝ) (p r₀ r : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : channelRemainder ξ lam p r₀ r i j = elementChannel ξ lam p r i j -
      (elementChannel ξ lam p r₀ i j + channelGradient ξ lam p r₀ (r - r₀) i j +
        channelHessian ξ lam p r₀ (r - r₀) i j) := rfl

@[simp] theorem channelRemainder_self (ξ : ℂ) (lam : ℝ) (p r₀ : EuclideanSpace ℝ (Fin 3)) :
    channelRemainder ξ lam p r₀ r₀ = 0 := by simp [channelRemainder_def]

/-- Exact second-order Taylor decomposition of the $3 \times 3$ elementwise dyadic Green's
channel matrix around $\mathbf{r}_0$. -/
theorem elementChannel_eq_taylor_add_remainder (ξ : ℂ) (lam : ℝ)
    (p r₀ r : EuclideanSpace ℝ (Fin 3)) : elementChannel ξ lam p r =
      elementChannel ξ lam p r₀ + channelGradient ξ lam p r₀ (r - r₀) +
        channelHessian ξ lam p r₀ (r - r₀) + channelRemainder ξ lam p r₀ r := by
  rw [channelRemainder_def]; abel

/-! ### Directional Derivatives Along a Line -/

private lemma hasDerivAt_matrix {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {f' : Matrix (Fin 3) (Fin 3) 𝕜} {t₀ : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) : HasDerivAt f f' t₀ := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ (f' : Fin 3 → Fin 3 → 𝕜) =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (f' i j) := by ext i j; rfl
  change HasDerivAt (fun t : ℝ ↦ (f t : Fin 3 → Fin 3 → 𝕜)) (f' : Fin 3 → Fin 3 → 𝕜) t₀
  rw [hasDerivAt_iff_hasFDerivAt, hpi]
  exact hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (h i j).hasFDerivAt

private lemma hasDerivAt_matrix_entry {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {f' : Matrix (Fin 3) (Fin 3) 𝕜} {t₀ : ℝ}
    (h : HasDerivAt f f' t₀) (i j : Fin 3) : HasDerivAt (fun t ↦ f t i j) (f' i j) t₀ := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ (f' : Fin 3 → Fin 3 → 𝕜) =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (f' i j) := by ext i j; rfl
  change HasDerivAt (fun t : ℝ ↦ (f t : Fin 3 → Fin 3 → 𝕜)) (f' : Fin 3 → Fin 3 → 𝕜) t₀ at h
  rw [hasDerivAt_iff_hasFDerivAt, hpi] at h
  simpa using (hasFDerivAt_pi.mp (hasFDerivAt_pi.mp h i) j).hasDerivAt

private lemma hasDerivAt_matrix_add {𝕜 : Type*} [RCLike 𝕜]
    {A B : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {A' B' : Matrix (Fin 3) (Fin 3) 𝕜} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t + B t) (A' + B') t₀ :=
  hasDerivAt_matrix fun i j ↦ (hasDerivAt_matrix_entry hA i j).add (hasDerivAt_matrix_entry hB i j)

private lemma hasDerivAt_matrix_sub {𝕜 : Type*} [RCLike 𝕜]
    {A B : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {A' B' : Matrix (Fin 3) (Fin 3) 𝕜} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t - B t) (A' - B') t₀ :=
  hasDerivAt_matrix fun i j ↦ (hasDerivAt_matrix_entry hA i j).sub (hasDerivAt_matrix_entry hB i j)

private lemma hasDerivAt_matrix_const_smul {𝕜 : Type*} [RCLike 𝕜]
    (c : 𝕜) {A : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {A' : Matrix (Fin 3) (Fin 3) 𝕜} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) : HasDerivAt (fun t ↦ c • A t) (c • A') t₀ :=
  hasDerivAt_matrix fun i j ↦ (hasDerivAt_matrix_entry hA i j).const_smul c

private lemma hasDerivAt_matrix_mul {𝕜 : Type*} [RCLike 𝕜]
    {A B : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {A' B' : Matrix (Fin 3) (Fin 3) 𝕜} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three]
  convert (((hasDerivAt_matrix_entry hA i 0).mul (hasDerivAt_matrix_entry hB 0 j)).add
    ((hasDerivAt_matrix_entry hA i 1).mul (hasDerivAt_matrix_entry hB 1 j))).add
    ((hasDerivAt_matrix_entry hA i 2).mul (hasDerivAt_matrix_entry hB 2 j)) using 1
  ring

private lemma hasDerivAt_matrix_mul_const {𝕜 : Type*} [RCLike 𝕜]
    {A : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {A' : Matrix (Fin 3) (Fin 3) 𝕜}
    (D : Matrix (Fin 3) (Fin 3) 𝕜) {t₀ : ℝ} (hA : HasDerivAt A A' t₀) :
    HasDerivAt (fun t ↦ A t * D) (A' * D) t₀ := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hasDerivAt_matrix_entry hA i 0).mul_const (D 0 j)).add
    ((hasDerivAt_matrix_entry hA i 1).mul_const (D 1 j))).add
    ((hasDerivAt_matrix_entry hA i 2).mul_const (D 2 j))

private lemma hasDerivAt_matrix_smul {𝕜 : Type*} [RCLike 𝕜]
    {c : ℝ → 𝕜} {A : ℝ → Matrix (Fin 3) (Fin 3) 𝕜} {c' : 𝕜} {A' : Matrix (Fin 3) (Fin 3) 𝕜}
    {t₀ : ℝ} (hc : HasDerivAt c c' t₀) (hA : HasDerivAt A A' t₀) :
    HasDerivAt (fun t ↦ c t • A t) (c' • A t₀ + c t₀ • A') t₀ :=
  hasDerivAt_matrix fun i j ↦ hc.mul (hasDerivAt_matrix_entry hA i j)

private lemma hasDerivAt_map_ofReal {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ} (h : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ (f t).map Complex.ofReal) (f'.map Complex.ofReal) t₀ :=
  hasDerivAt_matrix fun i j ↦ (hasDerivAt_matrix_entry h i j).ofReal_comp

private lemma hasDerivAt_vecMulVec_left (p r a b : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ Matrix.vecMulVec (WithLp.ofLp ((r + t • a) - p)) (WithLp.ofLp b))
      (Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp b)) 0 := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  simp only [Matrix.vecMulVec_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : HasDerivAt (fun t : ℝ ↦ ((r.ofLp i - p.ofLp i) + t * a.ofLp i) * b.ofLp j)
      ((0 + 1 * a.ofLp i) * b.ofLp j) 0 :=
    ((hasDerivAt_const (0 : ℝ) (r.ofLp i - p.ofLp i)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (a.ofLp i))).mul_const (b.ofLp j)
  convert hlin using 1
  · ext t; ring
  · ring

private lemma hasDerivAt_vecMulVec_right (p r a b : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ Matrix.vecMulVec (WithLp.ofLp b) (WithLp.ofLp ((r + t • a) - p)))
      (Matrix.vecMulVec (WithLp.ofLp b) (WithLp.ofLp a)) 0 := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  simp only [Matrix.vecMulVec_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : HasDerivAt (fun t : ℝ ↦ b.ofLp i * ((r.ofLp j - p.ofLp j) + t * a.ofLp j))
      (b.ofLp i * (0 + 1 * a.ofLp j)) 0 :=
    ((hasDerivAt_const (0 : ℝ) (r.ofLp j - p.ofLp j)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (a.ofLp j))).const_mul (b.ofLp i)
  convert hlin using 1
  · ext t; ring
  · ring

private lemma hasDerivAt_inner_line (p r a : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ a ((r + t • a) - p)) (‖a‖ ^ 2) 0 := by
  have hsub : ∀ t : ℝ, (r + t • a) - p = (r - p) + t • a := fun t ↦ by abel
  simp_rw [hsub, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  convert (hasDerivAt_const (0 : ℝ) (inner ℝ a (r - p))).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (‖a‖ ^ 2)) using 1
  · ext t; simp; ring
  · ring

lemma hasDerivAt_radialProjector_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ radialProjector p (r + t • a))
      ((‖r - p‖ ^ 2)⁻¹ •
        (Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjector p r +
          perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p)))) 0 := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  have hsub : ∀ t : ℝ, radialProjector p (r + t • a) i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - perpProjector p (r + t • a) i j := fun t ↦ by
    rw [perpProjector_def]; simp
  simp_rw [hsub]
  convert (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).sub
    (hasDerivAt_matrix_entry (hasDerivAt_perpProjector_line p r a hrp) i j) using 1
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Directional derivative of the $3 \times 3$ dyadic Green's channel matrix
$\mathbf{H}(\mathbf{r})$ along line $\mathbf{r} + t\mathbf{a}$ at $t = 0$ for
$\mathbf{r} \neq \mathbf{p}$. -/
theorem hasDerivAt_elementChannel_line (ξ : ℂ) (lam : ℝ) (p r a : EuclideanSpace ℝ (Fin 3))
    (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ elementChannel ξ lam p (r + t • a))
      (channelGradient ξ lam p r a) 0 := by
  have hch : (fun t : ℝ ↦ elementChannel ξ lam p (r + t • a)) =
      fun t : ℝ ↦ greenScalar ξ lam p (r + t • a) •
        (perpProjector p (r + t • a)).map Complex.ofReal := by ext t i j; simp
  rw [hch]
  have hprod := hasDerivAt_matrix_smul (hasDerivAt_greenScalar_line ξ lam p r a hrp)
    (hasDerivAt_map_ofReal (hasDerivAt_perpProjector_line p r a hrp))
  convert hprod using 1
  ext i j
  simp only [channelGradient_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.mul_apply, smul_eq_mul, zero_smul, add_zero, elementChannel_apply,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Fin.sum_univ_three]
  push_cast; ring

private lemma hasDerivAt_greenScalar_div_norm_sq_line (ξ : ℂ) (lam : ℝ)
    (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ greenScalar ξ lam p (r + t • a) /
      ((‖(r + t • a) - p‖ ^ 2 : ℝ) : ℂ))
      (-(3 + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)) *
        ((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ) *
        (greenScalar ξ lam p r / ((‖r - p‖ ^ 2 : ℝ) : ℂ))) 0 := by
  have hnorm_deriv : HasDerivAt (fun t : ℝ ↦ ((‖(r + t • a) - p‖ ^ 2 : ℝ) : ℂ))
      ((2 * inner ℝ a (r - p) : ℝ) : ℂ) 0 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ ‖(r + t • a) - p‖ ^ 2) (2 * inner ℝ a (r - p)) 0 := by
      have h1 := (hasDerivAt_norm_sub_line p r a hrp).pow 2
      have hne : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrp)
      convert h1 using 1
      simp only [zero_smul, add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      field_simp
    exact hsq.ofReal_comp
  have hne : ((‖(r + (0 : ℝ) • a) - p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simp [sub_eq_zero, hrp]
  have hdiv := (hasDerivAt_greenScalar_line ξ lam p r a hrp).div hnorm_deriv hne
  convert hdiv using 1
  have hnorm : ((‖r - p‖ : ℝ) : ℂ) ≠ 0 := by simp [sub_eq_zero, hrp]
  simp only [zero_smul, add_zero]; push_cast; field_simp; ring

private lemma inner_euclideanSpace_real' (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = dotProduct (WithLp.ofLp u) (WithLp.ofLp v) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_sq_euclideanSpace_real' (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = dotProduct (WithLp.ofLp v) (WithLp.ofLp v) := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_real']

private lemma quadForm_radialProjector (p r a : EuclideanSpace ℝ (Fin 3)) :
    dotProduct (WithLp.ofLp a) (radialProjector p r *ᵥ WithLp.ofLp a) =
      inner ℝ a (r - p) ^ 2 / ‖r - p‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, radialProjector_apply, inner_euclideanSpace_real',
    Fin.sum_univ_three]
  ring

private lemma quadForm_perpProjector (p r a : EuclideanSpace ℝ (Fin 3)) :
    dotProduct (WithLp.ofLp a) (perpProjector p r *ᵥ WithLp.ofLp a) =
      ‖a‖ ^ 2 - inner ℝ a (r - p) ^ 2 / ‖r - p‖ ^ 2 := by
  simp only [perpProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    quadForm_radialProjector, ← norm_sq_euclideanSpace_real']

/-- Directional derivative of `perpProjector p (r + t • a)` at $t = 0$. -/
def perpProjectorDeriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  -((‖r - p‖ ^ 2)⁻¹ •
    (Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjector p r +
      perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p))))

theorem perpProjectorDeriv_def (p r a : EuclideanSpace ℝ (Fin 3)) :
    perpProjectorDeriv p r a = -((‖r - p‖ ^ 2)⁻¹ •
      (Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjector p r +
        perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p)))) := rfl

/-- Directional derivative of `radialProjector p (r + t • a)` at $t = 0$. -/
def radialProjectorDeriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  -perpProjectorDeriv p r a

theorem radialProjectorDeriv_def (p r a : EuclideanSpace ℝ (Fin 3)) :
    radialProjectorDeriv p r a = -perpProjectorDeriv p r a := rfl

private def gradRealPart (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(inner ℝ a (r - p)) • perpProjector p r -
    (Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjector p r +
      perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p)))

private def gradImagPart (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(‖r - p‖ * inner ℝ a (r - p)) • perpProjector p r

private def gradRealPartDeriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-‖a‖ ^ 2) • perpProjector p r - inner ℝ a (r - p) • perpProjectorDeriv p r a -
    (Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * perpProjector p r +
      Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjectorDeriv p r a +
      perpProjectorDeriv p r a * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p)) +
      perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a))

private def gradImagPartDeriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-(inner ℝ a (r - p) / ‖r - p‖ * inner ℝ a (r - p) + ‖r - p‖ * ‖a‖ ^ 2)) •
      perpProjector p r -
    (‖r - p‖ * inner ℝ a (r - p)) • perpProjectorDeriv p r a

private lemma channelGradient_eq_split (ξ : ℂ) (lam : ℝ) (p r a : EuclideanSpace ℝ (Fin 3)) :
    channelGradient ξ lam p r a =
      (greenScalar ξ lam p r / ((‖r - p‖ ^ 2 : ℝ) : ℂ)) •
        ((gradRealPart p r a).map Complex.ofReal +
          (((2 * Real.pi / lam : ℝ) : ℂ) * Complex.I) •
            (gradImagPart p r a).map Complex.ofReal) := by
  by_cases hrp : r = p
  · subst hrp; simp
  · have hne : ((‖r - p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simp [sub_eq_zero, hrp]
    ext i j
    simp only [channelGradient_apply, gradRealPart, gradImagPart, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply,
      elementChannel_apply, smul_eq_mul, Fin.sum_univ_three]
    push_cast; field_simp; ring

private lemma hasDerivAt_gradRealPart_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ gradRealPart p (r + t • a) a) (gradRealPartDeriv p r a) 0 := by
  have hP := hasDerivAt_perpProjector_line p r a hrp
  have hneg : HasDerivAt (fun t : ℝ ↦ -inner ℝ a ((r + t • a) - p)) (-(‖a‖ ^ 2)) 0 :=
    (hasDerivAt_inner_line p r a).neg
  have h1 := hasDerivAt_matrix_smul hneg hP
  have h2 := hasDerivAt_matrix_mul (hasDerivAt_vecMulVec_left p r a a) hP
  have h3 := hasDerivAt_matrix_mul hP (hasDerivAt_vecMulVec_right p r a a)
  convert hasDerivAt_matrix_sub h1 (hasDerivAt_matrix_add h2 h3) using 1
  · ext t i j; simp [gradRealPart]
  · ext i j
    simp only [gradRealPartDeriv, perpProjectorDeriv, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, zero_smul, add_zero]
    ring

private lemma hasDerivAt_gradImagPart_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ gradImagPart p (r + t • a) a) (gradImagPartDeriv p r a) 0 := by
  have hsc := (hasDerivAt_norm_sub_line p r a hrp).mul (hasDerivAt_inner_line p r a)
  convert hasDerivAt_matrix_smul hsc.neg (hasDerivAt_perpProjector_line p r a hrp) using 1
  · ext t i j; simp [gradImagPart]
  · ext i j
    simp only [gradImagPartDeriv, perpProjectorDeriv, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_smul, add_zero, Pi.neg_apply,
      Pi.mul_apply]
    ring

private lemma vecMulVec_mul_vecMulVec' (u v w z : EuclideanSpace ℝ (Fin 3)) :
    Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp v) *
        Matrix.vecMulVec (WithLp.ofLp w) (WithLp.ofLp z) =
      inner ℝ v w • Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp z) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    inner_euclideanSpace_real', dotProduct, Fin.sum_univ_three]
  ring

private lemma real_hessian_eq_real_part (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    hessianXi1 p r a + hessianXi2 p r a + hessianXi3 p r a =
      -(3 * inner ℝ a (r - p) / ‖r - p‖ ^ 2) • gradRealPart p r a +
        gradRealPartDeriv p r a := by
  have hd : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrp)
  set V₀ := Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp (r - p))
  set V₁ := Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a)
  set V₂ := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p))
  set D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  set s := inner ℝ a (r - p)
  set d2 := ‖r - p‖ ^ 2
  have hs_eq : inner ℝ a (r - p) = s := rfl
  have hd2_eq : ‖r - p‖ ^ 2 = d2 := rfl
  have hd2 : d2 ≠ 0 := pow_ne_zero 2 hd
  have hP_eq : radialProjector p r = d2⁻¹ • V₀ := radialProjector_eq_smul_vecMulVec p r
  have hV₁V₁ : V₁ * V₁ = s • V₁ := vecMulVec_mul_vecMulVec' _ _ _ _
  have hV₂V₂ : V₂ * V₂ = s • V₂ := by
    simpa [V₂, s, real_inner_comm] using vecMulVec_mul_vecMulVec' a (r - p) a (r - p)
  have hV₁V₂ : V₁ * V₂ = ‖a‖ ^ 2 • V₀ := by
    simpa [V₁, V₂, V₀, real_inner_self_eq_norm_sq] using
      vecMulVec_mul_vecMulVec' (r - p) a a (r - p)
  have hV₁V₀ : V₁ * V₀ = s • V₀ := by
    simpa [V₁, V₀, s] using vecMulVec_mul_vecMulVec' (r - p) a (r - p) (r - p)
  have hV₀V₂ : V₀ * V₂ = s • V₀ := by
    simpa [V₀, V₂, s, real_inner_comm] using vecMulVec_mul_vecMulVec' (r - p) (r - p) a (r - p)
  have hDV₀ : D * V₀ = s • V₂ := by
    simpa [D, V₀, V₂, s] using vecMulVec_mul_vecMulVec' a a (r - p) (r - p)
  have hV₀D : V₀ * D = s • V₁ := by
    simpa [V₀, D, V₁, s, real_inner_comm] using vecMulVec_mul_vecMulVec' (r - p) (r - p) a a
  have hV₁P : V₁ * perpProjector p r = V₁ - (s / d2) • V₀ := by
    rw [perpProjector_def, Matrix.mul_sub, Matrix.mul_one, hP_eq, Matrix.mul_smul, hV₁V₀, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hPV₂ : perpProjector p r * V₂ = V₂ - (s / d2) • V₀ := by
    rw [perpProjector_def, Matrix.sub_mul, Matrix.one_mul, hP_eq, Matrix.smul_mul, hV₀V₂, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hDP : D * perpProjector p r = D - (s / d2) • V₂ := by
    rw [perpProjector_def, Matrix.mul_sub, Matrix.mul_one, hP_eq, Matrix.mul_smul, hDV₀, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hPD : perpProjector p r * D = D - (s / d2) • V₁ := by
    rw [perpProjector_def, Matrix.sub_mul, Matrix.one_mul, hP_eq, Matrix.smul_mul, hV₀D, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hPDP : perpProjector p r * D * perpProjector p r =
      D - (s / d2) • V₁ - (s / d2) • V₂ + (s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hPD, Matrix.sub_mul, hDP, Matrix.smul_mul, hV₁P]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hPDrad : radialProjector p r * D * perpProjector p r =
      (s / d2) • V₁ - (s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hP_eq, Matrix.smul_mul, hV₀D, Matrix.smul_mul, Matrix.smul_mul, hV₁P]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
  have hradDP : perpProjector p r * D * radialProjector p r =
      (s / d2) • V₂ - (s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hPD, Matrix.sub_mul, hP_eq, Matrix.mul_smul, hDV₀, Matrix.smul_mul, Matrix.mul_smul, hV₁V₀]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
  have hPp' : perpProjectorDeriv p r a = -d2⁻¹ • V₁ - d2⁻¹ • V₂ + (2 * s / d2 ^ 2) • V₀ := by
    rw [perpProjectorDeriv, hV₁P, hPV₂]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp; ring
  have hV₁D : V₁ * perpProjectorDeriv p r a =
      -(s / d2) • V₁ - (‖a‖ ^ 2 / d2 - 2 * s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hPp']
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, hV₁V₁, hV₁V₂, hV₁V₀]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hDV₂ : perpProjectorDeriv p r a * V₂ =
      -(s / d2) • V₂ - (‖a‖ ^ 2 / d2 - 2 * s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hPp']
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, hV₁V₂, hV₂V₂, hV₀V₂]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  rw [hessianXi1_def, hessianXi2_def, hessianXi3_def, gradRealPart, gradRealPartDeriv,
    quadForm_radialProjector, quadForm_perpProjector, hPDP, hPDrad, hradDP, hV₁D, hDV₂, hPp',
    hV₁P, hPV₂, hDP, hPD, perpProjector_def, hP_eq]
  simp_rw [← hs_eq, ← hd2_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

private lemma real_hessian_eq_imag_part (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    ‖r - p‖ • hessianXi2 p r a + (2 * ‖r - p‖) • hessianXi3 p r a =
      -(3 * inner ℝ a (r - p) / ‖r - p‖ ^ 2) • gradImagPart p r a +
        gradImagPartDeriv p r a - (inner ℝ a (r - p) / ‖r - p‖) • gradRealPart p r a := by
  have hd : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrp)
  set V₀ := Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp (r - p))
  set V₁ := Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a)
  set V₂ := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p))
  set D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  set s := inner ℝ a (r - p)
  set d2 := ‖r - p‖ ^ 2
  have hs_eq : inner ℝ a (r - p) = s := rfl
  have hd2_eq : ‖r - p‖ ^ 2 = d2 := rfl
  have hd2 : d2 ≠ 0 := pow_ne_zero 2 hd
  have hP_eq : radialProjector p r = d2⁻¹ • V₀ := radialProjector_eq_smul_vecMulVec p r
  have hV₁V₀ : V₁ * V₀ = s • V₀ := by
    simpa [V₁, V₀, s] using vecMulVec_mul_vecMulVec' (r - p) a (r - p) (r - p)
  have hV₀V₂ : V₀ * V₂ = s • V₀ := by
    simpa [V₀, V₂, s, real_inner_comm] using vecMulVec_mul_vecMulVec' (r - p) (r - p) a (r - p)
  have hDV₀ : D * V₀ = s • V₂ := by
    simpa [D, V₀, V₂, s] using vecMulVec_mul_vecMulVec' a a (r - p) (r - p)
  have hV₀D : V₀ * D = s • V₁ := by
    simpa [V₀, D, V₁, s, real_inner_comm] using vecMulVec_mul_vecMulVec' (r - p) (r - p) a a
  have hV₁P : V₁ * perpProjector p r = V₁ - (s / d2) • V₀ := by
    rw [perpProjector_def, Matrix.mul_sub, Matrix.mul_one, hP_eq, Matrix.mul_smul, hV₁V₀, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hPV₂ : perpProjector p r * V₂ = V₂ - (s / d2) • V₀ := by
    rw [perpProjector_def, Matrix.sub_mul, Matrix.one_mul, hP_eq, Matrix.smul_mul, hV₀V₂, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hPD : perpProjector p r * D = D - (s / d2) • V₁ := by
    rw [perpProjector_def, Matrix.sub_mul, Matrix.one_mul, hP_eq, Matrix.smul_mul, hV₀D, smul_smul,
      div_eq_mul_inv, mul_comm]
  have hPDrad : radialProjector p r * D * perpProjector p r =
      (s / d2) • V₁ - (s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hP_eq, Matrix.smul_mul, hV₀D, Matrix.smul_mul, Matrix.smul_mul, hV₁P]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
  have hradDP : perpProjector p r * D * radialProjector p r =
      (s / d2) • V₂ - (s ^ 2 / d2 ^ 2) • V₀ := by
    rw [hPD, Matrix.sub_mul, hP_eq, Matrix.mul_smul, hDV₀, Matrix.smul_mul, Matrix.mul_smul, hV₁V₀]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
  have hPp' : perpProjectorDeriv p r a = -d2⁻¹ • V₁ - d2⁻¹ • V₂ + (2 * s / d2 ^ 2) • V₀ := by
    rw [perpProjectorDeriv, hV₁P, hPV₂]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp; ring
  rw [hessianXi2_def, hessianXi3_def, gradRealPart, gradImagPart, gradImagPartDeriv,
    quadForm_radialProjector, quadForm_perpProjector, hPDrad, hradDP, hPp', hV₁P, hPV₂,
    perpProjector_def, hP_eq]
  simp_rw [← hs_eq, ← hd2_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

private lemma real_hessian_eq_sq_part (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    (‖r - p‖ ^ 2) • hessianXi3 p r a =
      -(inner ℝ a (r - p) / ‖r - p‖) • gradImagPart p r a := by
  have hd : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrp)
  ext i j
  simp only [hessianXi3_def, gradImagPart, dotProduct, Matrix.mulVec, radialProjector_apply,
    inner_euclideanSpace_real', Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  field_simp

/-- Directional derivative of `t ↦ channelGradient ξ lam p (r + t • a) a` at $t = 0$ for
$\mathbf{r} \neq \mathbf{p}$, equal to $2 \mathcal{H}_m(\mathbf{a})$. -/
theorem hasDerivAt_channelGradient_line (ξ : ℂ) (lam : ℝ) (p r a : EuclideanSpace ℝ (Fin 3))
    (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ channelGradient ξ lam p (r + t • a) a)
      ((2 : ℂ) • channelHessian ξ lam p r a) 0 := by
  simp_rw [channelGradient_eq_split]
  have hφ := hasDerivAt_greenScalar_div_norm_sq_line ξ lam p r a hrp
  have hR := hasDerivAt_map_ofReal (hasDerivAt_gradRealPart_line p r a hrp)
  have hI := hasDerivAt_map_ofReal (hasDerivAt_gradImagPart_line p r a hrp)
  have hI_scaled := hasDerivAt_matrix_smul
    (hasDerivAt_const (0 : ℝ) (((2 * Real.pi / lam : ℝ) : ℂ) * Complex.I)) hI
  rw [zero_smul, zero_add] at hI_scaled
  have hprod := hasDerivAt_matrix_smul hφ (hasDerivAt_matrix_add hR hI_scaled)
  convert hprod using 1
  rw [← channelHessianUnhalved_def, channelHessianUnhalved_eq]
  ext i j
  have h1ij : ((hessianXi1 p r a i j : ℝ) : ℂ) + ((hessianXi2 p r a i j : ℝ) : ℂ) +
      ((hessianXi3 p r a i j : ℝ) : ℂ) =
      -(3 * ((inner ℝ a (r - p) : ℝ) : ℂ) / ((‖r - p‖ : ℝ) : ℂ) ^ 2) *
        ((gradRealPart p r a i j : ℝ) : ℂ) + ((gradRealPartDeriv p r a i j : ℝ) : ℂ) := by
    exact_mod_cast congr_fun (congr_fun (real_hessian_eq_real_part p r a hrp) i) j
  have h2ij : ((‖r - p‖ : ℝ) : ℂ) * ((hessianXi2 p r a i j : ℝ) : ℂ) +
      2 * ((‖r - p‖ : ℝ) : ℂ) * ((hessianXi3 p r a i j : ℝ) : ℂ) =
      -(3 * ((inner ℝ a (r - p) : ℝ) : ℂ) / ((‖r - p‖ : ℝ) : ℂ) ^ 2) *
        ((gradImagPart p r a i j : ℝ) : ℂ) + ((gradImagPartDeriv p r a i j : ℝ) : ℂ) -
        ((inner ℝ a (r - p) : ℝ) : ℂ) / ((‖r - p‖ : ℝ) : ℂ) *
          ((gradRealPart p r a i j : ℝ) : ℂ) := by
    exact_mod_cast congr_fun (congr_fun (real_hessian_eq_imag_part p r a hrp) i) j
  have h3ij : ((‖r - p‖ : ℝ) : ℂ) ^ 2 * ((hessianXi3 p r a i j : ℝ) : ℂ) =
      -(((inner ℝ a (r - p) : ℝ) : ℂ) / ((‖r - p‖ : ℝ) : ℂ)) *
        ((gradImagPart p r a i j : ℝ) : ℂ) := by
    exact_mod_cast congr_fun (congr_fun (real_hessian_eq_sq_part p r a hrp) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, zero_smul,
    add_zero]
  set X1 : ℂ := ((hessianXi1 p r a i j : ℝ) : ℂ)
  set X2 : ℂ := ((hessianXi2 p r a i j : ℝ) : ℂ)
  set X3 : ℂ := ((hessianXi3 p r a i j : ℝ) : ℂ)
  set R0 : ℂ := ((gradRealPart p r a i j : ℝ) : ℂ)
  set R1 : ℂ := ((gradRealPartDeriv p r a i j : ℝ) : ℂ)
  set I0 : ℂ := ((gradImagPart p r a i j : ℝ) : ℂ)
  set I1 : ℂ := ((gradImagPartDeriv p r a i j : ℝ) : ℂ)
  set dC : ℂ := ((‖r - p‖ : ℝ) : ℂ)
  set sC : ℂ := ((inner ℝ a (r - p) : ℝ) : ℂ)
  set cC : ℂ := ((2 * Real.pi / lam : ℝ) : ℂ)
  have hdC : dC ≠ 0 := by simp [dC, sub_eq_zero, hrp]
  have hdC2 : ((‖r - p‖ ^ 2 : ℝ) : ℂ) = dC ^ 2 := by simp [dC]
  have hdiv : ((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ) = sC / dC ^ 2 := by simp [sC, dC]
  have hcC_mul : ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ) = cC * dC := by
    simp only [cC, dC, Complex.ofReal_mul]
  have hX1 : X1 = -(3 * sC / dC ^ 2) * R0 + R1 - X2 - X3 := by linear_combination h1ij
  have hX2 : dC * X2 = -(3 * sC / dC ^ 2) * I0 + I1 - sC / dC * R0 - 2 * dC * X3 := by
    linear_combination h2ij
  have hX3 : dC ^ 2 * X3 = -(sC / dC) * I0 := h3ij
  rw [hcC_mul, hdC2, hdiv, hX1]
  have hmul : greenScalar ξ lam p r / dC ^ 2 *
      (-(3 * sC / dC ^ 2) * R0 + R1 - X2 - X3 +
        (1 + Complex.I * (cC * dC)) * X2 + (1 + Complex.I * (cC * dC)) ^ 2 * X3) =
      (greenScalar ξ lam p r / dC ^ 3) *
        (dC * (-(3 * sC / dC ^ 2) * R0 + R1) +
          (Complex.I * cC) * dC * (dC * X2) +
          (2 * Complex.I * cC + (Complex.I * cC) ^ 2 * dC) * (dC ^ 2 * X3)) := by
    field_simp; ring
  have hmul2 : greenScalar ξ lam p r / dC ^ 3 *
      (dC * (-(3 * sC / dC ^ 2) * R0 + R1) +
        Complex.I * cC * dC * (-(3 * sC / dC ^ 2) * I0 + I1 - sC / dC * R0 - 2 * dC * X3) +
        (2 * Complex.I * cC + (Complex.I * cC) ^ 2 * dC) * (dC ^ 2 * X3)) =
      greenScalar ξ lam p r / dC ^ 3 *
        (dC * (-(3 * sC / dC ^ 2) * R0 + R1) +
          Complex.I * cC * dC * (-(3 * sC / dC ^ 2) * I0 + I1 - sC / dC * R0) +
          (Complex.I * cC) ^ 2 * dC * (dC ^ 2 * X3)) := by
    ring
  rw [hmul, hX2, hmul2, hX3]
  field_simp; ring

/-- Directional derivative of the matrix product $t \mapsto A(t) D B(t)$ at $t = 0$. -/
def mulDeriv (A A' D B B' : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A' * D * B + A * D * B'

theorem mulDeriv_def (A A' D B B' : Matrix (Fin 3) (Fin 3) ℝ) :
    mulDeriv A A' D B B' = A' * D * B + A * D * B' := rfl

/-- Directional derivative of the quadratic-scaled matrix $t \mapsto (a^T A(t) a) B(t)$
at $t = 0$. -/
def quadDeriv (a : EuclideanSpace ℝ (Fin 3))
    (A A' B B' : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (dotProduct (WithLp.ofLp a) (A' *ᵥ WithLp.ofLp a)) • B +
    (dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)) • B'

theorem quadDeriv_def (a : EuclideanSpace ℝ (Fin 3))
    (A A' B B' : Matrix (Fin 3) (Fin 3) ℝ) :
    quadDeriv a A A' B B' =
      (dotProduct (WithLp.ofLp a) (A' *ᵥ WithLp.ofLp a)) • B +
        (dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)) • B' := rfl

private lemma hasDerivAt_mulDeriv {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Matrix (Fin 3) (Fin 3) ℝ} (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun t ↦ A t * D * B t) (mulDeriv (A 0) A' D (B 0) B') 0 :=
  hasDerivAt_matrix_mul (hasDerivAt_matrix_mul_const D hA) hB

private lemma hasDerivAt_quadDeriv {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Matrix (Fin 3) (Fin 3) ℝ} (a : EuclideanSpace ℝ (Fin 3))
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun t ↦ (dotProduct (WithLp.ofLp a) (A t *ᵥ WithLp.ofLp a)) • B t)
      (quadDeriv a (A 0) A' (B 0) B') 0 := by
  have hrow : ∀ i : Fin 3, HasDerivAt (fun t ↦ (A t *ᵥ WithLp.ofLp a) i)
      ((A' *ᵥ WithLp.ofLp a) i) 0 := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((hasDerivAt_matrix_entry hA i 0).mul_const (a.ofLp 0)).add
      ((hasDerivAt_matrix_entry hA i 1).mul_const (a.ofLp 1))).add
      ((hasDerivAt_matrix_entry hA i 2).mul_const (a.ofLp 2))
  have hq : HasDerivAt (fun t ↦ dotProduct (WithLp.ofLp a) (A t *ᵥ WithLp.ofLp a))
      (dotProduct (WithLp.ofLp a) (A' *ᵥ WithLp.ofLp a)) 0 := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((hrow 0).const_mul (a.ofLp 0)).add ((hrow 1).const_mul (a.ofLp 1))).add
      ((hrow 2).const_mul (a.ofLp 2))
  exact hasDerivAt_matrix_smul hq hB

/-- Directional derivative $\tilde{\mathbf{\Xi}}_1$ of `hessianXi1` along line
$\mathbf{r} + t\mathbf{a}$ at $t = 0$. -/
def hessianXi1Deriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let P := radialProjector p r; let Pp := perpProjector p r
  let P' := radialProjectorDeriv p r a; let Pp' := perpProjectorDeriv p r a
  let D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  (-2 : ℝ) • mulDeriv Pp Pp' D Pp Pp' + (2 : ℝ) • mulDeriv P P' D Pp Pp' +
    (2 : ℝ) • mulDeriv Pp Pp' D P P' + quadDeriv a P P' Pp Pp' +
    (2 : ℝ) • quadDeriv a Pp Pp' P P'

theorem hessianXi1Deriv_def (p r a : EuclideanSpace ℝ (Fin 3)) :
    hessianXi1Deriv p r a =
      let P := radialProjector p r; let Pp := perpProjector p r
      let P' := radialProjectorDeriv p r a; let Pp' := perpProjectorDeriv p r a
      let D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
      (-2 : ℝ) • mulDeriv Pp Pp' D Pp Pp' + (2 : ℝ) • mulDeriv P P' D Pp Pp' +
        (2 : ℝ) • mulDeriv Pp Pp' D P P' + quadDeriv a P P' Pp Pp' +
        (2 : ℝ) • quadDeriv a Pp Pp' P P' := rfl

/-- Directional derivative $\tilde{\mathbf{\Xi}}_2$ of `hessianXi2` along line
$\mathbf{r} + t\mathbf{a}$ at $t = 0$. -/
def hessianXi2Deriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let P := radialProjector p r; let Pp := perpProjector p r
  let P' := radialProjectorDeriv p r a; let Pp' := perpProjectorDeriv p r a
  let D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  (2 : ℝ) • mulDeriv P P' D Pp Pp' + (2 : ℝ) • mulDeriv Pp Pp' D P P' -
    quadDeriv a Pp Pp' Pp Pp'

theorem hessianXi2Deriv_def (p r a : EuclideanSpace ℝ (Fin 3)) :
    hessianXi2Deriv p r a =
      let P := radialProjector p r; let Pp := perpProjector p r
      let P' := radialProjectorDeriv p r a; let Pp' := perpProjectorDeriv p r a
      let D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
      (2 : ℝ) • mulDeriv P P' D Pp Pp' + (2 : ℝ) • mulDeriv Pp Pp' D P P' -
        quadDeriv a Pp Pp' Pp Pp' := rfl

/-- Directional derivative $\tilde{\mathbf{\Xi}}_3$ of `hessianXi3` along line
$\mathbf{r} + t\mathbf{a}$ at $t = 0$. -/
def hessianXi3Deriv (p r a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  quadDeriv a (radialProjector p r) (radialProjectorDeriv p r a)
    (perpProjector p r) (perpProjectorDeriv p r a)

theorem hessianXi3Deriv_def (p r a : EuclideanSpace ℝ (Fin 3)) :
    hessianXi3Deriv p r a =
      quadDeriv a (radialProjector p r) (radialProjectorDeriv p r a)
        (perpProjector p r) (perpProjectorDeriv p r a) := rfl

private lemma hasDerivAt_hessianXi1_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ hessianXi1 p (r + t • a) a) (hessianXi1Deriv p r a) 0 := by
  have hP := hasDerivAt_radialProjector_line p r a hrp
  have hPp := hasDerivAt_perpProjector_line p r a hrp
  set D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  convert hasDerivAt_matrix_add (hasDerivAt_matrix_add (hasDerivAt_matrix_add (hasDerivAt_matrix_add
    (hasDerivAt_matrix_const_smul (-2 : ℝ) (hasDerivAt_mulDeriv D hPp hPp))
    (hasDerivAt_matrix_const_smul (2 : ℝ) (hasDerivAt_mulDeriv D hP hPp)))
    (hasDerivAt_matrix_const_smul (2 : ℝ) (hasDerivAt_mulDeriv D hPp hP)))
    (hasDerivAt_quadDeriv a hP hPp))
    (hasDerivAt_matrix_const_smul (2 : ℝ) (hasDerivAt_quadDeriv a hPp hP)) using 1
  · ext t; dsimp only [D]; simp only [hessianXi1, smul_smul]
  · simp [hessianXi1Deriv, radialProjectorDeriv, perpProjectorDeriv, D]

private lemma hasDerivAt_hessianXi2_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ hessianXi2 p (r + t • a) a) (hessianXi2Deriv p r a) 0 := by
  have hP := hasDerivAt_radialProjector_line p r a hrp
  have hPp := hasDerivAt_perpProjector_line p r a hrp
  set D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  convert hasDerivAt_matrix_sub (hasDerivAt_matrix_add
    (hasDerivAt_matrix_const_smul (2 : ℝ) (hasDerivAt_mulDeriv D hP hPp))
    (hasDerivAt_matrix_const_smul (2 : ℝ) (hasDerivAt_mulDeriv D hPp hP)))
    (hasDerivAt_quadDeriv a hPp hPp) using 1
  · ext t; dsimp only [D]; simp only [hessianXi2]
  · simp [hessianXi2Deriv, radialProjectorDeriv, perpProjectorDeriv, D]

private lemma hasDerivAt_hessianXi3_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ hessianXi3 p (r + t • a) a) (hessianXi3Deriv p r a) 0 := by
  convert hasDerivAt_quadDeriv a (hasDerivAt_radialProjector_line p r a hrp)
    (hasDerivAt_perpProjector_line p r a hrp) using 1
  · ext t; simp only [hessianXi3]
  · simp [hessianXi3Deriv, radialProjectorDeriv, perpProjectorDeriv]

/-- Third directional derivative of `elementChannel` along `r + t • a` at $t = 0$. -/
def channelThirdDeriv (ξ : ℂ) (lam : ℝ) (p r a : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let φ := greenScalar ξ lam p r / ((‖r - p‖ ^ 2 : ℝ) : ℂ)
  let φ' := -(3 + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)) *
    ((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ) * φ
  let α : ℂ := 1 + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)
  let α' : ℂ := Complex.I * ((2 * Real.pi / lam * (inner ℝ a (r - p) / ‖r - p‖) : ℝ) : ℂ)
  let M := (hessianXi1 p r a).map Complex.ofReal + α • (hessianXi2 p r a).map Complex.ofReal +
    α ^ 2 • (hessianXi3 p r a).map Complex.ofReal
  let M' := (hessianXi1Deriv p r a).map Complex.ofReal +
    (α' • (hessianXi2 p r a).map Complex.ofReal + α • (hessianXi2Deriv p r a).map Complex.ofReal) +
    ((2 * α * α') • (hessianXi3 p r a).map Complex.ofReal +
      α ^ 2 • (hessianXi3Deriv p r a).map Complex.ofReal)
  φ' • M + φ • M'

theorem channelThirdDeriv_def (ξ : ℂ) (lam : ℝ) (p r a : EuclideanSpace ℝ (Fin 3)) :
    channelThirdDeriv ξ lam p r a =
      let φ := greenScalar ξ lam p r / ((‖r - p‖ ^ 2 : ℝ) : ℂ)
      let φ' := -(3 + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)) *
        ((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ) * φ
      let α : ℂ := 1 + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)
      let α' : ℂ := Complex.I * ((2 * Real.pi / lam * (inner ℝ a (r - p) / ‖r - p‖) : ℝ) : ℂ)
      let M := (hessianXi1 p r a).map Complex.ofReal + α • (hessianXi2 p r a).map Complex.ofReal +
        α ^ 2 • (hessianXi3 p r a).map Complex.ofReal
      let M' := (hessianXi1Deriv p r a).map Complex.ofReal +
        (α' • (hessianXi2 p r a).map Complex.ofReal +
          α • (hessianXi2Deriv p r a).map Complex.ofReal) +
        ((2 * α * α') • (hessianXi3 p r a).map Complex.ofReal +
          α ^ 2 • (hessianXi3Deriv p r a).map Complex.ofReal)
      φ' • M + φ • M' := rfl

/-- Third directional derivative of `elementChannel` along `r + t • a` at $t = 0$. -/
theorem hasDerivAt_channelSecondDeriv_line (ξ : ℂ) (lam : ℝ)
    (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ (2 : ℂ) • channelHessian ξ lam p (r + t • a) a)
      (channelThirdDeriv ξ lam p r a) 0 := by
  have hseq : (fun t : ℝ ↦ (2 : ℂ) • channelHessian ξ lam p (r + t • a) a) =
      fun t : ℝ ↦ (greenScalar ξ lam p (r + t • a) / ((‖(r + t • a) - p‖ ^ 2 : ℝ) : ℂ)) •
        ((hessianXi1 p (r + t • a) a).map Complex.ofReal +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖(r + t • a) - p‖ : ℝ) : ℂ)) •
            (hessianXi2 p (r + t • a) a).map Complex.ofReal +
          (1 + Complex.I * ((2 * Real.pi / lam * ‖(r + t • a) - p‖ : ℝ) : ℂ)) ^ 2 •
            (hessianXi3 p (r + t • a) a).map Complex.ofReal) := by
    ext t i j; rw [← channelHessianUnhalved_def, channelHessianUnhalved_eq]
  rw [hseq]
  have hφ := hasDerivAt_greenScalar_div_norm_sq_line ξ lam p r a hrp
  have hα : HasDerivAt
      (fun t : ℝ ↦ (1 : ℂ) + Complex.I * ((2 * Real.pi / lam * ‖(r + t • a) - p‖ : ℝ) : ℂ))
      (Complex.I * ((2 * Real.pi / lam * (inner ℝ a (r - p) / ‖r - p‖) : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((2 * Real.pi / lam * ‖(r + t • a) - p‖ : ℝ) : ℂ))
        ((2 * Real.pi / lam * (inner ℝ a (r - p) / ‖r - p‖) : ℝ) : ℂ) 0 :=
      ((hasDerivAt_norm_sub_line p r a hrp).const_mul (2 * Real.pi / lam)).ofReal_comp
    simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) (1 : ℂ)).add (h1.const_mul Complex.I)
  have hα2 : HasDerivAt
      (fun t : ℝ ↦ ((1 : ℂ) + Complex.I * ((2 * Real.pi / lam * ‖(r + t • a) - p‖ : ℝ) : ℂ)) ^ 2)
      (2 * ((1 : ℂ) + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)) *
        (Complex.I * ((2 * Real.pi / lam * (inner ℝ a (r - p) / ‖r - p‖) : ℝ) : ℂ))) 0 := by
    convert hα.pow 2 using 1; simp only [zero_smul, add_zero]; ring
  have hM := hasDerivAt_matrix_add
    (hasDerivAt_matrix_add (hasDerivAt_map_ofReal (hasDerivAt_hessianXi1_line p r a hrp))
      (hasDerivAt_matrix_smul hα (hasDerivAt_map_ofReal (hasDerivAt_hessianXi2_line p r a hrp))))
    (hasDerivAt_matrix_smul hα2 (hasDerivAt_map_ofReal (hasDerivAt_hessianXi3_line p r a hrp)))
  convert hasDerivAt_matrix_smul hφ hM using 1
  ext i j
  simp only [channelThirdDeriv, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, zero_smul, add_zero]

/-- Entrywise derivative of a matrix-valued differentiable function on `ℝ`. -/
theorem entry_hasDerivAt_of_pi {f : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {f' : Matrix (Fin 3) (Fin 3) ℂ} {t₀ : ℝ} (h : HasDerivAt f f' t₀) (i j : Fin 3) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) t₀ :=
  hasDerivAt_matrix_entry h i j

end Papers.arxiv_2502_07318
