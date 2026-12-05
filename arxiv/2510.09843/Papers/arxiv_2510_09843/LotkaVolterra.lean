module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Boldeanu and Mircea Neagu,
   "Lagrange-Hamilton geometry applied to a Lotka-Volterra dynamical system",
   arXiv:2510.09843 (v1), https://arxiv.org/abs/2510.09843.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Geometry.Finsler.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Three-Species Competitive Lotka–Volterra Dynamical System and Coordinate Jets

This module formalizes the three-species competitive Lotka–Volterra dynamical system on
`EuclideanSpace ℝ (Fin 3)` together with its first- and second-order coordinate jet calculus,
qualitative population-dynamics properties, and concrete strictly positive coexistence benchmarks
from Sections 1 and 2 of Boldeanu and Neagu (`arXiv:2510.09843v1`).

Given an interaction matrix `a : Matrix (Fin 3) (Fin 3) ℝ` and intrinsic growth vector
`b : Fin 3 → ℝ` (where indices `0, 1, 2 : Fin 3` correspond to species `1, 2, 3`), the competitive
Lotka–Volterra vector field `Papers.arxiv_2510_09843.lotkaVolterraField a b` is defined directly
on `EuclideanSpace ℝ (Fin 3)` by
$$X^i(x) = x_i \left(b_i - \sum_{j=1}^{3} a_{ij} x_j\right).$$
We prove the equivalence between the three-component scalar differential system and the autonomous
vector ODE $\dot{x} = X(x)$, establish $C^\infty$ smoothness and explicit Fréchet derivatives,
compute every entry of `FinslerGeometry.jacobianMatrix` and `FinslerGeometry.partialDeriv2`, verify
extinction and axial carrying-capacity equilibria as well as exponential integrating-factor
representation and forward invariance of the open positive octant, and construct both symmetric and
cyclic asymmetric strictly positive coexistence benchmarks.

## Main declarations

- **Vector field, ODE equivalence, and smoothness**:
  - `Papers.arxiv_2510_09843.lotkaVolterraField`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_zero`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_one`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_two`.
  - `Papers.arxiv_2510_09843.hasDerivAt_lotkaVolterraField_iff`,
    `Papers.arxiv_2510_09843.deriv_lotkaVolterraField_iff`.
  - `Papers.arxiv_2510_09843.contDiff_lotkaVolterraField`,
    `Papers.arxiv_2510_09843.differentiable_lotkaVolterraField`,
    `Papers.arxiv_2510_09843.differentiableAt_lotkaVolterraField`.
- **Exact Jacobian matrix, off-diagonal sign counterexample, and second partial derivatives**:
  - `Papers.arxiv_2510_09843.hasFDerivAt_lotkaVolterraField`,
    `Papers.arxiv_2510_09843.fderiv_lotkaVolterraField_apply`.
  - `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_apply`,
    `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField`,
    `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_diag`,
    `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_of_ne`, and explicit entry
    formulas for all nine components `(0, 0)` through `(2, 2)`.
  - `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_offDiag_neg`,
    `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_offDiag_ne`,
    `Papers.arxiv_2510_09843.exists_pos_lotkaVolterra_jacobianMatrix_offDiag_counterexample`.
  - `Papers.arxiv_2510_09843.partialDeriv_lotkaVolterraField`,
    `Papers.arxiv_2510_09843.partialDeriv2_lotkaVolterraField`,
    `Papers.arxiv_2510_09843.partialDeriv2_lotkaVolterraField_symm`.
- **Population-dynamics equilibria, positive-octant invariance, and coexistence benchmarks**:
  - `Papers.arxiv_2510_09843.lotkaVolterraField_zero_pt`,
    `Papers.arxiv_2510_09843.axialEquilibrium`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_smul_single_eq_zero`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_axialEquilibrium`.
  - `Papers.arxiv_2510_09843.posOctant`,
    `Papers.arxiv_2510_09843.coord_eq_mul_exp_integral_of_hasDerivWithinAt`,
    `Papers.arxiv_2510_09843.mem_posOctant_of_hasDerivWithinAt`,
    `Papers.arxiv_2510_09843.mem_posOctant_of_hasDerivAt`,
    `Papers.arxiv_2510_09843.mem_nonnegOrthant_of_hasDerivWithinAt`.
  - `Papers.arxiv_2510_09843.coexistencePt`, `Papers.arxiv_2510_09843.symmMatrix`,
    `Papers.arxiv_2510_09843.symmGrowth`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_symmMatrix_coexistencePt`,
    `Papers.arxiv_2510_09843.asymmMatrix`, `Papers.arxiv_2510_09843.asymmGrowth`,
    `Papers.arxiv_2510_09843.lotkaVolterraField_asymmMatrix_coexistencePt`,
    `Papers.arxiv_2510_09843.asymmMatrix_cyclic_prod_ne`.

## Source correspondence

- Source paper: Ana-Maria Boldeanu and Mircea Neagu, *"Lagrange-Hamilton geometry applied to a
  Lotka-Volterra dynamical system"*, `arXiv:2510.09843v1`
  (`Lotka-Volterra_dynamical_system.tex`).
- Section 1, `\label{PR}` (three-species competitive Lotka–Volterra ODE system):
  `Papers.arxiv_2510_09843.lotkaVolterraField`,
  `Papers.arxiv_2510_09843.hasDerivAt_lotkaVolterraField_iff`,
  `Papers.arxiv_2510_09843.deriv_lotkaVolterraField_iff`.
- Section 2, `\label{field}` and `\label{DS}` (vector field $X = (X^1, X^2, X^3)$ on $\mathbb{R}^3$
  and dynamical system $dx^i/dt = X^i(x(t))$):
  `Papers.arxiv_2510_09843.lotkaVolterraField_zero`,
  `Papers.arxiv_2510_09843.lotkaVolterraField_one`,
  `Papers.arxiv_2510_09843.lotkaVolterraField_two`,
  `Papers.arxiv_2510_09843.contDiff_lotkaVolterraField`.
- Section 2, Jacobian matrix $J = (\partial X^i / \partial x^j)$ (lines 165–183):
  `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_apply`,
  `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_zero_zero`,
  `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_one_one`,
  `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_two_two`,
  `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_of_ne`,
  `Papers.arxiv_2510_09843.partialDeriv2_lotkaVolterraField`.

## Formalization Notes

- **Section 2, displayed Jacobian matrix $J$ (`arXiv:2510.09843v1`, lines 168–174)**:
  Differentiating $X^i(x) = x_i(b_i - a_{i1} x_1 - a_{i2} x_2 - a_{i3} x_3)$ with respect to $x^j$
  for $i \neq j$ gives $\partial X^i / \partial x^j = -a_{ij} x_i$, whereas the displayed
  $3 \times 3$ matrix in Section 2 writes the unsigned off-diagonal entries $a_{ij} x_i$ (the
  diagonal entries $J_{11}, J_{22}, J_{33}$ on lines 178–182 carry the minus signs). Under the
  paper's standing positivity assumptions $a_{ij} > 0$ and $b_i > 0$ on the positive population
  octant $x_i > 0$, every off-diagonal entry satisfies
  $\partial X^i / \partial x^j = -a_{ij} x_i < 0 < a_{ij} x_i$, so
  $\partial X^i / \partial x^j \neq a_{ij} x_i$
  (`Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_offDiag_ne` and
  `Papers.arxiv_2510_09843.exists_pos_lotkaVolterra_jacobianMatrix_offDiag_counterexample`). We
  formalize the exact derivative $\partial X^i / \partial x^j = -a_{ij} x_i$ (`i ≠ j`) in
  `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_of_ne`.
-/

public section

namespace Papers.arxiv_2510_09843

open Matrix MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ match i with
    | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁ | ⟨2, _⟩ => h₂⟩

/-! ### 1. Lotka–Volterra Vector Field, ODE Equivalence, and Smoothness -/

section VectorField

/-- The three-species competitive Lotka–Volterra vector field on `EuclideanSpace ℝ (Fin 3)` with
interaction matrix `a : Matrix (Fin 3) (Fin 3) ℝ` and intrinsic growth rates `b : Fin 3 → ℝ`,
sending `x` to the vector with components `x i * (b i - ∑ j : Fin 3, a i j * x j)`. -/
def lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ x i * (b i - ∑ j : Fin 3, a i j * x j)

/-- Definitional formula for `Papers.arxiv_2510_09843.lotkaVolterraField`. -/
theorem lotkaVolterraField_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lotkaVolterraField a b x =
      WithLp.toLp 2 fun i ↦ x i * (b i - ∑ j : Fin 3, a i j * x j) := by rfl

@[simp, grind =]
theorem lotkaVolterraField_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lotkaVolterraField a b x i = x i * (b i - ∑ j : Fin 3, a i j * x j) := by rfl

/-- Explicit formula for the first component (`i = 0`, species `1`) of
`Papers.arxiv_2510_09843.lotkaVolterraField a b x`. -/
theorem lotkaVolterraField_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lotkaVolterraField a b x 0 =
      x 0 * (b 0 - a 0 0 * x 0 - a 0 1 * x 1 - a 0 2 * x 2) := by
  rw [lotkaVolterraField_apply, Fin.sum_univ_three]
  ring

/-- Explicit formula for the second component (`i = 1`, species `2`) of
`Papers.arxiv_2510_09843.lotkaVolterraField a b x`. -/
theorem lotkaVolterraField_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lotkaVolterraField a b x 1 =
      x 1 * (b 1 - a 1 0 * x 0 - a 1 1 * x 1 - a 1 2 * x 2) := by
  rw [lotkaVolterraField_apply, Fin.sum_univ_three]
  ring

/-- Explicit formula for the third component (`i = 2`, species `3`) of
`Papers.arxiv_2510_09843.lotkaVolterraField a b x`. -/
theorem lotkaVolterraField_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lotkaVolterraField a b x 2 =
      x 2 * (b 2 - a 2 0 * x 0 - a 2 1 * x 1 - a 2 2 * x 2) := by
  rw [lotkaVolterraField_apply, Fin.sum_univ_three]
  ring

private lemma hasDerivAt_euclidean_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt x v t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ x s i) (v i) t := by
  constructor
  · intro hx i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
  · intro hx
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, x s i • EuclideanSpace.single i (1 : ℝ))
        (∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hx i).smul_const (EuclideanSpace.single i (1 : ℝ))
    have hx_eq : (fun s ↦ ∑ i : Fin 3, x s i • EuclideanSpace.single i (1 : ℝ)) = x := by
      ext s k
      simp [EuclideanSpace.single, Pi.single_apply]
    have hv_eq : ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) = v := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    rwa [hx_eq, hv_eq] at hsum

/-- Equivalence between the vector dynamical system `HasDerivAt x (lotkaVolterraField a b (x t)) t`
on `EuclideanSpace ℝ (Fin 3)` and the explicit three-species scalar Lotka–Volterra ODE system. -/
theorem hasDerivAt_lotkaVolterraField_iff (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt x (lotkaVolterraField a b (x t)) t ↔
      HasDerivAt (fun s ↦ x s 0)
        (x t 0 * (b 0 - a 0 0 * x t 0 - a 0 1 * x t 1 - a 0 2 * x t 2)) t ∧
      HasDerivAt (fun s ↦ x s 1)
        (x t 1 * (b 1 - a 1 0 * x t 0 - a 1 1 * x t 1 - a 1 2 * x t 2)) t ∧
      HasDerivAt (fun s ↦ x s 2)
        (x t 2 * (b 2 - a 2 0 * x t 0 - a 2 1 * x t 1 - a 2 2 * x t 2)) t := by
  rw [hasDerivAt_euclidean_iff, forall_fin_three, lotkaVolterraField_zero,
    lotkaVolterraField_one, lotkaVolterraField_two]

/-- At any point `t` where `x` is differentiable, `deriv x t = lotkaVolterraField a b (x t)` is
equivalent to the explicit three-component scalar `deriv` equations. -/
theorem deriv_lotkaVolterraField_iff (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : DifferentiableAt ℝ x t) :
    deriv x t = lotkaVolterraField a b (x t) ↔
      deriv (fun s ↦ x s 0) t =
        x t 0 * (b 0 - a 0 0 * x t 0 - a 0 1 * x t 1 - a 0 2 * x t 2) ∧
      deriv (fun s ↦ x s 1) t =
        x t 1 * (b 1 - a 1 0 * x t 0 - a 1 1 * x t 1 - a 1 2 * x t 2) ∧
      deriv (fun s ↦ x s 2) t =
        x t 2 * (b 2 - a 2 0 * x t 0 - a 2 1 * x t 1 - a 2 2 * x t 2) := by
  have hcoord : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ x s i) t :=
    differentiableAt_euclidean.mp hx
  have h1 : deriv x t = lotkaVolterraField a b (x t) ↔
      HasDerivAt x (lotkaVolterraField a b (x t)) t :=
    ⟨fun h ↦ h ▸ hx.hasDerivAt, HasDerivAt.deriv⟩
  have hc (i : Fin 3) {w : ℝ} :
      HasDerivAt (fun s ↦ x s i) w t ↔ deriv (fun s ↦ x s i) t = w :=
    ⟨HasDerivAt.deriv, fun h ↦ h ▸ (hcoord i).hasDerivAt⟩
  exact h1.trans ((hasDerivAt_lotkaVolterraField_iff a b x t).trans
    (and_congr (hc 0) (and_congr (hc 1) (hc 2))))

/-- The Lotka–Volterra vector field `lotkaVolterraField a b` is `C^n` smooth for every
`n : WithTop ℕ∞`. -/
theorem contDiff_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (lotkaVolterraField a b) := by
  rw [contDiff_euclidean]
  intro i
  have hproj : ∀ k : Fin 3, ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  simp only [lotkaVolterraField_apply]
  fun_prop

/-- Pointwise `C^n` smoothness of `lotkaVolterraField a b` at any state `x`. -/
theorem contDiffAt_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (lotkaVolterraField a b) x :=
  (contDiff_lotkaVolterraField a b).contDiffAt

/-- Global Fréchet differentiability of `lotkaVolterraField a b` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem differentiable_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    Differentiable ℝ (lotkaVolterraField a b) :=
  (contDiff_lotkaVolterraField (n := 1) a b).differentiable one_ne_zero

/-- Pointwise Fréchet differentiability of `lotkaVolterraField a b` at `x`. -/
theorem differentiableAt_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (lotkaVolterraField a b) x :=
  differentiable_lotkaVolterraField a b x

end VectorField

/-! ### 2. Exact Jacobian Matrix, Off-Diagonal Counterexample, and Second Partials -/

section JacobianAndPartials

private lemma hasFDerivAt_lotkaVolterraField_coord (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ lotkaVolterraField a b z i)
      ((b i - ∑ m : Fin 3, a i m * x m) • EuclideanSpace.proj (𝕜 := ℝ) i -
        x i • ∑ m : Fin 3, a i m • EuclideanSpace.proj (𝕜 := ℝ) m) x := by
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ∑ m : Fin 3, a i m * z m)
      (∑ m : Fin 3, a i m • EuclideanSpace.proj (𝕜 := ℝ) m) x :=
    HasFDerivAt.fun_sum fun m _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.const_mul (a i m)
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ b i - ∑ m : Fin 3, a i m * z m)
      ((0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) -
        ∑ m : Fin 3, a i m • EuclideanSpace.proj (𝕜 := ℝ) m) x :=
    (hasFDerivAt_const (b i) x).sub hsum
  have hprod := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).fun_mul hlin
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, zero_apply, sum_apply, EuclideanSpace.coe_proj,
    smul_eq_mul]
  ring

/-- Exact Fréchet derivative of `lotkaVolterraField a b` at `x : EuclideanSpace ℝ (Fin 3)`. -/
theorem hasFDerivAt_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lotkaVolterraField a b)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          (b i - ∑ m : Fin 3, a i m * x m) • EuclideanSpace.proj (𝕜 := ℝ) i -
            x i • ∑ m : Fin 3, a i m • EuclideanSpace.proj (𝕜 := ℝ) m)) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  exact (hasFDerivAt_lotkaVolterraField_coord a b x i).congr_fderiv (by ext v; rfl)

/-- Coordinate evaluation of `fderiv ℝ (lotkaVolterraField a b) x` on any tangent vector `v`. -/
theorem fderiv_lotkaVolterraField_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (lotkaVolterraField a b) x v i =
      v i * (b i - ∑ m : Fin 3, a i m * x m) - x i * ∑ m : Fin 3, a i m * v m := by
  rw [(hasFDerivAt_lotkaVolterraField a b x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
    sum_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  ring

/-- Entrywise formula for the coordinate Jacobian matrix
`FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x`. -/
theorem jacobianMatrix_lotkaVolterraField_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j =
      (if i = j then b i - ∑ m : Fin 3, a i m * x m else 0) - a i j * x i := by
  rw [FinslerGeometry.jacobianMatrix_apply, fderiv_lotkaVolterraField_apply]
  have hsum : ∑ m : Fin 3, a i m * EuclideanSpace.single j (1 : ℝ) m = a i j := by
    simp [EuclideanSpace.single]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, EuclideanSpace.single, PiLp.single_eq_same, one_mul]
    ring
  · have h0 : EuclideanSpace.single j (1 : ℝ) i = 0 := by simp [EuclideanSpace.single, hij]
    simp only [hij, ↓reduceIte, h0, zero_mul]
    ring

/-- Matrix equality for `FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x`. -/
theorem jacobianMatrix_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x =
      Matrix.of fun i j ↦
        (if i = j then b i - ∑ m : Fin 3, a i m * x m else 0) - a i j * x i := by
  ext i j
  rw [jacobianMatrix_lotkaVolterraField_apply, of_apply]

/-- First-order coordinate partial derivative of the `i`-th Lotka–Volterra component with respect
to the `j`-th coordinate. -/
theorem partialDeriv_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    FinslerGeometry.partialDeriv (fun z ↦ lotkaVolterraField a b z i) x j =
      (if i = j then b i - ∑ m : Fin 3, a i m * x m else 0) - a i j * x i := by
  rw [← FinslerGeometry.jacobianMatrix_eq_partialDeriv (differentiableAt_lotkaVolterraField a b x),
    jacobianMatrix_lotkaVolterraField_apply]

/-- General diagonal entry `(i, i)` of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_diag (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i i =
      b i - a i i * x i - ∑ m : Fin 3, a i m * x m := by
  rw [jacobianMatrix_lotkaVolterraField_apply]
  simp only [↓reduceIte]
  ring

/-- Explicit `(0, 0)` diagonal entry (`J₁₁`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_zero_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 0 =
      b 0 - 2 * a 0 0 * x 0 - a 0 1 * x 1 - a 0 2 * x 2 := by
  rw [jacobianMatrix_lotkaVolterraField_diag, Fin.sum_univ_three]
  ring

/-- Explicit `(1, 1)` diagonal entry (`J₂₂`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_one_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 1 1 =
      b 1 - a 1 0 * x 0 - 2 * a 1 1 * x 1 - a 1 2 * x 2 := by
  rw [jacobianMatrix_lotkaVolterraField_diag, Fin.sum_univ_three]
  ring

/-- Explicit `(2, 2)` diagonal entry (`J₃₃`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_two_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 2 2 =
      b 2 - a 2 0 * x 0 - a 2 1 * x 1 - 2 * a 2 2 * x 2 := by
  rw [jacobianMatrix_lotkaVolterraField_diag, Fin.sum_univ_three]
  ring

/-- Every off-diagonal entry `(i, j)` (`i ≠ j`) of the Lotka–Volterra Jacobian matrix equals
`-a i j * x i`. -/
theorem jacobianMatrix_lotkaVolterraField_of_ne (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j = -a i j * x i := by
  rw [jacobianMatrix_lotkaVolterraField_apply]
  simp only [hij, ↓reduceIte, zero_sub]
  ring

/-- Explicit `(0, 1)` off-diagonal entry (`J₁₂ = -a₁₂ x₁`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_zero_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 1 = -a 0 1 * x 0 :=
  jacobianMatrix_lotkaVolterraField_of_ne a b x (by decide)

/-- Explicit `(0, 2)` off-diagonal entry (`J₁₃ = -a₁₃ x₁`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_zero_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 2 = -a 0 2 * x 0 :=
  jacobianMatrix_lotkaVolterraField_of_ne a b x (by decide)

/-- Explicit `(1, 0)` off-diagonal entry (`J₂₁ = -a₂₁ x₂`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_one_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 1 0 = -a 1 0 * x 1 :=
  jacobianMatrix_lotkaVolterraField_of_ne a b x (by decide)

/-- Explicit `(1, 2)` off-diagonal entry (`J₂₃ = -a₂₃ x₂`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_one_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 1 2 = -a 1 2 * x 1 :=
  jacobianMatrix_lotkaVolterraField_of_ne a b x (by decide)

/-- Explicit `(2, 0)` off-diagonal entry (`J₃₁ = -a₃₁ x₃`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_two_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 2 0 = -a 2 0 * x 2 :=
  jacobianMatrix_lotkaVolterraField_of_ne a b x (by decide)

/-- Explicit `(2, 1)` off-diagonal entry (`J₃₂ = -a₃₂ x₃`) of the Lotka–Volterra Jacobian matrix. -/
theorem jacobianMatrix_lotkaVolterraField_two_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 2 1 = -a 2 1 * x 2 :=
  jacobianMatrix_lotkaVolterraField_of_ne a b x (by decide)

/-- Competitive monotonicity sign: for strictly positive interaction coefficients `a i j > 0` and
strictly positive population state `x i > 0`, every off-diagonal Jacobian entry `(i, j)` (`i ≠ j`)
is strictly negative. -/
theorem jacobianMatrix_lotkaVolterraField_offDiag_neg {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (ha : ∀ i j, 0 < a i j) (hx : ∀ i, 0 < x i)
    {i j : Fin 3} (hij : i ≠ j) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j < 0 := by
  rw [jacobianMatrix_lotkaVolterraField_of_ne a b x hij, neg_mul]
  exact neg_lt_zero.mpr (mul_pos (ha i j) (hx i))

/-- Universal off-diagonal sign refutation: for every strictly positive interaction matrix
`∀ i j, 0 < a i j`, any growth vector `b : Fin 3 → ℝ` (in particular any `b` with `∀ i, 0 < b i`),
and every strictly positive state `∀ i, 0 < x i`, every off-diagonal Jacobian entry `(i, j)`
(`i ≠ j`) is distinct from the unsigned quantity `a i j * x i`. -/
theorem jacobianMatrix_lotkaVolterraField_offDiag_ne {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (ha : ∀ i j, 0 < a i j) (hx : ∀ i, 0 < x i)
    {i j : Fin 3} (hij : i ≠ j) :
    FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j ≠ a i j * x i :=
  ((jacobianMatrix_lotkaVolterraField_offDiag_neg b ha hx hij).trans (mul_pos (ha i j) (hx i))).ne

/-- Exact second coordinate partial derivatives
`FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i j k`: constant in `x` and equal to
`-(if i = j then a i k else 0) - (if i = k then a i j else 0)`. -/
theorem partialDeriv2_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i j k =
      -(if i = j then a i k else 0) - (if i = k then a i j else 0) := by
  rw [← FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2
    (contDiffAt_lotkaVolterraField a b x) i j k]
  have hfun : (fun y ↦ FinslerGeometry.partialDeriv (fun z ↦ lotkaVolterraField a b z i) y j) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦
        (if i = j then b i - ∑ m : Fin 3, a i m * y m else 0) - a i j * y i :=
    funext fun y ↦ partialDeriv_lotkaVolterraField a b y i j
  rw [hfun, FinslerGeometry.partialDeriv_apply]
  have hsingle_i : EuclideanSpace.single k (1 : ℝ) i = if i = k then 1 else 0 := by
    simp [EuclideanSpace.single]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ m : Fin 3, a i m * y m)
        (∑ m : Fin 3, a i m • EuclideanSpace.proj (𝕜 := ℝ) m) x :=
      HasFDerivAt.fun_sum fun m _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.const_mul (a i m)
    have hd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (b i - ∑ m : Fin 3, a i m * y m) - a i i * y i)
        (((0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) -
          ∑ m : Fin 3, a i m • EuclideanSpace.proj (𝕜 := ℝ) m) -
          a i i • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      ((hasFDerivAt_const (b i) x).sub hsum_d).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (a i i))
    rw [hd.fderiv]
    simp only [sub_apply, zero_apply, sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    have hsum : ∑ m : Fin 3, a i m * EuclideanSpace.single k (1 : ℝ) m = a i k := by
      simp [EuclideanSpace.single]
    rw [hsum, hsingle_i]
    split_ifs <;> ring
  · simp only [hij, ↓reduceIte, zero_sub]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -(a i j * y i))
        (-(a i j • EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (a i j)).neg
    rw [hd.fderiv]
    simp only [neg_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, hsingle_i]
    split_ifs <;> ring

/-- Symmetry of the second partial derivatives `partialDeriv2 (lotkaVolterraField a b) x i j k`
in `(j, k)`. -/
theorem partialDeriv2_lotkaVolterraField_symm (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i j k =
      FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i k j := by
  rw [partialDeriv2_lotkaVolterraField, partialDeriv2_lotkaVolterraField]
  ring

/-- Pure diagonal second partial derivative `∂²X^i / (∂x^i)² = -2 * a i i`. -/
theorem partialDeriv2_lotkaVolterraField_self_self (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i i i = -2 * a i i := by
  rw [partialDeriv2_lotkaVolterraField]
  simp only [↓reduceIte]
  ring

/-- Mixed second partial derivative `∂²X^i / (∂x^i ∂x^k) = -a i k` for `i ≠ k`. -/
theorem partialDeriv2_lotkaVolterraField_self_left (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {i k : Fin 3} (hik : i ≠ k) :
    FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i i k = -a i k := by
  rw [partialDeriv2_lotkaVolterraField]
  simp only [↓reduceIte, hik, sub_zero]

/-- Mixed second partial derivative `∂²X^i / (∂x^j ∂x^i) = -a i j` for `i ≠ j`. -/
theorem partialDeriv2_lotkaVolterraField_self_right (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i j i = -a i j := by
  rw [partialDeriv2_lotkaVolterraField]
  simp only [hij, ↓reduceIte, neg_zero, zero_sub]

/-- Vanishing of `∂²X^i / (∂x^j ∂x^k)` whenever both `j ≠ i` and `k ≠ i`. -/
theorem partialDeriv2_lotkaVolterraField_of_ne (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i j k = 0 := by
  rw [partialDeriv2_lotkaVolterraField]
  simp only [hij, hik, ↓reduceIte, neg_zero, sub_zero]

end JacobianAndPartials

/-! ### 3. Equilibria, Positive-Octant Invariance, and Coexistence Benchmarks -/

section DynamicsAndWitnesses

/-- Extinction equilibrium: the origin `0 : EuclideanSpace ℝ (Fin 3)` is a rest point of
`lotkaVolterraField a b` for all parameters `a` and `b`. -/
@[simp, grind =]
theorem lotkaVolterraField_zero_pt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lotkaVolterraField a b 0 = 0 := by
  ext i
  simp [lotkaVolterraField_apply]

/-- Any equilibrium `x₀` with `lotkaVolterraField a b x₀ = 0` generates a constant stationary
solution of the Lotka–Volterra ODE on all of `ℝ`. -/
theorem hasDerivAt_const_of_lotkaVolterraField_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ}
    {b : Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : lotkaVolterraField a b x₀ = 0)
    (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ x₀) (lotkaVolterraField a b x₀) t := by
  rw [hx₀]
  exact hasDerivAt_const t x₀

/-- The `i`-th single-species axial carrying-capacity state
`(b i / a i i) • EuclideanSpace.single i 1` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def axialEquilibrium (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  (b i / a i i) • EuclideanSpace.single i 1

/-- Definitional formula for `Papers.arxiv_2510_09843.axialEquilibrium`. -/
theorem axialEquilibrium_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (i : Fin 3) :
    axialEquilibrium a b i = (b i / a i i) • EuclideanSpace.single i 1 := by rfl

@[simp, grind =]
theorem axialEquilibrium_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (i j : Fin 3) :
    axialEquilibrium a b i j = if j = i then b i / a i i else 0 := by
  simp [axialEquilibrium, EuclideanSpace.single]

/-- Single-species carrying-capacity axial equilibrium: whenever `0 < a i i`, the state
`(b i / a i i) • EuclideanSpace.single i 1` is an equilibrium of `lotkaVolterraField a b`. -/
theorem lotkaVolterraField_smul_single_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    {i : Fin 3} (haii : 0 < a i i) :
    lotkaVolterraField a b ((b i / a i i) • EuclideanSpace.single i 1) = 0 := by
  ext k
  rw [lotkaVolterraField_apply, PiLp.zero_apply]
  by_cases hki : k = i
  · subst hki
    have hsum :
        ∑ j : Fin 3, a k j * (((b k / a k k) • EuclideanSpace.single k (1 : ℝ)) j) = b k := by
      have hs :
          ∑ j : Fin 3, a k j * (((b k / a k k) • EuclideanSpace.single k (1 : ℝ)) j) =
            a k k * (b k / a k k) := by
        simp [EuclideanSpace.single]
      rw [hs, mul_div_cancel₀ _ haii.ne']
    rw [hsum, sub_self, mul_zero]
  · have hk0 : ((b i / a i i) • EuclideanSpace.single i (1 : ℝ)) k = 0 := by
      rw [PiLp.smul_apply, smul_eq_mul]
      have hsingle0 : EuclideanSpace.single i (1 : ℝ) k = 0 := by
        simp [EuclideanSpace.single, hki]
      rw [hsingle0, mul_zero]
    rw [hk0, zero_mul]

/-- `Papers.arxiv_2510_09843.axialEquilibrium a b i` is an equilibrium whenever `0 < a i i`. -/
theorem lotkaVolterraField_axialEquilibrium {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    {i : Fin 3} (haii : 0 < a i i) :
    lotkaVolterraField a b (axialEquilibrium a b i) = 0 :=
  lotkaVolterraField_smul_single_eq_zero b haii

/-- When `0 < a i i` and `0 ≤ b i`, `axialEquilibrium a b i` lies in `ODE.nonnegOrthant (Fin 3)`. -/
theorem axialEquilibrium_mem_nonnegOrthant {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {i : Fin 3} (haii : 0 < a i i) (hbi : 0 ≤ b i) :
    axialEquilibrium a b i ∈ ODE.nonnegOrthant (Fin 3) := by
  rw [ODE.mem_nonnegOrthant_iff]
  intro j
  rw [axialEquilibrium_apply]
  split_ifs
  · exact div_nonneg hbi haii.le
  · exact le_rfl

/-- The open positive octant `{x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 < x i}` representing strictly
positive populations of all three competing species. -/
def posOctant : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, 0 < x i}

/-- Definitional formula for `Papers.arxiv_2510_09843.posOctant`. -/
theorem posOctant_def :
    posOctant = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 < x i} := by rfl

@[simp, grind =]
theorem mem_posOctant_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ posOctant ↔ ∀ i : Fin 3, 0 < x i := Iff.rfl

/-- The positive octant `Papers.arxiv_2510_09843.posOctant` is an open subset of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_posOctant : IsOpen posOctant := by
  have heq : posOctant = ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹' Ioi 0 := by
    ext x
    simp [mem_posOctant_iff]
  exact heq ▸ isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Every point of `Papers.arxiv_2510_09843.posOctant` lies in `ODE.nonnegOrthant (Fin 3)`. -/
theorem posOctant_subset_nonnegOrthant : posOctant ⊆ ODE.nonnegOrthant (Fin 3) := by
  intro x hx
  rw [ODE.mem_nonnegOrthant_iff]
  exact fun i ↦ (hx i).le

/-- Continuity of `x` on `[t₀, t₁]` guarantees interval integrability of each per-capita growth
rate `s ↦ b i - ∑ j : Fin 3, a i j * x s j` on `t₀..t` for every `t ∈ [t₀, t₁]`. -/
theorem intervalIntegrable_perCapitaGrowth (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ} (hx : ContinuousOn x (Icc t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (i : Fin 3) :
    IntervalIntegrable (fun s ↦ b i - ∑ j : Fin 3, a i j * x s j) volume t₀ t := by
  have hcoord : ∀ j : Fin 3, ContinuousOn (fun s ↦ x s j) (Icc t₀ t₁) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hx
  have hg : ContinuousOn (fun s ↦ b i - ∑ j : Fin 3, a i j * x s j) (Icc t₀ t₁) := by
    fun_prop
  exact (hg.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable

/-- Exponential integrating-factor formula along trajectories of `lotkaVolterraField a b` on
`[t₀, t₁]`: every coordinate satisfies
`x t i = x t₀ i * Real.exp (∫ s in t₀..t, (b i - ∑ j : Fin 3, a i j * x s j))`. -/
theorem coord_eq_mul_exp_integral_of_hasDerivWithinAt (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (lotkaVolterraField a b (x t)) (Icc t₀ t₁) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (i : Fin 3) :
    x t i = x t₀ i * Real.exp (∫ s in t₀..t, (b i - ∑ j : Fin 3, a i j * x s j)) := by
  have hx_cont : ContinuousOn x (Icc t₀ t₁) := fun u hu ↦ (hx u hu).continuousWithinAt
  have hcoord : ∀ j : Fin 3, ContinuousOn (fun s ↦ x s j) (Icc t₀ t₁) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hx_cont
  let g : ℝ → ℝ := fun s ↦ b i - ∑ j : Fin 3, a i j * x s j
  have hg : ContinuousOn g (Icc t₀ t₁) := by
    change ContinuousOn (fun s ↦ b i - ∑ j : Fin 3, a i j * x s j) (Icc t₀ t₁)
    fun_prop
  have hP : ∀ u ∈ Icc t₀ t₁, HasDerivWithinAt (fun s ↦ x s i) (g u • x u i) (Icc t₀ t₁) u := by
    intro u hu
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt u (hx u hu)
    refine hproj.congr_deriv ?_
    simp only [EuclideanSpace.coe_proj, lotkaVolterraField_apply, smul_eq_mul, g]
    ring
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg hP
    ⟨le_rfl, ht.1.trans ht.2⟩ ht
  simpa only [smul_eq_mul, mul_comm] using hexp

/-- **Forward invariance of the open positive octant** along trajectories solving
`HasDerivWithinAt x (lotkaVolterraField a b (x t)) (Icc t₀ t₁) t` on `[t₀, t₁]`. -/
theorem mem_posOctant_of_hasDerivWithinAt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (lotkaVolterraField a b (x t)) (Icc t₀ t₁) t)
    (hx₀ : x t₀ ∈ posOctant) :
    ∀ t ∈ Icc t₀ t₁, x t ∈ posOctant := by
  intro t ht i
  rw [coord_eq_mul_exp_integral_of_hasDerivWithinAt a b hx ht i]
  exact mul_pos (hx₀ i) (Real.exp_pos _)

/-- **Forward invariance of the open positive octant** along differentiable trajectories solving
`HasDerivAt x (lotkaVolterraField a b (x t)) t` on `[t₀, t₁]`. -/
theorem mem_posOctant_of_hasDerivAt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivAt x (lotkaVolterraField a b (x t)) t)
    (hx₀ : ∀ i : Fin 3, 0 < x t₀ i) :
    ∀ t ∈ Icc t₀ t₁, ∀ i : Fin 3, 0 < x t i :=
  mem_posOctant_of_hasDerivWithinAt a b (fun t ht ↦ (hx t ht).hasDerivWithinAt) hx₀

/-- **Forward invariance of the closed nonnegative orthant** `ODE.nonnegOrthant (Fin 3)` along
trajectories solving `HasDerivWithinAt x (lotkaVolterraField a b (x t)) (Icc t₀ t₁) t`. -/
theorem mem_nonnegOrthant_of_hasDerivWithinAt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (lotkaVolterraField a b (x t)) (Icc t₀ t₁) t)
    (hx₀ : x t₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∀ t ∈ Icc t₀ t₁, x t ∈ ODE.nonnegOrthant (Fin 3) := by
  rw [ODE.mem_nonnegOrthant_iff] at hx₀
  intro t ht
  rw [ODE.mem_nonnegOrthant_iff]
  intro i
  rw [coord_eq_mul_exp_integral_of_hasDerivWithinAt a b hx ht i]
  exact mul_nonneg (hx₀ i) (Real.exp_nonneg _)

/-- Boundary face invariance: if species `i` is initially absent (`x t₀ i = 0`), it remains absent
for all `t ∈ [t₀, t₁]`. -/
theorem coord_eq_zero_of_hasDerivWithinAt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (lotkaVolterraField a b (x t)) (Icc t₀ t₁) t)
    {i : Fin 3} (hx₀ : x t₀ i = 0) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    x t i = 0 := by
  rw [coord_eq_mul_exp_integral_of_hasDerivWithinAt a b hx ht i, hx₀, zero_mul]

/-- Interior coexistence equilibrium state `(1, 1, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
def coexistencePt : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ ↦ 1

/-- Definitional formula for `Papers.arxiv_2510_09843.coexistencePt`. -/
theorem coexistencePt_def : coexistencePt = WithLp.toLp 2 fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem coexistencePt_apply (i : Fin 3) : coexistencePt i = 1 := by rfl

/-- Every coordinate of `Papers.arxiv_2510_09843.coexistencePt` is strictly positive. -/
theorem coexistencePt_pos (i : Fin 3) : 0 < coexistencePt i := by
  rw [coexistencePt_apply]
  exact zero_lt_one

/-- `Papers.arxiv_2510_09843.coexistencePt` lies in the open positive octant
`Papers.arxiv_2510_09843.posOctant`. -/
theorem coexistencePt_mem_posOctant : coexistencePt ∈ posOctant :=
  coexistencePt_pos

/-- Symmetric strictly positive competition matrix with intraspecific diagonal `2` and
interspecific off-diagonal `1`. -/
def symmMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional formula for `Papers.arxiv_2510_09843.symmMatrix`. -/
theorem symmMatrix_def : symmMatrix = Matrix.of fun i j ↦ if i = j then 2 else 1 := by rfl

@[simp, grind =]
theorem symmMatrix_apply (i j : Fin 3) : symmMatrix i j = if i = j then 2 else 1 := by rfl

/-- Symmetric intrinsic growth vector `(4, 4, 4)` paired with
`Papers.arxiv_2510_09843.symmMatrix`. -/
def symmGrowth : Fin 3 → ℝ := fun _ ↦ 4

/-- Definitional formula for `Papers.arxiv_2510_09843.symmGrowth`. -/
theorem symmGrowth_def : symmGrowth = fun _ ↦ 4 := by rfl

@[simp, grind =]
theorem symmGrowth_apply (i : Fin 3) : symmGrowth i = 4 := by rfl

/-- Every entry of `Papers.arxiv_2510_09843.symmMatrix` is strictly positive. -/
theorem symmMatrix_pos (i j : Fin 3) : 0 < symmMatrix i j := by
  rw [symmMatrix_apply]
  split_ifs <;> norm_num

/-- Every entry of `Papers.arxiv_2510_09843.symmGrowth` is strictly positive. -/
theorem symmGrowth_pos (i : Fin 3) : 0 < symmGrowth i := by
  rw [symmGrowth_apply]
  norm_num

/-- `Papers.arxiv_2510_09843.symmMatrix` is a symmetric `3 × 3` matrix. -/
theorem symmMatrix_isSymm : symmMatrix.IsSymm := by
  ext i j
  simp only [transpose_apply, symmMatrix_apply, eq_comm]

/-- `Papers.arxiv_2510_09843.coexistencePt` is a strictly positive coexistence equilibrium of
the symmetric benchmark `(symmMatrix, symmGrowth)`. -/
@[simp, grind =]
theorem lotkaVolterraField_symmMatrix_coexistencePt :
    lotkaVolterraField symmMatrix symmGrowth coexistencePt = 0 := by
  ext i
  rw [lotkaVolterraField_apply, PiLp.zero_apply, Fin.sum_univ_three]
  revert i
  rw [forall_fin_three]
  norm_num [symmMatrix_apply, symmGrowth_apply, coexistencePt_apply]

/-- Asymmetric cyclic-competition matrix `[[3, 1, 2], [2, 3, 1], [1, 2, 3]]` modeling three-species
cyclic interspecific competition with intraspecific self-regulation `3`. -/
def asymmMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 2
    | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 3 | ⟨1, _⟩, ⟨2, _⟩ => 1
    | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 3

/-- Definitional formula for `Papers.arxiv_2510_09843.asymmMatrix`. -/
theorem asymmMatrix_def :
    asymmMatrix = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 2
      | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 3 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 3 := by rfl

@[simp, grind =] theorem asymmMatrix_zero_zero : asymmMatrix 0 0 = 3 := by rfl
@[simp, grind =] theorem asymmMatrix_zero_one : asymmMatrix 0 1 = 1 := by rfl
@[simp, grind =] theorem asymmMatrix_zero_two : asymmMatrix 0 2 = 2 := by rfl
@[simp, grind =] theorem asymmMatrix_one_zero : asymmMatrix 1 0 = 2 := by rfl
@[simp, grind =] theorem asymmMatrix_one_one : asymmMatrix 1 1 = 3 := by rfl
@[simp, grind =] theorem asymmMatrix_one_two : asymmMatrix 1 2 = 1 := by rfl
@[simp, grind =] theorem asymmMatrix_two_zero : asymmMatrix 2 0 = 1 := by rfl
@[simp, grind =] theorem asymmMatrix_two_one : asymmMatrix 2 1 = 2 := by rfl
@[simp, grind =] theorem asymmMatrix_two_two : asymmMatrix 2 2 = 3 := by rfl

/-- Intrinsic growth vector `(6, 6, 6)` paired with `Papers.arxiv_2510_09843.asymmMatrix`. -/
def asymmGrowth : Fin 3 → ℝ := fun _ ↦ 6

/-- Definitional formula for `Papers.arxiv_2510_09843.asymmGrowth`. -/
theorem asymmGrowth_def : asymmGrowth = fun _ ↦ 6 := by rfl

@[simp, grind =]
theorem asymmGrowth_apply (i : Fin 3) : asymmGrowth i = 6 := by rfl

/-- Every entry of `Papers.arxiv_2510_09843.asymmMatrix` is strictly positive. -/
theorem asymmMatrix_pos (i j : Fin 3) : 0 < asymmMatrix i j := by
  revert i j
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three] <;> norm_num

/-- Every entry of `Papers.arxiv_2510_09843.asymmGrowth` is strictly positive. -/
theorem asymmGrowth_pos (i : Fin 3) : 0 < asymmGrowth i := by
  rw [asymmGrowth_apply]
  norm_num

/-- `Papers.arxiv_2510_09843.asymmMatrix` is genuinely non-symmetric
(`asymmMatrix 0 1 = 1 ≠ 2 = asymmMatrix 1 0`). -/
theorem asymmMatrix_not_isSymm : ¬ asymmMatrix.IsSymm := by
  intro h
  have h01 : asymmMatrixᵀ 0 1 = asymmMatrix 0 1 := congrFun (congrFun h 0) 1
  rw [transpose_apply, asymmMatrix_one_zero, asymmMatrix_zero_one] at h01
  norm_num at h01

/-- Cyclic off-diagonal product non-degeneracy (`1 ≠ 8`) for
`Papers.arxiv_2510_09843.asymmMatrix`, ensuring that the three linear forms `a₁₂ x₁ - a₂₁ x₂`,
`a₁₃ x₁ - a₃₁ x₃`, `a₂₃ x₂ - a₃₂ x₃` have nonzero determinant. -/
theorem asymmMatrix_cyclic_prod_ne :
    asymmMatrix 0 1 * asymmMatrix 1 2 * asymmMatrix 2 0 ≠
      asymmMatrix 1 0 * asymmMatrix 2 1 * asymmMatrix 0 2 := by
  norm_num

/-- `Papers.arxiv_2510_09843.coexistencePt` is a strictly positive coexistence equilibrium of
the asymmetric cyclic-competition benchmark `(asymmMatrix, asymmGrowth)`. -/
@[simp, grind =]
theorem lotkaVolterraField_asymmMatrix_coexistencePt :
    lotkaVolterraField asymmMatrix asymmGrowth coexistencePt = 0 := by
  ext i
  rw [lotkaVolterraField_apply, PiLp.zero_apply, Fin.sum_univ_three]
  revert i
  rw [forall_fin_three]
  norm_num

/-- Concrete intended-domain counterexample witnessing that there exist strictly positive
Lotka–Volterra parameters `a`, `b` (`∀ i j, 0 < a i j`, `∀ i, 0 < b i`) and a strictly positive
coexistence equilibrium `x` (`∀ i, 0 < x i`, `lotkaVolterraField a b x = 0`) at which every
off-diagonal entry `(i, j)` (`i ≠ j`) of `FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x`
differs from `a i j * x i`. -/
theorem exists_pos_lotkaVolterra_jacobianMatrix_offDiag_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧ (∀ i, 0 < x i) ∧
      lotkaVolterraField a b x = 0 ∧
      ∀ i j : Fin 3, i ≠ j →
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j ≠ a i j * x i :=
  ⟨asymmMatrix, asymmGrowth, coexistencePt, asymmMatrix_pos, asymmGrowth_pos, coexistencePt_pos,
    lotkaVolterraField_asymmMatrix_coexistencePt,
    fun _ _ hij ↦ jacobianMatrix_lotkaVolterraField_offDiag_ne asymmGrowth asymmMatrix_pos
      coexistencePt_pos hij⟩

end DynamicsAndWitnesses

end Papers.arxiv_2510_09843
