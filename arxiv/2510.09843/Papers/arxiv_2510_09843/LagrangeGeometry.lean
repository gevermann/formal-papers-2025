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

public import PaperLib.Geometry.Finsler.LagrangeHamilton.Lagrange
public import Papers.arxiv_2510_09843.LotkaVolterra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lagrange Geometry and Canonical Cartan Connection of the Lotka–Volterra System

This module formalizes the least-squares variational formulation and canonical Lagrange geometry
(semispray, canonical nonlinear connection, and vanishing adapted components of the canonical
Cartan linear connection) produced by the three-species competitive Lotka–Volterra dynamical system
from Section 2 of Boldeanu and Neagu (`arXiv:2510.09843v1`). The companion module
`Papers.arxiv_2510_09843.YangMillsQuadrics` formalizes the canonical Cartan `d`-torsions,
Lagrangian Yang–Mills electromagnetic-like energy, and constant-level energy quadric surfaces.

Given an interaction matrix `a : Matrix (Fin 3) (Fin 3) ℝ` and intrinsic growth vector
`b : Fin 3 → ℝ`, we associate to `Papers.arxiv_2510_09843.lotkaVolterraField a b` its
least-squares Lagrangian `Papers.arxiv_2510_09843.lvLagrangian a b` on
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`, prove its three-species sum-of-squares
decomposition and global action-minimization principle on `[t₀, t₁]`, compute the canonical
semispray `Papers.arxiv_2510_09843.lvSemispray a b` and its equivalence with the Euler–Lagrange
equations, derive the skew-symmetric canonical nonlinear connection
`Papers.arxiv_2510_09843.lvNonlinearConnMatrix a b`, and prove that all adapted horizontal and
vertical components of the canonical Cartan linear connection
(`Papers.arxiv_2510_09843.lvCartanHorizConn` and `Papers.arxiv_2510_09843.lvCartanVertConn`)
vanish identically.

## Main declarations

- **Least-squares Lagrangian, global action minimum, and semispray**:
  - `Papers.arxiv_2510_09843.lvLagrangian`,
    `Papers.arxiv_2510_09843.lvLagrangian_eq_sum_sq`,
    `Papers.arxiv_2510_09843.lvLagrangian_eq_sum_three`,
    `Papers.arxiv_2510_09843.lvLagrangian_nonneg`,
    `Papers.arxiv_2510_09843.lvLagrangian_eq_zero_iff`.
  - `Papers.arxiv_2510_09843.lagrangianAction_lvLagrangian_nonneg`,
    `Papers.arxiv_2510_09843.lagrangianAction_lvLagrangian_eq_zero_iff`,
    `Papers.arxiv_2510_09843.isGlobalMin_lagrangianAction_lvLagrangian_iff`.
  - `Papers.arxiv_2510_09843.lvSemispray`, `Papers.arxiv_2510_09843.lvSemispray_apply`,
    `Papers.arxiv_2510_09843.lvSemispray_eq_quarter`,
    `Papers.arxiv_2510_09843.eulerLagrange_coord_iff_lvSemispray`,
    `Papers.arxiv_2510_09843.isActionStationary_lvLagrangian_iff_lvSemispray`,
    `Papers.arxiv_2510_09843.lvSemispray_ode_of_hasDerivAt`,
    `Papers.arxiv_2510_09843.isActionStationary_lvLagrangian_of_hasDerivAt`.
  - `Papers.arxiv_2510_09843.asymmLogisticCurve`,
    `Papers.arxiv_2510_09843.exists_pos_lvSemispray_half_expr_counterexample`.
- **Canonical nonlinear connection**:
  - `Papers.arxiv_2510_09843.lvNonlinearConn`,
    `Papers.arxiv_2510_09843.lvNonlinearConnMatrix`,
    `Papers.arxiv_2510_09843.lvNonlinearConn_eq_lvNonlinearConnMatrix`,
    `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_eq_neg_half_sub_transpose`,
    `Papers.arxiv_2510_09843.transpose_lvNonlinearConnMatrix`,
    `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_entries`, and entry formulas for all
    off-diagonal and diagonal components.
  - `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_ne_paper_sign`,
    `Papers.arxiv_2510_09843.exists_pos_lvNonlinearConnMatrix_sign_counterexample`.
- **Canonical Cartan linear connection**:
  - `Papers.arxiv_2510_09843.lvCartanHorizConn`,
    `Papers.arxiv_2510_09843.lvCartanVertConn`,
    `Papers.arxiv_2510_09843.lvCartanHorizConn_eq_zero`,
    `Papers.arxiv_2510_09843.lvCartanVertConn_eq_zero`,
    `Papers.arxiv_2510_09843.lvCartanConn_eq_zero`.

## Source correspondence

- Source paper: Ana-Maria Boldeanu and Mircea Neagu, *"Lagrange-Hamilton geometry applied to a
  Lotka-Volterra dynamical system"*, `arXiv:2510.09843v1`
  (`Lotka-Volterra_dynamical_system.tex`).
- Section 2, `\label{LSL}` and global action minimum (lines 122–136):
  `Papers.arxiv_2510_09843.lvLagrangian`,
  `Papers.arxiv_2510_09843.lvLagrangian_eq_sum_three`,
  `Papers.arxiv_2510_09843.lagrangianAction_lvLagrangian_eq_zero_iff`,
  `Papers.arxiv_2510_09843.isGlobalMin_lagrangianAction_lvLagrangian_iff`.
- Section 2, `\label{E-L}` and semispray $G^k$ (lines 137–156):
  `Papers.arxiv_2510_09843.lvSemispray`, `Papers.arxiv_2510_09843.lvSemispray_apply`,
  `Papers.arxiv_2510_09843.lvSemispray_eq_quarter`,
  `Papers.arxiv_2510_09843.eulerLagrange_coord_iff_lvSemispray`,
  `Papers.arxiv_2510_09843.lvSemispray_ode_of_hasDerivAt`,
  `Papers.arxiv_2510_09843.isActionStationary_lvLagrangian_of_hasDerivAt`.
- Section 2, Proposition 2 (canonical nonlinear connection $N$, lines 185–218):
  `Papers.arxiv_2510_09843.lvNonlinearConn`,
  `Papers.arxiv_2510_09843.lvNonlinearConnMatrix`,
  `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_eq_neg_half_sub_transpose`,
  `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_entries`.
- Section 2, vanishing adapted components of the canonical Cartan linear connection on $TM$
  (lines 220–222): `Papers.arxiv_2510_09843.lvCartanHorizConn`,
  `Papers.arxiv_2510_09843.lvCartanVertConn`,
  `Papers.arxiv_2510_09843.lvCartanHorizConn_eq_zero`,
  `Papers.arxiv_2510_09843.lvCartanVertConn_eq_zero`,
  `Papers.arxiv_2510_09843.lvCartanConn_eq_zero`.
- Canonical Cartan `d`-torsions (Proposition 3, lines 222–267), Lagrangian Yang–Mills
  electromagnetic-like energy (Proposition 4, lines 269–279), and constant-level energy quadric
  surfaces $\Sigma_\rho$ (Section 4, lines 417–434) are formalized in
  `Papers.arxiv_2510_09843.YangMillsQuadrics`.

## Formalization Notes

- **Section 2, semispray intermediate prefactor (`arXiv:2510.09843v1`, line 150)**:
  For $L(x, y) = \sum_i (y^i - X^i(x))^2$, the fundamental metric tensor is $g_{ij} = \delta_{ij}$,
  $\partial^2 L / (\partial x^j \partial y^k) = -2\,\partial X^k / \partial x^j$, and
  $\partial L / \partial x^k = -2 \sum_j (\partial X^j / \partial x^k)(y^j - X^j(x))$, so the
  Euler–Lagrange equation $\ddot{x}^k + 2 G^k(x, \dot{x}) = 0$ requires the prefactor $1/4$ in
  $G^k = \frac{1}{4}(\frac{\partial^2 L}{\partial x^j \partial y^k} y^j
  - \frac{\partial L}{\partial x^k})$
  (`Papers.arxiv_2510_09843.lvSemispray_eq_quarter`), which evaluates to the right-hand side
  displayed on lines 151–153 (`Papers.arxiv_2510_09843.lvSemispray_apply`). Line 150 prints the
  intermediate prefactor $1/2$ instead of $1/4$, doubling $G^k$ so non-equilibrium Lotka–Volterra
  trajectories in the positive octant do not satisfy $\ddot{x}^k + 2 G_{\mathrm{half}}^k = 0$
  (`Papers.arxiv_2510_09843.exists_pos_lvSemispray_half_expr_counterexample`).
- **Section 2, Proposition 2 upper-triangular signs (`arXiv:2510.09843v1`, lines 212–216)**:
  Substituting the exact off-diagonal Jacobian entries $J_{ij} = -a_{ij} x_i$ ($i \neq j$) into
  $N = -\frac{1}{2}(J - J^t)$ yields $N^1_2 = +\frac{1}{2}(a_{12} x_1 - a_{21} x_2)$,
  $N^1_3 = +\frac{1}{2}(a_{13} x_1 - a_{31} x_3)$, and
  $N^2_3 = +\frac{1}{2}(a_{23} x_2 - a_{32} x_3)$
  (`Papers.arxiv_2510_09843.lvNonlinearConnMatrix_entries`), opposite in sign to lines 212–216,
  which propagated the unsigned off-diagonal entries of $J$ from lines 168–174
  (`Papers.arxiv_2510_09843.lvNonlinearConnMatrix_ne_paper_sign` and
  `Papers.arxiv_2510_09843.exists_pos_lvNonlinearConnMatrix_sign_counterexample`). See
  `Papers.arxiv_2510_09843.YangMillsQuadrics` and `README.md#formalization-notes` for
  Proposition 3's `d`-torsion indexing and sign erratum.
-/

public section

namespace Papers.arxiv_2510_09843

open Matrix MeasureTheory Set PaperLib
open scoped ContDiff Topology

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ match i with
    | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁ | ⟨2, _⟩ => h₂⟩

/-! ### 1. Least-Squares Lagrangian, Global Action Minimum, and Canonical Semispray -/

section LeastSquaresAndSemispray

/-- Least-squares Lagrangian `L(x, y) = ‖y - X(x)‖²` on the tangent space
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)` associated to the three-species
Lotka–Volterra vector field `lotkaVolterraField a b`. -/
noncomputable def lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvLagrangian`. -/
theorem lvLagrangian_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvLagrangian a b = LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) := by
  rfl

@[simp, grind =]
theorem lvLagrangian_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    lvLagrangian a b p = ‖p.2 - lotkaVolterraField a b p.1‖ ^ 2 := by
  rw [lvLagrangian_def, LagrangeHamilton.leastSquaresLagrangian_apply]

/-- Indexed sum-of-squares expansion `∑ i : Fin 3, (y i - lotkaVolterraField a b x i) ^ 2` of
`Papers.arxiv_2510_09843.lvLagrangian`. -/
theorem lvLagrangian_eq_sum_sq (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    lvLagrangian a b (x, y) = ∑ i : Fin 3, (y i - lotkaVolterraField a b x i) ^ 2 := by
  rw [lvLagrangian_def, LagrangeHamilton.leastSquaresLagrangian_eq_sum_sq]

/-- Explicit three-species sum-of-squares formula for
`Papers.arxiv_2510_09843.lvLagrangian a b (x, y)`. -/
theorem lvLagrangian_eq_sum_three (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    lvLagrangian a b (x, y) =
      (y 0 - lotkaVolterraField a b x 0) ^ 2 +
      (y 1 - lotkaVolterraField a b x 1) ^ 2 +
      (y 2 - lotkaVolterraField a b x 2) ^ 2 := by
  rw [lvLagrangian_eq_sum_sq, Fin.sum_univ_three]

/-- Global `C^m` smoothness of `Papers.arxiv_2510_09843.lvLagrangian a b` for every
`m : WithTop ℕ∞`. -/
theorem contDiff_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {m : WithTop ℕ∞} : ContDiff ℝ m (lvLagrangian a b) := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.contDiff_leastSquaresLagrangian (contDiff_lotkaVolterraField a b)

/-- Nonnegativity of `Papers.arxiv_2510_09843.lvLagrangian a b` everywhere on the tangent
space. -/
theorem lvLagrangian_nonneg (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lvLagrangian a b p := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.leastSquaresLagrangian_nonneg (lotkaVolterraField a b) p

/-- `Papers.arxiv_2510_09843.lvLagrangian a b (x, y)` vanishes iff
`y = lotkaVolterraField a b x`. -/
@[grind =]
theorem lvLagrangian_eq_zero_iff (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    lvLagrangian a b (x, y) = 0 ↔ y = lotkaVolterraField a b x := by
  rw [lvLagrangian_def, LagrangeHamilton.leastSquaresLagrangian_eq_zero_iff]

/-- Velocity partial derivative `∂L / ∂y^k = 2 * (y k - lotkaVolterraField a b x k)` of
`Papers.arxiv_2510_09843.lvLagrangian`. -/
theorem velPartial_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    LagrangeHamilton.velPartial (lvLagrangian a b) x y k =
      2 * (y k - lotkaVolterraField a b x k) := by
  rw [lvLagrangian_def, LagrangeHamilton.velPartial_leastSquaresLagrangian]

/-- The fundamental Lagrangian metric tensor of `Papers.arxiv_2510_09843.lvLagrangian a b` is
the `3 × 3` identity matrix everywhere. -/
theorem lagrangianMetricMatrix_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x y = 1 := by
  rw [lvLagrangian_def, LagrangeHamilton.lagrangianMetricMatrix_leastSquaresLagrangian]

/-- Position partial derivative of `Papers.arxiv_2510_09843.lvLagrangian a b` in terms of the
Lotka–Volterra Jacobian matrix. -/
theorem posPartial_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    LagrangeHamilton.posPartial (lvLagrangian a b) x y k =
      -2 * ∑ j : Fin 3,
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j k *
          (y j - lotkaVolterraField a b x j) := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.posPartial_leastSquaresLagrangian
    (differentiableAt_lotkaVolterraField a b x) y k

/-- Mixed partial derivative `∂²L / (∂x^j ∂y^k) = -2 * (∂X^k / ∂x^j)` of
`Papers.arxiv_2510_09843.lvLagrangian a b`. -/
theorem mixedPartial_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) :
    LagrangeHamilton.mixedPartial (lvLagrangian a b) x y j k =
      -2 * FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k j := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.mixedPartial_leastSquaresLagrangian
    (differentiableAt_lotkaVolterraField a b x) y j k

/-- Nonnegativity of the least-squares action functional on `[t₀, t₁]` whenever `t₀ ≤ t₁`. -/
theorem lagrangianAction_lvLagrangian_nonneg (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 3)) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    0 ≤ TauCeti.lagrangianAction (fun _ ↦ lvLagrangian a b) q t₀ t₁ := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.lagrangianAction_leastSquaresLagrangian_nonneg
    (lotkaVolterraField a b) q ht

/-- For `t₀ < t₁` and a curve `q` that is `C¹` on `[t₀, t₁]`, the least-squares action of
`Papers.arxiv_2510_09843.lvLagrangian a b` vanishes if and only if `q` solves the Lotka–Volterra
dynamical system `deriv q t = lotkaVolterraField a b (q t)` at every `t ∈ [t₀, t₁]`. -/
theorem lagrangianAction_lvLagrangian_eq_zero_iff (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hq : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 1 q t) :
    TauCeti.lagrangianAction (fun _ ↦ lvLagrangian a b) q t₀ t₁ = 0 ↔
      ∀ t ∈ Icc t₀ t₁, deriv q t = lotkaVolterraField a b (q t) := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.lagrangianAction_leastSquaresLagrangian_eq_zero_iff ht
    (contDiff_lotkaVolterraField (n := 1) a b).continuous hq

/-- Global action-minimization characterization for `C²` curves on `[t₀, t₁]` (`t₀ < t₁`): a curve
`q` that is `C²` on `[t₀, t₁]` minimizes `TauCeti.lagrangianAction (fun _ ↦ lvLagrangian a b)` over
all `C²` curves on `[t₀, t₁]` if and only if `q` solves `deriv q t = lotkaVolterraField a b (q t)`
throughout `[t₀, t₁]`. -/
theorem isGlobalMin_lagrangianAction_lvLagrangian_iff (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hq : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 q t) :
    (∀ r : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 2 r →
        TauCeti.lagrangianAction (fun _ ↦ lvLagrangian a b) q t₀ t₁ ≤
          TauCeti.lagrangianAction (fun _ ↦ lvLagrangian a b) r t₀ t₁) ↔
      ∀ t ∈ Icc t₀ t₁, deriv q t = lotkaVolterraField a b (q t) := by
  have hq1 : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 1 q t :=
    fun t ht_mem ↦ (hq t ht_mem).of_le one_le_two
  rw [← lagrangianAction_lvLagrangian_eq_zero_iff a b ht hq1]
  constructor
  · intro hmin
    have hzero_act :
        TauCeti.lagrangianAction (fun _ ↦ lvLagrangian a b) (fun _ ↦ 0) t₀ t₁ = 0 := by
      rw [lagrangianAction_lvLagrangian_eq_zero_iff a b ht (fun _ _ ↦ contDiffAt_const)]
      intro t _
      rw [deriv_const, lotkaVolterraField_zero_pt]
    have hle := hmin (fun _ ↦ 0) contDiff_const
    rw [hzero_act] at hle
    exact le_antisymm hle (lagrangianAction_lvLagrangian_nonneg a b q ht.le)
  · intro h0 r _
    rw [h0]
    exact lagrangianAction_lvLagrangian_nonneg a b r ht.le

/-- Canonical semispray `G(x, y)` on `EuclideanSpace ℝ (Fin 3)` generated by the Lotka–Volterra
least-squares Lagrangian `Papers.arxiv_2510_09843.lvLagrangian a b`. -/
noncomputable def lvSemispray (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  LagrangeHamilton.lagrangianSemispray (lvLagrangian a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvSemispray`. -/
theorem lvSemispray_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvSemispray a b = LagrangeHamilton.lagrangianSemispray (lvLagrangian a b) := by
  rfl

/-- Closed-form Jacobian formula for the `k`-th component of
`Papers.arxiv_2510_09843.lvSemispray a b x y`. -/
@[simp, grind =]
theorem lvSemispray_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvSemispray a b x y k =
      -(1 / 2 : ℝ) *
        (∑ j : Fin 3,
            (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k j -
              FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j k) * y j +
          ∑ j : Fin 3,
            FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j k *
              lotkaVolterraField a b x j) := by
  rw [lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.lagrangianSemispray_leastSquaresLagrangian
    (differentiableAt_lotkaVolterraField a b x) y k

/-- Exact Lagrangian partial-derivative representation of
`Papers.arxiv_2510_09843.lvSemispray a b x y k` with the canonical Euclidean metric prefactor
`1 / 4`. -/
theorem lvSemispray_eq_quarter (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvSemispray a b x y k =
      (1 / 4 : ℝ) *
        (∑ j : Fin 3, LagrangeHamilton.mixedPartial (lvLagrangian a b) x y j k * y j -
          LagrangeHamilton.posPartial (lvLagrangian a b) x y k) := by
  rw [lvSemispray_def, LagrangeHamilton.lagrangianSemispray_apply]

/-- Along any curve `q` that is `C²` at `t`, the `k`-th Euler–Lagrange residual of
`Papers.arxiv_2510_09843.lvLagrangian a b` equals `-2` times
`q''^k(t) + 2 G^k(q(t), q'(t))`. -/
theorem eulerLagrange_lvLagrangian_eq_lvSemispray (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (k : Fin 3) :
    LagrangeHamilton.posPartial (lvLagrangian a b) (q t) (deriv q t) k -
        deriv (fun s ↦ LagrangeHamilton.velPartial (lvLagrangian a b) (q s) (deriv q s) k) t =
      -2 * (deriv (deriv q) t k + 2 * lvSemispray a b (q t) (deriv q t) k) := by
  rw [lvLagrangian_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.eulerLagrange_leastSquaresLagrangian_eq_semispray
    (differentiableAt_lotkaVolterraField a b (q t)) hq k

/-- Equivalence between the coordinate Euler–Lagrange equations of
`Papers.arxiv_2510_09843.lvLagrangian a b` and the geometric semispray ODE
`q''^k(t) + 2 G^k(q(t), q'(t)) = 0` at a `C²` point `t` of `q`. -/
theorem eulerLagrange_coord_iff_lvSemispray (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    (∀ k : Fin 3,
        LagrangeHamilton.posPartial (lvLagrangian a b) (q t) (deriv q t) k -
          deriv (fun s ↦ LagrangeHamilton.velPartial (lvLagrangian a b) (q s) (deriv q s) k) t =
            0) ↔
      ∀ k : Fin 3, deriv (deriv q) t k + 2 * lvSemispray a b (q t) (deriv q t) k = 0 := by
  rw [lvLagrangian_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.eulerLagrange_coord_iff_semispray_leastSquaresLagrangian
    (differentiableAt_lotkaVolterraField a b (q t)) hq

/-- Equivalence between action stationarity (`TauCeti.IsActionStationary 2`) for
`Papers.arxiv_2510_09843.lvLagrangian a b` on `[t₀, t₁]` and the semispray ODE on
`uIoo t₀ t₁`. -/
theorem isActionStationary_lvLagrangian_iff_lvSemispray (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hq : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 q t) :
    TauCeti.IsActionStationary 2 (fun _ ↦ lvLagrangian a b) q t₀ t₁ ↔
      ∀ t ∈ uIoo t₀ t₁, ∀ k : Fin 3,
        deriv (deriv q) t k + 2 * lvSemispray a b (q t) (deriv q t) k = 0 := by
  rw [lvLagrangian_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.isActionStationary_leastSquaresLagrangian_iff_semispray
    (contDiff_lotkaVolterraField a b) hq

/-- Every global trajectory solving `∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t` is
automatically `C²`. -/
theorem contDiff_two_of_hasDerivAt_lotkaVolterraField (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hode : ∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t) :
    ContDiff ℝ 2 q :=
  LagrangeHamilton.contDiff_two_of_hasDerivAt_vectorField (contDiff_lotkaVolterraField a b) hode

/-- Every global trajectory solving `∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t` satisfies
the semispray ODE `deriv (deriv q) t k + 2 * lvSemispray a b (q t) (deriv q t) k = 0`. -/
theorem lvSemispray_ode_of_hasDerivAt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hode : ∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t) (t : ℝ) (k : Fin 3) :
    deriv (deriv q) t k + 2 * lvSemispray a b (q t) (deriv q t) k = 0 := by
  rw [lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.semispray_ode_leastSquaresLagrangian_of_hasDerivAt hode
    (differentiableAt_lotkaVolterraField a b (q t)) k

/-- Any curve `q` that is `C²` on `uIcc t₀ t₁` and solves `deriv q t = lotkaVolterraField a b (q t)`
on `uIoo t₀ t₁` is stationary (`TauCeti.IsActionStationary 2`) for the least-squares action. -/
theorem isActionStationary_lvLagrangian_of_deriv_eq (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hq : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 q t)
    (hode : ∀ t ∈ uIoo t₀ t₁, deriv q t = lotkaVolterraField a b (q t)) :
    TauCeti.IsActionStationary 2 (fun _ ↦ lvLagrangian a b) q t₀ t₁ := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.isActionStationary_leastSquaresLagrangian_of_deriv_eq
    (contDiff_lotkaVolterraField a b) hq hode

/-- Any curve `q` that is `C²` on `uIcc t₀ t₁` and solves `deriv q t = lotkaVolterraField a b (q t)`
on `uIoo t₀ t₁` satisfies the semispray ODE on `uIoo t₀ t₁`. -/
theorem lvSemispray_ode_of_deriv_eq (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ}
    (hq : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 q t)
    (hode : ∀ t ∈ uIoo t₀ t₁, deriv q t = lotkaVolterraField a b (q t)) :
    ∀ t ∈ uIoo t₀ t₁, ∀ k : Fin 3,
      deriv (deriv q) t k + 2 * lvSemispray a b (q t) (deriv q t) k = 0 :=
  (isActionStationary_lvLagrangian_iff_lvSemispray a b hq).mp
    (isActionStationary_lvLagrangian_of_deriv_eq a b hq hode)

/-- Every global trajectory solving `∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t` is a
stationary curve (`TauCeti.IsActionStationary 2`) of `Papers.arxiv_2510_09843.lvLagrangian a b`
on every interval `[t₀, t₁]`. -/
theorem isActionStationary_lvLagrangian_of_hasDerivAt (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hode : ∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t) (t₀ t₁ : ℝ) :
    TauCeti.IsActionStationary 2 (fun _ ↦ lvLagrangian a b) q t₀ t₁ := by
  rw [lvLagrangian_def]
  exact LagrangeHamilton.isActionStationary_leastSquaresLagrangian_of_hasDerivAt
    (contDiff_lotkaVolterraField a b) hode t₀ t₁

/-- Replacing the canonical `1 / 4` prefactor in
`Papers.arxiv_2510_09843.lvSemispray_eq_quarter` by `1 / 2` doubles
`Papers.arxiv_2510_09843.lvSemispray a b x y k`. -/
theorem lvSemispray_half_expr_eq_two_mul (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (1 / 2 : ℝ) *
        (∑ j : Fin 3, LagrangeHamilton.mixedPartial (lvLagrangian a b) x y j k * y j -
          LagrangeHamilton.posPartial (lvLagrangian a b) x y k) =
      2 * lvSemispray a b x y k := by
  rw [lvSemispray_eq_quarter]
  ring

/-- Whenever `lvSemispray a b x y k ≠ 0`, the `1 / 2`-prefactor partial-derivative expression
differs from `lvSemispray a b x y k`. -/
theorem lvSemispray_half_expr_ne_of_ne_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} {k : Fin 3} (hG : lvSemispray a b x y k ≠ 0) :
    (1 / 2 : ℝ) *
        (∑ j : Fin 3, LagrangeHamilton.mixedPartial (lvLagrangian a b) x y j k * y j -
          LagrangeHamilton.posPartial (lvLagrangian a b) x y k) ≠
      lvSemispray a b x y k := by
  rw [lvSemispray_half_expr_eq_two_mul]
  intro h
  apply hG
  linarith

/-- Non-stationary global `C^∞` logistic trajectory `t ↦ ((1 + 2 e^{-6t})⁻¹, (1 + 2 e^{-6t})⁻¹,
(1 + 2 e^{-6t})⁻¹)` in `Papers.arxiv_2510_09843.posOctant` for the strictly positive cyclic
benchmark `(asymmMatrix, asymmGrowth)`. -/
noncomputable def asymmLogisticCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ ↦ (1 + 2 * Real.exp (-6 * t))⁻¹

/-- Definitional formula for `Papers.arxiv_2510_09843.asymmLogisticCurve`. -/
theorem asymmLogisticCurve_def (t : ℝ) :
    asymmLogisticCurve t = WithLp.toLp 2 fun _ ↦ (1 + 2 * Real.exp (-6 * t))⁻¹ := by
  rfl

@[simp, grind =]
theorem asymmLogisticCurve_apply (t : ℝ) (i : Fin 3) :
    asymmLogisticCurve t i = (1 + 2 * Real.exp (-6 * t))⁻¹ := by
  rfl

/-- `Papers.arxiv_2510_09843.asymmLogisticCurve` is `C^m` smooth for every
`m : WithTop ℕ∞`. -/
theorem contDiff_asymmLogisticCurve {m : WithTop ℕ∞} : ContDiff ℝ m asymmLogisticCurve := by
  have hfn : asymmLogisticCurve = fun t ↦ (1 + 2 * Real.exp (-6 * t))⁻¹ • coexistencePt := by
    ext t i
    simp [asymmLogisticCurve_apply, coexistencePt_apply]
  have hden : ContDiff ℝ m fun t : ℝ ↦ 1 + 2 * Real.exp (-6 * t) := by fun_prop
  have hinv : ContDiff ℝ m fun t : ℝ ↦ (1 + 2 * Real.exp (-6 * t))⁻¹ :=
    hden.inv fun t ↦ by positivity
  rw [hfn]
  exact hinv.smul contDiff_const

/-- `Papers.arxiv_2510_09843.asymmLogisticCurve t` lies in
`Papers.arxiv_2510_09843.posOctant` for all `t : ℝ`. -/
theorem asymmLogisticCurve_mem_posOctant (t : ℝ) : asymmLogisticCurve t ∈ posOctant := by
  rw [mem_posOctant_iff]
  intro i
  rw [asymmLogisticCurve_apply]
  positivity

/-- `Papers.arxiv_2510_09843.asymmLogisticCurve` is a global integral curve of
`lotkaVolterraField asymmMatrix asymmGrowth` on all of `ℝ`. -/
theorem hasDerivAt_asymmLogisticCurve (t : ℝ) :
    HasDerivAt asymmLogisticCurve
      (lotkaVolterraField asymmMatrix asymmGrowth (asymmLogisticCurve t)) t := by
  rw [hasDerivAt_lotkaVolterraField_iff]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-6 * s)) (Real.exp (-6 * t) * (-6 * 1)) t :=
    ((hasDerivAt_id t).const_mul (-6 : ℝ)).exp
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + 2 * Real.exp (-6 * s))
      (0 + 2 * (Real.exp (-6 * t) * (-6 * 1))) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hexp.const_mul 2)
  have hpos : (1 + 2 * Real.exp (-6 * t) : ℝ) ≠ 0 := by positivity
  have hinv := hden.inv hpos
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ asymmLogisticCurve s i)
        (12 * Real.exp (-6 * t) / (1 + 2 * Real.exp (-6 * t)) ^ 2) t := by
    intro i
    exact hinv.congr_deriv (by ring)
  have halg :
      12 * Real.exp (-6 * t) / (1 + 2 * Real.exp (-6 * t)) ^ 2 =
        (1 + 2 * Real.exp (-6 * t))⁻¹ * (6 - 6 * (1 + 2 * Real.exp (-6 * t))⁻¹) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine (hcoord 0).congr_deriv ?_
    rw [halg]
    simp only [asymmLogisticCurve_apply, asymmGrowth_apply, asymmMatrix_zero_zero,
      asymmMatrix_zero_one, asymmMatrix_zero_two]
    ring
  · refine (hcoord 1).congr_deriv ?_
    rw [halg]
    simp only [asymmLogisticCurve_apply, asymmGrowth_apply, asymmMatrix_one_zero,
      asymmMatrix_one_one, asymmMatrix_one_two]
    ring
  · refine (hcoord 2).congr_deriv ?_
    rw [halg]
    simp only [asymmLogisticCurve_apply, asymmGrowth_apply, asymmMatrix_two_zero,
      asymmMatrix_two_one, asymmMatrix_two_two]
    ring

/-- Intended-domain counterexample for the `1 / 2` semispray prefactor: there exist strictly
positive parameters `a`, `b`, a strictly positive state `x = q 0 ∈ posOctant`, a tangent velocity
`y = deriv q 0`, and a global `C²` positive-octant trajectory `q` of `lotkaVolterraField a b` at
which the `1 / 2`-prefactor formula differs from `lvSemispray a b x y k` and violates the
Euler–Lagrange equation `deriv (deriv q) 0 k + 2 * G_half = 0`. -/
theorem exists_pos_lvSemispray_half_expr_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
      (q : ℝ → EuclideanSpace ℝ (Fin 3)) (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧
      x ∈ posOctant ∧ x = q 0 ∧ y = deriv q 0 ∧
      ContDiff ℝ 2 q ∧
      (∀ t, q t ∈ posOctant) ∧
      (∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t) ∧
      (1 / 2 : ℝ) *
          (∑ j : Fin 3, LagrangeHamilton.mixedPartial (lvLagrangian a b) x y j k * y j -
            LagrangeHamilton.posPartial (lvLagrangian a b) x y k) ≠
        lvSemispray a b x y k ∧
      deriv (deriv q) 0 k +
        2 *
          ((1 / 2 : ℝ) *
            (∑ j : Fin 3,
                LagrangeHamilton.mixedPartial (lvLagrangian a b) (q 0) (deriv q 0) j k *
                  deriv q 0 j -
              LagrangeHamilton.posPartial (lvLagrangian a b) (q 0) (deriv q 0) k)) ≠ 0 := by
  refine ⟨asymmMatrix, asymmGrowth, asymmLogisticCurve, asymmLogisticCurve 0,
    deriv asymmLogisticCurve 0, 0, asymmMatrix_pos, asymmGrowth_pos,
    asymmLogisticCurve_mem_posOctant 0, rfl, rfl, contDiff_asymmLogisticCurve,
    asymmLogisticCurve_mem_posOctant, hasDerivAt_asymmLogisticCurve, ?_, ?_⟩
  · refine lvSemispray_half_expr_ne_of_ne_zero ?_
    rw [(hasDerivAt_asymmLogisticCurve 0).deriv, lvSemispray_apply, Fin.sum_univ_three,
      Fin.sum_univ_three, jacobianMatrix_lotkaVolterraField_zero_zero,
      jacobianMatrix_lotkaVolterraField_zero_one, jacobianMatrix_lotkaVolterraField_zero_two,
      jacobianMatrix_lotkaVolterraField_one_zero, jacobianMatrix_lotkaVolterraField_two_zero,
      lotkaVolterraField_zero, lotkaVolterraField_one, lotkaVolterraField_two]
    simp only [asymmLogisticCurve_apply, asymmGrowth_apply, asymmMatrix_zero_zero,
      asymmMatrix_zero_one, asymmMatrix_zero_two, asymmMatrix_one_zero, asymmMatrix_two_zero]
    norm_num
  · have hode0 := lvSemispray_ode_of_hasDerivAt asymmMatrix asymmGrowth
      hasDerivAt_asymmLogisticCurve 0 0
    rw [lvSemispray_half_expr_eq_two_mul]
    have hG_ne : lvSemispray asymmMatrix asymmGrowth
        (asymmLogisticCurve 0) (deriv asymmLogisticCurve 0) 0 ≠ 0 := by
      rw [(hasDerivAt_asymmLogisticCurve 0).deriv, lvSemispray_apply, Fin.sum_univ_three,
        Fin.sum_univ_three, jacobianMatrix_lotkaVolterraField_zero_zero,
        jacobianMatrix_lotkaVolterraField_zero_one, jacobianMatrix_lotkaVolterraField_zero_two,
        jacobianMatrix_lotkaVolterraField_one_zero, jacobianMatrix_lotkaVolterraField_two_zero,
        lotkaVolterraField_zero, lotkaVolterraField_one, lotkaVolterraField_two]
      simp only [asymmLogisticCurve_apply, asymmGrowth_apply, asymmMatrix_zero_zero,
        asymmMatrix_zero_one, asymmMatrix_zero_two, asymmMatrix_one_zero, asymmMatrix_two_zero]
      norm_num
    intro hbad
    apply hG_ne
    linarith

end LeastSquaresAndSemispray

/-! ### 2. Lagrangian Canonical Nonlinear Connection -/

section NonlinearConnection

/-- Canonical nonlinear connection `N^i_j(x, y) = ∂G^i / ∂y^j` on the tangent bundle generated by
`Papers.arxiv_2510_09843.lvSemispray a b`. -/
noncomputable def lvNonlinearConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  LagrangeHamilton.lagrangianNonlinearConn (lvSemispray a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvNonlinearConn`. -/
theorem lvNonlinearConn_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvNonlinearConn a b = LagrangeHamilton.lagrangianNonlinearConn (lvSemispray a b) := by
  rfl

@[simp, grind =]
theorem lvNonlinearConn_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvNonlinearConn a b x y i j =
      FinslerGeometry.partialDeriv (fun v ↦ lvSemispray a b x v i) y j := by
  rw [lvNonlinearConn_def, LagrangeHamilton.lagrangianNonlinearConn_apply]

/-- Matrix relation `N(x, y) = -(1 / 2) • (J(x) - J(x)ᵀ)` expressing the Lotka–Volterra canonical
nonlinear connection in terms of the Jacobian matrix of `lotkaVolterraField a b`. -/
theorem lvNonlinearConn_eq_neg_half_sub_transpose (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConn a b x y =
      -(1 / 2 : ℝ) •
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x -
          (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ) := by
  rw [lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.lagrangianNonlinearConn_leastSquaresLagrangian
    (differentiableAt_lotkaVolterraField a b x) y

/-- Base-manifold canonical nonlinear connection matrix `N(x) = N(x, 0)` produced by the
Lotka–Volterra dynamical system on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lvNonlinearConnMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  lvNonlinearConn a b x 0

/-- Definitional formula for `Papers.arxiv_2510_09843.lvNonlinearConnMatrix`. -/
theorem lvNonlinearConnMatrix_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x = lvNonlinearConn a b x 0 := by
  rfl

/-- Fiber-velocity independence: `lvNonlinearConn a b x y` coincides with
`lvNonlinearConnMatrix a b x` for every tangent vector `y`. -/
theorem lvNonlinearConn_eq_lvNonlinearConnMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConn a b x y = lvNonlinearConnMatrix a b x := by
  rw [lvNonlinearConnMatrix_def, lvNonlinearConn_eq_neg_half_sub_transpose,
    lvNonlinearConn_eq_neg_half_sub_transpose]

/-- Matrix identity `N(x) = -(1 / 2) • (J(x) - J(x)ᵀ)` for
`Papers.arxiv_2510_09843.lvNonlinearConnMatrix`. -/
theorem lvNonlinearConnMatrix_eq_neg_half_sub_transpose (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x =
      -(1 / 2 : ℝ) •
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x -
          (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ) := by
  rw [lvNonlinearConnMatrix_def, lvNonlinearConn_eq_neg_half_sub_transpose]

/-- Closed-form entrywise formula `(1 / 2) * (a i j * x i - a j i * x j)` for every entry `(i, j)`
of `Papers.arxiv_2510_09843.lvNonlinearConnMatrix a b x`. -/
theorem lvNonlinearConnMatrix_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvNonlinearConnMatrix a b x i j = (1 / 2 : ℝ) * (a i j * x i - a j i * x j) := by
  rw [lvNonlinearConnMatrix_eq_neg_half_sub_transpose, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    ring
  · rw [jacobianMatrix_lotkaVolterraField_of_ne a b x hij,
      jacobianMatrix_lotkaVolterraField_of_ne a b x (Ne.symm hij)]
    ring

/-- Skew-symmetry `N(x)ᵀ = -N(x)` of `Papers.arxiv_2510_09843.lvNonlinearConnMatrix a b x`. -/
theorem transpose_lvNonlinearConnMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (lvNonlinearConnMatrix a b x)ᵀ = -lvNonlinearConnMatrix a b x := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, lvNonlinearConnMatrix_apply]
  ring

@[simp, grind =]
theorem lvNonlinearConnMatrix_diag (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lvNonlinearConnMatrix a b x i i = 0 := by
  rw [lvNonlinearConnMatrix_apply]
  ring

@[simp, grind =]
theorem lvNonlinearConnMatrix_zero_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x 0 1 = (1 / 2 : ℝ) * (a 0 1 * x 0 - a 1 0 * x 1) :=
  lvNonlinearConnMatrix_apply a b x 0 1

@[simp, grind =]
theorem lvNonlinearConnMatrix_zero_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x 0 2 = (1 / 2 : ℝ) * (a 0 2 * x 0 - a 2 0 * x 2) :=
  lvNonlinearConnMatrix_apply a b x 0 2

@[simp, grind =]
theorem lvNonlinearConnMatrix_one_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x 1 2 = (1 / 2 : ℝ) * (a 1 2 * x 1 - a 2 1 * x 2) :=
  lvNonlinearConnMatrix_apply a b x 1 2

@[simp, grind =]
theorem lvNonlinearConnMatrix_one_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x 1 0 = -(1 / 2 : ℝ) * (a 0 1 * x 0 - a 1 0 * x 1) := by
  rw [lvNonlinearConnMatrix_apply]
  ring

@[simp, grind =]
theorem lvNonlinearConnMatrix_two_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x 2 0 = -(1 / 2 : ℝ) * (a 0 2 * x 0 - a 2 0 * x 2) := by
  rw [lvNonlinearConnMatrix_apply]
  ring

@[simp, grind =]
theorem lvNonlinearConnMatrix_two_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvNonlinearConnMatrix a b x 2 1 = -(1 / 2 : ℝ) * (a 1 2 * x 1 - a 2 1 * x 2) := by
  rw [lvNonlinearConnMatrix_apply]
  ring

/-- Complete characterization of the Lotka–Volterra Lagrangian canonical nonlinear connection
matrix: skew-symmetry, vanishing diagonal, and exact upper-triangular entries `(0, 1)`, `(0, 2)`,
and `(1, 2)`. -/
theorem lvNonlinearConnMatrix_entries (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (lvNonlinearConnMatrix a b x)ᵀ = -lvNonlinearConnMatrix a b x ∧
      (∀ i : Fin 3, lvNonlinearConnMatrix a b x i i = 0) ∧
      lvNonlinearConnMatrix a b x 0 1 = (1 / 2 : ℝ) * (a 0 1 * x 0 - a 1 0 * x 1) ∧
      lvNonlinearConnMatrix a b x 0 2 = (1 / 2 : ℝ) * (a 0 2 * x 0 - a 2 0 * x 2) ∧
      lvNonlinearConnMatrix a b x 1 2 = (1 / 2 : ℝ) * (a 1 2 * x 1 - a 2 1 * x 2) :=
  ⟨transpose_lvNonlinearConnMatrix a b x, lvNonlinearConnMatrix_diag a b x,
    lvNonlinearConnMatrix_zero_one a b x, lvNonlinearConnMatrix_zero_two a b x,
    lvNonlinearConnMatrix_one_two a b x⟩

/-- Whenever `a 0 1 * x 0 ≠ a 1 0 * x 1`, the `(0, 1)` entry of `lvNonlinearConnMatrix a b x` is
distinct from `-(1 / 2) * (a 0 1 * x 0 - a 1 0 * x 1)`. -/
theorem lvNonlinearConnMatrix_ne_paper_sign {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hne : a 0 1 * x 0 ≠ a 1 0 * x 1) :
    lvNonlinearConnMatrix a b x 0 1 ≠ -(1 / 2 : ℝ) * (a 0 1 * x 0 - a 1 0 * x 1) := by
  rw [lvNonlinearConnMatrix_zero_one]
  intro h
  apply hne
  linarith

/-- Intended-domain counterexample on `(asymmMatrix, asymmGrowth, coexistencePt)` witnessing
strictly positive Lotka–Volterra parameters `a`, `b` and a strictly positive coexistence
equilibrium `x ∈ posOctant` where all three upper-triangular entries `(0, 1)`, `(0, 2)`, `(1, 2)`
of `lvNonlinearConnMatrix a b x` differ from their negated formulas. -/
theorem exists_pos_lvNonlinearConnMatrix_sign_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧ x ∈ posOctant ∧
      lotkaVolterraField a b x = 0 ∧
      lvNonlinearConnMatrix a b x 0 1 ≠ -(1 / 2 : ℝ) * (a 0 1 * x 0 - a 1 0 * x 1) ∧
      lvNonlinearConnMatrix a b x 0 2 ≠ -(1 / 2 : ℝ) * (a 0 2 * x 0 - a 2 0 * x 2) ∧
      lvNonlinearConnMatrix a b x 1 2 ≠ -(1 / 2 : ℝ) * (a 1 2 * x 1 - a 2 1 * x 2) := by
  refine ⟨asymmMatrix, asymmGrowth, coexistencePt, asymmMatrix_pos, asymmGrowth_pos,
    coexistencePt_mem_posOctant, lotkaVolterraField_asymmMatrix_coexistencePt, ?_, ?_, ?_⟩
  · simp only [lvNonlinearConnMatrix_zero_one, asymmMatrix_zero_one, asymmMatrix_one_zero,
      coexistencePt_apply]
    norm_num
  · simp only [lvNonlinearConnMatrix_zero_two, asymmMatrix_zero_two, asymmMatrix_two_zero,
      coexistencePt_apply]
    norm_num
  · simp only [lvNonlinearConnMatrix_one_two, asymmMatrix_one_two, asymmMatrix_two_one,
      coexistencePt_apply]
    norm_num

end NonlinearConnection

/-! ### 3. Canonical Cartan Linear Connection on `TM` -/

section CanonicalCartanConnection

/-- Adapted horizontal connection coefficients `L^i_{jk}(x, y)` of the Miron–Anastasiei
canonical Cartan linear `d`-connection `CΓ(N) = (L^i_{jk}, C^i_{jk})` on `TM` produced by the
Lotka–Volterra least-squares Lagrangian `Papers.arxiv_2510_09843.lvLagrangian a b`. -/
noncomputable def lvCartanHorizConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 3,
    (LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x y)⁻¹ i m *
      (LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
          (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 m k)
          x y j +
        LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
          (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 j m)
          x y k -
        LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
          (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 j k)
          x y m)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvCartanHorizConn`. -/
theorem lvCartanHorizConn_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvCartanHorizConn a b x y i j k =
      (1 / 2 : ℝ) * ∑ m : Fin 3,
        (LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x y)⁻¹ i m *
          (LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
              (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 m k)
              x y j +
            LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
              (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 j m)
              x y k -
            LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
              (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 j k)
              x y m) := by
  rfl

/-- Adapted vertical connection coefficients `C^i_{jk}(x, y)` of the Miron–Anastasiei
canonical Cartan linear `d`-connection `CΓ(N) = (L^i_{jk}, C^i_{jk})` on `TM` produced by the
Lotka–Volterra least-squares Lagrangian `Papers.arxiv_2510_09843.lvLagrangian a b`. -/
noncomputable def lvCartanVertConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 3,
    (LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x y)⁻¹ i m *
      (FinslerGeometry.partialDeriv
          (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v m k) y j +
        FinslerGeometry.partialDeriv
          (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v j m) y k -
        FinslerGeometry.partialDeriv
          (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v j k) y m)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvCartanVertConn`. -/
theorem lvCartanVertConn_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvCartanVertConn a b x y i j k =
      (1 / 2 : ℝ) * ∑ m : Fin 3,
        (LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x y)⁻¹ i m *
          (FinslerGeometry.partialDeriv
              (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v m k) y j +
            FinslerGeometry.partialDeriv
              (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v j m) y k -
            FinslerGeometry.partialDeriv
              (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v j k) y m)
                := by
  rfl

/-- Every adapted horizontal derivative `δg_{rs} / δx^k` of the Lotka–Volterra fundamental metric
tensor `lagrangianMetricMatrix (lvLagrangian a b)` vanishes identically on `TM`. -/
theorem horizDeriv_lagrangianMetricMatrix_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (r s k : Fin 3) :
    LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
      (fun p ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 r s)
      x y k = 0 := by
  have hconst :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) p.1 p.2 r s) =
        fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) r s :=
    funext fun p ↦ by rw [lagrangianMetricMatrix_lvLagrangian]
  rw [hconst, LagrangeHamilton.horizDeriv_apply]
  simp [LagrangeHamilton.posPartial_apply, LagrangeHamilton.velPartial_apply,
    FinslerGeometry.partialDeriv_apply]

/-- Every vertical velocity partial derivative `∂g_{rs} / ∂y^k` of the Lotka–Volterra fundamental
metric tensor `lagrangianMetricMatrix (lvLagrangian a b)` vanishes identically on `TM`. -/
theorem partialDeriv_vel_lagrangianMetricMatrix_lvLagrangian (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (r s k : Fin 3) :
    FinslerGeometry.partialDeriv
      (fun v ↦ LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v r s) y k = 0 := by
  have hconst :
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        LagrangeHamilton.lagrangianMetricMatrix (lvLagrangian a b) x v r s) =
        fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) r s :=
    funext fun v ↦ by rw [lagrangianMetricMatrix_lvLagrangian]
  rw [hconst]
  simp [FinslerGeometry.partialDeriv_apply]

/-- Vanishing of all adapted horizontal connection coefficients `L^i_{jk}(x, y) = 0` of the
canonical Cartan linear connection produced by `Papers.arxiv_2510_09843.lvLagrangian a b`. -/
@[simp, grind =]
theorem lvCartanHorizConn_eq_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvCartanHorizConn a b x y i j k = 0 := by
  rw [lvCartanHorizConn_def]
  simp only [horizDeriv_lagrangianMetricMatrix_lvLagrangian, add_zero, sub_zero, mul_zero,
    Finset.sum_const_zero]

/-- Vanishing of all adapted vertical connection coefficients `C^i_{jk}(x, y) = 0` of the
canonical Cartan linear connection produced by `Papers.arxiv_2510_09843.lvLagrangian a b`. -/
@[simp, grind =]
theorem lvCartanVertConn_eq_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvCartanVertConn a b x y i j k = 0 := by
  rw [lvCartanVertConn_def]
  simp only [partialDeriv_vel_lagrangianMetricMatrix_lvLagrangian, add_zero, sub_zero, mul_zero,
    Finset.sum_const_zero]

/-- The canonical Cartan linear connection `CΓ(N) = (L^i_{jk}, C^i_{jk})` on `TM` produced by
`Papers.arxiv_2510_09843.lvLagrangian a b` has all adapted horizontal and vertical components
equal to zero everywhere on `TM`. -/
theorem lvCartanConn_eq_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvCartanHorizConn a b x y i j k = 0 ∧ lvCartanVertConn a b x y i j k = 0 :=
  ⟨lvCartanHorizConn_eq_zero a b x y i j k, lvCartanVertConn_eq_zero a b x y i j k⟩

end CanonicalCartanConnection

end Papers.arxiv_2510_09843
