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

public import PaperLib.Geometry.Finsler.LagrangeHamilton.JacobiDeviation
public import Papers.arxiv_2510_09843.HamiltonGeometry
public import Papers.arxiv_2510_09843.LagrangeGeometry
public import Papers.arxiv_2510_09843.YangMillsQuadrics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kosambi–Cartan–Chern Invariants and Jacobi Stability of the Lotka–Volterra System

This module formalizes the Kosambi–Cartan–Chern (KCC) invariants, second covariant variation
deviation equation, and Jacobi stability analysis from Section 2 of Boldeanu and Neagu
(`arXiv:2510.09843v1`) for the three-species competitive Lotka–Volterra dynamical system
`Papers.arxiv_2510_09843.lotkaVolterraField a b` on `EuclideanSpace ℝ (Fin 3)`.

Specifically, we establish:
1. **First KCC invariant and adapted horizontal derivative**: definitions and explicit Jacobian /
   second-partial formulas for `Papers.arxiv_2510_09843.lvKCCFirstInvariant a b` and its adapted
   horizontal derivative matrix `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix a b`, together with
   the rest-state equilibrium evaluation `-(Jᵀ * J) - (1 / 4) • ((J - Jᵀ) * (J - Jᵀ))`.
2. **KCC covariant derivative, deviation curvature tensor, and second variation**: the KCC
   covariant derivative `Papers.arxiv_2510_09843.lvKCCCovDeriv a b`, deviation curvature matrix
   `Papers.arxiv_2510_09843.lvKCCDeviationMatrix a b`, the second covariant variation equation
   `D²ξ / dt² = P(q, y) ξ` along trajectories of the Lotka–Volterra Euler–Lagrange semispray
   ODE, the torsion–first-invariant decomposition
   `P^i_j(x, y) = ∑_k R^i_{jk}(x, y) y^k - (δℰ^i / δx^j)(x, y)`, and universal plus concrete
   counterexamples documenting the discrepancies in the displayed formula
   `P = (∂N / ∂x^k) y^k + ℰ`.
3. **Jacobi stability characterization and instability**: complex-eigenvalue characterizations
   `Papers.arxiv_2510_09843.IsLVJacobiStableAt` and
   `Papers.arxiv_2510_09843.IsLVJacobiStable`, strict positivity of the deviation trace and
   pointwise Jacobi instability at every strictly positive coexistence equilibrium under
   `a_{ij} > 0`, trace formula and instability at the extinction equilibrium `(0, 0)`, and global
   Jacobi instability `¬ Papers.arxiv_2510_09843.IsLVJacobiStable a b` for all parameters
   `(a, b)`.
4. **Joint intended-domain non-vacuity witness**:
   `Papers.arxiv_2510_09843.exists_intended_domain_lotkaVolterra_geometry` instantiating all
   dynamical, variational, Lagrangian, Yang–Mills, Hamiltonian, and KCC/Jacobi stability results
   simultaneously on the strictly positive cyclic competition benchmark
   `(asymmMatrix, asymmGrowth, coexistencePt, asymmLogisticCurve)`.

## Main declarations

- **First KCC invariant & adapted horizontal derivative**:
  `Papers.arxiv_2510_09843.lvKCCFirstInvariant`,
  `Papers.arxiv_2510_09843.lvKCCFirstInvariant_eq_two_semispray_sub`,
  `Papers.arxiv_2510_09843.lvKCCFirstInvariant_eq_jacobian`,
  `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix`,
  `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix_eq_four_terms`,
  `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix_of_eq_zero`.
- **KCC covariant derivative, deviation curvature & torsion decomposition**:
  `Papers.arxiv_2510_09843.lvKCCCovDeriv`,
  `Papers.arxiv_2510_09843.lvKCCDeviationMatrix`,
  `Papers.arxiv_2510_09843.lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec`,
  `Papers.arxiv_2510_09843.lvKCCCovDeriv_deriv_eq_mulVec`,
  `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv`,
  `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_of_eq_zero`,
  `Papers.arxiv_2510_09843.trace_lvKCCDeviationMatrix_of_eq_zero`,
  `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_at_zero_ne_horizDeriv_of_coexistence`,
  `Papers.arxiv_2510_09843.kccTorsion_y_linear_one_zero_ne`,
  `Papers.arxiv_2510_09843.exists_pos_lvKCCDeviationMatrix_counterexample`.
- **Jacobi stability & instability**:
  `Papers.arxiv_2510_09843.IsLVJacobiStableAt`,
  `Papers.arxiv_2510_09843.IsLVJacobiStable`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStableAt_of_eq_zero`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStableAt_of_coexistence`,
  `Papers.arxiv_2510_09843.trace_lvKCCDeviationMatrix_zero_pos`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStableAt_zero`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStable`.
- **Master intended-domain non-vacuity theorem**:
  `Papers.arxiv_2510_09843.exists_intended_domain_lotkaVolterra_geometry`.

## Source correspondence

- Source paper: Ana-Maria Boldeanu and Mircea Neagu, *"Lagrange-Hamilton geometry applied to a
  Lotka-Volterra dynamical system"*, `arXiv:2510.09843v1`
  (`Lotka-Volterra_dynamical_system.tex`).
- Section 2, first KCC invariant `ℰ^i` and adapted horizontal derivative `δℰ^i / δx^j`
  (lines 287–313):
  `Papers.arxiv_2510_09843.lvKCCFirstInvariant`,
  `Papers.arxiv_2510_09843.lvKCCFirstInvariant_eq_two_semispray_sub`,
  `Papers.arxiv_2510_09843.lvKCCFirstInvariant_eq_jacobian`,
  `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix`,
  `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix_eq_four_terms`,
  `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix_of_eq_zero`.
- Section 2, KCC deviation curvature tensor `P` (lines 281–286):
  `Papers.arxiv_2510_09843.lvKCCCovDeriv`,
  `Papers.arxiv_2510_09843.lvKCCDeviationMatrix`,
  `Papers.arxiv_2510_09843.lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec`,
  `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv`.
- Section 2, Jacobi stability characterization (lines 315–323):
  `Papers.arxiv_2510_09843.IsLVJacobiStableAt`,
  `Papers.arxiv_2510_09843.IsLVJacobiStable`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStableAt_of_coexistence`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStableAt_zero`,
  `Papers.arxiv_2510_09843.not_isLVJacobiStable`.

## Formalization Notes

- **Section 2, KCC deviation curvature formula (`arXiv:2510.09843v1`, line 284)**:
  For the Euler–Lagrange semispray `q''^i + 2 G^i(q, q') = 0` and first KCC invariant
  `ℰ^i = 2 G^i - N^i_j y^j`, the second covariant variation equation `D²ξ / dt² = P ξ` yields
  `P^i_j(x, y) = ∑_k R^i_{jk}(x, y) y^k - (δℰ^i / δx^j)(x, y)`
  (`Papers.arxiv_2510_09843.lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv`), whereas the
  displayed identity `P = (∂N / ∂x^k) y^k + ℰ` on line 284 has two statement discrepancies:
  1. **Sign of `ℰ`**: at `y = 0`, `P(x, 0) = -ℰ(x, 0)`. At every strictly positive coexistence
     equilibrium `x ∈ posOctant` under `∀ i j, 0 < a i j`, `P(x, 0)` has strictly positive trace
     while `ℰ(x, 0)` has strictly negative trace, so `P(x, 0) ≠ ℰ(x, 0)`
     (`Papers.arxiv_2510_09843.lvKCCDeviationMatrix_at_zero_ne_horizDeriv_of_coexistence`).
  2. **Indexing of the `y`-linear torsion term**: `(∂N / ∂x^k) y^k` contracts the
     contravariant-indexed slice `R^k_{ji}` rather than `R^i_{jk}`; for `y = e_0` (`single 0 1`),
     `(∑ k, y^k ∂N / ∂x^k) 1 0 = -(1 / 2) a_{01} ≠ 0 = ∑ k, R^1_{0k} y^k` whenever
     `0 < a_{01}` (`Papers.arxiv_2510_09843.kccTorsion_y_linear_one_zero_ne`).
  Both discrepancies are jointly witnessed along the explicit smooth decaying eigenmode
  `ξ(t) = exp(-6t) (1, 1, 1)` around the stationary coexistence solution `q(t) = (1, 1, 1)` for
  `(asymmMatrix, asymmGrowth)`
  (`Papers.arxiv_2510_09843.exists_pos_lvKCCDeviationMatrix_counterexample`).
  The displayed formulas for `ℰ^i` (lines 289–291) and `δℰ^i / δx^j` (lines 298–308) hold
  verbatim as stated.
-/

public section

namespace Papers.arxiv_2510_09843

open Matrix PaperLib
open scoped ContDiff Topology

private lemma forall_fin_three_jac {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ match i with
    | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁ | ⟨2, _⟩ => h₂⟩

/-! ### 1. First KCC Invariant and Adapted Horizontal Derivative -/

section FirstKCCInvariant

/-- First Kosambi–Cartan–Chern (KCC) invariant `ℰ(x, y) = 2 G(x, y) - N(x, y) y` associated to
the Lotka–Volterra canonical semispray `lvSemispray a b` and nonlinear connection
`lvNonlinearConn a b`. -/
noncomputable def lvKCCFirstInvariant (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  LagrangeHamilton.kccFirstInvariant (lvSemispray a b) (lvNonlinearConn a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvKCCFirstInvariant`. -/
theorem lvKCCFirstInvariant_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvKCCFirstInvariant a b =
      LagrangeHamilton.kccFirstInvariant (lvSemispray a b) (lvNonlinearConn a b) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_09843.lvKCCFirstInvariant`. -/
@[simp, grind =]
theorem lvKCCFirstInvariant_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lvKCCFirstInvariant a b x y i =
      2 * lvSemispray a b x y i - ∑ j : Fin 3, lvNonlinearConn a b x y i j * y j := by
  rw [lvKCCFirstInvariant_def, LagrangeHamilton.kccFirstInvariant_apply]

/-- Expression `ℰ^i(x, y) = 2 G^i(x, y) - ∑_j N^i_j(x) y^j` in terms of the base-space
connection matrix `lvNonlinearConnMatrix a b x`. -/
theorem lvKCCFirstInvariant_eq_two_semispray_sub (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lvKCCFirstInvariant a b x y i =
      2 * lvSemispray a b x y i - ∑ j : Fin 3, lvNonlinearConnMatrix a b x i j * y j := by
  rw [lvKCCFirstInvariant_apply]
  simp only [lvNonlinearConn_eq_lvNonlinearConnMatrix]

/-- Closed-form Jacobian formula for the first KCC invariant of the Lotka–Volterra system:
`ℰ^i(x, y) = -(1 / 2) ∑_j (J_{ij}(x) - J_{ji}(x)) y^j - ∑_j J_{ji}(x) X^j(x)`. -/
theorem lvKCCFirstInvariant_eq_jacobian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lvKCCFirstInvariant a b x y i =
      -(1 / 2 : ℝ) * ∑ j : Fin 3,
          (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j -
            FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j i) * y j -
        ∑ j : Fin 3,
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j i *
            lotkaVolterraField a b x j := by
  rw [lvKCCFirstInvariant_def, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.kccFirstInvariant_leastSquaresLagrangian
    (differentiableAt_lotkaVolterraField a b x) y i

/-- Adapted horizontal derivative matrix `(δℰ^i / δx^j)_{i,j}` of the Lotka–Volterra first KCC
invariant with respect to `lvNonlinearConn a b`. -/
noncomputable def lvKCCHorizDerivMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  LagrangeHamilton.kccHorizDerivMatrix (lvNonlinearConn a b) (lvKCCFirstInvariant a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix`. -/
theorem lvKCCHorizDerivMatrix_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvKCCHorizDerivMatrix a b =
      LagrangeHamilton.kccHorizDerivMatrix (lvNonlinearConn a b) (lvKCCFirstInvariant a b) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix`. -/
@[simp, grind =]
theorem lvKCCHorizDerivMatrix_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvKCCHorizDerivMatrix a b x y i j =
      LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
        (fun p ↦ lvKCCFirstInvariant a b p.1 p.2 i) x y j := by
  rw [lvKCCHorizDerivMatrix_def, LagrangeHamilton.kccHorizDerivMatrix_apply]

/-- Four-term expansion of the adapted horizontal derivative matrix `δℰ^i / δx^j` of the
Lotka–Volterra first KCC invariant in terms of the first and second coordinate jets of
`lotkaVolterraField a b`. -/
theorem lvKCCHorizDerivMatrix_eq_four_terms (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvKCCHorizDerivMatrix a b x y i j =
      -(1 / 2 : ℝ) * ∑ k : Fin 3,
          (FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i j k -
            FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x k i j) * y k -
        ∑ k : Fin 3,
          FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x k i j *
            lotkaVolterraField a b x k -
        ∑ k : Fin 3,
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k i *
            FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k j -
        (1 / 4 : ℝ) * ∑ k : Fin 3,
          (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k j -
            FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j k) *
            (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i k -
              FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k i) := by
  rw [lvKCCHorizDerivMatrix_def, lvKCCFirstInvariant_def, lvNonlinearConn_def, lvSemispray_def,
    lvLagrangian_def]
  exact LagrangeHamilton.kccHorizDerivMatrix_leastSquaresLagrangian
    (contDiffAt_lotkaVolterraField a b x) y i j

/-- Equilibrium rest-state formula for `lvKCCHorizDerivMatrix a b x 0`: whenever
`lotkaVolterraField a b x = 0`, `ℰ(x, 0) = -(Jᵀ * J) - (1 / 4) • ((J - Jᵀ) * (J - Jᵀ))`. -/
theorem lvKCCHorizDerivMatrix_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) :
    lvKCCHorizDerivMatrix a b x 0 =
      -((FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ *
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x) -
        (1 / 4 : ℝ) •
          ((FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x -
              (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ) *
            (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x -
              (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ)) := by
  rw [lvKCCHorizDerivMatrix_def, lvKCCFirstInvariant_def, lvNonlinearConn_def, lvSemispray_def,
    lvLagrangian_def]
  exact LagrangeHamilton.kccHorizDerivMatrix_leastSquaresLagrangian_of_eq_zero
    (contDiffAt_lotkaVolterraField a b x) hx

end FirstKCCInvariant

/-! ### 2. KCC Covariant Derivative, Deviation Curvature, and Deviation Formula Discrepancies -/

section DeviationAndErratum

/-- KCC covariant derivative `(Dξ / dt)(t) = ξ'(t) + N(q(t), y(t)) ξ(t)` of a variation field
`ξ` along `(q, y)` with respect to the Lotka–Volterra nonlinear connection `lvNonlinearConn a b`. -/
noncomputable def lvKCCCovDeriv (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    (ℝ → EuclideanSpace ℝ (Fin 3)) → (ℝ → EuclideanSpace ℝ (Fin 3)) →
      (ℝ → EuclideanSpace ℝ (Fin 3)) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  LagrangeHamilton.kccCovDeriv (lvNonlinearConn a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvKCCCovDeriv`. -/
theorem lvKCCCovDeriv_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvKCCCovDeriv a b = LagrangeHamilton.kccCovDeriv (lvNonlinearConn a b) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_09843.lvKCCCovDeriv`. -/
@[simp, grind =]
theorem lvKCCCovDeriv_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (q y ξ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    lvKCCCovDeriv a b q y ξ t i =
      deriv ξ t i + ∑ j : Fin 3, lvNonlinearConn a b (q t) (y t) i j * ξ t j := by
  rw [lvKCCCovDeriv_def, LagrangeHamilton.kccCovDeriv_apply]

/-- KCC deviation curvature matrix (second KCC invariant) `P(x, y)` associated to
`lvSemispray a b` and `lvNonlinearConn a b`. -/
noncomputable def lvKCCDeviationMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  LagrangeHamilton.kccDeviationMatrix (lvSemispray a b) (lvNonlinearConn a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvKCCDeviationMatrix`. -/
theorem lvKCCDeviationMatrix_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvKCCDeviationMatrix a b =
      LagrangeHamilton.kccDeviationMatrix (lvSemispray a b) (lvNonlinearConn a b) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2510_09843.lvKCCDeviationMatrix`. -/
@[simp, grind =]
theorem lvKCCDeviationMatrix_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvKCCDeviationMatrix a b x y i j =
      -2 * LagrangeHamilton.posPartial (fun p ↦ lvSemispray a b p.1 p.2 i) x y j -
        2 * ∑ k : Fin 3, lvSemispray a b x y k *
          LagrangeHamilton.velPartial (fun p ↦ lvNonlinearConn a b p.1 p.2 i j) x y k +
        ∑ k : Fin 3,
          LagrangeHamilton.posPartial (fun p ↦ lvNonlinearConn a b p.1 p.2 i j) x y k * y k +
        ∑ k : Fin 3, lvNonlinearConn a b x y i k * lvNonlinearConn a b x y k j := by
  rw [lvKCCDeviationMatrix_def, LagrangeHamilton.kccDeviationMatrix_apply]

private theorem differentiableAt_lvNonlinearConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        lvNonlinearConn a b q.1 q.2 i j) p := by
  have hfun :
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        lvNonlinearConn a b q.1 q.2 i j) =
      fun q ↦ (1 / 2 : ℝ) * (a i j * q.1 i - a j i * q.1 j) := by
    ext q
    rw [lvNonlinearConn_eq_lvNonlinearConnMatrix, lvNonlinearConnMatrix_apply]
  rw [hfun]
  have hcoord : ∀ k : Fin 3,
      Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ q.1 k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp differentiable_fst
  fun_prop

/-- **KCC Second Covariant Variation Equation.** Along any trajectory `(q, y)` solving
`q'(t) = y(t)` and `y'(t) = -2 G(q(t), y(t))` for the Lotka–Volterra semispray
`G = lvSemispray a b`, every `C²` solution `ξ` of the linearized Euler–Lagrange equation satisfies
`(D²ξ / dt²)(t) = P(q(t), y(t)) ξ(t)`. -/
theorem lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q y ξ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : HasDerivAt q (y t) t)
    (hy : HasDerivAt y ((-2 : ℝ) • lvSemispray a b (q t) (y t)) t)
    (hξ : ContDiffAt ℝ 2 ξ t)
    (hlin : ∀ i : Fin 3, deriv (deriv ξ) t i +
      2 * ∑ j : Fin 3, LagrangeHamilton.posPartial
        (fun p ↦ lvSemispray a b p.1 p.2 i) (q t) (y t) j * ξ t j +
      2 * ∑ j : Fin 3, lvNonlinearConn a b (q t) (y t) i j * deriv ξ t j = 0) :
    lvKCCCovDeriv a b q y (lvKCCCovDeriv a b q y ξ) t =
      WithLp.toLp 2 ((lvKCCDeviationMatrix a b (q t) (y t)).mulVec (ξ t).ofLp) := by
  rw [lvKCCCovDeriv_def, lvKCCDeviationMatrix_def]
  exact LagrangeHamilton.kccCovDeriv_kccCovDeriv_eq_mulVec hq hy
    (differentiableAt_lvNonlinearConn a b (q t, y t)) hξ hlin

/-- Specialization of `lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec` along a `C³` solution `q` of the
Lotka–Volterra semispray ODE `q''(t) = -2 G(q(t), q'(t))` with velocity `y = deriv q`. -/
theorem lvKCCCovDeriv_deriv_eq_mulVec (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    {q ξ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : ContDiffAt ℝ 3 q t)
    (hode : deriv (deriv q) t = (-2 : ℝ) • lvSemispray a b (q t) (deriv q t))
    (hξ : ContDiffAt ℝ 2 ξ t)
    (hlin : ∀ i : Fin 3, deriv (deriv ξ) t i +
      2 * ∑ j : Fin 3, LagrangeHamilton.posPartial
        (fun p ↦ lvSemispray a b p.1 p.2 i) (q t) (deriv q t) j * ξ t j +
      2 * ∑ j : Fin 3, lvNonlinearConn a b (q t) (deriv q t) i j * deriv ξ t j = 0) :
    lvKCCCovDeriv a b q (deriv q) (lvKCCCovDeriv a b q (deriv q) ξ) t =
      WithLp.toLp 2 ((lvKCCDeviationMatrix a b (q t) (deriv q t)).mulVec (ξ t).ofLp) := by
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hq2 : HasDerivAt (deriv q) ((-2 : ℝ) • lvSemispray a b (q t) (deriv q t)) t := by
    rw [← hode]
    exact ((hq.derivWithin (m := 2) (by norm_num)).differentiableAt two_ne_zero).hasDerivAt
  exact lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec a b hq1 hq2 hξ hlin

/-- **Torsion–First-Invariant Decomposition of `lvKCCDeviationMatrix`.** For all parameters `a`,
`b` and tangent states `(x, y)`,
`P^i_j(x, y) = ∑_k R^i_{jk}(x, y) y^k - (δℰ^i / δx^j)(x, y)`. -/
theorem lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvKCCDeviationMatrix a b x y i j =
      ∑ k : Fin 3, lvDTorsionTensor a b x y i j k * y k -
        lvKCCHorizDerivMatrix a b x y i j := by
  simpa only [lvKCCDeviationMatrix_def, lvDTorsionTensor_def, lvKCCHorizDerivMatrix_def,
    lvKCCFirstInvariant_def, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def] using
    LagrangeHamilton.kccDeviationMatrix_leastSquaresLagrangian_eq
      (contDiffAt_lotkaVolterraField a b x) y i j

/-- Zero-velocity negation identity `lvKCCDeviationMatrix a b x 0 = -lvKCCHorizDerivMatrix a b x 0`
at every base point `x`. -/
theorem lvKCCDeviationMatrix_at_zero_eq_neg_horizDeriv (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lvKCCDeviationMatrix a b x 0 = -lvKCCHorizDerivMatrix a b x 0 := by
  ext i j
  rw [lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv, Matrix.neg_apply]
  simp

/-- Equilibrium rest-state formula `lvKCCDeviationMatrix a b x 0 = Jᵀ * J + (1 / 4) • ((J - Jᵀ)²)`
whenever `lotkaVolterraField a b x = 0`. -/
theorem lvKCCDeviationMatrix_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) :
    lvKCCDeviationMatrix a b x 0 =
      (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ *
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x +
        (1 / 4 : ℝ) •
          ((FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x -
              (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ) *
            (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x -
              (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ)) := by
  rw [lvKCCDeviationMatrix_def, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero
    (contDiffAt_lotkaVolterraField a b x) hx

/-- Symmetric-strain trace identity at any equilibrium `lotkaVolterraField a b x = 0`:
`tr(P(x, 0)) = (1 / 4) ∑_{i,j} (J_{ij}(x) + J_{ji}(x))²`. -/
theorem trace_lvKCCDeviationMatrix_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) :
    Matrix.trace (lvKCCDeviationMatrix a b x 0) =
      (1 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j i) ^ 2 := by
  rw [lvKCCDeviationMatrix_def, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def]
  exact LagrangeHamilton.trace_kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero
    (contDiffAt_lotkaVolterraField a b x) hx

/-- Rest-state trace of `lvKCCHorizDerivMatrix a b x 0` at any equilibrium
`lotkaVolterraField a b x = 0`. -/
theorem trace_lvKCCHorizDerivMatrix_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) :
    Matrix.trace (lvKCCHorizDerivMatrix a b x 0) =
      -(1 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j i) ^ 2 := by
  have hneg : lvKCCHorizDerivMatrix a b x 0 = -lvKCCDeviationMatrix a b x 0 := by
    rw [lvKCCDeviationMatrix_at_zero_eq_neg_horizDeriv, neg_neg]
  rw [hneg, Matrix.trace_neg, trace_lvKCCDeviationMatrix_of_eq_zero hx]
  ring

/-- Vanishing of the canonical semispray at rest equilibria: whenever
`lotkaVolterraField a b x = 0`, `lvSemispray a b x 0 = 0`. -/
theorem lvSemispray_eq_zero_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) :
    lvSemispray a b x 0 = 0 := by
  ext i
  rw [lvSemispray_apply, PiLp.zero_apply, hx]
  simp

/-- Position partial derivative of `lvSemispray a b` at a rest equilibrium `(x, 0)` where
`lotkaVolterraField a b x = 0`. -/
theorem posPartial_lvSemispray_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) (i j : Fin 3) :
    LagrangeHamilton.posPartial (fun p ↦ lvSemispray a b p.1 p.2 i) x 0 j =
      -(1 / 2 : ℝ) * ∑ r : Fin 3,
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x r i *
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x r j := by
  have hfun : (fun z ↦ lvSemispray a b z 0 i) =
      fun z ↦ -(1 / 2 : ℝ) * ∑ r : Fin 3,
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z r i *
          lotkaVolterraField a b z r := by
    ext z
    rw [lvSemispray_apply]
    simp
  have hf_diff : ∀ r : Fin 3,
      DifferentiableAt ℝ
        (fun z ↦ FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z r i) x := by
    intro r
    have hJ : (fun z ↦ FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z r i) =
        fun z ↦ (if r = i then b r - ∑ m : Fin 3, a r m * z m else 0) - a r i * z r :=
      funext fun z ↦ jacobianMatrix_lotkaVolterraField_apply a b z r i
    rw [hJ]
    have hcoord : ∀ m : Fin 3, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z m) :=
      fun m ↦ (EuclideanSpace.proj (𝕜 := ℝ) m).differentiable
    by_cases hri : r = i
    · simp only [hri, ↓reduceIte]; fun_prop
    · simp only [hri, ↓reduceIte, zero_sub]; fun_prop
  have hg_fderiv : ∀ r : Fin 3,
      HasFDerivAt (fun z ↦ lotkaVolterraField a b z r)
        ((EuclideanSpace.proj (𝕜 := ℝ) r).comp (fderiv ℝ (lotkaVolterraField a b) x)) x :=
    fun r ↦ (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp x
      (differentiableAt_lotkaVolterraField a b x).hasFDerivAt
  have hsum : HasFDerivAt
      (fun z ↦ ∑ r : Fin 3,
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z r i *
          lotkaVolterraField a b z r)
      (∑ r : Fin 3,
        (lotkaVolterraField a b x r •
            fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z r i) x +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x r i •
            ((EuclideanSpace.proj (𝕜 := ℝ) r).comp (fderiv ℝ (lotkaVolterraField a b) x)))) x :=
    HasFDerivAt.fun_sum fun r _ ↦ by
      simpa [add_comm] using (hf_diff r).hasFDerivAt.fun_mul (hg_fderiv r)
  have hd := hsum.const_mul (-(1 / 2 : ℝ))
  rw [LagrangeHamilton.posPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, hx, PiLp.zero_apply, zero_mul, zero_add,
    ← FinslerGeometry.jacobianMatrix_apply]

/-- Strict positivity of `Matrix.trace (lvKCCDeviationMatrix a b x 0)` at every strictly positive
coexistence equilibrium `x ∈ posOctant` (`lotkaVolterraField a b x = 0`) whenever
`∀ i j, 0 < a i j`. -/
theorem trace_lvKCCDeviationMatrix_pos_of_coexistence {a : Matrix (Fin 3) (Fin 3) ℝ}
    {b : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i j, 0 < a i j) (hx_pos : x ∈ posOctant) (hx_eq : lotkaVolterraField a b x = 0) :
    0 < Matrix.trace (lvKCCDeviationMatrix a b x 0) := by
  have hx0 : 0 < x 0 := mem_posOctant_iff.mp hx_pos 0
  have hfield0 : x 0 * (b 0 - ∑ j : Fin 3, a 0 j * x j) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx_eq
    simpa [lotkaVolterraField_apply] using h
  have hbal0 : b 0 - ∑ j : Fin 3, a 0 j * x j = 0 := (mul_eq_zero.mp hfield0).resolve_left hx0.ne'
  have hJ00 : FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 0 = -a 0 0 * x 0 := by
    rw [jacobianMatrix_lotkaVolterraField_diag]
    linarith
  have hterm00 : 0 <
      (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 0 +
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 0) ^ 2 := by
    rw [hJ00]
    have hprod : 0 < a 0 0 * x 0 := mul_pos (ha 0 0) hx0
    nlinarith
  rw [trace_lvKCCDeviationMatrix_of_eq_zero hx_eq]
  have hsum_pos : 0 < ∑ i : Fin 3, ∑ j : Fin 3,
      (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j +
        FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j i) ^ 2 := by
    rw [Fin.sum_univ_three]
    have hrow0 : 0 < ∑ j : Fin 3,
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 j +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j 0) ^ 2 := by
      rw [Fin.sum_univ_three]
      nlinarith [sq_nonneg (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 1 +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 1 0),
        sq_nonneg (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 0 2 +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 2 0)]
    have hrow1 : 0 ≤ ∑ j : Fin 3,
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 1 j +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrow2 : 0 ≤ ∑ j : Fin 3,
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x 2 j +
          FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x j 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  positivity

/-- Strict negativity of `Matrix.trace (lvKCCHorizDerivMatrix a b x 0)` at every strictly positive
coexistence equilibrium `x ∈ posOctant` (`lotkaVolterraField a b x = 0`) whenever
`∀ i j, 0 < a i j`. -/
theorem trace_lvKCCHorizDerivMatrix_neg_of_coexistence {a : Matrix (Fin 3) (Fin 3) ℝ}
    {b : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i j, 0 < a i j) (hx_pos : x ∈ posOctant) (hx_eq : lotkaVolterraField a b x = 0) :
    Matrix.trace (lvKCCHorizDerivMatrix a b x 0) < 0 := by
  have hneg : lvKCCHorizDerivMatrix a b x 0 = -lvKCCDeviationMatrix a b x 0 := by
    rw [lvKCCDeviationMatrix_at_zero_eq_neg_horizDeriv, neg_neg]
  rw [hneg, Matrix.trace_neg]
  exact neg_lt_zero.mpr (trace_lvKCCDeviationMatrix_pos_of_coexistence ha hx_pos hx_eq)

/-- Universal rest-state sign refutation of the `y = 0` identity `P(x, 0) = +ℰ(x, 0)`: at every
strictly positive coexistence equilibrium `x ∈ posOctant` (`lotkaVolterraField a b x = 0`) under
`∀ i j, 0 < a i j`, `lvKCCDeviationMatrix a b x 0 = -lvKCCHorizDerivMatrix a b x 0` has strictly
positive trace whereas `lvKCCHorizDerivMatrix a b x 0` has strictly negative trace, so the two
matrices are unequal. -/
theorem lvKCCDeviationMatrix_at_zero_ne_horizDeriv_of_coexistence {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i j, 0 < a i j) (hx_pos : x ∈ posOctant) (hx_eq : lotkaVolterraField a b x = 0) :
    lvKCCDeviationMatrix a b x 0 = -lvKCCHorizDerivMatrix a b x 0 ∧
      lvKCCDeviationMatrix a b x 0 ≠ lvKCCHorizDerivMatrix a b x 0 ∧
      lvKCCDeviationMatrix a b x 0 ≠
        (∑ k : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) k • lvDTorsionMatrix a b x k) +
          lvKCCHorizDerivMatrix a b x 0 := by
  have hneg := lvKCCDeviationMatrix_at_zero_eq_neg_horizDeriv a b x
  have htr_pos := trace_lvKCCDeviationMatrix_pos_of_coexistence ha hx_pos hx_eq
  have htr_neg := trace_lvKCCHorizDerivMatrix_neg_of_coexistence ha hx_pos hx_eq
  have hne : lvKCCDeviationMatrix a b x 0 ≠ lvKCCHorizDerivMatrix a b x 0 := by
    intro heq
    have htr_eq := congrArg Matrix.trace heq
    linarith
  refine ⟨hneg, hne, ?_⟩
  simpa using hne

/-- Exact comparison of the `y`-linear torsion terms at `y = EuclideanSpace.single 0 1`: the
`(1, 0)` entry of `∑ k, y k • lvDTorsionMatrix a b x k` equals `-(1 / 2) * a 0 1`, whereas
`∑ k, lvDTorsionTensor a b x y 1 0 k * y k` vanishes identically. -/
theorem kccTorsion_y_linear_one_zero_eq (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ k : Fin 3, (EuclideanSpace.single 0 (1 : ℝ)) k • lvDTorsionMatrix a b x k) 1 0 =
        -(1 / 2 : ℝ) * a 0 1 ∧
      ∑ k : Fin 3, lvDTorsionTensor a b x (EuclideanSpace.single 0 (1 : ℝ)) 1 0 k *
          (EuclideanSpace.single 0 (1 : ℝ)) k = 0 := by
  constructor
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      EuclideanSpace.single, lvDTorsionMatrix_apply]
    norm_num
  · simp only [Fin.sum_univ_three, EuclideanSpace.single, lvDTorsionTensor_apply]
    norm_num

/-- Universal discrepancy of the `y`-linear torsion term: whenever `∀ i j, 0 < a i j`, for every
`b : Fin 3 → ℝ` and `x`, the `(1, 0)` entry of `∑ k, y k • lvDTorsionMatrix a b x k` at
`y = EuclideanSpace.single 0 1` differs from `∑ k, lvDTorsionTensor a b x y 1 0 k * y k`. -/
theorem kccTorsion_y_linear_one_zero_ne {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ha : ∀ i j, 0 < a i j) :
    (∑ k : Fin 3, (EuclideanSpace.single 0 (1 : ℝ)) k • lvDTorsionMatrix a b x k) 1 0 ≠
      ∑ k : Fin 3, lvDTorsionTensor a b x (EuclideanSpace.single 0 (1 : ℝ)) 1 0 k *
        (EuclideanSpace.single 0 (1 : ℝ)) k := by
  have ⟨hl, hr⟩ := kccTorsion_y_linear_one_zero_eq a b x
  rw [hl, hr]
  linarith [ha 0 1]

/-- **Intended-Domain Counterexample for the Displayed KCC Deviation Formula.** On the strictly
positive cyclic competition benchmark `(asymmMatrix, asymmGrowth, coexistencePt)`, the constant
coexistence trajectory `q(t) = coexistencePt` and the smooth decaying linearized perturbation
`ξ(t) = exp(-6t) (1, 1, 1)` satisfy the linearized Euler–Lagrange equation and the second covariant
variation equation `D²ξ / dt² = P(q, q') ξ`, while `P` disagrees with `(∂N / ∂x^k) y^k + ℰ` at
`y = 0`, in the `y`-linear torsion term at `y = single 0 1`, and on the second covariant variation
`(D²ξ / dt²)(0)` itself. -/
theorem exists_pos_lvKCCDeviationMatrix_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
      (x y : EuclideanSpace ℝ (Fin 3)) (q ξ : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧ x ∈ posOctant ∧
      lotkaVolterraField a b x = 0 ∧
      (∀ t, q t = x) ∧
      (∀ t, HasDerivAt q (lotkaVolterraField a b (q t)) t) ∧
      ContDiff ℝ 2 ξ ∧ ξ 0 ≠ 0 ∧
      (∀ t i, deriv (deriv ξ) t i +
        2 * ∑ j : Fin 3, LagrangeHamilton.posPartial
          (fun p ↦ lvSemispray a b p.1 p.2 i) (q t) (deriv q t) j * ξ t j +
        2 * ∑ j : Fin 3, lvNonlinearConn a b (q t) (deriv q t) i j * deriv ξ t j = 0) ∧
      (∀ t, lvKCCCovDeriv a b q (deriv q) (lvKCCCovDeriv a b q (deriv q) ξ) t =
        WithLp.toLp 2 ((lvKCCDeviationMatrix a b (q t) (deriv q t)).mulVec (ξ t).ofLp)) ∧
      lvKCCDeviationMatrix a b x 0 ≠
        (∑ k : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) k • lvDTorsionMatrix a b x k) +
          lvKCCHorizDerivMatrix a b x 0 ∧
      (∑ k : Fin 3, y k • lvDTorsionMatrix a b x k) 1 0 ≠
        ∑ k : Fin 3, lvDTorsionTensor a b x y 1 0 k * y k ∧
      lvKCCCovDeriv a b q (deriv q) (lvKCCCovDeriv a b q (deriv q) ξ) 0 ≠
        WithLp.toLp 2
          ((((∑ k : Fin 3, (deriv q 0) k • lvDTorsionMatrix a b (q 0) k) +
              lvKCCHorizDerivMatrix a b (q 0) (deriv q 0))).mulVec (ξ 0).ofLp) := by
  let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ coexistencePt
  let ξ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ Real.exp (-6 * t) • coexistencePt
  have hξ_cd : ContDiff ℝ 2 ξ := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-6 * t)) := by fun_prop
    exact h1.smul contDiff_const
  have hξ_d1 : ∀ t : ℝ, HasDerivAt ξ ((-6 * Real.exp (-6 * t)) • coexistencePt) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-6 * s)) (-6 * Real.exp (-6 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (-6 : ℝ)).exp
      exact h1.congr_deriv (by ring)
    exact hexp.smul_const coexistencePt
  have hξ_deriv : deriv ξ = fun t ↦ (-6 * Real.exp (-6 * t)) • coexistencePt :=
    funext fun t ↦ (hξ_d1 t).deriv
  have hξ_d2 : ∀ t : ℝ, HasDerivAt (deriv ξ) ((36 * Real.exp (-6 * t)) • coexistencePt) t := by
    intro t
    rw [hξ_deriv]
    have hexp : HasDerivAt (fun s : ℝ ↦ -6 * Real.exp (-6 * s)) (36 * Real.exp (-6 * t)) t := by
      have h1 := (((hasDerivAt_id' t).const_mul (-6 : ℝ)).exp).const_mul (-6 : ℝ)
      exact h1.congr_deriv (by ring)
    exact hexp.smul_const coexistencePt
  have hq_deriv : deriv q = fun _ ↦ 0 := funext fun t ↦ deriv_const t coexistencePt
  have hJ_entries :
      let J := FinslerGeometry.jacobianMatrix
        (lotkaVolterraField asymmMatrix asymmGrowth) coexistencePt
      J 0 0 = -3 ∧ J 0 1 = -1 ∧ J 0 2 = -2 ∧
      J 1 0 = -2 ∧ J 1 1 = -3 ∧ J 1 2 = -1 ∧
      J 2 0 = -1 ∧ J 2 1 = -2 ∧ J 2 2 = -3 := by
    dsimp only
    rw [jacobianMatrix_lotkaVolterraField_zero_zero, jacobianMatrix_lotkaVolterraField_zero_one,
      jacobianMatrix_lotkaVolterraField_zero_two, jacobianMatrix_lotkaVolterraField_one_zero,
      jacobianMatrix_lotkaVolterraField_one_one, jacobianMatrix_lotkaVolterraField_one_two,
      jacobianMatrix_lotkaVolterraField_two_zero, jacobianMatrix_lotkaVolterraField_two_one,
      jacobianMatrix_lotkaVolterraField_two_two]
    norm_num
  have hlin : ∀ t i, deriv (deriv ξ) t i +
      2 * ∑ j : Fin 3, LagrangeHamilton.posPartial
        (fun p ↦ lvSemispray asymmMatrix asymmGrowth p.1 p.2 i) (q t) (deriv q t) j * ξ t j +
      2 * ∑ j : Fin 3, lvNonlinearConn asymmMatrix asymmGrowth (q t) (deriv q t) i j *
        deriv ξ t j = 0 := by
    intro t i
    have hpos_sum : 2 * ∑ j : Fin 3, LagrangeHamilton.posPartial
        (fun p ↦ lvSemispray asymmMatrix asymmGrowth p.1 p.2 i)
        coexistencePt 0 j * Real.exp (-6 * t) = -36 * Real.exp (-6 * t) := by
      have hterm : ∀ j : Fin 3, LagrangeHamilton.posPartial
          (fun p ↦ lvSemispray asymmMatrix asymmGrowth p.1 p.2 i) coexistencePt 0 j =
          -(1 / 2 : ℝ) * ∑ r : Fin 3,
            FinslerGeometry.jacobianMatrix (lotkaVolterraField asymmMatrix asymmGrowth)
              coexistencePt r i *
            FinslerGeometry.jacobianMatrix (lotkaVolterraField asymmMatrix asymmGrowth)
              coexistencePt r j := fun j ↦
        posPartial_lvSemispray_of_eq_zero lotkaVolterraField_asymmMatrix_coexistencePt i j
      simp_rw [hterm, Fin.sum_univ_three]
      clear hterm
      obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hJ_entries
      revert i
      rw [forall_fin_three_jac]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22] <;> ring
    have hN_sum : ∑ j : Fin 3, lvNonlinearConnMatrix asymmMatrix asymmGrowth coexistencePt i j *
        (-6 * Real.exp (-6 * t)) = 0 := by
      rw [Fin.sum_univ_three]
      revert i
      rw [forall_fin_three_jac]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [lvNonlinearConnMatrix_diag,
        lvNonlinearConnMatrix_zero_one, lvNonlinearConnMatrix_zero_two,
        lvNonlinearConnMatrix_one_zero, lvNonlinearConnMatrix_one_two,
        lvNonlinearConnMatrix_two_zero, lvNonlinearConnMatrix_two_one,
        coexistencePt_apply] <;> norm_num
    have hddξ : deriv (deriv ξ) t i = 36 * Real.exp (-6 * t) := by
      rw [(hξ_d2 t).deriv]
      simp [coexistencePt_apply]
    have hξt : ∀ j : Fin 3, ξ t j = Real.exp (-6 * t) := fun j ↦ by simp [ξ, coexistencePt_apply]
    have hdξt : ∀ j : Fin 3, deriv ξ t j = -6 * Real.exp (-6 * t) := fun j ↦ by
      rw [hξ_deriv]
      simp [coexistencePt_apply]
    have hqt : q t = coexistencePt := rfl
    have hdqt : deriv q t = 0 := by rw [hq_deriv]
    rw [hddξ, hqt, hdqt]
    simp only [hξt, hdξt, lvNonlinearConn_eq_lvNonlinearConnMatrix]
    rw [hpos_sum, hN_sum]
    ring
  have hdev : ∀ t, lvKCCCovDeriv asymmMatrix asymmGrowth q (deriv q)
      (lvKCCCovDeriv asymmMatrix asymmGrowth q (deriv q) ξ) t =
      WithLp.toLp 2 ((lvKCCDeviationMatrix asymmMatrix asymmGrowth (q t) (deriv q t)).mulVec
        (ξ t).ofLp) := by
    intro t
    have hq1 : HasDerivAt q (deriv q t) t := by
      rw [hq_deriv]
      exact hasDerivAt_const t coexistencePt
    have hq2 : HasDerivAt (deriv q)
        ((-2 : ℝ) • lvSemispray asymmMatrix asymmGrowth (q t) (deriv q t)) t := by
      have hzero : (-2 : ℝ) • lvSemispray asymmMatrix asymmGrowth (q t) (deriv q t) = 0 := by
        rw [hq_deriv]
        change (-2 : ℝ) • lvSemispray asymmMatrix asymmGrowth coexistencePt 0 = 0
        rw [lvSemispray_eq_zero_of_eq_zero lotkaVolterraField_asymmMatrix_coexistencePt, smul_zero]
      rw [hzero, hq_deriv]
      exact hasDerivAt_const t 0
    exact lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec asymmMatrix asymmGrowth hq1 hq2 hξ_cd.contDiffAt
      (hlin t)
  refine ⟨asymmMatrix, asymmGrowth, coexistencePt, EuclideanSpace.single 0 (1 : ℝ), q, ξ,
    asymmMatrix_pos, asymmGrowth_pos, coexistencePt_mem_posOctant,
    lotkaVolterraField_asymmMatrix_coexistencePt, fun _ ↦ rfl,
    hasDerivAt_const_of_lotkaVolterraField_eq_zero lotkaVolterraField_asymmMatrix_coexistencePt,
    hξ_cd, ?_, hlin, hdev,
    (lvKCCDeviationMatrix_at_zero_ne_horizDeriv_of_coexistence asymmGrowth asymmMatrix_pos
      coexistencePt_mem_posOctant lotkaVolterraField_asymmMatrix_coexistencePt).2.2,
    kccTorsion_y_linear_one_zero_ne asymmGrowth coexistencePt asymmMatrix_pos, ?_⟩
  · intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [ξ, coexistencePt_apply] at h00
  · rw [hdev 0]
    have hdq0 : deriv q 0 = 0 := by rw [hq_deriv]
    have hq0 : q 0 = coexistencePt := rfl
    have hξ0 : ξ 0 = coexistencePt := by
      ext i
      simp [ξ, coexistencePt_apply]
    rw [hq0, hdq0, hξ0]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    have hsum0 :
        ((∑ k : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) k • lvDTorsionMatrix asymmMatrix asymmGrowth
            coexistencePt k) + lvKCCHorizDerivMatrix asymmMatrix asymmGrowth coexistencePt 0) =
          -lvKCCDeviationMatrix asymmMatrix asymmGrowth coexistencePt 0 := by
      simp [lvKCCDeviationMatrix_at_zero_eq_neg_horizDeriv]
    rw [hsum0] at h0
    have hmul0 :
        ((lvKCCDeviationMatrix asymmMatrix asymmGrowth coexistencePt 0).mulVec
          coexistencePt.ofLp) 0 = 36 := by
      rw [lvKCCDeviationMatrix_of_eq_zero lotkaVolterraField_asymmMatrix_coexistencePt]
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.sub_apply, smul_eq_mul, Fin.sum_univ_three,
        coexistencePt_apply, hJ_entries]
      norm_num
    have h0' :
        ((lvKCCDeviationMatrix asymmMatrix asymmGrowth coexistencePt 0).mulVec
            coexistencePt.ofLp) 0 =
          ((-lvKCCDeviationMatrix asymmMatrix asymmGrowth coexistencePt 0).mulVec
            coexistencePt.ofLp) 0 := h0
    rw [Matrix.neg_mulVec, Pi.neg_apply, hmul0] at h0'
    norm_num at h0'

end DeviationAndErratum

/-! ### 3. Jacobi Stability Characterization and Instability -/

section JacobiStability

/-- Pointwise *Jacobi stability* of the Lotka–Volterra Euler–Lagrange semispray at `(x, y)`:
every complex eigenvalue of `lvKCCDeviationMatrix a b x y` has strictly negative real part. -/
def IsLVJacobiStableAt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  LagrangeHamilton.IsJacobiStableAt (lvKCCDeviationMatrix a b) x y

/-- Definitional formula for `Papers.arxiv_2510_09843.IsLVJacobiStableAt`. -/
theorem isLVJacobiStableAt_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    IsLVJacobiStableAt a b x y =
      LagrangeHamilton.IsJacobiStableAt (lvKCCDeviationMatrix a b) x y := by
  rfl

/-- Characterization of pointwise Jacobi stability in terms of complex eigenvalues of
`lvKCCDeviationMatrix a b x y`. -/
@[simp, grind =]
theorem isLVJacobiStableAt_iff {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} :
    IsLVJacobiStableAt a b x y ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((lvKCCDeviationMatrix a b x y).map (algebraMap ℝ ℂ))) μ → μ.re < 0 := by
  rw [isLVJacobiStableAt_def, LagrangeHamilton.isJacobiStableAt_iff,
    LagrangeHamilton.isJacobiStableMatrix_iff]

/-- Characteristic-polynomial root characterization of
`Papers.arxiv_2510_09843.IsLVJacobiStableAt`. -/
theorem isLVJacobiStableAt_iff_charpoly_roots (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    IsLVJacobiStableAt a b x y ↔
      ∀ μ : ℂ, ((lvKCCDeviationMatrix a b x y).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
        μ.re < 0 := by
  rw [isLVJacobiStableAt_def, LagrangeHamilton.isJacobiStableAt_iff,
    LagrangeHamilton.isJacobiStableMatrix_iff_charpoly_roots]

/-- Global *Jacobi stability* of the Lotka–Volterra Euler–Lagrange semispray: every complex
eigenvalue of `lvKCCDeviationMatrix a b x y` has strictly negative real part everywhere on the
tangent bundle `ℝ³ × ℝ³`. -/
def IsLVJacobiStable (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) : Prop :=
  LagrangeHamilton.IsJacobiStable (lvKCCDeviationMatrix a b)

/-- Definitional formula for `Papers.arxiv_2510_09843.IsLVJacobiStable`. -/
theorem isLVJacobiStable_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    IsLVJacobiStable a b = LagrangeHamilton.IsJacobiStable (lvKCCDeviationMatrix a b) := by
  rfl

/-- Characterization of global Jacobi stability `Papers.arxiv_2510_09843.IsLVJacobiStable a b` as
strictly negative real parts for all complex eigenvalues of `lvKCCDeviationMatrix a b x y` at every
tangent state `(x, y)`. -/
@[simp, grind =]
theorem isLVJacobiStable_iff {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ} :
    IsLVJacobiStable a b ↔
      ∀ (x y : EuclideanSpace ℝ (Fin 3)) (μ : ℂ),
        Module.End.HasEigenvalue
          (Matrix.toLin' ((lvKCCDeviationMatrix a b x y).map (algebraMap ℝ ℂ))) μ → μ.re < 0 := by
  rw [isLVJacobiStable_def, LagrangeHamilton.isJacobiStable_iff]
  simp_rw [LagrangeHamilton.isJacobiStableMatrix_iff]

/-- Pointwise reformulation of `Papers.arxiv_2510_09843.IsLVJacobiStable`. -/
theorem isLVJacobiStable_iff_forall (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    IsLVJacobiStable a b ↔ ∀ x y, IsLVJacobiStableAt a b x y := by
  rw [isLVJacobiStable_def, LagrangeHamilton.isJacobiStable_def]
  rfl

/-- Trace obstruction: any tangent state `(x, y)` where
`Matrix.trace (lvKCCDeviationMatrix a b x y)` is nonnegative is Jacobi unstable. -/
theorem not_isLVJacobiStableAt_of_trace_nonneg {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (htr : 0 ≤ Matrix.trace (lvKCCDeviationMatrix a b x y)) :
    ¬ IsLVJacobiStableAt a b x y := by
  rw [isLVJacobiStableAt_def, LagrangeHamilton.isJacobiStableAt_iff]
  exact LagrangeHamilton.not_isJacobiStableMatrix_of_trace_nonneg htr

/-- Rest-state Jacobi instability at every equilibrium `lotkaVolterraField a b x = 0`. -/
theorem not_isLVJacobiStableAt_of_eq_zero {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : lotkaVolterraField a b x = 0) :
    ¬ IsLVJacobiStableAt a b x 0 := by
  refine not_isLVJacobiStableAt_of_trace_nonneg ?_
  rw [trace_lvKCCDeviationMatrix_of_eq_zero hx]
  positivity

/-- At every strictly positive coexistence equilibrium `x ∈ posOctant`
(`lotkaVolterraField a b x = 0`) whenever `∀ i j, 0 < a i j`, the Lotka–Volterra deviation matrix
at `(x, 0)` has strictly positive trace and is therefore Jacobi unstable at `(x, 0)`. -/
theorem not_isLVJacobiStableAt_of_coexistence {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i j, 0 < a i j) (hx_pos : x ∈ posOctant) (hx_eq : lotkaVolterraField a b x = 0) :
    0 < Matrix.trace (lvKCCDeviationMatrix a b x 0) ∧ ¬ IsLVJacobiStableAt a b x 0 :=
  ⟨trace_lvKCCDeviationMatrix_pos_of_coexistence ha hx_pos hx_eq,
    not_isLVJacobiStableAt_of_eq_zero hx_eq⟩

/-- Evaluation of `lvKCCDeviationMatrix a b` at the extinction equilibrium `(0, 0)`:
`lvKCCDeviationMatrix a b 0 0 = Matrix.diagonal (fun i ↦ b i ^ 2)`. -/
theorem lvKCCDeviationMatrix_zero_pt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvKCCDeviationMatrix a b 0 0 = Matrix.diagonal fun i ↦ b i ^ 2 := by
  have hJ : FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) 0 = Matrix.diagonal b := by
    ext i j
    rw [jacobianMatrix_lotkaVolterraField_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [lvKCCDeviationMatrix_of_eq_zero (lotkaVolterraField_zero_pt a b), hJ,
    Matrix.diagonal_transpose, sub_self, mul_zero, smul_zero, add_zero,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  ring

/-- Trace of `lvKCCDeviationMatrix a b 0 0` at the extinction equilibrium `(0, 0)`. -/
theorem trace_lvKCCDeviationMatrix_zero_pt (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    Matrix.trace (lvKCCDeviationMatrix a b 0 0) = ∑ i : Fin 3, b i ^ 2 := by
  rw [lvKCCDeviationMatrix_zero_pt, Matrix.trace_diagonal]

/-- Whenever at least one intrinsic growth rate `b i` is nonzero,
`0 < Matrix.trace (lvKCCDeviationMatrix a b 0 0)`. -/
theorem trace_lvKCCDeviationMatrix_zero_pos (a : Matrix (Fin 3) (Fin 3) ℝ) {b : Fin 3 → ℝ}
    (hb : ∃ i : Fin 3, b i ≠ 0) :
    0 < Matrix.trace (lvKCCDeviationMatrix a b 0 0) := by
  obtain ⟨i, hi⟩ := hb
  rw [trace_lvKCCDeviationMatrix_zero_pt]
  have hle : b i ^ 2 ≤ ∑ j : Fin 3, b j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)
  exact (sq_pos_of_ne_zero hi).trans_le hle

/-- Under strictly positive intrinsic growth rates `∀ i, 0 < b i`,
`0 < Matrix.trace (lvKCCDeviationMatrix a b 0 0)`. -/
theorem trace_lvKCCDeviationMatrix_zero_pos_of_pos (a : Matrix (Fin 3) (Fin 3) ℝ) {b : Fin 3 → ℝ}
    (hb : ∀ i : Fin 3, 0 < b i) :
    0 < Matrix.trace (lvKCCDeviationMatrix a b 0 0) :=
  trace_lvKCCDeviationMatrix_zero_pos a ⟨0, (hb 0).ne'⟩

/-- Pointwise Jacobi instability at the extinction equilibrium `(0, 0)` for every `(a, b)`. -/
theorem not_isLVJacobiStableAt_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    ¬ IsLVJacobiStableAt a b 0 0 :=
  not_isLVJacobiStableAt_of_eq_zero (lotkaVolterraField_zero_pt a b)

/-- **Global Jacobi Instability of the Lotka–Volterra Euler–Lagrange System.** For every
interaction matrix `a` and growth vector `b`, the Lotka–Volterra Euler–Lagrange semispray system is
not globally Jacobi stable. -/
theorem not_isLVJacobiStable (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    ¬ IsLVJacobiStable a b :=
  fun hstab ↦ not_isLVJacobiStableAt_zero a b ((isLVJacobiStable_iff_forall a b).mp hstab 0 0)

end JacobiStability

/-! ### 4. Joint Intended-Domain Non-Vacuity Theorem -/

section IntendedDomainWitness

/-- **Joint Intended-Domain Non-Vacuity Theorem.** There exist strictly positive competitive
Lotka–Volterra parameters `(a, b)` with non-degenerate cyclic off-diagonal products, a strictly
positive coexistence equilibrium `x* ∈ posOctant`, and a strictly positive non-stationary global
integral curve `γ` such that:
- `γ` is a stationary point of the least-squares Lagrangian action on `[0, 1]`;
- the Lagrangian canonical nonlinear connection at `γ 0`, all three Lagrangian Cartan `d`-torsion
  matrices at `x*`, and the Lagrangian Yang–Mills energy at `γ 0` are strictly non-degenerate, with
  nonempty compact constant-level energy quadric `lvEnergyLevelSurface a b 1`;
- the Hamiltonian canonical nonlinear connection and all three Hamiltonian Cartan `d`-torsion
  matrices at `x*` are nonzero; and
- the KCC deviation matrix at `(x*, 0)` has strictly positive trace, rendering the system Jacobi
  unstable both at the coexistence equilibrium `(x*, 0)` and globally. -/
theorem exists_intended_domain_lotkaVolterra_geometry :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 3)) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧
      a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2 ∧
      xStar ∈ posOctant ∧ lotkaVolterraField a b xStar = 0 ∧
      (∀ t, γ t ∈ posOctant) ∧ (∀ t, HasDerivAt γ (lotkaVolterraField a b (γ t)) t) ∧
      γ 0 ≠ γ 1 ∧
      TauCeti.IsActionStationary 2 (fun _ ↦ lvLagrangian a b) γ 0 1 ∧
      lvNonlinearConnMatrix a b (γ 0) ≠ 0 ∧
      (∀ k : Fin 3, lvDTorsionMatrix a b xStar k ≠ 0) ∧
      0 < lvYangMillsEnergy a b (γ 0) ∧
      (lvEnergyLevelSurface a b 1).Nonempty ∧
      IsCompact (lvEnergyLevelSurface a b 1) ∧
      lvHamiltonNonlinearConnMatrix a b xStar ≠ 0 ∧
      (∀ k : Fin 3, lvHamiltonDTorsionMatrix a b xStar k ≠ 0) ∧
      0 < Matrix.trace (lvKCCDeviationMatrix a b xStar 0) ∧
      ¬ IsLVJacobiStableAt a b xStar 0 ∧
      ¬ IsLVJacobiStable a b := by
  refine ⟨asymmMatrix, asymmGrowth, coexistencePt, asymmLogisticCurve,
    asymmMatrix_pos, asymmGrowth_pos, asymmMatrix_cyclic_prod_ne,
    coexistencePt_mem_posOctant, lotkaVolterraField_asymmMatrix_coexistencePt,
    asymmLogisticCurve_mem_posOctant, hasDerivAt_asymmLogisticCurve, ?_,
    isActionStationary_lvLagrangian_of_hasDerivAt asymmMatrix asymmGrowth
      hasDerivAt_asymmLogisticCurve 0 1, ?_,
    lvDTorsionMatrix_ne_zero asymmGrowth asymmMatrix_pos coexistencePt, ?_,
    (lvEnergyLevelSurface_nonempty_iff asymmGrowth asymmMatrix_pos 1).mpr zero_le_one,
    (lvEnergyLevelSurface_asymmMatrix_compact 1).2.2,
    lvHamiltonNonlinearConnMatrix_ne_zero asymmGrowth asymmMatrix_pos coexistencePt_mem_posOctant,
    lvHamiltonDTorsionMatrix_ne_zero asymmGrowth coexistencePt asymmMatrix_pos,
    trace_lvKCCDeviationMatrix_pos_of_coexistence asymmMatrix_pos coexistencePt_mem_posOctant
      lotkaVolterraField_asymmMatrix_coexistencePt,
    (not_isLVJacobiStableAt_of_coexistence asymmMatrix_pos coexistencePt_mem_posOctant
      lotkaVolterraField_asymmMatrix_coexistencePt).2,
    not_isLVJacobiStable asymmMatrix asymmGrowth⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp only [asymmLogisticCurve_apply, mul_zero, Real.exp_zero, mul_one] at h0
    have hexp_lt : Real.exp (-6 * (1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hden_pos : 0 < 1 + 2 * Real.exp (-6 * (1 : ℝ)) := by positivity
    have hlt : (1 + 2 * (1 : ℝ))⁻¹ < (1 + 2 * Real.exp (-6 * (1 : ℝ)))⁻¹ :=
      inv_strictAnti₀ hden_pos (by linarith)
    linarith
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [lvNonlinearConnMatrix_zero_one, Matrix.zero_apply] at h01
    simp only [asymmLogisticCurve_apply, mul_zero, Real.exp_zero, mul_one,
      asymmMatrix_zero_one, asymmMatrix_one_zero] at h01
    norm_num at h01
  · rw [lvYangMillsEnergy_eq_quarter_sum_sq]
    simp only [asymmLogisticCurve_apply, mul_zero, Real.exp_zero, mul_one,
      asymmMatrix_zero_one, asymmMatrix_one_zero, asymmMatrix_zero_two, asymmMatrix_two_zero,
      asymmMatrix_one_two, asymmMatrix_two_one]
    norm_num

end IntendedDomainWitness

end Papers.arxiv_2510_09843
