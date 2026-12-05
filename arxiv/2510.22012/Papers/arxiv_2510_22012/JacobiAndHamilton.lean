module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Boldeanu, Mircea Neagu, "Lagrange
   and Hamilton geometries applied to a dynamical sistem governing COVID-19 disease",
   arXiv:2510.22012, https://arxiv.org/abs/2510.22012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22012.Defs
public import PaperLib.Geometry.Finsler.LagrangeHamilton.Hamilton
public import PaperLib.Geometry.Finsler.LagrangeHamilton.JacobiDeviation

/-!
# KCC Theory, Jacobi Stability, and Hamilton Geometry for the COVID-19 System

Formalizes the Kosambi–Cartan–Chern (KCC) invariants, Jacobi stability criterion and rest-state
instability at disease-free equilibria, the least-squares Hamiltonian and Legendre transform,
the symmetric Hamiltonian canonical nonlinear connection, and the Hamiltonian Cartan `d`-torsions
and tangent–cotangent duality bridge for the six-compartment COVID-19 dynamical system on
`EuclideanSpace ℝ (Fin 6)`. All results are proved under standard Lean axioms.

## Main declarations

- **KCC invariants & Jacobi stability**:
  `Papers.arxiv_2510_22012.covidKccFirstInvariant_eq`,
  `Papers.arxiv_2510_22012.covidKccHorizDerivMatrix_eq`,
  `Papers.arxiv_2510_22012.covidKccDeviationMatrix_eq`,
  `Papers.arxiv_2510_22012.covidJacobiStableAt_iff`,
  `Papers.arxiv_2510_22012.trace_covidKccDeviationMatrix_diseaseFree`,
  `Papers.arxiv_2510_22012.not_isJacobiStableAt_diseaseFree`,
  `Papers.arxiv_2510_22012.not_isJacobiStableOn_nonzeroPop`.
- **Least-squares Hamiltonian & Legendre duality**:
  `Papers.arxiv_2510_22012.covidHamiltonian_eq_sum_six`,
  `Papers.arxiv_2510_22012.covidLegendre_momentum`,
  `Papers.arxiv_2510_22012.covidLegendre_momentum_eq`,
  `Papers.arxiv_2510_22012.covidHamiltonian_eq_legendre`,
  `Papers.arxiv_2510_22012.covidLegendreHamiltonian_toDual`.
- **Hamiltonian canonical nonlinear connection**:
  `Papers.arxiv_2510_22012.covidHamiltonConn`,
  `Papers.arxiv_2510_22012.covidHamiltonConn_def`,
  `Papers.arxiv_2510_22012.covidHamiltonConn_apply`,
  `Papers.arxiv_2510_22012.covidHamiltonConn_isSymm`,
  `Papers.arxiv_2510_22012.covidHamiltonConn_eq_add_transpose`,
  `Papers.arxiv_2510_22012.prop5_hamiltonianNonlinearConn`,
  `Papers.arxiv_2510_22012.covidHamiltonConn_ne_zero_of_isEpidemiological`.
- **Hamiltonian Cartan `d`-torsions & tangent–cotangent bridge**:
  `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_eq_partialDeriv_skew`,
  `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_eq_neg_two_smul_partialDeriv`,
  `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_eq_neg_two_mul_lagrangianDTorsion`,
  `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_eq_two_mul_lagrangianDTorsion`,
  `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_skew`,
  `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_lowerBlock_zero`,
  `Papers.arxiv_2510_22012.covidJacobian_eq_half_hamiltonConn_sub_lagrangeConn`,
  `Papers.arxiv_2510_22012.covidJacobian_decomp`.

## Source correspondence

- `COVID_v2.tex` (`arXiv:2510.22012`, where `proposition` and
  `remark` share the `theorem` counter so Remark 4 at L346 precedes Propositions 5 and 6):
  - Section 2, KCC invariants and Jacobi stability (L317–355, including Remark 4 at L346–349):
    `covidKccFirstInvariant_eq`, `covidKccHorizDerivMatrix_eq`, `covidKccDeviationMatrix_eq`,
    `covidJacobiStableAt_iff`, `not_isJacobiStableAt_diseaseFree`,
    `not_isJacobiStableOn_nonzeroPop`.
  - Section 3, eq. `(6)` (L360–370): `covidHamiltonian_eq_sum_six`, `covidLegendre_momentum`,
    `covidHamiltonian_eq_legendre`, `covidLegendreHamiltonian_toDual`.
  - Section 3, Proposition 5 (L384–435): `covidHamiltonConn`, `covidHamiltonConn_isSymm`,
    `covidHamiltonConn_eq_add_transpose`, `prop5_hamiltonianNonlinearConn`.
  - Section 3, Proposition 6 (L453–460):
    `prop6_hamiltonianDTorsion_eq_partialDeriv_skew`,
    `prop6_hamiltonianDTorsion_eq_neg_two_smul_partialDeriv`,
    `prop6_hamiltonianDTorsion_eq_neg_two_mul_lagrangianDTorsion`,
    `prop6_hamiltonianDTorsion_eq_two_mul_lagrangianDTorsion`,
    `prop6_hamiltonianDTorsion_skew`, `prop6_hamiltonianDTorsion_lowerBlock_zero`,
    `covidJacobian_decomp`.

## Formalization Notes

- In `COVID_v2.tex` (L320–321), the deviation curvature matrix is written as
  `P = (∂N / ∂x^k) y^k + 𝓔`, whereas the rigorous second-variation decomposition of the
  least-squares semispray is `P^i_j = ∑_k R^i_{jk} y^k - δ𝓔^i / δx^j`, formalized in
  `covidKccDeviationMatrix_eq`.
- In `COVID_v2.tex` Proposition 5 (L404, L417, L420, L432), the sign inversions from the Jacobian
  entries `J₁₁, J₁₆, J₂₂, J₂₆` propagate into `N₁₁, N₁₆, N₂₂, N₂₆` (while canceling in `N₁₂`),
  and L397 prints the label `N₅₆` in the `(6, 5)` entry. Here `covidHamiltonConn` gives the exact
  symmetric sum `J + Jᵀ`, verified against `LagrangeHamilton.hamiltonianNonlinearConn` in
  `prop5_hamiltonianNonlinearConn`; see `README.md#formalization-notes`.
-/

public section

open Filter Matrix Set PaperLib
open scoped Topology

namespace Papers.arxiv_2510_22012

/-! ### 1. KCC Theory and Jacobi Stability -/

/-- Closed-form first KCC invariant `𝓔^i(x, y)` of the COVID-19 least-squares semispray on the
nonzero-population domain `totalPop x ≠ 0`. -/
theorem covidKccFirstInvariant_eq (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (y : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    LagrangeHamilton.kccFirstInvariant
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
        x y i =
      -(1 / 2 : ℝ) * ∑ j : Fin 6, (covidJacobian p x i j - covidJacobian p x j i) * y j -
        ∑ j : Fin 6, covidJacobian p x j i * covidVectorField p x j := by
  rw [LagrangeHamilton.kccFirstInvariant_leastSquaresLagrangian
    (differentiableAt_covidVectorField p hN) y i, jacobianMatrix_covidVectorField p hN]

/-- Closed-form adapted horizontal derivative matrix `(δ𝓔^i / δx^j)(x, y)` of the first KCC
invariant for the COVID-19 least-squares Lagrangian on `totalPop x ≠ 0`. -/
theorem covidKccHorizDerivMatrix_eq (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (y : EuclideanSpace ℝ (Fin 6)) (i j : Fin 6) :
    LagrangeHamilton.kccHorizDerivMatrix
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
        (LagrangeHamilton.kccFirstInvariant
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
          (LagrangeHamilton.lagrangianNonlinearConn
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))))
        x y i j =
      -(1 / 2 : ℝ) * ∑ k : Fin 6,
          (FinslerGeometry.partialDeriv2 (covidVectorField p) x i j k -
            FinslerGeometry.partialDeriv2 (covidVectorField p) x k i j) * y k -
        ∑ k : Fin 6,
          FinslerGeometry.partialDeriv2 (covidVectorField p) x k i j * covidVectorField p x k -
        ∑ k : Fin 6, covidJacobian p x k i * covidJacobian p x k j -
        (1 / 4 : ℝ) * ∑ k : Fin 6,
          (covidJacobian p x k j - covidJacobian p x j k) *
            (covidJacobian p x i k - covidJacobian p x k i) := by
  rw [LagrangeHamilton.kccHorizDerivMatrix_leastSquaresLagrangian
    (contDiffAt_covidVectorField p hN 2) y i j, jacobianMatrix_covidVectorField p hN]

/-- Torsion–first-invariant decomposition of the KCC deviation curvature matrix `P(x, y)` for the
COVID-19 least-squares Lagrangian on `totalPop x ≠ 0`. -/
theorem covidKccDeviationMatrix_eq (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (y : EuclideanSpace ℝ (Fin 6)) (i j : Fin 6) :
    LagrangeHamilton.kccDeviationMatrix
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
        x y i j =
      ∑ k : Fin 6,
          LagrangeHamilton.lagrangianDTorsion
            (LagrangeHamilton.lagrangianNonlinearConn
              (LagrangeHamilton.lagrangianSemispray
                (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
            x y i j k * y k -
        LagrangeHamilton.kccHorizDerivMatrix
          (LagrangeHamilton.lagrangianNonlinearConn
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
          (LagrangeHamilton.kccFirstInvariant
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
            (LagrangeHamilton.lagrangianNonlinearConn
              (LagrangeHamilton.lagrangianSemispray
                (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))))
          x y i j :=
  LagrangeHamilton.kccDeviationMatrix_leastSquaresLagrangian_eq
    (contDiffAt_covidVectorField p hN 2) y i j

/-- Spectral criterion for pointwise Jacobi stability of the COVID-19 least-squares system at
`(x, y)`: every complex eigenvalue of the complexified deviation matrix `P(x, y)` has strictly
negative real part. -/
theorem covidJacobiStableAt_iff (p : CovidRates) (x y : EuclideanSpace ℝ (Fin 6)) :
    LagrangeHamilton.IsJacobiStableAt
        (LagrangeHamilton.kccDeviationMatrix
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
          (LagrangeHamilton.lagrangianNonlinearConn
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))))
        x y ↔
      ∀ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin'
            ((LagrangeHamilton.kccDeviationMatrix
              (LagrangeHamilton.lagrangianSemispray
                (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
              (LagrangeHamilton.lagrangianNonlinearConn
                (LagrangeHamilton.lagrangianSemispray
                  (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
              x y).map (algebraMap ℝ ℂ))) μ →
        μ.re < 0 := by
  rw [LagrangeHamilton.isJacobiStableAt_iff, LagrangeHamilton.isJacobiStableMatrix_iff]

/-- **Disease-Free Rest-State Jacobi Instability.** At every disease-free state
`x = (S, 0, 0, 0, 0, R)` with `totalPop x ≠ 0`, the rest tangent state `(x, 0)` is Jacobi unstable
for the COVID-19 least-squares Lagrangian regardless of rate parameters `p`. -/
theorem not_isJacobiStableAt_diseaseFree (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (hE : x 1 = 0) (hIs : x 2 = 0) (hIa : x 3 = 0) (hIh : x 4 = 0) :
    ¬ LagrangeHamilton.IsJacobiStableAt
      (LagrangeHamilton.kccDeviationMatrix
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))))
      x 0 :=
  LagrangeHamilton.not_isJacobiStableAt_leastSquaresLagrangian_of_eq_zero
    (contDiffAt_covidVectorField p hN 2)
    (covidVectorField_eq_zero_of_diseaseFree p hE hIs hIa hIh)

/-- **Global Domain Jacobi Instability.** For every choice of epidemiological rates `p`, the
COVID-19 least-squares system fails to be Jacobi stable on the nonzero-population tangent domain
`{x | totalPop x ≠ 0} ×ˢ Set.univ`, witnessed by the disease-free rest state `(sampleDFE, 0)`. -/
theorem not_isJacobiStableOn_nonzeroPop (p : CovidRates) :
    ¬ LagrangeHamilton.IsJacobiStableOn
      (LagrangeHamilton.kccDeviationMatrix
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))))
      ({x : EuclideanSpace ℝ (Fin 6) | totalPop x ≠ 0} ×ˢ Set.univ) := by
  intro hstab
  rw [LagrangeHamilton.isJacobiStableOn_def] at hstab
  have hmem : (sampleDFE, (0 : EuclideanSpace ℝ (Fin 6))) ∈
      {x : EuclideanSpace ℝ (Fin 6) | totalPop x ≠ 0} ×ˢ Set.univ :=
    ⟨totalPop_sampleDFE_ne_zero, Set.mem_univ _⟩
  exact LagrangeHamilton.not_isJacobiStableAt_leastSquaresLagrangian_of_eq_zero
    (contDiffAt_covidVectorField p totalPop_sampleDFE_ne_zero 2) (covidVectorField_sampleDFE p)
    (hstab (sampleDFE, 0) hmem)

/-! ### 2. Least-Squares Hamiltonian and Legendre Transform -/

/-- Explicit six-coordinate expansion of the COVID-19 least-squares Hamiltonian
`H(x, q) = (1 / 4) ∑ q_i² + ∑ X^k(x) q_k`. -/
theorem covidHamiltonian_eq_sum_six (p : CovidRates) (x q : EuclideanSpace ℝ (Fin 6)) :
    LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p) (x, q) =
      (1 / 4 : ℝ) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2) +
        covidVectorField p x 0 * q 0 + covidVectorField p x 1 * q 1 +
        covidVectorField p x 2 * q 2 + covidVectorField p x 3 * q 3 +
        covidVectorField p x 4 * q 4 + covidVectorField p x 5 * q 5 := by
  rw [LagrangeHamilton.leastSquaresHamiltonian_eq_sum]
  simp only [Fin.sum_univ_six]
  ring

/-- The fiber-velocity partial derivative `∂L / ∂y^r` of the COVID-19 least-squares Lagrangian
coincides with the `r`-th coordinate of `LagrangeHamilton.leastSquaresMomentum`. -/
theorem covidLegendre_momentum (p : CovidRates) (x y : EuclideanSpace ℝ (Fin 6)) (r : Fin 6) :
    LagrangeHamilton.velPartial
        (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)) x y r =
      LagrangeHamilton.leastSquaresMomentum (covidVectorField p) x y r := by
  rw [LagrangeHamilton.velPartial_leastSquaresLagrangian,
    LagrangeHamilton.leastSquaresMomentum_apply]

/-- Explicit coordinate formula `∂L / ∂y^r = 2 (y^r - X^r(x))` for the COVID-19 Legendre
momentum. -/
theorem covidLegendre_momentum_eq (p : CovidRates) (x y : EuclideanSpace ℝ (Fin 6)) (r : Fin 6) :
    LagrangeHamilton.velPartial
        (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)) x y r =
      2 * (y r - covidVectorField p x r) :=
  LagrangeHamilton.velPartial_leastSquaresLagrangian (covidVectorField p) x y r

/-- Coordinate Legendre transform identity `H(x, p(x, y)) = ∑_r p_r(x, y) y^r - L(x, y)` for the
COVID-19 least-squares Hamiltonian and Lagrangian. -/
theorem covidHamiltonian_eq_legendre (p : CovidRates) (x y : EuclideanSpace ℝ (Fin 6)) :
    LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)
        (x, LagrangeHamilton.leastSquaresMomentum (covidVectorField p) x y) =
      ∑ r : Fin 6, LagrangeHamilton.leastSquaresMomentum (covidVectorField p) x y r * y r -
        LagrangeHamilton.leastSquaresLagrangian (covidVectorField p) (x, y) := by
  simp only [LagrangeHamilton.leastSquaresMomentum_apply,
    LagrangeHamilton.leastSquaresLagrangian_apply]
  rw [LagrangeHamilton.leastSquaresMomentum_def]
  exact LagrangeHamilton.leastSquaresHamiltonian_leastSquaresMomentum (covidVectorField p) x y

/-- Riesz-duality identification between `TauCeti.legendreHamiltonian` of the COVID-19
least-squares Lagrangian and `LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)`. -/
theorem covidLegendreHamiltonian_toDual (p : CovidRates) (x q : EuclideanSpace ℝ (Fin 6)) :
    TauCeti.legendreHamiltonian
        (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))
        (LagrangeHamilton.leastSquaresVelocity (covidVectorField p))
        (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) q) =
      LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p) (x, q) := by
  rw [LagrangeHamilton.leastSquaresLagrangian_def]
  exact LagrangeHamilton.legendreHamiltonian_leastSquares_toDual (covidVectorField p) x q

/-! ### 3. Hamiltonian Canonical Nonlinear Connection -/

/-- Exact symmetric `6 × 6` Hamiltonian canonical nonlinear connection matrix
`N_H(x) = J(x) + J(x)ᵀ` of the COVID-19 least-squares Hamiltonian on `totalPop x ≠ 0`, with
corrected `(B / N²) S` signs in entries `(0, 0)`, `(0, 5)`, `(5, 0)`, `(1, 1)`, `(1, 5)`,
and `(5, 1)`. -/
noncomputable def covidHamiltonConn (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 =>
    2 * (infectionForce p x / totalPop x ^ 2 * x 0) - 2 * (infectionForce p x / totalPop x)
  | 0, 1 | 1, 0 => infectionForce p x / totalPop x
  | 0, 2 | 2, 0 => (-p.betaS * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
  | 0, 3 | 3, 0 => (-p.betaA * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
  | 0, 4 | 4, 0 => (-p.betaH * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
  | 0, 5 | 5, 0 => infectionForce p x / totalPop x ^ 2 * x 0
  | 1, 1 => 2 * (-(infectionForce p x / totalPop x ^ 2) * x 0 - p.sigma)
  | 1, 2 | 2, 1 =>
    (p.betaS * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0 +
      (1 - p.asympFrac) * p.sigma
  | 1, 3 | 3, 1 =>
    (p.betaA * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0 + p.asympFrac * p.sigma
  | 1, 4 | 4, 1 => (p.betaH * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
  | 1, 5 | 5, 1 => -(infectionForce p x / totalPop x ^ 2) * x 0
  | 2, 2 => -2 * (p.phiS + p.gammaS + p.deltaS)
  | 2, 4 | 4, 2 => p.phiS
  | 2, 5 | 5, 2 => p.gammaS
  | 3, 3 => -2 * p.gammaA
  | 3, 5 | 5, 3 => p.gammaA
  | 4, 4 => -2 * (p.gammaH + p.deltaH)
  | 4, 5 | 5, 4 => p.gammaH
  | _, _ => 0

/-- Definitional formula for `covidHamiltonConn`. -/
theorem covidHamiltonConn_def (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidHamiltonConn p x =
      Matrix.of fun i j ↦ match i, j with
      | 0, 0 =>
        2 * (infectionForce p x / totalPop x ^ 2 * x 0) - 2 * (infectionForce p x / totalPop x)
      | 0, 1 | 1, 0 => infectionForce p x / totalPop x
      | 0, 2 | 2, 0 => (-p.betaS * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 3 | 3, 0 => (-p.betaA * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 4 | 4, 0 => (-p.betaH * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 5 | 5, 0 => infectionForce p x / totalPop x ^ 2 * x 0
      | 1, 1 => 2 * (-(infectionForce p x / totalPop x ^ 2) * x 0 - p.sigma)
      | 1, 2 | 2, 1 =>
        (p.betaS * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0 +
          (1 - p.asympFrac) * p.sigma
      | 1, 3 | 3, 1 =>
        (p.betaA * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0 + p.asympFrac * p.sigma
      | 1, 4 | 4, 1 => (p.betaH * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 5 | 5, 1 => -(infectionForce p x / totalPop x ^ 2) * x 0
      | 2, 2 => -2 * (p.phiS + p.gammaS + p.deltaS)
      | 2, 4 | 4, 2 => p.phiS
      | 2, 5 | 5, 2 => p.gammaS
      | 3, 3 => -2 * p.gammaA
      | 3, 5 | 5, 3 => p.gammaA
      | 4, 4 => -2 * (p.gammaH + p.deltaH)
      | 4, 5 | 5, 4 => p.gammaH
      | _, _ => 0 := by
  rfl

/-- Entrywise evaluation of `covidHamiltonConn`. -/
@[simp]
theorem covidHamiltonConn_apply (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) (i j : Fin 6) :
    covidHamiltonConn p x i j = match i, j with
      | 0, 0 =>
        2 * (infectionForce p x / totalPop x ^ 2 * x 0) - 2 * (infectionForce p x / totalPop x)
      | 0, 1 | 1, 0 => infectionForce p x / totalPop x
      | 0, 2 | 2, 0 => (-p.betaS * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 3 | 3, 0 => (-p.betaA * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 4 | 4, 0 => (-p.betaH * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 5 | 5, 0 => infectionForce p x / totalPop x ^ 2 * x 0
      | 1, 1 => 2 * (-(infectionForce p x / totalPop x ^ 2) * x 0 - p.sigma)
      | 1, 2 | 2, 1 =>
        (p.betaS * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0 +
          (1 - p.asympFrac) * p.sigma
      | 1, 3 | 3, 1 =>
        (p.betaA * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0 + p.asympFrac * p.sigma
      | 1, 4 | 4, 1 => (p.betaH * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 5 | 5, 1 => -(infectionForce p x / totalPop x ^ 2) * x 0
      | 2, 2 => -2 * (p.phiS + p.gammaS + p.deltaS)
      | 2, 4 | 4, 2 => p.phiS
      | 2, 5 | 5, 2 => p.gammaS
      | 3, 3 => -2 * p.gammaA
      | 3, 5 | 5, 3 => p.gammaA
      | 4, 4 => -2 * (p.gammaH + p.deltaH)
      | 4, 5 | 5, 4 => p.gammaH
      | _, _ => 0 := by
  rfl

/-- Symmetry of the closed-form COVID-19 Hamiltonian nonlinear connection matrix. -/
theorem covidHamiltonConn_isSymm (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    (covidHamiltonConn p x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covidHamiltonConn_apply]

/-- Algebraic identity `covidHamiltonConn p x = covidJacobian p x + (covidJacobian p x)ᵀ`. -/
theorem covidHamiltonConn_eq_add_transpose (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidHamiltonConn p x = covidJacobian p x + (covidJacobian p x)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covidHamiltonConn_apply, covidJacobian_apply] <;> ring

/-- **Hamiltonian Canonical Nonlinear Connection of the COVID-19 System.** At every state `x` with
`totalPop x ≠ 0` and every cotangent momentum `q`, the canonical nonlinear connection of the
COVID-19 least-squares Hamiltonian equals `covidHamiltonConn p x`. -/
theorem prop5_hamiltonianNonlinearConn (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6)) :
    LagrangeHamilton.hamiltonianNonlinearConn
        (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)) x q =
      covidHamiltonConn p x := by
  rw [LagrangeHamilton.hamiltonianNonlinearConn_leastSquaresHamiltonian
    (differentiableAt_covidVectorField p hN) q, jacobianMatrix_covidVectorField p hN,
    covidHamiltonConn_eq_add_transpose]

/-- At any disease-free state `x` with `totalPop x ≠ 0`, the trace of the KCC rest-state deviation
matrix equals one-quarter of the squared Frobenius norm of `covidHamiltonConn p x`. -/
theorem trace_covidKccDeviationMatrix_diseaseFree (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (hE : x 1 = 0) (hIs : x 2 = 0) (hIa : x 3 = 0) (hIh : x 4 = 0) :
    Matrix.trace
        (LagrangeHamilton.kccDeviationMatrix
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
          (LagrangeHamilton.lagrangianNonlinearConn
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
          x 0) =
      (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (covidHamiltonConn p x i j) ^ 2 := by
  rw [LagrangeHamilton.trace_kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero
    (contDiffAt_covidVectorField p hN 2)
    (covidVectorField_eq_zero_of_diseaseFree p hE hIs hIa hIh),
    jacobianMatrix_covidVectorField p hN]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : covidHamiltonConn p x i j = covidJacobian p x i j + covidJacobian p x j i := by
    rw [covidHamiltonConn_eq_add_transpose]
    rfl
  rw [hentry]

/-- For every epidemiologically admissible parameter choice `p` and every state `x`, the
Hamiltonian nonlinear connection matrix `covidHamiltonConn p x` is nonzero. -/
theorem covidHamiltonConn_ne_zero_of_isEpidemiological {p : CovidRates}
    (hp : IsEpidemiological p) (x : EuclideanSpace ℝ (Fin 6)) :
    covidHamiltonConn p x ≠ 0 := by
  intro h0
  have h33 : covidHamiltonConn p x 3 3 = 0 := by rw [h0]; rfl
  simp only [covidHamiltonConn_apply] at h33
  have hga : 0 < p.gammaA := ((isEpidemiological_iff p).mp hp).2.2.2.2.2.2.2.2.1
  linarith

/-! ### 4. Hamiltonian Cartan d-Torsions and Tangent–Cotangent Bridge -/

/-- **Hamiltonian Cartan `d`-Torsion Matrix (`R_k = ∂_k (J - Jᵀ)`).** At every state `x` with
`totalPop x ≠ 0`, every momentum `q`, and every index `k`, the `k`-th Hamiltonian Cartan
`d`-torsion matrix equals the `k`-th coordinate derivative of `covidJacobian - covidJacobianᵀ`. -/
theorem prop6_hamiltonianDTorsion_eq_partialDeriv_skew (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6))
    (k : Fin 6) :
    LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k =
      Matrix.of fun i j ↦
        FinslerGeometry.partialDeriv
          (fun z ↦ (covidJacobian p z - (covidJacobian p z)ᵀ) i j) x k := by
  rw [LagrangeHamilton.hamiltonianDTorsion_leastSquaresHamiltonian
    (contDiffAt_covidVectorField p hN 2) q k]
  ext i j
  simp only [Matrix.of_apply, FinslerGeometry.partialDeriv_apply]
  have hev : (fun z ↦
        (FinslerGeometry.jacobianMatrix (covidVectorField p) z -
          (FinslerGeometry.jacobianMatrix (covidVectorField p) z)ᵀ) i j) =ᶠ[𝓝 x]
      fun z ↦ (covidJacobian p z - (covidJacobian p z)ᵀ) i j := by
    filter_upwards [isOpen_totalPop_ne_zero.mem_nhds hN] with z hz
    rw [jacobianMatrix_covidVectorField p hz]
  rw [hev.fderiv_eq]

/-- **Hamiltonian–Lagrangian Connection Derivative Bridge (`R_k = -2 ∂_k N_L`).** At every state
`x` with `totalPop x ≠ 0`, every momentum `q`, and every index `k`, the `k`-th Hamiltonian Cartan
`d`-torsion matrix equals `-2` times the `k`-th base partial derivative of the COVID-19 Lagrangian
nonlinear connection. -/
theorem prop6_hamiltonianDTorsion_eq_neg_two_smul_partialDeriv (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6))
    (k : Fin 6) :
    LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k =
      (-2 : ℝ) • Matrix.of fun i j ↦
        FinslerGeometry.partialDeriv
          (fun z ↦
            LagrangeHamilton.lagrangianNonlinearConn
              (LagrangeHamilton.lagrangianSemispray
                (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
              z 0 i j)
          x k :=
  LagrangeHamilton.hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_smul_partialDeriv
    (contDiffAt_covidVectorField p hN 2) q k

/-- **Entrywise `d`-Torsion Duality (`R_{kij} = -2 R^k_{ji}`).** At every state `x` with
`totalPop x ≠ 0`, the `(i, j)` entry of the `k`-th COVID-19 Hamiltonian Cartan `d`-torsion matrix
equals `-2` times the Lagrangian Cartan `d`-torsion component `R^k_{ji}(x, 0)`. -/
theorem prop6_hamiltonianDTorsion_eq_neg_two_mul_lagrangianDTorsion (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6))
    (k i j : Fin 6) :
    LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k i j =
      -2 * LagrangeHamilton.lagrangianDTorsion
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
        x 0 k j i :=
  LagrangeHamilton.hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_mul_lagrangianDTorsion
    (contDiffAt_covidVectorField p hN 2) q k i j

/-- Skew-symmetric counterpart `R_{kij} = 2 R^k_{ij}` of the COVID-19 Hamiltonian–Lagrangian
`d`-torsion duality. -/
theorem prop6_hamiltonianDTorsion_eq_two_mul_lagrangianDTorsion (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6))
    (k i j : Fin 6) :
    LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k i j =
      2 * LagrangeHamilton.lagrangianDTorsion
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p))))
        x 0 k i j :=
  LagrangeHamilton.hamiltonianDTorsion_leastSquaresHamiltonian_eq_two_mul_lagrangianDTorsion
    (contDiffAt_covidVectorField p hN 2) q k i j

/-- Every COVID-19 Hamiltonian Cartan `d`-torsion matrix is skew-symmetric. -/
theorem prop6_hamiltonianDTorsion_skew (p : CovidRates) (x q : EuclideanSpace ℝ (Fin 6))
    (k : Fin 6) :
    (LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k)ᵀ =
      -LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k :=
  LagrangeHamilton.transpose_hamiltonianDTorsion _ x q k

private theorem covidJacobian_const_of_two_le (p : CovidRates) {i : Fin 6} (hi : 2 ≤ i.val)
    (j : Fin 6) (z w : EuclideanSpace ℝ (Fin 6)) :
    covidJacobian p z i j = covidJacobian p w i j := by
  fin_cases i
  · simp at hi
  · simp at hi
  · fin_cases j <;> simp [covidJacobian_apply]
  · fin_cases j <;> simp [covidJacobian_apply]
  · fin_cases j <;> simp [covidJacobian_apply]
  · fin_cases j <;> simp [covidJacobian_apply]

/-- **Lower `4 × 4` Block Vanishing of Hamiltonian Cartan `d`-Torsions.** Because the last four
rows of `covidJacobian p` are state-independent linear rates, every `(i, j)` entry with `2 ≤ i`
and `2 ≤ j` of every Hamiltonian Cartan `d`-torsion matrix vanishes identically on
`totalPop x ≠ 0`. -/
theorem prop6_hamiltonianDTorsion_lowerBlock_zero (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6)) (k i j : Fin 6)
    (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)))
        x q k i j = 0 := by
  rw [prop6_hamiltonianDTorsion_eq_partialDeriv_skew p hN q k, Matrix.of_apply,
    FinslerGeometry.partialDeriv_apply]
  have hconst : (fun z ↦ (covidJacobian p z - (covidJacobian p z)ᵀ) i j) =
      fun _ ↦ (covidJacobian p x - (covidJacobian p x)ᵀ) i j := by
    ext z
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    rw [covidJacobian_const_of_two_le p hi j z x, covidJacobian_const_of_two_le p hj i z x]
  rw [hconst, fderiv_const_apply, zero_apply]

/-- **Orthogonal Jacobian Decomposition via Canonical Connections.** At every state `x` with
`totalPop x ≠ 0`, any velocity `y`, and any momentum `q`, `covidJacobian p x` equals half the
Hamiltonian nonlinear connection minus the Lagrangian nonlinear connection. -/
theorem covidJacobian_eq_half_hamiltonConn_sub_lagrangeConn (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) (y q : EuclideanSpace ℝ (Fin 6)) :
    covidJacobian p x =
      (1 / 2 : ℝ) •
          LagrangeHamilton.hamiltonianNonlinearConn
            (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p)) x q -
        LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
          x y := by
  rw [← jacobianMatrix_covidVectorField p hN]
  exact
    LagrangeHamilton.jacobianMatrix_eq_half_hamiltonianNonlinearConn_sub_lagrangianNonlinearConn
      (differentiableAt_covidVectorField p hN) y q

/-- **Closed-Form Orthogonal Jacobian Decomposition.** At every state `x` with `totalPop x ≠ 0`
and any velocity `y`, `covidJacobian p x` splits into `(1 / 2) • covidHamiltonConn p x` minus the
skew-symmetric Lagrangian nonlinear connection. -/
theorem covidJacobian_decomp (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (y : EuclideanSpace ℝ (Fin 6)) :
    covidJacobian p x =
      (1 / 2 : ℝ) • covidHamiltonConn p x -
        LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField p)))
          x y := by
  rw [← prop5_hamiltonianNonlinearConn p hN 0]
  exact covidJacobian_eq_half_hamiltonConn_sub_lagrangeConn p hN y 0

end Papers.arxiv_2510_22012
