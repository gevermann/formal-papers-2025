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

public import PaperLib.Geometry.Finsler.LagrangeHamilton.Hamilton
public import PaperLib.Geometry.Finsler.LagrangeHamilton.Lagrange
public import Papers.arxiv_2510_09843.LotkaVolterra

/-!
# Hamilton Geometry of the Three-Species Competitive Lotka–Volterra Dynamical System

This module formalizes Section 3 (*"From Lotka-Volterra system to Hamilton geometry"*) of Boldeanu
and Neagu (`arXiv:2510.09843v1`), developing the least-squares Hamiltonian, Legendre duality with
the least-squares Lagrangian and canonical symplectic dynamics on $T^*\mathbb{R}^3$, the canonical
Hamiltonian nonlinear connection $\mathbf{N}$, the vanishing adapted components of the canonical
Cartan linear connection $C\Gamma(\mathbf{N}) = (H^i_{jk}, C^{jk}_i)$, and the Hamiltonian
Cartan $d$-torsion skew-symmetric matrices $\mathbf{R}_1, \mathbf{R}_2, \mathbf{R}_3$ produced by
`Papers.arxiv_2510_09843.lotkaVolterraField` on `EuclideanSpace ℝ (Fin 3)`.

Specifically, we establish:
1. The explicit three-species coordinate formula for the least-squares Hamiltonian
   $$H(x, p) = \frac{1}{4}(p_1^2 + p_2^2 + p_3^2) + X^1(x)p_1 + X^2(x)p_2 + X^3(x)p_3,$$
   the fiber Legendre relations $p_r = \partial L / \partial y^r = 2(y^r - X^r(x))$ and
   $H = \sum_{r=1}^3 p_r y^r - L$, the bridge to `TauCeti.linearLegendreMap` and
   `TauCeti.legendreHamiltonian`, the equivalence of Hamilton's equations on $T^*\mathbb{R}^3$ with
   the Euler–Lagrange equations and semispray ODE of the Lotka–Volterra least-squares Lagrangian,
   and the zero-momentum embedding $t \mapsto (x(t), 0)$ of solutions of the competitive ODE system.
2. The canonical Hamiltonian nonlinear connection $\mathbf{N} = J + J^t$, its momentum independence
   and symmetry, all nine explicit $3 \times 3$ matrix entries, non-vanishing on the open positive
   octant under strictly positive competition parameters, and universal/concrete counterexamples
   refuting the unsigned off-diagonal formulas printed in Proposition 6.
3. The Hamiltonian canonical Cartan $d$-torsion skew-symmetric matrices $\mathbf{R}_k$ ($k = 1, 2,
   3$), proving $\mathbf{R}_k = \frac{\partial}{\partial x^k}[J - J^t]$, skew-symmetry, the exact
   relations $\mathbf{R}_k = -2 \frac{\partial N}{\partial x^k}$ and
   $(\mathbf{R}_k)_{ij} = -2 R^k_{ji}$ to the Lagrangian canonical nonlinear connection and
   contravariant Cartan $d$-torsion slice, all twenty-seven constant entries across $k = 0, 1, 2$,
   and universal/concrete counterexamples refuting both the fixed-third-index reading
   $(i, j) \mapsto -2 R^i_{jk}$ and $-2$ times the sign-flipped matrices displayed in Proposition 3.
4. The fundamental Hamiltonian metric tensor $g^{ij}(x, p) = \frac{1}{4}\delta^{ij}$, its inverse
   $g_{ij}(x, p) = 4\delta_{ij}$, and the vanishing of all adapted horizontal and vertical
   components $(H^i_{jk}, C^{jk}_i)$ of the canonical Cartan linear connection
   $C\Gamma(\mathbf{N})$ on $T^*\mathbb{R}^3$.

## Main declarations

- **Least-squares Hamiltonian & Legendre duality**:
  `Papers.arxiv_2510_09843.lvHamiltonian`,
  `Papers.arxiv_2510_09843.lvHamiltonian_eq_three`,
  `Papers.arxiv_2510_09843.lvHamiltonian_eq_explicit`,
  `Papers.arxiv_2510_09843.velPartial_leastSquaresLagrangian_lotkaVolterra`,
  `Papers.arxiv_2510_09843.velPartial_leastSquaresLagrangian_eq_leastSquaresMomentum`,
  `Papers.arxiv_2510_09843.lvHamiltonian_legendre_identity`,
  `Papers.arxiv_2510_09843.lvHamiltonian_legendre_velPartial`,
  `Papers.arxiv_2510_09843.lvHamiltonian_eq_legendreCoord_three`,
  `Papers.arxiv_2510_09843.linearLegendreMap_lotkaVolterra`,
  `Papers.arxiv_2510_09843.legendreHamiltonian_lotkaVolterra`,
  `Papers.arxiv_2510_09843.legendreHamiltonian_lotkaVolterra_toDual`,
  `Papers.arxiv_2510_09843.hamiltonianVectorField_lvHamiltonian`,
  `Papers.arxiv_2510_09843.hasDerivAt_hamiltonianVectorField_lvHamiltonian_iff`,
  `Papers.arxiv_2510_09843.hasDerivAt_leastSquaresMomentum_lvHamiltonian_iff_eulerLagrange`,
  `Papers.arxiv_2510_09843.eulerLagrange_of_hasDerivAt_lvHamiltonian`,
  `Papers.arxiv_2510_09843.hasDerivAt_leastSquaresMomentum_deriv_iff_eulerLagrange_coord`,
  `Papers.arxiv_2510_09843.hasDerivAt_leastSquaresMomentum_deriv_iff_semispray`,
  `Papers.arxiv_2510_09843.hasDerivAt_zero_momentum_lvHamiltonian_iff`,
  `Papers.arxiv_2510_09843.hasDerivAt_zero_momentum_lvHamiltonian_iff_system`.
- **Hamiltonian canonical nonlinear connection**:
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConn`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConn_eq_matrix`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_eq_add_transpose`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_isSymm`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_diag`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_of_ne`, all nine explicit coordinate
  entry theorems `zero_zero` through `two_two`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_offDiag_neg`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_offDiag_ne_paper`,
  `Papers.arxiv_2510_09843.exists_pos_lvHamiltonNonlinearConnMatrix_sign_counterexample`.
- **Hamiltonian canonical Cartan $d$-torsion matrices**:
  `Papers.arxiv_2510_09843.lvHamiltonDTorsion`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsion_eq_matrix`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_partialDeriv_sub_transpose`,
  `Papers.arxiv_2510_09843.transpose_lvHamiltonDTorsionMatrix`,
`Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_neg_two_partialDeriv_lagrangianNonlinearConn`
  and `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_apply_eq_neg_two_lagrangianDTorsion`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_entry`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_one`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_two`,
  explicit coordinate entry theorems,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_zero_ne_neg_two_displayed`,
  `Papers.arxiv_2510_09843.exists_pos_lvHamiltonDTorsionMatrix_counterexample`.
- **Fundamental Hamiltonian metric tensor & canonical Cartan linear connection**:
  `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix`,
  `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix_eq_quarter_one`,
  `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix_inv`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanHorizConn`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanVertConn`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanHorizConn_eq_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanVertConn_eq_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanConn_eq_zero`.

## Source correspondence

- Source paper: Ana-Maria Boldeanu and Mircea Neagu, *"Lagrange-Hamilton geometry applied to a
  Lotka-Volterra dynamical system"*, `arXiv:2510.09843v1`
  (`Lotka-Volterra_dynamical_system.tex`).
- Section 3, `\label{LSH}` and Legendre relations $p_r = \partial L / \partial y^r$,
  $H = p_r y^r - L$ (lines 325–347):
  `Papers.arxiv_2510_09843.lvHamiltonian`,
  `Papers.arxiv_2510_09843.lvHamiltonian_eq_three`,
  `Papers.arxiv_2510_09843.velPartial_leastSquaresLagrangian_lotkaVolterra`,
  `Papers.arxiv_2510_09843.lvHamiltonian_legendre_identity`,
  `Papers.arxiv_2510_09843.linearLegendreMap_lotkaVolterra`,
  `Papers.arxiv_2510_09843.legendreHamiltonian_lotkaVolterra_toDual`,
  `Papers.arxiv_2510_09843.hasDerivAt_leastSquaresMomentum_lvHamiltonian_iff_eulerLagrange`,
  `Papers.arxiv_2510_09843.eulerLagrange_of_hasDerivAt_lvHamiltonian`,
  `Papers.arxiv_2510_09843.hasDerivAt_zero_momentum_lvHamiltonian_iff_system`.
- Section 3, Proposition 6, Hamiltonian canonical nonlinear connection $\mathbf{N} = J + J^t$
  (lines 348–391):
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConn`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_eq_add_transpose`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_zero_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_one_one`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_two_two`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_zero_one`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_zero_two`,
  `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_one_two`.
- Section 3, vanishing adapted components of the canonical Cartan linear connection on $T^*M$
  (lines 392–394):
  `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix`,
  `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix_eq_quarter_one`,
  `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix_inv`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanHorizConn`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanVertConn`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanHorizConn_eq_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanVertConn_eq_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonCartanConn_eq_zero`.
- Section 3, Proposition 7, Hamiltonian canonical Cartan $d$-torsion skew-symmetric matrices
  $\mathbf{R}_k = \frac{\partial}{\partial x^k}[J - J^t] = -2 R_k$ (lines 394–416):
  `Papers.arxiv_2510_09843.lvHamiltonDTorsion`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_partialDeriv_sub_transpose`,
  `Papers.arxiv_2510_09843.transpose_lvHamiltonDTorsionMatrix`,
`Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_neg_two_partialDeriv_lagrangianNonlinearConn`
  and `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_apply_eq_neg_two_lagrangianDTorsion`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_zero`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_one`,
  `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_two`.

## Formalization Notes

- **Section 3, Proposition 6 (`arXiv:2510.09843v1`, lines 362–390), off-diagonal signs of
  $\mathbf{N}$ (and index-range typo $i, j = \overline{1, 6}$)**:
  The matrix identity $\mathbf{N} = J + J^t$ on line 354 and the diagonal entries $N_{11}, N_{22},
  N_{33}$ on lines 374, 383, 389 hold verbatim (note also the subscript typo $i, j = \overline{1,
  6}$ on line 362 for the $3 \times 3$ matrix $\mathbf{N}$). Because the displayed Jacobian matrix
  $J$ in Section 2 omitted minus signs on its off-diagonal entries $\partial X^i / \partial x^j =
  -a_{ij} x_i$ ($i \neq j$), lines 377, 380, 386 write $N_{12} = a_{12} x_1 + a_{21} x_2$,
  $N_{13} = a_{13} x_1 + a_{31} x_3$, and $N_{23} = a_{23} x_2 + a_{32} x_3$ instead of
  $N_{ij} = -(a_{ij} x_i + a_{ji} x_j)$. For every strictly positive $(a, b)$ and every $x$ in the
  open positive octant, all six off-diagonal entries of $\mathbf{N}$ are strictly negative and
  strictly unequal to $a_{ij} x_i + a_{ji} x_j$
  (`Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_offDiag_ne_paper` and
  `Papers.arxiv_2510_09843.exists_pos_lvHamiltonNonlinearConnMatrix_sign_counterexample`).
- **Section 3, Proposition 7 (`arXiv:2510.09843v1`, lines 411–414), second equality
  $\mathbf{R}_k = -2 R_k$**:
  The first equality $\mathbf{R}_k = \frac{\partial}{\partial x^k}[J - J^t]$ holds verbatim
  (`Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_partialDeriv_sub_transpose`), and equals
  $-2 \frac{\partial N}{\partial x^k}$ where $N = -\frac{1}{2}[J - J^t]$ is the exact Lagrangian
  nonlinear connection, i.e. entrywise $(\mathbf{R}_k)_{ij} = -2 R^k_{ji}$ using the contravariant
  index slice of the Lagrangian Cartan $d$-torsion
  (`Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_apply_eq_neg_two_lagrangianDTorsion`).
  Under the fixed-third-index matrix convention $(R^i_{jk})_{i,j}$ written on line 225, the $(1, 0)$
  entry at $k = 0$ vanishes ($R^1_{00} = 0$) whereas $(\mathbf{R}_0)_{10} = a_{12} > 0$
  (`Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index`); moreover,
  $-2$ times the matrix displayed for $R_1$ in Proposition 3 carries the opposite sign from
  $\mathbf{R}_0$ (`Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_zero_ne_neg_two_displayed`
  and `Papers.arxiv_2510_09843.exists_pos_lvHamiltonDTorsionMatrix_counterexample`).
-/

public section

namespace Papers.arxiv_2510_09843

open Matrix PaperLib
open scoped ContDiff InnerProductSpace Topology

private lemma forall_fin_three_ham {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ match i with
    | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁ | ⟨2, _⟩ => h₂⟩

/-! ### 1. Least-Squares Hamiltonian and Legendre Duality -/

section LeastSquaresHamiltonian

/-- The least-squares Hamiltonian `H(x, p) = (1 / 4) ‖p‖² + ⟪X(x), p⟫_ℝ` on the cotangent space
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)` associated to `lotkaVolterraField a b`. -/
noncomputable def lvHamiltonian (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LagrangeHamilton.leastSquaresHamiltonian (lotkaVolterraField a b) q

variable (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonian`. -/
theorem lvHamiltonian_def :
    lvHamiltonian a b = LagrangeHamilton.leastSquaresHamiltonian (lotkaVolterraField a b) := by
  rfl

@[simp, grind =]
theorem lvHamiltonian_apply (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonian a b q = (1 / 4 : ℝ) * ‖q.2‖ ^ 2 + ⟪lotkaVolterraField a b q.1, q.2⟫_ℝ := by
  rw [lvHamiltonian_def, LagrangeHamilton.leastSquaresHamiltonian_apply]

/-- Along the zero-momentum section `p = 0`, `lvHamiltonian a b (x, 0)` vanishes identically. -/
theorem lvHamiltonian_zero_right (x : EuclideanSpace ℝ (Fin 3)) : lvHamiltonian a b (x, 0) = 0 := by
  rw [lvHamiltonian_def, LagrangeHamilton.leastSquaresHamiltonian_zero_right]

/-- Explicit three-species coordinate expansion of `lvHamiltonian a b (x, p)`:
`H(x, p) = (1 / 4) (p₀² + p₁² + p₂²) + X⁰(x) p₀ + X¹(x) p₁ + X²(x) p₂`. -/
theorem lvHamiltonian_eq_three (x p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonian a b (x, p) =
      (1 / 4 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) +
        lotkaVolterraField a b x 0 * p 0 + lotkaVolterraField a b x 1 * p 1 +
        lotkaVolterraField a b x 2 * p 2 := by
  rw [lvHamiltonian_def, LagrangeHamilton.leastSquaresHamiltonian_eq_sum, Fin.sum_univ_three,
    Fin.sum_univ_three]; ring

/-- Fully expanded polynomial expression of `lvHamiltonian a b (x, p)` in terms of `a`, `b`, `x`,
and `p`. -/
theorem lvHamiltonian_eq_explicit (x p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonian a b (x, p) =
      (1 / 4 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) +
        x 0 * (b 0 - a 0 0 * x 0 - a 0 1 * x 1 - a 0 2 * x 2) * p 0 +
        x 1 * (b 1 - a 1 0 * x 0 - a 1 1 * x 1 - a 1 2 * x 2) * p 1 +
        x 2 * (b 2 - a 2 0 * x 0 - a 2 1 * x 1 - a 2 2 * x 2) * p 2 := by
  rw [lvHamiltonian_eq_three, lotkaVolterraField_zero, lotkaVolterraField_one,
    lotkaVolterraField_two]

/-- Fiber Legendre conjugate-momentum formula `∂L / ∂y^r = 2 * (y^r - X^r(x))` for the
Lotka–Volterra least-squares Lagrangian. -/
theorem velPartial_leastSquaresLagrangian_lotkaVolterra (x y : EuclideanSpace ℝ (Fin 3))
    (r : Fin 3) :
    LagrangeHamilton.velPartial
        (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) x y r =
      2 * (y r - lotkaVolterraField a b x r) :=
  LagrangeHamilton.velPartial_leastSquaresLagrangian (lotkaVolterraField a b) x y r

/-- Equality between the velocity partial derivative `∂L / ∂y^r` of the Lotka–Volterra least-squares
Lagrangian and the `r`-th component of `LagrangeHamilton.leastSquaresMomentum`. -/
theorem velPartial_leastSquaresLagrangian_eq_leastSquaresMomentum (x y : EuclideanSpace ℝ (Fin 3))
    (r : Fin 3) :
    LagrangeHamilton.velPartial
        (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) x y r =
      LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y r := by
  rw [velPartial_leastSquaresLagrangian_lotkaVolterra, LagrangeHamilton.leastSquaresMomentum_apply]

/-- **Coordinate Legendre Identity (`H = p_r y^r - L`).** Evaluating `lvHamiltonian a b` along the
conjugate momentum `p = leastSquaresMomentum (lotkaVolterraField a b) x y` yields
`(p₀ y₀ + p₁ y₁ + p₂ y₂) - L(x, y)`. -/
theorem lvHamiltonian_legendre_identity (x y : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonian a b (x, LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y) =
      (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y 0 * y 0 +
        LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y 1 * y 1 +
        LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y 2 * y 2) -
        LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) (x, y) := by
  rw [lvHamiltonian_def, LagrangeHamilton.leastSquaresMomentum_def,
    LagrangeHamilton.leastSquaresHamiltonian_leastSquaresMomentum,
    LagrangeHamilton.leastSquaresLagrangian_apply, Fin.sum_univ_three]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Coordinate Legendre identity written directly in terms of the fiber partial derivatives
`p_r = ∂L / ∂y^r` of the Lotka–Volterra least-squares Lagrangian. -/
theorem lvHamiltonian_legendre_velPartial (x y : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonian a b (x, WithLp.toLp 2 (LagrangeHamilton.velPartial
      (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) x y)) =
      ∑ r : Fin 3, LagrangeHamilton.velPartial
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) x y r * y r -
        LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) (x, y) := by
  have hp : WithLp.toLp 2 (LagrangeHamilton.velPartial
      (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) x y) =
      LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y := by
    ext r; exact velPartial_leastSquaresLagrangian_eq_leastSquaresMomentum a b x y r
  rw [hp, lvHamiltonian_legendre_identity, Fin.sum_univ_three]
  simp only [velPartial_leastSquaresLagrangian_eq_leastSquaresMomentum]

/-- Dual coordinate Legendre identity in cotangent variables `(x, p)`:
`lvHamiltonian a b (x, p) = (p₀ y₀ + p₁ y₁ + p₂ y₂) - L(x, y)` for the inverse velocity
`y = leastSquaresVelocityCoord (lotkaVolterraField a b) x p`. -/
theorem lvHamiltonian_eq_legendreCoord_three (x p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonian a b (x, p) =
      (p 0 * LagrangeHamilton.leastSquaresVelocityCoord (lotkaVolterraField a b) x p 0 +
        p 1 * LagrangeHamilton.leastSquaresVelocityCoord (lotkaVolterraField a b) x p 1 +
        p 2 * LagrangeHamilton.leastSquaresVelocityCoord (lotkaVolterraField a b) x p 2) -
        LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)
          (x, LagrangeHamilton.leastSquaresVelocityCoord (lotkaVolterraField a b) x p) := by
  rw [lvHamiltonian_def, LagrangeHamilton.leastSquaresHamiltonian_eq_legendreCoord,
    LagrangeHamilton.leastSquaresLagrangian_apply, Fin.sum_univ_three]

private lemma leastSquaresLagrangian_lotkaVolterra_eq_norm_sq :
    LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) =
      fun q ↦ ‖q.2 - lotkaVolterraField a b q.1‖ ^ 2 :=
  LagrangeHamilton.leastSquaresLagrangian_def (lotkaVolterraField a b)

/-- **Bridge to `TauCeti.linearLegendreMap`.** The fiber derivative `TauCeti.linearLegendreMap` of
the Lotka–Volterra least-squares Lagrangian sends `(x, y)` to `(x, toDual (2 • (y - X(x))))`. -/
theorem linearLegendreMap_lotkaVolterra (x y : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.linearLegendreMap
        (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) (x, y) =
      (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) x y)) := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq]
  exact LagrangeHamilton.linearLegendreMap_leastSquares (lotkaVolterraField a b) x y

/-- **Bridge to `TauCeti.legendreHamiltonian`.** On the `StrongDual` cotangent bundle,
`TauCeti.legendreHamiltonian` of the Lotka–Volterra least-squares Lagrangian coincides with
`lvHamiltonian a b` under Riesz duality. -/
theorem legendreHamiltonian_lotkaVolterra
    (z : EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.legendreHamiltonian
        (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
        (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)) z =
      lvHamiltonian a b
        (z.1, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm z.2) := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq, lvHamiltonian_def]
  exact LagrangeHamilton.legendreHamiltonian_leastSquares (lotkaVolterraField a b) z

/-- Evaluating `TauCeti.legendreHamiltonian` at `(x, toDual p)` recovers
`lvHamiltonian a b (x, p)`. -/
theorem legendreHamiltonian_lotkaVolterra_toDual (x p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.legendreHamiltonian
        (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
        (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b))
        (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) p) =
      lvHamiltonian a b (x, p) := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq, lvHamiltonian_def]
  exact LagrangeHamilton.legendreHamiltonian_leastSquares_toDual (lotkaVolterraField a b) x p

/-- Momentum partial derivative `(∂H / ∂p_i)(x, p) = (1 / 2) p_i + X^i(x)` of `lvHamiltonian`. -/
theorem cotangentMomPartial_lvHamiltonian (x p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    LagrangeHamilton.cotangentMomPartial (lvHamiltonian a b) x p i =
      (1 / 2 : ℝ) * p i + lotkaVolterraField a b x i := by
  rw [lvHamiltonian_def]
  exact LagrangeHamilton.cotangentMomPartial_leastSquaresHamiltonian (lotkaVolterraField a b) x p i

/-- Position partial derivative `(∂H / ∂x^j)(x, p) = ∑_k J_{kj}(x) p_k` of `lvHamiltonian`. -/
theorem cotangentPosPartial_lvHamiltonian (x p : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    LagrangeHamilton.cotangentPosPartial (lvHamiltonian a b) x p j =
      ∑ k : Fin 3, FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x k j * p k := by
  rw [lvHamiltonian_def]
  exact LagrangeHamilton.cotangentPosPartial_leastSquaresHamiltonian
    (differentiableAt_lotkaVolterraField a b x) p j

/-- Mixed partial derivative `(∂²H / ∂x^j ∂p_i)(x, p) = J_{ij}(x)` of `lvHamiltonian`. -/
theorem cotangentMixedPartial_lvHamiltonian (x p : EuclideanSpace ℝ (Fin 3)) (j i : Fin 3) :
    LagrangeHamilton.cotangentMixedPartial (lvHamiltonian a b) x p j i =
      FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x i j := by
  rw [lvHamiltonian_def]
  exact LagrangeHamilton.cotangentMixedPartial_leastSquaresHamiltonian
    (differentiableAt_lotkaVolterraField a b x) p j i

/-- Canonical symplectic Hamiltonian vector field of the Lotka–Volterra least-squares Hamiltonian
at `(x, toDual p)`. -/
theorem hamiltonianVectorField_lvHamiltonian (x p : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
          (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
        (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) p) =
      (LagrangeHamilton.leastSquaresVelocityCoord (lotkaVolterraField a b) x p,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (WithLp.toLp 2 fun j ↦
            -LagrangeHamilton.cotangentPosPartial (lvHamiltonian a b) x p j)) := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq, lvHamiltonian_def]
  exact LagrangeHamilton.hamiltonianVectorField_leastSquares
    (differentiableAt_lotkaVolterraField a b x) p

/-- **Hamilton's Equations on `T*ℝ³` for `lvHamiltonian`.** A cotangent curve
`s ↦ (q s, toDual (p s))` solves Hamilton's equations at `t` if and only if
`q' = (1 / 2) • p + X(q)` and `p'_j = -(∂H / ∂x^j)(q, p)`. -/
theorem hasDerivAt_hamiltonianVectorField_lvHamiltonian_iff
    (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ (q s, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (p s)))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
          (q t, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (p t))) t ↔
      HasDerivAt q ((1 / 2 : ℝ) • p t + lotkaVolterraField a b (q t)) t ∧
        HasDerivAt p (WithLp.toLp 2 fun j ↦
          -LagrangeHamilton.cotangentPosPartial (lvHamiltonian a b) (q t) (p t) j) t := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq, lvHamiltonian_def]
  exact LagrangeHamilton.hasDerivAt_hamiltonianVectorField_leastSquares_iff
    (differentiableAt_lotkaVolterraField a b (q t))

/-- **Equivalence of Hamilton's Equations on `T*ℝ³` with the Euler–Lagrange Equations.** The
Legendre lift `s ↦ (q s, toDual (leastSquaresMomentum (lotkaVolterraField a b) (q s) (v s)))`
solves Hamilton's equations at `t` if and only if `q'(t) = v(t)` and `(q, v)` satisfies the Fréchet
Euler–Lagrange equation of the Lotka–Volterra least-squares Lagrangian at `t`. -/
theorem hasDerivAt_leastSquaresMomentum_lvHamiltonian_iff_eulerLagrange
    (q v : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ (q s, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) (q s) (v s))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
          (q t, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
            (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) (q t) (v t)))) t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦
            LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) (q s, u)) (v s))
          (fderiv ℝ (fun z ↦
            LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) (z, v t))
            (q t)) t := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq]
  exact LagrangeHamilton.hasDerivAt_leastSquaresMomentum_iff_eulerLagrange
    (differentiableAt_lotkaVolterraField a b (q t))

/-- Along a `C²` base curve `q` at `t`, the Legendre lift with velocity `deriv q` solves Hamilton's
equations on `T*ℝ³` at `t` if and only if `q` satisfies the coordinate Euler–Lagrange equations
`∂L / ∂x^k - (d/dt)(∂L / ∂y^k) = 0` of the Lotka–Volterra least-squares Lagrangian. -/
theorem hasDerivAt_leastSquaresMomentum_deriv_iff_eulerLagrange_coord
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ (q s, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) (q s) (deriv q s))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
          (q t, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
            (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) (q t) (deriv q t)))) t ↔
      ∀ k : Fin 3,
        LagrangeHamilton.posPartial
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)) (q t) (deriv q t) k -
        deriv (fun s ↦ LagrangeHamilton.velPartial
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
          (q s) (deriv q s) k) t = 0 := by
  have hqd : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  rw [hasDerivAt_leastSquaresMomentum_lvHamiltonian_iff_eulerLagrange, and_iff_right hqd,
    LagrangeHamilton.hasDerivAt_fderiv_leastSquaresLagrangian_iff_coord
      (differentiableAt_lotkaVolterraField a b (q t)) hq]

/-- Along a `C²` base curve `q` at `t`, the Legendre lift with velocity `deriv q` solves Hamilton's
equations on `T*ℝ³` at `t` if and only if `q` satisfies the geometric semispray ODE
`q''^k + 2 G^k(q, q') = 0`. -/
theorem hasDerivAt_leastSquaresMomentum_deriv_iff_semispray
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ (q s, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) (q s) (deriv q s))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
          (q t, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
            (LagrangeHamilton.leastSquaresMomentum (lotkaVolterraField a b) (q t) (deriv q t)))) t ↔
      ∀ k : Fin 3, deriv (deriv q) t k +
        2 * LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
          (q t) (deriv q t) k = 0 :=
  (hasDerivAt_leastSquaresMomentum_deriv_iff_eulerLagrange_coord a b hq).trans
    (LagrangeHamilton.eulerLagrange_coord_iff_semispray_leastSquaresLagrangian
      (differentiableAt_lotkaVolterraField a b (q t)) hq)

/-- **Zero-Momentum Lift of Lotka–Volterra Trajectories.** A base curve `x : ℝ → ℝ³` lifted via
`s ↦ (x s, 0)` solves Hamilton's equations on `T*ℝ³` at `t` if and only if `x` solves the vector
Lotka–Volterra ODE `HasDerivAt x (lotkaVolterraField a b (x t)) t`. -/
theorem hasDerivAt_zero_momentum_lvHamiltonian_iff
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ (x s, (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
          (x t, 0)) t ↔
      HasDerivAt x (lotkaVolterraField a b (x t)) t := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq]
  exact LagrangeHamilton.hasDerivAt_zero_momentum_hamiltonianVectorField_iff
    (differentiableAt_lotkaVolterraField a b (x t))

/-- **Zero-Momentum Lift Equivalence with the Three-Species Competitive System.** The zero-momentum
lift `s ↦ (x s, 0)` solves Hamilton's equations on `T*ℝ³` at `t` if and only if the three scalar
coordinates `x₀, x₁, x₂` satisfy the competitive Lotka–Volterra differential system at `t`. -/
theorem hasDerivAt_zero_momentum_lvHamiltonian_iff_system
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ (x s, (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
          (x t, 0)) t ↔
      HasDerivAt (fun s ↦ x s 0)
        (x t 0 * (b 0 - a 0 0 * x t 0 - a 0 1 * x t 1 - a 0 2 * x t 2)) t ∧
      HasDerivAt (fun s ↦ x s 1)
        (x t 1 * (b 1 - a 1 0 * x t 0 - a 1 1 * x t 1 - a 1 2 * x t 2)) t ∧
      HasDerivAt (fun s ↦ x s 2)
        (x t 2 * (b 2 - a 2 0 * x t 0 - a 2 1 * x t 1 - a 2 2 * x t 2)) t :=
  (hasDerivAt_zero_momentum_lvHamiltonian_iff a b x t).trans
    (hasDerivAt_lotkaVolterraField_iff a b x t)

end LeastSquaresHamiltonian

section LeastSquaresHamiltonianImpl

/-- Every integral curve `γ` of the Lotka–Volterra Hamiltonian vector field on `T*ℝ³` at `t`
projects to a solution of the Fréchet Euler–Lagrange equation of the least-squares Lagrangian with
velocity `leastSquaresVelocity (lotkaVolterraField a b) ∘ γ`. -/
theorem eulerLagrange_of_hasDerivAt_lvHamiltonian
    {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3))} {t : ℝ}
    (hγ : HasDerivAt γ (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (TauCeti.legendreHamiltonian
        (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
        (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b))) (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).1)
        (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b) (γ t)) t ∧
      TauCeti.linearLegendreMap (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
          ((γ t).1, LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b) (γ t)) = γ t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦
          LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b) ((γ s).1, u))
            (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b) (γ s)))
        (fderiv ℝ (fun y ↦ LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)
            (y, LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b) (γ t)))
          (γ t).1) t := by
  rw [leastSquaresLagrangian_lotkaVolterra_eq_norm_sq] at hγ ⊢
  exact LagrangeHamilton.eulerLagrange_of_hasDerivAt_leastSquaresHamiltonian hγ
    (differentiableAt_lotkaVolterraField a b (γ t).1)

/-- Any trajectory solving `HasDerivAt x (lotkaVolterraField a b (x t)) t` embeds via zero momentum
`(x t, 0)` as an integral curve of the Lotka–Volterra Hamiltonian vector field on `T*ℝ³`. -/
theorem hasDerivAt_zero_momentum_of_hasDerivAt_lotkaVolterraField
    {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (lotkaVolterraField a b (x t)) t) :
    HasDerivAt (fun s ↦ (x s, (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))))
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))
          (LagrangeHamilton.leastSquaresVelocity (lotkaVolterraField a b)))
        (x t, 0)) t :=
  (hasDerivAt_zero_momentum_lvHamiltonian_iff a b x t).mpr hx

end LeastSquaresHamiltonianImpl

/-! ### 2. Hamiltonian Canonical Nonlinear Connection -/

section HamiltonianNonlinearConn

/-- Canonical Hamiltonian nonlinear connection
`N_{ij}(x, p) = ∂²H / (∂x^j ∂p_i) + ∂²H / (∂x^i ∂p_j)` on `T*ℝ³` produced by `lvHamiltonian a b`. -/
noncomputable def lvHamiltonNonlinearConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  LagrangeHamilton.hamiltonianNonlinearConn (lvHamiltonian a b) x p

/-- Base-space `3 × 3` matrix `𝐍(x) = lvHamiltonNonlinearConn a b x 0` representing the
momentum-independent canonical Hamiltonian nonlinear connection of the Lotka–Volterra system. -/
noncomputable def lvHamiltonNonlinearConnMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  lvHamiltonNonlinearConn a b x 0

section NonlinearConnIdentities

variable (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonNonlinearConn`. -/
theorem lvHamiltonNonlinearConn_def :
    lvHamiltonNonlinearConn a b =
      LagrangeHamilton.hamiltonianNonlinearConn (lvHamiltonian a b) := by
  rfl

@[simp, grind =]
theorem lvHamiltonNonlinearConn_apply (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvHamiltonNonlinearConn a b x p i j =
      LagrangeHamilton.cotangentMixedPartial (lvHamiltonian a b) x p j i +
        LagrangeHamilton.cotangentMixedPartial (lvHamiltonian a b) x p i j := by
  rw [lvHamiltonNonlinearConn_def, LagrangeHamilton.hamiltonianNonlinearConn_apply]

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix`. -/
theorem lvHamiltonNonlinearConnMatrix_def :
    lvHamiltonNonlinearConnMatrix a b x = lvHamiltonNonlinearConn a b x 0 := by
  rfl

@[simp, grind =]
theorem lvHamiltonNonlinearConnMatrix_apply (i j : Fin 3) :
    lvHamiltonNonlinearConnMatrix a b x i j =
      LagrangeHamilton.cotangentMixedPartial (lvHamiltonian a b) x 0 j i +
        LagrangeHamilton.cotangentMixedPartial (lvHamiltonian a b) x 0 i j := by
  rw [lvHamiltonNonlinearConnMatrix_def, lvHamiltonNonlinearConn_apply]

/-- At every cotangent point `(x, p)`, `lvHamiltonNonlinearConn a b x p` equals `J(x) + J(x)ᵀ`. -/
theorem lvHamiltonNonlinearConn_eq_add_transpose (p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonNonlinearConn a b x p =
      FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x +
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ := by
  rw [lvHamiltonNonlinearConn_def, lvHamiltonian_def]
  exact LagrangeHamilton.hamiltonianNonlinearConn_leastSquaresHamiltonian
    (differentiableAt_lotkaVolterraField a b x) p

/-- **Matrix Formula `𝐍 = J + Jᵀ`.** The Lotka–Volterra Hamiltonian canonical nonlinear connection
matrix equals the symmetrized Jacobian `J(x) + J(x)ᵀ` of `lotkaVolterraField a b`. -/
theorem lvHamiltonNonlinearConnMatrix_eq_add_transpose :
    lvHamiltonNonlinearConnMatrix a b x =
      FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x +
        (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) x)ᵀ := by
  rw [lvHamiltonNonlinearConnMatrix_def, lvHamiltonNonlinearConn_eq_add_transpose]

/-- Momentum independence: `lvHamiltonNonlinearConn a b x p` coincides with
`lvHamiltonNonlinearConnMatrix a b x` for every fiber covector `p`. -/
theorem lvHamiltonNonlinearConn_eq_matrix (p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonNonlinearConn a b x p = lvHamiltonNonlinearConnMatrix a b x := by
  rw [lvHamiltonNonlinearConn_eq_add_transpose, lvHamiltonNonlinearConnMatrix_eq_add_transpose]

/-- Symmetry of the Lotka–Volterra Hamiltonian canonical nonlinear connection matrix `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_isSymm : (lvHamiltonNonlinearConnMatrix a b x).IsSymm := by
  rw [lvHamiltonNonlinearConnMatrix_def, lvHamiltonNonlinearConn_def]
  exact LagrangeHamilton.hamiltonianNonlinearConn_isSymm (lvHamiltonian a b) x 0

/-- Transposing `lvHamiltonNonlinearConnMatrix a b x` leaves it unchanged. -/
theorem transpose_lvHamiltonNonlinearConnMatrix :
    (lvHamiltonNonlinearConnMatrix a b x)ᵀ = lvHamiltonNonlinearConnMatrix a b x :=
  (lvHamiltonNonlinearConnMatrix_isSymm a b x).eq

/-- Entrywise symmetry `N_{ji}(x) = N_{ij}(x)` of `lvHamiltonNonlinearConnMatrix`. -/
theorem lvHamiltonNonlinearConnMatrix_symm_apply (i j : Fin 3) :
    lvHamiltonNonlinearConnMatrix a b x j i = lvHamiltonNonlinearConnMatrix a b x i j := by
  have h := congrFun (congrFun (transpose_lvHamiltonNonlinearConnMatrix a b x) i) j
  rwa [Matrix.transpose_apply] at h

/-- General diagonal entry `N_{ii}(x) = 2 * (b_i - a_{ii} x_i - ∑_m a_{im} x_m)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_diag (i : Fin 3) :
    lvHamiltonNonlinearConnMatrix a b x i i =
      2 * (b i - a i i * x i - ∑ m : Fin 3, a i m * x m) := by
  rw [lvHamiltonNonlinearConnMatrix_eq_add_transpose, Matrix.add_apply, Matrix.transpose_apply,
    jacobianMatrix_lotkaVolterraField_diag]; ring

/-- General off-diagonal entry `N_{ij}(x) = -(a_{ij} x_i + a_{ji} x_j)` (`i ≠ j`) of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_of_ne {i j : Fin 3} (hij : i ≠ j) :
    lvHamiltonNonlinearConnMatrix a b x i j = -(a i j * x i + a j i * x j) := by
  rw [lvHamiltonNonlinearConnMatrix_eq_add_transpose, Matrix.add_apply, Matrix.transpose_apply,
    jacobianMatrix_lotkaVolterraField_of_ne a b x hij,
    jacobianMatrix_lotkaVolterraField_of_ne a b x (Ne.symm hij)]; ring

/-- Explicit `(0, 0)` diagonal entry `N₁₁ = 2 (b₁ - 2 a₁₁ x₁ - a₁₂ x₂ - a₁₃ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_zero_zero :
    lvHamiltonNonlinearConnMatrix a b x 0 0 =
      2 * (b 0 - 2 * a 0 0 * x 0 - a 0 1 * x 1 - a 0 2 * x 2) := by
  rw [lvHamiltonNonlinearConnMatrix_diag, Fin.sum_univ_three]; ring

/-- Explicit `(1, 1)` diagonal entry `N₂₂ = 2 (b₂ - a₂₁ x₁ - 2 a₂₂ x₂ - a₂₃ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_one_one :
    lvHamiltonNonlinearConnMatrix a b x 1 1 =
      2 * (b 1 - a 1 0 * x 0 - 2 * a 1 1 * x 1 - a 1 2 * x 2) := by
  rw [lvHamiltonNonlinearConnMatrix_diag, Fin.sum_univ_three]; ring

/-- Explicit `(2, 2)` diagonal entry `N₃₃ = 2 (b₃ - a₃₁ x₁ - a₃₂ x₂ - 2 a₃₃ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_two_two :
    lvHamiltonNonlinearConnMatrix a b x 2 2 =
      2 * (b 2 - a 2 0 * x 0 - a 2 1 * x 1 - 2 * a 2 2 * x 2) := by
  rw [lvHamiltonNonlinearConnMatrix_diag, Fin.sum_univ_three]; ring

/-- Explicit `(0, 1)` off-diagonal entry `N₁₂ = -(a₁₂ x₁ + a₂₁ x₂)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_zero_one :
    lvHamiltonNonlinearConnMatrix a b x 0 1 = -(a 0 1 * x 0 + a 1 0 * x 1) :=
  lvHamiltonNonlinearConnMatrix_of_ne a b x (by decide)

/-- Explicit `(1, 0)` off-diagonal entry `N₂₁ = -(a₁₂ x₁ + a₂₁ x₂)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_one_zero :
    lvHamiltonNonlinearConnMatrix a b x 1 0 = -(a 0 1 * x 0 + a 1 0 * x 1) := by
  rw [lvHamiltonNonlinearConnMatrix_symm_apply, lvHamiltonNonlinearConnMatrix_zero_one]

/-- Explicit `(0, 2)` off-diagonal entry `N₁₃ = -(a₁₃ x₁ + a₃₁ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_zero_two :
    lvHamiltonNonlinearConnMatrix a b x 0 2 = -(a 0 2 * x 0 + a 2 0 * x 2) :=
  lvHamiltonNonlinearConnMatrix_of_ne a b x (by decide)

/-- Explicit `(2, 0)` off-diagonal entry `N₃₁ = -(a₁₃ x₁ + a₃₁ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_two_zero :
    lvHamiltonNonlinearConnMatrix a b x 2 0 = -(a 0 2 * x 0 + a 2 0 * x 2) := by
  rw [lvHamiltonNonlinearConnMatrix_symm_apply, lvHamiltonNonlinearConnMatrix_zero_two]

/-- Explicit `(1, 2)` off-diagonal entry `N₂₃ = -(a₂₃ x₂ + a₃₂ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_one_two :
    lvHamiltonNonlinearConnMatrix a b x 1 2 = -(a 1 2 * x 1 + a 2 1 * x 2) :=
  lvHamiltonNonlinearConnMatrix_of_ne a b x (by decide)

/-- Explicit `(2, 1)` off-diagonal entry `N₃₂ = -(a₂₃ x₂ + a₃₂ x₃)` of `𝐍(x)`. -/
theorem lvHamiltonNonlinearConnMatrix_two_one :
    lvHamiltonNonlinearConnMatrix a b x 2 1 = -(a 1 2 * x 1 + a 2 1 * x 2) := by
  rw [lvHamiltonNonlinearConnMatrix_symm_apply, lvHamiltonNonlinearConnMatrix_one_two]

end NonlinearConnIdentities

/-- Strict negativity of all six off-diagonal entries of `lvHamiltonNonlinearConnMatrix a b x` for
every strictly positive interaction matrix `∀ i j, 0 < a i j`, any growth vector `b`, and every
strictly positive population state `x ∈ posOctant`. -/
theorem lvHamiltonNonlinearConnMatrix_offDiag_neg {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (ha : ∀ i j, 0 < a i j) (hx : x ∈ posOctant)
    {i j : Fin 3} (hij : i ≠ j) : lvHamiltonNonlinearConnMatrix a b x i j < 0 := by
  rw [mem_posOctant_iff] at hx
  rw [lvHamiltonNonlinearConnMatrix_of_ne a b x hij]
  exact neg_lt_zero.mpr (add_pos (mul_pos (ha i j) (hx i)) (mul_pos (ha j i) (hx j)))

/-- Universal off-diagonal sign refutation: for every strictly positive interaction matrix
`∀ i j, 0 < a i j`, any growth vector `b` (in particular any `b` with `∀ i, 0 < b i`), and every
strictly positive population state `x ∈ posOctant`, every off-diagonal entry `(i, j)` (`i ≠ j`) of
`lvHamiltonNonlinearConnMatrix a b x` is strictly unequal to `a i j * x i + a j i * x j`. -/
theorem lvHamiltonNonlinearConnMatrix_offDiag_ne_paper {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (ha : ∀ i j, 0 < a i j) (hx : x ∈ posOctant)
    {i j : Fin 3} (hij : i ≠ j) :
    lvHamiltonNonlinearConnMatrix a b x i j ≠ a i j * x i + a j i * x j := by
  have hneg := lvHamiltonNonlinearConnMatrix_offDiag_neg b ha hx hij
  rw [mem_posOctant_iff] at hx
  exact (hneg.trans (add_pos (mul_pos (ha i j) (hx i)) (mul_pos (ha j i) (hx j)))).ne

/-- Non-vanishing of `lvHamiltonNonlinearConnMatrix a b x` across the open positive octant whenever
`∀ i j, 0 < a i j`. -/
theorem lvHamiltonNonlinearConnMatrix_ne_zero {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (ha : ∀ i j, 0 < a i j) (hx : x ∈ posOctant) :
    lvHamiltonNonlinearConnMatrix a b x ≠ 0 := by
  intro h0
  have h01 := congrFun (congrFun h0 0) 1
  rw [Matrix.zero_apply] at h01
  exact (lvHamiltonNonlinearConnMatrix_offDiag_neg b ha hx (by decide)).ne h01

/-- Concrete intended-domain counterexample on `(asymmMatrix, asymmGrowth, coexistencePt)`: every
off-diagonal entry of `lvHamiltonNonlinearConnMatrix asymmMatrix asymmGrowth coexistencePt` is `-3`,
strictly negative and unequal to `asymmMatrix i j * coexistencePt i + asymmMatrix j i *
coexistencePt j = 3`. -/
theorem lvHamiltonNonlinearConnMatrix_asymmMatrix_coexistencePt_offDiag
    {i j : Fin 3} (hij : i ≠ j) :
    lvHamiltonNonlinearConnMatrix asymmMatrix asymmGrowth coexistencePt i j < 0 ∧
      lvHamiltonNonlinearConnMatrix asymmMatrix asymmGrowth coexistencePt i j ≠
        asymmMatrix i j * coexistencePt i + asymmMatrix j i * coexistencePt j :=
  ⟨lvHamiltonNonlinearConnMatrix_offDiag_neg asymmGrowth asymmMatrix_pos coexistencePt_mem_posOctant
      hij,
    lvHamiltonNonlinearConnMatrix_offDiag_ne_paper asymmGrowth asymmMatrix_pos
      coexistencePt_mem_posOctant hij⟩

/-- Existential intended-domain counterexample witnessing strictly positive Lotka–Volterra
parameters `a`, `b` (`∀ i j, 0 < a i j`, `∀ i, 0 < b i`) and a strictly positive coexistence
equilibrium `x ∈ posOctant` (`lotkaVolterraField a b x = 0`) at which all six off-diagonal entries
of `lvHamiltonNonlinearConnMatrix a b x` are strictly negative and unequal to
`a i j * x i + a j i * x j`. -/
theorem exists_pos_lvHamiltonNonlinearConnMatrix_sign_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧ x ∈ posOctant ∧ lotkaVolterraField a b x = 0 ∧
      (∀ i j : Fin 3, i ≠ j → lvHamiltonNonlinearConnMatrix a b x i j < 0) ∧
      (∀ i j : Fin 3, i ≠ j →
        lvHamiltonNonlinearConnMatrix a b x i j ≠ a i j * x i + a j i * x j) :=
  ⟨asymmMatrix, asymmGrowth, coexistencePt, asymmMatrix_pos, asymmGrowth_pos,
    coexistencePt_mem_posOctant, lotkaVolterraField_asymmMatrix_coexistencePt,
    fun _ _ hij ↦ lvHamiltonNonlinearConnMatrix_offDiag_neg asymmGrowth asymmMatrix_pos
      coexistencePt_mem_posOctant hij,
    fun _ _ hij ↦ lvHamiltonNonlinearConnMatrix_offDiag_ne_paper asymmGrowth asymmMatrix_pos
      coexistencePt_mem_posOctant hij⟩

end HamiltonianNonlinearConn

/-! ### 3. Hamiltonian Canonical Cartan d-Torsion Skew-Symmetric Matrices -/

section HamiltonianDTorsion

/-- The `k`-th Hamiltonian Cartan `d`-torsion matrix `R_k(x, p) = (δ*N_{ki}/δx^j - δ*N_{kj}/δx^i)`
on `T*ℝ³` produced by the Lotka–Volterra nonlinear connection `lvHamiltonNonlinearConn a b`. -/
noncomputable def lvHamiltonDTorsion (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LagrangeHamilton.hamiltonianDTorsion (lvHamiltonNonlinearConn a b) x p k

/-- Base-space `3 × 3` matrix `𝐑_k(x) = lvHamiltonDTorsion a b x 0 k` representing the
momentum-independent `k`-th Hamiltonian Cartan `d`-torsion matrix of the Lotka–Volterra system. -/
noncomputable def lvHamiltonDTorsionMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  lvHamiltonDTorsion a b x 0 k

section DTorsionIdentities

variable (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonDTorsion`. -/
theorem lvHamiltonDTorsion_def (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvHamiltonDTorsion a b x p k =
      LagrangeHamilton.hamiltonianDTorsion (lvHamiltonNonlinearConn a b) x p k := by
  rfl

@[simp, grind =]
theorem lvHamiltonDTorsion_apply (p : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    lvHamiltonDTorsion a b x p k i j =
      LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ lvHamiltonNonlinearConn a b q.1 q.2 k i) x p j -
        LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ lvHamiltonNonlinearConn a b q.1 q.2 k j) x p i := by
  rw [lvHamiltonDTorsion_def, LagrangeHamilton.hamiltonianDTorsion_apply]

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix`. -/
theorem lvHamiltonDTorsionMatrix_def (k : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k = lvHamiltonDTorsion a b x 0 k := by
  rfl

@[simp, grind =]
theorem lvHamiltonDTorsionMatrix_apply (k i j : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k i j =
      LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ lvHamiltonNonlinearConn a b q.1 q.2 k i) x 0 j -
        LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ lvHamiltonNonlinearConn a b q.1 q.2 k j) x 0 i := by
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_apply]

/-- Second-partial formula for `lvHamiltonDTorsion a b x p k i j` at arbitrary `(x, p)`. -/
theorem lvHamiltonDTorsion_eq_partialDeriv2_sub (p : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    lvHamiltonDTorsion a b x p k i j =
      FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x i k j -
        FinslerGeometry.partialDeriv2 (lotkaVolterraField a b) x j k i := by
  rw [lvHamiltonDTorsion_def, lvHamiltonNonlinearConn_def, lvHamiltonian_def]
  exact LagrangeHamilton.hamiltonianDTorsion_leastSquaresHamiltonian_apply
    (contDiffAt_lotkaVolterraField a b x) p k i j

/-- Momentum independence: `lvHamiltonDTorsion a b x p k` equals `lvHamiltonDTorsionMatrix a b x k`
for every fiber covector `p`. -/
theorem lvHamiltonDTorsion_eq_matrix (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvHamiltonDTorsion a b x p k = lvHamiltonDTorsionMatrix a b x k := by
  ext i j
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_eq_partialDeriv2_sub,
    lvHamiltonDTorsion_eq_partialDeriv2_sub]

/-- **Jacobian-Curl Derivative Formula (`𝐑_k = ∂_k (J - Jᵀ)`).** The `k`-th Hamiltonian Cartan
`d`-torsion matrix of the Lotka–Volterra system equals the `k`-th coordinate partial derivative of
the skew-symmetric Jacobian difference `J - Jᵀ`. -/
theorem lvHamiltonDTorsionMatrix_eq_partialDeriv_sub_transpose (k : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k =
      Matrix.of fun i j ↦ FinslerGeometry.partialDeriv
        (fun z ↦ (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z -
          (FinslerGeometry.jacobianMatrix (lotkaVolterraField a b) z)ᵀ) i j) x k := by
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_def, lvHamiltonNonlinearConn_def,
    lvHamiltonian_def]
  exact LagrangeHamilton.hamiltonianDTorsion_leastSquaresHamiltonian
    (contDiffAt_lotkaVolterraField a b x) 0 k

/-- Skew-symmetry `(𝐑_k)ᵀ = -𝐑_k` of every Lotka–Volterra Hamiltonian Cartan `d`-torsion matrix. -/
theorem transpose_lvHamiltonDTorsionMatrix (k : Fin 3) :
    (lvHamiltonDTorsionMatrix a b x k)ᵀ = -lvHamiltonDTorsionMatrix a b x k := by
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_def]
  exact LagrangeHamilton.transpose_hamiltonianDTorsion (lvHamiltonNonlinearConn a b) x 0 k

/-- Swapping `(i, j)` negates `lvHamiltonDTorsionMatrix a b x k i j`. -/
theorem lvHamiltonDTorsionMatrix_swap (k i j : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k j i = -lvHamiltonDTorsionMatrix a b x k i j := by
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_def]
  exact LagrangeHamilton.hamiltonianDTorsion_swap (lvHamiltonNonlinearConn a b) x 0 k i j

/-- Every diagonal entry `(i, i)` of `lvHamiltonDTorsionMatrix a b x k` vanishes. -/
theorem lvHamiltonDTorsionMatrix_diag (k i : Fin 3) : lvHamiltonDTorsionMatrix a b x k i i = 0 := by
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_def]
  exact LagrangeHamilton.hamiltonianDTorsion_diag (lvHamiltonNonlinearConn a b) x 0 k i

/-- **Relation to the Lagrangian Nonlinear Connection Derivative (`𝐑_k = -2 ∂_k N`).** The `k`-th
Hamiltonian Cartan `d`-torsion matrix equals `-2` times the `k`-th spatial partial derivative of the
Lotka–Volterra Lagrangian canonical nonlinear connection matrix. -/
theorem lvHamiltonDTorsionMatrix_eq_neg_two_partialDeriv_lagrangianNonlinearConn (k : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k =
      (-2 : ℝ) • Matrix.of fun i j ↦ FinslerGeometry.partialDeriv
        (fun z ↦ LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))) z 0 i j) x k := by
  ext i j
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_eq_partialDeriv2_sub, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul,
    LagrangeHamilton.partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian
      (contDiffAt_lotkaVolterraField a b x) 0 i j k,
    partialDeriv2_lotkaVolterraField_symm a b x i k j,
    partialDeriv2_lotkaVolterraField_symm a b x j k i]; ring

/-- **Contravariant-Slice Relation to Lagrangian Cartan `d`-Torsion.** Entrywise,
`lvHamiltonDTorsionMatrix a b x k i j = -2 * R^k_{ji}(x, 0)`, where `R` is the Lagrangian Cartan
`d`-torsion of the Lotka–Volterra least-squares Lagrangian. -/
theorem lvHamiltonDTorsionMatrix_apply_eq_neg_two_lagrangianDTorsion (k i j : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k i j =
      -2 * LagrangeHamilton.lagrangianDTorsion
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b)))) x 0 k j i := by
  rw [LagrangeHamilton.lagrangianDTorsion_leastSquaresLagrangian_eq_partialDeriv
      (contDiffAt_lotkaVolterraField a b x) 0 i j k,
    lvHamiltonDTorsionMatrix_eq_neg_two_partialDeriv_lagrangianNonlinearConn,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Exact closed-form constant formula for every entry `(i, j)` of
`lvHamiltonDTorsionMatrix a b x k` across all `k, i, j : Fin 3`:
`(𝐑_k)_{ij} = (if j = k then a j i else 0) - (if i = k then a i j else 0)`. -/
theorem lvHamiltonDTorsionMatrix_entry (k i j : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k i j =
      (if j = k then a j i else 0) - (if i = k then a i j else 0) := by
  rw [lvHamiltonDTorsionMatrix_def, lvHamiltonDTorsion_eq_partialDeriv2_sub,
    partialDeriv2_lotkaVolterraField, partialDeriv2_lotkaVolterraField]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]; ring

/-- Explicit constant `3 × 3` skew-symmetric matrix formula for `lvHamiltonDTorsionMatrix a b x 0`
(`𝐑₁`, corresponding to species index `k = 0`). -/
theorem lvHamiltonDTorsionMatrix_zero :
    lvHamiltonDTorsionMatrix a b x 0 =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | ⟨0, _⟩, ⟨1, _⟩ => -a 0 1 | ⟨0, _⟩, ⟨2, _⟩ => -a 0 2
        | ⟨1, _⟩, ⟨0, _⟩ => a 0 1 | ⟨2, _⟩, ⟨0, _⟩ => a 0 2 | _, _ => 0 := by
  ext i j; rw [lvHamiltonDTorsionMatrix_entry, Matrix.of_apply]; revert i j
  rw [forall_fin_three_ham]; refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three_ham] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.reduceEq, ↓reduceIte, sub_self, sub_zero, zero_sub] <;>
    rfl

/-- Explicit constant `3 × 3` skew-symmetric matrix formula for `lvHamiltonDTorsionMatrix a b x 1`
(`𝐑₂`, corresponding to species index `k = 1`). -/
theorem lvHamiltonDTorsionMatrix_one :
    lvHamiltonDTorsionMatrix a b x 1 =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | ⟨0, _⟩, ⟨1, _⟩ => a 1 0 | ⟨1, _⟩, ⟨0, _⟩ => -a 1 0
        | ⟨1, _⟩, ⟨2, _⟩ => -a 1 2 | ⟨2, _⟩, ⟨1, _⟩ => a 1 2 | _, _ => 0 := by
  ext i j; rw [lvHamiltonDTorsionMatrix_entry, Matrix.of_apply]; revert i j
  rw [forall_fin_three_ham]; refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three_ham] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.reduceEq, ↓reduceIte, sub_self, sub_zero, zero_sub] <;>
    rfl

/-- Explicit constant `3 × 3` skew-symmetric matrix formula for `lvHamiltonDTorsionMatrix a b x 2`
(`𝐑₃`, corresponding to species index `k = 2`). -/
theorem lvHamiltonDTorsionMatrix_two :
    lvHamiltonDTorsionMatrix a b x 2 =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | ⟨0, _⟩, ⟨2, _⟩ => a 2 0 | ⟨1, _⟩, ⟨2, _⟩ => a 2 1
        | ⟨2, _⟩, ⟨0, _⟩ => -a 2 0 | ⟨2, _⟩, ⟨1, _⟩ => -a 2 1 | _, _ => 0 := by
  ext i j; rw [lvHamiltonDTorsionMatrix_entry, Matrix.of_apply]; revert i j
  rw [forall_fin_three_ham]; refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three_ham] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.reduceEq, ↓reduceIte, sub_self, sub_zero, zero_sub] <;>
    rfl

/-- Explicit `(0, 1)` entry `-a 0 1` of `lvHamiltonDTorsionMatrix a b x 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_zero_one : lvHamiltonDTorsionMatrix a b x 0 0 1 = -a 0 1 := by
  rw [lvHamiltonDTorsionMatrix_zero]; rfl

/-- Explicit `(0, 2)` entry `-a 0 2` of `lvHamiltonDTorsionMatrix a b x 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_zero_two : lvHamiltonDTorsionMatrix a b x 0 0 2 = -a 0 2 := by
  rw [lvHamiltonDTorsionMatrix_zero]; rfl

/-- Explicit `(1, 0)` entry `a 0 1` of `lvHamiltonDTorsionMatrix a b x 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_one_zero : lvHamiltonDTorsionMatrix a b x 0 1 0 = a 0 1 := by
  rw [lvHamiltonDTorsionMatrix_zero]; rfl

/-- Explicit `(2, 0)` entry `a 0 2` of `lvHamiltonDTorsionMatrix a b x 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_two_zero : lvHamiltonDTorsionMatrix a b x 0 2 0 = a 0 2 := by
  rw [lvHamiltonDTorsionMatrix_zero]; rfl

/-- Explicit `(1, 2)` entry `0` of `lvHamiltonDTorsionMatrix a b x 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_one_two : lvHamiltonDTorsionMatrix a b x 0 1 2 = 0 := by
  rw [lvHamiltonDTorsionMatrix_zero]; rfl

/-- Explicit `(2, 1)` entry `0` of `lvHamiltonDTorsionMatrix a b x 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_two_one : lvHamiltonDTorsionMatrix a b x 0 2 1 = 0 := by
  rw [lvHamiltonDTorsionMatrix_zero]; rfl

/-- Explicit `(0, 1)` entry `a 1 0` of `lvHamiltonDTorsionMatrix a b x 1`. -/
theorem lvHamiltonDTorsionMatrix_one_zero_one : lvHamiltonDTorsionMatrix a b x 1 0 1 = a 1 0 := by
  rw [lvHamiltonDTorsionMatrix_one]; rfl

/-- Explicit `(1, 0)` entry `-a 1 0` of `lvHamiltonDTorsionMatrix a b x 1`. -/
theorem lvHamiltonDTorsionMatrix_one_one_zero : lvHamiltonDTorsionMatrix a b x 1 1 0 = -a 1 0 := by
  rw [lvHamiltonDTorsionMatrix_one]; rfl

/-- Explicit `(1, 2)` entry `-a 1 2` of `lvHamiltonDTorsionMatrix a b x 1`. -/
theorem lvHamiltonDTorsionMatrix_one_one_two : lvHamiltonDTorsionMatrix a b x 1 1 2 = -a 1 2 := by
  rw [lvHamiltonDTorsionMatrix_one]; rfl

/-- Explicit `(2, 1)` entry `a 1 2` of `lvHamiltonDTorsionMatrix a b x 1`. -/
theorem lvHamiltonDTorsionMatrix_one_two_one : lvHamiltonDTorsionMatrix a b x 1 2 1 = a 1 2 := by
  rw [lvHamiltonDTorsionMatrix_one]; rfl

/-- Explicit `(0, 2)` entry `0` of `lvHamiltonDTorsionMatrix a b x 1`. -/
theorem lvHamiltonDTorsionMatrix_one_zero_two : lvHamiltonDTorsionMatrix a b x 1 0 2 = 0 := by
  rw [lvHamiltonDTorsionMatrix_one]; rfl

/-- Explicit `(2, 0)` entry `0` of `lvHamiltonDTorsionMatrix a b x 1`. -/
theorem lvHamiltonDTorsionMatrix_one_two_zero : lvHamiltonDTorsionMatrix a b x 1 2 0 = 0 := by
  rw [lvHamiltonDTorsionMatrix_one]; rfl

/-- Explicit `(0, 2)` entry `a 2 0` of `lvHamiltonDTorsionMatrix a b x 2`. -/
theorem lvHamiltonDTorsionMatrix_two_zero_two : lvHamiltonDTorsionMatrix a b x 2 0 2 = a 2 0 := by
  rw [lvHamiltonDTorsionMatrix_two]; rfl

/-- Explicit `(1, 2)` entry `a 2 1` of `lvHamiltonDTorsionMatrix a b x 2`. -/
theorem lvHamiltonDTorsionMatrix_two_one_two : lvHamiltonDTorsionMatrix a b x 2 1 2 = a 2 1 := by
  rw [lvHamiltonDTorsionMatrix_two]; rfl

/-- Explicit `(2, 0)` entry `-a 2 0` of `lvHamiltonDTorsionMatrix a b x 2`. -/
theorem lvHamiltonDTorsionMatrix_two_two_zero : lvHamiltonDTorsionMatrix a b x 2 2 0 = -a 2 0 := by
  rw [lvHamiltonDTorsionMatrix_two]; rfl

/-- Explicit `(2, 1)` entry `-a 2 1` of `lvHamiltonDTorsionMatrix a b x 2`. -/
theorem lvHamiltonDTorsionMatrix_two_two_one : lvHamiltonDTorsionMatrix a b x 2 2 1 = -a 2 1 := by
  rw [lvHamiltonDTorsionMatrix_two]; rfl

/-- Explicit `(0, 1)` entry `0` of `lvHamiltonDTorsionMatrix a b x 2`. -/
theorem lvHamiltonDTorsionMatrix_two_zero_one : lvHamiltonDTorsionMatrix a b x 2 0 1 = 0 := by
  rw [lvHamiltonDTorsionMatrix_two]; rfl

/-- Explicit `(1, 0)` entry `0` of `lvHamiltonDTorsionMatrix a b x 2`. -/
theorem lvHamiltonDTorsionMatrix_two_one_zero : lvHamiltonDTorsionMatrix a b x 2 1 0 = 0 := by
  rw [lvHamiltonDTorsionMatrix_two]; rfl

end DTorsionIdentities

/-- Spatial constancy: `lvHamiltonDTorsionMatrix a b x k` is independent of both `x` and `b`,
depending solely on the competition matrix `a`. -/
theorem lvHamiltonDTorsionMatrix_indep_pos (a : Matrix (Fin 3) (Fin 3) ℝ) (b₁ b₂ : Fin 3 → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvHamiltonDTorsionMatrix a b₁ x₁ k = lvHamiltonDTorsionMatrix a b₂ x₂ k := by
  ext i j; rw [lvHamiltonDTorsionMatrix_entry, lvHamiltonDTorsionMatrix_entry]

/-- Non-vanishing of all three Hamiltonian Cartan `d`-torsion matrices `𝐑₀, 𝐑₁, 𝐑₂` whenever the
interaction matrix satisfies `∀ i j, 0 < a i j`. -/
theorem lvHamiltonDTorsionMatrix_ne_zero {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ha : ∀ i j, 0 < a i j) (k : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k ≠ 0 := by
  revert k; rw [forall_fin_three_ham]; refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h := congrFun (congrFun h0 1) 0
    rw [lvHamiltonDTorsionMatrix_zero_one_zero, Matrix.zero_apply] at h; exact (ha 0 1).ne' h
  · have h := congrFun (congrFun h1 0) 1
    rw [lvHamiltonDTorsionMatrix_one_zero_one, Matrix.zero_apply] at h; exact (ha 1 0).ne' h
  · have h := congrFun (congrFun h2 0) 2
    rw [lvHamiltonDTorsionMatrix_two_zero_two, Matrix.zero_apply] at h; exact (ha 2 0).ne' h

/-- Universal refutation of the fixed-third-index Lagrangian `d`-torsion formula at `k = 0`: for
every strictly positive interaction matrix `∀ i j, 0 < a i j`, any growth vector `b`, and any state
`x`, `lvHamiltonDTorsionMatrix a b x 0` is distinct from `-2` times `(i, j) ↦ R^i_{j0}(x, 0)`
(at `(1, 0)`, the LHS equals `a 0 1 > 0` while `R^1_{00}(x, 0) = 0`). -/
theorem lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ha : ∀ i j, 0 < a i j) :
    lvHamiltonDTorsionMatrix a b x 0 ≠
      (-2 : ℝ) • Matrix.of fun i j ↦
        LagrangeHamilton.lagrangianDTorsion
          (LagrangeHamilton.lagrangianNonlinearConn
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))))
          x 0 i j 0 := by
  intro heq
  have h10 := congrFun (congrFun heq 1) 0
  rw [lvHamiltonDTorsionMatrix_zero_one_zero, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    LagrangeHamilton.lagrangianDTorsion_self, mul_zero] at h10
  exact (ha 0 1).ne' h10

/-- Universal refutation of the fixed-third-index Lagrangian `d`-torsion formula across all three
indices `k = 0, 1, 2` whenever `∀ i j, 0 < a i j`. -/
theorem lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index_all {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ha : ∀ i j, 0 < a i j) (k : Fin 3) :
    lvHamiltonDTorsionMatrix a b x k ≠
      (-2 : ℝ) • Matrix.of fun i j ↦
        LagrangeHamilton.lagrangianDTorsion
          (LagrangeHamilton.lagrangianNonlinearConn
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))))
          x 0 i j k := by
  revert k; rw [forall_fin_three_ham]
  refine ⟨lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index b x ha, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h01 := congrFun (congrFun h1 0) 1
    rw [lvHamiltonDTorsionMatrix_one_zero_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      LagrangeHamilton.lagrangianDTorsion_self, mul_zero] at h01
    exact (ha 1 0).ne' h01
  · have h02 := congrFun (congrFun h2 0) 2
    rw [lvHamiltonDTorsionMatrix_two_zero_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      LagrangeHamilton.lagrangianDTorsion_self, mul_zero] at h02
    exact (ha 2 0).ne' h02

/-- Sign refutation against `-2` times the sign-flipped matrix
`-(1 / 2) * [[0, a₁₂, a₁₃], [-a₁₂, 0, 0], [-a₁₃, 0, 0]]`: for every strictly positive interaction
matrix `∀ i j, 0 < a i j`, `lvHamiltonDTorsionMatrix a b x 0` has `(0, 1)` entry `-a 0 1 < 0`,
whereas `-2` times that displayed matrix has `(0, 1)` entry `+a 0 1 > 0`. -/
theorem lvHamiltonDTorsionMatrix_zero_ne_neg_two_displayed {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ha : ∀ i j, 0 < a i j) :
    lvHamiltonDTorsionMatrix a b x 0 ≠
      (-2 : ℝ) • (-(1 / 2 : ℝ) • Matrix.of fun i j : Fin 3 ↦ match i, j with
        | ⟨0, _⟩, ⟨1, _⟩ => a 0 1 | ⟨0, _⟩, ⟨2, _⟩ => a 0 2
        | ⟨1, _⟩, ⟨0, _⟩ => -a 0 1 | ⟨2, _⟩, ⟨0, _⟩ => -a 0 2 | _, _ => 0) := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  rw [lvHamiltonDTorsionMatrix_zero_zero_one, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, smul_eq_mul] at h01
  change -a 0 1 = -2 * (-(1 / 2) * a 0 1) at h01
  linarith [ha 0 1]

/-- Existential intended-domain counterexample on `(asymmMatrix, asymmGrowth, coexistencePt)`
witnessing strictly positive Lotka–Volterra parameters `a`, `b` (`∀ i j, 0 < a i j`,
`∀ i, 0 < b i`) and a strictly positive coexistence equilibrium `x ∈ posOctant`
(`lotkaVolterraField a b x = 0`) at which `lvHamiltonDTorsionMatrix a b x k` differs from the
fixed-third-index matrix `(-2) • (i, j) ↦ R^i_{jk}(x, 0)` for every `k : Fin 3` and differs at
`k = 0` from `-2` times `-(1 / 2) * [[0, a₁₂, a₁₃], [-a₁₂, 0, 0], [-a₁₃, 0, 0]]`. -/
theorem exists_pos_lvHamiltonDTorsionMatrix_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧ x ∈ posOctant ∧ lotkaVolterraField a b x = 0 ∧
      (∀ k : Fin 3,
        lvHamiltonDTorsionMatrix a b x k ≠
          (-2 : ℝ) • Matrix.of fun i j ↦
            LagrangeHamilton.lagrangianDTorsion
              (LagrangeHamilton.lagrangianNonlinearConn
                (LagrangeHamilton.lagrangianSemispray
                  (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))))
              x 0 i j k) ∧
      lvHamiltonDTorsionMatrix a b x 0 ≠
        (-2 : ℝ) • (-(1 / 2 : ℝ) • Matrix.of fun i j : Fin 3 ↦ match i, j with
          | ⟨0, _⟩, ⟨1, _⟩ => a 0 1 | ⟨0, _⟩, ⟨2, _⟩ => a 0 2
          | ⟨1, _⟩, ⟨0, _⟩ => -a 0 1 | ⟨2, _⟩, ⟨0, _⟩ => -a 0 2 | _, _ => 0) :=
  ⟨asymmMatrix, asymmGrowth, coexistencePt, asymmMatrix_pos, asymmGrowth_pos,
    coexistencePt_mem_posOctant, lotkaVolterraField_asymmMatrix_coexistencePt,
    lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index_all asymmGrowth coexistencePt
      asymmMatrix_pos,
    lvHamiltonDTorsionMatrix_zero_ne_neg_two_displayed asymmGrowth coexistencePt asymmMatrix_pos⟩

end HamiltonianDTorsion

/-! ### 4. Fundamental Hamiltonian Metric Tensor and Canonical Cartan Linear Connection -/

section CanonicalHamiltonCartanConnection

/-- Fundamental Hamiltonian metric tensor
`g^{ij}(x, p) = (1 / 2) ∂²H / (∂p_i ∂p_j)(x, p)` on `T*ℝ³` produced by
`Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
noncomputable def lvHamiltonMetricMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      FinslerGeometry.partialDeriv
        (fun q ↦ LagrangeHamilton.cotangentMomPartial (lvHamiltonian a b) x q i) p j

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix`. -/
theorem lvHamiltonMetricMatrix_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonMetricMatrix a b x p =
      Matrix.of fun i j ↦
        (1 / 2 : ℝ) *
          FinslerGeometry.partialDeriv
            (fun q ↦ LagrangeHamilton.cotangentMomPartial (lvHamiltonian a b) x q i) p j := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix`. -/
@[simp, grind =]
theorem lvHamiltonMetricMatrix_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvHamiltonMetricMatrix a b x p i j =
      (1 / 2 : ℝ) *
        FinslerGeometry.partialDeriv
          (fun q ↦ LagrangeHamilton.cotangentMomPartial (lvHamiltonian a b) x q i) p j := by
  rfl

/-- Closed-form fundamental Hamiltonian metric matrix `g^{ij}(x, p) = (1 / 4) δ^{ij}` of
`Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
theorem lvHamiltonMetricMatrix_eq_quarter_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    lvHamiltonMetricMatrix a b x p = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [lvHamiltonMetricMatrix_apply, lvHamiltonian_def,
    LagrangeHamilton.partialDeriv_cotangentMomPartial_leastSquaresHamiltonian,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Inverse fundamental Hamiltonian metric tensor `g_{ij}(x, p) = (g^{••}(x, p))⁻¹_{ij} = 4 δ_{ij}`
on `T*ℝ³` produced by `Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
theorem lvHamiltonMetricMatrix_inv (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    (lvHamiltonMetricMatrix a b x p)⁻¹ = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hmul :
      lvHamiltonMetricMatrix a b x p * ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
    rw [lvHamiltonMetricMatrix_eq_quarter_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul]
    norm_num
  exact Matrix.inv_eq_right_inv hmul

/-- Adapted horizontal connection coefficients `H^i_{jk}(x, p)` of the Miron–Hrimiuc–Shimada–Sabău
canonical Cartan linear `d`-connection `CΓ(𝐍) = (H^i_{jk}, C^{jk}_i)` on `T*ℝ³` produced by
`Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
noncomputable def lvHamiltonCartanHorizConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 3,
    lvHamiltonMetricMatrix a b x p i m *
      (LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ m j) x p k +
        LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ m k) x p j -
        LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
          (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ j k) x p m)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonCartanHorizConn`. -/
theorem lvHamiltonCartanHorizConn_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvHamiltonCartanHorizConn a b x p i j k =
      (1 / 2 : ℝ) * ∑ m : Fin 3,
        lvHamiltonMetricMatrix a b x p i m *
          (LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
              (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ m j) x p k +
            LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
              (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ m k) x p j -
            LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
              (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ j k) x p m) := by
  rfl

/-- Adapted vertical connection coefficients `C^{jk}_i(x, p)` of the Miron–Hrimiuc–Shimada–Sabău
canonical Cartan linear `d`-connection `CΓ(𝐍) = (H^i_{jk}, C^{jk}_i)` on `T*ℝ³` produced by
`Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
noncomputable def lvHamiltonCartanVertConn (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  -(1 / 2 : ℝ) * ∑ m : Fin 3,
    (lvHamiltonMetricMatrix a b x p)⁻¹ i m *
      (FinslerGeometry.partialDeriv
          (fun q ↦ lvHamiltonMetricMatrix a b x q m j) p k +
        FinslerGeometry.partialDeriv
          (fun q ↦ lvHamiltonMetricMatrix a b x q m k) p j -
        FinslerGeometry.partialDeriv
          (fun q ↦ lvHamiltonMetricMatrix a b x q j k) p m)

/-- Definitional formula for `Papers.arxiv_2510_09843.lvHamiltonCartanVertConn`. -/
theorem lvHamiltonCartanVertConn_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvHamiltonCartanVertConn a b x p i j k =
      -(1 / 2 : ℝ) * ∑ m : Fin 3,
        (lvHamiltonMetricMatrix a b x p)⁻¹ i m *
          (FinslerGeometry.partialDeriv
              (fun q ↦ lvHamiltonMetricMatrix a b x q m j) p k +
            FinslerGeometry.partialDeriv
              (fun q ↦ lvHamiltonMetricMatrix a b x q m k) p j -
            FinslerGeometry.partialDeriv
              (fun q ↦ lvHamiltonMetricMatrix a b x q j k) p m) := by
  rfl

/-- Every adapted horizontal derivative `δ*g_{rs} / δx^k` of the inverse Lotka–Volterra
fundamental Hamiltonian metric tensor vanishes identically on `T*ℝ³`. -/
theorem cotangentHorizDeriv_lvHamiltonMetricMatrix_inv (a : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (x p : EuclideanSpace ℝ (Fin 3)) (r s k : Fin 3) :
    LagrangeHamilton.cotangentHorizDeriv (lvHamiltonNonlinearConn a b)
      (fun q ↦ (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ r s) x p k = 0 := by
  have hconst :
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (lvHamiltonMetricMatrix a b q.1 q.2)⁻¹ r s) =
        fun _ ↦ ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) r s :=
    funext fun q ↦ by rw [lvHamiltonMetricMatrix_inv]
  rw [hconst, LagrangeHamilton.cotangentHorizDeriv_apply]
  simp [LagrangeHamilton.cotangentPosPartial_apply, LagrangeHamilton.cotangentMomPartial_apply,
    FinslerGeometry.partialDeriv_apply]

/-- Every vertical momentum partial derivative `∂g^{rs} / ∂p_k` of the Lotka–Volterra fundamental
Hamiltonian metric tensor vanishes identically on `T*ℝ³`. -/
theorem partialDeriv_mom_lvHamiltonMetricMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (r s k : Fin 3) :
    FinslerGeometry.partialDeriv (fun q ↦ lvHamiltonMetricMatrix a b x q r s) p k = 0 := by
  have hconst :
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ lvHamiltonMetricMatrix a b x q r s) =
        fun _ ↦ ((1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) r s :=
    funext fun q ↦ by rw [lvHamiltonMetricMatrix_eq_quarter_one]
  rw [hconst]
  simp [FinslerGeometry.partialDeriv_apply]

/-- Vanishing of all adapted horizontal connection coefficients `H^i_{jk}(x, p) = 0` of the
canonical Cartan linear connection produced by `Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
@[simp, grind =]
theorem lvHamiltonCartanHorizConn_eq_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvHamiltonCartanHorizConn a b x p i j k = 0 := by
  rw [lvHamiltonCartanHorizConn_def]
  simp only [cotangentHorizDeriv_lvHamiltonMetricMatrix_inv, add_zero, sub_zero, mul_zero,
    Finset.sum_const_zero]

/-- Vanishing of all adapted vertical connection coefficients `C^{jk}_i(x, p) = 0` of the
canonical Cartan linear connection produced by `Papers.arxiv_2510_09843.lvHamiltonian a b`. -/
@[simp, grind =]
theorem lvHamiltonCartanVertConn_eq_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvHamiltonCartanVertConn a b x p i j k = 0 := by
  rw [lvHamiltonCartanVertConn_def]
  simp only [partialDeriv_mom_lvHamiltonMetricMatrix, add_zero, sub_zero, mul_zero,
    Finset.sum_const_zero]

/-- The canonical Cartan linear connection `CΓ(𝐍) = (H^i_{jk}, C^{jk}_i)` on `T*ℝ³` produced by
`Papers.arxiv_2510_09843.lvHamiltonian a b` has all adapted horizontal and vertical components
equal to zero everywhere on `T*ℝ³`. -/
theorem lvHamiltonCartanConn_eq_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvHamiltonCartanHorizConn a b x p i j k = 0 ∧ lvHamiltonCartanVertConn a b x p i j k = 0 :=
  ⟨lvHamiltonCartanHorizConn_eq_zero a b x p i j k,
    lvHamiltonCartanVertConn_eq_zero a b x p i j k⟩

end CanonicalHamiltonCartanConnection

end Papers.arxiv_2510_09843
