# $\xi$-Based Adaptive Phase Field Model for Quasi-Static Anti-Plane Fracture (`arXiv:2506.12360v1`)

## Formalization Notes

The notes below record the statement discrepancies encountered when formalizing the compiled source
`Paper-1-draft.tex` of Maria P. Fernando and S. M. Mallikarjunaiah,
*"$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture"* (`arXiv:2506.12360v1`,
2025). Each item cites the exact compiled source passage, provides a counterexample or exact
algebraic identity proved under the paper's standing parameter hypotheses, and links the repaired
theorems formalized in `namespace Papers.arxiv_2506_12360`.

---

### 1. Test-Space Restriction in the Continuous Phase-Field Weak Problem (Subsection 3.1, Eqs. `(23c)`–`(23d)`)

- **Source location (`arXiv:2506.12360v1`, `Paper-1-draft.tex`, lines 335, 341–344, 407, 416–417)**:
  Subsection 2.2 defines the crack-irreversibility sublevel zone (`Eq. (19)`)
  $CR(t_j) := \{x \in \overline{\mathcal{D}} \colon v_{\epsilon}(x, t_j) < \mathrm{TOL}\}$ and the
  constrained subspace (`Eq. (18b)`)
  $\mathcal{V}_c := \{\varphi \in \mathcal{V} \mid \varphi = 0 \text{ on } CR(t_{j-1})\}$. In
  Subsection 3.1 (`lines 407, 416–417`, `Eqs. (23c)–(23d)`), the continuous weak problem seeks
  $v_n \in \mathcal{V}_c$ satisfying
  $$a_2(v_n, \phi) = l_2(\phi) \quad \forall \phi \in \mathcal{V},$$
  where $\mathcal{V} = H^1(\mathcal{D})$ (`line 331`), rather than restricting test functions to the
  matching homogeneous subspace $\mathcal{V}_c$.
- **Note**:
  Whenever $\Omega \cap CR(t_{n-1})$ contains a nonempty open ball $B \subseteq \Omega$ — as occurs
  for any continuous prior phase-field profile $v(t_{n-1}, \cdot)$ attaining a value strictly below
  $\mathrm{TOL}$ inside $\Omega$ — every $v_n \in \mathcal{V}_c$ vanishes almost everywhere on $B$
  together with its weak gradient $\nabla v_n$. Testing against a nonnegative smooth bump function
  $\phi \in C_c^\infty(B) \subseteq \mathcal{V}$ with $\int_B \phi > 0$ yields
  $a_2(v_n, \phi) = 0$, whereas
  $l_2(\phi) = \frac{G_c}{c_v} \int_B \frac{\phi(x)}{\xi(x)} \, dx > 0$ for any $G_c > 0$,
  $c_v > 0$, and positive bounded $\xi$.
- **Formalized counterexample and repaired well-posedness**:
  - Counterexample on `unitSquareOpens`:
    `Papers.arxiv_2506_12360.not_exists_contWeakPhase_allTest_unitSquare`
    (`Papers/arxiv-2506.12360/ContinuousWeakFormulation.lean`).
  - Repaired Lax–Milgram existence and uniqueness when testing against $\forall \phi \in
    \mathcal{V}_c$:
    `Papers.arxiv_2506_12360.existsUnique_contWeakPhase_crackSubspace_of_poincare` and its
    concrete open-crack specialization on $(0, 1)^2$,
    `Papers.arxiv_2506_12360.existsUnique_contWeakPhase_crackSubspace_unitSquare`
    (`Papers/arxiv-2506.12360/ContinuousWeakFormulation.lean`).

---

### 2. Zero-Strain Degeneracy in the Unconstrained Phase-Field Sub-Problem (Subsections 3.1–3.2, Eqs. `(23c)`–`(23d)` and `(24b)`)

- **Source location (`arXiv:2506.12360v1`, `Paper-1-draft.tex`, lines 416–420 and 429–438)**:
  Subsection 3.1 (`line 420`) states that the integral formulation (`Eqs. (23a)–(23d)`) establishes
  well-posedness of the continuous weak equations, and Subsection 3.2 (`\begin{dwf}`, `Eq. (24b)`,
  `lines 429–438`) seeks $v^n \in \mathcal{S}_h$ satisfying
  $$a_2(v_h, \varphi_h) = l_2(\varphi_h) \quad \forall \varphi_h \in \mathcal{S}_h,$$
  where
  $$a_2(v, \varphi) = \int_\Omega \mu \|\nabla u\|^2 (1 - \eta) v \varphi \, dx +
    \frac{2 G_c}{c_v} \int_\Omega \xi \nabla v \cdot \nabla \varphi \, dx, \qquad
    l_2(\varphi) = \frac{G_c}{c_v} \int_\Omega \frac{\varphi}{\xi} \, dx.$$
  Differentiating the `AT1` linear degradation surface term $\frac{G_c}{c_v} \frac{1 - v + \zeta}{\xi}$
  produces the nonzero linear load $l_2(\varphi)$ without a zero-order quadratic mass term in
  $a_2(v, \varphi)$ when $\nabla u \equiv 0$.
- **Note**:
  In an uncracked homogeneous-Neumann phase-field space ($\mathcal{V} = H^1(\Omega)$ with
  $CR = \emptyset$, or $\mathcal{S}_h$ in `Eq. (24b)`), if the displacement has zero gradient
  $\nabla u = 0$ almost everywhere (for instance at zero boundary loading $g = 0$, where the unique
  solution of `Eq. (24a)` is $u_h^n = 0$), testing with the constant function $\varphi \equiv 1$
  gives $a_2(v, 1) = 0$ while $l_2(1) = \frac{G_c}{c_v} \int_\Omega \frac{1}{\xi(x)} \, dx > 0$.
  Thus the unconstrained linear variational equation admits no solution when $\nabla u = 0$.
- **Formalized counterexamples and repaired well-posedness**:
  - Continuous and discrete unit-square counterexamples at zero load ($u = 0$ / $g_h = 0$):
    `Papers.arxiv_2506_12360.not_exists_contWeakPhase_zeroGrad_unitSquare`
    (`Papers/arxiv-2506.12360/ContinuousWeakFormulation.lean`) and
    `Papers.arxiv_2506_12360.not_exists_discWeakPhase_zeroLoad_unitSquare`
    (`Papers/arxiv-2506.12360/DiscreteFiniteElement.lean`).
  - Exact discrete positive-definiteness characterization ($a_2$ is positive-definite on
    $\mathcal{S}_h$ if and only if $\int_\Omega \|\nabla u_h^n\|^2 > 0$) and unique solvability for
    every non-constant displacement ($\|\nabla u\|_{L^2(\Omega)} > 0$, $0 \le \eta < 1$):
    `Papers.arxiv_2506_12360.discBilinearA2_pos_iff_pressureGradNormSq_pos`,
    `Papers.arxiv_2506_12360.existsUnique_discWeakPhase_of_grad_pos`
    (`Papers/arxiv-2506.12360/DiscreteFiniteElement.lean`), and
    `Papers.arxiv_2506_12360.existsUnique_contWeakPhase_of_grad_ne_zero`
    (`Papers/arxiv-2506.12360/ContinuousWeakFormulation.lean`).
  - Verification on the Mode-III benchmark: under every nonzero Mode-III opposing top-boundary
    shear load ($c \ne 0$, $t \ne 0$), the unique discrete displacement $u_h^n$ satisfies
    $\int_\Omega \|\nabla u_h^n\|^2 > 0$, so `Eq. (24b)` is uniquely solvable on $\mathcal{S}_h$
    across all grids $N \in \{64, 128, 256, 512\}$
    (`Papers.arxiv_2506_12360.modeIII_staggered_step_wellPosed`,
    `Papers/arxiv-2506.12360/AntiPlaneBenchmark.lean`).
  - Unconditional solvability at arbitrary load (including $g_h = 0$) on the crack-vanishing
    subspace $\mathcal{S}^n_{cr,h}$ ($\mathscr{F}_h^{CR} \ne \emptyset$) and for the box-constrained
    discrete energy minimization problem $0 \le v_h \le v_h^{\mathrm{prev}}$:
    `Papers.arxiv_2506_12360.existsUnique_discWeakPhase_crackSpace` and
    `Papers.arxiv_2506_12360.exists_discConstrainedTwoFieldMinimizer`
    (`Papers/arxiv-2506.12360/DiscreteFiniteElement.lean`).

---

### 3. Jointly Calibrated Value of $\zeta$ in Table 1 vs. Equations `(25)`–`(26)` (Subsection 4.1)

- **Source location (`arXiv:2506.12360v1`, `Paper-1-draft.tex`, lines 450–473)**:
  Subsection 4.1 derives the intact-bulk formula (`Eq. (25)`)
  $\zeta = \frac{100 h^2 c_v \alpha}{G_c}$ and the crack-tip formula (`Eq. (26)`)
  $\alpha = \frac{3 G_c}{96 c_v h^2}$, and lists the resulting calibrated
  parameter values in Table 1 (`lines 460–473`) with $\zeta = 9.36$
  across $h \in \{0.008, 0.004, 0.002\}$.
- **Formalization note**:
  Substituting `Eq. (26)` directly into `Eq. (25)` cancels $G_c > 0$, $c_v > 0$, and $h \ne 0$
  identically to yield $\zeta = \frac{300}{96} = \frac{25}{8} = 3.125$ (whereas $9.36 \approx 3
  \times 3.125$ reflects an uncancelled factor of $3$ in the tabular evaluation; meanwhile the
  $4\times$ dyadic quadrupling of $\alpha$ across $493.75 \to 1975 \to 7900$ in Table 1 matches
  `Eq. (26)` identically). Both the exact algebraic identity $\zeta = 25 / 8$ and the $4\times$
  dyadic scaling of $\alpha$ are formalized in
  `Papers.arxiv_2506_12360.calibratedZeta_at_calibratedAlpha`,
  `Papers.arxiv_2506_12360.calibratedAlpha_half_mesh`, and
  `Papers.arxiv_2506_12360.table1_alpha_quadrupling`
  (`Papers/arxiv-2506.12360/AdaptivePhaseFieldEnergy.lean`).

---

### 4. Reversed Mesh-Size Inequality in Subsection 4.5 (AMR Dyadic Hierarchy)

- **Source location (`arXiv:2506.12360v1`, `Paper-1-draft.tex`, lines 700–703)**:
  Subsection 4.5 starts from a $64$-cell coarse mesh ($h_0 = 2^{-6}$) with at most $4$ dyadic
  refinements ($h_{\min} = 2^{-10}$) and writes the cell-size bounds in reversed order as
  $1/2^6 \leq h \leq 1/2^{10}$ (and similarly $0.15 \leq \xi \leq 0.011$).
- **Formalization note**:
  Since $2^{-10} < 2^{-6}$, the formalization repairs the reversed mesh-size inequality to the
  mathematically valid interval $2^{-10} \le h \le 2^{-6}$ for every refinement level
  $\mathrm{level} \le 4$ in `Papers.arxiv_2506_12360.section45_dyadic_mesh_bounds`
  (`Papers/arxiv-2506.12360/AdaptiveRefinement.lean`), and carries the same corrected interval into
  `Papers.arxiv_2506_12360.section44_45_benchmark_joint_verification`
  (`Papers/arxiv-2506.12360/AntiPlaneBenchmark.lean`).

## Source & Attribution

- **Title**: *$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture*
- **Author(s)**: Maria P. Fernando, S. M. Mallikarjunaiah
- **Copyright**: Copyright © 2025 Maria P. Fernando, S. M. Mallikarjunaiah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12360 (`arXiv:2506.12360v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, variational
derivations, existence and well-posedness arguments, parameter-calibration identities, staggered and
adaptive-mesh-refinement (AMR) algorithms, and Mode-III anti-plane benchmark setup in
`arXiv:2506.12360v1` (`Paper-1-draft.tex`).

- **Namespace**: Every declaration is isolated inside `namespace Papers.arxiv_2506_12360`.
- **Empirical plots vs. mathematical content**: Numerical simulation contour plots and empirical
  timing/energy curves in Section 4 (`Figures 2–8`) are empirical computational outputs; their
  governing continuum, Sobolev, and conforming $\mathbb{P}_1$ finite element formulations, boundary
  data, calibrated parameters, and dyadic mesh invariants across $N \in \{64, 128, 256, 512\}$ are
  formalized and verified jointly.
- **Statement discrepancies**: Two variational statement discrepancies in Subsections 3.1 and 3.2
  (the crack-subspace test-function restriction in Eqs. `(23c)`–`(23d)` and the zero-strain
  degeneracy in unconstrained Eqs. `(23c)`–`(23d)` and `(24b)`), together with the Table 1
  numerical calibration note for Eqs. `(25)`–`(26)`, are documented with unit-square
  counterexamples and repaired well-posedness theorems in `## Formalization Notes`.

---

## Module Architecture

| Module | Contents & Source Correspondence (`Paper-1-draft.tex`) |
|:--- |:--- |
| `AntiPlaneKinematics.lean` | Sec. 2: 3D Cauchy–Green and Green–Saint Venant deformation kinematics, Fréchet strain linearization (`greenSaintVenantStrain_sub_linearizedStrain_isLittleO`), and anti-plane shear reduction under isotropic Hooke's law ($\sigma = 2\mu\varepsilon$, $W = \frac{\mu}{2}\|\nabla u\|^2$). |
| `SharpCrackModel.lean` | Subsec. 2.1: distributional characterization of planar `BV(Ω)`, planar `SBV(Ω)` jump sets, Griffith sharp-crack bulk/surface/total energies via `TauCeti.acDerivativeDensity`, interior approximate-limit Dirichlet traces (`HasInteriorPlanarApproxLimitAt`, `admissibleAntiPlaneClass`), Francfort–Marigo discrete crack irreversibility, and Mode-III unit-square jump witnesses. |
| `AT1Existence.lean` | Subsecs. 2.2 & 3.1: regularized stiffness degradation $(1 - \eta)v^2 + \eta$, classical two-field `AT1` energy, direct-method existence of global minimizers under Dirichlet and irreversibility constraints (`exists_minimizer_at1RegEnergy`), and continuous Sobolev subspaces $\mathcal{V}_d$, $\mathcal{V}_f$, $CR(t_j)$, and $\mathcal{V}_c$. |
| `AdaptivePhaseFieldEnergy.lean` | Subsecs. 2.2 & 4.1: three-field $\xi$-adaptive `AT1` energy (`adaptiveEnergyFieldXi`, `adaptiveEnergyConstXi`), exact `HasDerivAt` Gateaux derivatives in $(u, v, \xi)$, closed-form positive optimal length scales (`optimalConstXi`, `optimalFieldXi`) and global energy minimization, two-sided adaptive bounds, and asymptotic calibration (`calibratedZeta`, `calibratedAlpha`, mesh-invariance $25/8$, and $4\times$ dyadic scaling). |
| `ContinuousWeakFormulation.lean` | Subsec. 3.1: continuous weak forms (`contBilinearA1`, `contLinearL1`, `contBilinearA2`, `contLinearL2`), Lax–Milgram displacement existence and uniqueness (`existsUnique_contWeakDisplacement`), unit-square counterexamples (`not_exists_contWeakPhase_allTest_unitSquare`, `not_exists_contWeakPhase_zeroGrad_unitSquare`), and repaired Lax–Milgram phase-field theorems (`existsUnique_contWeakPhase_crackSubspace_of_poincare`, `existsUnique_contWeakPhase_of_grad_ne_zero`). |
| `DiscreteFiniteElement.lean` | Sec. 3 & Subsec. 3.2: reference triangle `refSimplex2D`, affine $\mathbb{P}_1$ nodal Kronecker basis, conforming $\mathbb{P}_1$ spaces (`feSpace`, `feSpaceHomDirichlet`, `feSpaceInhomDirichlet`, `crackedMeshFacets`, `discreteCrackRegion`, `feSpaceCrack`), element-summed `\begin{dwf}` forms (`discBilinearA1`, `discBilinearA2`, `discLinearL2`), domain-integral identities, discrete displacement and phase-field solvability, zero-load unit-square counterexample, crack-space well-posedness, and constrained discrete `AT1` existence. |
| `AdaptiveRefinement.lean` | Sec. 4 & Subsecs. 4.2, 4.5: pointwise and Sobolev irreversibility clamping/thresholding, three-field staggered alternating-minimization energy descent and convergence, relative $L^2$ stopping criteria, $\xi$-driven AMR element marking, dyadic cell bounds $[2^{-10}, 2^{-6}]$, and unconditional finite-sweep AMR termination. |
| `AntiPlaneBenchmark.lean` | Subsecs. 2.2, 3.1–3.2, 4.3–4.5: variational and Galerkin conformity bridges via `FiniteElement.scalarFEToW1p`, Mode-III top-edge crack geometry (`topEdgeCrackSet`) and opposing shear boundary loading (`modeIIITopBoundaryDisp`, `modeIIIRampFE`, `modeIIITopDirichletFacets`), strict gradient positivity under nonzero tearing loads, and joint verification across $N \in \{64, 128, 256, 512\}$ (`section44_45_benchmark_joint_verification`). |

---

## Shared Upstream Carriers Reused

- **Bounded variation, weak derivatives & Hausdorff measure**: `TauCeti.MemBV`,
  `TauCeti.totalVariationOn`, `TauCeti.variationMeasure`, `TauCeti.acDerivativeDensity`,
  `TauCeti.HasWeakFDerivOn`, `TauCeti.perimeter`, and `MeasureTheory.Measure.hausdorffMeasure`
  ($\mathcal{H}^1$).
- **Sobolev spaces, mixed boundary traces & Lax–Milgram**: `TauCeti.W1p volume Ω 2`,
  `TauCeti.w1p0Submodule`, `MeasureTheory.IsBoundedLipschitzDomain`,
  `TauCeti.PDE.partialBoundaryTraceL`, `TauCeti.PDE.scalarMixedDirichletSubmodule`,
  `TauCeti.PDE.exists_poincare_scalarMixedDirichlet`,
  `TauCeti.PDE.isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain`,
  `TauCeti.W1p.inf`/`TauCeti.W1p.sup`, and `IsCoercive.existsUnique_forall_eq`.
- **Conforming simplicial $\mathbb{P}_1$ finite elements & uniform planar triangulations**:
  `FiniteElement.IsConformingMesh`, `FiniteElement.ConformingScalarFE`,
  `FiniteElement.scalarFEToW1p`, `FiniteElement.zeroOnFacetsScalarSubmodule`,
  `FiniteElement.pressureGradNormSq`, `FiniteElement.existsUnique_bilinear_eq_of_definite`,
  `FiniteElement.TaylorHood.uniformTriMesh`, `FiniteElement.isConformingMesh_uniformTriMesh`, and
  `Affine.Simplex.refAffineEquiv`.
