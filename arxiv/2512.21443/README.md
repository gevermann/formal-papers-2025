# Lean 4 Formalization of `arXiv:2512.21443v1`

Formalization in Lean 4 of S. M. Mallikarjunaiah, *"An $hp$-adaptive finite element framework for
static cracks: The impact of pointwise density variations on mode I, mode II, and mixed-mode
fracture"* (`arXiv:2512.21443v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Minor typographical, dimensional-factor, and scope adjustments identified during formalization
(Eq. (10), Eq. (13b), Eqs. (15)–(16)/(18), Proposition 1's spherical modulus factor $d$,
Theorem 1's well-posedness formulation, and Eqs. (33)–(34)'s directional linearization argument)
are documented below with explicit counterexamples and repaired theorems in
`Papers/arxiv_2512_21443/Errata.lean` (all proved under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Section 2 Constitutive Trace and Pressure-Response Identities

### 1a. Trace Constraint Equation — Eq. (10) (`hp_DDM_draft.tex:288`)

- **Compiled source statement**: Taking the trace of Eq. (5) (`hp_DDM_draft.tex:264`),
  $$(1 + a_3 \operatorname{tr}\boldsymbol{\varepsilon})\boldsymbol{\varepsilon}
    = E_1 (1 + a_1 \operatorname{tr}\boldsymbol{\varepsilon})\mathbf{T}
    + E_2 (1 + a_2 \operatorname{tr}\boldsymbol{\varepsilon})(\operatorname{tr}\mathbf{T})\mathbf{I},$$
  is written in Eq. (10) as
  $$(1 + a_3 \operatorname{tr}\mathbf{T})\operatorname{tr}\boldsymbol{\varepsilon}
    - E_1 (1 + a_1 \operatorname{tr}\boldsymbol{\varepsilon})\operatorname{tr}\mathbf{T}
    - d E_2 (1 + a_2 \operatorname{tr}\boldsymbol{\varepsilon}) = 0.$$
- **Note**: The third term omits the factor $\operatorname{tr}\mathbf{T}$ (and the prefactor
  switches from $1 + a_3 \operatorname{tr}\boldsymbol{\varepsilon}$ in Eq. (5) to the stress-linear
  prefactor $1 + a_3 \operatorname{tr}\mathbf{T}$ used in Eqs. (11)–(14); cf. `hp_DDM_draft.tex:262`,
  which notes that $\beta_0$ depends on stress invariants). At the stress-free reference state
  $(\boldsymbol{\varepsilon}, \mathbf{T}) = (\mathbf{0}, \mathbf{0})$, Eq. (5) holds identically,
  whereas the printed left-hand side of Eq. (10) evaluates to $-d E_2 \neq 0$ whenever $d \ge 1$ and
  $E_2 \neq 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_21443.erratum_eq6_counterexample`
  - Direct trace of Eq. (5): `Papers.arxiv_2512_21443.erratum_eq6_repair`
  - Stress-invariant prefactor trace recovering Eq. (11):
    `Papers.arxiv_2512_21443.erratum_eq6_stress_linear_repair`

### 1b. Auxiliary Pressure-Response Numerator — Eq. (13b) (`hp_DDM_draft.tex:303`)

- **Compiled source statement**: Substituting Eq. (11) (`hp_DDM_draft.tex:292`) into the
  stress-linear constitutive relation yields Eq. (12) (`hp_DDM_draft.tex:296`), with Eq. (13b)
  defining
  $$\Phi_2(\operatorname{tr}\mathbf{T})
    := \frac{1 + \bigl(a_3 + (a_1 - a_2) E_1\bigr)\operatorname{tr}\mathbf{T}}
            {(1 + a_3 \operatorname{tr}\mathbf{T})
             \bigl[1 + (a_3 - E_1 a_1 - d E_2 a_2)\operatorname{tr}\mathbf{T}\bigr]}.$$
- **Note**: Expanding $1 + a_2 \operatorname{tr}\boldsymbol{\varepsilon}$ using Eq. (11) gives
  $$1 + a_2 \frac{(E_1 + d E_2)\tau}{1 + (a_3 - E_1 a_1 - d E_2 a_2)\tau}
    = \frac{1 + \bigl(a_3 - (a_1 - a_2) E_1\bigr)\tau}
           {1 + (a_3 - E_1 a_1 - d E_2 a_2)\tau},$$
  with a minus sign $-(a_1 - a_2) E_1$ rather than $+(a_1 - a_2) E_1$. For Figure 1's parameter set
  ($d = 2$, $a_1 = 0.5$, $a_2 = 0.2$, $a_3 = 0.1$, $E_1 = 0.3$, $E_2 = 0.4$) at $\tau = 1$, the
  printed $\Phi_2$ gives $(E_1 \Phi_1(1) + 2 E_2 \Phi_2(1)) \cdot 1 = 1354/869$, whereas Eq. (11)
  gives $\operatorname{tr}\boldsymbol{\varepsilon} = 110/79$. Note that Section 2 immediately
  specializes to $a_1 = a_3 = 0$ and $\beta = -a_2$, where this sign difference is absorbed into the
  free parameter $\beta \in \mathbb{R}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_21443.erratum_eq9b_counterexample`
  - Repaired function & exact inversion: `Papers.arxiv_2512_21443.repairedResponsePhi2`,
    `Papers.arxiv_2512_21443.erratum_eq9b_repair`

### 1c. Rescaling Between Eqs. (15) and (16)/(18) (`hp_DDM_draft.tex:322, 326, 339`)

- **Compiled source statement**: Eq. (15) (`hp_DDM_draft.tex:322`) writes
  $\boldsymbol{\varepsilon} = E_1 \mathbf{T} + E_2 (1 + \beta \operatorname{tr}\mathbf{T})
  (\operatorname{tr}\mathbf{T})\mathbf{I}$, followed by Eq. (16) (`hp_DDM_draft.tex:326`) and
  Section 3's governing PDE constitutive relation Eq. (18) (`hp_DDM_draft.tex:339`):
  $$\mathbf{T}(\boldsymbol{\varepsilon})
    = \frac{1}{E_1}\boldsymbol{\varepsilon}
      - E_2 \frac{1 + \beta(\nabla \cdot \mathbf{u})}
                 {E_1 + d E_2 (1 + \beta \nabla \cdot \mathbf{u})}
        (\nabla \cdot \mathbf{u})\mathbf{I}.$$
- **Note**: At $\beta = 0$, solving Eq. (15) for $\mathbf{T}$ divides both terms by $E_1$,
  yielding $\mathbf{T} = \frac{1}{E_1}\boldsymbol{\varepsilon} - \frac{E_2}{E_1(E_1 + d E_2)}
  (\operatorname{tr}\boldsymbol{\varepsilon})\mathbf{I}$, whereas Eqs. (16) and (18) omit the outer
  $1/E_1$ factor on the volumetric term (equivalently absorbing $1/E_1$ into $E_2$, and replacing
  the quadratic trace inversion at $\beta \neq 0$ by the explicit rational hyperelastic law Eq. (18)
  analyzed throughout Sections 3–5). For $d = 2$, $E_1 = 2$, $E_2 = -1/2$, $\beta = 0$, and
  $\boldsymbol{\varepsilon} = \mathbf{I}$, Eq. (16) gives $\mathbf{T} = \frac{3}{2}\mathbf{I}$, for
  which $E_1 \mathbf{T} + E_2 (\operatorname{tr}\mathbf{T})\mathbf{I} = \frac{3}{2}\mathbf{I} \neq
  \mathbf{I}$. All PDE, FEM, and fracture results in Sections 3–5 follow Eq. (18) directly via
  `constitutiveStress`.
- **Lean counterexample & exact $\beta = 0$ inversion**:
  - Counterexample: `Papers.arxiv_2512_21443.erratum_eq12_vs_eq11_beta_zero`
  - Exact $\beta = 0$ inversion: `Papers.arxiv_2512_21443.erratum_eq11_exact_inversion_beta_zero`

---

### 2. Missing Spatial-Dimension Factor in Proposition 1 (Eq. (24), `hp_DDM_draft.tex:394`)

- **Compiled source statement**: Proposition 1 (`hp_DDM_draft.tex:391–399`) states that if $E_1 > 0$
  and the scalar volumetric stress $h(\xi) := -E_2 \xi \psi(\xi)$ satisfies
  $$\frac{1}{E_1} + h'(\xi) > 0$$
  for all admissible volumetric strains $\xi = \nabla \cdot \mathbf{u}$, then the weak operator is
  strictly monotone on $V$.
- **Note**: Because $\operatorname{tr}(\mathbf{I}) = d$ and the orthogonal decomposition into
  deviatoric and spherical parts satisfies $\lVert \boldsymbol{\eta} \rVert_F^2 =
  \lVert \boldsymbol{\eta}_{\mathrm{dev}} \rVert_F^2 + \frac{1}{d}(\operatorname{tr}\boldsymbol{\eta})^2$,
  contracting $\mathbf{T}(\boldsymbol{\varepsilon}) = \frac{1}{E_1}\boldsymbol{\varepsilon} +
  h(\operatorname{tr}\boldsymbol{\varepsilon})\mathbf{I}$ along spherical perturbations gives
  $$\langle \mathbf{T}(\boldsymbol{\varepsilon}_1) - \mathbf{T}(\boldsymbol{\varepsilon}_2),
    \boldsymbol{\varepsilon}_1 - \boldsymbol{\varepsilon}_2 \rangle_F
    = \frac{1}{E_1}\lVert (\boldsymbol{\varepsilon}_1 - \boldsymbol{\varepsilon}_2)_{\mathrm{dev}} \rVert_F^2
    + \frac{1}{d}\Bigl(\frac{1}{E_1}(\xi_1 - \xi_2) + d\bigl(h(\xi_1) - h(\xi_2)\bigr)\Bigr)(\xi_1 - \xi_2).$$
  Hence the spherical tangent modulus requires the spatial-dimension factor $d$:
  $$\frac{1}{E_1} + d\,h'(\xi) > 0.$$
  For $d = 2$, $E_1 = 1$, $E_2 = -2$, and either $\beta = 0$ or $\beta = -1$, the printed condition
  $\frac{1}{E_1} + h'(\xi) > 0$ holds on $[0, 1/5]$ while $\langle \mathbf{T}(\boldsymbol{\varepsilon})
  - \mathbf{T}(\mathbf{0}), \boldsymbol{\varepsilon} \rangle_F < 0$ for spherical strains.
- **Counterexample and formalization**:
  - Counterexample ($\beta = 0$, non-monotone):
    `Papers.arxiv_2512_21443.erratum_prop1_counterexample_nonmonotone`
  - Counterexample ($\beta = -1$, nonlinear softening):
    `Papers.arxiv_2512_21443.erratum_prop1_counterexample_nonlinear_beta`
  - Counterexample (over-restrictive direction):
    `Papers.arxiv_2512_21443.erratum_prop1_counterexample_overrestrictive`
  - Repaired pointwise coercivity & Sobolev strong monotonicity:
    `Papers.arxiv_2512_21443.erratum_prop1_repair`,
    `Papers.arxiv_2512_21443.nonlinearElasticOp_stronglyMonotoneOn`

---

### 3. Theorem 1 Well-Posedness Scope Adjustments (`hp_DDM_draft.tex:375–407`)

- **Compiled source statement**: Theorem 1 asserts existence and uniqueness of a continuous weak
  solution $\mathbf{u} \in (H^1(\Omega))^d$ to Eq. (22) under Assumptions A1–A3 for sufficiently
  small data keeping the system in the elliptic regime.
- **Scope adjustments in the formalization**:
  1. **Continuous small-data existence**: On general bounded Lipschitz domains $\Omega \subset \mathbb{R}^d$,
     smallness of $(f, u_0, G_N)$ in $(H^1(\Omega))^d$ does not imply an a.e. $L^\infty$ bound
     $\nabla \cdot \mathbf{u} \in [\xi_{\min}, \xi_{\max}]$ (since $H^1(\Omega) \not\hookrightarrow W^{1,\infty}(\Omega)$,
     and `ellipticAdmissibleSet` has empty $H^1$-norm interior on nonempty open domains). We
     therefore replace the unproved continuous small-data existence claim with a four-part
     well-posedness suite using the repaired Proposition 1 modulus $1/E_1 + d\,h'(\xi) \ge c_{\mathrm{bulk}} > 0$:
     - **Variational inequality well-posedness** on `ellipticAdmissibleSet` and any nonempty complete
       convex subset $K \subseteq \mathrm{ellipticAdmissibleSet}$
       (`existsUnique_ellipticVariationalSolution`, `existsUnique_ellipticAdmissible_vi`);
     - **Global dilatation thresholding** (`IsThresholdedWeakElasticSolution`), yielding
       unconditional existence, uniqueness, and $H^1$ stability for arbitrary data
       (`existsUnique_thresholdedWeakElasticSolution`);
     - **Conditional upgrade** to an exact weak solution `IsWeakNonlinearElasticSolution` under the
       a posteriori elliptic-regime condition $\nabla \cdot \mathbf{u} \in [\xi_{\min}, \xi_{\max}]$ a.e.
       (`existsUnique_weakSolution_of_thresholded_in_ellipticRegime`), together with unconditional
       uniqueness across `ellipticAdmissibleSet` (`eq_of_isWeakNonlinearElasticSolution`) and
       global unconditional solvability at $\beta = 0$ (`existsUnique_linearElastic_weakSolution`,
       with explicit $E_1 + d E_2 \neq 0$ guard);
     - **Discrete small-data existence and uniqueness** on closed conforming $hp$-Galerkin subspaces
       satisfying a discrete $L^\infty$–$H^1$ divergence inverse inequality
       (`existsUnique_smallData_discreteWeakSolution` in `GalerkinDiscretization.lean`).
  2. **Positive Dirichlet clamping (`hΓD_pos`)**: Coercivity via `korn_first_clamped_inequality`
     requires positive Dirichlet boundary measure `0 < euclideanSurfaceMeasure Ω ΓD`, excluding the
     pure Neumann case ($\Gamma_D = \emptyset$, Assumption A2) from the coercive existence theorems;
     Assumption A2's rigid-translation force compatibility condition is formalized separately in
     `pureNeumann_force_compatibility_of_weak_sol`.
  3. **Interior VI lemma (`isWeakNonlinearElasticSolution_of_interior_vi`)**: Because
     `ellipticAdmissibleSet` has empty $H^1$-norm interior on nonempty open domains, the ball
     hypothesis `Metric.ball w r ⊆ K` is intended for finite-dimensional or $W^{1,\infty}$-regularized
     subsets; non-vacuous continuous existence is instead witnessed on the 2D open unit disk by
     `planarDiskWellPosedness_witness`.

---

### 4. Directional Derivative Argument in Newton Linearization — Eqs. (33)–(34) (`hp_DDM_draft.tex:457, 462`)

- **Compiled source statement**: Differentiating $\mathbf{T}(\boldsymbol{\varepsilon}(\mathbf{u})) =
  \frac{1}{E_1}\boldsymbol{\varepsilon}(\mathbf{u}) - E_2 f(\nabla \cdot \mathbf{u})(\nabla \cdot
  \mathbf{u})\mathbf{I}$ (where $f = \psi$) in direction $\delta\mathbf{u}$, Eqs. (33) and (34)
  print the volumetric term as
  $$-E_2 \bigl[f'(\nabla \cdot \delta\mathbf{u})(\nabla \cdot \mathbf{u})
    + f(\nabla \cdot \mathbf{u})(\nabla \cdot \delta\mathbf{u})\bigr]\mathbf{I}.$$
- **Note**: By the chain rule at base state $\mathbf{u}$ in direction $\delta\mathbf{u}$,
  $f'$ is evaluated at $\nabla \cdot \mathbf{u}$ and multiplied by $\nabla \cdot \delta\mathbf{u}$:
  $$-E_2 \bigl[f'(\nabla \cdot \mathbf{u})(\nabla \cdot \mathbf{u})
    + f(\nabla \cdot \mathbf{u})\bigr](\nabla \cdot \delta\mathbf{u})\mathbf{I}
    = h'(\nabla \cdot \mathbf{u})(\nabla \cdot \delta\mathbf{u})\mathbf{I}.$$
  Evaluating $f'$ at $\nabla \cdot \delta\mathbf{u}$ breaks linearity in $\delta\mathbf{u}$ and
  fails to vanish at $\delta\mathbf{u} = \mathbf{0}$: for $d = 2$, $E_1 = 1$, $E_2 = -1/4$,
  $\beta = -1$, and $\boldsymbol{\varepsilon}(\mathbf{u}) = \frac{1}{2}\mathbf{I}$, setting
  $\delta\mathbf{u} = \mathbf{0}$ in Eq. (33) yields $-\mathbf{I} \neq \mathbf{0}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2512_21443.erratum_eq27_counterexample`
  - Repaired Gâteaux derivative & equivalence with `exactTangentStress`:
    `Papers.arxiv_2512_21443.erratum_eq27_repair`,
    `Papers.arxiv_2512_21443.directionalConstitutiveStress_eq_exactTangentStress`,
    `Papers.arxiv_2512_21443.hasDerivAt_constitutiveStress_entry`

## Source & Attribution

- **Title**: *An $hp$-adaptive finite element framework for static cracks: The impact of pointwise density variations on mode I, mode II, and mixed-mode fracture*
- **Author(s)**: S. M. Mallikarjunaiah
- **Copyright**: Copyright © 2025 S. M. Mallikarjunaiah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21443 (`arXiv:2512.21443v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every declaration in the formalization and its seven submodules lives in
`namespace Papers.arxiv_2512_21443` and relies solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) over Mathlib, `TauCeti` vector-valued Sobolev spaces
(`TauCeti.PDE.SobolevH1Vec`, `TauCeti.PDE.MixedDirichletH1Vec`), and `PaperLib` elliptic
boundary systems, variational inequalities, Galerkin stiffness matrices, and Legendre polynomials:

- `PaperLib.Analysis.EllipticBoundarySystems.KornElasticity` (mixed Dirichlet–Neumann boundary
  traces, clamped Korn first inequality `korn_first_clamped_inequality`, and isotropic Hooke–Lamé
  bilinear forms).
- `PaperLib.Optimization.GameTheory.VariationalInequality` (Lions–Stampacchia /
  strongly-monotone Lipschitz variational inequality existence and uniqueness on nonempty closed
  convex Hilbert subsets).
- `PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic` (`Matrix.galerkinStiffness`
  symmetry, positive definiteness, and invertibility).
- `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre` (`Polynomial.legendre`
  orthogonal Legendre polynomials on $[-1, 1]$).

## Module Overview

| Module | Paper Sections (`hp_DDM_draft.tex`) | Principal Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_21443/Constitutive.lean` | Section 2 (lines 240–332, Eqs. (1)–(17), Remark 1, Figure 1) | Finite/infinitesimal kinematics (`deformationGradient`, `rightCauchyGreen`, `leftCauchyGreen`, `greenStVenantStrain`, `almansiHamelStrain`, `linearizedStrain`), linearized mass conservation (`linearizedMassDensity`), Rajagopal's general isotropic implicit tensor polynomial and orthogonal conjugation invariance (`evalIsotropicJointInvariants_orthogonal_conj`), linearized implicit law Eq. (4) (`SatisfiesGeneralLinearizedImplicitLaw`) and porous-solid specialization Eq. (5), Hooke–Lamé specialization Eqs. (6)–(7), pressure response functions $\Phi_1, \Phi_2$ (`responsePhi1`, `responsePhi2`, `repairedResponsePhi2`), critical thresholds $T_{cr1}, T_{cr2}$ and Figure 1 asymptote/blow-up analysis (`figure1_responsePhi1_asymptotes`), reduced hyperelastic stress `constitutiveStress` and normalized strain-energy density `strainEnergyDensity`, and 1D elliptic interval bounds. |
| `Papers/arxiv_2512_21443/WeakFormulation.lean` | Sections 3.1–3.2 (lines 333–406, Eqs. (18)–(24), Assumptions A1–A3, Remark 2, Proposition 1) | Mixed Dirichlet–Neumann weak formulation (`nonlinearElasticPairing`, `IsWeakNonlinearElasticSolution`) on `SobolevH1Vec Ω` with test space `MixedDirichletH1Vec hd hΩ ΓD`, Assumption A2 pure-Neumann rigid-translation force equilibrium (`pureNeumann_force_compatibility_of_weak_sol`), closed and convex subcritical admissible set `ellipticAdmissibleSet`, Riesz operator `nonlinearElasticOp`, and Proposition 1 strong monotonicity (`nonlinearElasticOp_stronglyMonotoneOn`), strict monotonicity (`nonlinearElasticOp_strictlyMonotoneOn`), and Lipschitz continuity (`nonlinearElasticOp_lipschitzOn`). |
| `Papers/arxiv_2512_21443/WellPosedness.lean` | Section 3.3 (lines 375–407, Theorem 1) | Variational inequality well-posedness on `ellipticAdmissibleSet` (`existsUnique_ellipticAdmissible_vi`), uniqueness of weak solutions across the elliptic regime (`eq_of_isWeakNonlinearElasticSolution`), interior VI-to-weak-solution equivalence (`isWeakNonlinearElasticSolution_of_interior_vi`), global dilatation-thresholded solvability and $H^1$ stability (`existsUnique_thresholdedWeakElasticSolution`), subcritical consistency (`existsUnique_weakSolution_of_thresholded_in_ellipticRegime`), linear-elastic ($\beta = 0$) global Lax–Milgram solvability (`existsUnique_linearElastic_weakSolution`), and a concrete 2D unit-disk witness (`planarDiskWellPosedness_witness`). |
| `Papers/arxiv_2512_21443/GalerkinDiscretization.lean` | Section 4.1 (lines 408–437, Eq. (27)) | Reference square $[0, 1]^2$ bilinear $\mathbb{Q}_1$ shape functions (`q1RefVertex`, `q1RefBasis`) and local $[\mathbb{Q}_{p_K}]^d$ DOF counts (`qpElementLocalDofs`), conforming $hp$-Galerkin discrete residual (`discreteResidual`, `IsDiscreteWeakSolution`), nonlinear Galerkin orthogonality (`galerkin_orthogonality_nonlinear`), discrete uniqueness (`discreteWeakSolution_unique`), Céa quasi-optimality error bound (`cea_quasi_optimality_error_bound`), small-data discrete solvability under a discrete $L^\infty$–$H^1$ divergence inverse bound (`existsUnique_smallData_discreteWeakSolution`), and a concrete nontrivial 2D quadratic bubble subspace witness (`planarDiskDiscreteGalerkin_witness`). |
| `Papers/arxiv_2512_21443/NewtonSolver.lean` | Sections 4.2–4.3 (lines 439–537, Eqs. (30)–(37), Algorithm 1) | Exact Gâteaux directional derivative of stress and Frobenius pairing (`exactTangentStress`, `hasDerivAt_constitutiveStress_entry`, `hasDerivAt_frobeniusInner_constitutiveStress`), symmetric coercive bounded Jacobian (`exactTangentBilin`, `exactTangentBilin_coercive`, `abs_exactTangentBilin_le`), SPD/invertible discrete tangent stiffness matrix (`tangentStiffnessMatrix_posDef`, `tangentStiffnessMatrix_isUnit`) and 2D unit-disk witness (`planarDiskTangentStiffness_witness`), Algorithm 1 Armijo backtracking line search (`exists_armijo_step`, `newton_residual_geometric_decay`, `exists_newton_converged_iterate`), Kelly flux-jump indicator (`kellyErrorIndicator`, `globalKellyError`), and Legendre modal smoothness ratio (`legendreCoeff`, `legendreSmoothnessRatio`, `eventually_isPEnrichmentMarked_of_exp_decay`, `eventually_not_exp_decay_of_algebraic_decay`). |
| `Papers/arxiv_2512_21443/FractureModes.lean` | Sections 5–6 (lines 539–852, Figure 2, Algorithm 2) | Algorithm 2 staggered outer-inner $hp$-adaptive execution trace (`HpAdaptiveStepRecord`, `HpAdaptiveTrace`) and concrete 3-cycle witness (`concreteHpAdaptiveTrace`), Figure 2 edge-cracked unit-square benchmark domain and Mode I / Mode II / Mixed-Mode Dirichlet boundary prescriptions (`mixedModeLoad_eq_add`), crack-face displacement jump decomposition (`crackFaceJump_eq_modeI_add_modeII`), Signorini unilateral non-penetration and compressive Mode I interpenetration (`interpenetration_under_compressive_affine_modeI`), and exact $\beta$-parametric dilatation/stress/energy amplification, blow-up (`tendsto_abs_scalarVolumetricStress_nhdsGT_crit`, `tendsto_strainEnergyPotential_nhdsGT_crit`), and screening theorems. |
| `Papers/arxiv_2512_21443/Errata.lean` | Sections 2, 3.2, 4.2 | Public counterexamples and adjusted formulations for algebraic/analytical discrepancies in Eq. (10), Eq. (13b), Eqs. (15)–(16), Proposition 1, and Eqs. (33)–(34); see `## Formalization Notes`. |

## Concrete Non-Vacuity Witnesses

- **`Papers.arxiv_2512_21443.figure1_responsePhi1_asymptotes`** (`Constitutive.lean`): verifies
  Figure 1's exact vertical asymptotes $T_{cr1} = -10$, $T_{cr2} = 100/21$ ($d = 2$), and
  $T_{cr2} = 100/29$ ($d = 3$) together with $\lvert \Phi_1(\tau) \rvert \to +\infty$ as
  $\tau \to T_{cr1}^+$.
- **`Papers.arxiv_2512_21443.planarDiskWellPosedness_witness`** (`WellPosedness.lean`):
  instantiates Proposition 1 and Theorem 1 on the 2D open unit disk $\Omega = B(0, 1) \subset
  \mathbb{R}^2$ with $\Gamma_D = \partial B(0, 1)$ and physical density-softening parameters
  $E_1 = 5/4$, $E_2 = -1/4$, $\beta = -1$ ($\xi_{\mathrm{crit}} = -3/2$), verifying $1/2 \le
  D(\xi) \le 1$ and $59/80 \le 1/E_1 + 2 h'(\xi)$ on $[-1/2, 1/2]$.
- **`Papers.arxiv_2512_21443.planarDiskDiscreteGalerkin_witness`**
  (`GalerkinDiscretization.lean`) and
  **`Papers.arxiv_2512_21443.planarDiskTangentStiffness_witness`** (`NewtonSolver.lean`):
  construct the nonzero conforming radial bubble field $( \lVert x \rVert^2 - 1, 0 ) \in
  H^1_{\Gamma_D}(B(0, 1); \mathbb{R}^2)$ spanning a nontrivial subspace $V_h \neq \bot$ that
  satisfies the discrete $L^\infty$–$H^1$ divergence inverse inequality and yields a symmetric
  positive definite, invertible discrete tangent stiffness matrix.
- **`Papers.arxiv_2512_21443.concreteHpAdaptiveTrace`** (`FractureModes.lean`): inhabits
  `HpAdaptiveTrace 2` over three outer cycles ($4 \to 7 \to 13$ elements, $18 \to 42 \to 98$ DOFs)
  converging below the global Kelly error tolerance $\varepsilon_{\mathrm{tol}} = 0.1$.
