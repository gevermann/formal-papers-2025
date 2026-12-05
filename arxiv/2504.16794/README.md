# Crack Face Contact Modeling is Essential to Predict Crack-Parallel Stresses

Lean 4 formalization of the analytical constitutive models, phase-field fracture energy functionals,
and crack-parallel stress calculations in Maryam Hakimzadeh, Noel Walkington, Carlos Mora-Corral,
George Gazonas, and Kaushik Dayal, *Crack Face Contact Modeling is Essential to Predict
Crack-Parallel Stresses* (`arXiv:2504.16794v1`).

## Formalization Notes

The notes below record a typographical discrepancy identified in the compiled source
`manuscript.tex` (`arXiv:2504.16794v1`) during formalization.

### 1. Missing Factor $\lambda$ in the Crack-Parallel Spectral-Split Stress Formula

- **Source location**: `manuscript.tex`, Section 3 ("Crack Growth and Stress Distribution under
  Crack-Parallel Stresses"), display equation at line 561.
- **Note**: Under uniaxial crack-parallel tension $\sigma_0 \mathbf{e}_1 \otimes \mathbf{e}_1$
  ($\sigma_0 > 0$) with crack normal $\mathbf{e}_2$ and isotropic linear elastic strain
  $$\boldsymbol{\varepsilon} = \frac{\sigma_0}{\mu(3\lambda + 2\mu)} \mathrm{diag}\!\left(\lambda + \mu, -\frac{\lambda}{2}, -\frac{\lambda}{2}\right),$$
  the source writes the spectral-split damaged stress tensor as
  $$\boldsymbol{\sigma}_{\mathrm{split}} = -\frac{\sigma_0}{3\lambda + 2\mu}\left(\mathbf{e}_2 \otimes \mathbf{e}_2 + \mathbf{e}_3 \otimes \mathbf{e}_3\right),$$
  omitting the first Lamé modulus $\lambda$ in the numerator. Because $\mathrm{tr}\,\boldsymbol{\varepsilon} = \frac{\sigma_0}{3\lambda + 2\mu} > 0$,
  $\varepsilon_1 > 0$, and $\varepsilon_2 = \varepsilon_3 = -\frac{\sigma_0 \lambda}{2\mu(3\lambda + 2\mu)} \le 0$ (for $\lambda \ge 0$),
  substituting into the spectral-split stress law gives
  $$\boldsymbol{\sigma}_{\mathrm{split}} = 2\mu\langle\varepsilon_2\rangle_- \mathbf{e}_2 \otimes \mathbf{e}_2 + 2\mu\langle\varepsilon_3\rangle_- \mathbf{e}_3 \otimes \mathbf{e}_3 = -\frac{\sigma_0 \lambda}{3\lambda + 2\mu}\left(\mathbf{e}_2 \otimes \mathbf{e}_2 + \mathbf{e}_3 \otimes \mathbf{e}_3\right).$$
  The factor $\lambda$ is also required for dimensional consistency (stress units) and for the
  vanishing of the spurious normal stress when Poisson's ratio $\nu = \frac{\lambda}{2(\lambda + \mu)}$
  is zero ($\lambda = 0$), matching the paper's subsequent discussion that the spurious normal
  compression arises when $\nu > 0$.
- **Lean formalization**:
  - Amended theorem: `Papers.arxiv_2504_16794.spectralSplitStress_crackParallel_tension` in
    `Papers/arxiv-2504.16794/CrackParallelStress.lean`.
  - Compiling counterexample to the unscaled formula:
    `Papers.arxiv_2504_16794.spectralSplitStress_crackParallel_counterexample` in
    `Papers/arxiv-2504.16794/CrackParallelStress.lean` (instantiated at $\lambda = 2$, $\mu = 1$,
    $\sigma_0 = 1$, where the exact spectral-split stress is
    $-\frac{1}{4}(\mathbf{e}_2 \otimes \mathbf{e}_2 + \mathbf{e}_3 \otimes \mathbf{e}_3)$ rather than
    $-\frac{1}{8}(\mathbf{e}_2 \otimes \mathbf{e}_2 + \mathbf{e}_3 \otimes \mathbf{e}_3)$).

## Source & Attribution

- **Title**: *Crack Face Contact Modeling is Essential to Predict Crack-Parallel Stresses*
- **Author(s)**: Maryam Hakimzadeh, Noel Walkington, Carlos Mora-Corral, George Gazonas, Kaushik Dayal
- **Copyright**: Copyright © 2025 Maryam Hakimzadeh, Noel Walkington, Carlos Mora-Corral, George Gazonas, Kaushik Dayal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16794 (`arXiv:2504.16794v1`); DOI: https://doi.org/10.1115/1.4068510; arXiv cond-mat.mtrl-sci (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proofs in this formalization are verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized analytical content**:
  - Three-dimensional isotropic linear elasticity (bulk modulus $\kappa = \lambda + \frac{2}{3}\mu$,
    Poisson's ratio $\nu = \frac{\lambda}{2(\lambda + \mu)}$ with sign characterizations
    $\nu > 0 \leftrightarrow \lambda > 0$, $\nu < 0 \leftrightarrow \lambda < 0$, and
    $\nu = 0 \leftrightarrow \lambda = 0$, strain energy density $W(\boldsymbol{\varepsilon})$,
    and Hooke's law Cauchy stress $\boldsymbol{\sigma}(\boldsymbol{\varepsilon}) = \lambda(\mathrm{tr}\,\boldsymbol{\varepsilon})\mathbf{I} + 2\mu\boldsymbol{\varepsilon}$),
    verified equivalent to contraction with `Elasticity.isotropicElasticity`.
  - Regularized Ambrosio–Tortorelli phase-field fracture energy functional and the
    crack-orientation-dependent phase-field functional incorporating the effective crack-face
    contact energy density $W_d(\nabla\mathbf{y}, \mathbf{d})$ on `Matrix.deformationMatrix`,
    together with both the undamaged limit ($\phi \equiv 1$) and the completely fractured limit
    ($\phi \equiv 0$).
  - Spectral energy and stress decomposition (Miehe et al., 2010), including additive energy
    partition $\psi_0^+ + \psi_0^- = W(\boldsymbol{\varepsilon})$, additive stress recovery
    $\boldsymbol{\sigma}^+ + \boldsymbol{\sigma}_{\mathrm{split}} = \boldsymbol{\sigma}(\boldsymbol{\varepsilon})$
    in any orthonormal eigenframe, and non-positivity of directional normal traction
    $\mathbf{v}^\top \boldsymbol{\sigma}_{\mathrm{split}} \mathbf{v} \le 0$ for $\lambda, \mu \ge 0$.
  - Volumetric-deviatoric (VolDev) energy and stress decomposition (Amor et al., 2009) using
    `Elasticity.deviatoric`, including orthogonal energy decomposition and additive stress recovery.
  - Exact uniaxial crack-parallel stress-strain correspondence ($\boldsymbol{\sigma}(\boldsymbol{\varepsilon}) = \sigma_0 \mathbf{e}_1 \otimes \mathbf{e}_1$)
    and uniqueness of $\boldsymbol{\varepsilon}$ for $\mu \ne 0$, $3\lambda + 2\mu \ne 0$.
  - Exact evaluation of damaged-region stresses across all tensile ($\sigma_0 > 0$) and compressive
    ($\sigma_0 < 0$) crack-parallel regimes and Poisson-ratio sign regimes ($\nu > 0$, $\nu = 0$,
    $\nu < 0$), including spurious crack-normal compression for spectral splitting when
    $\sigma_0 > 0, \nu > 0$, vanishing stress under auxetic tension ($\sigma_0 > 0, \nu < 0$) and
    VolDev tension, and the $\nu = 0$, $\nu > 0$, and $\nu < 0$ compressive comparisons.
- **Outside analytical scope**:
  - The FEniCS finite-element discretization and numerical PDE simulations in Section 2.4 and
    Figures 2–7 of `manuscript.tex` are computational experiments
    rather than analytical theorems and are not formalized.

## Module Map

- `Papers/arxiv-2504.16794.lean`: root umbrella module exporting
  `Papers.arxiv_2504_16794.ConstitutiveModels` and
  `Papers.arxiv_2504_16794.CrackParallelStress`.
- `Papers/arxiv-2504.16794/ConstitutiveModels.lean`: isotropic linear elasticity, phase-field
  fracture energy functionals on `Matrix.deformationMatrix`, and spectral and volumetric-deviatoric
  energy/stress decompositions (Section 2).
- `Papers/arxiv-2504.16794/CrackParallelStress.lean`: exact crack-parallel stress-strain
  correspondence, evaluations across all tensile/compressive and Poisson-ratio regimes, and a
  counterexample to the unscaled spectral-split stress formula (Section 3).
- `## Formalization Notes`: statement discrepancy note and counterexample reference for
  the unscaled spectral-split stress expression in `manuscript.tex`.
