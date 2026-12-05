# Non-Intrusive Reduced-Order Modeling for Dynamical Systems with Spatially Localized Features (`arXiv:2501.04400`)

Lean 4 formalization of the mathematical constructions, least-squares inference formulations, Gershgorin stability regularization, asymptotic computational cost analysis, and PDE benchmark models from:

> Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter, Peter Benner, and Karen E. Willcox,
> *Non-intrusive reduced-order modeling for dynamical systems with spatially localized features*,
> `arXiv:2501.04400` (DOI: `10.1016/j.cma.2025.118115`).

## Formalization Notes

Notes on two minor typographical discrepancies in displayed equations of `sfom_opinf.tex` (`arXiv:2501.04400`, DOI: `10.1016/j.cma.2025.118115`).

### 1. Missing Factor of `1/2` in the Closed-Form Gershgorin Normal Equation (Equation (26))

- **Source location**: `sfom_opinf.tex`, Section 3.2.2, Equations (25) (line 642) and (26) (line 655).
- **Note**: Equation (25) states the Gershgorin-regularized least-squares objective
  $$J(\bm{\beta}_i) = \left\|\bm{\beta}_i^\top \bm{\mathcal{D}}_{\text{F}_i} - \left.\frac{\mathrm{d}\mathbf{X}_{\text{F}}}{\mathrm{d}t}\right|_i\right\|_2^2 + \eta_{1_i} \|\bm{\beta}_i\|_2^2 + \eta_{2_i} (\bm{\beta}_i)_m,$$
  where $(\bm{\beta}_i)_m = \mathbf{e}_m^\top \bm{\beta}_i$. Setting the gradient with respect to $\bm{\beta}_i$ to zero gives
  $$2\left(\bm{\mathcal{D}}_{\text{F}_i}\bm{\mathcal{D}}_{\text{F}_i}^\top + \eta_{1_i}\mathbb{I}\right)\bm{\beta}_i - 2\bm{\mathcal{D}}_{\text{F}_i}\left.\frac{\mathrm{d}\mathbf{X}_{\text{F}}}{\mathrm{d}t}\right|_i^\top + \eta_{2_i}\mathbf{e}_m = 0,$$
  so the unique minimizer for $\eta_{1_i} > 0$ satisfies
  $$\left(\bm{\mathcal{D}}_{\text{F}_i}\bm{\mathcal{D}}_{\text{F}_i}^\top + \eta_{1_i}\mathbb{I}\right)\bm{\beta}_i = \bm{\mathcal{D}}_{\text{F}_i}\left.\frac{\mathrm{d}\mathbf{X}_{\text{F}}}{\mathrm{d}t}\right|_i^\top - \frac{\eta_{2_i}}{2}\mathbf{e}_m.$$
  Equation (26) omits the factor of $1/2$ on the last term and prints $-\eta_{2_i}\mathbf{e}_m$ (which corresponds to penalty $2\eta_{2_i}(\bm{\beta}_i)_m$ in Equation (25)).
- **Counterexample and formalization**: In `Papers/arxiv_2501_04400/GershgorinRegularization.lean`, `Papers.arxiv_2501_04400.exists_printedGershgorinNormalEq_not_minimizer` exhibits $\bm{\mathcal{D}}_{\text{F}_i} = 0$, $\dot{\mathbf{X}}_{\text{F},i} = 0$, $\eta_{1_i} = 1$, $\eta_{2_i} = 2$, where Equation (26) yields $\bm{\beta}_{\text{print}} = (-2, 0)^\top$ with objective $0$, whereas the true minimizer $\bm{\beta}_{\text{opt}} = (-1, 0)^\top$ attains objective $-1 < 0$. The exact normal equation `Papers.arxiv_2501_04400.sfomGershgorinNormalEq` includes the factor $\eta_{2_i} / 2$ and is proved equivalent to global optimality in `Papers.arxiv_2501_04400.forall_sfomGershgorinObjective_le_iff_normal_eq`.

### 2. Reversed Inequality in the Basal Melt Indicator (Equation (37))

- **Source location**: `sfom_opinf.tex`, Section 5.2.1, Equations (36) (line 851) and (37) (line 857).
- **Note**: Equation (36) defines the floating-ice region by
  $$h(z) < h_f(z) := -\frac{\rho_{\mathrm{water}}}{\rho_{\mathrm{ice}}} b(z),$$
  and the surrounding text states that $m_b(h, \alpha)$ applies the melt rate $\alpha$ at floating positions while no melting occurs when Equation (36) does not hold (grounded ice). Displayed Equation (37) reverses the inequality sign and prints $m_b(h, \alpha) = \alpha \mathds{1}_{\{h(z) > h_f(z)\}}$.
- **Counterexample and formalization**: In `Papers/arxiv_2501_04400/IceThickness.lean`, both the literal printed expression (`Papers.arxiv_2501_04400.basalMeltLiteral`) and the physical floating-ice law (`Papers.arxiv_2501_04400.basalMelt`) are formalized. Theorem `Papers.arxiv_2501_04400.exists_pineIsland_basalMeltLiteral_discrepancy` constructs a smooth 2D ice thickness profile under the physical densities $\rho_{\mathrm{water}} = 1023\text{ kg/m}^3$, $\rho_{\mathrm{ice}} = 917\text{ kg/m}^3$, negative bathymetry $b(z) < 0$, and melt rate $\alpha > 0$ where the two expressions disagree on both grounded and floating regions; all downstream PDE and coupled ROM–sFOM theorems use `Papers.arxiv_2501_04400.basalMelt`.

## Source & Attribution

- **Title**: *Non-intrusive reduced-order modeling for dynamical systems with spatially localized features*
- **Author(s)**: Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox
- **Copyright**: Copyright © 2025 Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04400 (`arXiv:2501.04400`); DOI: https://doi.org/10.1016/j.cma.2025.118115
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All Lean 4 declarations live inside `namespace Papers.arxiv_2501_04400` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Snapshot matrices, vector Kronecker products, Khatri–Rao column products, quadratic full-order dynamical systems, SVD/POD orthogonal projection optimality, prediction span confinement, intrusive Galerkin projection, and non-intrusive Operator Inference (OpInf) closed-form recovery (`OperatorInference.lean`).
  - Adjacency-based sparsity collapse, rowwise sparse Full-Order Model (sFOM) least-squares decoupling, exact stencil recovery, multi-DOF uniform-mesh concatenation, and out-of-span prediction reachability (`SparseInference.lean`).
  - Domain-decomposed ROM/FOM state splitting, block isometric lifting, linear and quadratic coupled ROM–FOM inference with interface support reduction, symmetric Kronecker deduplication, and 1D/2D interface overlap post-processing interpolation (`CoupledInference.lean`).
  - Tikhonov ($L_2$) regularization, Gershgorin disk and $\ell^1$/$\ell^2$ row-norm eigenvalue bounds for OpInf and sparse sFOM operators, Hurwitz stability sufficiency and non-necessity, closed-form Gershgorin regularization, and leftward diagonal eigenvalue shifting (`GershgorinRegularization.lean`).
  - Parametric offline and online computational cost scaling, exact speedup ratios, monotonicity criteria, Cartesian codimension-1 interface degree-of-freedom scaling, and benchmark parameter evaluations (`ComputationalCost.lean`).
  - 1D periodic viscous Burgers' PDE, initial condition properties, smooth viscous traveling-wave solutions, periodic mass conservation and energy dissipation, semi-discrete finite-difference quadratic FOM, and interface-position cost monotonicity (`BurgersEquation.lean`).
  - 2D Pine Island Glacier ice thickness advection–diffusion PDE, hydrostatic floating threshold, localized basal melt forcing, grounded subdomain affine linearity and $\alpha$-independence, coupled ROM–sFOM Galerkin reduction, and total ice mass / floating classification error metrics (`IceThickness.lean`).
- **Scope boundaries**: Empirical CFD/ISSM simulation plots, numerical L-curve hyperparameter grid searches, and wall-clock runtime measurements in Section 5 and Appendix A are computational experiments rather than mathematical theorems; their governing PDEs, semi-discrete operators, dimension counts, and theoretical speedup bounds are formalized.
- **Source discrepancies**: Two minor typographical discrepancies in displayed equations of `sfom_opinf.tex` are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2501_04400.lean`: Umbrella export module.
- `Papers/arxiv_2501_04400/OperatorInference.lean`: Sections 2.1–2.2 (`snapshots`, `fom_structure`, `OpInf`, `svd`, `rom_structure`, `opinf`, `opinf_operators`).
- `Papers/arxiv_2501_04400/SparseInference.lean`: Section 2.3 (`sFOM`, `eq:sfom:derivation:1`, `eq:sfom:derivation:2`, `coefs`, `fom_variables_i`, `sfom_ls`, `data_sfom`).
- `Papers/arxiv_2501_04400/CoupledInference.lean`: Section 3.1 (`split_vector`, `red_vector`, `fom_linear`, `coupled_structure_linear`, `coupled_inference`, `data_coupled_linear`, `coupled_structure_quad`, `data_coupled_quad`, `fig:overlap`).
- `Papers/arxiv_2501_04400/GershgorinRegularization.lean`: Section 3.2 (`coupled_reg`, `gersh_theorem`, `gersh_2`, `opinf_ineq`, `sfom_ineq`, `subs:gershreg`, `eigs_condition`, `sfom_gersh`, `soln_gersh`, `fig:gersh`).
- `Papers/arxiv_2501_04400/ComputationalCost.lean`: Section 4 (`offline_cost`, `sfom_cost_1`, `op_cost_2`, `op_glob_1`, `ratio_opg`, `ratio_sfomg`, `online_cost_pred`, `online_sFOM_OpInf`, `online_cost_ratio`).
- `Papers/arxiv_2501_04400/BurgersEquation.lean`: Section 5.1 & Appendix A (`subs:1d_burg`, `1Dburg`, `appendix:app`).
- `Papers/arxiv_2501_04400/IceThickness.lean`: Section 5.2 (`diffusion`, `eq:floating-condition`, `basal_melt`).
