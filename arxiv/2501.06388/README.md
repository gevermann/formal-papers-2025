# Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment Radiation Transport in Special Relativity

Lean 4 formalization of the mathematical theory in Joseph Hunter, Eirik Endeve, M. Paul Laiu, and
Yulong Xing, *Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
Radiation Transport in Special Relativity* (`arXiv:2501.06388`, compiled source
`aps_paper_revision.tex`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment Radiation Transport in Special Relativity*
- **Author(s)**: Joseph Hunter, Eirik Endeve, M. Paul Laiu, Yulong Xing
- **Copyright**: Copyright © 2025 Joseph Hunter, Eirik Endeve, M. Paul Laiu, Yulong Xing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06388 (`arXiv:2501.06388`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every mathematical definition, lemma, proposition, corollary, theorem, algebraic
  closure realizability inequality, realizability-enforcing limiter property, and Appendix B
  contraction-mapping convergence result compiled in `aps_paper_revision.tex` is formalized in
  `namespace Papers.arxiv_2501_06388`. Section 5 (Numerical Results) and Appendix A (numerical
  sharpness plot of `a^ε_max`) consist of numerical benchmark simulations and plots with no formal
  theorem statements.
- **Exact Closure Assumption & Notes**: Following `aps_paper_revision.tex:1433`, the explicit
  flux-splitting analysis in Section 4 employs the exact closure assumption, while Lemma 12 and
  Appendix B analyze the explicit algebraic Minerbo Eddington factor (Section 2.2).
  Two minor boundary-case discrepancies in Lemmas 3 and 4 (where literal non-strict inequalities
  allow the zero moment `(0, 0) ∉ R`) are formally disproved and sharply repaired in
  `MomentRealizability.lean`; see [Formalization Notes](#formalization-notes), which also
  documents the positive limiter floor used in `thm_realizable_scheme`. All downstream results
  (Lemmas 9–10, Propositions 5–6, and Theorem 7) are proved in full under the paper's literal CFL
  condition. (In the compiled paper, Propositions 1–6 and Theorem 7 share a single sequential
  counter, and the two lemmas in Appendix B continue the lemma numbering as Lemmas 13 and 14.)

## Module Structure

- [`Papers/arxiv_2501_06388.lean`](Papers/arxiv_2501_06388/): Root umbrella exporting all seven
  submodules.
- [`Defs.lean`](Papers/arxiv_2501_06388/Defs.lean): Minkowski metric, Lorentz boost tetrad, uniform spherical measure
  (`TauCeti.Probability.uniformSphereMeasure`), comoving/Lagrangian/hat/Eulerian angular moments,
  realizable cone $\mathcal{R}$ and its closure $\overline{\mathcal{R}}$, energy-shift contraction
  $q(\omega)$, algebraic Minerbo closure, linear transformations $A(\mathbf{v})$ and
  $A(\mathbf{v})^{-1}$, and modified Richardson solver maps.
- [`MomentRealizability.lean`](Papers/arxiv_2501_06388/MomentRealizability.lean):
  - **Lemma 1** and **Corollary 1**: `realizable_add_smul_eulerian`,
    `realizable_add_smul_lagrangian`, `realizable_add_smul_of_dist`, `realizable_smul`,
    `realizable_sum_eulerian`.
  - **Propositions 1–4**: `prop_momentBoundsOrthonormalComoving`, `prop_momentBoundsLagrangian`,
    `prop_momentBoundsHat`, `prop_momentBoundsEulerian`.
  - **Energy-shift bound (Section 3.1)**: `abs_energyShiftQ_le_aMaxEps` (using
    `Matrix.IsHermitian.eigenvalues` for the spectral radius $\rho(C)$).
  - **Lemma 2**: `lemma_realizableflux_plus`, `lemma_realizableflux_minus`.
  - **Lemma 3**: `lemma_energy_1_counterexample`, `lemma_energy_1_closure`,
    `lemma_energy_1_strict`.
  - **Lemma 4**: `lemma_energy_2_counterexample`, `lemma_energy_2_closure_plus`,
    `lemma_energy_2_closure_minus`, `lemma_energy_2_strict_plus`,
    `lemma_energy_2_strict_minus`.
- [`ConvergenceAnalysis.lean`](Papers/arxiv_2501_06388/ConvergenceAnalysis.lean):
  - **Appendix B**: Fréchet differentiability `hasFDerivAt_vContractK`,
    **Lemma 13** (`lemma_appendix_1`), **Lemma 14** (`lemma_appendix_2`),
    Lipschitz mean-value bound (`norm_vContractK_sub_le`), contraction
    threshold $\|\mathbf{v}\| < 0.221075$ (`ltilde_lt_lorentzW`), Banach contraction
    (`momentConvMap_contraction`), and unique convergence (`momentConv_converges_unique`,
    `momentConv_converges_from_initial_guess`).
- [`IterativeSolvers.lean`](Papers/arxiv_2501_06388/IterativeSolvers.lean):
  - Linear conversion identities (`hatToConserved_conservedToHat`,
    `conservedToHat_hatToConserved`, `backwardEuler_conserved_iff_hat`).
  - **Lemma 5**: `lemma_realizable_hat_moments`.
  - **Lemma 6**: `lemma_momentconversion_realizable`.
  - **Lemma 11**: `lemma_realizable_collision_solver`,
    `lemma_realizable_collision_solver_algebraic`, `collisionMap_iterate_realizable_algebraic`,
    `collisionMap_limit_realizable_algebraic`.
  - **Lemma 12**: `sufficientCondition_nonneg`, `primToHat_algebraic_realizable`,
    `hatToConserved_realizable`, `lemma_12`.
- [`DGQuadrature.lean`](Papers/arxiv_2501_06388/DGQuadrature.lean):
  - Gauss–Lobatto–Legendre and Gauss–Legendre quadrature symmetry and polynomial exactness
    (`gaussLobattoUnitNodes_rev`, `gaussLobattoUnitRule_weights_rev`, `lgl_exact_momentPair`,
    `lgl_exact_momentPair_energy`).
  - IMEX PD-ARS (`imexPDARSTableau`, `imexPDARSShuOsher`) and SSPRK3 (`ssprk3ShuOsher`) tableaux,
    consistency/stiff-accuracy properties, CFL constants (`imexPDARSShuOsher_cHatMin`,
    `ssprk3ShuOsher_cHatMin`), and Butcher-to-Shu–Osher equivalence
    (`imexPDARSTableau_isDAEStageSolution_iff_shuOsher`).
  - Lax–Friedrichs spatial/energy numerical fluxes, 1D explicit operators `gammaSpace` and
    `gammaEnergy`, phase-space elements `DGElement`, and tensor-product forward Euler identity
    `uExplicitStep_eq_forwardEuler`.
- [`ExplicitUpdate.lean`](Papers/arxiv_2501_06388/ExplicitUpdate.lean):
  - **Lemma 7**: `lemma_Ui_realizable`.
  - **Lemma 8**: `lemma_Gamma_realizable_space`, `lemma_Gamma_realizable_space_integral`.
  - **Lemma 9**: `lemma_Gamma_realizable_energy`, `lemma_Gamma_realizable_energy_integral`.
  - **Lemma 10**: `lemma_Uij_realizable`.
  - **Proposition 5**: `prop_explicit_step_realizable`.
  - **Section 4.4 Realizability-Enforcing Limiter**: `existsUnique_boundary_psi`,
    `limitMoments_preserves_cellAvg`, `limitMoments_realizable`,
    `limitMoments_realizable_zeroFloor`.
- [`MainTheorem.lean`](Papers/arxiv_2501_06388/MainTheorem.lean):
  - Fixed-point equivalence for the implicit stage equation (`implicit_update_eq_of_collisionMap_fixedPoint`).
  - **Proposition 6**: `prop_realizable_stage_values_of_explicit`,
    `prop_realizable_stage_values`.
  - **Theorem 7**: `thm_realizable_scheme`.
  - Joint non-vacuity witnesses: `joint_nonvacuous_relativistic_imexPDARS`,
    `joint_nonvacuous_collisional_imexPDARS`.

## Formalization Notes

This section documents minor boundary-case discrepancies identified in the compiled LaTeX source
`aps_paper_revision.tex` (`arXiv:2501.06388`) during formalization—together with formal
counterexamples and sharp repairs proved under standard Lean axioms—as well as the positive
limiter-floor parameter used in `thm_realizable_scheme`. All downstream results (Lemmas 9–10,
Propositions 5–6, and Theorem 7) remain valid and are proved in full without weakening.

### 1. Lemma 3 (`aps_paper_revision.tex:1464-1483`)

- **Compiled statement**: Given $f \in \mathfrak{R}$ and $\alpha \ge 0$ with
  $0 \le \alpha a^\varepsilon \le W + v^\mu \ell_\mu = E / \varepsilon$, the paper asserts
  $\mathbf{U} - \alpha a^\varepsilon \widetilde{\mathbf{U}} \in \mathcal{R}$, where the realizable
  set $\mathcal{R}$ requires strictly positive zeroth moment ($\mathscr{J} > 0$,
  `aps_paper_revision.tex:627`).
- **Boundary counterexample**: When $\mathbf{v} = \mathbf{0}$ (so $W = 1$ and $E / \varepsilon \equiv 1$
  identically on $\mathbb{S}^2$), $\varepsilon = 1$, $f \equiv 1$, and $\alpha a^\varepsilon = 1$,
  every hypothesis holds, yet
  $\mathbf{U} - \alpha a^\varepsilon \widetilde{\mathbf{U}} = (0, \mathbf{0}) \notin \mathcal{R}$.
  Formalized in `Papers.arxiv_2501_06388.lemma_energy_1_counterexample`.
- **Sharp repair**:
  - Under the literal non-strict bound $\alpha a^\varepsilon \le W + \ell^0$ on $\mathbb{S}^2$,
    $\mathbf{U} - \alpha a^\varepsilon \widetilde{\mathbf{U}}$ lies in the closed realizable cone
    $\overline{\mathcal{R}}$ (`Papers.arxiv_2501_06388.lemma_energy_1_closure`).
  - Under the strict bound $\alpha a^\varepsilon < W(1 - \|\mathbf{v}\|)$ — or even the non-strict
    bound $\alpha a^\varepsilon \le W(1 - \|\mathbf{v}\|)$ whenever $\mathbf{v} \neq \mathbf{0}$
    (since equality holds at most at the single antipodal direction on $\mathbb{S}^2$, a set of
    measure zero) — $\mathbf{U} - \alpha a^\varepsilon \widetilde{\mathbf{U}}$ lies strictly in
    $\mathcal{R}$ (`Papers.arxiv_2501_06388.lemma_energy_1_strict`).
- **Downstream impact**: None. In Lemma 9, the boundary terms from Lemma 3 are added to strictly
  realizable interior LGL quadrature nodes (which exist whenever $M_\varepsilon = m_\varepsilon + 1 \ge 3$,
  i.e., $m_\varepsilon \ge 2$, guaranteed by the exactness condition
  $M_\varepsilon \ge (k + 5)/2 \ge 2.5$), so closed-cone realizability suffices to preserve strict
  realizability of $\Gamma^\varepsilon$ under the exact literal CFL condition of the paper.

### 2. Lemma 4 (`aps_paper_revision.tex:1484-1507`)

- **Compiled statement**: Given $f \in \mathfrak{R}$ and $a_{\max}^\varepsilon \ge |q|$, the paper
  asserts $\widetilde{\mathbf{U}} \pm (a_{\max}^\varepsilon)^{-1} \mathbf{F}^\varepsilon \in \mathcal{R}$.
- **Boundary counterexample**: When $\mathbf{v} = \mathbf{0}$, $\partial_i u_j = \delta_{ij}$
  (spatial identity velocity gradient, zero time derivatives $\partial_t u_\rho = 0$ and
  $\partial_\mu u_0 = 0$, matching the paper's standing steady-background assumption),
  $\varepsilon = 1$, and $f \equiv 1$, one has $q(\omega) \equiv 1$ on $\mathbb{S}^2$ and
  $a_{\max}^\varepsilon = 1 > 0$ (from the upper bound in Section 3.1), so
  $1 - q / a_{\max}^\varepsilon \equiv 0$ and
  $\widetilde{\mathbf{U}} + (a_{\max}^\varepsilon)^{-1} \mathbf{F}^\varepsilon = (0, \mathbf{0}) \notin \mathcal{R}$
  (recalling $\mathbf{F}^\varepsilon$ carries a minus sign in the compact system of Section 3.1).
  Formalized in `Papers.arxiv_2501_06388.lemma_energy_2_counterexample`.
- **Sharp repair**:
  - Under the literal non-strict bound $|q(\omega)| \le a_{\max}^\varepsilon$ (with
    $a_{\max}^\varepsilon > 0$), both
    $\widetilde{\mathbf{U}} \pm (a_{\max}^\varepsilon)^{-1} \mathbf{F}^\varepsilon$ lie in the
    closed realizable cone $\overline{\mathcal{R}}$
    (`Papers.arxiv_2501_06388.lemma_energy_2_closure_plus`,
    `Papers.arxiv_2501_06388.lemma_energy_2_closure_minus`).
  - Under the strict bound $|q(\omega)| < a_{\max}^\varepsilon$ (or $q(\omega) \neq \pm a_{\max}^\varepsilon$
    a.e.), both lie strictly in $\mathcal{R}$
    (`Papers.arxiv_2501_06388.lemma_energy_2_strict_plus`,
    `Papers.arxiv_2501_06388.lemma_energy_2_strict_minus`).
- **Downstream impact**: None. As with Lemma 3, closed-cone realizability of the boundary flux
  splitting terms combines with the strictly realizable interior LGL terms in Lemma 9 to prove
  strict realizability of $\Gamma^\varepsilon$, Lemma 10, Proposition 5, Proposition 6, and
  Theorem 7 under the paper's literal CFL condition.

### 3. Section 4.4 Realizability-Enforcing Limiter Floor in Theorem 7

- **Paper convention vs. formalization**: Section 4.4 presents the two-step realizability-enforcing
  limiter with literal energy floor $m = 0$. In `MainTheorem.lean`,
  `Papers.arxiv_2501_06388.thm_realizable_scheme` takes a positive limiter floor parameter
  satisfying `0 < mFloor i E ≤ E` (applied via `Papers.arxiv_2501_06388.limitMoments_realizable`),
  which guarantees strictly positive limited energy density ($\mathcal{E} > 0$, hence membership in
  $\mathcal{R}$) at every quadrature node without additional non-degeneracy hypotheses.
- **Literal zero-floor counterpart**: The literal $m = 0$ case is formalized separately in
  `ExplicitUpdate.lean` as `Papers.arxiv_2501_06388.limitMoments_realizable_zeroFloor`, which proves
  realizability for $m = 0$ under the explicit non-vanishing condition
  `limitEnergy 0 U_K U q ≠ 0`.
