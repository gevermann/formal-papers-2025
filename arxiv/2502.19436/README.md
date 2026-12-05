# Multiscale Numerical Methods for Isothermal Fluid Models of Confined Plasmas

Lean 4 formalization of the mathematical models, asymptotic limit analyses, staggered and
collocated discretizations, linear-solver residual estimates, and asymptotic-preserving (AP)
schemes in **Chang Yang and Fabrice Deluzet**, *Multiscale numerical methods for isothermal fluid
models of confined plasmas* (`arXiv:2502.19436v1`).

## Formalization Notes

The core asymptotic-preserving methodology and residual-amplification results of Chang Yang and
Fabrice Deluzet (`arXiv:2502.19436v1`, `paper-arxiv.tex`) hold as stated. During formalization we
recorded three typographical exponent/sign discrepancies in intermediate display formulas, each
verified with a Lean counterexample on genuine positive-parameter carriers and paired with the
physically consistent amended statement:

1. **Dimensionless collision parameter in Table 1 (`paper-arxiv.tex`, line 194, `arXiv:2502.19436v1`)**:
   - *Source formula*: Table 1 lists $\kappa_\alpha = \bar{\nu}_\alpha / \bar{t}$ ("Number of
     collisions during a typical time"), whereas line 196 lists the analogous cyclotron parameter
     as $\Omega_\alpha = \omega_{c,\alpha} \bar{t}$.
   - *Discrepancy*: Dividing the dimensional collisional drag $-m_\alpha \nu_\alpha n_\alpha
     \mathbf{u}_\alpha$ in Eq. `\eqref{eq:isothermal}` (`paper-arxiv.tex`, line 145) by the
     pressure-gradient scale $k_B \bar{T}_\alpha \bar{n} / \bar{x}$ yields the dimensionless
     coefficient $M_\alpha^2 (\bar{\nu}_\alpha \bar{t})$ in Eq. `\eqref{dimensionlessEP}` (lines
     210 and 218). When $\bar{t} \neq 1$ (for instance $\bar{t} = 10^{-3}\,\mathrm{s}$ in the
     HIT-PSI table `\label{tab:physics}`, line 1088) and $\bar{\nu}_\alpha > 0$, substituting
     $\bar{\nu}_\alpha / \bar{t}$ differs from the nondimensionalized drag coefficient by a factor
     of $\bar{t}^2$.
   - *Counterexample and repair (`Papers/arxiv_2502_19436/Model.lean`)*:
     `collisionNumberPrinted_rescaling_ne` (and its HIT-PSI specialization
     `collisionNumberPrinted_hitPsi_ne`) proves the inequality for positive physical scales with
     $\bar{t} \neq 1$, while `momentum_collision_rescaling_coeff` proves exact rescaling with
     `collisionNumber νBar tBar := νBar * tBar`.

2. **Electric-potential coupling sign in the Alternative Implicit Scheme (`paper-arxiv.tex`, line
   414, `\eqref{eqs:alternative:implicit:scheme:b}`, and Proposition
   `\label{prop:alternative:implicit:basic:singular}`, lines 420–425, `arXiv:2502.19436v1`)**:
   - *Source formula*: Eq. `\eqref{eqs:alternative:implicit:scheme:b}` writes
     $-\Delta_{\parallel, n_e^k}^h \phi^{k+1} = -[\xi \mathrm{Id} - \Delta_{\parallel, T_e}^h]
     n_e^{k+1} + \xi F_2$ (reflecting $+n_e^k \nabla_\parallel \phi^{k+1}$ in `\eqref{sys:momentum}`
     line 306 rather than $-n_e^k \nabla_\parallel \phi^{k+1}$ from $E = -\nabla \phi$ as used in
     `\eqref{sys:parallel:impilicit:c}`, `\eqref{eq:def:kappa}`, and `\eqref{sys:def:AP:parallel:c}`).
   - *Discrepancy*: At $\lambda = 0$ the printed system is lower-triangular after variable swap and
     well-posed for all $\xi \ge 0$ (`isUnit_altImplicitPrintedBlockOp_zero_lam`), matching the
     proof at $\lambda = 0$ on line 424. However, in the pure drift limit $\varepsilon_{M,e} = 0$
     ($\xi = 0$) with $\lambda > 0$, eliminating $n_e^{k+1} = \lambda^2 \Delta_\parallel \phi^{k+1}
     + n_i^{k+1}$ from printed `\eqref{eqs:alternative:implicit:scheme:b}` yields the operator
     $(-\Delta_{\parallel, n_e^k}^h) - \lambda^2 (-\Delta_{\parallel, T_e}^h)(-\Delta_\parallel)$,
     whose difference of positive elliptic operators can have a nontrivial kernel.
   - *Counterexample and repair (`Papers/arxiv_2502_19436/ImplicitScheme.lean`)*:
     `not_isUnit_altImplicitPrinted_staggered_drift` constructs an explicit nonzero kernel element
     on the two-cell staggered grid `Fin 1 × Fin 2` with $\Delta y = 1$, $T_e = 1$, uniform face
     density $n_e^k = 1$, $\xi = 0$, and $\lambda = (\sqrt{5} - 1) / 2 > 0$, where all three
     staggered operators $-\Delta_\parallel^h, -\Delta_{\parallel, n_e^k}^h,
     -\Delta_{\parallel, T_e}^h$ are symmetric positive definite (`IsStrictlyPositive`). With the
     physically consistent sign $-\Delta_{\parallel, n_e^k}^h \phi^{k+1} = [\xi \mathrm{Id} -
     \Delta_{\parallel, T_e}^h] n_e^{k+1} - \xi F_2$ (`altImplicitBlockOp`), the eliminated
     operator is $(-\Delta_{\parallel, n_e^k}^h) + \lambda^2 (\xi \mathrm{Id} +
     (-\Delta_{\parallel, T_e}^h))(-\Delta_\parallel^h)$, and `isUnit_altImplicitBlockOp` (and
     `staggered_isUnit_altImplicitBlockOp`) establishes invertibility and unique solvability for
     all $\lambda \in \mathbb{R}$ and $\xi \ge 0$.

3. **Acoustic-term sign in the two-step post-processing AP formulation (`paper-arxiv.tex`, line
   798, `\eqref{sys:def:AP:alternative:parallel:c}`, `arXiv:2502.19436v1`)**:
   - *Source formula*: Subsection 3.4 introduces Eqs. `\eqref{sys:def:AP:alternative:parallel}` as
     a two-step reformulation of the coupled AP scheme `\eqref{sys:def:AP:parallel}`, writing
     $-\nabla_\parallel^h \cdot (n_{e,h}^k \nabla_\parallel^h \phi_h^{k+1}) =
     -\nabla_\parallel^h \cdot (T_e \nabla_\parallel^h n_{e,h}^{k+1}) +
     \frac{\varepsilon_{M,e}}{\Delta t^2}(\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ in line 798
     alongside $-\Delta_\parallel^h \kappa_{e,h}^{k+1} = (\Delta t)^{-2}(\widetilde{n}_{e,h}^k -
     n_{e,h}^{k+1})$ in line 806.
   - *Discrepancy*: Substituting $\Delta_\parallel^h \kappa_{e,h}^{k+1} = -(\Delta t)^{-2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ from line 806 (and `\eqref{sys:def:AP:parallel:b}`,
     line 675) into $+\varepsilon_{M,e} \Delta_\parallel^h \kappa_{e,h}^{k+1}$ in
     `\eqref{sys:def:AP:parallel:c}` (line 676) gives $-\frac{\varepsilon_{M,e}}{\Delta t^2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$ rather than $+\frac{\varepsilon_{M,e}}{\Delta t^2}
     (\widetilde{n}_{e,h}^k - n_{e,h}^{k+1})$. With the printed $+$ sign, the Step-1 matrix can
     become singular for positive parameters and disagrees with `\eqref{sys:def:AP:parallel}`
     whenever $n_{e,h}^{k+1} \neq \widetilde{n}_{e,h}^k$.
   - *Counterexample and repair (`Papers/arxiv_2502_19436/APScheme.lean`)*:
     `not_equivalent_and_not_isUnit_twoStepAPPrinted` proves on the two-cell staggered grid
     `Fin 1 × Fin 2` ($\Delta y = \Delta t = T_e = n_e^k = \lambda = 1$) at
     $\varepsilon_{M,e} = (5 - \sqrt{5}) / 2 > 0$ that `twoStepAPPrintedMatrix` has zero
     determinant and disagrees with the unique coupled AP solution, while `twoStepAPMatrix` (with
     the repaired minus sign) is proved equivalent to the coupled AP system
     (`twoStepAP_iff_apBlockMatrix`) and invertible across all $\lambda \in \mathbb{R}$ and
     $\varepsilon_{M,e} \ge 0$ (`isUnit_twoStepAPMatrix`).

## Source & Attribution

- **Title**: *Multiscale numerical methods for isothermal fluid models of confined plasmas*
- **Author(s)**: Chang Yang, Fabrice Deluzet
- **Copyright**: Copyright © 2025 Chang Yang, Fabrice Deluzet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19436 (`arXiv:2502.19436v1`); arXiv physics.plasm-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2502_19436` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
unproved conjecture hypotheses.

The formalization covers all mathematical definitions, hypotheses, propositions, proofs, remarks,
and analytical formulas in `paper-arxiv.tex` (`arXiv:2502.19436v1`, Sections 2–4 and Appendices
A–B). Empirical floating-point time-stepping plots in Section 4 (computed externally with MUMPS)
are numerical experiments outside deductive scope; all analytical initial/perturbed density
profiles, drift velocity relations, solver-residual amplification rates ($10^{-10} \times 10^6 =
10^{-4}$), neutral-collision profiles, sheath ionization balances, pre-sheath and wall potential
drops, and joint intended-domain instantiation on the `40 × 20` HIT-PSI staggered mesh are proved
in `Benchmarks.lean`. Three typographical sign/exponent discrepancies in display formulas of
`arXiv:2502.19436v1` are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`paper-arxiv.tex`, `arXiv:2502.19436v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 (`\label{sec:Modelling}`, Eqs. (2.1)–(2.4), Table 1) | `Papers/arxiv_2502_19436/Model.lean` | Dimensional and dimensionless bi-fluid isothermal electrostatic equations (`DimensionalPoissonEq`, `ContinuityEq`, `DimensionalMomentumEq`, `DimensionlessPoissonEq`, `DimensionlessMomentumEq`), exact PDE nondimensionalization equivalences (`dimensionalPoissonEq_iff_dimensionlessPoissonEq`, `continuityEq_rescaled_iff`, `dimensionalMomentumEq_iff_dimensionlessMomentumEq`), perpendicular diamagnetic + $E \times B$ drift balance and strong-field confinement (`electronPerpDrift_eq_of_drift_balance`, `electronPerpDrift_of_dimensionlessMomentumEq`, `tendsto_electronPerpDrift_zero`), parallel Boltzmann equilibrium (`boltzmann_parallel_iff`, `hasDerivAt_boltzmannDensity`), and quasi-neutral Poisson degeneracy (`dimensionlessPoissonEq_zero_iff`). |
| Sec. 3.1 & App. B (Eqs. (3.1)–(3.5)) | `Papers/arxiv_2502_19436/Model.lean` | Magnetic cross-product matrix (`magCrossMatrix`), 3D and 2D electron mobility matrices (`electronMobilityMatrix`, `perpMobilityMatrix`) with exact two-sided inverse identities (`lorentzMatrix_mul_electronMobilityMatrix`, `electron_momentum_step_iff`), parallel/perpendicular projections, and collisional ion/electron mobility matrices and parallel momentum damping (`collisionalMobilityMatrix`, `collisional_momentum_step_iff`, `collisional_parallel_momentum_step`, `collisionalDragFactor_inv_bounds`). |
| Sec. 3.2 (Defs. `\ref{def:staggered:operators}`, `\ref{def:upwinding}`, Hyp. `\ref{hyp:ellipticity:parallel}`, Rem. `\ref{rem:collocated}`) | `Papers/arxiv_2502_19436/StaggeredGrid.lean` | Staggered cell/edge parallel gradient and divergence (`staggeredInteriorGradY`, `staggeredDivY`, `extendZeroBottomFlux`), zero-bottom-flux telescoping and sharp $\ell^\infty$ residual bounds (`eq_dy_mul_sum_staggeredDivY_of_zero_bottom`, `norm_le_ny_mul_dy_mul_norm_staggeredDivY`, `norm_eq_ny_mul_dy_mul_norm_of_const_residual`), acoustic-free Rusanov viscosity upwinding with discrete mass conservation and energy dissipation (`rusanovViscosityEdgeFlux`, `sum_predictorDensityPar_eq_sum`, `rusanovViscosity_energy_dissipation_nonneg`), symmetric positive-definite staggered elliptic matrices (`posDef_negStaggeredEllipticMatrix`, `isStrictlyPositive_toEuclideanCLM_of_posDef`), and collocated $O(\Delta y^2)$ commutator bound and drift-limit divergence (`abs_collocated_electric_force_commutator_le`, `tendsto_collocated_boltzmann_drift_error_atTop`). |
| Sec. 3.1–3.2 (Props. `\ref{prop:implicit:basic:singular}`, `\ref{prop:alternative:implicit:basic:singular}`, `\ref{prop:quasineutral:limit}`, `\ref{prop:Bolzmann:equilibrium}`, `\ref{prop:unbounded:parallel:momentum}`, Rem. `\ref{remark:Alvarez}`) | `Papers/arxiv_2502_19436/ImplicitScheme.lean` | Hilbert-space and staggered-grid well-posedness in the quasi-neutral limit vs. singularity in the drift limit for the basic implicit scheme (`basicImplicitScheme_wellPosed_quasineutral_and_singular_drift`, `basicImplicitPrintedScheme_wellPosed_quasineutral_and_singular_drift`, `staggered_basicImplicitScheme_wellPosed_and_singular`), uniform well-posedness of the physically consistent alternative implicit scheme (`isUnit_altImplicitBlockOp`), Hall-mobility non-scalar divergence in magnetized plasmas (`perpDiv_mobility_grad_ne_smul_laplacian`), discrete quasi-neutral charge control (`norm_quasineutral_charge_density_eq_norm_residual`), Boltzmann residual control (`norm_boltzmannEdgeResidual_le_drift`), and $\varepsilon_{M,e}^{-1}$ parallel momentum amplification (`norm_implicitParallelMomentum_rate_eq`, `tendsto_implicitParallelMomentum_rate_atTop`). |
| Sec. 3.3–3.4 (Def. `\ref{def:AP:Scheme}`, Props. `\ref{Prop:Wellposedness:AP}`, `\ref{prop:AP:consistency:QN}`, `\ref{prop:}`, `\ref{prop:bounded:parallel:momentum}`, Eqs. `\eqref{sys:AP:total}`, `\eqref{sys:def:AP:alternative:parallel}`) | `Papers/arxiv_2502_19436/APScheme.lean` | $3 \times 3$ block AP system (`apBlockMatrix`), invertibility across quasi-neutral, drift, and combined limits (`isUnit_apBlockMatrix_zero_lam`, `isUnit_apBlockMatrix`, `isUnit_apBlockMatrix_staggered`), quasi-neutral and Boltzmann solver-residual bounds (`norm_ap_quasineutral_charge_density`, `norm_ap_boltzmann_staggered_le`), uniform boundedness and drift-limit convergence of the AP parallel and perpendicular momenta (`tendsto_apMomentumSol_drift_limit`, `exists_uniform_bound_apMomentumSol`, `tendsto_apPerpMomentumNext_drift`), full 5-unknown two-species AP system and explicit-ion decoupling (`twoSpeciesAP_reduces_to_apBlockMatrix`, `twoSpeciesAPApply_ion_decoupled`), and two-step post-processing AP equivalence (`twoStepAP_iff_apBlockMatrix`, `isUnit_twoStepAPMatrix`). |
| Sec. 4 & App. A | `Papers/arxiv_2502_19436/Benchmarks.lean` | HIT-PSI radial density and perturbation profiles (`hitPsiInitialDensity_bounds`, `hitPsiPerturbedDensity_pos`), radial confinement and poloidal drift scalings (`electronPerpDrift_radial_grad`, `perpMobilityMatrix_radial_grad`), joint verification on the `40 × 20` HIT-PSI mesh (`hitPsi_mesh_schemes_nonvacuity`), neutral-collision rate profiles (`neutralCollisionProfile_mem_Ioo`, `strictAnti_neutralCollisionProfile`), and sheath ionization mass balance and potential drops (`integral_sheathIonization_source_eq`, `presheathPotentialDrop_lt_wallPotentialDrop`, `wallPotentialDrop_sheath_massRatio`). |
