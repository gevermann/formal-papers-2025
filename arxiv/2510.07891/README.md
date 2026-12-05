# Formalization of `arxiv-2510.07891`

Lean 4 formalization of Miguel Bermudez, *Metric Signature as an Auxiliary Order Parameter: A Causal Viability Criterion* (`arXiv:2510.07891v1`, `signature_order_parameter_note.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Metric Signature as an Auxiliary Order Parameter: A Causal Viability Criterion*
- **Author(s)**: Miguel Bermudez
- **Copyright**: Copyright © 2026 Miguel Bermudez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07891 (`arXiv:2510.07891v1`); arXiv gr-qc (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Conventions

- **Root import**: `Papers/arxiv_2510_07891.lean` exports all nine modules in `namespace Papers.arxiv_2510_07891`.
- **Formalized scope**: Sections 1–4 and Equations `(1)`–`(26)` of `signature_order_parameter_note.tex` (with the brief condensed-matter $^3\mathrm{He}$ analogy paragraph in lines 327–340 noted as external background rather than a claim of the auxiliary-field model).
- **Signature convention bridge**: In `signature_order_parameter_note.tex` Eq. `(6)`, the canonical inertia representative $H_{p,q} = \mathrm{diag}((-1)^p, (+1)^q)$ (`signatureRep n p`) has $p$ negative (`-1`) entries and $q = n - p$ positive (`+1`) entries, so the viable 4D Lorentzian signature $(-+++)$ is $(p, q) = (1, 3)$ (`p = 1 : Fin 5`). In `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `g.signature x` returns `(sigPos, sigNeg) = (q, p)`, and `IsLorentzianMetric 3 g` characterizes `(3, 1)` (`p = 1`).

## Module Map & Source Correspondence

| Module | Source Scope | Key Declarations (`Papers.arxiv_2510_07891.*`) |
| :--- | :--- | :--- |
| `SignatureAction.lean` | Sec. 1 Eq. `(1)`, Sec. 2.1 Eqs. `(2)`–`(7)` | `compositeMetric`, `quarticPotential`, `o4TetradAction`, `o4FieldAction`, `signatureRep`, `exists_unique_signatureRep_o4_conj_four`, `stabilizerEquiv`, `hasFDerivAt_quarticPotential`, `nondegenerate_stationary_iff_sq_eq_one`, `exists_degenerate_stationary_point` |
| `BranchwiseAuxiliary.lean` | Sec. 2.1 Eq. `(2)`, Sec. 2.2 Eqs. `(8)`–`(14)` | `exists_sylvester_factorization`, `sylvester_ambiguity_iff`, `eventually_exists_sylvester_factorization`, `redefinedTetrad`, `signatureActionDensity_o4_invariant`, `signatureActionDensity_sylvester_eq`, `exists_gl_not_invariant_quarticPotential`, `tetrad_eom_iff`, `field_eom_iff`, `coupled_eom_implies_potential_eom`, `coupled_eom_iff_potential_eom`, `exists_field_eom_without_tetrad_eom_not_stationary` |
| `HessianAndWall.lean` | Sec. 2.2, Eqs. `(15)`–`(17)` & $\det H = 0$ barrier | `hessianForm`, `second_deriv_quarticPotential_signatureRep`, `isCompl_orbitTangent_transverse`, `hessianForm_pos_on_transverse`, `finrank_orbitTangentSubspace`, `finrank_transverseSubspace_four`, `finrank_ker_orbitTangentMap`, `exists_det_eq_zero_on_signature_change_path`, `exists_zero_eigenvalue_on_signature_change_path` |
| `CurvatureViability.lean` | Sec. 3, Eq. `(22)` ($g \mapsto -g$) | `negNondegenerateMetric_leviCivitaConnection`, `negNondegenerateMetric_curvatureTensor`, `negNondegenerateMetric_ricciTensor`, `negNondegenerateMetric_scalarCurvature_leviCivita`, `negNondegenerateMetric_scalarCurvature_sq`, `negNondegenerateMetric_volume`, `negNondegenerateMetric_dalembertian`, `negNondegenerateMetric_isLorentzianMetric_swap` |
| `StarobinskySpectralTest.lean` | Sec. 3, Eqs. `(18)`–`(24)` & curved witness | `starobinskyPoly`, `scalaronMassSq_eq_ratio`, `scalarTensorLagrangian_stationary_iff`, `scalarTensorLagrangian_eq_starobinskyPoly`, `minkowskiMetric4_dalembertian_cos`, `exists_tachyonic_mode_of_neg_massSq`, `branchwise_spectral_dichotomy`, `not_exists_rescaling_viable`, `curvedMetric4`, `isLorentzianMetric_curvedMetric4`, `curvedMetric4_scalarCurvature_zero`, `starobinskyLagrangian_negNondegenerateMetric_curvedMetric4_ne` |
| `PdeSymbolAndCauchy.lean` | Sec. 3, 5-branch symbol classification | `principalSymbol`, `IsEllipticSymbol`, `IsHyperbolicSymbol`, `IsUltrahyperbolicSymbol`, `isHyperbolicAlong_iff_discriminant_pos`, `metricMatrixAt`, `five_branch_pde_classification_at`, `ultrahyperbolic_no_definite_hyperplane_four_two` |
| `CauchyEvolutionAndEnergy.lean` | Sec. 3, Cauchy behavior across branches | `waveOp`, `waveOpReal`, `hadamard_exponential_blowup`, `hadamard_blowup_four_{zero,four,two}`, `characteristic_null_nonuniqueness`, `hypEnergy`, `hasDerivAt_hypEnergy_eq_zero`, `cauchy_uniqueness_wave`, `cauchy_uniqueness_four_{one,three}` |
| `CraigWeinsteinConstraint.lean` | Sec. 3, `(2, 2)` Fourier-cone constraint | `craigWeinstein_mode_constraint`, `InHyperbolicCone`, `cwSolution`, `craigWeinstein_fourier_wellPosed`, `craigWeinstein_constraint_nonlocal`, `craigWeinstein_cauchy_data_vanishes_if_compactSupport` |
| `CausalViabilityAndAnthropic.lean` | Sec. 3 synthesis, Sec. 3.1 Eqs. `(25)`–`(26)`, Sec. 4 | `IsCausallyViableBranch4`, `five_branch_pde_cauchy_synthesis`, `IsSpectrallyViableBranch4`, `IsViableBranch4`, `isViableBranch4_iff`, `IsCausallySpectrallyViableMetric`, `isCausallySpectrallyViableMetric_iff`, `signatureRepMetric4_branch_characterization`, `anthropic_bayes_formula`, `anthropic_unique_selection_of_filter`, `anthropic_prior_independence`, `anthropic_approx_zero_stability`, `anthropic_multi_branch_prior_dependence`, `anthropic_filter_nonvacuous_witness` |
