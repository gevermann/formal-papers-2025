# Dynamics and Control of Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among Predators (`arXiv:2504.18035v1`)

Lean 4 formalization of D Bhanu Prakash and D K K Vamsi, *Dynamics and Control of Additional Food
Provided Prey-Predator Systems exhibiting Holling Type-III Functional Response and Intra-specific
Competition among Predators* (`arXiv:2504.18035v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern compiled LaTeX statements in D Bhanu Prakash and D K K Vamsi,
*Dynamics and Control of Additional Food Provided Prey-Predator Systems exhibiting Holling
Type-III Functional Response and Intra-specific Competition among Predators* (`arXiv:2504.18035v1`),
and are accompanied by machine-checked counterexamples on genuine parameter tuples in
[`Errata.lean`](Papers/arxiv_2504_18035/Errata.lean).

1. **Section 4, Lemma 4.1 (lines 322 and 393) — missing `(δ - m)` factor in the
   lower bound on `x^*`**:
   - *Source statement*: Claims that any positive interior equilibrium `(x^*, y^*)` satisfies
     `ε / (1 + ε / γ) < x^* < γ`.
   - *Discrepancy*: Clearing denominators in the predator nullcline gives
     `ε y^* (1 + x^{*2} + α ξ) = (δ - m) x^{*2} + δ ξ - m (1 + α ξ)`. With
     `y^* = (1 - x^*/γ)(1 + x^{*2} + α ξ)/x^*` and `α ≥ 1` (or `δ ξ ≥ m (1 + α ξ)`), the sharp
     positive-quadrant lower bound is `ε / ((δ - m) + ε / γ) < x^*` (and when
     `δ ξ < m (1 + α ξ)` with `α < 1`, the bound also depends on `m (1 + α ξ) - δ ξ`). Omitting
     `(δ - m)` fails whenever `δ - m > 1`.
   - *Counterexample & repair*: At `γ = 1, α = 1, ξ = 1, δ = 20, m = 1, ε = 1`, an interior
     equilibrium `(x^*, y^*)` exists and satisfies `1/20 < x^* < 1/2 = ε / (1 + ε / γ)`
     (`erratum_lemma_3iscdintcond_lower_bound`). The sharp amended bounds are proved in
     `interiorEquilibrium_fst_gt_of_one_le_alpha`, `interiorEquilibrium_fst_gt_general`, and
     `lemma_3iscdintcond_repaired` in [`Equilibria.lean`](Papers/arxiv_2504_18035/Equilibria.lean).

2. **Subsection 5.1, Theorem 5.4(b) (line 399) — `"saddle otherwise"`**:
   - *Source statement*: States that an interior equilibrium `(x^*, y^*)` is locally
     asymptotically stable when `x^* > ε / (1 + ε / γ)` and `x^* < √(1 + α ξ)`, and is a
     `"saddle otherwise"`.
   - *Discrepancy*: Violating the upper threshold `x^* < √(1 + α ξ)` still leaves `Det J(x^*, y^*) > 0`
     until the saddle-node curve is crossed, producing an unstable focus or node (`Tr J > 0`,
     `Det J > 0`, as in the Hopf regime of Subsection 6.3) rather than a saddle (`Det J < 0`).
     Likewise, violating the un-rescaled lower threshold `x^* > ε / (1 + ε / γ)` can still yield
     a locally asymptotically stable equilibrium (`Tr J < 0`, `Det J > 0`).
   - *Counterexample & repair*: Both failure modes are verified in `erratum_thm_inteqstab3iscd_part_b`
     (at the Subsection 6.3 benchmark with `ε = 7/200` and at `γ = 1, δ = 20, m = 1, ε = 1,
     α = 1, ξ = 1`). The exact Routh–Hurwitz sign trichotomy is formalized in
     `charpoly_rescaledJacobian_interior_trichotomy`, `not_isLyapunovStable_interior_of_det_neg`,
     and `not_isLyapunovStable_interior_of_trace_pos_det_pos` in [`Stability.lean`](Papers/arxiv_2504_18035/Stability.lean).

3. **Subsection 6.1, line 466 — missing denominator in `W^T [D^2 H(E_1; ξ^*)(V, V)]`**:
   - *Source statement*: Evaluates `W^T [D^2 H(E_1; ξ^*)(V, V)]` on line 466 as
     `-2 ε (1 + α ξ^* + γ^2)^3 - 4 δ γ^3 (1 + α ξ^* - ξ^*)`.
   - *Discrepancy*: The vector `D^2 H(E_1; ξ^*)(V, V)` on line 457 carries the positive denominator
     `γ^4 (1 + α ξ^* + γ^2)` in its second component, which was dropped when pairing with
     `W = (0, 1)^T`.
   - *Counterexample & repair*: At `γ = 1, α = 1, ε = 1/2, δ = 8, m = 6, ξ^* = 2`, the true
     pairing equals `-24`, whereas the un-normalized numerator equals `-96`
     (`erratum_sec6_1_W_dot_D2H_denominator`). The exact identity is proved in
     `sotomayor_eqOne_W_dot_D2H_VV` in [`Bifurcation.lean`](Papers/arxiv_2504_18035/Bifurcation.lean).

4. **Subsection 6.2, lines 484–486, 509, 533, and 540 — transcritical collision `E_2(ξ^*) = E_0`
   misidentified as a saddle-node bifurcation of `E_2` and `E^*`**:
   - *Source statement*: Claims that at `ξ^* = m / (δ - m α)`, the system undergoes a saddle-node
     bifurcation around `E_2` with `W^T H_ξ(E_2; ξ^*) ≠ 0` (lines 484–486, 509, 533) and that the
     interior equilibrium `E^*` collides with `E_2` at `ξ = ξ^*` (line 540).
   - *Discrepancy*: At `ξ^* = m / (δ - m α)`, `δ ξ^* - m (1 + α ξ^*) = 0`, so the predator-axis
     equilibrium `E_2(ξ^*) = (0, (δ ξ^* - m(1 + α ξ^*))/(ε(1 + α ξ^*)))` equals `(0, 0) = E_0`.
     Because `(0, 0)` is an equilibrium for every `ξ`, `∂_ξ H(0, 0; ξ^*) = (0, 0)` and
     `W^T H_ξ(E_2(ξ^*); ξ^*) = 0` (violating Sotomayor's saddle-node transversality condition).
     Instead, `E_2(ξ)` crosses `E_0` in a transcritical bifurcation along the invariant `y`-axis,
     while any positive interior equilibrium `E^*` has `x^* > ε / ((δ - m) + ε / γ) > 0` and
     remains bounded away from `(0, 0)`.
   - *Counterexample & repair*: Verified at `γ = 1, α = 1, ε = 1/2, δ = 8, m = 6, ξ^* = 3` in
     `erratum_sec6_2_saddle_node_at_eqTwo` and `sotomayor_eqTwo_collision_derivatives` in
     [`Bifurcation.lean`](Papers/arxiv_2504_18035/Bifurcation.lean).

5. **Sections 7–8, lines 616, 632, and 640 — coexistence stability claimed in regions
   `A_{13}, A_{14}, A_{25}, A_{35}` where `φ_2(α, ξ) < 0`**:
   - *Source statement*: States that in regions `A_{13}, A_{14}, A_{25}, A_{35}` (where
     `φ_2(α, ξ) = δ(γ^2 + ξ) - m(1 + γ^2 + α ξ) < 0`), both the axial equilibrium `E_1` and the
     interior equilibrium `E^*` are stable.
   - *Discrepancy*: Any positive interior equilibrium satisfies `0 < x^* < γ`, so `x^{*2} < γ^2`.
     When `φ_2(α, ξ) < 0` and `δ ≥ m`, we have `(δ - m) x^{*2} + δ ξ - m(1 + α ξ) <
     (δ - m) γ^2 + δ ξ - m(1 + α ξ) = φ_2(α, ξ) < 0`, contradicting
     `ε y^* (1 + x^{*2} + α ξ) > 0`. Thus **no** positive interior equilibrium `E^*` exists in
     those subregions; `E_1` is locally asymptotically stable and `E_2` does not exist in `posQuad`.
   - *Counterexample & repair*: Verified at `γ = 1, δ = 2, m = 1, ε = 1, α = 3, ξ = 1`
     (`φ_2(3, 1) = -1 < 0`) in `erratum_sec7_8_bistability_when_phiTwo_neg` and
     `phiTwo_neg_imp_eqOne_stable_and_no_eqTwo` in [`GlobalDynamics.lean`](Papers/arxiv_2504_18035/GlobalDynamics.lean).

6. **Subsection 9.1, Equation (17) (line 778) — `-2ε` instead of `-ε y` and
   uncancelled `(1 + α ξ)` factors in the singular `α`-arc identity**:
   - *Source statement*: Writes the second singular-arc differentiation identity for quality
     control `α(t)` as
     `p(t) = q(t) [ (1 - x/γ)(1 + x^2 + α ξ)(δ - m - 2ε) / (x (1 + α ξ)) - (δ (x^2 + ξ) - m (1 + x^2 + α ξ)) / (1 + α ξ) ]`.
   - *Discrepancy*: Differentiating `p x^2 = q (δ - m - ε y) x y` along the dilated system yields
     `(δ - m - ε y)` (from `∂_y (-m y - ε y^2) = -m - 2 ε y`, combined with the singular-arc
     relation `p x = q (δ - m - ε y) y`), not `(δ - m - 2ε)`, and the `(1 + α ξ)` factor from
     `x y = (1 - x/γ)(1 + x^2 + α ξ)` cancels in the first term.
   - *Counterexample & repair*: Verified numerically in `erratum_sec9_1_singular_arc_alpha_second_eq`,
     with the exact singular-arc identity proved in `singularArc_alpha_second_eq_repaired` in
     [`OptimalControl.lean`](Papers/arxiv_2504_18035/OptimalControl.lean).

## Source & Attribution

- **Title**: Dynamics and Control of Additional Food Provided Prey-Predator Systems exhibiting
  Holling Type-III Functional Response and Intra-specific Competition among Predators
- **Authors**: D Bhanu Prakash, D K K Vamsi
- **Version & URL**: `arXiv:2504.18035v1` (<https://arxiv.org/abs/2504.18035>)
- **Copyright**: Copyright (c) 2025 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation notice**: Mathematical definitions, statements, and proofs from `arXiv:2504.18035v1`
  were translated and formalized in Lean 4 with machine-checked repairs for six source discrepancies
  (see `## Formalization Notes`); no endorsement by the original authors is implied.

## Scope & Summary of Results

All analytical results across Sections 2–9 of `arXiv:2504.18035v1` are formalized under standard
Lean axioms (numerical ODE plots and continuation figures in the paper are represented via their
analytical bifurcation/existence theorems rather than floating-point trajectory discretization):

| Paper Section | Module | Main Formalized Declarations |
|:--- |:--- |:--- |
| Sections 2–3 | [`Model.lean`](Papers/arxiv_2504_18035/Model.lean) | `unscaledNoAddFoodField`, `unscaledField`, `rescaledField`, `rescaledSol_iff_unscaledSol`, `mem_posQuad_of_isLocalForwardODESol`, `isPositivelyInvariant_posQuad`, `lyapunovSum_le_exp_bound`, `existsUnique_globalForwardODESol_posQuad`, `eventually_lyapunovSum_le` |
| Section 4 | [`Equilibria.lean`](Papers/arxiv_2504_18035/Equilibria.lean) | `preyNullcline`, `predatorNullcline`, `eqZero`, `eqOne`, `eqTwo`, `interiorPoly`, `interiorEquilibrium_iff`, `interiorEquilibrium_ncard_le_five`, `exists_interiorEquilibrium`, `interiorEquilibrium_fst_gt_of_one_le_alpha`, `lemma_3iscdintcond_repaired` |
| Section 5 | [`Stability.lean`](Papers/arxiv_2504_18035/Stability.lean) | `rescaledJacobian`, `hasFDerivAt_rescaledField`, `not_isLyapunovStable_eqZero`, `isLocallyAsymptoticallyStable_eqOne`, `not_isLyapunovStable_eqOne`, `not_isLyapunovStable_eqTwo_of_nonneg`, `isLocallyAsymptoticallyStable_interior`, `charpoly_rescaledJacobian_interior_trichotomy`, `not_isLyapunovStable_interior_of_eps_zero` |
| Section 6 | [`Bifurcation.lean`](Papers/arxiv_2504_18035/Bifurcation.lean), [`HopfHysteresis.lean`](Papers/arxiv_2504_18035/HopfHysteresis.lean) | `transcriticalXiOne`, `sotomayor_eqOne_W_dot_Hxi`, `sotomayor_eqOne_W_dot_DHxi_V`, `sotomayor_eqOne_W_dot_D2H_VV`, `transcritical_eqOne_stability_exchange`, `criticalXiTwo`, `eqTwo_at_criticalXiTwo`, `sotomayor_eqTwo_collision_derivatives`, `hopf_benchmark_det_pos`, `hopf_benchmark_unstable_at_035`, `hopf_benchmark_stable_at_045`, `hopf_benchmark_exists_critical_eps`, `hysteresisEpsOfX`, `hysteresis_three_interiorEquilibria`, `hysteresis_two_folds`, `hysteresis_bistability_at_013` |
| Sections 7–8 | [`GlobalDynamics.lean`](Papers/arxiv_2504_18035/GlobalDynamics.lean) | `phiOne`, `phiTwo`, `phiThree`, `regionR1`, `regionR2`, `regionR3`, `regionR1_witness`, `regionR2_witness`, `regionR3_witness`, `phiTwo_pos_imp_exists_interior_and_eqOne_saddle`, `phiTwo_neg_imp_eqOne_stable_and_no_eqTwo`, `phiOne_pos_imp_eqZero_unstableNode_and_eqTwo_saddle`, `pest_eradication_impossible`, `pest_dominance_avoided_of_phiTwo_pos`, `minPestEquilibriumBound`, `strictMonoOn_minPestEquilibriumBound` |
| Section 9 (Time Dilation & Trajectory Bounds) | [`TimeDilation.lean`](Papers/arxiv_2504_18035/TimeDilation.lean), [`DilatedTrajectories.lean`](Papers/arxiv_2504_18035/DilatedTrajectories.lean) | `dilatedField`, `dilatedField_eq_smul_rescaledField`, `dilatedHamiltonian`, `alphaSwitchFn`, `xiSwitchFn`, `timeDilation_forward`, `timeDilation_backward`, `dilatedField_jacobian_fderiv`, `dilated_traj_mem_posQuad_and_box` |
| Section 9 (Subsections 9.1–9.2) | [`DilatedPMP.lean`](Papers/arxiv_2504_18035/DilatedPMP.lean), [`OptimalControl.lean`](Papers/arxiv_2504_18035/OptimalControl.lean) | `pontryagin_maximum_principle_dilated`, `pontryagin_maximum_principle_alphaControl`, `optimalControl_alpha_bangBang`, `singularArc_alpha_first_eq`, `singularArc_alpha_second_eq_repaired`, `pontryagin_maximum_principle_xiControl`, `optimalControl_xi_bangBang`, `singularArc_xi_first_eq`, `singularArc_xi_second_eq` |
| Formalization Notes Counterexamples | [`Errata.lean`](Papers/arxiv_2504_18035/Errata.lean) | `erratum_lemma_3iscdintcond_lower_bound`, `erratum_thm_inteqstab3iscd_part_b`, `erratum_sec6_1_W_dot_D2H_denominator`, `erratum_sec6_2_saddle_node_at_eqTwo`, `erratum_sec7_8_bistability_when_phiTwo_neg`, `erratum_sec9_1_singular_arc_alpha_second_eq` |

Six compiled statements in `arXiv:2504.18035v1` require minor corrections (a missing `(δ - m)` factor
in the lower bound of Lemma 4.1, the `"saddle otherwise"` clause of Theorem 5.4(b), an omitted
denominator in `W^T D^2 H(E_1; ξ^*)(V, V)` in Subsection 6.1, misclassifying the transcritical
collision `E_2(ξ^*) = E_0` as a saddle-node bifurcation in Subsection 6.2, claiming coexistence
stability when `φ_2(α, ξ) < 0` in Sections 7–8, and a `-2ε` vs `-ε y` coefficient in the second
singular-arc equation of Subsection 9.1). Each is documented with a compiling counterexample and
adjusted formulation in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2504_18035/Errata.lean).
