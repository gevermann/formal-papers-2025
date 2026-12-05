# The Closest Point Method for Surface PDEs with General Boundary Conditions (`arXiv:2511.17820`)

Lean 4 formalization of the analytical theory, boundary extrapolation estimates, embedding
formulation, and model-problem verifications from Tony Wong, Colin B. Macdonald, and Byungjoon Lee,
*The Closest Point Method for Surface PDEs with General Boundary Conditions* (`arXiv:2511.17820`).

## Formalization Notes

These notes record subtle order-of-accuracy distinctions encountered when formalizing Tony Wong,
Colin B. Macdonald, and Byungjoon Lee, *The Closest Point Method for Surface PDEs with General
Boundary Conditions* (`arXiv:2511.17820`, `main.tex`).

### 1. Boundary-Condition Error Order and Normal-Ray Degeneracy in Theorem 1 (`thm:BCext`, `main.tex:260-261`)

- **Source statement**: In `arXiv:2511.17820` (Theorem 1, `main.tex:260-261`), the theorem states
  that if $\bar{u} : \mathcal{B}(\mathcal{S}) \to \mathbb{R}$ satisfies the extrapolation formula
  (2.4) on $\mathcal{E}(\mathcal{S})$ and $\bar{u}(\bm{x}) = \bar{u}(\bar{\mathrm{cp}}(\bm{x}))$
  on $\mathcal{I}(\mathcal{S})$, then $\bar{u}|_{\partial\mathcal{S}}$ satisfies the boundary
  condition $\partial_{\mathbf{n}} u|_{\bm{y}} = j(\bm{y}, u(\bm{y}))$ to within
  $O(\|\bm{x} - \mathrm{cp}(\bm{x})\|^3)$.
- **Mathematical analysis**: In the proof (`main.tex:270-275`), the symmetric central difference
  (2.5) along $\{\bm{x}, r(\bm{x})\}$ approximates $\partial_{\mathbf{w}} \bar{u}|_{\mathrm{cp}(\bm{x})}$
  (where $\mathbf{w} = (\bm{x} - \mathrm{cp}(\bm{x})) / \|\bm{x} - \mathrm{cp}(\bm{x})\|$) with
  truncation error $O(\|\bm{x} - \mathrm{cp}(\bm{x})\|^2)$. Multiplying through by
  $2\|\bm{x} - \mathrm{cp}(\bm{x})\|$ yields an $O(\|\bm{x} - \mathrm{cp}(\bm{x})\|^3)$ residual
  in the extrapolation formula (2.4) itself—equivalently, in the weighted boundary residual
  $$2\langle \bm{x} - \mathrm{cp}(\bm{x}), \mathbf{n}\rangle \big(\partial_{\mathbf{n}}\bar{u}|_{\mathrm{cp}(\bm{x})} - j(\mathrm{cp}(\bm{x}), \bar{u}(\mathrm{cp}(\bm{x})))\big) = O(\|\bm{x} - \mathrm{cp}(\bm{x})\|^3).$$
  Recovering an unweighted bound on $|\partial_{\mathbf{n}}\bar{u}|_{\mathrm{cp}(\bm{x})} - j(\mathrm{cp}(\bm{x}), \bar{u}(\mathrm{cp}(\bm{x})))|$ requires dividing by $2\langle \bm{x} - \mathrm{cp}(\bm{x}), \mathbf{n}\rangle$:
  1. When $\bm{x} - \mathrm{cp}(\bm{x})$ is purely normal to $\mathcal{S}$ ($\langle \mathbf{w}, \mathbf{n}\rangle = 0$), the extrapolation formula (2.4) reduces to $\bar{u}(\bm{x}) = \bar{u}(\bar{\mathrm{cp}}(\bm{x}))$ independently of $j$, so it imposes no constraint on $\partial_{\mathbf{n}}\bar{u} - j$.
  2. When $\langle \mathbf{w}, \mathbf{n}\rangle \neq 0$, dividing the $O(\|\bm{x} - \mathrm{cp}(\bm{x})\|^3)$ weighted bound by $2\|\bm{x} - \mathrm{cp}(\bm{x})\|\,|\langle \mathbf{w}, \mathbf{n}\rangle|$ yields second-order accuracy
     $$\big|\partial_{\mathbf{n}}\bar{u}|_{\mathrm{cp}(\bm{x})} - j(\mathrm{cp}(\bm{x}), \bar{u}(\mathrm{cp}(\bm{x})))\big| = O(\|\bm{x} - \mathrm{cp}(\bm{x})\|^2),$$
     consistent with (2.5) and the second-order convergence observed in Section 3.
- **Formalization and compiling witnesses**:
  - `Papers.arxiv_2511_17820.extrapolationFormula_consistency_error` and
    `Papers.arxiv_2511_17820.boundaryCondition_weighted_error_of_extrapolationFormula` prove
    the exact $(M_3 / 3)\|\bm{x} - \mathrm{cp}(\bm{x})\|^3$ bounds for the extrapolation residual
    and weighted boundary residual.
  - `Papers.arxiv_2511_17820.boundaryCondition_error_of_extrapolationFormula` proves the sharp
    $(M_3 / (6|\langle \mathbf{w}, \mathbf{n}\rangle|))\|\bm{x} - \mathrm{cp}(\bm{x})\|^2$
    bound when $\langle \mathbf{w}, \mathbf{n}\rangle \neq 0$.
  - `Papers.arxiv_2511_17820.halfPlane_normalRay_extrapolation_witness` and
    `Papers.arxiv_2511_17820.halfPlane_coNormalRay_quadratic_error_witness` in
    [`Extrapolation.lean`](Papers/arxiv_2511_17820/Extrapolation.lean) construct explicit compiling counterexamples on the
    flat half-plane $\{(x_0, x_1, 0) : x_0 \le 0\}$ demonstrating both the normal-ray degeneracy
    and the exact $\frac{1}{6} h^2$ boundary residual for $\bar{u}(x_0, x_1, x_2) = \frac{1}{6}x_0^3$.

### 2. Co-Normal Approximation Error Order in Remark 2 (`rem:conormal_approximation`, `main.tex:340-341`)

- **Source statement**: In Remark 2 (`main.tex:340-341`), the paper writes that for
  $\bm{x}_i \in \mathcal{E}(\mathcal{S})$, the normalized vector
  $\tilde{\mathbf{n}}(\bm{x}_i) = (\mathrm{cp}(\bm{x}_i) - \bar{\mathrm{cp}}(\bm{x}_i)) / \|\mathrm{cp}(\bm{x}_i) - \bar{\mathrm{cp}}(\bm{x}_i)\|$
  approximates $\mathbf{n}(\bm{x}_i)$ to order $O(\|\bm{x}_i - \mathrm{cp}(\bm{x}_i)\|^2)$.
- **Mathematical analysis**: Taylor expansion gives
  $$\mathrm{cp}(\bm{x}_i) - \bar{\mathrm{cp}}(\bm{x}_i) = \langle \bm{x}_i - \mathrm{cp}(\bm{x}_i), \mathbf{n}\rangle\,\mathbf{n} + O(\|\bm{x}_i - \mathrm{cp}(\bm{x}_i)\|^2).$$
  Because the leading term has magnitude $|\langle \bm{x}_i - \mathrm{cp}(\bm{x}_i), \mathbf{n}\rangle| = O(\|\bm{x}_i - \mathrm{cp}(\bm{x}_i)\|)$, dividing by $\|\mathrm{cp}(\bm{x}_i) - \bar{\mathrm{cp}}(\bm{x}_i)\|$ yields an $O(\|\bm{x}_i - \mathrm{cp}(\bm{x}_i)\|)$ error in the unit vector $\tilde{\mathbf{n}}(\bm{x}_i)$ (when $\langle \mathbf{w}, \mathbf{n}\rangle \ge c_0 > 0$), while multiplying back by $2(\bm{x}_i - \mathrm{cp}(\bm{x}_i))$ restores the $O(\|\bm{x}_i - \mathrm{cp}(\bm{x}_i)\|^2)$ accuracy of the boundary weight $2\langle \bm{x}_i - \mathrm{cp}(\bm{x}_i), \tilde{\mathbf{n}}(\bm{x}_i)\rangle$ entering $\mathsf{D}_{i,i}$.
- **Formalization**:
  - `Papers.arxiv_2511_17820.cp_sub_modifiedClosestPoint_approx`,
    `Papers.arxiv_2511_17820.normalized_cp_diff_coNormal_error`, and
    `Papers.arxiv_2511_17820.extrapolation_weight_approx_error` in
    [`Embedding.lean`](Papers/arxiv_2511_17820/Embedding.lean) formalize all three estimates explicitly.

## Source & Attribution

- **Title**: *The Closest Point Method for Surface PDEs with General Boundary Conditions*
- **Author(s)**: Tony Wong, Colin B. Macdonald, Byungjoon Lee
- **Copyright**: Copyright © 2025 Tony Wong, Colin B. Macdonald, Byungjoon Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17820v2 (`arXiv:2511.17820v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations are proved in Lean 4 strictly under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero custom axioms.
- The formalization covers all definitions, lemmas, theorems, analytical remarks, and closed-form
  model-problem verifications in Sections 1--3 of `arXiv:2511.17820`. Empirical MATLAB convergence
  tables and simulation plots (`Table 1`, `Figure 2`, `Figure 3`) are numerical experiments and
  lie outside the formal scope.
- Subtle order-of-accuracy distinctions in Theorem 1 (`thm:BCext`) and Remark 2
  (`rem:conormal_approximation`) are documented with explicit compiling counterexamples in
  `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv-2511.17820.lean`](Papers/arxiv_2511_17820/): Top-level umbrella module exporting
  all four submodules below inside `namespace Papers.arxiv_2511_17820`.
- [`Defs.lean`](Papers/arxiv_2511_17820/Defs.lean): Ambient Euclidean space `Vec3 = EuclideanSpace ℝ (Fin 3)`, closest-point
  predicate `IsClosestPointOn`, tubular-neighbourhood bands `I(S)` and `E(S)`, reflection
  `r(x) = 2 cp(x) - x`, modified closest point `cp_bar`, extension operators `E` and `E_bar`,
  idempotence `E(E u) = E u`, general boundary condition `eqn:gbc`, extrapolation formula
  `eqn:extrap`, and combined extension formula `eqn:extension`.
- [`Extrapolation.lean`](Papers/arxiv_2511_17820/Extrapolation.lean): Normal/co-normal span lemma (`lem:span`), boundary
  directional derivative identity (`lem:ihn_BC` / `eqn:boundary_derivative`), central-difference
  Taylor error bounds (`thm:BCext` / `eqn:central_diff`--`eqn:extrap`), and explicit half-plane
  sharpness witnesses.
- [`Embedding.lean`](Papers/arxiv_2511_17820/Embedding.lean): Continuous embedding equation (`eqn:spoisson_embedding`),
  penalty formulation (`eqn:embedding_equation`), consistency equivalences with the surface
  elliptic PDE (`eqn:spoisson`), discretized matrix-vector residual
  (`eqn:embedding_equation_discretized`) and its specializations to the Robin Poisson linear
  system (`eqn:poisson_numerical`) and Steklov generalized eigenvalue problem, plus the Taylor
  co-normal approximation analysis (`rem:conormal_approximation`).
- [`Examples.lean`](Papers/arxiv_2511_17820/Examples.lean): Concrete unit upper hemisphere geometry with orthonormal
  boundary frame `{N, T, n}` and joint non-vacuity witness, analytical verification of the
  Poisson--Robin hemisphere solution (`eqn:poisson_solution`), exact Steklov eigenpairs
  `σ_n = n` (`n : ℕ`) on the unit upper hemisphere (`eqn:steklov`), and steady-state Robin
  boundary analysis for the Gray--Scott reaction-diffusion system.

## Source-to-Lean Declaration Map

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1.1 (`eqn:gbc`, `cp`, `I(S)`, `E(S)`, `r`, `cp_bar`, `E`, `E_bar`) | `IsClosestPointOn`, `interiorPoints`, `exteriorPoints`, `reflectPoint`, `modifiedClosestPoint`, `cpExtension`, `modifiedCpExtension`, `cpExtension_idempotent`, `generalBoundaryCondition` |
| Lemma 1 (`lem:span`, `main.tex:202-213`) | `normal_coNormal_span_of_orth_tangent`, `sub_closestPoint_orth_boundary_tangent`, `sub_closestPoint_mem_span_normal_coNormal` |
| Lemma 2 (`lem:ihn_BC`, `eqn:boundary_derivative`, `main.tex:215-234`) | `directionalDeriv_normal_eq_zero_of_cpExtension`, `directionalDeriv_boundary_extrapolation` |
| Theorem 1 (`thm:BCext`, `eqn:extrap`, `eqn:central_diff`, `main.tex:246-276`) | `central_difference_directionalDeriv_error`, `extrapolationFormula_consistency_error`, `boundaryCondition_weighted_error_of_extrapolationFormula`, `boundaryCondition_error_of_extrapolationFormula`, `halfPlane_normalRay_extrapolation_witness`, `halfPlane_coNormalRay_quadratic_error_witness` |
| Combined extension (`eqn:extension`, `main.tex:283-287`) | `combinedExtensionFormula`, `combinedExtensionFormula_eq_interior`, `combinedExtensionFormula_eq_exterior`, `combinedExtensionFormula_of_interior_exterior` |
| Section 2.2 (`eqn:spoisson`, `eqn:spoisson_embedding`, `eqn:embedding_equation`, `main.tex:307-321`) | `surfaceEllipticPDE`, `embeddingEquation`, `penaltyEmbeddingEquation`, `embeddingEquation_iff_surfaceEllipticPDE`, `penaltyEmbeddingEquation_iff_surfaceEllipticPDE` |
| Discretized system (`eqn:embedding_equation_discretized`, `main.tex:323-327`) | `discretizedBoundaryDiag`, `discretizedEmbeddingResidual` |
| Remark 2 (`rem:conormal_approximation`, `main.tex:329-353`) | `cp_sub_modifiedClosestPoint_approx`, `normalized_cp_diff_coNormal_error`, `extrapolation_weight_approx_error` |
| Section 3.1 (`eqn:poisson`, `eqn:poisson_numerical`, `eqn:poisson_solution`, `main.tex:364-382`) | `robinDiscretizedSystem_iff`, `hemisphere_poisson_exact_pde`, `hemisphere_poisson_robin_bc` |
| Section 3.2 (`eqn:steklov`, hemisphere Steklov modes, `main.tex:433-444`) | `steklovDiscretizedSystem_iff`, `hemisphere_steklov_eigenpair_cos`, `hemisphere_steklov_eigenpair_sin` |
| Section 3.3 (Gray--Scott with Robin BCs, `main.tex:458-477`) | `grayScottReaction`, `robinHomogeneousBC`, `grayScott_trivial_state_robin_iff` |
