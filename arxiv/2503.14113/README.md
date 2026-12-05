# Sparse control in microscopic and mean-field leader-follower models

Lean 4 formalization of *Sparse control in microscopic and mean-field leader-follower models* by Melanie Harms, Michael Herty, Chiara Segala, and Eva Zerz (`arXiv:2503.14113`, v1).

## Scope

- Every declaration lives in `namespace Papers.arxiv_2503_14113` and is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- The formalization covers all definitions, assumptions, remarks, spectral and stabilizability analyses, full-control microscopic and mean-field Lyapunov decay propositions, sparse leader-follower microscopic and hybrid mean-field/microscopic Lyapunov decay propositions (with sharp quadratic gain conditions), and Section 5 numerical benchmark properties from `main.tex` (`arXiv:2503.14113`, v1).
- Two unconditional sparse-gain decay claims in Section 4.2 (Proposition 4.4 and Proposition 4.5) require an upper bound on $|k|$ in addition to $|k| > 2\bar{p}$; see `## Formalization Notes` and [`Papers/arxiv_2503_14113/Errata.lean`](Papers/arxiv_2503_14113/Errata.lean) for compiling counterexamples and [`Papers/arxiv_2503_14113/SparseLyapunov.lean`](Papers/arxiv_2503_14113/SparseLyapunov.lean) for the sharp amended statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2503_14113/Defs.lean) | Interaction kernels (`IsSymmetricKernel`, `IsPosOffDiagKernel`, `cuckerSmaleAttractionKernel`), microscopic controlled/feedback ODEs, consensus Laplacian and closed-loop matrices, Hurwitz/stabilizability predicates, and microscopic leader-follower definitions. |
| [`MeanFieldDefs.lean`](Papers/arxiv_2503_14113/MeanFieldDefs.lean) | Weighted empirical measures (`empiricalMeasure`, `microEmpiricalMeasure`), nonlocal interaction operators, moments, mean-field Lyapunov functionals, and classical solution predicates for the full-control and hybrid leader-follower continuity PDEs. |
| [`Microscopic.lean`](Papers/arxiv_2503_14113/Microscopic.lean) | Uncontrolled mean conservation and consensus limit (Section 2, Remark 1); uniform-weight leader-follower reduction (Section 3, Remark 2); microscopic full-control Lyapunov decay (Section 4.1, Proposition 4.2) and exponential convergence. |
| [`Linearization.lean`](Papers/arxiv_2503_14113/Linearization.lean) | Fréchet linearization at consensus, eigenvalues and characteristic polynomials of `consensusLaplacian` and `controlledMatrix`, non-controllability for $N \ge 3$, PBH rank and stabilizability criteria, and single-agent vs. uniform feedback regimes (Section 2.1). |
| [`MeanField.lean`](Papers/arxiv_2503_14113/MeanField.lean) | Empirical-measure weak continuity identity (Section 2.2); mean-field full-control Lyapunov decay (Section 4.1, Proposition 4.3), exponential decay, and a smooth Gaussian PDE solution witness. |
| [`SparseLyapunov.lean`](Papers/arxiv_2503_14113/SparseLyapunov.lean) | Microscopic (Section 4.2, Proposition 4.4) and hybrid mean-field/microscopic (Section 4.2, Proposition 4.5) sparse-control Lyapunov decompositions, sharp quadratic gain conditions, and Grönwall exponential decay bounds. |
| [`NumericalTests.lean`](Papers/arxiv_2503_14113/NumericalTests.lean) | Section 5 Cucker--Smale benchmark parameters ($\bar{p} = 0.04$, $c = 1$, $k = -0.1$, $\rho^F = 0.9$, $\rho^L = 0.1$), reference exponential decay curves (Figures 4–5), and analytical intended-domain non-vacuity witnesses. |
| [`Errata.lean`](Papers/arxiv_2503_14113/Errata.lean) | Compiling ODE and Gaussian PDE counterexamples to unrestricted large-$|k|$ exponential decay in Proposition 4.4 and Proposition 4.5 under all standing assumptions. |

## Formalization Notes

1. **Section 4.2, Proposition 4.4 and Proposition 4.5 — Upper bound on the sparse feedback gain $|k|$**:
   - **Note**: Both propositions state that for a constant positive interaction kernel $P(x, y) = \bar{p} > 0$, any negative leader feedback gain $k < 0$ satisfying $|k| > 2\bar{p}$ guarantees exponential decay $\frac{d}{dt}(\mathcal{L}^F + \mathcal{L}^L) \le \beta(\mathcal{L}^F + \mathcal{L}^L)$ (respectively $\frac{d}{dt}(\mathcal{L}^\nu + \mathcal{L}^\eta) \le \beta(\mathcal{L}^\nu + \mathcal{L}^\eta)$) for some $\beta < 0$. In the proofs (`main.tex`, lines 578–589 and 726–737), after obtaining the cross-term inequality
     $$\frac{d}{dt}(\mathcal{L}^F + \mathcal{L}^L) \le (4\bar{p} - 2|k|)\,u\,v$$
     with $u = \omega^F \sum_{i \in I^F}(x_i - c)$ and $v = \omega^L \sum_{j \in J^L}(x_j - c)$ (and analogously $u = m_1[\nu] - \rho^F c$, $v = m_1[\eta^{N^L}] - \rho^L c$), an **upper** bound on $u\,v$ is multiplied by $4\bar{p} - 2|k| < 0$ without reversing the direction of the inequality. When $u$ and $v$ have opposite signs ($u\,v < 0$) and $|k|$ is sufficiently large, $(4\bar{p} - 2|k|)\,u\,v > 0$, and the total Lyapunov functional can strictly increase instantaneously.
   - **Counterexamples**: Formalized in [`Papers/arxiv_2503_14113/Errata.lean`](Papers/arxiv_2503_14113/Errata.lean) under all standing and local assumptions of `arXiv:2503.14113` ($P(x, y) \equiv \bar{p} = 1 > 0$, $\rho^F = \rho^L = 1/2 > 0$, $\rho^F + \rho^L = 1$, $\omega^F = \omega^L = 1/2$, $c = 0$, and $k = -100 < 0$ satisfying $|k| = 100 > 2\bar{p} = 2$):
     - `micro_sparse_control_counterexample`: for $N^F = N^L = 1$ and initial states $(x_F(0), x_L(0)) = (2, -1)$, the exact global solution of Eq. (8) (the microscopic leader-follower system) has $\mathcal{L}^F(0) + \mathcal{L}^L(0) = \frac{5}{2} > 0$ and $\frac{d}{dt}(\mathcal{L}^F + \mathcal{L}^L)(0) = \frac{91}{2} > 0$.
     - `mf_sparse_control_counterexample`: for a smooth Gaussian follower density $\nu(t, x)$ of total mass $\rho^F = 1/2$ and initial mean $m_1[\nu(0)] = 1$ coupled to a single leader $x_L(0) = -1$ in Eq. (9) (the hybrid mean-field/microscopic leader-follower system), $\mathcal{L}^\nu(0) + \mathcal{L}^\eta(0) = 3 > 0$ and $\frac{d}{dt}(\mathcal{L}^\nu + \mathcal{L}^\eta)(0) = \frac{89}{2} > 0$.
   - **Formalization**: Retaining the discarded negative quadratic terms $-2|k|\,v^2$ and $-2\bar{p}(\rho^L \mathcal{L}^F + \rho^F \mathcal{L}^L)$ yields a negative-definite quadratic bound whenever
     $$(2\bar{p} - |k|)^2 \rho^F < 4\bar{p}|k|\rho^L,$$
     which holds in particular on the interval $2\bar{p} < |k| < 2\bar{p}\bigl(1 + \min(1, \rho^L/\rho^F)\bigr)$ (and is satisfied by the Section 5 benchmark parameters $\bar{p} = 0.04$, $k = -0.1$, $\rho^F = 0.9$, $\rho^L = 0.1$). Formalized in [`Papers/arxiv_2503_14113/SparseLyapunov.lean`](Papers/arxiv_2503_14113/SparseLyapunov.lean) (`prop_micro_sparse_control`, `prop_micro_sparse_control_of_gain_interval`, `prop_LF_MF`, and `prop_LF_MF_of_gain_interval`).

## Source & Attribution

- **Title**: *Sparse control in microscopic and mean-field leader-follower models*
- **Author(s)**: Melanie Harms, Michael Herty, Chiara Segala, Eva Zerz
- **Copyright**: Copyright © 2025 Melanie Harms, Michael Herty, Chiara Segala, Eva Zerz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14113 (`arXiv:2503.14113`, v1); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
