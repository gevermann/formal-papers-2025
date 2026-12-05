# Short-time blowup statistics of a Brownian particle in repulsive potentials

Formalization in Lean 4 of Baruch Meerson, *Short-time blowup statistics of a Brownian
particle in repulsive potentials* (`arXiv:2509.01252v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Short-time blowup statistics of a Brownian particle in repulsive potentials*
- **Author(s)**: Baruch Meerson
- **Copyright**: Copyright © 2025 Baruch Meerson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01252 (`arXiv:2509.01252v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results and asymptotic derivations of `arXiv:2509.01252v1` are formalized under
standard Lean axioms:
- Deterministic finite-time blowup solution $\dot{x} = x^n$ (`determSol`), repulsive potential
  $U(x, n) = -x^{n+1}/(n+1)$, and Gamma-function identities for $\alpha_n, A_n, \mu_n, \kappa_n, \beta_n$,
  including the identity $\beta_n = \alpha_n$ (`betaConst_eq_alphaConst`) and the $n = 3$ action
  constant (`actionConst_three`).
- Backward Fokker–Planck Laplace ODE (`IsGeneratingODE`, `HasGeneratingBC`), odd-$n$ reflection
  symmetry (`isGeneratingODE_neg_of_odd`, `deriv_zero_of_even`), WKB ansatz equivalence
  (`isGeneratingODE_exp_neg_iff`), leading Hamilton–Jacobi and subleading transport equations,
  closed-form subleading action $S_1(s, x)$ (`wkbActionOne`), improper-integral and Gaussian
  hypergeometric representations of $S_0(s, x)$ (`wkbActionZero`, `wkbActionZero_zero`,
  `wkbActionZero_eq_hypergeometric`), and spatial limits as $x \to +\infty$.
- Internal boundary-layer ODE and symmetric $\cosh$ solution (`IsInternalODE`, `internalSol`),
  quantitative inner WKB expansion (`abs_wkbActionZero_inner_sub`, `wkbApprox_inner_asymp`),
  overlap matching in $s^{-1/2} \ll x \ll s^{1/(2n)}$ (`internalSol_equiv_wkbApprox_overlap`),
  unified zero-start generating function (`matchedZeroGenerating_eq_unified`), and the $n = 3$
  special case (`matchedZeroGenerating_three`).
- Analytic continuation on $\operatorname{Re}(s) > 0$ (`complexMatchedZeroGenerating`), Bromwich
  inverse Laplace integral (`bromwichInverseLaplace`, `integrable_bromwich_complexMatchedZeroGenerating`),
  Cauchy contour shift to the steepest-descent line $\operatorname{Re}(s) = s_*(T)$
  (`bromwich_complexMatchedZeroGenerating_eq_saddle`), and the short-time asymptotic equivalence
  for $\mathcal{P}(T, n)$ as $T \to 0^+$ (`tendsto_blowupPDF_shortTime`).

Note on scope:
- Numerical figures in the paper (Figs. 1–4, comparing numerical PDE relaxation and numerical
  inverse Laplace transforms of the bi-confluent Heun solution for $n = 3$ and $n = 4$ against
  the analytical asymptotics) and external literature references (`Krapivsky–Meerson 2025` for
  the exact bi-confluent Heun representation at $n = 3$ and the long-time exponential tail) are
  outside the scope of these analytical proofs.
- In `tendsto_blowupPDF_shortTime`, the Bromwich inverse Laplace transform is applied to the
  explicit matched large-$s$ generating function `complexMatchedZeroGenerating` whose right-tail
  asymptotic validity is proved in `AsymptoticMatching.lean`, rather than solving the global
  ODE-to-inverse-Laplace existence problem for the exact backward Fokker–Planck solution.

## Modules

- `Papers/arxiv_2509_01252.lean` — root umbrella export.
- `Papers/arxiv_2509_01252/Constants.lean` — deterministic blowup trajectory, repulsive
  potential, Gamma constants, and saddle-point identities.
- `Papers/arxiv_2509_01252/WKBTheory.lean` — backward Fokker–Planck ODE, WKB equations,
  subleading action $S_1$, and hypergeometric/integral leading action $S_0$.
- `Papers/arxiv_2509_01252/AsymptoticMatching.lean` — internal boundary-layer solution,
  overlap matching, unified zero-start asymptotic, and $n = 3$ evaluation.
- `Papers/arxiv_2509_01252/SteepestDescent.lean` — Bromwich contour integrability, Cauchy
  contour deformation to the saddle line, and short-time asymptotic theorem.
- `## Formalization Notes` — discrepancy notes on the source preprint.
