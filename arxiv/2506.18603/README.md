# Darboux Formulae for Linear Hyperbolic Equations in Discrete Case

Formalization in Lean 4 of Sergey V. Smirnov, *"Darboux formulae for linear hyperbolic equations
in discrete case"* (`arXiv:2506.18603v1`), covering the continuous, purely discrete, and
semi-discrete Laplace invariants, gauge transformations, two-dimensional Toda lattice equations,
Laplace cascade method, Darboux derivative/shift expansions, Darboux determinant representations,
and operator coefficient recovery under standard Lean axioms.

## Scope & Overview

Every compiled definition, lemma, proposition, theorem, and corollary in `arXiv:2506.18603v1`
(Sections 2–6) is formalized in `namespace Papers.arxiv_2506_18603` and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Continuous hyperbolic equations (Sections 2–3)**: second-order linear hyperbolic differential
  operators $\mathcal{L} = \partial_x \partial_y + a \partial_x + b \partial_y + c$, Laplace
  invariants $h$ and $k$, gauge invariance (Proposition 1), the continuous 2D Toda lattice,
  forward/inverse Laplace cascades (Theorem 1), Darboux derivative expansion characterization
  (Theorem 2, Remark 2, Example 1), and the Wronskian Darboux determinant formula (Theorem 3).
- **Purely discrete hyperbolic equations (Sections 4–5)**: second-order linear hyperbolic
  difference operators $\mathcal{L} = T_n T_m + a_{n,m} T_n + b_{n,m} T_m + c_{n,m}$, discrete
  Laplace invariants $h_{n,m}$ and $k_{n,m}$, gauge invariance (Proposition 2), the discrete 2D
  Toda lattice, factorizable general solutions (Proposition 3), Laplace invertibility
  (Proposition 4), Laplace cascades (Theorem 4), discrete Darboux shift expansions (Lemmas 1–3 and
  Theorem 6), Casoratian Cramer quotients (Lemma 4, Proposition 6, Lemma 5), the discrete Darboux
  determinant formula (Theorem 5, forward and converse), and operator coefficient recovery
  (Proposition 7).
- **Semi-discrete hyperbolic equations (Sections 4 and 6)**: second-order linear hyperbolic
  differential-difference operators $\mathcal{L} = \partial_x T_n + a_n(x)\partial_x + b_n(x)T_n + c_n(x)$,
  semi-discrete Laplace invariants $h_n(x)$ and $k_n(x)$, gauge invariance, the semi-discrete 2D
  Toda lattice, factorizable general solutions (Proposition 5), semi-discrete Darboux expansions
  (semi-discrete Lemmas 1–3 and Theorem 7), and the mixed Wronskian–Casoratian Darboux determinant
  formula (Theorem 8, forward and converse, with an explicit non-vacuity witness).

Where converse theorems in `arXiv:2506.18603v1` require minimal expansion orders or minor sign/index
corrections, both the exact amended theorems and explicit compiling counterexamples to the unamended
statements are included; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2506_18603.lean`](Papers/arxiv_2506_18603/): top-level export module.
- [`Papers/arxiv_2506_18603/Continuous.lean`](Papers/arxiv_2506_18603/Continuous.lean): continuous hyperbolic differential
  operators, Laplace invariants, gauge invariance (Proposition 1), continuous 2D Toda lattice, and
  projective Cramer / cofactor helpers (Sections 2–3).
- [`Papers/arxiv_2506_18603/ContinuousCascade.lean`](Papers/arxiv_2506_18603/ContinuousCascade.lean): $C^\infty$ smoothness,
  explicit antiderivatives, linear scalar ODE fundamental systems and inhomogeneous solvers, and
  continuous Laplace cascades (Theorem 1, Section 2).
- [`Papers/arxiv_2506_18603/ContinuousDarboux.lean`](Papers/arxiv_2506_18603/ContinuousDarboux.lean): continuous Darboux
  derivative expansion characterization (Theorem 2) and Wronskian determinant formula (Theorem 3,
  Section 3).
- [`Papers/arxiv_2506_18603/DiscreteLaplace.lean`](Papers/arxiv_2506_18603/DiscreteLaplace.lean): purely discrete hyperbolic
  difference operators, gauge invariance (Proposition 2), discrete 2D Toda lattice, factorizable
  general solutions (Proposition 3), Laplace invertibility (Proposition 4), and discrete Laplace
  cascades (Theorem 4, Section 4).
- [`Papers/arxiv_2506_18603/DiscreteDarboux.lean`](Papers/arxiv_2506_18603/DiscreteDarboux.lean): discrete Darboux shift
  expansions, Lemmas 1–3, and Theorem 6 with minimal-order sharpness counterexample (Section 5,
  Part 1).
- [`Papers/arxiv_2506_18603/DiscreteDarbouxCramer.lean`](Papers/arxiv_2506_18603/DiscreteDarbouxCramer.lean): Casoratian
  determinants, Lemma 4, Proposition 6 (Cramer quotient solution), and Lemma 5 (Section 5, Part 2).
- [`Papers/arxiv_2506_18603/DiscreteDarbouxDet.lean`](Papers/arxiv_2506_18603/DiscreteDarbouxDet.lean): discrete Darboux
  determinant formula (Theorem 5, forward and converse) and operator coefficient recovery
  (Proposition 7, Section 5, Part 3).
- [`Papers/arxiv_2506_18603/SemiDiscreteLaplace.lean`](Papers/arxiv_2506_18603/SemiDiscreteLaplace.lean): semi-discrete
  hyperbolic differential-difference operators, gauge invariance, semi-discrete 2D Toda lattice,
  factorizable solutions (Proposition 5), and semi-discrete Laplace cascades (Section 4).
- [`Papers/arxiv_2506_18603/SemiDiscreteCascade.lean`](Papers/arxiv_2506_18603/SemiDiscreteCascade.lean): smoothness, linear
  ODE infrastructure, and differential-difference operator actions on semi-discrete Darboux
  expansions (Section 6, Part 1).
- [`Papers/arxiv_2506_18603/SemiDiscreteDarboux.lean`](Papers/arxiv_2506_18603/SemiDiscreteDarboux.lean): semi-discrete
  analogues of Lemmas 1–3 and Theorem 7 with minimal-order sharpness counterexample (Section 6,
  Part 2).
- [`Papers/arxiv_2506_18603/SemiDiscreteDarbouxDet.lean`](Papers/arxiv_2506_18603/SemiDiscreteDarbouxDet.lean): mixed
  Wronskian–Casoratian Darboux determinant formula (Theorem 8, forward and converse) and
  non-vacuity witness (Section 6, Part 3).

## Formalization Notes

The following mathematical discrepancies were identified in Sergey V. Smirnov, *"Darboux formulae
for linear hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`), verified by explicit
counterexamples in Lean 4, and repaired in the formalized theorems:

1. **Section 4, Theorem 4 (Eq. (11), lines 354–355 and lines 361–362) — denominator index typos in
   iterated inverse Laplace operators**:
   Proposition 4 (lines 340–344) derives the exact single-step inverse Laplace operators
   $-(a_{n,m} b_{n,m-1} h_{n,m})^{-1}(T_m + a_{n,m})$ and
   $-(a_{n-1,m} b_{n,m} k_{n,m})^{-1}(T_n + b_{n,m})$. In the two displayed cascade formulas of
   Theorem 4, the denominators contain typographical index shifts ($b_{j,n-1,m}$ instead of
   $b_{j,n,m-1}$ in the first display, and $a_{-j,n,m-1} b_{-j,n,m} h_{-j,n,m}$ with $b_{1,n,m}$
   instead of $a_{-j,n-1,m} b_{-j,n,m} k_{-j,n,m}$ with $b_{-1,n,m}$ in the second display).
   - *Counterexample*: `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.theorem4_printed_index_discrepancy_counterexample`
     in `DiscreteLaplace.lean` constructs a strictly non-degenerate operator whose Laplace series
     terminates at $r = 1$ and shows that the literal printed formula fails to invert the Laplace
     transformation.
   - *Repair*: `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.cascadeInvPos`,
     `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.cascadeInvNeg`,
     `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.isSolution_iff_exists_cascadeInvPos`, and
     `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.isSolution_iff_exists_cascadeInvNeg` in
     `DiscreteLaplace.lean` use the exact Proposition 4 inverse operators.

2. **Section 5, Theorem 6 (lines 564–570) — minimal-order hypothesis in the converse direction**:
   In the converse direction of Theorem 6, assuming only that the general solution of $\mathcal{L}\psi = 0$
   is represented by a Darboux shift expansion of orders $(s, r)$ does not prevent the Laplace
   series from terminating strictly earlier if the boundary coefficients vanish or intermediate
   Laplace invariants vanish.
   - *Counterexample*: `Papers.arxiv_2506_18603.theorem6_nonminimal_order_counterexample` in
     `DiscreteDarboux.lean`.
   - *Repair*: `Papers.arxiv_2506_18603.exact_finite_laplaceSeries_of_minimal_expansion` in `DiscreteDarboux.lean` proves
     exact termination at $r$ and $-s$ under the minimality conditions $A_{0,n,m} \neq 0$,
     $A_{s,n,m} \neq 0$, $B_{0,n,m} \neq 0$, $B_{r,n,m} \neq 0$, and non-vanishing intermediate
     Laplace invariants $h_j \neq 0$ ($j < r$) and $k_{-i} \neq 0$ ($i < s$).

3. **Section 5, Lemma 4 (lines 641–648) — shift and direct-vs-adjoint difference equation**:
   Expanding $T_n^i(\alpha_{n,m}\lambda_{r+s-i,n})$ yields
   $\sum_{k=0}^{r+s+1} \lambda_{k, n+r+s+1-k} \alpha_{n+r+s+1-k, m} = 0$ rather than unshifted
   $\lambda_{k,n}$ when $\lambda_k$ depends on $n$; moreover, the fundamental system $\nu_{i,n}$
   making $\sum_{j=0}^{r+s} A_{j,n,m} \nu_{i,n+j}$ independent of $n$ satisfies the direct
   difference equation $\sum_{k=0}^{r+s+1} \lambda_{k,n} \nu_{i,n+k} = 0$ rather than the adjoint
   equation for $\alpha_{n,m}$ (for instance, at $r = s = 0$ with constant $\lambda_0 = 1, \lambda_1 = -2$,
   $\alpha_n = 2^n$ whereas $\nu_n = 2^{-n}$).
   - *Repair*: `Papers.arxiv_2506_18603.lemma4_alpha_difference_eq` in
     `DiscreteDarbouxCramer.lean` proves the exact shifted relation and direct fundamental system
     equation.

4. **Section 5, Proposition 7 (lines 783–784 and 806) — omitted leading minus sign in $c_{n,m}$**:
   The proof in `arXiv:2506.18603v1` explicitly derives $c_{n,m} = -\omega_{n,m}$, whereas the
   displayed statement of Proposition 7 omits the leading minus sign on $c_{n,m}$.
   - *Counterexample*: `Papers.arxiv_2506_18603.proposition7_printed_sign_counterexample` in
     `DiscreteDarbouxDet.lean` demonstrates that the positive sign fails to annihilate $\psi_0$
     while the negative sign recovers $\mathcal{L}_0$.
   - *Repair*: `Papers.arxiv_2506_18603.discreteCoeffRecovery` and
     `Papers.arxiv_2506_18603.discreteCoeffRecovery_darbouxSol` in `DiscreteDarbouxDet.lean`.

5. **Section 6, Theorem 7 (lines 815–825) — minimal-order hypothesis in the semi-discrete converse**:
   As in Theorem 6, the converse direction of Theorem 7 requires the semi-discrete Darboux
   expansion of orders $(r, s)$ to be minimal ($A_{0,n}(x) \neq 0$, $A_{r,n}(x) \neq 0$,
   $B_{0,n}(x) \neq 0$, $B_{s,n}(x) \neq 0$, and non-vanishing intermediate Laplace invariants
   $h_j \neq 0$ for $j < r$ and $k_{-i} \neq 0$ for $i < s$).
   - *Counterexample*: `Papers.arxiv_2506_18603.theorem7_nonminimal_order_counterexample` in
     `SemiDiscreteDarboux.lean`.
   - *Repair*: `Papers.arxiv_2506_18603.theorem7_converse_exact` in `SemiDiscreteDarboux.lean`.

## Source & Attribution

- **Title**: *Darboux formulae for linear hyperbolic equations in discrete case*
- **Author(s)**: Sergey V. Smirnov
- **Copyright**: Copyright © 2025 Sergey V. Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18603 (`arXiv:2506.18603v1`); arXiv nlin.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
